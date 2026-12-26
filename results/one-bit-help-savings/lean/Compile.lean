import Plan

namespace Compile
open List Cone Cut

/-- One live accumulator and a bank of previously finished outputs. -/
structure State where
  gates : List Gate
  acc : Wire
  saved : List Wire

def lift : Wire → Wire
  | .gate d => .gate (d+1)
  | w => w

/-- Append an XOR gate. Only gate references need to move. -/
def emit (i : Nat) (s : State) : State :=
  ⟨⟨Bool.xor, .input i, s.acc⟩ :: s.gates, .gate 0, s.saved.map lift⟩

def chain : List Nat → State → State
  | [], s => s
  | i :: vs, s => emit i (chain vs s)

def value (s : State) (x msg : List Bool) : Bool :=
  read x msg (run x msg s.gates) s.acc

theorem chain_size (vs : List Nat) (s : State) :
    (chain vs s).gates.length = s.gates.length + vs.length ∧
      (chain vs s).saved.length = s.saved.length := by
  induction vs with
  | nil => simp [chain]
  | cons i vs ih => simp [chain,emit,ih.1,ih.2,Nat.add_assoc]

theorem chain_value (vs : List Nat) (s : State) (x msg : List Bool) :
    value (chain vs s) x msg = (xorOn x vs ^^ value s x msg) := by
  induction vs with
  | nil => simp [chain,xorOn]
  | cons i vs ih =>
    change (x[i]?.getD false ^^ value (chain vs s) x msg) = _
    rw [ih,xorOn,Bool.xor_assoc]

theorem emit_saved (i : Nat) (s : State) (x : List Bool) :
    Bank.encode (emit i s).gates (emit i s).saved x = Bank.encode s.gates s.saved x := by
  unfold Bank.encode
  simp only [emit,map_map]
  apply map_congr_left
  intro w _
  cases w <;> rfl

theorem chain_saved (vs : List Nat) (s : State) (x : List Bool) :
    Bank.encode (chain vs s).gates (chain vs s).saved x = Bank.encode s.gates s.saved x := by
  induction vs with
  | nil => rfl
  | cons i vs ih => rw [chain,emit_saved,ih]

/-- A decoder uses the selected message wire as its initial accumulator. -/
def privateXor (vars : List Nat) (id : Nat) : Circuit :=
  let s := chain vars ⟨[], .message id, []⟩
  ⟨s.gates, s.acc⟩

theorem decoder (vars : List Nat) (id : Nat) :
    ∃ C : Cone.Circuit, C.gates.length = vars.length ∧
      ∀ x msg : List Bool, Cone.eval C x msg = (Cut.xorOn x vars ^^ msg[id]?.getD false) := by
  let s : State := ⟨[],.message id,[]⟩
  refine ⟨privateXor vars id, ?_, fun x msg => chain_value vars s x msg⟩
  exact (chain_size vars s).1.trans (Nat.zero_add _)

/-- Each nonempty term starts with a free data wire. An empty term is
    also executable and produces constant false without a gate. -/
def shared : List (List Nat) → List Gate × List Wire
  | [] => ([],[])
  | [] :: terms =>
    let prev := shared terms
    (prev.1,.fixed false :: prev.2)
  | (i :: vs) :: terms =>
    let prev := shared terms
    let s := chain vs ⟨prev.1,.input i,prev.2⟩
    (s.gates,s.acc :: s.saved)

theorem shared_value (terms : List (List Nat)) (x : List Bool) :
    Bank.encode (shared terms).1 (shared terms).2 x = terms.map (Cut.xorOn x) := by
  induction terms with
  | nil => rfl
  | cons vs terms ih =>
    cases vs with
    | nil =>
      change false :: Bank.encode (shared terms).1 (shared terms).2 x = _
      rw [ih]
      rfl
    | cons i vs =>
      let s : State := ⟨(shared terms).1,.input i,(shared terms).2⟩
      change value (chain vs s) x [] ::
        Bank.encode (chain vs s).gates (chain vs s).saved x = _
      rw [chain_value,chain_saved,Bool.xor_comm]
      exact congrArg (xorOn x (i :: vs) :: ·) ih

theorem shared_size (terms : List (List Nat)) (ne : ∀ vs ∈ terms, vs ≠ []) :
    (shared terms).2.length = terms.length ∧
      (shared terms).1.length + terms.length = (terms.map List.length).sum := by
  induction terms with
  | nil => exact ⟨rfl,rfl⟩
  | cons vs terms ih =>
    obtain ⟨i,vs,rfl⟩ := List.exists_cons_of_ne_nil (ne vs (by simp))
    obtain ⟨hl,hs⟩ := ih (fun v hv => ne v (by simp [hv]))
    let s : State := ⟨(shared terms).1,.input i,(shared terms).2⟩
    obtain ⟨hg,ho⟩ := chain_size vs s
    simp only [s] at hg ho
    simp only [shared,length_cons,map_cons,sum_cons,hg,ho]
    omega

theorem bank (terms : List (List Nat)) (ne : ∀ vs ∈ terms, vs ≠ []) :
    ∃ (gs : List Cone.Gate) (out : List Cone.Wire), out.length = terms.length ∧
      gs.length + terms.length = (terms.map List.length).sum ∧
      ∀ x, Bank.encode gs out x = terms.map (Cut.xorOn x) :=
  ⟨(shared terms).1,(shared terms).2,(shared_size terms ne).1,
    (shared_size terms ne).2,shared_value terms⟩

end Compile
