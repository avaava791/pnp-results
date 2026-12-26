import Clock

namespace PNP
open Turing
set_option maxHeartbeats 1500000
set_option autoImplicit false

local instance : Encodable SignType :=
  Encodable.ofLeftInverse (fun s => match s with
    | .zero => (none : Option Bool) | .neg => some false | .pos => some true)
    (fun o => match o with
    | none => SignType.zero | some false => .neg | some true => .pos)
    (by intro s; cases s <;> rfl)

variable {k n : ℕ} {Q : Type}
local instance : Encodable (Action k Bool (Fin n)) :=
  Encodable.ofLeftInverse (fun a : Action k Bool (Fin n) =>
    (a.inputTape,a.workTapes,a.output,a.state))
    (fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩) (by intro a; rfl)

abbrev Read (k n : ℕ) := Fin n × Option Bool × (Fin k → Option Bool)
abbrev Table (k n : ℕ) := List (Read k n × Action k Bool (Fin n))
abbrev Program := Σ k : ℕ, Σ n : ℕ, Fin n × Table k n × ℕ × ℕ

def stop (b : Option Bool) : Action k Bool (Fin n) :=
  ⟨.zero,fun _ => (none,.zero),b,none⟩

def lookup (l : Table k n) (a : Read k n) : Action k Bool (Fin n) :=
  match l with
  | [] => stop none
  | (b,y)::t => if a=b then y else lookup t a

theorem lookup_map (f : Read k n → Action k Bool (Fin n))
    (l : List (Read k n)) (a : Read k n) (h : a ∈ l) :
    lookup (l.map fun x => (x,f x)) a = f a := by
  induction l with
  | nil => contradiction
  | cons b t ih =>
    by_cases e : a=b
    · subst b; simp [lookup]
    · simp [lookup,e,ih ((List.mem_cons.mp h).resolve_left e)]

def machine (start : Fin n) (t : Table k n) : MultiTapeTM k Bool (Fin n) :=
  MultiTapeTM.ofTr start fun q u w => lookup t (q,u,w)

def roll {w : List Bool} (t : Table k n) (cf : Cfg k Bool (Fin n) w) :
    Cfg k Bool (Fin n) w :=
  match cf.state with
  | none => cf
  | some q => (lookup t (q,cf.inputSymbol,cf.workTapeSymbols)).apply cf

theorem roll_step (start : Fin n) (t : Table k n) {w : List Bool}
    (cf : Cfg k Bool (Fin n) w) : roll t cf = (machine start t).step cf := by
  cases e : cf.state with
  | none => rw [MultiTapeTM.step_of_halt e]; simp [roll,e]
  | some q => rw [MultiTapeTM.step_of_state e]; simp only [roll,e,machine,MultiTapeTM.tr_ofTr]

def check (p : Program) (φ : Formula) : Bool :=
  let w := encodeCNF φ
  let a := p.2.2
  let cf := (roll a.2.1)^[clock a.2.2.1 a.2.2.2 w.length] (Cfg.init a.1 w)
  decide (cf.state = none ∧ cf.output = [satBit φ])

theorem check_spec (k n : ℕ) (u : Fin n) (t : Table k n) (c d : ℕ) (φ : Formula) :
    check ⟨k,n,u,t,c,d⟩ φ = true ↔
      Ended ((machine u t).runFrom ((machine u t).initCfg (encodeCNF φ))
        (clock c d (encodeCNF φ).length)) (satBit φ) := by
  have r : @roll k n (encodeCNF φ) t = (machine u t).step := funext (roll_step u t)
  simp only [check, r, decide_eq_true_iff]
  rfl

def renameAction (e : Q ≃ Fin n) (a : Action k Bool Q) : Action k Bool (Fin n) :=
  ⟨a.inputTape, a.workTapes, a.output, a.state.map e⟩

/-- An arbitrary upstream machine can be represented by an explicit finite table. -/
theorem table_exists (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin n) :
    ∃ t : Table k n, ∀ (w : List Bool) (i : ℕ),
      let U := machine (e M.q₀) t
      U.runFrom (U.initCfg w) i =
        Cfg.mapState (Option.map e) (M.runFrom (M.initCfg w) i) := by
  let f : Read k n → Action k Bool (Fin n) := fun a =>
    renameAction e (M.tr (e.symm a.1) a.2.1 a.2.2)
  let l : List (Read k n) := Finset.univ.toList
  let t : Table k n := l.map fun a => (a,f a)
  have lookup_f (a : Read k n) : lookup t a = f a := lookup_map f l a (by simp [l])
  refine ⟨t,?_⟩
  intro w i
  let U := machine (e M.q₀) t
  let lift : Cfg k Bool Q w → Cfg k Bool (Fin n) w := Cfg.mapState (Option.map e)
  have step (z : Cfg k Bool Q w) : U.step (lift z) = lift (M.step z) := by
    cases h : z.state with
    | none =>
      have h' : (lift z).state = none := by simp [lift,h]
      rw [MultiTapeTM.step_of_halt h', MultiTapeTM.step_of_halt h]
    | some q =>
      have h' : (lift z).state = some (e q) := by simp [lift,h]
      rw [MultiTapeTM.step_of_state h', MultiTapeTM.step_of_state h]
      simp only [U, machine, MultiTapeTM.tr_ofTr, lookup_f, f, Equiv.symm_apply_apply]
      rfl
  change U.step^[i] (U.initCfg w) = lift (M.step^[i] (M.initCfg w))
  induction i with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step]

theorem table_form : SatP ↔ ∃ p : Program, ∀ φ, check p φ = true := by
  rw [clock_form]
  constructor
  · rintro ⟨k,Q,hQ,M,c,d,h⟩
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin Q
    obtain ⟨t,ht⟩ := table_exists M e
    refine ⟨⟨k,n,e M.q₀,t,c,d⟩,fun φ => (check_spec ..).mpr ?_⟩
    rw [ht]
    have ok := h φ
    exact ⟨by simp only [Cfg.mapState_state,ok.1,Option.map_none],ok.2⟩
  · rintro ⟨⟨k,n,u,t,c,d⟩,h⟩
    exact ⟨k,Fin n,inferInstance,machine u t,c,d,fun φ => (check_spec ..).mp (h φ)⟩

def program (a : ℕ) : Program :=
  (Encodable.decode (α:=Program) a).getD ⟨0,1,0,[],0,0⟩
def index (p : Program) : ℕ := Encodable.encode p
theorem program_index (p : Program) : program (index p) = p := by
  simp [program,index,Encodable.encodek]

/-- This is the only matrix of natural numbers used by the proof experiments. -/
def test (a x : ℕ) : Bool := check (program a) (formula x)

theorem sat_normal : SatP ↔ ∃ a : ℕ, ∀ x : ℕ, test a x = true := by
  rw [table_form]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨index p,fun x => by rw [test,program_index]; exact h _⟩
  · rintro ⟨a,h⟩
    refine ⟨program a,?_⟩
    intro φ
    obtain ⟨x,rfl⟩ := formula_onto φ
    exact h x

theorem sep_normal : (¬ SatP) ↔ ∀ a : ℕ, ∃ x : ℕ, test a x = false := by
  simp [sat_normal]

#print axioms check_spec
#print axioms table_exists
#print axioms sat_normal
#print axioms sep_normal
end PNP
