import DAG
import Restrict

/- A limitation of the automatic width. With k >= 2 outputs, k+1 new
   gates can force width >= k without changing any output. All new gates
   have a path to a designated output. Their second input is ignored by
   the Boolean function but contributes a structural wire demand. -/
namespace Padding
open List Cone Label

/-- The newest gate relays output 1 and also reads the relay of 0. -/
def top : Gate := ⟨fun a _ => a,.gate 1,.gate 0⟩

/-- Each relay receives the value of the original wire as first argument
    and the next relay, when present, as the second. -/
def relay (w : Wire) (k : Nat) : Gate :=
  ⟨fun a _ => a,Restrict.shift k w,if k = 0 then .fixed false else .gate 0⟩

def chain : List Wire → List Gate → List Gate
  | [], gs => gs
  | w :: ws, gs => relay w ws.length :: chain ws gs

theorem chain_length (ws : List Wire) (gs : List Gate) :
    (chain ws gs).length = ws.length + gs.length := by
  induction ws with
  | nil => simp [chain]
  | cons w ws ih => simp [chain,ih,Nat.succ_add]

theorem chain_run (ws : List Wire) (gs : List Gate) (x : List Bool) :
    run x [] (chain ws gs) = Bank.encode gs ws x ++ run x [] gs := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h := Restrict.shift_read x (run x [] gs) (Bank.encode gs ws x) w
    rw [show (Bank.encode gs ws x).length = ws.length from length_map _] at h
    rw [chain,run,ih]
    exact congrArg (fun b => b :: (Bank.encode gs ws x ++ run x [] gs)) h

def slot (d : Nat) := if d = 1 then 0 else d+1

theorem top_value (gs : List Gate) (x : List Bool) (d : Nat) :
    Cone.read x [] (run x [] (top :: gs)) (.gate (slot d)) =
      (run x [] gs)[d]?.getD false := by
  unfold slot
  split
  · subst d; rfl
  · rfl

variable {V : Type} [DecidableEq V]

def gates (gs : List Gate) (out : V → Wire) (ids : List V) :=
  top :: chain (ids.map out) gs

def target (ids : List V) (i : V) : Wire := .gate (slot (ids.idxOf i))

omit [DecidableEq V] in
theorem size (gs : List Gate) (out : V → Wire) (ids : List V) :
    (gates gs out ids).length = gs.length + ids.length + 1 := by
  rw [gates,length_cons,chain_length,length_map,Nat.add_comm ids.length gs.length]

theorem same (gs : List Gate) (out : V → Wire) (ids : List V)
    (x : List Bool) (i : V) (hi : i ∈ ids) :
    Cone.read x [] (run x [] (gates gs out ids)) (target ids i) =
      Cone.read x [] (run x [] gs) (out i) := by
  have lt := idxOf_lt_length_of_mem hi
  have small : ids.idxOf i < (Bank.encode gs (ids.map out) x).length := by
    simpa [Bank.encode] using lt
  rw [gates,target,top_value,chain_run,getElem?_append_left small]
  rw [Bank.encode,getElem?_map,getElem?_map,getElem?_eq_getElem lt,getElem_idxOf lt]
  rfl

/-- A conflict between two distinct demands rules out a private owner. -/
theorem conflict (rs : List (Option V)) (mix : ∃ a ∈ rs, ∃ b ∈ rs, a ≠ b) :
    owner rs = none := by
  obtain ⟨a,ha,b,hb,ne⟩ := mix
  cases h : owner rs with
  | none => rfl
  | some i =>
    have all := ((owner_iff _ i).mp h).2
    exact False.elim (ne ((all a ha).trans (all b hb).symm))

/-- A private demand at each relay plus two distinct demands at the
    first suffice. Once a relay is shared it adds a shared demand for
    the next relay, so all relays become boundary ports. -/
theorem chain_width (ws : List Wire) (gs : List Gate) (rs : Requests V)
    (direct : ∀ d < ws.length, ∃ i, some i ∈ rs d)
    (mix : ws ≠ [] → ∃ a ∈ rs 0, ∃ b ∈ rs 0, a ≠ b) :
    ws.length ≤ (scan (chain ws gs) rs).countP Split.exposed := by
  induction ws generalizing rs with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    let g := relay w ws.length
    have shared := conflict (rs 0) (mix (by simp))
    have pub := (exposed_iff g (rs 0)).mpr ⟨shared,direct 0 (by simp)⟩
    have old : ∀ d < ws.length, ∃ i, some i ∈ advance rs none g d := by
      intro d hd
      obtain ⟨i,hi⟩ := direct (d+1) (by simpa using hd)
      exact ⟨i,(advance_mem _ _ _ _ _).mpr (Or.inr hi)⟩
    have next : ws ≠ [] → ∃ a ∈ advance rs none g 0, ∃ b ∈ advance rs none g 0, a ≠ b := by
      intro ne
      have nz : ws.length ≠ 0 := fun e => ne (length_eq_zero_iff.mp e)
      have right : g.right = .gate 0 := by simp [g,relay,nz]
      have demand : none ∈ advance rs none g 0 :=
        (advance_mem _ _ _ _ _).mpr (Or.inl ⟨Or.inr right,rfl⟩)
      obtain ⟨i,hi⟩ := old 0 (by omega)
      exact ⟨none,demand,some i,hi,by simp⟩
    have le := ih (advance rs none g) old next
    rw [chain,scan,countP_cons,length_cons]
    have tag : (mark g (rs 0)).owner = none := shared
    change ws.length + 1 ≤
      (scan (chain ws gs) (advance rs (mark g (rs 0)).owner g)).countP Split.exposed +
      if Split.exposed (mark g (rs 0)) then 1 else 0
    rw [tag,ite_eq_left pub]
    exact Nat.succ_le_succ le

theorem request (ids : List V) (nd : ids.Nodup) (d : Nat) (hd : d < ids.length) :
    some ids[d] ∈ initial (target ids) ids (slot d) := by
  have eq : target ids ids[d] = .gate (slot d) := by
    rw [target,nd.idxOf_getElem d hd]
  exact mem_map.mpr ⟨ids[d],mem_filter.mpr ⟨getElem_mem hd,decide_eq_true eq⟩,rfl⟩

/-- Only output 1 reads the newest gate. -/
theorem leader (ids : List V) (nd : ids.Nodup) (hk : 2 ≤ ids.length) :
    owner (initial (target ids) ids 0) = some ids[1] := by
  apply (owner_iff _ _).mpr
  refine ⟨request ids nd 1 hk,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  obtain ⟨mem,h⟩ := mem_filter.mp hi
  have hz : slot (ids.idxOf i) = 0 := Wire.gate.inj (of_decide_eq_true h)
  have pos : ids.idxOf i = 1 := by unfold slot at hz; split at hz <;> omega
  have chosen := getElem_idxOf (idxOf_lt_length_of_mem mem)
  exact congrArg some (chosen.symm.trans (nd.getElem_inj.mpr pos))

theorem width (gs : List Gate) (out : V → Wire) (ids : List V)
    (nd : ids.Nodup) (hk : 2 ≤ ids.length) :
    ids.length ≤ DAG.width (gates gs out ids) (target ids) ids := by
  let rs := initial (target ids) ids
  let after := advance rs (some ids[1]) top
  have demand0 : some ids[1] ∈ after 0 :=
    (advance_mem _ _ _ _ _).mpr (Or.inl ⟨Or.inr rfl,rfl⟩)
  have demand1 : some ids[1] ∈ after 1 :=
    (advance_mem _ _ _ _ _).mpr (Or.inl ⟨Or.inl rfl,rfl⟩)
  have direct : ∀ d < (ids.map out).length, ∃ i, some i ∈ after d := by
    intro d hd
    rw [length_map] at hd
    by_cases h : d = 1
    · subst d; exact ⟨_,demand1⟩
    have prev := request ids nd d hd
    rw [slot,ite_eq_right h] at prev
    exact ⟨_,(advance_mem _ _ _ _ _).mpr (Or.inr prev)⟩
  have first : some ids[0] ∈ after 0 :=
    (advance_mem _ _ _ _ _).mpr (Or.inr (request ids nd 0 (by omega)))
  have diff : some ids[0] ≠ some ids[1] := by
    intro eq
    have bad : 0 = 1 := nd.getElem_inj.mp (Option.some.inj eq)
    contradiction
  have le := chain_width (ids.map out) gs after direct (fun _ =>
    ⟨_,first,_,demand0,diff⟩)
  rw [length_map] at le
  have who : (mark top (rs 0)).owner = some ids[1] := leader ids nd hk
  change ids.length ≤ (scan (top :: chain (ids.map out) gs) rs).countP Split.exposed
  rw [scan,countP_cons,who]
  exact Nat.le_trans le (Nat.le_add_right _ _)

/-- Every k-output DAG, k >= 2, has an equivalent DAG with exactly
    k+1 extra gates and automatic width at least k. -/
theorem padding (gs : List Gate) (out : V → Wire) (ids : List V)
    (nd : ids.Nodup) (hk : 2 ≤ ids.length) :
    ∃ (gs' : List Gate) (out' : V → Wire),
      gs'.length = gs.length + ids.length + 1 ∧
      ids.length ≤ DAG.width gs' out' ids ∧
      ∀ x : List Bool, ∀ i ∈ ids,
        Cone.read x [] (run x [] gs') (out' i) = Cone.read x [] (run x [] gs) (out i) :=
  ⟨gates gs out ids,target ids,size gs out ids,width gs out ids nd hk,same gs out ids⟩

theorem computes (gs : List Gate) (out : V → Wire) (ids : List V)
    (nd : ids.Nodup) (hk : 2 ≤ ids.length) (n : Nat) (f : V → List Bool → Bool)
    (ok : DAG.Computes gs out ids n f) :
    ∃ (gs' : List Gate) (out' : V → Wire),
      gs'.length = gs.length + ids.length + 1 ∧
      ids.length ≤ DAG.width gs' out' ids ∧ DAG.Computes gs' out' ids n f := by
  obtain ⟨gs',out',len,big,eq⟩ := padding gs out ids nd hk
  exact ⟨gs',out',len,big,fun x hx i hi => (eq x i hi).trans (ok x hx i hi)⟩

end Padding
