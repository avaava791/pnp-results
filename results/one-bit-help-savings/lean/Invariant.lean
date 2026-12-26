import Front
import ViewCode

namespace Front
open List HalfFamily Cone Cut
variable {V : Type} {ids : List V} {n b h : Nat} {g : V → Nat} {f : V → Bits → Bool}

theorem minimum_exists (cap : ∃ h, Can ids n f b g h) :
    ∃ h, Can ids n f b g h ∧ ∀ k, Can ids n f b g k → h ≤ k := by
  obtain ⟨k,hk⟩ := cap
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases better : ∃ j, j < k ∧ Can ids n f b g j
    · obtain ⟨j,lt,ok⟩ := better
      exact ih j lt ok
    exact ⟨k,hk,fun j hj => Nat.le_of_not_lt (fun l => better ⟨j,l,hj⟩)⟩

noncomputable section
open scoped Classical

/-- Minimum shared gate count at externally set private budgets and
    port cap. Infeasibility is distinct from a zero-gate realization. -/
def costAt (ids : List V) (n : Nat) (f : V → Bits → Bool) (b : Nat) (g : V → Nat) :
    Option Nat :=
  if cap : ∃ h, Can ids n f b g h then some (Classical.choose (minimum_exists cap))
  else none

theorem exact (k : Nat) :
    costAt ids n f b g = some k ↔ (∀ h, Can ids n f b g h ↔ k ≤ h) := by
  unfold costAt
  split
  · rename_i yes
    obtain ⟨valid,lo⟩ := Classical.choose_spec (minimum_exists yes)
    rw [Option.some.injEq]
    constructor
    · intro eq h
      subst k
      exact ⟨lo h,fun l => relax valid (Nat.le_refl _) l⟩
    · intro test
      exact Nat.le_antisymm (lo k ((test k).mpr (Nat.le_refl _))) ((test _).mp valid)
  · rename_i no
    constructor
    · intro bad
      contradiction
    · intro test
      exact False.elim (no ⟨k,(test k).mpr (Nat.le_refl _)⟩)

theorem infeasible :
    costAt ids n f b g = none ↔ ¬∃ k, Can ids n f b g k := by
  unfold costAt
  split <;> simp_all

theorem unchanged {r : V → Bits → Bool} (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x) :
    costAt ids n f b g = costAt ids n r b g := by
  cases e : costAt ids n f b g with
  | none =>
    apply Eq.symm
    exact infeasible.mpr (fun ⟨k,cap⟩ => infeasible.mp e ⟨k,(ext same).mpr cap⟩)
  | some k =>
    apply Eq.symm
    exact (exact k).mpr (fun j => (ext same).symm.trans ((exact k).mp e j))

/-- Actual equality only. No constraints are imposed on the decoder
    at messages that do not match the input. -/
theorem guards (P : Plan V) (own : V → List Nat) :
    costAt ids n (ViewCode.output (Guards.guarded P own)) b g =
      costAt ids n (ViewCode.output P) b g :=
  unchanged (fun x _ i _ => Guards.actual P own i x)

def funOf (gs : List Gate) (out : V → Wire) (i : V) (x : Bits) :=
  Cone.read x [] (run x [] gs) (out i)

theorem padding [DecidableEq V] (gs : List Gate) (out : V → Wire)
    (nd : ids.Nodup) (hk : 2 ≤ ids.length) :
    ∃ (gs' : List Gate) (out' : V → Wire),
      gs'.length = gs.length + ids.length + 1 ∧ ids.length ≤ DAG.width gs' out' ids ∧
      ∀ n b g, costAt ids n (funOf gs' out') b g = costAt ids n (funOf gs out) b g := by
  obtain ⟨gs',out',len,width,same⟩ := Padding.padding gs out ids nd hk
  exact ⟨gs',out',len,width,fun _ _ _ => unchanged (fun x _ i hi => same x i hi)⟩

theorem from_dag [DecidableEq V] (gs : List Gate) (out : V → Wire)
    (ok : DAG.Computes gs out ids n f) (nd : ids.Nodup) :
    let P := Label.plan gs out ids
    let q := fun i => (P.localD i).gates.length
    ∃ k, costAt ids n f P.out.length q = some k ∧ k + (ids.map q).sum ≤ gs.length := by
  obtain ⟨sz,_,valid⟩ := DAG.transfer nd ok
  let P := Label.plan gs out ids
  let q := fun i => (P.localD i).gates.length
  have can : Can ids n f P.out.length q P.gates.length :=
    ⟨P,Nat.le_refl _,Nat.le_refl _,fun _ _ => Nat.le_refl _,valid⟩
  cases e : costAt ids n f P.out.length q with
  | none => exact False.elim (infeasible.mp e ⟨_,can⟩)
  | some k =>
    refine ⟨k,e,?_⟩
    rw [← sz]
    exact Nat.add_le_add_right (((exact k).mp e _).mp can) _

end

theorem forget (c : Can ids n f b g h) : Budget.Can ids n f g h := by
  obtain ⟨P,_,cost,privateCost,ok⟩ := c
  exact ⟨P,ok,privateCost,cost⟩

/-- A zero-port circuit may be given one constant false port. -/
theorem one_bank (c : Can ids n f 1 g h) :
    ∃ E : Circuit, E.gates.length ≤ h ∧ ∀ i ∈ ids,
      ∃ D : Circuit, D.gates.length ≤ g i ∧
        ∀ x ∈ cube n, eval D x [eval E x []] = f i x := by
  obtain ⟨P,width,cost,privateCost,ok⟩ := c
  refine ⟨⟨P.gates,P.out.headD (.fixed false)⟩,cost,fun i hi => ⟨P.localD i,privateCost i hi,?_⟩⟩
  intro x hx
  rw [← ok x hx i hi]
  unfold enc Bank.encode
  cases e : P.out with
  | nil =>
    apply Budget.trace_joint _ [(P.localD i).out] _ _ _ _ _ _ mem_cons_self
    intro w _
    cases w with
    | message j => cases j <;> rfl
    | _ => rfl
  | cons w ws =>
    rw [e,length_cons] at width
    have no : ws = [] := length_eq_zero_iff.mp (by omega)
    subst ws
    rfl

end Front
