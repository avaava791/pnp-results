import TotalMin
import TailTable

/- A single shared bit. The scalar problems can be considered independently
   once a candidate bit has been fixed. An unobserved row is a don't-care. -/
namespace Excess
open List HalfFamily Cone Cut JointGain TotalMin TailMin
variable {V : Type} {ids : List V} {n h t : Nat} {f : V → Bits → Bool}

noncomputable def charge (ids : List V) (n : Nat) (f : V → Bits → Bool) (u : Bits → Bool) :=
  solo n u + (ids.map fun i => fee n u (f i)).sum

noncomputable def extra (n : Nat) (u a : Bits → Bool) :=
  solo n u + fee n u a - solo n a

noncomputable def loss (ids : List V) (n : Nat) (f : V → Bits → Bool) (u : Bits → Bool) :=
  (ids.map fun i => extra n u (f i)).sum

def Tight (ids : List V) (n : Nat) (f : V → Bits → Bool) (h : Nat) :=
  ∃ u, solo n u = h ∧ ∀ i ∈ ids, solo n (f i) = solo n u + fee n u (f i)

theorem same (n : Nat) (f : V → Bits → Bool) (i : V) :
    Savings.solo n f i = solo n (f i) := by
  apply Nat.le_antisymm
  · obtain ⟨E,l,v⟩ := solo_optimal n (f i)
    apply GateMinimum.fits_iff.mp
    exact ⟨E.gates,fun _ => E.out,Nat.le_of_eq l,fun x hx j hj =>
      by obtain rfl := mem_singleton.mp hj;exact v x hx⟩
  · obtain ⟨gs,out,l,v⟩ := GateMinimum.optimal [i] n f
    have e := solo_le (n:=n) (D:=⟨gs,out i⟩) (f:=f i) (fun x hx => v x hx i mem_cons_self)
    exact Nat.le_trans e (Nat.le_of_eq l)

theorem from_signal (u : Bits → Bool) (cap : solo n u ≤ h) :
    WithCap ids n f 1 h (charge ids n f u) := by
  obtain ⟨E,l,v⟩ := solo_optimal n u
  let D (i : V) := Classical.choose (optimal n u (f i))
  have d (i : V) := Classical.choose_spec (optimal n u (f i))
  let P : Plan V := ⟨E.gates,[E.out],D⟩
  refine ⟨P,Nat.le_refl _,Nat.le_trans (Nat.le_of_eq l) cap,?_,?_⟩
  · unfold cost charge
    exact Nat.add_le_add (Nat.le_of_eq l) (Inline.sum_le (fun i _ => Nat.le_of_eq (d i).1))
  · intro x hx i _
    change eval (D i) x [eval E x []] = _
    rw [v x hx]
    exact (d i).2 x hx

theorem factor :
    WithCap ids n f 1 h t ↔ ∃ u, solo n u ≤ h ∧ charge ids n f u ≤ t := by
  constructor
  · rintro ⟨P,w,c,l,ok⟩
    let g := fun i => (P.localD i).gates.length
    have can : Front.Can ids n f 1 g P.gates.length :=
      ⟨P,w,Nat.le_refl _,fun _ _ => Nat.le_refl _,ok⟩
    obtain ⟨E,le,each⟩ := Front.one_bank can
    let u := fun x => eval E x []
    have a := Nat.le_trans (solo_le (n:=n) (D:=E) (f:=u) (fun _ _ => rfl)) le
    refine ⟨u,Nat.le_trans a c,Nat.le_trans ?_ l⟩
    exact Nat.add_le_add a (Inline.sum_le (fun i hi => TailMin.iff_le.mp (each i hi)))
  · rintro ⟨u,c,l⟩
    exact TotalMin.relax (from_signal u c) (Nat.le_refl _) (Nat.le_refl _) l

theorem choose_min (ids : List V) (n : Nat) (f : V → Bits → Bool) (h : Nat) :
    ∃ u, solo n u ≤ h ∧ charge ids n f u = value ids n f 1 h := by
  obtain ⟨u,c,l⟩ := factor.mp (TotalMin.iff_le.mpr (Nat.le_refl (value ids n f 1 h)))
  exact ⟨u,c,Nat.le_antisymm l (TotalMin.iff_le.mp (from_signal u c))⟩

theorem account (ids : List V) (n : Nat) (f : V → Bits → Bool) (u : Bits → Bool) :
    Savings.separate ids n f + loss ids n f u =
      ids.length * solo n u + (ids.map fun i => fee n u (f i)).sum := by
  unfold Savings.separate loss
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [map_cons,sum_cons,length_cons,same n f i,Nat.succ_mul]
    have a := lower n u (f i)
    unfold extra at *
    omega

theorem balance (ne : ids ≠ []) (n : Nat) (f : V → Bits → Bool) (u : Bits → Bool) :
    charge ids n f u + (ids.length-1)*solo n u = Savings.separate ids n f + loss ids n f u := by
  rw [account,charge]
  have l := length_pos_iff.mpr ne
  have e := Nat.succ_mul (ids.length-1) (solo n u)
  rw [show (ids.length-1).succ = ids.length by omega] at e
  omega

theorem free_iff (ids : List V) (n : Nat) (f : V → Bits → Bool) (u : Bits → Bool) :
    loss ids n f u = 0 ↔ ∀ i ∈ ids, solo n (f i) = solo n u + fee n u (f i) := by
  unfold loss
  induction ids with
  | nil => simp
  | cons i ids ih =>
    have hv := lower n u (f i)
    have e : extra n u (f i) = 0 ↔ solo n (f i) = solo n u + fee n u (f i) := by
      unfold extra;omega
    simp only [map_cons,sum_cons,Nat.add_eq_zero_iff,forall_mem_cons,e,ih]

end Excess
