import Excess

namespace Jump
open List HalfFamily Cone Cut JointGain TotalMin TailMin Excess
variable {V : Type} {ids : List V} {n h b : Nat} {f : V → Bits → Bool}

noncomputable def dropAt (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :=
  value ids n f b h - value ids n f b (h+1)

noncomputable def slack (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :=
  value ids n f b h + (ids.length-1)*h - Savings.separate ids n f

theorem slack_eq (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    slack ids n f b h + Savings.separate ids n f = value ids n f b h + (ids.length-1)*h :=
  Nat.sub_add_cancel (TotalMin.duplicate ..)

theorem drop_eq (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    dropAt ids n f b h + slack ids n f b (h+1) = ids.length-1 + slack ids n f b h := by
  have a := slack_eq ids n f b h
  have c := slack_eq ids n f b (h+1)
  have d : value ids n f b (h+1) ≤ value ids n f b h :=
    antitone (Nat.le_refl _) (Nat.le_succ _)
  rw [Nat.mul_succ] at c
  unfold dropAt
  omega

theorem upper (ne : ids ≠ []) (f : V → Bits → Bool) {u : Bits → Bool} (cap : solo n u ≤ h) :
    slack ids n f 1 h ≤ loss ids n f u + (ids.length-1)*(h-solo n u) := by
  have a := TotalMin.iff_le.mp (from_signal (ids:=ids) (f:=f) u cap)
  have c := balance ne n f u
  have l := slack_eq ids n f 1 h
  rw [Nat.mul_sub]
  omega

theorem minimum (ne : ids ≠ []) (n : Nat) (f : V → Bits → Bool) (h : Nat) :
    ∃ u, solo n u ≤ h ∧ slack ids n f 1 h =
      loss ids n f u + (ids.length-1)*(h-solo n u) := by
  obtain ⟨u,cap,eq⟩ := choose_min ids n f h
  have c := balance ne n f u
  have l := slack_eq ids n f 1 h
  have s := Nat.mul_le_mul_left (ids.length-1) cap
  refine ⟨u,cap,?_⟩
  rw [Nat.mul_sub]
  omega

/-- The elementary duplication bound is tight exactly when there is a
    common one-bit split of optimal scalar implementations at this size. -/
theorem tight_iff (many : 2 ≤ ids.length) :
    slack ids n f 1 h = 0 ↔ Tight ids n f h := by
  have ne : ids ≠ [] := length_pos_iff.mp (by omega)
  constructor
  · intro eq
    obtain ⟨u,cap,t⟩ := minimum ne n f h
    have mul : (ids.length-1)*(h-solo n u) = 0 := by omega
    have z := (Nat.mul_eq_zero.mp mul).resolve_left (by omega)
    exact ⟨u,by omega,(free_iff ..).mp (by omega)⟩
  · rintro ⟨u,e,l⟩
    have s := upper ne f (Nat.le_of_eq e)
    rw [(free_iff ..).mpr l,e,Nat.sub_self,Nat.mul_zero] at s
    omega

theorem exact_size {u : Bits → Bool} (pos : 0 < dropAt ids n f 1 h)
    (cap : solo n u ≤ h+1) (ok : charge ids n f u = value ids n f 1 (h+1)) :
    solo n u = h+1 := by
  by_cases small : solo n u ≤ h
  · have r := TotalMin.iff_le.mp (from_signal (ids:=ids) (f:=f) u small)
    unfold dropAt at pos
    omega
  · omega

/-- Necessary and sufficient condition for any positive jump, using only
    minima for individual truth tables and their one-bit completions.
    In particular, the criterion contains no joint circuit minimum. -/
theorem criterion (ne : ids ≠ []) {j : Nat} (pos : 0 < j) :
    j ≤ dropAt ids n f 1 h ↔
      ∃ u, solo n u = h+1 ∧ ∀ v, solo n v ≤ h →
        loss ids n f u + j ≤ loss ids n f v + (ids.length-1)*(h+1-solo n v) := by
  constructor
  · intro large
    obtain ⟨u,c,e⟩ := choose_min ids n f (h+1)
    have size := exact_size (Nat.lt_of_lt_of_le pos large) c e
    refine ⟨u,size,?_⟩
    intro v le
    have prev := TotalMin.iff_le.mp (from_signal (ids:=ids) (f:=f) v le)
    have a := balance ne n f u
    have d := balance ne n f v
    rw [size] at a
    rw [Nat.mul_sub]
    unfold dropAt at large
    omega
  · rintro ⟨u,eq,hyp⟩
    obtain ⟨v,le,e⟩ := choose_min ids n f h
    have c := hyp v le
    have next := TotalMin.iff_le.mp (from_signal (ids:=ids) (f:=f) u (Nat.le_of_eq eq))
    have a := balance ne n f u
    have d := balance ne n f v
    have m := Nat.mul_le_mul_left (ids.length-1) (show solo n v ≤ h+1 by omega)
    rw [eq] at a
    rw [Nat.mul_sub] at c
    unfold dropAt
    omega

theorem exceeds_iff (ne : ids ≠ []) :
    ids.length-1 < dropAt ids n f 1 h ↔
      ∃ u, solo n u = h+1 ∧ loss ids n f u < slack ids n f 1 h := by
  have jump := drop_eq ids n f 1 h
  constructor
  · intro big
    obtain ⟨u,c,e⟩ := choose_min ids n f (h+1)
    have size := exact_size (by omega : 0 < dropAt ids n f 1 h) c e
    have s := slack_eq ids n f 1 (h+1)
    have a := balance ne n f u
    rw [size] at a
    exact ⟨u,size,by omega⟩
  · rintro ⟨u,eq,lt⟩
    have a := upper ne f (Nat.le_of_eq eq)
    rw [eq,Nat.sub_self,Nat.mul_zero] at a
    omega

theorem close_gap (many : 2 ≤ ids.length) (now : Tight ids n f (h+1)) :
    ids.length-1 < dropAt ids n f 1 h ↔ ¬ Tight ids n f h := by
  have l := drop_eq ids n f 1 h
  rw [(tight_iff many).mpr now] at l
  rw [← tight_iff many]
  omega

end Jump
