import DeltaBlock

/- Keep the input map throughout parity splitting. Thus the same
   lower bound holds for every order in which a block can be split. -/
namespace DeltaExpand
open List HalfFamily Cone DeltaCore DeltaBlock LiftMap LiftWeight TailMin Aggregate

inductive Path : Nat → Nat → (Nat → Nat) → (Bits → Bits) → Prop where
  | done {n w} (ones : ∀ i < n, w i = 1) : Path n 0 w id
  | splitAt {n k w P a} (ha : a < n) (wa : 1 < w a)
      (next : Path (n+1) k (LiftWeight.split a w) P) :
      Path n (k+1) w (fun x => merge n a (P x))

variable {n k H R : Nat} {w : Nat → Nat} {P : Bits → Bits}

theorem exists_path (hw : ∀ i < n, 1 ≤ w i) (sum : total n w = n+k) :
    ∃ P, Path n k w P := by
  induction k generalizing n w with
  | zero =>
    refine ⟨id,.done ?_⟩
    intro a ha
    have low := hw a ha
    apply Nat.le_antisymm _ low
    apply Nat.le_of_not_gt
    intro fail
    have t : total n (fun i => (if i = a then 1 else 0) + 1) ≤ total n w := by
      apply total_mono
      intro i hi
      by_cases e : i = a
      · subst i; simp; omega
      · simpa [e] using hw i hi
    rw [total_at _ (fun _ => 1) ha,uniform,Nat.mul_one] at t
    omega
  | succ k ih =>
    obtain ⟨a,ha,wa⟩ : ∃ a < n, 1 < w a := by
      apply Classical.byContradiction
      intro no
      have s : total n w ≤ total n (fun _ => 1) :=
        total_mono (fun i h => Nat.le_of_not_gt (fun e => no ⟨i,h,e⟩))
      rw [uniform,Nat.mul_one] at s
      omega
    have hw' : ∀ i < n+1, 1 ≤ LiftWeight.split a w i := by
      intro i hi
      cases i with
      | zero => exact Nat.le_refl _
      | succ i =>
        by_cases e : i = a
        · subst i;simp [LiftWeight.split];omega
        · simpa [LiftWeight.split,e] using hw i (by omega)
    obtain ⟨P,path⟩ := ih hw' (by rw [split_total n a w ha wa,sum];omega)
    exact ⟨_,.splitAt ha wa path⟩

theorem blocks (p : Path n k w P) : Blocks n (n+k) w P := by
  induction p with
  | @done n w one =>
    refine ⟨fun _ h => h,fun i hi => ?_⟩
    rw [one _ hi];exact raw i
  | @splitAt n k w P a ha wa next ih =>
    refine ⟨fun x _ => (cube_mem _ _).mpr (merge_len ..),fun i hi => ?_⟩
    have u := ih.2 (i+1) (by omega)
    simp only [LiftWeight.split,pack] at u
    simp only [pack,look hi]
    by_cases e : i = a
    · subst i
      have v := ih.2 0 (by omega)
      simp only [LiftWeight.split,pack] at v
      simp only [ite_true] at u ⊢
      have both := Aggregate.join v u Bool.xor
      rwa [show 1-1+(w a-1-1)+1=w a-1 by omega] at both
    · simp only [ite_eq_right e] at u ⊢;exact u

theorem transfer (p : Path n k w P) (pos : 0 < H) (f : Bits → Bool)
    (hard : ∀ V, LiftWeight.cost n w V < R → Robust n H f V) :
    ∀ W, LiftWeight.count (n+k) W < R → Robust (n+k) (H+k) (fun x => f (P x)) W := by
  induction p generalizing H f with
  | @done n w one =>
    intro W lt
    have l : LiftWeight.cost n w W ≤ LiftWeight.cost n (fun _ => 1) W := by
      apply total_mono
      intro i hi
      rw [one _ hi];exact Nat.le_refl _
    rw [uniform_cost,Nat.mul_one] at l
    exact hard _ (Nat.lt_of_le_of_lt l lt)
  | @splitAt n k w P a ha wa next ih =>
    rw [show n+(k+1) = n+1+k by omega,show H+(k+1) = H+1+k by omega]
    apply ih (H:=H+1) (by omega) (fun x => f (merge n a x))
    intro W l
    exact LiftStep.split_robust pos ha W
      (hard _ (Nat.lt_of_le_of_lt (split_cost n a w ha wa W) l))

theorem price (p : Path n k w P) (f : Bits → Bool) :
    solo (n+k) (fun x => f (P x)) ≤ solo n f + k := by
  induction p generalizing f with
  | done => exact Nat.le_refl _
  | @splitAt n k w P a ha wa next ih =>
    rw [show n+(k+1) = n+1+k by omega,show solo n f+(k+1) = solo n f+1+k by omega]
    exact Nat.le_trans (ih (fun x => f (merge n a x)))
      (Nat.add_le_add_right (LiftMap.cost n a f) k)

theorem family (p : Path n k w P) (pos : 0 < H) (f : Bits → Bool) (upper : solo n f ≤ H)
    (hard : ∀ V, LiftWeight.cost n w V < R → Robust n H f V) (lo : 0 < R) (hi : R ≤ H+k) :
    solo (n+k) (fun x => f (P x)) = H+k ∧
    ∀ E, solo (n+k) E < H+k → R ≤ fee (n+k) E (fun x => f (P x)) := by
  obtain ⟨sz,good⟩ := LiftDecoder.lower lo hi
    (Nat.le_trans (price p f) (Nat.add_le_add_right upper k)) (transfer p pos f hard)
  exact ⟨sz,fun E sm => good _ _ sm
    (LimitRate.one_iff.mpr ⟨E,Nat.le_refl _,Nat.le_refl _⟩)⟩

end DeltaExpand
