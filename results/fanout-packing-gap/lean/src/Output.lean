module
public import Update

/- Iterate the numerical rule. This module makes no assertion about the
   existence of a particular row at the output of an arbitrary circuit. -/
@[expose] public section
namespace Upper

-- Rows arrive in decreasing order of their old cost. A local price strictly
-- above the number already accepted gives a true row and a zero payment.
def schedule : Nat → List (Nat × Nat) → List Row
  | _, [] => []
  | n, (d,c)::xs =>
    if n < c then ⟨d,true,0⟩ :: schedule (n+1) xs
    else ⟨d,false,c⟩ :: schedule n xs

theorem schedule_ok (xs : List (Nat × Nat)) (n : Nat) :
    Legal n (schedule n xs) ∧ (schedule n xs).map Row.old = xs.map Prod.fst := by
  induction xs generalizing n with
  | nil => exact ⟨True.intro,rfl⟩
  | cons x xs ih =>
    obtain ⟨d,c⟩ := x
    rw [schedule]
    split
    · simp [Legal,(ih (n+1)).1,(ih (n+1)).2]
    · simp [Legal,(ih n).1,(ih n).2]; omega

inductive Run (p : Nat) : Nat → List Nat → Prop
  | start : Run p 0 (List.replicate p 0)
  | step {m : Nat} {rs : List Row} {ys : List Nat}
      (prior : Run p m (rs.map Row.old)) (ok : Legal 0 rs)
      (perm : (rs.map Row.next).Perm ys) (sorted : Desc ys) : Run p (m+1) ys

private theorem initial_order (p : Nat) : Desc (List.replicate p 0) := by
  induction p with
  | zero => simp [Desc]
  | succ p ih =>
    rw [List.replicate_succ]
    exact List.pairwise_cons.mpr ⟨fun a h => by
      have eq : a = 0 := (List.mem_replicate.mp h).2
      exact Nat.le_of_eq eq, ih⟩

private theorem initial_bound (p : Nat) :
    PrefixBound p (cap p 0) (List.replicate p 0) := by
  intro h le
  rw [List.length_replicate] at le
  rw [List.take_replicate,Nat.min_eq_left le]
  have sum : (List.replicate h 0).sum = (0 : Nat) := by
    induction h with
    | zero => rfl
    | succ h ih => simp [List.replicate_succ,ih (by omega)]
  simp only [sum,cap,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
  have := Nat.mul_le_mul_left (p*h) le
  grind

variable {p m i : Nat} {xs : List Nat}

theorem advance (run : Run p m xs) (prices : List (Nat × Nat))
    (same : prices.map Prod.fst = xs) :
    let rs := schedule 0 prices
    ∃ ys, (rs.map Row.next).Perm ys ∧ Run p (m+1) ys := by
  let cmp := fun a b : Nat => decide (a ≥ b)
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp,decide_eq_true_eq]
    omega
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    omega
  let zs := (schedule 0 prices).map Row.next
  have perm := (List.mergeSort_perm zs cmp).symm
  have order : Desc (zs.mergeSort cmp) := by
    simpa only [Desc,cmp,decide_eq_true_eq] using List.pairwise_mergeSort trans total zs
  obtain ⟨ok,old⟩ := schedule_ok prices 0
  rw [← same,←old] at run
  exact ⟨_,perm,Run.step run ok perm order⟩

theorem invariant (run : Run p m xs) :
    xs.length = p ∧ Desc xs ∧ PrefixBound p (cap p m) xs := by
  induction run with
  | start => exact ⟨List.length_replicate,initial_order p,initial_bound p⟩
  | step _ ok perm sorted ih =>
    obtain ⟨n,ord,bound⟩ := ih
    rw [List.length_map] at n
    have size := perm.length_eq
    rw [List.length_map,n] at size
    exact ⟨size.symm,sorted,update n ord bound ok perm⟩

theorem strict_prefix (run : Run p (m+1) xs) (h : Nat) (pos : 0 < h) (lt : h < p) :
    p * ((xs.take h).sum + h*h) < cap p (m+1) * h := by
  have size := (invariant run).1
  cases run with
  | step prior ok perm _ =>
    obtain ⟨_,ord,bound⟩ := invariant prior
    exact update_strict ord bound ok perm (by omega) pos lt

theorem lower_sum (ord : Desc xs) (i : Nat) (hi : i < xs.length) :
    (i+1) * xs[i] ≤ (xs.take (i+1)).sum := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ord
    cases i with
    | zero => simp
    | succ i =>
      have small : i < xs.length := by simpa using hi
      have d := before xs[i] (List.getElem_mem small)
      have e := ih tail i small
      simp only [List.getElem_cons_succ,List.take_succ_cons,List.sum_cons]
      rw [Nat.succ_mul]
      omega

theorem position (run : Run p m xs) (i : Nat) (hi : i < xs.length) :
    p * (xs[i]+(i+1)) ≤ cap p m := by
  obtain ⟨_,ord,bound⟩ := invariant run
  have sum := lower_sum ord i hi
  have rhs := bound (i+1) hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  apply Nat.le_trans _ rhs
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_comm xs[i]]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right sum _)

theorem strict_position (run : Run p (m+1) xs) (i : Nat) (hi : i < xs.length)
    (proper : i+1 < p) : p * (xs[i]+(i+1)) < cap p (m+1) := by
  have sum := lower_sum (invariant run).2.1 i hi
  have rhs := strict_prefix run (i+1) (Nat.succ_pos _) proper
  apply Nat.lt_of_mul_lt_mul_right (a:=i+1)
  apply Nat.lt_of_le_of_lt _ rhs
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_comm xs[i]]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right sum _)

-- Lean positions start at zero. The hypothesis c ≤ i corresponds to
-- failure at the (i+1)-st position of the output ordering test.
theorem output_bound (run : Run p m xs) (i : Nat) (hi : i < xs.length)
    (c : Nat) (stop : c ≤ i) :
    xs[i] + c ≤ (p-1) + m * H p / p := by
  have size := (invariant run).1
  have pos : 0 < p := by omega
  have est := position run i hi
  unfold cap at est
  have goal : xs[i] + (i+1) ≤ p + m * H p / p := by
    rw [←Nat.mul_add_div pos]
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [Nat.mul_comm (xs[i]+(i+1))]
  omega

#print axioms schedule_ok
#print axioms advance
#print axioms invariant
#print axioms strict_prefix
#print axioms position
#print axioms strict_position
#print axioms output_bound

end Upper
