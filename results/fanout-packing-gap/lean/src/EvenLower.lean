module
public import Resource
@[expose] public section

namespace Lower
open Enumeration LocalTree Tree Profile
open scoped Classical

variable {k p r b : Nat}

/-- Adjoin n independent private input leaves as alternatives at the output. -/
def extra (t : Tree) : Nat → Tree
  | 0 => t
  | n+1 => .either (extra t n) .leaf

def boost (T : Grove k) (n : Nat) : Grove k :=
  fun i => if i.val = k then extra (T i) n else T i

theorem boost_zero (T : Grove k) : boost T 0 = T := by
  funext i
  simp [boost,extra]

theorem boost_valid {T : Grove k} (ok : valid T) (n : Nat) : valid (boost T n) := by
  intro i
  unfold boost
  split
  · induction n with
    | zero => exact ok i
    | succ n ih =>
      obtain ⟨_,prev⟩ := ih
      exact ⟨_,.step false prev .base⟩
  · exact ok i

theorem capped (t : Tree) (b : Nat) (v : Reading) : t.price b v ≤ b := by
  induction t with
  | leaf => exact min_le_left _ _
  | tap j =>
    rw [price]
    split <;> omega
  | both l r il _ => exact le_trans (min_le_left _ _) il
  | either => exact min_le_left _ _

theorem larger (t : Tree) (v : Reading) {b c : Nat} (le : b ≤ c) :
    t.price b v ≤ t.price c v := by
  induction t with
  | leaf => rw [price,price]; omega
  | tap j => rw [price,price]; split <;> omega
  | both l r hl hr | either l r hl hr => rw [price,price]; omega

theorem extra_price (t : Tree) (n b : Nat) (v : Reading) :
    (extra t n).price b v = min b (t.price b v + n) := by
  induction n with
  | zero =>
    rw [extra,Nat.add_zero,Nat.min_eq_right (capped t b v)]
  | succ n ih =>
    rw [extra,price,price,ih]
    omega

theorem boost_strong {T : Grove k} (ok : valid T) (h : resistant T b) (n : Nat) :
    resistant (boost T n) (b+n) := by
  apply protection
  intro v off
  have old := (iffHigh (order ok)).mp h v off
  rw [Fin.sum_univ_castSucc] at old ⊢
  have left : (∑ i : Fin k, if v i.castSucc.val then 0 else (T i.castSucc).price b v) ≤
      ∑ i : Fin k, if v i.castSucc.val then 0 else (boost T n i.castSucc).price (b+n) v := by
    apply Finset.sum_le_sum
    intro i _
    rw [boost,ite_eq_right (show i.castSucc.val ≠ k from i.isLt.ne)]
    split
    · exact le_rfl
    · exact larger _ _ (by omega)
  have val : (T (Fin.last k)).price b v + n ≤ (boost T n (Fin.last k)).price (b+n) v := by
    rw [boost,ite_eq_left (Fin.val_last k),extra_price]
    have := larger (T (Fin.last k)) v (show b ≤ b+n by omega)
    have := capped (T (Fin.last k)) b v
    omega
  rw [off] at old ⊢
  simp only [Bool.false_eq_true,ite_false] at old ⊢
  omega

/-- Restrict the rows of a local packing along any injection. -/
theorem restrict {t : Tree} {v : Fin p → Reading} {a : Fin p → Bool}
    (yes : Able t v a) (e : Fin r → Fin p) (inj : Function.Injective e) :
    Able t (v ∘ e) (a ∘ e) := by
  obtain ⟨x,d,h⟩ := yes
  exact ⟨x ∘ e,fun _ _ ne => d _ _ (fun eq => ne (inj eq)),fun i hi => h (e i) hi⟩

/-- If r+1 rows succeed after one step, omit a row using the new private leaf.
    At most one row can need it. If none needs it, omit an arbitrary row. -/
theorem peel {T : Grove k} {n : Nat} (h : many Fin.val (boost T (n+1)) (r+1)) :
    many Fin.val (boost T n) r := by
  obtain ⟨v,out,rows⟩ := h
  change ∀ i, v i k = true at out
  have last := rows (Fin.last k)
  rw [boost,ite_eq_left (Fin.val_last k),extra,either_iff] at last
  obtain ⟨a,prev,single⟩ := last
  have dropRow : ∃ q : Fin (r+1), ∀ i, i ≠ q → a i = true := by
    by_cases all : ∀ i, a i = true
    · exact ⟨0,fun i _ => all i⟩
    obtain ⟨q,bad⟩ := not_forall.mp all
    refine ⟨q,fun i ne => ?_⟩
    by_contra fail
    apply ne
    exact (leaf_iff _ _).mp single i q (by simp [out,fail]) (by simp [out,bad])
  obtain ⟨q,keep⟩ := dropRow
  refine ⟨v ∘ q.succAbove,fun _ => out _,fun i => ?_⟩
  by_cases e : i.val = k
  · have eq : i = Fin.last k := Fin.ext e
    subst i
    rw [boost,ite_eq_left (Fin.val_last k)]
    have pr := restrict prev q.succAbove Fin.succAbove_right_injective
    obtain ⟨x,d,y⟩ := pr
    refine ⟨x,d,fun j h => y j ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨h,keep _ (Fin.succAbove_ne q j)⟩
  · have old := rows i
    rw [boost,ite_eq_right e] at old ⊢
    exact restrict old q.succAbove Fin.succAbove_right_injective

/-- r fresh output leaves suffice without any true shared node. -/
theorem enough (T : Grove k) (r : Nat) : many Fin.val (boost T r) r := by
  let v : Fin r → Reading := fun _ j => decide (j=k)
  refine ⟨v,by simp [v],fun i => ?_⟩
  have slots : Rank.Assigned (fun j => (boost T r i).price r (v j))
      (fun j => v j i.val) := by
    refine ⟨Fin.val,fun _ _ => Fin.ext,fun j hj => ?_⟩
    have eq : i.val = k := of_decide_eq_true hj
    change j.val < (boost T r i).price r (v j)
    rw [boost,ite_eq_left eq,extra_price]
    omega
  obtain ⟨x,holds,sep⟩ := (boost T r i).assigned_witnesses v _ slots
  exact ⟨x,sep,holds⟩

/-- The first extension with r successful rows cannot pack r+1 rows.
    This removes the need to exhibit r explicit witnesses in the start model. -/
theorem raise_to {T : Grove k} (ok : valid T) (no : ¬ successful T (r+1)) :
    ∃ n, classOf k r (boost T n) := by
  have ex : ∃ n, many Fin.val (boost T n) r := ⟨r,enough T r⟩
  let n := Nat.find ex
  have legal := boost_valid ok n
  have exact := exactPack (order legal) (p := r)
  refine ⟨n,legal,exact.mpr (Nat.find_spec ex),?_⟩
  intro more
  have next := (exactPack (order legal)).mp more
  cases eq : n with
  | zero =>
    rw [eq,boost_zero] at more
    exact no more
  | succ i =>
    rw [eq] at next
    have smaller : i < n := by omega
    exact (Nat.find_min ex smaller) (peel next)

theorem weaker_test {T : Grove k} (ok : valid T) (no : ¬ successful T (r+1))
    (res : resistant T b) : b ≤ M k r := by
  obtain ⟨n,cl⟩ := raise_to ok no
  exact le_trans (Nat.le_add_right b n) (universal cl (boost_strong ok res n))

/-- With the same number of shared vertices, increasing the requested packing
    by one increases the extremal deletion number by at least one. -/
theorem successor (k r : Nat) (pos : 0 < r) : M k r + 1 ≤ M k (r+1) := by
  obtain ⟨T,⟨ok,_,no⟩,res⟩ := (maximum k r pos).1
  have valid' := boost_valid ok 1
  apply weaker_test valid' _ (boost_strong ok res 1)
  intro more
  have prior := peel ((exactPack (order valid')).mp more)
  rw [boost_zero] at prior
  exact no ((exactPack (order ok)).mpr prior)

/-- Every feasible setting of the two guards gives a lower bound, without
    an additional assumption on the existence of r successful rows. -/
theorem resource_lower {d h c : Nat} (pos : 0 < d) (le : d+2 ≤ k)
    (ph : 0 < h) (ch : c ≤ h)
    (lt : k*h + (2*c+h) < (r+1)*(d+2)) : (k-d)*h+c ≤ M k r :=
  weaker_test (allowed pos le) (impossible pos le ph lt) (strong pos le ph ch)

/-- k = 2m and r = 2q+1. Use d = m-1, h = q+1, c = floor(q/2). -/
theorem even_odd (m q : Nat) (hm : 2 ≤ m) :
    (m+1)*(q+1) + q/2 ≤ M (2*m) (2*q+1) := by
  have room : (2*m)*(q+1) + (2*(q/2)+(q+1)) < (2*q+1+1)*(m-1+2) := by
    rw [show m-1+2 = m+1 by omega]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_left_comm,
      Nat.mul_comm]
    omega
  have lb := resource_lower (d := m-1) (h := q+1) (c := q/2) (k := 2*m) (r := 2*q+1)
    (by omega) (by omega) (by omega) (by omega) room
  rw [show 2*m-(m-1) = m+1 by omega] at lb
  exact lb

/-- For r congruent to 3 modulo 4, one extra input per bundle gains
    one unit whenever m ≤ s. -/
theorem even_gain (m s : Nat) (hm : 2 ≤ m) (hs : m ≤ s) :
    (m+1)*(2*s+2) + s + 1 ≤ M (2*m) (4*s+3) := by
  have room : (2*m)*(2*s+3) + (2*(s-m)+(2*s+3)) < (4*s+3+1)*(m-1+2) := by
    rw [show m-1+2 = m+1 by omega]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_left_comm,
      Nat.mul_comm,Nat.mul_assoc,show (2:Nat)*2 = 4 by rfl]
    omega
  have lb := resource_lower (d := m-1) (h := 2*s+3) (c := s-m) (k := 2*m) (r := 4*s+3)
    (by omega) (by omega) (by omega) (by omega) room
  have bill : (2*m-(m-1))*(2*s+3) + (s-m) = (m+1)*(2*s+2) + s + 1 := by
    rw [show 2*m-(m-1) = m+1 by omega,show 2*s+3 = 2*s+2+1 by omega,
      Nat.mul_succ]
    omega
  rwa [bill] at lb

theorem even_even (m q : Nat) (hm : 2 ≤ m) (hq : 0 < q) :
    (m+1)*q + min q ((m+q)/2) ≤ M (2*m) (2*q) := by
  have room : (2*m)*q + (2*min q ((m+q)/2)+q) < (2*q+1)*(m-1+2) := by
    rw [show m-1+2 = m+1 by omega]
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
      Nat.mul_assoc 2 m q,Nat.mul_assoc 2 q m,Nat.mul_comm q m]
    omega
  have lb := resource_lower (d := m-1) (h := q) (c := min q ((m+q)/2)) (k := 2*m)
    (r := 2*q) (by omega) (by omega) hq (min_le_left _ _) room
  rwa [show 2*m-(m-1) = m+1 by omega] at lb

theorem small_pair : 28 ≤ M 4 15 ∧ 36 ≤ M 6 15 :=
  ⟨even_gain 2 3 (by decide) (by decide),even_gain 3 3 (by decide) (by decide)⟩

theorem even_fifteen (m : Nat) (hm : 2 ≤ m) : 8*m + 11 ≤ M (2*m) 15 := by
  have lb := even_odd m 7 hm
  rw [show (m+1)*(7+1) + 7/2 = 8*m + 11 by omega] at lb
  exact lb

theorem three_targets : 43 ≤ M 8 15 ∧ 51 ≤ M 10 15 ∧ 59 ≤ M 12 15 :=
  ⟨even_fifteen 4 (by decide),even_fifteen 5 (by decide),even_fifteen 6 (by decide)⟩

#print axioms boost_valid
#print axioms boost_strong
#print axioms peel
#print axioms enough
#print axioms raise_to
#print axioms weaker_test
#print axioms successor
#print axioms resource_lower
#print axioms even_odd
#print axioms even_gain
#print axioms even_even
#print axioms small_pair
#print axioms even_fifteen
#print axioms three_targets
end Lower
