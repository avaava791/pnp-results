import LiftMap
import LiftFour

/- Giving each core bit a positive integer weight wᵢ means replacing
   it by the parity of wᵢ raw inputs. At a split the parent coordinate
   is visible only if both children are visible. -/
namespace LiftWeight
open List HalfFamily Cone LiftSpec LiftMap

def total (n : Nat) (w : Nat → Nat) := ((range n).map w).sum

def count (n : Nat) (V : Nat → Bool) := ((range n).filter V).length

def cost (n : Nat) (w : Nat → Nat) (V : Nat → Bool) :=
  total n fun i => if V i then w i else 0

theorem total_succ (n : Nat) (w : Nat → Nat) :
    total (n+1) w = w 0 + total n (fun i => w (i+1)) := by
  simp [total, range_succ_eq_map, Function.comp_def]

private theorem last (n : Nat) (w : Nat → Nat) :
    total (n+1) w = total n w + w n := by
  simp [total, range_succ]

theorem uniform (n m : Nat) : total n (fun _ => m) = n * m := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [last, ih, Nat.succ_mul]

theorem uniform_cost (n m : Nat) (V : Nat → Bool) :
    cost n (fun _ => m) V = count n V * m := by
  unfold cost count
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [last, ih, range_succ]
    cases h : V n <;> simp [h,Nat.succ_mul]

theorem total_mono {n : Nat} {w v : Nat → Nat}
    (h : ∀ i < n, w i ≤ v i) : total n w ≤ total n v := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [last, last]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem total_at {n a : Nat} (c : Nat) (v : Nat → Nat) (ha : a < n) :
    total n (fun i => (if i = a then c else 0) + v i) = c + total n v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [last, last]
    by_cases e : n = a
    · have l : total n (fun i => (if i = a then c else 0) + v i) = total n v := by
        unfold total
        congr 1
        exact map_congr_left fun i hi => by
          have h := mem_range.mp hi
          have d : i ≠ a := by omega
          simp [d]
      rw [l]
      simp [e, Nat.add_left_comm]
    · rw [ih (by omega)]
      simp [e,Nat.add_assoc]

def split (a : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if i = a then w i - 1 else w i

private theorem split_total (n a : Nat) (w : Nat → Nat) (ha : a < n) (hw : 1 < w a) :
    total (n+1) (split a w) = total n w := by
  rw [total_succ]
  change 1 + _ = _
  rw [← total_at 1 _ ha]
  unfold total
  congr 1
  apply map_congr_left
  intro i _
  by_cases e : i = a
  · subst i
    simp [split]
    omega
  · simp [split,e]

private theorem split_cost (n a : Nat) (w : Nat → Nat) (ha : a < n) (hw : 1 < w a)
    (W : Nat → Bool) : cost n w (parent a W) ≤ cost (n+1) (split a w) W := by
  unfold cost
  rw [total_succ, ← total_at _ _ ha]
  apply total_mono
  intro i _
  by_cases e : i = a
  · subst i
    cases h : W 0 <;> cases j : W (a+1) <;> simp [h,j,parent,split]
    omega
  · simp [e,parent,split]


/-- One parity split, keeping the very same extension for all visibility masks. -/
def Step :=
  ∀ (n H : Nat) (f : Bits → Bool) (a : Nat), 0 < H → a < n → TailMin.solo n f ≤ H →
    ∃ g, TailMin.solo (n+1) g ≤ H+1 ∧
      ∀ W, Robust n H f (parent a W) → Robust (n+1) (H+1) g W

/-- Replace each bit by a positive number of bits of the same total parity.
    Adding k input bits costs k gates while preserving the cost threshold. -/
theorem weighted (step : Step) (n H k r : Nat) (f : Bits → Bool) (w : Nat → Nat)
    (pos : 0 < H) (upper : TailMin.solo n f ≤ H)
    (hw : ∀ i < n, 1 ≤ w i) (sum : total n w = n+k)
    (hard : ∀ V, cost n w V < r → Robust n H f V) :
    ∃ g, TailMin.solo (n+k) g ≤ H+k ∧ ∀ W, count (n+k) W < r → Robust (n+k) (H+k) g W := by
  induction k generalizing n H f w with
  | zero =>
    have ones (a : Nat) (ha : a < n) : w a ≤ 1 := by
      apply Classical.byContradiction
      intro h
      have t : total n (fun i => (if i = a then 1 else 0) + 1) ≤ total n w := by
        apply total_mono
        intro i hi
        by_cases e : i = a
        · subst i
          simp
          omega
        · simpa [e] using hw i hi
      rw [total_at _ (fun _ => 1) ha, uniform, Nat.mul_one] at t
      omega
    refine ⟨f,upper,?_⟩
    intro W lt
    have l : cost n w W ≤ cost n (fun _ => 1) W := by
      apply total_mono
      intro i hi
      cases W i <;> simp [ones i hi]
    rw [uniform_cost, Nat.mul_one] at l
    exact hard W (Nat.lt_of_le_of_lt l lt)
  | succ k ih =>
    obtain ⟨a,ha,wa⟩ : ∃ a < n, 1 < w a := by
      apply Classical.byContradiction
      intro h
      have t : total n w ≤ total n (fun _ => 1) :=
        total_mono fun i hi => Nat.le_of_not_gt fun b => h ⟨i,hi,b⟩
      rw [uniform, Nat.mul_one] at t
      omega
    obtain ⟨g,hg,transfer⟩ := step n H f a pos ha upper
    have hw' : ∀ i < n+1, 1 ≤ split a w i := by
      intro i hi
      cases i with
      | zero => exact Nat.le_refl _
      | succ i =>
        by_cases e : i = a
        · subst i
          simp [split]
          omega
        · simpa [split,e] using hw i (by omega)
    have sum' : total (n+1) (split a w) = n+1+k := by
      rw [split_total n a w ha wa, sum]
      omega
    have hard' (W : Nat → Bool) (l : cost (n+1) (split a w) W < r) :
        Robust (n+1) (H+1) g W :=
      transfer W (hard _ (Nat.lt_of_le_of_lt (split_cost n a w ha wa W) l))
    rw [show n+k.succ = n+1+k by omega, show H+k.succ = H+1+k by omega]
    exact ih (n+1) (H+1) g (split a w) (by omega) hg hw' sum' hard'


private theorem hidden (V : Nat → Bool) (h : count 4 V < 3) :
    ∃ i < 4, ∃ j < 4, i ≠ j ∧ V i = false ∧ V j = false := by
  have t : ∀ p q r s : Bool, [p,q,r,s].countP id < 3 →
      (p = false ∧ q = false) ∨ (p = false ∧ r = false) ∨ (p = false ∧ s = false) ∨
      (q = false ∧ r = false) ∨ (q = false ∧ s = false) ∨ (r = false ∧ s = false) := by
    decide +kernel
  have b : [V 0,V 1,V 2,V 3].countP id < 3 := by
    change ((range 4).map V).countP id < 3
    rw [countP_map,countP_eq_length_filter]
    exact h
  rcases t _ _ _ _ b with e|e|e|e|e|e
  · exact ⟨0, by decide, 1, by decide, by decide, e⟩
  · exact ⟨0, by decide, 2, by decide, by decide, e⟩
  · exact ⟨0, by decide, 3, by decide, by decide, e⟩
  · exact ⟨1, by decide, 2, by decide, by decide, e⟩
  · exact ⟨1, by decide, 3, by decide, by decide, e⟩
  · exact ⟨2, by decide, 3, by decide, by decide, e⟩

theorem core (V : Nat → Bool) (lt : count 4 V < 3) : Robust 4 6 LiftFour.f V := by
  obtain ⟨i,hi,j,hj,ne,vi,vj⟩ := hidden V lt
  have same {x y : Bits} (h : Agree i j x y) : Same 4 V x y := by
    intro a ha va
    exact h a ha (fun e => by rw [e,vi] at va; contradiction)
      (fun e => by rw [e,vj] at va; contradiction)
  constructor
  · intro E c
    obtain ⟨x,hx,y,hy,a,rest⟩ := LiftFour.separation E c i j hi hj ne
    exact ⟨x,hx,y,hy,same a,rest⟩
  · intro a ha
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,r⟩ := LiftFour.three i j a hi hj ne ha
    exact ⟨x,hx,y,hy,z,hz,same xy,same xz,r⟩

theorem amplify (step : Step) (m : Nat) (pos : 1 ≤ m) :
    ∃ f, TailMin.solo (4*m) f ≤ 4*m+2 ∧
      ∀ V : Nat → Bool, count (4*m) V < 3*m → Robust (4*m) (4*m+2) f V := by
  have h (V : Nat → Bool) (lt : cost 4 (fun _ => m) V < 3*m) : Robust 4 6 LiftFour.f V := by
    rw [uniform_cost] at lt
    exact core V (Nat.lt_of_mul_lt_mul_right lt)
  have out := weighted step 4 6 (4*m-4) (3*m) LiftFour.f (fun _ => m)
    (by decide) LiftFour.upper (fun _ _ => pos) (by rw [uniform]; omega) h
  rwa [show 4+(4*m-4) = 4*m by omega, show 6+(4*m-4) = 4*m+2 by omega] at out

end LiftWeight
