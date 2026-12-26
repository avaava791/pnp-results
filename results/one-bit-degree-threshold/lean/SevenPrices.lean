import SevenBase
import Peel

/- Numeric deductions are separated from the finite classification.
   'cover' and the three exclusions below are hypotheses of the exact
   small-output formulas. They are never introduced as axioms. -/
namespace SevenPrices
open List HalfFamily Cone Ports TailMin ScalarCost Maximum
variable {n k h : Nat} {q : Bits → Bool}

theorem first (sz : solo n q = h+1) : One n q h 1 := by
  obtain ⟨g,r,s,e⟩ := Peel.cut sz
  obtain ⟨D,l,v⟩ := solo_optimal (n+1) r
  refine ⟨⟨[g],.gate 0⟩,TailTable.change TailTable.plug D,Nat.le_refl _,
    by rw [TailTable.length_eq,l,s];exact Nat.le_refl _,?_⟩
  intro x hx
  change eval (TailTable.change TailTable.plug D) x [Peel.source g x] = _
  rw [TailTable.plug_ok,v _ (TriplePort.up hx _),e _ hx]

theorem first_bound (many : 2 ≤ k) (pos : 1 ≤ h) :
    maximum (h+1) k ≤ (k-1)*h := by
  obtain ⟨r,s,b⟩ := best h many
  have l : price _ k h r ≤ 1+k*h :=
    ScalarCost.iff_le.mpr ⟨1,pos,h,Nat.le_refl _,first s⟩
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem seven_two : maximum 7 2 ≤ 6 := by
  exact first_bound (h:=6) (by decide) (by decide)

theorem basic (sz : solo n q = 7) (many : 2 ≤ k) (w : One n q 5 2)
    (no : ¬ One n q 4 6) : price n k 6 q = 2+5*k := by
  have u : price n k 6 q ≤ 2+k*5 :=
    ScalarCost.iff_le.mpr ⟨2,by decide,5,Nat.le_refl _,w⟩
  obtain ⟨a,c,d,_,v,e⟩ := pair n k 6 q
  have l := bound v
  have lim : 5 ≤ d := by
    by_cases h : d ≤ 4
    · exact False.elim (no (Bundles.relax v h c))
    · omega
  have t := Nat.mul_le_mul_right (d-5) many
  rw [Nat.mul_sub k] at t
  have m := Nat.mul_le_mul_left k lim
  omega

theorem leading (many : 2 ≤ k) (sz : solo n q = 7) (w : One n q 5 2)
    (no : ¬ One n q 4 6) : 5*k-5 ≤ maximum 7 k := by
  have l := Maximum.compare (h:=6) k sz
  rw [basic sz many w no] at l
  change 2+5*k-7 ≤ maximum 7 k at l
  omega

theorem size7 (top : solo n q ≤ 7) (no : ¬ One n q 4 6) : solo n q = 7 := by
  by_cases h : solo n q ≤ 6
  · exact False.elim (no (Bundles.relax (fits h) (by decide) (Nat.le_refl _)))
  · omega

def target (k : Nat) := if k = 2 then 6 else if k = 3 then 11 else 5*k-5

def Cover7 := ∀ (n : Nat) (f : Bits → Bool), solo n f = 7 → One n f 5 2 ∨ One n f 4 6

theorem upper_of_cover (cover : Cover7) (many : 2 ≤ k) :
    maximum 7 k ≤ target k := by
  by_cases u : k = 2
  · subst k; exact seven_two
  obtain ⟨r,s,b⟩ := best 6 many
  change price 8 k 6 r = maximum 7 k + 7 at b
  have v : price 8 k 6 r ≤ max (2+k*5) (6+k*4) := by
    rcases cover _ r s with h|h
    · exact ScalarCost.iff_le.mpr ⟨2,by decide,5,Nat.le_max_left _ _,h⟩
    · exact ScalarCost.iff_le.mpr ⟨6,by decide,4,Nat.le_max_right _ _,h⟩
  unfold target
  rw [ite_eq_right u]
  split <;> omega

theorem second_lower (sz : solo n q = 7) (l : ¬ One n q 5 2)
    (m : ¬ One n q 4 5) (r : ¬ One n q 3 6) (many : 2 ≤ k) :
    min (4*k-1) (6*(k-1)) ≤ maximum 7 k := by
  have c := Maximum.compare (h:=6) k sz
  obtain ⟨a,t,d,_,w,e⟩ := pair n k 6 q
  have v := bound w
  change price n k 6 q - 7 ≤ maximum 7 k at c
  have lo : 4 ≤ d := by
    by_cases h : d ≤ 3
    · exact False.elim (r (Bundles.relax w h t))
    · omega
  by_cases h4 : d = 4
  · have x : 6 ≤ a := by
      by_cases h : a ≤ 5
      · exact False.elim (m (Bundles.relax w (by omega) h))
      · omega
    subst d;omega
  by_cases h5 : d = 5
  · have x : 3 ≤ a := by
      by_cases h : a ≤ 2
      · exact False.elim (l (Bundles.relax w (by omega) h))
      · omega
    subst d;omega
  have z := Nat.mul_le_mul_right (d-6) many
  rw [Nat.mul_sub k] at z
  have y := Nat.mul_le_mul_left k (show 6 ≤ d by omega)
  omega

end SevenPrices
