import DeltaTriProblem

namespace DeltaTriTight
open DeltaTri (insertAt sums put clip sum_eq term)
variable {m j : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

def pin (j : Nat) (d : Vec) (z : Point) : Point := (insertAt j d z.1,z.2)

theorem Enc.pin (enc : Enc (m+1) a p q f) (hj : j < m+1) (d : Vec) :
    Enc m a (p ^^ d (2*j)) (q ^^ (d (2*j) && d (2*j+1))) (f ∘ pin j d) := by
  intro x s t u v eq
  have changeTarget (l r : Bool) :
      target (m+1) a p q (insertAt j d x) l r =
      target m a (p ^^ d (2*j)) (q ^^ (d (2*j) && d (2*j+1))) x l r := by
    have b (i : Nat) (hi : 2*j+1 < i) : insertAt j d x i = x (i-2) := by
      simp [insertAt,put,clip,show ¬ i < 2*j by omega,show ¬ i ≤ 2*j+1 by omega]
    rw [target,target,sum_eq hj _ _ _ (by decide),sum_eq hj _ _ _ (by decide),
      b _ (by omega),b _ (by omega),
      show 2*(m+1)-2=2*m by omega,show 2*(m+1)+1-2=2*m+1 by omega]
    simp only [term,Nat.add_zero,Bool.and_self,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  rw [← changeTarget,← changeTarget]
  exact enc _ _ _ _ _ eq

end DeltaTriTight
