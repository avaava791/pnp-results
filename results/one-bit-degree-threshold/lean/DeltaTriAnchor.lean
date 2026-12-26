import DeltaTriPair
import DeltaModFourExclude

namespace DeltaTriAnchor
open HalfFamily DeltaDegree DeltaExpand
open DeltaTri (sums term)
open DeltaCore (pack)
open TailMin (solo)

def heavy (n : Nat) := DeltaTri.markers n ++ [2*n, 2*n+1]
def goal (n : Nat) (x : Nat → Bool) :=
  (x (2*n) ^^ sums n 1 x) && (x (2*n+1) ^^ sums n 0 x)
def fn (n : Nat) (x : Bits) := goal n (pack x)

theorem upper (n : Nat) : solo (2*n+2) (fn n) ≤ 3*n+1 := by
  have a (t : Nat) : Aggregate.Realizes t
      (fun x _ => pack x (2*n+1) ^^ sums t 0 (pack x)) := by
    induction t with
    | zero => simpa [sums,pack] using Aggregate.raw (2*n+1)
    | succ t ih =>
      simpa [sums,term,pack,Bool.xor_assoc] using Aggregate.join ih (Aggregate.raw (2*t)) Bool.xor
  have b (t : Nat) : Aggregate.Realizes (2*t)
      (fun x _ => pack x (2*n) ^^ sums t 1 (pack x)) := by
    induction t with
    | zero => simpa [sums,pack] using Aggregate.raw (2*n)
    | succ t ih =>
      have p := Aggregate.join (Aggregate.raw (2*t)) (Aggregate.raw (2*t+1)) Bool.and
      have h := Aggregate.join ih p Bool.xor
      rw [show 2*t+(0+0+1)+1 = 2*(t+1) by omega] at h
      simpa only [sums,term,pack,Bool.xor_assoc] using h
  obtain ⟨D,len,ok⟩ := Aggregate.circuit (Aggregate.join (b n) (a n) Bool.and)
  exact Nat.le_trans (TailMin.solo_le (D:=D) (fun x _ => ok x [])) (by omega)

theorem degree (n : Nat) {k w P} (path : DeltaExpand.Path (2*n+2) k w P) :
    AtMost (2*n+2+k) 3 (fun x => fn n (P x)) := by
  have a (t : Nat) (ht : t ≤ n) :
      AtMost (2*n+2+k) 1 (fun x => sums t 0 (pack (P x))) := by
    induction t with
    | zero => exact .raise (.const false) (by omega)
    | succ t ih =>
      refine .agree (.add (ih (by omega)) (linear path (2*t) (by omega))) ?_
      intro x _
      simp only [sums,term,Nat.add_zero,Bool.and_self]
  have b (t : Nat) (ht : t ≤ n) :
      AtMost (2*n+2+k) 2 (fun x => sums t 1 (pack (P x))) := by
    induction t with
    | zero => exact .raise (.const false) (by omega)
    | succ t ih =>
      exact .add (ih (by omega)) (.product (linear path (2*t) (by omega))
        (linear path (2*t+1) (by omega)))
  exact .product (.add (.raise (linear path (2*n) (by omega)) (by decide)) (b n (by omega)))
    (.add (linear path (2*n+1) (by omega)) (a n (by omega)))

end DeltaTriAnchor
