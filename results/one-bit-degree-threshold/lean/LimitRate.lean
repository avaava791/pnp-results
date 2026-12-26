import Peel
import SevenPrices

/- The asymptotic slope is the largest *remaining* cost after the
   best strictly cheaper one-bit signal. This file fixes all quantifiers
   over functions, input counts and the two circuit budgets. -/
namespace LimitRate
open List HalfFamily Cone Ports TailMin ScalarCost Maximum MaxAffine
variable {n k H h a d : Nat} {q : Bits → Bool}

theorem one_iff :
    One n q d a ↔ ∃ E, solo n E ≤ a ∧ fee n E q ≤ d := by
  constructor
  · rintro ⟨E,D,c,b,v⟩
    refine ⟨fun x => eval E x [],Nat.le_trans (solo_le (D:=E) (fun _ _ => rfl)) c,?_⟩
    exact TailMin.iff_le.mp ⟨D,b,v⟩
  · rintro ⟨E,c,b⟩
    obtain ⟨K,l,z⟩ := solo_optimal n E
    obtain ⟨D,e,w⟩ := optimal n E q
    exact ⟨K,D,by omega,by omega,fun x hx => by rw [z x hx,w x hx]⟩

theorem cap (sz : solo n q = h+1) : One n q (rate (h+1)) h := by
  obtain ⟨a,c,d,_,v,t⟩ := pair n (h+2) h q
  obtain ⟨f,A,D,s,u,p,w,y,_,_,z⟩ := stable (h+1) (by omega)
  have ca := compare (h+2) sz
  have b := (z (h+2) (by omega) (by omega)).2
  have l := slope (h:=h) (d:=d) (D:=D) (a:=a) (A:=A) (by omega) (by omega)
  have r : rate (h+1) = D := by
    change (maximum (h+1) (h+2) + (h+1)) / (h+2) = D
    rw [b,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  exact Bundles.relax v (by omega) c

theorem hard (pos : 1 ≤ H) :
    ∃ q, solo (H+1) q = H ∧ One (H+1) q (rate H) (offset H) ∧
      ∀ {d a : Nat}, a < H → One (H+1) q d a → rate H ≤ d := by
  obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
  obtain ⟨q,A,D,s,u,p,w,y,_,v,z⟩ := stable (h+1) pos
  obtain ⟨b,c⟩ := z (h+2) (by omega) (by omega)
  have word : sample (h+1) = A+(h+1+1)*D := c
  have l : offset (h+1) = A := by
    rw [offset,word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have r : rate (h+1) = D := by
    rw [rate,word,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  rw [l,r]
  refine ⟨q,s,v,?_⟩
  intro d a small ok
  have test : price (h+1+1) (h+2) (h+1-1) q ≤ a + (h+2)*d :=
    ScalarCost.iff_le.mpr ⟨a,by omega,d,Nat.le_refl _,ok⟩
  rw [b] at test
  exact slope (by omega : a ≤ h) test

theorem minimax (pos : 1 ≤ H) :
    (∀ n q, solo n q = H → ∃ E, solo n E < H ∧ fee n E q ≤ rate H) ∧
    ∃ q, solo (H+1) q = H ∧ ∀ E, solo (H+1) E < H → rate H ≤ fee (H+1) E q := by
  constructor
  · intro n q sz
    obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
    obtain ⟨E,c,b⟩ := one_iff.mp (cap sz)
    exact ⟨E,by omega,b⟩
  · obtain ⟨q,s,_,v⟩ := hard pos
    exact ⟨q,s,fun E e => v e (one_iff.mpr ⟨E,Nat.le_refl _,Nat.le_refl _⟩)⟩

theorem upper_iff (pos : 1 ≤ H) :
    rate H ≤ d ↔ ∀ n q, solo n q = H → One n q d (H-1) := by
  constructor
  · intro b n q sz
    obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
    exact Bundles.relax (cap sz) b (by omega)
  · intro b
    obtain ⟨q,s,_,v⟩ := hard pos
    exact v (by omega : H-1 < H) (b _ _ s)

theorem lower_iff (pos : 1 ≤ H) :
    d ≤ rate H ↔ ∃ n q, solo n q = H ∧ ∀ a t, a < H → One n q t a → d ≤ t := by
  constructor
  · intro b
    obtain ⟨q,s,_,v⟩ := hard pos
    exact ⟨_,q,s,fun _ _ c w => Nat.le_trans b (v c w)⟩
  · rintro ⟨n,q,s,v⟩
    exact v _ _ (by omega : H-1 < H) ((upper_iff pos).mp (Nat.le_refl _) _ _ s)

theorem positive_step (sz : solo n q = h+1) :
    price n k h q + 1 ≤ price n (k+1) h q := by
  obtain ⟨a,c,d,_,v,t⟩ := pair n (k+1) h q
  have l := bound v
  have b : price n k h q ≤ a+k*d := ScalarCost.iff_le.mpr ⟨a,c,d,Nat.le_refl _,v⟩
  rw [Nat.succ_mul] at t
  omega

end LimitRate
