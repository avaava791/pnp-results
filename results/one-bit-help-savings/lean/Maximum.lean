import CircuitList
import ShrinkCore
import SmallSplit

/- An executable finite formula for the unrestricted maximum. The
   running time is intentionally not optimized. The loops over circuits
   are independent of both the original input size and the output count. -/
namespace Maximum
open List HalfFamily Cone Ports TailMin Jump ScalarCost CircuitList
variable {A V : Type} {ids : List V} {f : V → Bits → Bool}
  {n k h H b u t : Nat} {q : Bits → Bool}

def low (b : Nat) (w : A → Nat) : List A → Nat
  | [] => b
  | x::l => min (w x) (low b w l)

theorem low_iff {w : A → Nat} {l : List A} :
    low b w l ≤ t ↔ b ≤ t ∨ ∃ x ∈ l, w x ≤ t := by
  induction l with
  | nil => simp [low]
  | cons x l ih =>
    rw [low,show ∀ p q r : Nat, min p q ≤ r ↔ p ≤ r ∨ q ≤ r from by intros; omega,ih]
    simp only [mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [or_left_comm]

def high (w : A → Nat) : List A → Nat
  | [] => 0
  | x::l => max (w x) (high w l)

theorem high_iff {w : A → Nat} {l : List A} :
    high w l ≤ t ↔ ∀ x ∈ l, w x ≤ t := by
  induction l <;> simp_all [high,Nat.max_le]

theorem witness {w : A → Nat} {l : List A} (pos : 0 < high w l) :
    ∃ x ∈ l, w x = high w l := by
  by_cases h : ∃ x ∈ l, w x = high w l
  · exact h
  have z : high w l ≤ high w l - 1 := by
    apply high_iff.mpr
    intro x hx
    have lo := high_iff.mp (Nat.le_refl (high w l)) x hx
    have ne : w x ≠ high w l := fun eq => h ⟨x,hx,eq⟩
    omega
  omega

def score (n k h : Nat) (q : Bits → Bool) : Nat :=
  let b := k*(h+1)
  low b (fun a => low b (fun d =>
    if test n q d a then a+k*d else b) (range (h+1+1))) (range (h+1))

theorem score_eq (cap : solo n q ≤ h+1) : score n k h q = price n k h q := by
  have z : price n k h q ≤ k*(h+1) :=
    Nat.le_trans (capped q n k h) (Nat.mul_le_mul_left k cap)
  apply Nat.le_antisymm
  · obtain ⟨a,c,d,b,w,e⟩ := pair n k h q
    exact low_iff.mpr (.inr ⟨a,mem_range.mpr (by omega),low_iff.mpr
      (.inr ⟨d,mem_range.mpr (by omega),by rw [ite_eq_left (test_iff.mpr w),e];exact Nat.le_refl _⟩)⟩)
  · have v := low_iff.mp (Nat.le_refl (score n k h q))
    rcases v with l|⟨a,c,o⟩
    · exact Nat.le_trans z l
    rcases low_iff.mp o with l|⟨d,_,p⟩
    · exact Nat.le_trans z l
    have r := mem_range.mp c
    split at p
    · rename_i g
      exact ScalarCost.iff_le.mpr ⟨a,by omega,d,p,test_iff.mp g⟩
    · exact Nat.le_trans z p

def raw (C : Circuit) (x : Bits) := eval C x []

def maximum (H k : Nat) :=
  high (fun C => score (H+1) k (H-1) (raw C) - H) (programs (H+1) H)

theorem raw_le {C : Circuit} (m : C ∈ programs n H) : solo n (raw C) ≤ H :=
  Nat.le_trans (solo_le (D:=C) fun _ _ => rfl) (sound m)

theorem compare (k : Nat) (sz : solo n q = h+1) :
    price n k h q - (h+1) ≤ maximum (h+1) k := by
  obtain ⟨r,s,l⟩ := ShrinkCore.shrink k h sz
  obtain ⟨C,b,v⟩ := solo_optimal (h+1+1) r
  obtain ⟨D,m,w⟩ := represent (h+1+1) C (show C.gates.length ≤ h+1 by omega)
  have eq : price (h+1+1) k h (raw D) = price (h+1+1) k h r :=
    TotalMin.unchanged (fun x hx _ _ => (w x hx [] (by decide)).trans (v x hx)) _ _
  have t := high_iff.mp (Nat.le_refl (maximum (h+1) k)) D m
  change score (h+1+1) k h (raw D) - (h+1) ≤ _ at t
  rw [score_eq (raw_le m),eq] at t
  omega

theorem upper (ids : List V) (n : Nat) (f : V → Bits → Bool) (h : Nat) :
    dropAt ids n f 1 h ≤ maximum (h+1) ids.length := by
  by_cases j : 0 < dropAt ids n f 1 h
  · obtain ⟨q,sz,b⟩ := dominates j
    exact Nat.le_trans (by omega) (compare ids.length sz)
  · omega

theorem positive (h : Nat) (many : 2 ≤ k) : 0 < maximum (h+1) k := by
  obtain ⟨F,_,_,_,e⟩ := SharpJump.attain k h many
  have s := upper (range k) (h+1+1+k) F h
  rw [length_range,e] at s
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) s

theorem best (h : Nat) (many : 2 ≤ k) :
    ∃ q, solo (h+1+1) q = h+1 ∧ price (h+1+1) k h q = maximum (h+1) k + (h+1) := by
  have p := positive h many
  obtain ⟨C,m,t⟩ := witness p
  change score (h+1+1) k h (raw C) - (h+1) = maximum (h+1) k at t
  have l := raw_le m
  rw [score_eq l] at t
  have z : solo (h+1+1) (raw C) = h+1 := by
    by_cases sm : solo (h+1+1) (raw C) ≤ h
    · rw [full (by omega) sm] at t; omega
    · omega
  exact ⟨raw C,z,by omega⟩

theorem small (many : 2 ≤ k) (cap : h+1 ≤ 4) :
    maximum (h+1) k = (k-1)*((h+1+1)/2) := by
  obtain ⟨q,s,t⟩ := best h many
  obtain ⟨a,d,c,w,z⟩ := SmallSplit.small s (by omega) cap many
  have l := ScalarCost.iff_le.mpr ⟨a,c,d,z,w⟩
  rw [Nat.add_sub_cancel] at l
  obtain ⟨F,_,_,_,e⟩ := SharpJump.attain k h many
  have b := upper (range k) (h+2+k) F h
  rw [length_range,e] at b
  change (k-1)*((h+1+1)/2) ≤ _ at b
  omega

theorem large (many : 2 ≤ k) (cap : 5 ≤ h+1) :
    maximum (h+1) k + 2 ≤ k*(h+1-2) := by
  obtain ⟨q,s,t⟩ := best h many
  obtain ⟨a,d,c,w,z⟩ := SmallSplit.large s cap many
  have l := ScalarCost.iff_le.mpr ⟨a,c,d,z,w⟩
  rw [Nat.add_sub_cancel] at l
  omega

theorem exact_max (H k : Nat) (pos : 1 ≤ H) (many : 2 ≤ k) :
    (∀ n (F : Nat → Bits → Bool), dropAt (range k) n F 1 (H-1) ≤ maximum H k) ∧
    ∃ F, SharpJump.Different (range k) (H+1+k) F ∧
      Excess.Tight (range k) (H+1+k) F H ∧
      dropAt (range k) (H+1+k) F 1 (H-1) = maximum H k := by
  obtain ⟨h,rfl⟩ : ∃ h, H = h+1 := ⟨H-1,by omega⟩
  refine ⟨fun n F => by simpa only [length_range,Nat.add_sub_cancel] using upper (range k) n F h,?_⟩
  by_cases b : 1 ≤ h
  · obtain ⟨q,s,t⟩ := best h many
    obtain ⟨r,c,z,l⟩ := ShrinkCore.center k s b
    obtain ⟨d,u,_,_,j⟩ := ScalarCost.realize r many c z
    have m := compare k c
    exact ⟨_,d,u,j.trans (Nat.le_antisymm m (by omega))⟩
  · obtain ⟨F,d,_,u,j⟩ := SharpJump.attain k h many
    exact ⟨F,d,u,j.trans (small many (by omega)).symm⟩

end Maximum
