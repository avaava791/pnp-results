import DeltaTriAnchor

/- The two protected offsets move by two places when a pair is inserted.
   The small response tables use single concrete witnesses. Each of the
   130 witnesses, including n=0, is checked by kernel reduction. -/
namespace DeltaTriAnchor
open DeltaForm (Vec)
open DeltaSpec (value)
open Cone
open DeltaTri (turn insertAt put clip sums term sum_eq)

def Free (n i : Nat) : Prop := i < 2*n+2 ∧ (i%2 = 0 ∨ i = 2*n+1)

def Agrees (n i j : Nat) (x y : Vec) :=
  ∀ a < 2*n+2, a ≠ i → a ≠ j → x a = y a

def Encodes (C : Circuit) (n i j : Nat) :=
  ∀ x y, Agrees n i j x y → value C (2*n+2) x = value C (2*n+2) y → goal n x = goal n y

def resp (n a : Nat) (x : Vec) := (goal n x,goal n (turn a x))

def Triple (n i j a : Nat) : Prop :=
  ∃ x y z : Vec, Agrees n i j x y ∧ Agrees n i j x z ∧
    resp n a x ≠ resp n a y ∧ resp n a x ≠ resp n a z ∧ resp n a y ≠ resp n a z

private def row (i j m b : Nat) : Vec :=
  fun k => if k=i then b.testBit 0 else if k=j then b.testBit 1 else m.testBit k


private def check (n i j a m b c d : Nat) : Bool :=
  let f := fun k => resp n a (row i j m k)
  (f b != f c) && (f b != f d) && (f c != f d)

private theorem verify {n i j a : Nat} (m b c d : Nat)
    (h : check n i j a m b c d = true) : Triple n i j a := by
  have ok (b c : Nat) : Agrees n i j (row i j m b) (row i j m c) := by
    intro k _ ki kj
    simp [row,ki,kj]
  simp only [check,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨_,_,_,ok b c,ok b d,h.1.1,h.1.2,h.2⟩

private theorem small_0_0_1 (a : Nat) (ha : a < 2) : Triple 0 0 1 a := by
  obtain rfl|rfl : a=0 ∨ a=1 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_0 (i j a : Nat) (hi : Free 0 i) (hj : Free 0 j) (ij : i < j) (ha : a < 2*0+2) : Triple 0 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩ :
      (i=0 ∧ j=1) := by omega
  · exact small_0_0_1 a ha

private theorem small_1_0_2 (a : Nat) (ha : a < 4) : Triple 1 0 2 a := by
  obtain rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_1_0_3 (a : Nat) (ha : a < 4) : Triple 1 0 3 a := by
  obtain rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 4 3 1 2 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_1_2_3 (a : Nat) (ha : a < 4) : Triple 1 2 3 a := by
  obtain rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 1 0 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_1 (i j a : Nat) (hi : Free 1 i) (hj : Free 1 j) (ij : i < j) (ha : a < 2*1+2) : Triple 1 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=2) ∨
      (i=0 ∧ j=3) ∨
      (i=2 ∧ j=3) := by omega
  · exact small_1_0_2 a ha
  · exact small_1_0_3 a ha
  · exact small_1_2_3 a ha

private theorem small_2_0_2 (a : Nat) (ha : a < 6) : Triple 2 0 2 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_2_0_4 (a : Nat) (ha : a < 6) : Triple 2 0 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 4 0 3 2 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_2_0_5 (a : Nat) (ha : a < 6) : Triple 2 0 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 12 0 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 6 0 2 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_2_2_4 (a : Nat) (ha : a < 6) : Triple 2 2 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 1 0 3 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_2_2_5 (a : Nat) (ha : a < 6) : Triple 2 2 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 9 0 2 3 (by decide +kernel)
  · exact verify 8 0 1 3 (by decide +kernel)
  · exact verify 3 0 2 3 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)

private theorem small_2_4_5 (a : Nat) (ha : a < 6) : Triple 2 4 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 1 0 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 4 0 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_2 (i j a : Nat) (hi : Free 2 i) (hj : Free 2 j) (ij : i < j) (ha : a < 2*2+2) : Triple 2 i j a := by
  unfold Free at hi hj
  have hi' : i=0 ∨ i=2 ∨ i=4 ∨ i=5 := by omega
  have hj' : j=0 ∨ j=2 ∨ j=4 ∨ j=5 := by omega
  rcases hi' with rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl <;>
    first | omega | exact small_2_0_2 a ha |
      exact small_2_0_4 a ha |
      exact small_2_0_5 a ha |
      exact small_2_2_4 a ha |
      exact small_2_2_5 a ha |
      exact small_2_4_5 a ha

private theorem small_3_0_2 (a : Nat) (ha : a < 8) : Triple 3 0 2 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 18 0 2 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_3_0_4 (a : Nat) (ha : a < 8) : Triple 3 0 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 12 0 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 6 0 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_3_0_6 (a : Nat) (ha : a < 8) : Triple 3 0 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 4 0 3 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 16 0 3 2 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_3_0_7 (a : Nat) (ha : a < 8) : Triple 3 0 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 2 0 1 3 (by decide +kernel)
  · exact verify 12 0 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 6 0 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 18 0 2 3 (by decide +kernel)
  · exact verify 2 3 1 2 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_3_2_4 (a : Nat) (ha : a < 8) : Triple 3 2 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 9 0 2 3 (by decide +kernel)
  · exact verify 8 0 1 3 (by decide +kernel)
  · exact verify 3 0 2 3 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 3 0 2 3 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)

private theorem small_3_2_6 (a : Nat) (ha : a < 8) : Triple 3 2 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 1 0 3 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 16 0 3 2 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_3_2_7 (a : Nat) (ha : a < 8) : Triple 3 2 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 9 0 2 3 (by decide +kernel)
  · exact verify 8 0 1 3 (by decide +kernel)
  · exact verify 3 0 2 3 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 24 0 2 3 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)

private theorem small_3_4_6 (a : Nat) (ha : a < 8) : Triple 3 4 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 1 0 3 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 4 0 3 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem small_3_4_7 (a : Nat) (ha : a < 8) : Triple 3 4 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 32 2 1 3 (by decide +kernel)
  · exact verify 33 0 2 3 (by decide +kernel)
  · exact verify 32 2 1 3 (by decide +kernel)
  · exact verify 36 0 2 3 (by decide +kernel)
  · exact verify 32 0 1 3 (by decide +kernel)
  · exact verify 3 0 2 3 (by decide +kernel)
  · exact verify 32 3 1 2 (by decide +kernel)
  · exact verify 32 2 1 3 (by decide +kernel)

private theorem small_3_6_7 (a : Nat) (ha : a < 8) : Triple 3 6 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 1 0 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 4 0 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 16 0 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_3 (i j a : Nat) (hi : Free 3 i) (hj : Free 3 j) (ij : i < j) (ha : a < 2*3+2) : Triple 3 i j a := by
  unfold Free at hi hj
  have hi' : i=0 ∨ i=2 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  have hj' : j=0 ∨ j=2 ∨ j=4 ∨ j=6 ∨ j=7 := by omega
  rcases hi' with rfl|rfl|rfl|rfl|rfl <;> rcases hj' with rfl|rfl|rfl|rfl|rfl <;>
    first | omega | exact small_3_0_2 a ha |
      exact small_3_0_4 a ha |
      exact small_3_0_6 a ha |
      exact small_3_0_7 a ha |
      exact small_3_2_4 a ha |
      exact small_3_2_6 a ha |
      exact small_3_2_7 a ha |
      exact small_3_4_6 a ha |
      exact small_3_4_7 a ha |
      exact small_3_6_7 a ha

private theorem small {n i j a : Nat} (hn : n ≤ 3)
    (hi : Free n i) (hj : Free n j) (ij : i < j) (ha : a < 2*n+2) : Triple n i j a := by
  obtain rfl|rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  · exact small_0 _ _ _ hi hj ij ha
  · exact small_1 _ _ _ hi hj ij ha
  · exact small_2 _ _ _ hi hj ij ha
  · exact small_3 _ _ _ hi hj ij ha

private def pad (k : Nat) := insertAt k (fun _ => false)

private theorem pad_goal {k t : Nat} (hk : k < t+1) (x : Vec) :
    goal (t+1) (pad k x) = goal t x := by
  have r (b : Nat) : pad k x (2*(t+1)+b) = x (2*t+b) := by
    unfold pad insertAt put clip
    simp [show ¬(2*k ≤ 2*(t+1)+b ∧ 2*(t+1)+b ≤ 2*k+1) by omega, show ¬2*(t+1)+b < 2*k by omega, show 2*(t+1)+b-2=2*t+b by omega]
  have a := r 0
  rw [Nat.add_zero,Nat.add_zero] at a
  rw [goal,goal,a,r 1]
  unfold pad
  rw [sum_eq hk _ _ 1 (by decide),sum_eq hk _ _ 0 (by decide)]
  simp [term]

theorem triple {n i j a : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (ha : a < 2*n+2) : Triple n i j a := by
  induction n generalizing i j a with
  | zero => exact small (by omega) hi hj ij ha
  | succ t ih =>
    by_cases hn : t+1 ≤ 3
    · exact small hn hi hj ij ha
    obtain ⟨k,hk,ki,kj,ka⟩ :
        ∃ k < t+1, (i < 2*k ∨ 2*k+1 < i) ∧ (j < 2*k ∨ 2*k+1 < j) ∧
          (a < 2*k ∨ 2*k+1 < a) := by
      by_cases b : i/2 ≠ 0 ∧ j/2 ≠ 0 ∧ a/2 ≠ 0
      · exact ⟨0,by omega,by omega,by omega,by omega⟩
      by_cases c : i/2 ≠ 1 ∧ j/2 ≠ 1 ∧ a/2 ≠ 1
      · exact ⟨1,by omega,by omega,by omega,by omega⟩
      by_cases d : i/2 ≠ 2 ∧ j/2 ≠ 2 ∧ a/2 ≠ 2
      · exact ⟨2,by omega,by omega,by omega,by omega⟩
      exact ⟨3,by omega,by omega,by omega,by omega⟩
    unfold Free at hi hj
    obtain ⟨x,y,z,xy,xz,p,q,r⟩ := ih (i:=clip k i) (j:=clip k j) (a:=clip k a)
      (by unfold Free clip;split <;> omega) (by unfold Free clip;split <;> omega)
      (by unfold clip;split <;> split <;> omega) (by unfold clip;split <;> omega)
    have agree (v w : Vec) (same : Agrees t (clip k i) (clip k j) v w) :
        Agrees (t+1) i j (pad k v) (pad k w) := by
      intro l hl il jl
      unfold pad insertAt put
      split
      · rfl
      apply same <;> unfold clip <;> (repeat' split) <;> omega
    have eq (v : Vec) : resp (t+1) a (pad k v) = resp t (clip k a) v := by
      have f : turn a (pad k v) = pad k (turn (clip k a) v) := by
        funext l
        unfold turn pad insertAt put clip
        split
        · subst l
          split <;> first | rfl | omega | simp
        · split
          · rfl
          dsimp only
          symm
          apply ite_eq_right
          split <;> split <;> omega
      rw [resp,resp,pad_goal hk,f,pad_goal hk]
    exact ⟨_,_,_,agree _ _ xy,agree _ _ xz,by rwa [eq,eq],by rwa [eq,eq],by rwa [eq,eq]⟩

end DeltaTriAnchor
