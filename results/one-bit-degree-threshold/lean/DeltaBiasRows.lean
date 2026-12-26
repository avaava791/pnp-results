import DeltaBias

/- A fibre with three different responses to a flip. For n ≤ 3
   we exhibit the three rows by their two hidden bits and a single
   common word. The kernel checks every row at the stated indices. -/
namespace DeltaBias
open DeltaForm DeltaSpec DeltaReduce

def turn (a : Nat) (x : Vec) : Vec := fun b => if b = a then !x b else x b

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

private theorem small_0 (i j a : Nat) (hi : Free 0 i) (hj : Free 0 j) (ij : i < j) (ha : a < 3*0+2) : Triple 0 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩ :
      (i=0 ∧ j=1) := by omega
  · exact small_0_0_1 a ha

private theorem small_1_0_3 (a : Nat) (ha : a < 5) : Triple 1 0 3 a := by
  obtain rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  · exact verify 4 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 4 1 2 3 (by decide +kernel)

private theorem small_1_0_4 (a : Nat) (ha : a < 5) : Triple 1 0 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 8 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_1_3_4 (a : Nat) (ha : a < 5) : Triple 1 3 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 1 1 2 3 (by decide +kernel)
  · exact verify 1 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_1 (i j a : Nat) (hi : Free 1 i) (hj : Free 1 j) (ij : i < j) (ha : a < 3*1+2) : Triple 1 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
  · exact small_1_0_3 a ha
  · exact small_1_0_4 a ha
  · exact small_1_3_4 a ha

private theorem small_2_0_3 (a : Nat) (ha : a < 8) : Triple 2 0 3 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 20 1 2 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 34 2 1 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 20 1 2 3 (by decide +kernel)

private theorem small_2_0_6 (a : Nat) (ha : a < 8) : Triple 2 0 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 4 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 40 1 2 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 12 2 1 3 (by decide +kernel)
  · exact verify 12 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 4 1 2 3 (by decide +kernel)

private theorem small_2_0_7 (a : Nat) (ha : a < 8) : Triple 2 0 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 24 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 18 1 2 3 (by decide +kernel)
  · exact verify 10 1 2 3 (by decide +kernel)
  · exact verify 10 2 1 3 (by decide +kernel)
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_2_3_6 (a : Nat) (ha : a < 8) : Triple 2 3 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 34 2 1 3 (by decide +kernel)
  · exact verify 33 2 1 3 (by decide +kernel)
  · exact verify 33 1 2 3 (by decide +kernel)
  · exact verify 32 1 2 3 (by decide +kernel)
  · exact verify 5 0 1 2 (by decide +kernel)
  · exact verify 5 1 2 3 (by decide +kernel)
  · exact verify 32 2 1 3 (by decide +kernel)
  · exact verify 32 1 2 3 (by decide +kernel)

private theorem small_2_3_7 (a : Nat) (ha : a < 8) : Triple 2 3 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 18 1 2 3 (by decide +kernel)
  · exact verify 17 1 2 3 (by decide +kernel)
  · exact verify 17 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 3 1 2 3 (by decide +kernel)
  · exact verify 3 0 1 2 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 16 2 1 3 (by decide +kernel)

private theorem small_2_6_7 (a : Nat) (ha : a < 8) : Triple 2 6 7 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 1 1 2 3 (by decide +kernel)
  · exact verify 1 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 8 1 2 3 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_2 (i j a : Nat) (hi : Free 2 i) (hj : Free 2 j) (ij : i < j) (ha : a < 3*2+2) : Triple 2 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=3) ∨ (i=0 ∧ j=6) ∨ (i=0 ∧ j=7) ∨ (i=3 ∧ j=6) ∨ (i=3 ∧ j=7) ∨ (i=6 ∧ j=7) := by omega
  · exact small_2_0_3 a ha
  · exact small_2_0_6 a ha
  · exact small_2_0_7 a ha
  · exact small_2_3_6 a ha
  · exact small_2_3_7 a ha
  · exact small_2_6_7 a ha

private theorem small_3_0_3 (a : Nat) (ha : a < 11) : Triple 3 0 3 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 20 1 2 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 34 2 1 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 148 2 1 3 (by decide +kernel)
  · exact verify 84 2 1 3 (by decide +kernel)
  · exact verify 84 1 2 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 20 1 2 3 (by decide +kernel)

private theorem small_3_0_6 (a : Nat) (ha : a < 11) : Triple 3 0 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 132 1 2 3 (by decide +kernel)
  · exact verify 132 2 1 3 (by decide +kernel)
  · exact verify 168 1 2 3 (by decide +kernel)
  · exact verify 148 2 1 3 (by decide +kernel)
  · exact verify 140 2 1 3 (by decide +kernel)
  · exact verify 140 1 2 3 (by decide +kernel)
  · exact verify 132 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 6 2 1 3 (by decide +kernel)
  · exact verify 132 2 1 3 (by decide +kernel)
  · exact verify 132 1 2 3 (by decide +kernel)

private theorem small_3_0_9 (a : Nat) (ha : a < 11) : Triple 3 0 9 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 4 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 40 1 2 3 (by decide +kernel)
  · exact verify 20 2 1 3 (by decide +kernel)
  · exact verify 12 2 1 3 (by decide +kernel)
  · exact verify 12 1 2 3 (by decide +kernel)
  · exact verify 132 2 1 3 (by decide +kernel)
  · exact verify 68 2 1 3 (by decide +kernel)
  · exact verify 68 1 2 3 (by decide +kernel)
  · exact verify 4 2 1 3 (by decide +kernel)
  · exact verify 4 1 2 3 (by decide +kernel)

private theorem small_3_0_10 (a : Nat) (ha : a < 11) : Triple 3 0 10 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 24 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)
  · exact verify 18 1 2 3 (by decide +kernel)
  · exact verify 10 1 2 3 (by decide +kernel)
  · exact verify 10 2 1 3 (by decide +kernel)
  · exact verify 130 1 2 3 (by decide +kernel)
  · exact verify 66 1 2 3 (by decide +kernel)
  · exact verify 66 2 1 3 (by decide +kernel)
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 2 2 1 3 (by decide +kernel)

private theorem small_3_3_6 (a : Nat) (ha : a < 11) : Triple 3 3 6 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 162 2 1 3 (by decide +kernel)
  · exact verify 161 2 1 3 (by decide +kernel)
  · exact verify 161 1 2 3 (by decide +kernel)
  · exact verify 160 1 2 3 (by decide +kernel)
  · exact verify 133 0 1 2 (by decide +kernel)
  · exact verify 133 1 2 3 (by decide +kernel)
  · exact verify 160 2 1 3 (by decide +kernel)
  · exact verify 21 0 1 2 (by decide +kernel)
  · exact verify 21 2 1 3 (by decide +kernel)
  · exact verify 160 2 1 3 (by decide +kernel)
  · exact verify 160 1 2 3 (by decide +kernel)

private theorem small_3_3_9 (a : Nat) (ha : a < 11) : Triple 3 3 9 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 34 2 1 3 (by decide +kernel)
  · exact verify 33 2 1 3 (by decide +kernel)
  · exact verify 33 1 2 3 (by decide +kernel)
  · exact verify 32 1 2 3 (by decide +kernel)
  · exact verify 5 0 1 2 (by decide +kernel)
  · exact verify 5 1 2 3 (by decide +kernel)
  · exact verify 160 2 1 3 (by decide +kernel)
  · exact verify 96 2 1 3 (by decide +kernel)
  · exact verify 96 1 2 3 (by decide +kernel)
  · exact verify 32 2 1 3 (by decide +kernel)
  · exact verify 32 1 2 3 (by decide +kernel)

private theorem small_3_3_10 (a : Nat) (ha : a < 11) : Triple 3 3 10 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 18 1 2 3 (by decide +kernel)
  · exact verify 17 1 2 3 (by decide +kernel)
  · exact verify 17 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 3 1 2 3 (by decide +kernel)
  · exact verify 3 0 1 2 (by decide +kernel)
  · exact verify 144 1 2 3 (by decide +kernel)
  · exact verify 80 1 2 3 (by decide +kernel)
  · exact verify 80 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 16 2 1 3 (by decide +kernel)

private theorem small_3_6_9 (a : Nat) (ha : a < 11) : Triple 3 6 9 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 258 2 1 3 (by decide +kernel)
  · exact verify 257 2 1 3 (by decide +kernel)
  · exact verify 257 1 2 3 (by decide +kernel)
  · exact verify 272 2 1 3 (by decide +kernel)
  · exact verify 264 2 1 3 (by decide +kernel)
  · exact verify 264 1 2 3 (by decide +kernel)
  · exact verify 256 1 2 3 (by decide +kernel)
  · exact verify 5 0 1 2 (by decide +kernel)
  · exact verify 5 1 2 3 (by decide +kernel)
  · exact verify 256 2 1 3 (by decide +kernel)
  · exact verify 256 1 2 3 (by decide +kernel)

private theorem small_3_6_10 (a : Nat) (ha : a < 11) : Triple 3 6 10 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 130 1 2 3 (by decide +kernel)
  · exact verify 129 1 2 3 (by decide +kernel)
  · exact verify 129 2 1 3 (by decide +kernel)
  · exact verify 144 1 2 3 (by decide +kernel)
  · exact verify 136 1 2 3 (by decide +kernel)
  · exact verify 136 2 1 3 (by decide +kernel)
  · exact verify 128 1 2 3 (by decide +kernel)
  · exact verify 3 1 2 3 (by decide +kernel)
  · exact verify 3 0 1 2 (by decide +kernel)
  · exact verify 128 1 2 3 (by decide +kernel)
  · exact verify 128 2 1 3 (by decide +kernel)

private theorem small_3_9_10 (a : Nat) (ha : a < 11) : Triple 3 9 10 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  · exact verify 2 1 2 3 (by decide +kernel)
  · exact verify 1 1 2 3 (by decide +kernel)
  · exact verify 1 2 1 3 (by decide +kernel)
  · exact verify 16 1 2 3 (by decide +kernel)
  · exact verify 8 1 2 3 (by decide +kernel)
  · exact verify 8 2 1 3 (by decide +kernel)
  · exact verify 128 1 2 3 (by decide +kernel)
  · exact verify 64 1 2 3 (by decide +kernel)
  · exact verify 64 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

private theorem small_3 (i j a : Nat) (hi : Free 3 i) (hj : Free 3 j) (ij : i < j) (ha : a < 3*3+2) : Triple 3 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=3) ∨ (i=0 ∧ j=6) ∨ (i=0 ∧ j=9) ∨ (i=0 ∧ j=10) ∨ (i=3 ∧ j=6) ∨ (i=3 ∧ j=9) ∨ (i=3 ∧ j=10) ∨ (i=6 ∧ j=9) ∨ (i=6 ∧ j=10) ∨ (i=9 ∧ j=10) := by
        obtain rfl|rfl|rfl|rfl : i=0 ∨ i=3 ∨ i=6 ∨ i=9 := by omega
        all_goals simp <;> omega
  · exact small_3_0_3 a ha
  · exact small_3_0_6 a ha
  · exact small_3_0_9 a ha
  · exact small_3_0_10 a ha
  · exact small_3_3_6 a ha
  · exact small_3_3_9 a ha
  · exact small_3_3_10 a ha
  · exact small_3_6_9 a ha
  · exact small_3_6_10 a ha
  · exact small_3_9_10 a ha

theorem small {n i j a : Nat} (hn : n ≤ 3)
    (hi : Free n i) (hj : Free n j) (ij : i < j) (ha : a < 3*n+2) : Triple n i j a := by
  obtain rfl|rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  · exact small_0 _ _ _ hi hj ij ha
  · exact small_1 _ _ _ hi hj ij ha
  · exact small_2 _ _ _ hi hj ij ha
  · exact small_3 _ _ _ hi hj ij ha

end DeltaBias
