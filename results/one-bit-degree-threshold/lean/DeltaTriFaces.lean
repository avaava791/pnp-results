import DeltaTriSmall
import DeltaTriFour

namespace DeltaTriSmall
open Cone DeltaSpec HalfFamily LiftMap LiftSpec
open DeltaCore (pack get inside)
open DeltaForm (Vec)
open DeltaRank (word)
open DeltaDescent (miss)

def fn (x : Bits) := goal (pack x)

theorem upper : TailMin.solo 6 fn ≤ 7 := by
  let r := Aggregate.raw
  let a := Aggregate.join (r 0) (r 1) Bool.and
  let b := Aggregate.join (r 2) (r 3) Bool.and
  let p := Aggregate.join (Aggregate.join a b Bool.xor) (r 4) Bool.xor
  let q := Aggregate.join (Aggregate.join (r 0) (r 2) Bool.xor) (r 5) Bool.xor
  obtain ⟨D,len,ok⟩ := Aggregate.circuit (Aggregate.join p q Bool.and)
  exact Nat.le_trans (TailMin.solo_le (D:=D) (f:=fn) (fun x _ => ok x [])) (by omega)

open DeltaDegree in
theorem degree {k w P} (path : DeltaExpand.Path 6 k w P) :
    AtMost (6+k) 3 (fun x => fn (P x)) := by
  have r (i : Nat) (hi : i < 6) := linear path i hi
  exact .product (.add (.add (.product (r 0 (by decide)) (r 1 (by decide)))
    (.product (r 2 (by decide)) (r 3 (by decide))))
      (.raise (r 4 (by decide)) (by decide : 1 ≤ 2)))
    (.add (.add (r 0 (by decide)) (r 2 (by decide))) (r 5 (by decide)))

theorem project (x : Vec) : fn (word 6 x) = goal x := by
  simp only [fn,goal,get x (by decide : 0 < 6),get x (by decide : 1 < 6),
    get x (by decide : 2 < 6),get x (by decide : 3 < 6),
    get x (by decide : 4 < 6),get x (by decide : 5 < 6)]

def Agrees (i j : Nat) (x y : Vec) :=
  ∀ a < 6, a ≠ i → a ≠ j → x a = y a

def turn (a : Nat) (x : Vec) : Vec := fun b => if b = a then !x b else x b

def resp (a : Nat) (x : Vec) := (goal x,goal (turn a x))

def Triple (i j a : Nat) : Prop :=
  ∃ x y z : Vec, Agrees i j x y ∧ Agrees i j x z ∧
    resp a x ≠ resp a y ∧ resp a x ≠ resp a z ∧ resp a y ≠ resp a z

private def row (i j m b : Nat) : Vec :=
  fun k => if k=i then b.testBit 0 else if k=j then b.testBit 1 else m.testBit k


private def check (i j a m b c d : Nat) : Bool :=
  let f := fun k => resp a (row i j m k)
  (f b != f c) && (f b != f d) && (f c != f d)

private theorem verify {i j a : Nat} (m b c d : Nat)
    (h : check i j a m b c d = true) : Triple i j a := by
  have ok (b c : Nat) : Agrees i j (row i j m b) (row i j m c) := by
    intro k _ ki kj
    simp [row,ki,kj]
  simp only [check,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨_,_,_,ok b c,ok b d,h.1.1,h.1.2,h.2⟩

private theorem test_0_2 (a : Nat) (ha : a < 6) : Triple 0 2 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 3 0 1 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)

private theorem test_0_4 (a : Nat) (ha : a < 6) : Triple 0 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 4 3 0 2 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem test_0_5 (a : Nat) (ha : a < 6) : Triple 0 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 3 0 1 (by decide +kernel)
  · exact verify 12 2 3 0 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 6 2 0 3 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)

private theorem test_2_4 (a : Nat) (ha : a < 6) : Triple 2 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 1 3 0 2 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)

private theorem test_2_5 (a : Nat) (ha : a < 6) : Triple 2 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 8 2 3 1 (by decide +kernel)
  · exact verify 9 2 0 3 (by decide +kernel)
  · exact verify 8 3 0 1 (by decide +kernel)
  · exact verify 3 2 3 0 (by decide +kernel)
  · exact verify 8 3 2 1 (by decide +kernel)
  · exact verify 8 2 3 1 (by decide +kernel)

private theorem test_4_5 (a : Nat) (ha : a < 6) : Triple 4 5 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 1 3 0 1 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)
  · exact verify 4 3 0 1 (by decide +kernel)
  · exact verify 0 1 2 3 (by decide +kernel)
  · exact verify 0 2 1 3 (by decide +kernel)

theorem triple {i j a : Nat} (hi : i ∈ heavy) (hj : j ∈ heavy) (ij : i < j)
    (ha : a < 6) : Triple i j a := by
  simp only [heavy,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨ (i=0 ∧ j=5) ∨ (i=2 ∧ j=4) ∨ (i=2 ∧ j=5) ∨ (i=4 ∧ j=5) := by omega
  · exact test_0_2 a ha
  · exact test_0_4 a ha
  · exact test_0_5 a ha
  · exact test_2_4 a ha
  · exact test_2_5 a ha
  · exact test_4_5 a ha

theorem robust {V : Nat → Bool} {i j : Nat} (hi : i ∈ heavy) (hj : j ∈ heavy) (ij : i < j)
    (vi : V i = false) (vj : V j = false)
    (lower : ∀ C, Encodes C i j → 7 ≤ C.gates.length) :
    Robust 6 (7) fn V := by
  let w := word 6
  have same (x y : Vec) (e : Agrees i j x y) : Same 6 V (w x) (w y) := by
    intro l hl v
    have f := e l hl (by intro h;subst l;simp [vi] at v) (by intro h;subst l;simp [vj] at v)
    simp [w,word,hl,f]
  constructor
  · intro E sm
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_lt sm (lower E _)
    intro x y e eq
    rw [← project,← project]
    exact Classical.byContradiction fun ne => no ⟨_,inside _ _,_,inside _ _,same _ _ e,eq,ne⟩
  intro a ha
  obtain ⟨x,y,z,h,k,p,q,r⟩ := triple hi hj ij ha
  have flip_w (v : Vec) : flip (w v) a = w (turn a v) := by
    have len : (w v).length = 6 := by simp [w,word]
    apply bits_eq (n:=6) (by rw [flip_length,len]) (by simp [w,word])
    intro b hb
    by_cases e : a = b
    · subst b
      rw [flip_get _ _ (by omega)]
      change (!pack (word _ v) a) = pack (word _ (turn a v)) a
      rw [get _ ha,get _ ha]
      simp [turn]
    · rw [flip_other _ _ _ e]
      simp [w,word,hb,turn,Ne.symm e]
  have ans (v : Vec) : response fn a (w v) = resp a v := by
    rw [response,flip_w]
    unfold w
    rw [project,project];rfl
  refine ⟨_,inside _ _,_,inside _ _,_,inside _ _,same _ _ h,same _ _ k,?_⟩
  change Three _ _ (w x) (w y) (w z)
  simp only [Three,ans]
  exact ⟨p,q,r⟩

def Seven := ∀ i j, i ∈ heavy → j ∈ heavy → i < j → ∀ C, Encodes C i j → 7 ≤ C.gates.length

theorem strong (bound : Seven) (V : Nat → Bool) (two : 2 ≤ (miss heavy V).length) :
    Robust 6 7 fn V := by
  have nd : heavy.Nodup := by decide
  have d : (miss heavy V).Nodup := nd.filter _
  obtain ⟨i,j,ne,hi,hj⟩ : ∃ i j, i ≠ j ∧ i ∈ miss heavy V ∧ j ∈ miss heavy V := by
    generalize miss heavy V = l at two d ⊢
    match l with
    | [] => simp at two
    | [_] => simp at two
    | i::j::s =>
      exact ⟨i,j,fun eq => (List.nodup_cons.mp d).1 (by simp [eq]),by simp,by simp⟩
  obtain ⟨ui,vi⟩ := List.mem_filter.mp hi
  obtain ⟨uj,vj⟩ := List.mem_filter.mp hj
  simp only [Bool.not_eq_true'] at vi vj
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact robust ui uj h vi vj (bound _ _ ui uj h)
  · exact robust uj ui h vj vi (bound _ _ uj ui h)



end DeltaTriSmall

