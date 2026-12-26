import DeltaTriCore

namespace DeltaTri
open DeltaForm (Vec)
open DeltaRank (word)
open DeltaCore (inside get pack)
open DeltaSpec
open Cone HalfFamily LiftMap LiftSpec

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

private theorem small_2_0_2 (a : Nat) (ha : a < 4) : Triple 2 0 2 a := by
  obtain rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  · exact verify 2 3 0 1 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)

private theorem small_2 (i j a : Nat) (hi : Free 2 i) (hj : Free 2 j) (ij : i < j) (ha : a < 2*2) : Triple 2 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩ : (i=0 ∧ j=2) := by omega
  · exact small_2_0_2 a ha

private theorem small_3_0_2 (a : Nat) (ha : a < 6) : Triple 3 0 2 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 3 0 1 (by decide +kernel)
  · exact verify 8 3 1 2 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 18 2 0 3 (by decide +kernel)

private theorem small_3_0_4 (a : Nat) (ha : a < 6) : Triple 3 0 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 2 3 0 1 (by decide +kernel)
  · exact verify 12 2 3 0 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 6 2 0 3 (by decide +kernel)
  · exact verify 2 2 3 1 (by decide +kernel)
  · exact verify 2 3 2 1 (by decide +kernel)

private theorem small_3_2_4 (a : Nat) (ha : a < 6) : Triple 3 2 4 a := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  · exact verify 8 2 3 1 (by decide +kernel)
  · exact verify 9 2 0 3 (by decide +kernel)
  · exact verify 8 3 0 1 (by decide +kernel)
  · exact verify 3 2 3 0 (by decide +kernel)
  · exact verify 8 2 3 1 (by decide +kernel)
  · exact verify 3 2 3 0 (by decide +kernel)

private theorem small_3 (i j a : Nat) (hi : Free 3 i) (hj : Free 3 j) (ij : i < j) (ha : a < 2*3) : Triple 3 i j a := by
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ : (i=0 ∧ j=2) ∨ (i=0 ∧ j=4) ∨ (i=2 ∧ j=4) := by omega
  · exact small_3_0_2 a ha
  · exact small_3_0_4 a ha
  · exact small_3_2_4 a ha

private theorem small {n i j a : Nat} (hn : n ≤ 3) (hi : Free n i) (hj : Free n j) (ij : i < j) (ha : a < 2*n) : Triple n i j a := by
  have e : n=2 ∨ n=3 := by unfold Free at hi hj;omega
  rcases e with rfl|rfl
  · exact small_2 _ _ _ hi hj ij ha
  · exact small_3 _ _ _ hi hj ij ha

private def pad (k : Nat) := insertAt k (fun _ => false)
private theorem pad_goal {k t : Nat} (hk : k < t+1) (x : Vec) :
    goal (t+1) (pad k x) = goal t x := by
  unfold pad goal
  rw [sum_eq hk _ _ 1 (by decide),sum_eq hk _ _ 0 (by decide)]
  simp [term]

theorem triple {n i j a : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (ha : a < 2*n) : Triple n i j a := by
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

theorem robust {V : Nat → Bool} {n i j : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (vi : V i = false) (vj : V j = false)
    (lower : ∀ C, Encodes C n i j → 3*n-1 ≤ C.gates.length) :
    Robust (2*n) (3*n-1) (fn n) V := by
  let w := word (2*n)
  have same (x y : Vec) (e : Agrees n i j x y) : Same (2*n) V (w x) (w y) := by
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
    have len : (w v).length = 2*n := by simp [w,word]
    apply bits_eq (n:=2*n) (by rw [flip_length,len]) (by simp [w,word])
    intro b hb
    by_cases e : a = b
    · subst b
      rw [flip_get _ _ (by omega)]
      change (!pack (word _ v) a) = pack (word _ (turn a v)) a
      rw [get _ ha,get _ ha]
      simp [turn]
    · rw [flip_other _ _ _ e]
      simp [w,word,hb,turn,Ne.symm e]
  have ans (v : Vec) : response (fn n) a (w v) = resp n a v := by
    rw [response,flip_w]
    unfold w
    rw [project,project];rfl
  refine ⟨_,inside _ _,_,inside _ _,_,inside _ _,same _ _ h,same _ _ k,?_⟩
  change Three _ _ (w x) (w y) (w z)
  simp only [Three,ans]
  exact ⟨p,q,r⟩

end DeltaTri

