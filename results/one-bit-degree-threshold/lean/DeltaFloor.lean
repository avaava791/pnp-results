import DeltaCoeff
import DeltaCore
import DeltaReduce

/- A one-bit encoder permitting arbitrary decoding without any two
   specified leading coordinates has cost at least 4*n - 3. -/
namespace DeltaFloor
open Cone HalfFamily DeltaCore DeltaForm DeltaSpec DeltaReduce
open DeltaRank (word)

variable {n t i j : Nat} {S : List Nat} {F : Bits → Bool}

theorem choose (valid : Valid n S) (hs : 2 ≤ S.length) :
    ∃ i j : Nat, i < j ∧ j < n ∧ 3*i ∈ S ∧ 3*j ∈ S := by
  cases S with
  | nil => simp at hs
  | cons a S =>
    cases S with
    | nil => simp at hs
    | cons b T =>
      have ha : a ∈ a::b::T := List.mem_cons_self
      have hb : b ∈ a::b::T := List.mem_cons_of_mem _ List.mem_cons_self
      have ne : a ≠ b := fun h => (List.nodup_cons.mp valid.1).1 (by rw [h]; simp)
      obtain ⟨i,hi,rfl⟩ := valid.2 a ha
      obtain ⟨j,hj,rfl⟩ := valid.2 b hb
      by_cases l : i < j
      · exact ⟨i,j,l,hj,ha,hb⟩
      · exact ⟨j,i,by omega,hi,hb,ha⟩

/-- The second moved coordinate stays intact when rearranging the
    preceding triples. -/
def rotate (t i a : Nat) := if a < 3*(t+1) then move t i a else a
def relocate (t i j a : Nat) := rotate t i (move (t+1) j a)

theorem rotate_sum (hi : i < t+1) (x : Vec) (c : Nat) (hc : c ≤ 2) :
    sum (t+2) c (fun a => x (rotate t i a)) = sum (t+2) c x := by
  have low : sum (t+1) c (fun a => x (rotate t i a)) =
      sum (t+1) c (fun a => x (move t i a)) := by
    apply DeltaCore.sum_agree _ _ _ hc
    intro b hb
    rw [term,term]
    simp [rotate,show 3*b<3*(t+1) by omega,show 3*b+c<3*(t+1) by omega]
  rw [sum,low,shift_sum hi x c hc,show sum (t+2) c x = (sum (t+1) c x ^^ term (t+1) c x) from rfl]
  simp [term,rotate,show ¬ (3*(t+1)+c<3*(t+1)) by omega]

theorem preserve (hi : i < j) (hj : j < t+2) (x : Vec) :
    target (t+2) (fun a => x (relocate t i j a)) = target (t+2) x := by
  have e (c : Nat) (hc : c ≤ 2) :
      sum (t+2) c (fun a => x (relocate t i j a)) = sum (t+2) c x :=
    (shift_sum hj (fun a => x (rotate t i a)) c hc).trans
      (rotate_sum (by omega : i < t+1) x c hc)
  rw [target,target,e 1 (by decide),e 2 (by decide)]

theorem indices (hi : i < j) (hj : j < t+2) (a : Nat) (ha : a < 3*(t+2)) :
    relocate t i j a < 3*(t+2) ∧
    (relocate t i j a = 3*t → a = 3*i) ∧
    (relocate t i j a = 3*(t+1) → a = 3*j) := by
  let b := move (t+1) j a
  have small : b < 3*(t+2) := by unfold b move clip; (repeat' split) <;> omega
  have eqi : b = 3*i → a = 3*i := by unfold b move clip; (repeat' split) <;> omega
  have eqj : b = 3*(t+1) → a = 3*j := by unfold b move clip; (repeat' split) <;> omega
  change rotate t i b < 3*(t+2) ∧ (rotate t i b = 3*t → a = 3*i) ∧
    (rotate t i b = 3*(t+1) → a = 3*j)
  unfold rotate move clip
  (repeat' split) <;> omega

def Omits (C : Circuit) (t : Nat) :=
  ∀ x y : Vec, (∀ a < 3*(t+2), a ≠ 3*t → a ≠ 3*(t+1) → x a = y a) →
    value C (3*(t+2)) x = value C (3*(t+2)) y → target (t+2) x = target (t+2) y

theorem reorder (valid : Valid (t+2) S) (hs : 2 ≤ S.length) (ok : Carries (t+2) S F) :
    ∃ D : Circuit, D.gates.length = TailMin.solo (3*(t+2)) F ∧ Omits D t := by
  obtain ⟨i,j,hi,hj,mi,mj⟩ := choose valid hs
  obtain ⟨C,len,good⟩ := TailMin.solo_optimal (3*(t+2)) F
  obtain ⟨D,b,l,v⟩ := route C (3*(t+2)) (3*(t+2)) (relocate t i j) (fun _ => false)
    (fun a ha => (indices hi hj a ha).1)
  have eq (x : Vec) :
      value D (3*(t+2)) x = (F (word (3*(t+2)) (fun a => x (relocate t i j a))) ^^ b) := by
    rw [v]
    simp only [Bool.xor_false]
    exact congrArg (fun p => p ^^ b) (good _ (inside _ _))
  refine ⟨D,l.trans len,?_⟩
  intro x y same e
  rw [eq,eq,Bool.xor_left_inj] at e
  rw [← preserve hi hj x,← preserve hi hj y]
  apply ok _ _ _ e
  intro a ha ne
  obtain ⟨small,ei,ej⟩ := indices hi hj a ha
  exact same _ small (fun h => ne ((ei h).symm ▸ mi)) (fun h => ne ((ej h).symm ▸ mj))

theorem lower_with
    (extract : ∀ (C : Circuit) (t : Nat), 1 ≤ t → Omits C t →
      ∃ K : Circuit, K.gates.length + 4 ≤ C.gates.length ∧ Anchored K t)
    (base : ∀ (C : Circuit) (t : Nat), Anchored C t → 4*t+1 ≤ C.gates.length)
    (big : 3 ≤ n) (valid : Valid n S) (hs : 2 ≤ S.length) (ok : Carries n S F) :
    4*n ≤ TailMin.solo (3*n) F + 3 := by
  obtain ⟨t,rfl⟩ : ∃ t : Nat, n = t+2 := ⟨n-2,by omega⟩
  obtain ⟨D,len,omits⟩ := reorder valid hs ok
  obtain ⟨K,le,good⟩ := extract D t (by omega) omits
  have b := base K t good
  omega

theorem lower (big : 3 ≤ n) (valid : Valid n S) (hs : 2 ≤ S.length) (ok : Carries n S F) :
    4*n ≤ TailMin.solo (3*n) F + 3 :=
  lower_with DeltaCoeff.extract DeltaReduce.lower big valid hs ok

end DeltaFloor
