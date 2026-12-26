import DeltaBiasRows
import DeltaCore

namespace DeltaBias
open DeltaForm DeltaSpec DeltaReduce Cone HalfFamily
open DeltaCore (pack inside get sum_agree)
open DeltaRank (word)
open LiftMap LiftSpec

def fn (n : Nat) (x : Bits) := goal n (pack x)

theorem project (n : Nat) (x : Vec) : fn n (word (3*n+2) x) = goal n x := by
  have h (c : Nat) (hc : c ≤ 2) : sum n c (pack (word (3*n+2) x)) = sum n c x := by
    apply sum_agree _ _ _ hc
    intro j hj
    rw [term,term,get x (by omega),get x (by omega)]
  rw [fn,goal,goal,h 1 (by decide),h 2 (by decide),get x (by omega),get x (by omega)]

theorem upper (n : Nat) : TailMin.solo (3*n+2) (fn n) ≤ 4*n+1 := by
  have build (c a t : Nat) :
      Aggregate.Realizes (2*t) (fun x _ => sum t c (pack x) ^^ pack x a) := by
    induction t with
    | zero => simpa [sum,pack] using Aggregate.raw a
    | succ t ih =>
      have prod := Aggregate.join (Aggregate.raw (3*t)) (Aggregate.raw (3*t+c)) Bool.and
      have e := Aggregate.join ih prod Bool.xor
      rw [show 2*t+(0+0+1)+1 = 2*(t+1) by omega] at e
      simpa only [sum,term,pack,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm] using e
  obtain ⟨D,len,ok⟩ := Aggregate.circuit
    (Aggregate.join (build 1 (3*n) n) (build 2 (3*n+1) n) Bool.and)
  exact Nat.le_trans (TailMin.solo_le (D:=D) (fun x _ => ok x [])) (by omega)

private def pad (k : Nat) := insertAt k (fun _ => false)

private theorem pad_goal {k t : Nat} (hk : k < t+1) (x : Vec) :
    goal (t+1) (pad k x) = goal t x := by
  have r (b : Nat) : pad k x (3*(t+1)+b) = x (3*t+b) := by
    unfold pad insertAt put clip
    simp [show ¬(3*k ≤ 3*(t+1)+b ∧ 3*(t+1)+b ≤ 3*k+2) by omega, show ¬3*(t+1)+b < 3*k by omega, show 3*(t+1)+b-3=3*t+b by omega]
  have a := r 0
  rw [Nat.add_zero,Nat.add_zero] at a
  rw [goal,goal,a,r 1]
  unfold pad
  rw [sum_eq hk _ _ 1 (by decide),sum_eq hk _ _ 2 (by decide)]
  simp [term]

theorem triple {n i j a : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (ha : a < 3*n+2) : Triple n i j a := by
  induction n generalizing i j a with
  | zero => exact small (by omega) hi hj ij ha
  | succ t ih =>
    by_cases hn : t+1 ≤ 3
    · exact small hn hi hj ij ha
    obtain ⟨k,hk,ki,kj,ka⟩ :
        ∃ k < t+1, (i < 3*k ∨ 3*k+2 < i) ∧ (j < 3*k ∨ 3*k+2 < j) ∧
          (a < 3*k ∨ 3*k+2 < a) := by
      by_cases b : i/3 ≠ 0 ∧ j/3 ≠ 0 ∧ a/3 ≠ 0
      · exact ⟨0,by omega,by omega,by omega,by omega⟩
      by_cases c : i/3 ≠ 1 ∧ j/3 ≠ 1 ∧ a/3 ≠ 1
      · exact ⟨1,by omega,by omega,by omega,by omega⟩
      by_cases d : i/3 ≠ 2 ∧ j/3 ≠ 2 ∧ a/3 ≠ 2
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
    (lower : ∀ C, Encodes C n i j → 4*n+1 ≤ C.gates.length) :
    Robust (3*n+2) (4*n+1) (fn n) V := by
  let w := word (3*n+2)
  have same (x y : Vec) (e : Agrees n i j x y) : Same (3*n+2) V (w x) (w y) := by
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
    have len : (w v).length = 3*n+2 := by simp [w,word]
    apply bits_eq (n:=3*n+2) (by rw [flip_length,len]) (by simp [w,word])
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

end DeltaBias
