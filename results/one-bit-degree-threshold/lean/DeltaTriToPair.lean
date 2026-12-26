import DeltaTriSeparate
import DeltaTriExchange
import DeltaTriShiftProof

/- Convert a circuit with its first and third inputs hidden into the
   live-signal model. Put their two visible coefficients at the end
   of the visible vector. No assumptions on unused gates are needed. -/
namespace DeltaTriTight
open DeltaBase List
open DeltaTri (term sums goal)
open DeltaTriCheck (Encodes shifted shifted_lower)
open DeltaTriExchange (FirstPair)
open DeltaRank (word)

variable {m n : Nat} {C : Cone.Circuit} {f : Wire}

private def pad (m : Nat) (z : Point) : Vec
  | 0 => h z
  | 1 => raw (2*m) z
  | 2 => k z
  | 3 => raw (2*m+1) z
  | i+4 => raw i z

private def signal : Nat → Wire
  | 0 => h
  | 1 => k
  | i+2 => raw i

private theorem signal_start (n : Nat) : (range (n+2)).map signal = start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega,range_succ,map_append,ih]
    simp [start,signal,range_succ]

private theorem pad_sum (m n c : Nat) (z : Point) :
    sums (n+2) c (pad m z) = (sums 2 c (pad m z) ^^ sums n c z.1) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    have step : term (n+2) c (pad m z) = term n c z.1 := by
      unfold term
      rw [show 2*(n+2)+c=2*n+c+4 by omega,show 2*(n+2)=2*n+4 by omega]
      rfl
    have endSum : sums (n+1) c z.1 = (sums n c z.1 ^^ term n c z.1) := rfl
    rw [show n.succ+2=(n+2)+1 by omega,sums,endSum,ih,step,Bool.xor_assoc]

private theorem pad_goal (m : Nat) (x : Vec) (s t : Bool) :
    goal (m+2) (pad m (x,s,t)) = target m none false false x s t := by
  rw [goal,pad_sum m m 1,pad_sum m m 0]
  simp [target,sums,term,pad,h,k,raw,Bool.xor_comm,Bool.xor_left_comm]

private def readout (C : Cone.Circuit) (m : Nat) : Wire :=
  fun z => DeltaSpec.value C (2*(m+2)) (pad m z)

private theorem readout_ok (ok : Encodes C (2*(m+2)) 0 2 (goal (m+2))) :
    Enc m none false false (readout C m) := by
  intro x s t u v eq
  rw [← pad_goal,← pad_goal]
  apply ok _ _ _ eq
  intro i _ h0 h2
  match i with
  | 0 => contradiction
  | 1 => rfl
  | 2 => contradiction
  | 3 => rfl
  | _+4 => rfl

private theorem allowed (m i : Nat) :
    Allowed signal (size m none+2) (fun z => (word (2*(m+2)) (pad m z))[i]?.getD false) := by
  by_cases hi : i < 2*(m+2)
  · have eq : (fun z => (word (2*(m+2)) (pad m z))[i]?.getD false) = fun z => pad m z i :=
      funext fun z => DeltaCore.get _ hi
    rw [eq]
    left
    have n : size m none = 2*m+2 := rfl
    match i with
    | 0 => exact ⟨0,by omega,rfl⟩
    | 1 => exact ⟨2*m+2,by omega,rfl⟩
    | 2 => exact ⟨1,by omega,rfl⟩
    | 3 => exact ⟨2*m+1+2,by omega,rfl⟩
    | j+4 => exact ⟨j+2,by omega,rfl⟩
  right
  refine ⟨false,?_⟩
  funext z
  rw [getElem?_eq_none (by simp [word];omega)]
  rfl

private theorem visible (enc : Enc m none false false f) (hm : 2 ≤ m) :
    Needs f signal (size m none+2) := by
  let x : Vec := fun i => decide (i=2*m+1)
  have vanish (j : Nat) (hj : j ≤ m) (c : Nat) : sums j c x = false := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sums,ih (by omega)]
      simp [term,x,show 2*j ≠ 2*m+1 by omega]
  have special (s t : Bool) : target m none false false x s t = (t && (s ^^ t)) := by
    rw [target,vanish _ (Nat.le_refl _) 1,vanish _ (Nat.le_refl _) 0]
    simp [x]
  intro i hi
  match i with
  | 0 =>
    refine ⟨(x,false,true),(x,true,true),?_,?_⟩
    · intro j _ hj
      cases j with
      | zero => contradiction
      | succ j => cases j <;> rfl
    intro e
    have := enc _ _ _ _ _ e
    rw [special,special] at this
    contradiction
  | 1 =>
    refine ⟨(x,false,false),(x,false,true),?_,?_⟩
    · intro j _ hj
      match j with
      | 0 => rfl
      | 1 => contradiction
      | _+2 => rfl
    intro e
    have := enc _ _ _ _ _ e
    rw [special,special] at this
    contradiction
  | i+2 =>
    have single := (enc.separate hm).single (by change 2 ≤ 2*m+2;omega)
    obtain ⟨z,w,e,agree,ne⟩ := single i (by omega)
    refine ⟨z,w,?_,ne⟩
    intro j _ hj
    match j with
    | 0 => exact congrArg Prod.fst e
    | 1 => exact congrArg Prod.snd e
    | j+2 => exact agree _ (by omega)

private theorem by_recipe (hm : 2 ≤ m) (hard : Hard m none) : FirstPair (m+2) := by
  intro C ok
  have enc := readout_ok ok
  have need := visible enc hm
  have var : DeltaTriPrune.Varies (readout C m) := by
    obtain ⟨x,y,_,ne⟩ := need 0 (by omega)
    exact ⟨x,y,ne⟩
  obtain ⟨b,ys,le,allowedExtra,run⟩ := DeltaBase.start C
    (fun z => word (2*(m+2)) (pad m z)) signal (size m none+2)
    (allowed m) (fun _ => rfl) need
  have clean := DeltaTriPrune.clean_start var allowedExtra run
  rw [signal_start] at clean
  have bound := hard _ _ _ enc _ clean
  change m+2 ≤ _ at bound
  change b+(2*m+2+2)+ys.length ≤ _ at le
  omega

/-- Transfer the live-signal lower bound to the original circuit
    model for the first two hidden multipliers. -/
theorem toPair {n : Nat} (hn : 3 ≤ n) (solved : ∀ m, 2 ≤ m → Hard m none) :
    FirstPair n := by
  by_cases e : n=3
  · subst n
    intro C ok
    apply shifted_lower (p:=false) (q:=false)
    have eq : shifted false false = goal 3 := by
      funext x
      simp [shifted,goal,sums,term]
    rw [eq]
    exact ok
  obtain ⟨m,hm,rfl⟩ : ∃ m, 2 ≤ m ∧ n=m+2 := ⟨n-2,by omega,by omega⟩
  exact by_recipe hm (solved _ hm)

end DeltaTriTight
