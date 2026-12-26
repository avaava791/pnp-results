import DeltaQuadGain
import DeltaQuadAlgebra
import DeltaBiasRate

namespace DeltaQuad
open List HalfFamily Cone DeltaDerivative DeltaCone TripleSpec
open TailMin (solo fee)
open Forest (toggle outside cat flip_cube)

variable {N H d : Nat} {f : Bits → Bool}

/-- For quadratic targets both arity and circuit size give linear bounds. -/
theorem linear (hard : Hard N H d f) (full : Essential N f) (quad : Quadratic N f)
    (hn : 2 ≤ N) (pos : 0 < H) :
    3*d ≤ 2*N+2 ∧ H ≤ 3*(H-d)+1 ∧ 3*d ≤ 2*H+1 := by
  have a := algebra_sharp hard full quad hn pos (Forest.gain hard.1 pos)
  obtain ⟨c,k⟩ := DeltaCone.bound hard full
  have upper : H ≤ 3*(H-d)+1 := by
    by_cases hi : N ≤ H-1
    · omega
    · exact Nat.le_trans k (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  refine ⟨a,upper,?_⟩
  have le : d ≤ H := by
    by_cases h : 1 < H
    · omega
    obtain ⟨E,cheap,l⟩ := (LimitRate.minimax pos).1 N f hard.1
    exact Nat.le_trans (hard.2 E cheap) (Nat.le_trans l (MaxAffine.coefficients H pos).2.2.1)
  omega

theorem excluded (hard : Hard N H (MaxAffine.rate H) f) (full : Essential N f)
    (quad : Quadratic N f) (hn : 2 ≤ N) : H ≤ 55 := by
  by_cases z : 0 < H
  · have a := (linear hard full quad hn z).2.1
    have u := DeltaBias.quadratic H
    by_cases l : H-MaxAffine.rate H ≤ 18
    · omega
    have p := Nat.mul_le_mul_left (H-MaxAffine.rate H)
      (show 37 ≤ H-MaxAffine.rate H+18 by omega)
    omega
  omega

private theorem as_parity (x : Bits) (A : List Nat) : Cut.xorOn x A = parity A x := by
  induction A with
  | nil => rfl
  | cons a t ih => rw [Cut.xorOn,parity,ih]

private theorem covered {A B C : List Nat} (s : Setting N A B C)
    (len : A.length+B.length+C.length=N) (i : Nat) (hi : i < N) :
    i ∈ A++B++C := by
  apply Classical.byContradiction
  intro bad
  have nd : (i::(A++B++C)).Nodup := nodup_cons.mpr ⟨bad,s.nd⟩
  have a : (i::(A++B++C)).length ≤ (List.range N).length := by
    apply nd.length_le_of_subset
    intro j hj
    apply mem_range.mpr
    rcases mem_cons.mp hj with rfl|h
    · exact hi
    · exact s.within _ h
  rw [length_cons,length_append,length_append,length_range] at a
  omega

theorem triangle {A B C : List Nat} (s : Setting N A B C)
    (len : A.length+B.length+C.length=N) :
    Essential N (q A B C) ∧ Quadratic N (q A B C) := by
  constructor
  · intro i hi
    obtain ⟨x,hx,h⟩ := (TripleMix.shape s).live _ (covered s len i hi)
    exact ⟨_,flip_cube hx i,x,hx,fun j _ e => by rw [flip_other _ _ _ (Ne.symm e)],h⟩
  intro i hi
  have a := (TripleMix.shape s).left
  have b := (TripleMix.shape s).cycle.left
  have c := (TripleMix.shape s).cycle.cycle.left
  obtain ⟨na,nb,ab⟩ := nodup_append.mp a
  obtain ⟨_,nc,bc⟩ := nodup_append.mp b
  obtain ⟨_,_,ca⟩ := nodup_append.mp c
  have inA (j) (h : j ∈ A) := s.within j (by simp [h])
  have inB (j) (h : j ∈ B) := s.within j (by simp [h])
  have inC (j) (h : j ∈ C) := s.within j (by simp [h])
  have m := covered s len i hi
  simp only [mem_append] at m
  rcases m with (p|p)|p
  · have r : i ∉ B := fun h => ab _ p _ h rfl
    have t : i ∉ C := fun h => ca _ h _ p rfl
    refine ⟨B++C,false,b,by simp [r,t],?_,?_⟩
    · intro j h;exact (mem_append.mp h).elim (inB j) (inC j)
    intro x hx
    simp only [diff,q,as_parity,cat,toggle hx hi na p,outside r,outside t]
    generalize parity A x = v;generalize parity B x = w;generalize parity C x = z
    cases v <;> cases w <;> cases z <;> rfl
  · have r : i ∉ A := fun h => ab _ h _ p rfl
    have t : i ∉ C := fun h => bc _ p _ h rfl
    refine ⟨C++A,false,c,by simp [r,t],?_,?_⟩
    · intro j h;exact (mem_append.mp h).elim (inC j) (inA j)
    intro x hx
    simp only [diff,q,as_parity,cat,toggle hx hi nb p,outside r,outside t]
    generalize parity A x = v;generalize parity B x = w;generalize parity C x = z
    cases v <;> cases w <;> cases z <;> rfl
  · have r : i ∉ A := fun h => ca _ p _ h rfl
    have t : i ∉ B := fun h => bc _ h _ p rfl
    refine ⟨A++B,true,a,by simp [r,t],?_,?_⟩
    · intro j h;exact (mem_append.mp h).elim (inA j) (inB j)
    intro x hx
    simp only [diff,q,as_parity,cat,toggle hx hi nc p,outside r,outside t]
    generalize parity A x = v;generalize parity B x = w;generalize parity C x = z
    cases v <;> cases w <;> cases z <;> rfl

theorem balanced (H : Nat) (pos : 3 ≤ H) :
    ∃ f, Essential H f ∧ Quadratic H f ∧ Hard H H (2*H/3) f := by
  obtain ⟨A,B,C,s,ab,bc,len,_,price⟩ := GlobalBounds.blocks pos
  obtain ⟨full,quad⟩ := triangle s len
  refine ⟨_,full,quad,(TripleLower.exact_size s).trans len,?_⟩
  intro E cheap
  rw [← price]
  have one : Ports.One H (q A B C) (fee H E (q A B C)) (solo H E) :=
    LimitRate.one_iff.mpr ⟨E,Nat.le_refl _,Nat.le_refl _⟩
  exact (TripleLower.lower (TripleMix.shape s) ab bc one (by omega)).1

/-- D₂, restricted to all-essential targets with affine first differences. -/
def Optimal (H d : Nat) :=
  (∃ N f, 2 ≤ N ∧ Essential N f ∧ Quadratic N f ∧ Hard N H d f) ∧
  ∀ N f, 2 ≤ N → Essential N f → Quadratic N f → solo N f = H →
    ∃ E, solo N E < H ∧ fee N E f ≤ d

theorem unique {d' : Nat} (a : Optimal H d) (b : Optimal H d') : d = d' := by
  obtain ⟨⟨N,F,p,full,q,h⟩,lo⟩ := a
  obtain ⟨⟨M,G,r,live,z,k⟩,up⟩ := b
  obtain ⟨E,c,u⟩ := up _ _ p full q h.1
  obtain ⟨A,s,t⟩ := lo _ _ r live z k.1
  exact Nat.le_antisymm (Nat.le_trans (h.2 E c) u) (Nat.le_trans (k.2 A s) t)

/-- The error is at most one gate, with equality of both bounds
    off the residue class H ≡ 1 (mod 3). -/
theorem bounds (H : Nat) (pos : 3 ≤ H) :
    ∃ d, Optimal H d ∧ 2*H/3 ≤ d ∧ d ≤ (2*H+1)/3 ∧
      (H%3 ≠ 1 → d = 2*H/3) := by
  let P := fun s => ∃ N f, 2 ≤ N ∧ Essential N f ∧ Quadratic N f ∧ Hard N H (H-s) f
  obtain ⟨f,full,quad,h⟩ := balanced H pos
  have init : P (H-2*H/3) := by
    unfold P
    rw [show H-(H-2*H/3)=2*H/3 by omega]
    exact ⟨_,_,by omega,full,quad,h⟩
  obtain ⟨s,⟨N,F,hn,ess,q,hard⟩,minimal⟩ := DeltaProfile.first P _ init
  have low := minimal _ init
  have high := (linear hard ess q hn (by omega)).2.2
  refine ⟨H-s,⟨⟨N,F,hn,ess,q,hard⟩,?_⟩,by omega,by omega,by omega⟩
  intro M G hm need affine size
  apply Classical.byContradiction
  intro no
  have bad : P (s-1) := by
    refine ⟨M,G,hm,need,affine,size,?_⟩
    intro E cheap
    have lt : ¬ fee M E G ≤ H-s := fun w => no ⟨E,cheap,w⟩
    omega
  have := minimal _ bad
  omega

/-- Integer modulus for D₂(H)/H → 2/3. -/
theorem modulus (j H : Nat) (pos : 3 ≤ H) (large : 2*j < H) :
    ∃ d, Optimal H d ∧ j*(3*d) < j*(2*H)+H ∧ j*(2*H) < j*(3*d)+H := by
  obtain ⟨d,ok,l,u,_⟩ := bounds H pos
  have a := Nat.mul_le_mul_left j (show 3*d ≤ 2*H+1 by omega)
  have b := Nat.mul_le_mul_left j (show 2*H ≤ 3*d+2 by omega)
  rw [Nat.mul_add,Nat.mul_one] at a
  rw [Nat.mul_add] at b
  exact ⟨d,ok,by omega,by omega⟩

end DeltaQuad
