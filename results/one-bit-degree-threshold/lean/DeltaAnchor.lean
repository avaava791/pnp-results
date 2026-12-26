import DeltaCore
import DeltaReduce

/- Invertible changes of coordinates on the two distinguished bits.
   An auxiliary truth table transports only semantic statements.
   All gate counts and erasures refer to the original circuit. -/
namespace DeltaAnchor
open Cone DeltaForm DeltaSpec
open DeltaRank (word shift)
open DeltaReduce (balance route correction pair_eq insertAt clip sum_eq)

private def row (a c h k : Bool) : Bool := (h && a) ^^ (k && c)

private def warp (t : Nat) (a b c d : Bool) (x : Vec) : Vec :=
  pair t x (row a c (x (3*t)) (x (3*t+1))) (row b d (x (3*t)) (x (3*t+1)))

private theorem cancel : ∀ a b c d h k : Bool, ((a && d) ^^ (b && c)) = true →
    row d c (row a c h k) (row b d h k) = h ∧
    row b a (row a c h k) (row b d h k) = k := by decide +kernel

private theorem linear : ∀ a c h k x y : Bool,
    row a c (h ^^ x) (k ^^ y) = (row a c h k ^^ row a c x y) := by decide +kernel

variable {t j : Nat} {a b c d : Bool} {C : Circuit}

private theorem warp_pair (t : Nat) (a b c d : Bool) (x : Vec) (h k : Bool) :
    warp t a b c d (pair t x h k) = pair t x (row a c h k) (row b d h k) := by
  funext i
  simp [warp,pair]
  split <;> first | rfl | split <;> rfl

private theorem backwards (inv : ((a && d) ^^ (b && c)) = true) (t : Nat) (x : Vec) :
    warp t d b c a (warp t a b c d x) = x := by
  unfold warp
  have id := cancel a b c d (x (3*t)) (x (3*t+1)) inv
  funext i
  simp [pair,id.1,id.2]
  split <;> first | subst i; rfl | split <;> first | subst i; rfl | rfl

private theorem warp_shift (t : Nat) (a b c d : Bool) (z x y : Vec) :
    warp t a b c d (shift z x y) =
    shift (warp t a b c d z) (warp t a b c d x) (warp t a b c d y) := by
  funext i
  unfold shift warp pair
  simp only [linear]
  split <;> first | rfl | split <;> rfl

private theorem warp_congr {x y : Vec} (a b c d : Bool) (eq : ∀ i < 3*t+2, x i = y i) :
    ∀ i < 3*t+2, warp t a b c d x i = warp t a b c d y i := by
  intro i hi
  simp only [warp,pair,eq i hi,eq (3*t) (by omega),eq (3*t+1) (by omega)]

private theorem warp_put (hj : j < t) (a b c d : Bool) (x z : Vec) :
    warp t a b c d (put (3*j) x z) = put (3*j) x (warp t a b c d z) := by
  funext i
  by_cases hi : 3*j ≤ i ∧ i ≤ 3*j+2
  · simp [warp,put,pair,hi,show i ≠ 3*t by omega,show i ≠ 3*t+1 by omega]
  simp [warp,put,pair,hi,show ¬(3*t ≤ 3*j+2) by omega,show ¬(3*t+1 ≤ 3*j+2) by omega]

private def Model (C : Circuit) (t : Nat) (a b c d : Bool) : Prop :=
  ∀ x : Vec, ∃ p : Bool, ∀ h k : Bool, value C (3*t+2) (pair t x h k) =
    ((((sum t 1 x ^^ (h && a)) ^^ (k && c)) && ((sum t 2 x ^^ (h && b)) ^^ (k && d))) ^^ p)

private theorem auxiliary (inv : ((a && d) ^^ (b && c)) = true) (ok : Model C t a b c d) :
    ∃ A : Circuit, Anchored A t ∧ ∀ x : Vec,
      value A (3*t+2) x = value C (3*t+2) (warp t d b c a x) := by
  obtain ⟨A,_,val⟩ := TailMin.solo_optimal (3*t+2)
    (fun xs => value C (3*t+2) (warp t d b c a (DeltaCore.pack xs)))
  have eq (x : Vec) : value A (3*t+2) x = value C (3*t+2) (warp t d b c a x) := by
    refine (val _ (DeltaCore.inside _ x)).trans ?_
    have id : word (3*t+2) (warp t d b c a (DeltaCore.pack (word (3*t+2) x))) =
        word (3*t+2) (warp t d b c a x) :=
      List.map_eq_map_iff.mpr (fun i hi =>
        warp_congr d b c a (fun _ h => DeltaCore.get x h) i (List.mem_range.mp hi))
    exact congrArg (fun xs => eval C xs []) id
  refine ⟨A,?_,eq⟩
  intro x
  obtain ⟨p,hp⟩ := ok x
  refine ⟨p,?_⟩
  intro h k
  have e := cancel d b c a h k (by rw [Bool.and_comm d]; exact inv)
  rw [eq,warp_pair,hp,Bool.xor_assoc,Bool.xor_assoc (sum t 2 x)]
  change (((sum t 1 x ^^ row a c _ _) && (sum t 2 x ^^ row b d _ _)) ^^ p) = _
  rw [e.1,e.2,Bool.xor_comm (sum t 1 x),Bool.xor_comm (sum t 2 x)]

private theorem rigid (inv : ((a && d) ^^ (b && c)) = true) (ok : Model C t a b c d) :
    DeltaRank.NoPeriod C (3*t+2) := by
  obtain ⟨A,good,eq⟩ := auxiliary inv ok
  intro x y rel
  have h := DeltaPoly.rigid A t good (warp t a b c d x) (warp t a b c d y) (fun z => by
    change value A _ (shift z _ _) = _
    rw [eq,eq,eq,eq,warp_shift,backwards inv,backwards inv]
    exact rel _)
  have h' := warp_congr d b c a h
  rw [backwards inv,backwards inv] at h'
  exact h'

private theorem erase_step (K : Circuit) (hj : j < t+1) (ok : Model C (t+1) a b c d)
    (u : Vec) (e : Bool) (zero₁ : term j 1 u = false) (zero₂ : term j 2 u = false)
    (v : ∀ z : Vec, value K (3*(t+1)+2) z = (value C (3*(t+1)+2) (put (3*j) u z) ^^ e)) :
    ∃ D : Circuit, D.gates.length = K.gates.length ∧ Model D t a b c d := by
  obtain ⟨D,r,l,val⟩ := route K (3*(t+1)+2) (3*t+2) (clip j) (correction t j u)
    (fun i hi => by unfold clip; split <;> omega)
  refine ⟨D,l,?_⟩
  intro x
  obtain ⟨s,valid⟩ := ok (insertAt j u x)
  refine ⟨s ^^ (e ^^ r),?_⟩
  intro h k
  rw [val,v,pair_eq hj,valid,sum_eq hj u x 1 (by decide),sum_eq hj u x 2 (by decide)]
  simp only [zero₁,zero₂,Bool.xor_false,Bool.xor_assoc]

private theorem isolated (inv : ((a && d) ^^ (b && c)) = true) (ok : Model C t a b c d)
    (avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*t,
      g.left ≠ .input i ∧ g.right ≠ .input i) :
    4*t+1 ≤ C.gates.length := by
  have no := rigid inv ok
  have l := DeltaRank.bound C (3*t+2) no
  have r := DeltaRank.affine_bound_no_out C (3*t) _ avoid no (by omega)
  have m := balance C.gates
  omega

private theorem lowerModel (inv : ((a && d) ^^ (b && c)) = true) (ok : Model C t a b c d) :
    4*t+1 ≤ C.gates.length := by
  induction t generalizing C with
  | zero => exact isolated inv ok (fun _ _ _ _ l => by omega)
  | succ t ih =>
    by_cases used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i < 3*(t+1),
        g.left = .input i ∨ g.right = .input i
    · obtain ⟨g,hg,gn,i,hi,inp⟩ := used
      let j := i/3
      have hj : j < t+1 := by unfold j; omega
      obtain ⟨A,good,eq⟩ := auxiliary inv ok
      obtain ⟨K,x,e,le,z₁,z₂,v⟩ := DeltaErase.erase_neutral C (3*(t+1)+2) (3*j) (by omega)
        ⟨g,hg,gn,i,by unfold j; omega,by unfold j; omega,inp⟩
        (fun u v bad => by
          obtain ⟨z,h⟩ := DeltaPoly.sep A _ good j hj u v bad
          rw [eq,eq,warp_put hj,warp_put hj] at h
          exact ⟨_,h⟩)
        (fun u => by
          obtain ⟨y,z,h⟩ := DeltaPoly.non A _ good j hj u
          rw [eq,eq,warp_put hj,warp_put hj] at h
          exact ⟨_,_,h⟩)
      obtain ⟨D,len,m⟩ := erase_step K hj ok x e z₁ z₂ v
      have h := ih m
      omega
    · apply isolated inv ok
      intro g hg h i l
      exact ⟨fun e => used ⟨g,hg,h,i,l,Or.inl e⟩,fun e => used ⟨g,hg,h,i,l,Or.inr e⟩⟩

theorem lower (C : Circuit) (t : Nat) (a b c d : Bool)
    (inv : ((a && d) ^^ (b && c)) = true)
    (ok : ∀ x : Vec, ∃ p : Bool, ∀ h k : Bool, value C (3*t+2) (pair t x h k) =
      ((((sum t 1 x ^^ (h && a)) ^^ (k && c)) && ((sum t 2 x ^^ (h && b)) ^^ (k && d))) ^^ p)) :
    4*t+1 ≤ C.gates.length :=
  lowerModel inv ok

end DeltaAnchor
