import DeltaTriPin
import DeltaTriExtract

namespace DeltaTriTight
open DeltaTri (sums term insertAt put clip)
open DeltaTriRank (Affine)
open DeltaTriPath (Mixed)
variable {m : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

def BothHidden (f : Wire) :=
  (∃ x t, f (x,false,t) ≠ f (x,true,t)) ∧ (∃ x s, f (x,s,false) ≠ f (x,s,true))

theorem BothHidden.hidden (h : BothHidden f) : Hidden f := by
  obtain ⟨x,t,e⟩ := h.1
  exact ⟨(x,false,t),(x,true,t),rfl,e⟩

theorem Hidden.varies (h : Hidden f) : DeltaTriPrune.Varies f := by
  obtain ⟨x,y,_,ne⟩ := h
  exact ⟨x,y,ne⟩

private theorem linear (m : Nat) : Affine (sums m 0) := by
  induction m with
  | zero => exact .const _
  | succ m ih =>
    have e : sums (m+1) 0 = fun x => sums m 0 x ^^ x (2*m) := by
      funext x; simp [sums,term]
    rw [e];exact ih.add (.raw _)

private def offset (m : Nat) (p q a : Bool) (x : Vec) :=
  (a && (sums m 0 x ^^ p ^^ true)) ^^ q

private theorem affine (m : Nat) (p q a : Bool) : Affine (offset m p q a) := by
  cases a
  · simp [offset,Affine]
  · have z := (((linear m).add (.const p)).add (.const true)).add (.const q)
    simpa [offset,Affine] using z

private theorem diffs (a : Bool) (x : Vec) (s t : Bool) :
    ((target m (some a) p q x s false ^^ target m (some a) p q x s true) =
      (sums m 1 x ^^ (s ^^ offset m p q (!a) x))) ∧
    ((target m (some a) p q x false t ^^ target m (some a) p q x true t) =
      (sums m 1 x ^^ (t ^^ offset m p q a x))) := by
  unfold target offset
  simp only [Option.map_some,Option.getD_some]
  generalize sums m 0 x = u
  generalize sums m 1 x = v
  revert p q a s t u v
  decide +kernel

private theorem transfer {A F : Bool → Bool → Bool}
    (enc : ∀ s t u v, F s t = F u v → A s t = A u v)
    (ch : ∃ s t u v, A s t ≠ A u v) (s t u v : Bool) :
    (F s t ^^ F u v) = (A s t ^^ A u v) := by
  obtain ⟨i,j,k,l,e⟩ := ch
  have flip : F i j ≠ F k l := fun h => e (enc i j k l h)
  have atPoint (b c : Bool) : F b c = (A b c ^^ (F i j ^^ A i j)) := by
    have z : ∀ a b c d r t : Bool, a ≠ b → c ≠ d → (r=c → t=a) → (r=d → t=b) →
        r = (t ^^ (c ^^ a)) := by decide +kernel
    exact z _ _ _ _ _ _ e flip (enc b c i j) (enc b c k l)
  rw [atPoint s t,atPoint u v]
  exact (by decide : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b)) _ _ _

theorem Enc.mixed {a : Bool} (enc : Enc m (some a) p q f) :
    Mixed m (proj id f) ∧ Mixed m (fun x s t => f (x,t,s)) := by
  have tr (x : Vec) (s t u v : Bool) :
      (f (x,s,t) ^^ f (x,u,v)) =
      (target m (some a) p q x s t ^^ target m (some a) p q x u v) := by
    refine transfer (F:=fun i j => f (x,i,j)) (enc x) ?_ s t u v
    let i := !(sums m 1 x ^^ offset m p q (!a) x)
    refine ⟨i,false,i,true,?_⟩
    have e := (diffs (m:=m) (p:=p) (q:=q) a x i false).1
    intro z
    rw [z,Bool.xor_self] at e
    exact (by decide : ∀ a b : Bool, false ≠ (a ^^ ((!(a ^^ b)) ^^ b))) _ _ e
  constructor
  · refine ⟨_,affine m p q (!a),fun x s => ?_⟩
    exact (tr x s false s true).trans (diffs a x s false).1
  · refine ⟨_,affine m p q a,fun x t => ?_⟩
    exact (tr x false t true t).trans (diffs a x false t).2

def coefs (a : Bool) (m : Nat) : Vec := fun i => if i = 2*m then a else !a

private theorem stable (m : Nat) (d x : Vec) (c : Nat) (hc : c ≤ 1) :
    sums m c (insertAt m d x) = sums m c x := by
  have go (i : Nat) (hi : i ≤ m) : sums i c (insertAt m d x) = sums i c x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e (l : Nat) (hl : l < 2*m) : insertAt m d x l = x l := by
        simp [insertAt,put,clip,hl,Nat.not_le_of_lt hl]
      rw [sums,sums,ih (by omega),term,term,e _ (by omega),e _ (by omega)]
  exact go _ (Nat.le_refl _)

theorem Enc.freeze (enc : Enc m none p q f) (a : Bool) :
    Enc m (some a) p q (f ∘ DeltaTriTight.pin m (coefs a m)) := by
  intro x s t u v eq
  have changeTarget (l r : Bool) :
      target m none p q (insertAt m (coefs a m) x) l r =
      target m (some a) p q x l r := by
    rw [target,target,stable _ _ _ _ (by decide),stable _ _ _ _ (by decide)]
    simp [insertAt,put,coefs]
  rw [← changeTarget,← changeTarget]
  exact enc _ _ _ _ _ eq

def restrict (m : Nat) : Option Bool → Point → Point
  | none => pin m (coefs false m)
  | some _ => id

theorem Enc.restrict (enc : Enc m a p q f) :
    Enc m (some (a.getD false)) p q (f ∘ restrict m a) := by
  cases a
  · exact enc.freeze false
  · exact enc

theorem slice_ok (m : Nat) (a : Option Bool) : Slice (restrict m a) (2*m) (size m a) := by
  cases a with
  | some a =>
    refine ⟨rfl,rfl,fun _ _ => rfl,?_⟩
    simp [size]
    omega
  | none =>
    refine ⟨rfl,rfl,?_,?_⟩
    · intro i hi
      funext x s t
      simp [proj,raw,restrict,pin,insertAt,put,clip,hi,Nat.not_le_of_lt hi]
    intro i hi b
    simp [size] at hi
    refine ⟨coefs false m i,?_⟩
    funext x s t
    simp [proj,raw,restrict,pin,insertAt,put,b,show i ≤ 2*m+1 by omega]

private theorem mixed_var {g : DeltaTriPath.Signal} (mix : Mixed m g) :
    ∃ s, g (fun _ => false) s false ≠ g (fun _ => false) s true := by
  obtain ⟨v,_,d⟩ := mix
  let x : Vec := fun _ => false
  let s := !(sums m 1 x ^^ v x)
  refine ⟨s,?_⟩
  have e := d x s
  intro z
  change g x s false = g x s true at z
  rw [z,Bool.xor_self] at e
  exact (by decide : ∀ a b : Bool, false ≠ (a ^^ ((!(a ^^ b)) ^^ b))) _ _ e

theorem Enc.both (enc : Enc m a p q f) : BothHidden f := by
  have ⟨one,two⟩ := enc.restrict.mixed
  obtain ⟨s,d⟩ := mixed_var one
  obtain ⟨t,e⟩ := mixed_var two
  cases a <;> exact ⟨⟨_,t,e⟩,⟨_,s,d⟩⟩

end DeltaTriTight
