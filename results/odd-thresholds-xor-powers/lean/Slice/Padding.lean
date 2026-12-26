import Slice.TagScore
namespace Slice.Padding
open Slice.Block
variable {m d : Nat}

def Aff (p : Word m → Bool) := ∀ x y, Diff p x y

theorem layer (p : Word m → Bool) (hp : Aff p) :
    ∃ H : Word m → Prop, Sub H ∧ m ≤ dimS H + 1 ∧
      ∀ a u, H u → p (xorWord a u) = p a := by
  let v : Word m → Word 1 := fun x => .cons (p x ^^ p (zero m)) .nil
  have hv : Lin v := by
    constructor
    · simp [v,zero]
    · intro x y
      unfold v
      rw [hp x y]
      simp only [xorWord,Word.cons.injEq,and_true]
      cases p x <;> cases p y <;> cases p (zero m) <;> rfl
  let b : Piece m := ⟨1,1,v,fun _ => false,hv⟩
  have h := TagScore.endpoint_balance b
  have he : TagScore.endpoint b ≤ 1 := (dimS_spec (reach_sub b [])).1
  refine ⟨vanish [b],vanish_sub _,by omega,?_⟩
  intro a u hu
  have z := hu b (by simp)
  change v u = zero 1 at z
  rw [hp a u]
  simp [v,zero] at z
  simp [z]

/-- Every linear parametrization of an affine-output witness for
    f(X)+pq has a slice losing at most one dimension, on which pq
    is constant and X alone is injective. Offsets of X are in f. -/
theorem strip (X : Word m → Word d) (hx : Lin X) (f : Word d → Bool)
    (p q : Word m → Bool) (hp : Aff p) (hq : Aff q)
    (joint : ∀ x y, X x = X y → p x = p y → q x = q y → x = y)
    (aff : Aff (fun x => f (X x) ^^ (p x && q x))) :
    ∃ (a : Word m) (H : Word m → Prop) (bit : Bool),
      Sub H ∧ m ≤ dimS H + 1 ∧ (∀ u, H u →
        (p (xorWord a u) && q (xorWord a u)) = bit) ∧
      (∀ u v, H u → H v → X u = X v → u = v) := by
  by_cases h : (∃ x, p x = false) ∧ ∃ x, p x = true
  · obtain ⟨⟨a,ha⟩,⟨x,hh⟩⟩ := h
    obtain ⟨H,h0,hs,hpH⟩ := layer p hp
    refine ⟨a,H,false,h0,hs,fun u hu => by simp [hpH _ _ hu,ha],?_⟩
    intro u v hu hv he
    have pu : p u = p (zero m) := by simpa using hpH (zero m) u hu
    have pv : p v = p (zero m) := by simpa using hpH (zero m) v hv
    apply joint _ _ he (pu.trans pv.symm)
    have dp : p (xorWord u v) = p (zero m) := by rw [hp u v,pu,pv]; simp
    have dx : X (xorWord u v) = zero d := by rw [hx.add,he,selfAdd]
    let F := fun z => f (X z) ^^ (p z && q z)
    have delta (w) : (F (xorWord w (xorWord u v)) ^^ F w) =
        (F (xorWord u v) ^^ F (zero m)) := by
      have hh : F (xorWord w (xorWord u v)) =
          (F w ^^ F (xorWord u v) ^^ F (zero m)) := aff _ _
      rw [hh]
      generalize F w = b; generalize F (xorWord u v) = c; generalize F (zero m) = e
      cases b <;> cases c <;> cases e <;> rfl
    have eq := (delta x).trans (delta a).symm
    unfold F at eq
    rw [hx.add x _,hx.add a _,dx,add0,add0,hp x _,hp a _,dp,ha,hh,hq x _,hq u v] at eq
    have twist (j l : Bool) : (j ^^ l ^^ l) = j := by cases j <;> cases l <;> rfl
    rw [twist,twist] at eq
    have rule (j l b c z e : Bool) :
        ((j ^^ (true && (b ^^ (c ^^ z ^^ e) ^^ e))) ^^ (j ^^ (true && b))) =
          ((l ^^ (false && q (xorWord a (xorWord u v)))) ^^ (l ^^ (false && q a))) → c = z := by
      simp only [Bool.false_and]
      cases j <;> cases l <;> cases b <;> cases c <;> cases z <;> cases e <;> decide
    exact rule (f (X x)) (f (X a)) (q x) (q u) (q v) (q (zero m)) eq
  · obtain ⟨G,hG,lg,hqG⟩ := layer q hq
    have same (x) : p x = p (zero m) := by
      cases e : p x <;> cases z : p (zero m)
      · rfl
      · exact False.elim (h ⟨⟨x,e⟩,⟨_,z⟩⟩)
      · exact False.elim (h ⟨⟨_,z⟩,⟨x,e⟩⟩)
      · rfl
    refine ⟨zero m,G,p (zero m) && q (zero m),hG,lg,fun u hu => by rw [same,hqG _ _ hu],?_⟩
    intro u v hu hv he
    apply joint _ _ he ((same _).trans (same _).symm)
    simpa using (hqG (zero m) _ hu).trans (hqG (zero m) _ hv).symm

/-- Two quadratic terms add two equations per copy, including four
    equations at two copies. This preserves precisely the equality test. -/
theorem same_indicator (n cost alpha : Nat) :
    2 * (cost + 2*n) = n * (alpha+4) ↔ 2*cost = n*alpha := by
  rw [Nat.mul_add n alpha 4]
  omega

theorem parameters :
    46 ≥ 2*22+2 ∧ 124^2+3 ≤ 2^(46/2) ∧ 6*(124+46)+4=1024 ∧
    20*1020*(22+1) < 2^(22-3) ∧ 124^2+1=15377 := by decide

end Slice.Padding
