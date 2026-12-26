import DeltaFix
import DeltaAnchor
import DeltaFloor

/- Freeze an invertible coefficient matrix. All four positions are
   essential with the other three fixed, even if the encoder can flip
   polarity independently on each nonconstant face. -/
namespace DeltaPanel
open Cone DeltaSpec DeltaCore DeltaForm DeltaFloor DeltaCases DeltaFix

def keys (t : Nat) := [3*t+1, 3*t+2, 3*t+4, 3*t+5]
def idx (t i : Nat) := if i ≤ 3*t then i else 3*t+1
def panel (t : Nat) (M x : Vec) := insert (keys t) M (idx t) x
def answer (C : Circuit) (t : Nat) (M x : Vec) (h k : Bool) :=
  value C (3*(t+2)) (panel t M (pair t x h k))

private def f (a b c d u v h k : Bool) :=
  ((u ^^ (h && a)) ^^ (k && c)) && ((v ^^ (h && b)) ^^ (k && d))

private def score (t : Nat) (M x : Vec) (h k : Bool) :=
  f (M (3*t+1)) (M (3*t+2)) (M (3*t+4)) (M (3*t+5))
    (sum t 1 x) (sum t 2 x) h k

private theorem varied : ∀ a b c d u v : Bool, ((a && d) ^^ (b && c)) = true →
    ∃ h k l m : Bool, f a b c d u v h k ≠ f a b c d u v l m := by decide +kernel

private def Clash (a b c d e r s w : Bool) : Prop :=
  ∃ u h k l m : Bool, f a b c d u u h k = f a b c d u u l m ∧
    f e r s w u u h k ≠ f e r s w u u l m

private theorem essential : ∀ a b c d : Bool, ((a && d) ^^ (b && c)) = true →
    Clash a b c d (!a) b c d ∧ Clash a b c d a (!b) c d ∧
    Clash a b c d a b (!c) d ∧ Clash a b c d a b c (!d) := by
  unfold Clash
  decide +kernel

variable {t i j : Nat} {a b c d : Bool} {C : Circuit}

theorem member : i ∈ keys t ↔ coeff t i := by simp [coeff,keys]

private theorem eq (t : Nat) (M x : Vec) (h k : Bool) :
    target (t+2) (panel t M (pair t x h k)) = score t M x h k := by
  let y := panel t M (pair t x h k)
  have pre (j : Nat) (hj : j < 3*t) : y j = x j := by
    have mm : j ∉ keys t := fun h => by have v := member.mp h;unfold coeff at v;omega
    simp [y,panel,DeltaFix.insert,mm,idx,pair,show j ≤ 3*t by omega,show j ≠ 3*t by omega,show j ≠ 3*t+1 by omega]
  have s (r : Nat) (hr : r ≤ 2) : sum t r y = sum t r x := by
    apply DeltaCore.sum_agree _ _ _ hr
    intro p hp
    rw [term,term,pre _ (by omega),pre _ (by omega)]
  change target (t+2) y = _
  unfold target
  simp only [sum,s 1 (by decide),s 2 (by decide)]
  have lt : ¬3*t+3 ≤ 3*t := by omega
  simp +arith [score,f,term,y,panel,DeltaFix.insert,keys,pair,idx,lt,Nat.mul_add]

private theorem agree (t : Nat) (M x : Vec) (h k l m : Bool) :
    ∀ r < 3*(t+2), r ≠ 3*t → r ≠ 3*(t+1) →
      panel t M (pair t x h k) r = panel t M (pair t x l m) r := by
  intro r hr p q
  by_cases e : r ∈ keys t
  · simp [panel,DeltaFix.insert,e]
  have v : ¬coeff t r := fun h => e (member.mpr h)
  unfold coeff at v
  simp [panel,DeltaFix.insert,e,idx,pair,show r ≤ 3*t by omega,p,show r ≠ 3*t+1 by omega]

private theorem determines (ok : Omits C t) (M x : Vec) (h k l m : Bool)
    (e : answer C t M x h k = answer C t M x l m) :
    score t M x h k = score t M x l m := by
  rw [← eq,← eq]
  exact ok _ _ (agree _ _ _ _ _ _ _) e

private theorem eps (x : Vec) (h k : Bool) :
    score t (entry t a b c d) x h k = f a b c d (sum t 1 x) (sum t 2 x) h k := by
  simp +arith [score,entry]

private theorem signs (ok : Omits C t) (inv : ((a && d) ^^ (b && c)) = true) (x : Vec) :
    ∃ r : Bool, ∀ h k, answer C t (entry t a b c d) x h k =
      (f a b c d (sum t 1 x) (sum t 2 x) h k ^^ r) := by
  let g := answer C t (entry t a b c d) x
  let q := f a b c d (sum t 1 x) (sum t 2 x)
  have det (h k l m : Bool) (e : g h k = g l m) : q h k = q l m := by
    have u := determines ok _ _ _ _ _ _ e
    rwa [eps,eps] at u
  obtain ⟨h,k,l,m,ne⟩ := varied a b c d (sum t 1 x) (sum t 2 x) inv
  have d1 : g h k ≠ g l m := fun e => ne (det _ _ _ _ e)
  refine ⟨g h k ^^ q h k, fun i j => ?_⟩
  change g i j = (q i j ^^ (g h k ^^ q h k))
  exact (by decide +kernel : ∀ a b c u v w : Bool, a ≠ b → u ≠ v →
      (c=a → w=u) → (c=b → w=v) → c = (w ^^ (a ^^ u))) _ _ _ _ _ _
    d1 ne (det _ _ _ _) (det _ _ _ _)

private theorem seed (t : Nat) (pos : 1 ≤ t) (r : Bool) :
    ∃ x, sum t 1 x = r ∧ sum t 2 x = r := by
  let x : Vec := fun i => if i < 3 then r else false
  refine ⟨x,?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      simp [sum,term,x]
    have e : x (3*t) = false := by simp [x,show ¬ (3*t < 3) by omega]
    have w := ih (by omega)
    rw [sum,sum]
    simp [term,e,w]

private theorem live (pos : 1 ≤ t) (ok : Omits C t) (inv : ((a && d) ^^ (b && c)) = true)
    (i : Nat) (mem : i ∈ keys t) :
    ∃ x, value C (3*(t+2)) (panel t (entry t a b c d) x) ≠
      value C (3*(t+2)) (panel t (toggle (entry t a b c d) i) x) := by
  let M := entry t a b c d
  let N := toggle M i
  have test : Clash a b c d (N (3*t+1)) (N (3*t+2)) (N (3*t+4)) (N (3*t+5)) := by
    obtain ⟨z,w,v,h⟩ := essential a b c d inv
    rcases member.mp mem with rfl|rfl|rfl|rfl <;>
      simp +arith [N,M,toggle,entry] <;> assumption
  obtain ⟨u,h,k,l,m,e,q⟩ := test
  obtain ⟨x,hx,ky⟩ := seed t pos u
  obtain ⟨r,g⟩ := signs ok inv x
  have same : answer C t M x h k = answer C t M x l m := by
    unfold M
    rw [g,g,hx,ky,e]
  apply Classical.byContradiction
  intro fail
  have v (s w : Bool) : answer C t M x s w = answer C t N x s w :=
    Classical.byContradiction fun ne => fail ⟨pair t x s w,ne⟩
  have b0 := determines ok N x h k l m ((v _ _).symm.trans (same.trans (v _ _)))
  unfold score at b0
  rw [hx,ky] at b0
  exact q b0

theorem lower (pos : 1 ≤ t) (ok : Omits C t) (min : DeltaCharge.Minimal C)
    (inv : ((a && d) ^^ (b && c)) = true)
    (hi : coeff t i) (hj : coeff t j) (ne : i ≠ j)
    (ci : ctrl C i (entry t a b c d i)) (cj : ctrl C j (entry t a b c d j)) :
    4*t+7 ≤ C.gates.length := by
  let M := entry t a b c d
  let O : Vec := fun _ => false
  obtain ⟨h,k,l,m,ne'⟩ := varied a b c d (sum t 1 O) (sum t 2 O) inv
  have non : ∃ x y, value C (3*(t+2)) (panel t M x) ≠ value C (3*(t+2)) (panel t M y) := by
    refine ⟨pair t O h k,pair t O l m,fun eq => ne' ?_⟩
    have s := determines ok M O h k l m eq
    rwa [eps,eps] at s
  have nd : (keys t).Nodup := by simp +arith [keys]
  obtain ⟨K,len,r,w⟩ := DeltaFix.save C (3*(t+2)) (3*t+2) (keys t) M (idx t) nd
    (fun v h => by have z := member.mp h; unfold coeff at z;omega)
    (fun v _ _ => by unfold idx;split <;> omega)
    non (live pos ok inv) 2 (.inr ⟨rfl,min,i,member.mpr hi,j,member.mpr hj,ne,ci,cj⟩)
  have bound := DeltaAnchor.lower K t a b c d inv (by
    intro x
    obtain ⟨u,q⟩ := signs ok inv x
    refine ⟨u ^^ r,fun h k => ?_⟩
    change value K _ _ = (f _ _ _ _ _ _ _ _ ^^ _)
    rw [w]
    exact (congrArg (fun z => z ^^ r) (q h k)).trans (Bool.xor_assoc ..))
  have n : (keys t).length = 4 := rfl
  omega

end DeltaPanel
