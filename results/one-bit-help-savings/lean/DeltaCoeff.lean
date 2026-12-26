import DeltaReduce
import CenterGate

/- Freeze the two coefficient columns to the identity matrix.
   Each of the four entries is essential even with the other
   three frozen. Every intermediate restriction is nonconstant. -/
namespace DeltaCoeff
open Cone DeltaSpec DeltaForm CenterGate

private def cons (a : Bool) (x : Vec) : Vec
  | 0 => a
  | i+1 => x i

private def scene (n : Nat) (p : Vec → Vec) : Scene Vec :=
  ⟨fun x => DeltaRank.word n (p x),fun _ => []⟩

private theorem cut (C : Circuit) (n : Nat) (a : Bool)
    (live : ∃ x, value C (n+1) (cons a x) ≠ value C (n+1) (cons (!a) x))
    (non : ∃ x y, value C (n+1) (cons a x) ≠ value C (n+1) (cons a y)) :
    ∃ (K : Circuit) (b : Bool), K.gates.length < C.gates.length ∧
      ∀ x, value K n x = (value C (n+1) (cons a x) ^^ b) := by
  let O : Vec := fun _ => false
  let A := scene (n+1) (cons a)
  let B := scene (n+1) (cons (!a))
  let D := scene n id
  have start (w : Wire) : ∃ y, val D [] y = norm O (val A [] w) := by
    cases w with
    | gate _ | message _ => exact ⟨.fixed false,rfl⟩
    | fixed b => cases b <;> exact ⟨.fixed false,rfl⟩
    | input i =>
      cases i with
      | zero =>
        refine ⟨.fixed false,funext fun x => ?_⟩
        simp [val,A,scene,norm,Cone.read,DeltaRank.raw,cons]
      | succ i =>
        refine ⟨.input i,funext fun x => ?_⟩
        simp [val,D,A,scene,norm,Cone.read,DeltaRank.raw,cons,O]
  have same (_ : True) (w : Wire) : Good O (val A [] w) (val B [] w) := by
    cases w with
    | gate _ | message _ | fixed _ => exact Or.inr fun _ => rfl
    | input i =>
      cases i with
      | zero => left; intro x; simp [val,A,scene,Cone.read,DeltaRank.raw,cons]
      | succ i => right; intro x; simp [val,A,B,scene,Cone.read,DeltaRank.raw,cons]
  obtain ⟨gs,tr,le,form,cond⟩ := CenterGate.compile A B D O True start same C.gates
  refine ⟨⟨gs,tr C.out⟩,value C (n+1) (cons a O),?_,fun x => congrFun (form C.out) x⟩
  apply Nat.lt_of_le_of_ne le
  intro e
  rcases cond trivial e C.out with constant|stable
  · obtain ⟨x,y,d⟩ := non
    exact d ((constant x).trans (constant y).symm)
  · obtain ⟨x,d⟩ := live
    exact d (stable x)

private def stack (a b c d : Bool) (x : Vec) : Vec :=
  cons a (cons b (cons c (cons d x)))

private theorem cut4 (C : Circuit) (n : Nat)
    (A : ∃ x, value C (n+4) (stack true false false true x) ≠
              value C (n+4) (stack false false false true x))
    (B : ∃ x, value C (n+4) (stack true false false true x) ≠
              value C (n+4) (stack true true false true x))
    (G : ∃ x, value C (n+4) (stack true false false true x) ≠
              value C (n+4) (stack true false true true x))
    (D : ∃ x, value C (n+4) (stack true false false true x) ≠
              value C (n+4) (stack true false false false x))
    (non : ∃ x y, value C (n+4) (stack true false false true x) ≠
                  value C (n+4) (stack true false false true y)) :
    ∃ (K : Circuit) (b : Bool), K.gates.length + 4 ≤ C.gates.length ∧
      ∀ x, value K n x = (value C (n+4) (stack true false false true x) ^^ b) := by
  obtain ⟨u,v,h⟩ := non
  obtain ⟨x,hx⟩ := A
  obtain ⟨y,hy⟩ := B
  obtain ⟨z,hz⟩ := G
  obtain ⟨w,hw⟩ := D
  unfold stack at h hx hy hz hw
  let tail := fun x => cons false (cons false (cons true x))
  let tail' := fun x => cons false (cons true x)
  have diff : ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c) := by decide +kernel
  obtain ⟨J,p,l,hp⟩ := cut C (n+3) true ⟨tail x,hx⟩ ⟨tail u,tail v,h⟩
  obtain ⟨L,q,m,hq⟩ := cut J (n+2) false
    ⟨tail' y,by rw [hp,hp]; exact diff _ _ _ hy⟩
    ⟨tail' u,tail' v,by rw [hp,hp]; exact diff _ _ _ h⟩
  obtain ⟨M,r,k,hr⟩ := cut L (n+1) false
    ⟨cons true z,by rw [hq,hq,hp,hp]; exact diff _ _ _ (diff _ _ _ hz)⟩
    ⟨cons true u,cons true v,by rw [hq,hq,hp,hp]; exact diff _ _ _ (diff _ _ _ h)⟩
  obtain ⟨K,s,j,hs⟩ := cut M n true
    ⟨w,by rw [hr,hr,hq,hq,hp,hp]; exact diff _ _ _ (diff _ _ _ (diff _ _ _ hw))⟩
    ⟨u,v,by rw [hr,hr,hq,hq,hp,hp]; exact diff _ _ _ (diff _ _ _ (diff _ _ _ h))⟩
  refine ⟨K,p ^^ (q ^^ (r ^^ s)),by omega,fun x => ?_⟩
  rw [hs,hr,hq,hp,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_assoc]
  rfl

private def index (t i : Nat) :=
  if i = 3*t+1 then 0 else if i = 3*t+2 then 1
  else if i = 3*t+3 then 3*t+5 else if i = 3*t+4 then 2 else if i = 3*t+5 then 3 else i+4

private def panel (t : Nat) (x : Vec) (a b c d h k : Bool) (i : Nat) :=
  stack a b c d (pair t x h k) (index t i)

private theorem pre {t i : Nat} (x : Vec) (a b c d h k : Bool) (hi : i < 3*t) :
    panel t x a b c d h k i = x i := by
  simp [panel,index,stack,cons,pair,show i ≠ 3*t by omega,
    show i ≠ 3*t+1 by omega,show i ≠ 3*t+2 by omega,show i ≠ 3*t+3 by omega,
    show i ≠ 3*t+4 by omega,show i ≠ 3*t+5 by omega]

private theorem sums (t : Nat) (x : Vec) (a b c d h k : Bool) :
    sum (t+2) 1 (panel t x a b c d h k) = ((sum t 1 x ^^ (h && a)) ^^ (k && c)) ∧
    sum (t+2) 2 (panel t x a b c d h k) = ((sum t 2 x ^^ (h && b)) ^^ (k && d)) := by
  have pref (n : Nat) (hn : n ≤ t) (i : Nat) (hi : i ≤ 2) :
      sum n i (panel t x a b c d h k) = sum n i x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum,sum,ih (by omega),term,term,pre x a b c d h k (by omega),
        pre x a b c d h k (by omega)]
  constructor <;> rw [sum,sum,pref t (by omega) _ (by omega)] <;>
    simp [term,panel,index,stack,cons,pair,Nat.mul_add]

private theorem agree (t : Nat) (x : Vec) (a b c d h k h' k' : Bool)
    (i : Nat) (hi : i < 3*(t+2)) (p : i ≠ 3*t) (q : i ≠ 3*(t+1)) :
    panel t x a b c d h k i = panel t x a b c d h' k' i := by
  by_cases lo : i < 3*t
  · rw [pre x _ _ _ _ _ _ lo,pre x _ _ _ _ _ _ lo]
  rcases (show i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+4 ∨ i = 3*t+5 by omega)
    with e | e | e | e <;> subst i <;> simp [panel,index,stack,cons]

private def data (t : Nat) (C : Circuit) (a b c d : Bool) (z : Vec) :=
  value C (3*t+2+4) (stack a b c d z)

private def score (t : Nat) (x : Vec) (a b c d h k : Bool) :=
  ((sum t 1 x ^^ (h && a)) ^^ (k && c)) && ((sum t 2 x ^^ (h && b)) ^^ (k && d))

private def OK (t : Nat) (C : Circuit) :=
  ∀ (x : Vec) (a b c d h k h' k' : Bool),
    data t C a b c d (pair t x h k) = data t C a b c d (pair t x h' k') →
    score t x a b c d h k = score t x a b c d h' k'

private theorem arrange (C : Circuit) (t : Nat)
    (ok : ∀ x y : Vec, (∀ i < 3*(t+2), i ≠ 3*t → i ≠ 3*(t+1) → x i = y i) →
       value C (3*(t+2)) x = value C (3*(t+2)) y →
       (sum (t+2) 1 x && sum (t+2) 2 x) = (sum (t+2) 1 y && sum (t+2) 2 y)) :
    ∃ K : Circuit, K.gates.length = C.gates.length ∧ OK t K := by
  obtain ⟨K,r,e,h⟩ := DeltaReduce.route C (3*(t+2)) (3*t+2+4) (index t) (fun _ => false)
      (fun i hi => by unfold index; split <;> repeat' first | omega | split)
  refine ⟨K,e,?_⟩
  intro x a b c d i j i' j' eq
  unfold data at eq
  rw [h,h] at eq
  simp only [Bool.xor_false] at eq
  have un : ∀ u v r : Bool, (u ^^ r) = (v ^^ r) → u = v := by decide +kernel
  have z := ok _ _ (agree t x a b c d i j i' j') (un _ _ _ eq)
  rw [(sums t x a b c d i j).1,(sums t x a b c d i j).2,
      (sums t x a b c d i' j').1,(sums t x a b c d i' j').2] at z
  exact z

private theorem seeds (t : Nat) (pos : 1 ≤ t) (r : Bool) :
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
    have f := ih (by omega)
    rw [sum,sum,f.1,f.2]
    simp [term,e]

private theorem answer (t : Nat) (C : Circuit) (ok : OK t C) (x : Vec) :
    ∃ b, ∀ h k : Bool, data t C true false false true (pair t x h k) =
      (((h ^^ sum t 1 x) && (k ^^ sum t 2 x)) ^^ b) := by
  let u := sum t 1 x
  let v := sum t 2 x
  let R := fun h k => data t C true false false true (pair t x h k)
  let f := fun h k => (h ^^ u) && (k ^^ v)
  have dis (h k p q : Bool) (he : R h k = R p q) : f h k = f p q := by
    have z := ok x true false false true h k p q he
    simpa [score,f,u,v,Bool.xor_comm] using z
  have l : f u v = false := by simp [f]
  have r : f (!u) (!v) = true := by simp [f]
  have pn : R u v ≠ R (!u) (!v) := by
    intro eq
    have m := dis _ _ _ _ eq
    rw [l,r] at m
    contradiction
  refine ⟨R u v,fun h k => ?_⟩
  have e (a : R h k = R u v) : f h k = false := (dis _ _ _ _ a).trans l
  have e' (a : R h k = R (!u) (!v)) : f h k = true := (dis _ _ _ _ a).trans r
  exact (by decide +kernel : ∀ i j d c : Bool,
    i ≠ j → (d=i → c=false) → (d=j → c=true) → d = (c ^^ i)) _ _ _ _ pn e e'

private theorem witness (t : Nat) (C : Circuit) (ok : OK t C)
    (a b c d : Bool) (x : Vec) (h k p q : Bool)
    (same : ((h ^^ sum t 1 x) && (k ^^ sum t 2 x)) =
            ((p ^^ sum t 1 x) && (q ^^ sum t 2 x)))
    (diff : score t x a b c d h k ≠ score t x a b c d p q) :
    ∃ z, data t C true false false true z ≠ data t C a b c d z := by
  obtain ⟨e,w⟩ := answer t C ok x
  apply Classical.byContradiction
  intro no
  have eq (z : Vec) : data t C true false false true z = data t C a b c d z :=
    Classical.byContradiction fun h => no ⟨z,h⟩
  apply diff
  apply ok x a b c d
  rw [← eq,← eq,w,w,same]

theorem extract (C : Circuit) (t : Nat) (pos : 1 ≤ t)
    (ok : ∀ x y : Vec, (∀ i < 3*(t+2), i ≠ 3*t → i ≠ 3*(t+1) → x i = y i) →
       value C (3*(t+2)) x = value C (3*(t+2)) y →
       (sum (t+2) 1 x && sum (t+2) 2 x) = (sum (t+2) 1 y && sum (t+2) 2 y)) :
    ∃ K : Circuit, K.gates.length + 4 ≤ C.gates.length ∧ Anchored K t := by
  obtain ⟨D,len,g⟩ := arrange C t ok
  obtain ⟨x,hx,kx⟩ := seeds t pos true
  obtain ⟨y,hy,ky⟩ := seeds t pos false
  have a := witness t D g false false false true x true false true true
    (by simp [hx,kx]) (by simp [score,hx,kx])
  have b := witness t D g true true false true y false false true false
    (by simp [hy,ky]) (by simp [score,hy,ky])
  have c := witness t D g true false true true y false false false true
    (by simp [hy,ky]) (by simp [score,hy,ky])
  have d := witness t D g true false false false x false true true true
    (by simp [hx,kx]) (by simp [score,hx,kx])
  have non : data t D true false false true (pair t y false false) ≠
      data t D true false false true (pair t y true true) := by
    intro bad
    have e := g y true false false true false false true true bad
    simp [score,hy,ky] at e
  obtain ⟨K,s,l,w⟩ := cut4 D (3*t+2) a b c d ⟨_,_,non⟩
  refine ⟨K,by omega,?_⟩
  intro z
  obtain ⟨e,v⟩ := answer t D g z
  refine ⟨e ^^ s,fun h k => ?_⟩
  unfold data at v
  rw [w,v,Bool.xor_assoc]

end DeltaCoeff
