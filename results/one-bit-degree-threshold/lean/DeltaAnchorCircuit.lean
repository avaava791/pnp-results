import DeltaTriSeparate
import DeltaTriExchange
import DeltaTriLocks
import DeltaAnchorFacts

/- Direct bridges from the four canonical hidden pairs of the anchored
   target. Each layout supplies the two hidden bits and 2n visible bits,
   including the two coordinates that will later be fixed when needed. -/
namespace DeltaTriTight
open DeltaBase List
open DeltaTri (term sums insertAt put clip)
open DeltaTriAnchor (goal)
open DeltaTriExchange (Lower FourPairs)
open DeltaRank (word)
namespace AnchorCircuit

abbrev Form := Vec → Bool → Bool → Bool

def Realizes (F : Form) (f : Wire) :=
  ∀ x s t u v, f (x,s,t) = f (x,u,v) → F x s t = F x u v

def Strong (n : Nat) (F : Form) :=
  ∀ f, Realizes F f → BothHidden f ∧ Single (2*n) f ∧
    ∀ b, Recipe f b (start (2*n)) → n ≤ b

def Layout (n i j : Nat) (w : Point → Vec) :=
  ∀ l < 2*n+2, (∃ a < 2*n, (fun z => w z l) = raw a) ∨
    ((l=i ∨ l=j) ∧ ((fun z => w z l) = h ∨ (fun z => w z l) = k))

variable {m n i j : Nat} {F : Form} {f : Wire} {w : Point → Vec}

private def port : Nat → Wire
  | 0 => h
  | 1 => k
  | i+2 => raw i

private theorem port_start (n : Nat) : (range (n+2)).map port = start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega,range_succ,map_append,ih]
    simp [start,port,range_succ]

private theorem needed (both : BothHidden f) (single : Single n f) :
    Needs f port (n+2) := by
  intro i hi
  match i with
  | 0 =>
    obtain ⟨x,t,ne⟩ := both.1
    refine ⟨(x,false,t),(x,true,t),?_,ne⟩
    intro j _ hj
    match j with
    | 0 => contradiction
    | 1 => rfl
    | _+2 => rfl
  | 1 =>
    obtain ⟨x,s,ne⟩ := both.2
    refine ⟨(x,s,false),(x,s,true),?_,ne⟩
    intro j _ hj
    match j with
    | 0 => rfl
    | 1 => contradiction
    | _+2 => rfl
  | i+2 =>
    obtain ⟨z,v,e,agree,ne⟩ := single i (by omega)
    refine ⟨z,v,?_,ne⟩
    intro j _ hj
    match j with
    | 0 => exact congrArg Prod.fst e
    | 1 => exact congrArg Prod.snd e
    | j+2 => exact agree _ (by omega)

private theorem bridge (layout : Layout n i j w)
    (formula : ∀ x s t, goal n (w (x,s,t)) = F x s t)
    (strong : Strong n F) : Lower (2*n+2) (3*n+1) (goal n) i j := by
  intro C ok
  let out : Wire := fun z => DeltaSpec.value C (2*n+2) (w z)
  have enc : Realizes F out := by
    intro x s t u v eq
    rw [←formula,←formula]
    apply ok _ _ _ eq
    intro l hl li lj
    rcases layout l hl with ⟨a,_,e⟩|⟨le,_⟩
    · exact (congrFun e (x,s,t)).trans (congrFun e (x,u,v)).symm
    omega
  obtain ⟨both,single,bound⟩ := strong out enc
  have allowed (l : Nat) :
      Allowed port (2*n+2) (fun z => (word (2*n+2) (w z))[l]?.getD false) := by
    by_cases hl : l < 2*n+2
    · have eq : (fun z => (word (2*n+2) (w z))[l]?.getD false) = fun z => w z l :=
        funext fun z => DeltaCore.get _ hl
      rw [eq]
      left
      rcases layout l hl with ⟨a,ha,e⟩|⟨_,e|e⟩
      · exact ⟨a+2,by omega,e⟩
      · exact ⟨0,by omega,e⟩
      · exact ⟨1,by omega,e⟩
    refine .inr ⟨false,?_⟩
    funext z
    rw [getElem?_eq_none (by simp [word];omega)]
    rfl
  obtain ⟨b,ys,le,allow,run⟩ := DeltaBase.start C
    (fun z => word (2*n+2) (w z)) port (2*n+2)
    allowed (fun _ => rfl) (needed both single)
  have clean := DeltaTriPrune.clean_start both.hidden.varies allow run
  rw [port_start] at clean
  have := bound _ clean
  omega

private def front (s a : Bool) (x : Vec) : Vec
  | 0 => s
  | 1 => a
  | i+2 => x i

private def plug (n : Nat) (z : Vec) (s t : Bool) : Vec :=
  fun i => if i=2*n then s else if i=2*n+1 then t else z i

private theorem congr_sum {x y : Vec} (eq : ∀ i < 2*n, x i = y i)
    (c : Nat) (hc : c ≤ 1) : sums n c x = sums n c y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sums,sums,ih (fun j hj => eq j (by omega)),term,term,eq _ (by omega),eq _ (by omega)]

private theorem plug_goal (n : Nat) (z : Vec) (s t : Bool) :
    goal n (plug n z s t) = ((s ^^ sums n 1 z) && (t ^^ sums n 0 z)) := by
  have eq (i : Nat) (hi : i < 2*n) : plug n z s t i = z i :=
    by simp [plug,show i ≠ 2*n by omega,show i ≠ 2*n+1 by omega]
  rw [goal,congr_sum eq 1 (by decide),congr_sum eq 0 (by decide)]
  simp [plug]

private theorem front_sum (m : Nat) (s a : Bool) (z : Vec) (c : Nat) :
    sums (m+1) c (front s a z) = ((s && front s a z c) ^^ sums m c z) := by
  induction m with
  | zero => simp [sums,term,front]
  | succ m ih =>
    have step : term (m+1) c (front s a z) = term m c z := by
      unfold term
      rw [show 2*(m+1)+c=2*m+c+2 by omega,show 2*(m+1)=2*m+2 by omega]
      rfl
    have tail : sums (m+1) c z = (sums m c z ^^ term m c z) := rfl
    rw [sums,tail,ih,step,Bool.xor_assoc]

private def xy (n : Nat) : Form :=
  fun x s t => (s ^^ sums n 1 x) && (t ^^ sums n 0 x)

private def xh (m : Nat) : Form :=
  fun x s t => (s ^^ ((t && x (2*m+1)) ^^ sums m 1 x)) &&
    (x (2*m) ^^ (t ^^ sums m 0 x))

private def hy (m : Nat) : Form :=
  fun x s t => (x (2*m+1) ^^ ((s && x (2*m)) ^^ sums m 1 x)) &&
    (t ^^ (s ^^ sums m 0 x))

private def hk (m : Nat) : Form :=
  fun x s t => (x (2*m) ^^ ((s && x (2*m+2)) ^^ ((t && x (2*m+3)) ^^ sums m 1 x))) &&
    (x (2*m+1) ^^ (s ^^ (t ^^ sums m 0 x)))

private def xyIn (n : Nat) (z : Point) := plug n z.1 (h z) (k z)

private def xhIn (m : Nat) (z : Point) :=
  plug (m+1) (front (k z) (raw (2*m+1) z) z.1) (h z) (raw (2*m) z)

private def hyIn (m : Nat) (z : Point) :=
  plug (m+1) (front (h z) (raw (2*m) z) z.1) (raw (2*m+1) z) (k z)

private def hkIn (m : Nat) (z : Point) :=
  plug (m+2) (front (h z) (raw (2*m+2) z) (front (k z) (raw (2*m+3) z) z.1))
    (raw (2*m) z) (raw (2*m+1) z)

private theorem xyLayout (n : Nat) : Layout n (2*n) (2*n+1) (xyIn n) := by
  intro l hl
  by_cases a : l=2*n
  · exact .inr ⟨.inl a,.inl (by funext z;simp [xyIn,plug,a])⟩
  by_cases b : l=2*n+1
  · exact .inr ⟨.inr b,.inr (by funext z;simp [xyIn,plug,b])⟩
  exact .inl ⟨l,by omega,by funext z;simp [xyIn,plug,a,b,raw]⟩

private theorem xhLayout (m : Nat) : Layout (m+1) 0 (2*(m+1)) (xhIn m) := by
  intro l hl
  by_cases a : l=2*(m+1)
  · exact .inr ⟨.inr a,.inl (by funext z;simp [xhIn,plug,a])⟩
  by_cases b : l=2*(m+1)+1
  · exact .inl ⟨2*m,by omega,by funext z;simp [xhIn,plug,b]⟩
  have e : (fun z => xhIn m z l) = fun z => front (k z) (raw (2*m+1) z) z.1 l :=
    by funext z;simp [xhIn,plug,a,b]
  rw [e]
  match l with
  | 0 => exact .inr ⟨.inl rfl,.inr rfl⟩
  | 1 => exact .inl ⟨2*m+1,by omega,rfl⟩
  | j+2 => exact .inl ⟨j,by omega,rfl⟩

private theorem hyLayout (m : Nat) : Layout (m+1) 0 (2*(m+1)+1) (hyIn m) := by
  intro l hl
  by_cases a : l=2*(m+1)
  · exact .inl ⟨2*m+1,by omega,by funext z;simp [hyIn,plug,a]⟩
  by_cases b : l=2*(m+1)+1
  · exact .inr ⟨.inr b,.inr (by funext z;simp [hyIn,plug,b])⟩
  have e : (fun z => hyIn m z l) = fun z => front (h z) (raw (2*m) z) z.1 l :=
    by funext z;simp [hyIn,plug,a,b]
  rw [e]
  match l with
  | 0 => exact .inr ⟨.inl rfl,.inl rfl⟩
  | 1 => exact .inl ⟨2*m,by omega,rfl⟩
  | j+2 => exact .inl ⟨j,by omega,rfl⟩

private theorem hkLayout (m : Nat) : Layout (m+2) 0 2 (hkIn m) := by
  intro l hl
  by_cases a : l=2*(m+2)
  · exact .inl ⟨2*m,by omega,by funext z;simp [hkIn,plug,a]⟩
  by_cases b : l=2*(m+2)+1
  · exact .inl ⟨2*m+1,by omega,by funext z;simp [hkIn,plug,b]⟩
  have e : (fun z => hkIn m z l) = fun z =>
      front (h z) (raw (2*m+2) z) (front (k z) (raw (2*m+3) z) z.1) l :=
    by funext z;simp [hkIn,plug,a,b]
  rw [e]
  match l with
  | 0 => exact .inr ⟨.inl rfl,.inl rfl⟩
  | 1 => exact .inl ⟨2*m+2,by omega,rfl⟩
  | 2 => exact .inr ⟨.inr rfl,.inr rfl⟩
  | 3 => exact .inl ⟨2*m+3,by omega,rfl⟩
  | j+4 => exact .inl ⟨j,by omega,rfl⟩

private theorem xyGoal (n : Nat) (x : Vec) (s t : Bool) :
    goal n (xyIn n (x,s,t)) = xy n x s t := plug_goal n x s t

private theorem xhGoal (m : Nat) (x : Vec) (s t : Bool) :
    goal (m+1) (xhIn m (x,s,t)) = xh m x s t := by
  rw [xhIn,plug_goal,front_sum m _ _ _ 1,front_sum m _ _ _ 0]
  simp [xh,front,h,k,raw]

private theorem hyGoal (m : Nat) (x : Vec) (s t : Bool) :
    goal (m+1) (hyIn m (x,s,t)) = hy m x s t := by
  rw [hyIn,plug_goal,front_sum m _ _ _ 1,front_sum m _ _ _ 0]
  simp [hy,front,h,k,raw]

private theorem hkGoal (m : Nat) (x : Vec) (s t : Bool) :
    goal (m+2) (hkIn m (x,s,t)) = hk m x s t := by
  rw [hkIn,plug_goal,front_sum (m+1) _ _ _ 1,front_sum (m+1) _ _ _ 0,
    front_sum m _ _ _ 1,front_sum m _ _ _ 0]
  simp [hk,front,h,k,raw]

private theorem readShape {a : Option Bool}
    (enc : Realizes F f)
    (same : ∀ x s t, F x s t = ((s && t) ^^ (s && L m a false x) ^^
        (t && M m a false false x) ^^ F x false false)) :
    Shape m a false false f := by
  have sides (x : Vec) :
      (∀ t, (f (x,false,t) ^^ f (x,true,t)) = (t ^^ L m a false x)) ∧
      (∀ s, (f (x,s,false) ^^ f (x,s,true)) = (s ^^ M m a false false x)) := by
    apply of_target (E:=fun s t => f (x,s,t))
    intro s t u v e
    have eq := enc x _ _ _ _ e
    rw [same x s t,same x u v] at eq
    exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a=b) _ _ _ eq
  exact ⟨fun x => (sides x).1,fun x => (sides x).2⟩

private theorem xyShape (enc : Realizes (xy n) f) : Shape n (some false) false false f := by
  apply readShape enc
  intro x s t
  simp [xy,L,M]
  generalize sums n 0 x = a
  generalize sums n 1 x = b
  revert a b s t
  decide +kernel

private theorem xhShape (enc : Realizes (xh m) f) : Shape m none false false f := by
  apply readShape enc
  intro x s t
  simp [xh,L,M]
  generalize sums m 0 x = a
  generalize sums m 1 x = b
  generalize x (2*m) = y
  generalize x (2*m+1) = c
  revert a b s t y c
  decide +kernel

private theorem pinBoth {d : Vec} (both : BothHidden (f ∘ pin m d)) : BothHidden f := by
  obtain ⟨⟨x,t,a⟩,⟨y,s,b⟩⟩ := both
  exact ⟨⟨insertAt m d x,t,a⟩,⟨insertAt m d y,s,b⟩⟩

private def Essential (f : Wire) (i : Nat) :=
  ∃ x y : Point, x.2 = y.2 ∧ (∀ j, j ≠ i → raw j x = raw j y) ∧ f x ≠ f y

private theorem pinSingle {d : Vec} (sing : Single (2*m) (f ∘ pin m d))
    (hi : i < 2*m) : Essential f i := by
  obtain ⟨x,y,e,agr,ne⟩ := sing i hi
  refine ⟨pin m d x,pin m d y,e,?_,ne⟩
  intro l nl
  change insertAt m d x.1 l = insertAt m d y.1 l
  unfold insertAt put
  split
  · rfl
  rename_i away
  exact agr (clip m l) (by unfold clip;split <;>omega)

/-- Hidden multiplier and second anchor. Fix the visible coefficient
    and the first anchor to 1 and 0, respectively. -/
private theorem hyPin (enc : Realizes (hy m) f) :
    Enc m (some true) false false (f ∘ pin m (coefs true m)) := by
  intro x s t u v e
  let z := insertAt m (coefs true m) x
  have eq (l : Nat) (hl : l < 2*m) : z l = x l := by
    simp [z,insertAt,put,clip,hl,Nat.not_le_of_lt hl]
  have same (a b : Bool) : target m (some true) false false x a b = hy m z a b := by
    rw [hy,congr_sum eq 1 (by decide),congr_sum eq 0 (by decide)]
    simp [target,z,insertAt,put,coefs,Bool.xor_comm,Bool.xor_left_comm]
  rw [same,same]
  exact enc _ _ _ _ _ e

private def last (m : Nat) (a x : Bool) : Vec := fun i =>
  if i=2*m then a else if i=2*m+1 then x else false

private theorem lastGoal (m : Nat) (a x s t : Bool) :
    hy m (last m a x) s t = ((x ^^ (s && a)) && (t ^^ s)) := by
  have z (j : Nat) (hj : j ≤ m) (c : Nat) : sums j c (last m a x) = false := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sums,ih (by omega)]
      simp [term,last,show 2*j ≠ 2*m by omega,show 2*j ≠ 2*m+1 by omega]
  rw [hy,z _ (Nat.le_refl _) 1,z _ (Nat.le_refl _) 0]
  simp [last]

private theorem hyExtra (enc : Realizes (hy m) f) {a x : Bool} (diff : a ≠ x) :
    ∃ s, f (last m a x,s,false) ≠ f (last m true true,s,false) := by
  have sep : f (last m a x,false,false) ≠ f (last m a x,true,false) := by
    intro e
    have z := enc _ _ _ _ _ e
    rw [lastGoal,lastGoal] at z
    cases a <;> cases x <;> contradiction
  let u := last m true true
  have ne (s : Bool) : f (u,s,false) ≠ f (u,false,true) := by
    intro e
    have z := enc _ _ _ _ _ e
    unfold u at z
    rw [lastGoal,lastGoal] at z
    cases s <;> contradiction
  by_cases h : f (last m a x,false,false) = f (u,false,false)
  · refine ⟨true,?_⟩
    intro e
    apply sep
    rw [h,e]
    exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a=b) _ _ _ (ne false) (ne true)
  exact ⟨false,h⟩

private theorem hyStrong (hm : 2 ≤ m) (hard : Hard m (some true)) : Strong (m+1) (hy m) := by
  intro f enc
  have sub := hyPin enc
  refine ⟨pinBoth sub.both,?_,?_⟩
  · intro i hi
    by_cases u : i < 2*m
    · exact pinSingle ((sub.separate hm).single (by change 2 ≤ 2*m+0;omega)) u
    obtain rfl|rfl : i=2*m ∨ i=2*m+1 := by omega
    · obtain ⟨s,ne⟩ := hyExtra enc (by decide : false ≠ true)
      exact ⟨(last m false true,s,false),(last m true true,s,false),rfl,
        fun j hj => by simp [raw,last,hj],ne⟩
    obtain ⟨s,ne⟩ := hyExtra enc (by decide : true ≠ false)
    exact ⟨(last m true false,s,false),(last m true true,s,false),rfl,
      fun j hj => by simp [raw,last,hj],ne⟩
  intro b run
  have r := pin_start (by omega) sub.both.hidden.varies run
  rw [show 2*(m+1)-2=size m (some true) by change 2*(m+1)-2=2*m;omega] at r
  exact hard _ _ _ sub _ r

/-- Put the two extra inputs at visible positions 2m and 2m+1.
    Removing them moves the two visible coefficients down by two. -/
private theorem hkPin (enc : Realizes (hk m) f) :
    Enc m none false false (f ∘ pin m (fun _ => false)) := by
  intro x s t u v e
  let z := insertAt m (fun _ => false) x
  have eq (l : Nat) (hl : l < 2*m) : z l = x l := by
    simp [z,insertAt,put,clip,hl,Nat.not_le_of_lt hl]
  have same (a b : Bool) : target m none false false x a b = hk m z a b := by
    rw [hk,congr_sum eq 1 (by decide),congr_sum eq 0 (by decide)]
    simp [target,z,insertAt,put,clip,show ¬ 2*m+2 < 2*m by omega, show ¬ 2*m+3 < 2*m by omega,Bool.xor_comm,Bool.xor_left_comm]
  rw [same,same]
  exact enc _ _ _ _ _ e

/- To certify every visible input even for m=1, set the two extra
   inputs to uv,u. This gives the shifted family on m+1 ordinary pairs.
   Separation of u and v with the operation AND forces essentiality of
   the second extra input. Projection to u forces the first one. -/
private def fill (m : Nat) (z : Point) : Point :=
  (fun i => if i=2*m then z.1 (2*m) && z.1 (2*m+1)
    else if i=2*m+1 then z.1 (2*m) else z.1 i,z.2)

private theorem hkFill (enc : Realizes (hk m) f) :
    Enc (m+1) none false false (f ∘ fill m) := by
  intro x s t u v e
  let z := (fill m (x,s,t)).1
  have eq (l : Nat) (hl : l < 2*m) : z l = x l := by
    simp [z,fill,show l ≠ 2*m by omega,show l ≠ 2*m+1 by omega]
  have same (a b : Bool) : target (m+1) none false false x a b = hk m z a b := by
    rw [hk,congr_sum eq 1 (by decide),congr_sum eq 0 (by decide)]
    simp [target,z,fill,sums,term,show 2*(m+1) = 2*m+2 by omega,
      Bool.xor_comm,Bool.xor_left_comm]
  rw [same,same]
  exact enc z _ _ _ _ e

private theorem hkSingle (hm : 1 ≤ m) (enc : Realizes (hk m) f) :
    Single (2*(m+2)) f := by
  have sep := (hkFill enc).separate (by omega)
  change Separate (2*(m+1)+2) (f ∘ fill m) at sep
  intro i hi
  have pair := sep (2*m) (by omega) (2*m+1) (by omega) (by omega)
  by_cases a : i=2*m
  · subst i
    obtain ⟨x,y,e,rest,op,diff⟩ := pair (fun u _ => u)
    change x.1 (2*m) = y.1 (2*m) at op
    refine ⟨fill m x,fill m y,e,?_,diff⟩
    intro j hj
    by_cases p : j=2*m+1
    · simp [raw,fill,p,op]
    simpa [raw,fill,hj,p] using rest j hj p
  by_cases b : i=2*m+1
  · subst i
    obtain ⟨x,y,e,rest,op,diff⟩ := pair Bool.and
    change (x.1 (2*m) && x.1 (2*m+1)) = (y.1 (2*m) && y.1 (2*m+1)) at op
    refine ⟨fill m x,fill m y,e,?_,diff⟩
    intro j hj
    by_cases p : j=2*m
    · simp [raw,fill,p,op]
    simpa [raw,fill,hj,p] using rest j p hj
  obtain ⟨x,y,e,rest,diff⟩ := sep.single (by omega) i (by omega)
  refine ⟨fill m x,fill m y,e,?_,diff⟩
  intro j hj
  have l : x.1 (2*m) = y.1 (2*m) := rest _ (Ne.symm a)
  have r : x.1 (2*m+1) = y.1 (2*m+1) := rest _ (Ne.symm b)
  have q : x.1 j = y.1 j := rest j hj
  simp [raw,fill,l,r,q]

private theorem hkStrong (hm : 1 ≤ m) (hard : Hard m none) : Strong (m+2) (hk m) := by
  intro f enc
  have sub := hkPin enc
  refine ⟨pinBoth sub.both,hkSingle hm enc,?_⟩
  intro b run
  have r := pin_start (by omega) sub.both.hidden.varies run
  rw [show 2*(m+2)-2=size m none by change 2*(m+2)-2=2*m+2;omega] at r
  exact hard _ _ _ sub _ r

private theorem xyStrong (hn : 1 ≤ n) (firm : Firm n (some false)) : Strong n (xy n) := by
  intro f enc
  have shape := xyShape enc
  refine ⟨shape.both,shape.separate.single (by change 2 ≤ 2*n;omega),?_⟩
  exact firm _ _ _ shape

private theorem xhStrong (m : Nat) (firm : Firm m none) : Strong (m+1) (xh m) := by
  intro f enc
  have shape := xhShape enc
  rw [show 2*(m+1) = size m none by change 2*(m+1) = 2*m+2;omega]
  refine ⟨shape.both,shape.separate.single (by change 2 ≤ 2*m+2;omega),?_⟩
  exact firm _ _ _ shape

theorem four (hard : ∀ m, 1 ≤ m → ∀ a, Hard m a) (firm : ∀ m a, Firm m a)
    (n : Nat) (hn : 3 ≤ n) : FourPairs n := by
  obtain ⟨m,hm,rfl⟩ : ∃ m, 1 ≤ m ∧ n=m+2 := ⟨n-2,by omega,by omega⟩
  exact ⟨bridge (hkLayout m) (hkGoal m) (hkStrong hm (hard _ hm _)),
    bridge (xhLayout (m+1)) (xhGoal _) (xhStrong _ (firm _ _)),
    bridge (hyLayout (m+1)) (hyGoal _) (hyStrong (by omega) (hard _ (by omega) _)),
    bridge (xyLayout (m+2)) (xyGoal _) (xyStrong (by omega) (firm _ _))⟩

end AnchorCircuit

/-- All canonical pairs of hidden heavy inputs have the same encoder
    lower bound, including the extra inputs and the two mixed cases. -/
theorem anchorPairs (hard : ∀ m, 1 ≤ m → ∀ a, Hard m a) (firm : ∀ m a, Firm m a)
    (n : Nat) (hn : 3 ≤ n) : DeltaTriExchange.FourPairs n :=
  AnchorCircuit.four hard firm n hn

end DeltaTriTight
