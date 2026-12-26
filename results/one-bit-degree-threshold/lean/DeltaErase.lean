import DeltaSpec
import CenterGate

/- Erase a block of three bits. The boundary labels record the values of
   signals depending on that block alone. A second list omits labels whose
   receiving gate becomes constant on the chosen restriction. -/
namespace DeltaErase
open List Cone DeltaSpec CenterGate

private abbrev X := Nat → Bool
private abbrev F := X → Bool
private abbrev W := X → X → Bool
private def zero : X := fun _ => false
private def env (n : Nat) (p : X → X) : Scene X :=
  ⟨fun z => (range n).map (p z),fun _ => []⟩
private def wire (n a : Nat) (gs : List Gate) (w : Wire) (x : X) :=
  val (env n (put a x)) gs w

private def Flat (x : X) (f : W) := ∀ z, f x z = f x zero
private def Touch (n a : Nat) (x : X) (g : Gate) (gs : List Gate) :=
  Flat x (wire n a gs g.left) ∨ Flat x (wire n a gs g.right)
private def Dead (n a : Nat) (x : X) (g : Gate) (gs : List Gate) :=
  Touch n a x g gs ∧ Flat x (wire n a (g::gs) (.gate 0))

open Classical in
private noncomputable def free (n a : Nat) (x : X) : List Gate → Nat
  | [] => 0
  | g::gs => free n a x gs + if Touch n a x g gs then 1 else 0

private def Hit (n a : Nat) (x : X) : List Gate → Prop
  | [] => False
  | g::gs => Dead n a x g gs ∨ Hit n a x gs

private theorem raw (i n : Nat) (x : X) :
    ((range n).map x)[i]?.getD false = if i < n then x i else false := by
  by_cases h : i < n
  · simp [h]
  · rw [getElem?_eq_none]
    · simp [h]
    · simpa using Nat.le_of_not_gt h

variable {n a : Nat} {x : X} {g : Gate} {gs : List Gate}

private theorem source (gs : List Gate) (i : Nat) (hi : a ≤ i ∧ i ≤ a+2)
    (ha : a+2 < n) (x z : X) : wire n a gs (.input i) x z = x i := by
  simp only [wire,val,env,Cone.read,raw,ite_eq_left (show i < n by omega),
    put,ite_eq_left hi]

private theorem ctrl (op : Bool → Bool → Bool)
    (h : ((op false false ^^ op false true) ^^ (op true false ^^ op true true)) = true) :
    (∃ b, ∀ t, op b t = op b false) ∧ (∃ b, ∀ t, op t b = op false b) := by
  have key : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = true →
    (a=b ∨ c=d) ∧ (a=c ∨ b=d) := by decide +kernel
  obtain ⟨l,r⟩ := key _ _ _ _ h
  constructor
  · rcases l with e|e
    · exact ⟨false,fun t => by cases t <;> simp [e]⟩
    · exact ⟨true,fun t => by cases t <;> simp [e]⟩
  · rcases r with e|e
    · exact ⟨false,fun t => by cases t <;> simp [e]⟩
    · exact ⟨true,fun t => by cases t <;> simp [e]⟩

/-- The controlling input can be set in isolation. The deleted block
    contributes zero to both sums regardless of the chosen polarity. -/
private theorem neutral (a i : Nat) (v : Bool) :
    ∃ x : X, x i = v ∧ (x a && x (a+1)) = false ∧ (x a && x (a+2)) = false := by
  refine ⟨fun j => if j = i then v else false, by simp, ?_⟩
  by_cases e : a = i
  · subst i
    simp
  · simp [e]

private theorem pick (ha : a+2 < n)
    (used : ∃ g ∈ gs, nl g = true ∧ ∃ i, a ≤ i ∧ i ≤ a+2 ∧
      (g.left = .input i ∨ g.right = .input i)) :
    ∃ x : X, (x a && x (a+1)) = false ∧ (x a && x (a+2)) = false ∧ Hit n a x gs := by
  induction gs with
  | nil => simp at used
  | cons g gs ih =>
    obtain ⟨j,m,t⟩ := used
    rcases mem_cons.mp m with rfl|m
    · obtain ⟨e,i,l,h,p⟩ := t
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ctrl j.op e
      rcases p with le|ri
      · obtain ⟨x,xi,m1,m2⟩ := neutral a i u
        have b (z) : wire n a gs j.left x z = u := by rw [le,source gs i ⟨l,h⟩ ha, xi]
        refine ⟨x,m1,m2,Or.inl ⟨Or.inl (fun z => (b z).trans (b _).symm),?_⟩⟩
        intro z
        change j.op (wire n a gs j.left x z) _ = j.op (wire n a gs j.left x zero) _
        rw [b,b,hu]; exact (hu _).symm
      · obtain ⟨x,xi,m1,m2⟩ := neutral a i v
        have b (z) : wire n a gs j.right x z = v := by rw [ri,source gs i ⟨l,h⟩ ha, xi]
        refine ⟨x,m1,m2,Or.inl ⟨Or.inr (fun z => (b z).trans (b _).symm),?_⟩⟩
        intro z
        change j.op _ (wire n a gs j.right x z) = j.op _ (wire n a gs j.right x zero)
        rw [b,b,hv]; exact (hv _).symm
    · obtain ⟨x,m1,m2,h⟩ := ih ⟨j,m,t⟩
      exact ⟨x,m1,m2,Or.inr h⟩

private theorem compile (n a : Nat) (x : X) (gs : List Gate) :
    ∃ (qs : List Gate) (tr : Wire → Wire), qs.length + free n a x gs ≤ gs.length ∧
     ∀ w, val (env n id) qs (tr w) = norm zero (wire n a gs w x) := by
  classical
  induction gs with
  | nil =>
    have base (w : Wire) : ∃ y, val (env n id) [] y = norm zero (wire n a [] w x) := by
      cases w with
      | input i =>
        by_cases h : a ≤ i ∧ i ≤ a+2
        · refine ⟨.fixed false,funext (fun z => ?_)⟩
          simp only [norm,wire,val,Cone.read,env,raw,put,ite_eq_left h,Bool.xor_self]
        · refine ⟨.input i,funext (fun z => ?_)⟩
          simp only [norm,wire,val,Cone.read,env,raw,put,ite_eq_right h,zero,id_eq,
            ite_self,Bool.xor_false]
      | gate i => exact ⟨.fixed false,rfl⟩
      | message i => exact ⟨.fixed false,rfl⟩
      | fixed b => cases b <;> exact ⟨.fixed false,rfl⟩
    exact ⟨[],fun w => (base w).choose,Nat.le_refl _,fun w => (base w).choose_spec⟩
  | cons g gs ih =>
    obtain ⟨qs,tr,le,map⟩ := ih
    let A := env n (put a x)
    let D := env n id
    rw [free,length_cons]
    by_cases h : Touch n a x g gs
    · obtain ⟨w,hw⟩ := flatten A D zero g gs qs tr map h
      rw [ite_eq_left h]
      refine ⟨qs,fun a => if a = .gate 0 then w else tr (older a),by omega,?_⟩
      intro j
      dsimp only
      split
      · rename_i e; subst j; exact hw
      · rename_i e; rw [wire,before A g gs j e]; exact map _
    · rw [ite_eq_right h]
      let op := fun y z => g.op (y ^^ val A gs g.left zero) (z ^^ val A gs g.right zero)
          ^^ At A g gs zero
      let next := Gate.mk op (tr g.left) (tr g.right)
      refine ⟨next :: qs,fun a => if a = .gate 0 then .gate 0 else
        Aggregate.push 1 (tr (older a)),by simp; omega,?_⟩
      intro j
      dsimp only
      split
      · rename_i e
        subst j
        funext z
        change op (val D qs (tr g.left) z) (val D qs (tr g.right) z) = _
        unfold D
        rw [map,map]
        simp only [op,norm,wire,A,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
        rfl
      · rename_i e
        rw [wire,before A g gs j e,← show val D qs (tr (older j)) =
            norm zero (val A gs (older j)) from map _]
        funext z
        exact Aggregate.carry qs [next] (D.raw z) (D.msg z) (tr (older j))


private def Label (a : Nat) (P : List F) (b : F) : Prop :=
  (∃ i, a ≤ i ∧ i ≤ a+2 ∧ b = (fun x => x i)) ∨ b ∈ P
private def See (O : List F) (f : W) : Prop :=
  ∀ u v : X, (∀ b ∈ O, b u = b v) → ∀ z, f u z = f v z
private def Alone (a : Nat) (P : List F) (f : W) :=
  ∃ b, Label a P b ∧ ∀ u z, f u z = b u
private def Good (a : Nat) (x : X) (P O S : List F) (tight : Prop) (f : W) :=
  Alone a P f ∨ (See O f ∧ (tight → ¬ Flat x f → See S f))

private structure Tracker (n a : Nat) (x : X) (gs : List Gate)
    (P O S : List F) : Prop where
  pay : P.length+O.length ≤ free n a x gs
  sub : S.length ≤ O.length
  cut : Hit n a x gs → S.length < free n a x gs
  obs : ∀ b ∈ O, Label a P b
  live : ∀ b ∈ S, Label a P b
  chk : ∀ w, Good a x P O S (P.length+O.length = free n a x gs) (wire n a gs w)

variable {P O S P' O' S' : List F} {f r : W}

private theorem Label.up {b : F} (l : Label a P b) (ss : P ⊆ P') : Label a P' b :=
  l.imp_right fun h => ss h

private theorem Tracker.prev (t : Tracker n a x gs P O S)
    (sp : P ⊆ P') (so : O ⊆ O') (ss : S ⊆ S')
    (cap : P'.length + O'.length = free n a x (g::gs) →
      P.length + O.length = free n a x gs) (w : Wire) (ne : w ≠ .gate 0) :
    Good a x P' O' S' (P'.length + O'.length = free n a x (g::gs))
      (wire n a (g::gs) w) := by
  have e : wire n a (g::gs) w = wire n a gs (older w) :=
    funext fun _ => before _ g gs w ne
  rw [e]
  rcases t.chk (older w) with ⟨b,l,h⟩|⟨h,u⟩
  · exact Or.inl ⟨b,l.up sp,h⟩
  · exact Or.inr ⟨fun y z m => h y z (fun b l => m b (so l)),
      fun c l y z m => u (cap c) l y z (fun b v => m b (ss v))⟩

private def app (op : Bool → Bool → Bool) (f r : W) : W :=
  fun u z => op (f u z) (r u z)

private theorem boundary (t : Tracker n a x gs P O S)
    (h : Touch n a x g gs)
    (op : Bool → Bool → Bool) (e : wire n a (g::gs) (.gate 0) = app op f r)
    (l : Alone a P f) (m : See O r)
    (s : P.length+O.length = free n a x gs → ¬ Flat x r → See S r) :
    ∃ P O S, Tracker n a x (g::gs) P O S := by
  classical
  have fee : free n a x (g::gs) = free n a x gs + 1 := by rw [free,ite_eq_left h]
  have pay := t.pay
  have sub := t.sub
  obtain ⟨b,v,p⟩ := l
  have all (O : List F) (a : See O r) : See (b::O) (app op f r) := by
    intro u v eq z
    rw [app,app,p,p,eq b mem_cons_self,a u v (fun c l => eq c (mem_cons_of_mem _ l))]
  have obs : ∀ c ∈ b::O, Label a P c := by
    intro c mem
    rcases mem_cons.mp mem with rfl|m
    · exact v
    · exact t.obs _ m
  have k : P.length+(b::O).length = free n a x (g::gs) →
      P.length+O.length = free n a x gs := by rw [length_cons];omega
  by_cases flat : Flat x (app op f r)
  · refine ⟨P,b::O,S,?_⟩
    constructor
    · rw [length_cons];omega
    · rw [length_cons];omega
    · intro _;omega
    · exact obs
    · exact t.live
    · intro w
      by_cases c : w = .gate 0
      · subst w
        rw [e]
        exact Or.inr ⟨all _ m,fun _ ne => False.elim (ne flat)⟩
      · exact t.prev (Subset.refl _) (subset_cons_of_subset _ (Subset.refl _))
          (Subset.refl _) k w c
  · have lift : ¬ Flat x r := by
      intro c
      apply flat
      intro z
      rw [app,app,p,p,c z]
    refine ⟨P,b::O,b::S,?_⟩
    constructor
    · rw [length_cons];omega
    · simp only [length_cons];omega
    · intro d
      rw [length_cons]
      rcases d with v|v
      · exact False.elim (flat (e ▸ v.2))
      · have h := t.cut v
        omega
    · exact obs
    · intro c mem
      rcases mem_cons.mp mem with rfl|m
      · exact v
      · exact t.live _ m
    · intro w
      by_cases c : w = .gate 0
      · subst w
        rw [e]
        exact Or.inr ⟨all _ m,fun eq _ => all _ (s (k eq) lift)⟩
      · exact t.prev (Subset.refl _) (subset_cons_of_subset _ (Subset.refl _))
          (subset_cons_of_subset _ (Subset.refl _)) k w c


private theorem Alone.const (l : Alone a P f) (x : X) : Flat x f := by
  obtain ⟨_,_,k⟩ := l
  exact fun z => (k _ z).trans (k _ zero).symm

private theorem joined {b c d e : Bool} (op : Bool → Bool → Bool) (p : b = c) (q : d = e) :
    op b d = op c e := congr (congrArg op p) q

private theorem track (n a : Nat) (x : X) (gs : List Gate) :
    ∃ P O S, Tracker n a x gs P O S := by
  classical
  induction gs with
  | nil =>
    refine ⟨[],[],[],Nat.le_refl _,Nat.le_refl _,fun h => False.elim h,
      (by simp),(by simp),?_⟩
    intro w
    suffices Alone a [] (wire n a [] w) ∨
        (∀ y z u, wire n a [] w y u = wire n a [] w z u) by
      rcases this with p|p
      · exact Or.inl p
      · exact Or.inr ⟨fun y z _ => p y z, fun _ _ y z _ => p y z⟩
    cases w with
    | input i =>
      by_cases h : a ≤ i ∧ i ≤ a+2 ∧ i < n
      · left
        refine ⟨fun y => y i,Or.inl ⟨i,h.1,h.2.1,rfl⟩,?_⟩
        intro u z
        simp only [wire,val,Cone.read,env,raw,ite_eq_left h.2.2,put,
          ite_eq_left (And.intro h.1 h.2.1)]
      · right
        intro y z u
        simp only [wire,val,Cone.read,env,raw,put]
        split
        · split
          · omega
          · rfl
        · rfl
    | _ => exact Or.inr (fun _ _ _ => rfl)
  | cons g gs ih =>
    obtain ⟨P,O,S,t⟩ := ih
    have pay := t.pay
    have sub := t.sub
    rcases t.chk g.left with l|⟨l,sl⟩ <;> rcases t.chk g.right with r|⟨r,sr⟩
    · have h : Touch n a x g gs := Or.inl (l.const x)
      have fee : free n a x (g::gs) = free n a x gs + 1 := by rw [free,ite_eq_left h]
      obtain ⟨b,_,p⟩ := l
      obtain ⟨c,_,q⟩ := r
      let d : F := fun y => g.op (b y) (c y)
      have sp : P ⊆ d::P := subset_cons_of_subset _ (Subset.refl _)
      refine ⟨d::P,O,S,?_⟩
      constructor
      · rw [length_cons];omega
      · exact t.sub
      · intro _;omega
      · exact fun _ mem => (t.obs _ mem).up sp
      · exact fun _ mem => (t.live _ mem).up sp
      · intro w
        by_cases e : w = .gate 0
        · subst w
          refine Or.inl ⟨d,Or.inr mem_cons_self,?_⟩
          intro u z
          exact joined g.op (p u z) (q u z)
        · exact t.prev sp (Subset.refl _) (Subset.refl _) (by rw [length_cons];omega) w e
    · exact boundary t (Or.inl (l.const x)) g.op rfl l r sr
    · exact boundary t (Or.inr (r.const x)) (fun p q => g.op q p) rfl r l sl
    · have monotone : free n a x gs ≤ free n a x (g::gs) := by rw [free];omega
      have strict (h : Touch n a x g gs) : free n a x gs < free n a x (g::gs) := by
        rw [free,ite_eq_left h];omega
      refine ⟨P,O,S,?_⟩
      constructor
      · omega
      · exact t.sub
      · intro d
        rcases d with v|v
        · have := strict v.1
          omega
        · have := t.cut v
          omega
      · exact t.obs
      · exact t.live
      · intro w
        by_cases e : w = .gate 0
        · subst w
          refine Or.inr ⟨fun u v e z => joined g.op (l u v e z) (r u v e z),?_⟩
          intro eq _ u v same z
          have ne : ¬ Touch n a x g gs := by
            intro h
            have := strict h
            omega
          exact joined g.op (sl (by omega) (fun p => ne (.inl p)) u v same z)
            (sr (by omega) (fun p => ne (.inr p)) u v same z)
        · exact t.prev (Subset.refl _) (Subset.refl _) (Subset.refl _) (by omega) w e


private def mark (a : Nat) (x : X) :=
  (x a && x (a+1), x a && x (a+2))
private def point (a : Nat) (i j k : Bool) : X :=
  fun t => if t = a then i else if t = a+1 then j else k

private theorem atPoint (a : Nat) (i j k : Bool) :
    mark a (point a i j k) = (i && j, i && k) := by
  simp [mark,point]

private theorem triple (a i : Nat) (l : a ≤ i) (r : i ≤ a+2) :
    ∃ u v w, u i = v i ∧ u i = w i ∧ mark a u ≠ mark a v ∧ mark a u ≠ mark a w ∧
      mark a v ≠ mark a w := by
  have q : i = a ∨ i = a+1 ∨ i = a+2 := by omega
  rcases q with rfl|rfl|rfl
  · refine ⟨point i true false false,point i true false true,point i true true false,?_⟩
    rw [atPoint,atPoint,atPoint]
    simp [point]
  · refine ⟨point a false true false,point a true true true,point a true true false,?_⟩
    rw [atPoint,atPoint,atPoint]
    simp [point]
  · refine ⟨point a false false true,point a true true true,point a true false true,?_⟩
    rw [atPoint,atPoint,atPoint]
    simp [point]

private def Codes (a : Nat) (O : List F) :=
  ∀ u v, (∀ b ∈ O, b u = b v) → mark a u = mark a v

private theorem impossible {i : Nat} (l : a ≤ i) (r : i ≤ a+2) (b : F)
    (h : ∀ u v : X, u i = v i → b u = b v → mark a u = mark a v) : False := by
  obtain ⟨u,v,w,p,q,s,t,k⟩ := triple a i l r
  have test : ∀ x y z : Bool, x=y ∨ x=z ∨ y=z := by decide +kernel
  rcases test (b u) (b v) (b w) with e|e|e
  · exact s (h u v p e)
  · exact t (h u w q e)
  · exact k (h v w (p.symm.trans q) e)

private theorem two (c : Codes a O) : 2 ≤ O.length := by
  match O with
  | [] => exact False.elim (impossible (Nat.le_refl a) (by omega) (fun _ => false)
      (fun u v _ _ => c u v (by simp)))
  | [b] => exact False.elim (impossible (Nat.le_refl a) (by omega) b
      (fun u v _ e => c u v (by simpa using e)))
  | _::_::_ => simp

private theorem more (c : Codes a O) (lab : ∀ b ∈ O, Label a P b)
    (small : P.length ≤ 1) : 3 ≤ O.length := by
  have lo := two c
  by_cases le : 3 ≤ O.length
  · exact le
  obtain ⟨b,d,e⟩ : ∃ b d, O = [b,d] := by
    match O with
    | [] | [_] => simp at lo
    | b::d::t =>
      have h : t.length = 0 := by simp only [length_cons] at le;omega
      exact ⟨b,d,by rw [length_eq_zero_iff.mp h]⟩
  subst O
  have k (u v : X) (p : b u = b v) (q : d u = d v) : mark a u = mark a v :=
    c u v (by simp [p,q])
  exfalso
  rcases lab b (by simp) with ⟨i,l,r,eq⟩|hb
  · subst b
    exact impossible l r d k
  rcases lab d (by simp) with ⟨i,l,r,eq⟩|hd
  · subst d
    exact impossible l r b (fun u v p q => k u v q p)
  have eq : b = d := by
    match P with
    | [] => contradiction
    | p::t =>
      have z : t.length = 0 := by rw [length_cons] at small;omega
      rw [length_eq_zero_iff.mp z] at hb hd
      exact (mem_singleton.mp hb).trans (mem_singleton.mp hd).symm
  subst d
  exact impossible (Nat.le_refl a) (by omega) b (fun u v _ p => k u v p p)


/-- Fix a triple with both products zero, charging four gates. The output
    polarity is immaterial and may be absorbed by a later decoder. -/
theorem erase_neutral (C : Circuit) (n a : Nat) (ha : a+2 < n)
    (used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i, a ≤ i ∧ i ≤ a+2 ∧
      (g.left = .input i ∨ g.right = .input i))
    (sep : ∀ x y : Nat → Bool, ((x a && x (a+1)) ≠ (y a && y (a+1)) ∨
      (x a && x (a+2)) ≠ (y a && y (a+2))) →
        ∃ z : Nat → Bool, value C n (put a x z) ≠ value C n (put a y z))
    (non : ∀ x : Nat → Bool, ∃ y z : Nat → Bool, value C n (put a x y) ≠ value C n (put a x z)) :
    ∃ (K : Circuit) (x : Nat → Bool) (b : Bool), K.gates.length + 4 ≤ C.gates.length ∧
      (x a && x (a+1)) = false ∧ (x a && x (a+2)) = false ∧
      ∀ z : Nat → Bool, value K n z = (value C n (put a x z) ^^ b) := by
  obtain ⟨x,m1,m2,h⟩ := pick ha used
  obtain ⟨P,O,S,t⟩ := track n a x C.gates
  have nf : ¬ Flat x (wire n a C.gates C.out) := by
    intro m
    obtain ⟨y,z,ne⟩ := non x
    exact ne ((m y).trans (m z).symm)
  have code (Q : List F) (s : See Q (wire n a C.gates C.out)) : Codes a Q := by
    intro u v eq
    apply Classical.byContradiction
    intro ne
    have diff : (u a && u (a+1)) ≠ (v a && v (a+1)) ∨
        (u a && u (a+2)) ≠ (v a && v (a+2)) := by
      by_cases l : (u a && u (a+1)) = (v a && v (a+1))
      · exact Or.inr fun p => ne (Prod.ext l p)
      · exact Or.inl l
    obtain ⟨z,r⟩ := sep u v diff
    exact r (s u v eq z)
  obtain ⟨all,live⟩ := (t.chk C.out).resolve_left fun l => nf (l.const x)
  have pay := t.pay
  have cut := t.cut h
  have lo := two (code O all)
  have four : 4 ≤ free n a x C.gates := by
    apply Nat.le_of_not_lt
    intro small
    have u := more (code O all) t.obs (by omega)
    have v := more (code S (live (by omega) nf)) t.live (by omega)
    omega
  obtain ⟨qs,tr,le,ok⟩ := compile n a x C.gates
  exact ⟨⟨qs,tr C.out⟩,x,value C n (put a x zero),
    Nat.le_trans (Nat.add_le_add_left four _) le,m1,m2,fun z => congrFun (ok C.out) z⟩

/-- Fix a block of three inputs, charging four distinct gates. The output
    polarity is immaterial and may be absorbed by a later decoder. -/
theorem erase (C : Circuit) (n a : Nat) (ha : a+2 < n)
    (used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i, a ≤ i ∧ i ≤ a+2 ∧
      (g.left = .input i ∨ g.right = .input i))
    (sep : ∀ x y : Nat → Bool, ((x a && x (a+1)) ≠ (y a && y (a+1)) ∨
      (x a && x (a+2)) ≠ (y a && y (a+2))) →
        ∃ z : Nat → Bool, value C n (put a x z) ≠ value C n (put a y z))
    (non : ∀ x : Nat → Bool, ∃ y z : Nat → Bool, value C n (put a x y) ≠ value C n (put a x z)) :
    ∃ (K : Circuit) (x : Nat → Bool) (b : Bool), K.gates.length + 4 ≤ C.gates.length ∧
      ∀ z : Nat → Bool, value K n z = (value C n (put a x z) ^^ b) := by
  obtain ⟨K,x,b,size,_,_,eq⟩ := erase_neutral C n a ha used sep non
  exact ⟨K,x,b,size,eq⟩

end DeltaErase

