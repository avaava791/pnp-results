import Slice.Certificate
import Slice.Header

/-!
Realizing a balanced multiset of edges. Each pair of incidences of the same
vertex receives its own independent q-bit word. An edge receives one more,
private r-bit word. These variables give an injective parametrization on
which the output XOR vanishes. Labels may occur any even number of times.
-/
namespace Slice.Realize
open Slice.Block Slice.MachineColour Slice.MachineIncidence Slice.Certificate
variable {α : Type} {m t q r D : Nat}

/-- Data on one edge only. The three directions vary independently. -/
structure EdgeChart (f : Word D → Bool) (L R : Word q → Bool) (r : Nat) where
  anchor : Word D
  emb : Word q → Word q → Word r → Word D
  z : emb (zero q) (zero q) (zero r) = zero D
  add : ∀ u v w x y z, emb (xorWord u x) (xorWord v y) (xorWord w z) =
    xorWord (emb u v w) (emb x y z)
  inj : ∀ u v w, emb u v w = zero D → u = zero q ∧ v = zero q ∧ w = zero r
  value : ∀ u v w, f (xorWord anchor (emb u v w)) = (L u ^^ R v)

def EdgeAtlas (step : α → α) (a g : α) (f : Word D → Bool)
    (A : V α → Word q → Bool) (r : Nat) : Prop :=
  ∀ e, Legal step a g e → Nonempty (EdgeChart f (A e.1) (A e.2) r)

theorem front_lin (m q : Nat) : Lin (front m q) := by
  induction q with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ q ih =>
    constructor
    · exact congrArg (Word.cons false) ih.z
    · intro x y
      cases x
      cases y
      simp only [xorWord,front,ih.add]

theorem back_lin (m q : Nat) : Lin (back (d:=m) q) := by
  induction q with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ q ih =>
    constructor
    · exact ih.z
    · intro x y
      cases x
      cases y
      exact ih.add _ _

theorem joint_zero (x : Word (m+q)) (hf : front m q x = zero q)
    (hb : back q x = zero m) : x = zero (m+q) :=
  (rejoin q x).symm.trans ((join_zero _ _).mpr ⟨hf,hb⟩)

theorem compose {f : Word t → Word m} {g : Word m → Word q} (hf : Lin f) (hg : Lin g) :
    Lin (fun x => g (f x)) :=
  ⟨by rw [hf.z,hg.z],fun x y => by rw [hf.add,hg.add]⟩

structure Port (α : Type) (m q : Nat) where
  name : V α
  pick : Word m → Word q
  lin : Lin pick

def shifted (s : Nat) (p : Port α m q) : Port α (m+s) q :=
  ⟨p.name,fun x => p.pick (back s x), compose (back_lin m s) p.lin⟩

def silence (ps : List (Port α m q)) (x : Word m) : Prop :=
  ∀ p ∈ ps, p.pick x = zero q

def eval (A : V α → Word q → Bool) : List (Port α m q) → Word m → Bool
  | [], _ => false
  | p::ps, x => A p.name (p.pick x) ^^ eval A ps x

theorem eval_append (A : V α → Word q → Bool) (ps us : List (Port α m q)) (x : Word m) :
    eval A (ps++us) x = (eval A ps x ^^ eval A us x) := by
  induction ps with
  | nil => simp [eval]
  | cons p ps ih => simp [eval,ih]

theorem eval_shift (A : V α → Word q → Bool) (ps : List (Port α m q))
    {s : Nat} (x : Word (m+s)) :
    eval A (ps.map (shifted s)) x = eval A ps (back s x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,eval,ih,shifted]

def ends (es : List (V α × V α)) := es.flatMap (fun e => [e.1,e.2])

theorem ends_length (es : List (V α × V α)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show ends (e::es) = e.1::e.2::ends es from rfl]
    simp only [List.length_cons]
    omega

def evenMarks (xs : List (V α)) := ∀ c : V α → Bool, xs.countP c % 2 = 0

theorem marks {es : List (V α × V α)} (bal : balanced es) : evenMarks (ends es) := by
  have e : endpoints es = (ends es).map some := by
    clear bal
    induction es with
    | nil => rfl
    | cons u us ih =>
      exact congrArg (List.cons (some u.1)) (congrArg (List.cons (some u.2)) ih)
  intro c
  have h := cut_endpoint_parity c es
  rw [e,List.countP_map,bal c] at h
  exact h

theorem head {v : V α} {xs : List (V α)} (ok : evenMarks (v::xs)) : v ∈ xs := by
  classical
  specialize ok (fun w => decide (w=v))
  by_cases h : v ∈ xs
  · exact h
  have h0 : xs.countP (fun w => decide (w=v)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro w hw
    simp only [decide_eq_true_eq]
    intro e
    exact h (e ▸ hw)
  simp [h0] at ok

theorem remove {v : V α} {xs ys : List (V α)}
    (ok : evenMarks (v::(xs ++ v::ys))) : evenMarks (xs++ys) := by
  intro c
  specialize ok c
  simp only [List.countP_cons,List.countP_append] at *
  split at ok <;> omega


theorem names_shift (s : Nat) (ps : List (Port α m q)) :
    (ps.map (shifted s)).map Port.name = ps.map Port.name := by
  rw [List.map_map]
  rfl

/-- Pair occurrences in their original order. Every pair gets a new
    q-bit word, including when one label gives rise to several pairs. -/
theorem pair_ports (A : V α → Word q → Bool) (n : Nat) (xs : List (V α))
    (size : xs.length = 2*n) (ok : evenMarks xs) :
    ∃ m, m = n*q ∧ ∃ ps : List (Port α m q),
       ps.map Port.name = xs ∧ (∀ x, silence ps x → x = zero m) ∧
       (∀ x, eval A ps x = false) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    refine ⟨0,by simp,[],rfl,?_,fun _ => rfl⟩
    intro x _
    cases x
    rfl
  | succ n ih =>
    cases xs with
    | nil => simp at size
    | cons v xs =>
      obtain ⟨u,w,rfl⟩ := List.mem_iff_append.mp (head ok)
      have sz : (u++w).length = 2*n := by
        simp only [List.length_cons,List.length_append] at *
        omega
      obtain ⟨m,dm,ps,names,inj,z⟩ := ih _ sz (remove ok)
      obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp names
      let one : Port α (m+q) q := ⟨v,front m q,front_lin m q⟩
      refine ⟨m+q,by rw [dm,Nat.succ_mul],one::((l.map (shifted q))++one::(r.map (shifted q))),
        ?_,?_,?_⟩
      · simp only [List.map_cons,List.map_append,names_shift,hl,hr,one]
      · intro x h
        apply joint_zero x (h one (by simp))
        apply inj
        intro p hp
        have mem : shifted q p ∈ one :: (l.map (shifted q) ++ one :: r.map (shifted q)) := by
          rcases List.mem_append.mp hp with h|h
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨p,h,rfl⟩)))
        exact h (shifted q p) mem
      · intro x
        have bit : ∀ a b c : Bool, (a ^^ (b ^^ (a ^^ c))) = (b ^^ c) := by decide
        rw [eval,eval_append,eval,bit,eval_shift,eval_shift,← eval_append,z]


/-- Adding ignored coordinates to all earlier blocks preserves every
    local translation, the XOR and the condition of vanishing there. -/
def weaken (r : Nat) (b : Piece m) : Piece (m+r) :=
  ⟨b.d,b.units,fun x => b.h (back r x),b.f,compose (back_lin m r) b.lin⟩

theorem copy_weaken {f : Word D → Bool} {b : Piece m}
    (r : Nat) (hc : Copy f b) : Copy f (weaken r b) := by
  obtain ⟨h,lh,c,rfl⟩ := hc
  exact ⟨fun x => h (back r x),compose (back_lin m r) lh,c,rfl⟩

theorem board_weaken (bs : List (Piece m)) (x : Word (m+r)) :
    board (bs.map (weaken r)) x = board bs (back r x) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,board,ih,weaken]

theorem vanish_weaken (bs : List (Piece m)) (x : Word (m+r))
    (h : vanish (bs.map (weaken r)) x) : vanish bs (back r x) := by
  intro b hb
  exact h _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

variable {f : Word D → Bool} {A : V α → Word q → Bool}
variable {step : α → α} {a g : α}

/-- Regroup the ports by edge. The total dimension grows by r per
    edge. The map root recovers the m original word coordinates.
    Vanishing on all output blocks forces every selected port to vanish,
    and forces all private words to be zero even if the ports ignore
    some original coordinates. -/
theorem assemble (atlas : EdgeAtlas step a g f A r) (es : List (V α × V α))
    (legal : ∀ e ∈ es, Legal step a g e) (ps : List (Port α m q))
    (names : ps.map Port.name = ends es) :
    ∃ (t : Nat) (root : Word t → Word m) (bs : List (Piece t)),
      t = m + es.length*r ∧ Lin root ∧ bs.length = es.length ∧
      (∀ b ∈ bs, Copy f b) ∧
      (∀ x, board bs x = eval A ps (root x)) ∧
      (∀ x, vanish bs x → silence ps (root x) ∧ (root x = zero m → x = zero t)) := by
  induction es generalizing ps with
  | nil =>
    have hn : ps = [] := List.map_eq_nil_iff.mp names
    subst ps
    exact ⟨m,id,[],by simp,⟨rfl,fun _ _ => rfl⟩,rfl,by simp,fun _ => rfl,
      fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim,fun h => h⟩⟩
  | cons e es ih =>
    rw [show ends (e::es) = e.1::e.2::ends es from rfl] at names
    obtain ⟨l,ps,rfl,hl,hn⟩ := List.map_eq_cons_iff.mp names
    obtain ⟨u,ps,rfl,hu,hn⟩ := List.map_eq_cons_iff.mp hn
    obtain ⟨t,root,bs,dim,lin,len,copies,be,bv⟩ :=
      ih (fun e he => legal e (List.mem_cons_of_mem _ he)) _ hn
    obtain ⟨chart⟩ := atlas e (legal e (by simp))
    let root' : Word (t+r) → Word m := fun x => root (back r x)
    have lr : Lin root' := compose (back_lin t r) lin
    let h : Word (t+r) → Word D := fun x =>
      chart.emb (l.pick (root' x)) (u.pick (root' x)) (front t r x)
    have lh : Lin h := by
      constructor
      · simp only [h,lr.z,l.lin.z,u.lin.z,(front_lin t r).z,chart.z]
      · intro x y
        simp only [h,lr.add,l.lin.add,u.lin.add,(front_lin t r).add,chart.add]
    let B : Piece (t+r) := ⟨D,1,h,fun x => f (xorWord chart.anchor x),lh⟩
    refine ⟨t+r,root',B::bs.map (weaken r),?_,lr,?_,?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,dim,Nat.add_assoc]
    · simp [len]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact ⟨h,lh,chart.anchor,rfl⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
        exact copy_weaken r (copies c hc)
    · intro x
      rw [board,board_weaken,be,eval,eval,hl,hu]
      change (f (xorWord chart.anchor (chart.emb _ _ _)) ^^ _) = _
      rw [chart.value,Bool.xor_assoc]
    · intro x hx
      obtain ⟨h₁,h₂,h₃⟩ := chart.inj (l.pick (root' x)) (u.pick (root' x))
        (front t r x) (hx B (by simp))
      obtain ⟨sil,last⟩ := bv (back r x) <|
        vanish_weaken bs x (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      refine ⟨?_,fun hroot => joint_zero x h₃ (last hroot)⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|mem
      · exact h₁
      · exact h₂
      · exact sil p mem

/-- On all balanced edge multisets we obtain a witness of dimension
    (q+r) times the number of edges, for both output conventions.
    Its constant value is zero. -/
theorem realize (atlas : EdgeAtlas step a g f A r) (fixed : Bool)
    (es : List (V α × V α)) (legal : ∀ e ∈ es, Legal step a g e)
    (bal : balanced es) : T f (q+r) fixed es.length := by
  obtain ⟨m,dm,ps,names,inj,z⟩ := pair_ports A es.length _ (ends_length es) (marks bal)
  obtain ⟨t,root,bs,dt,_,len,copies,be,bv⟩ := assemble atlas es legal ps names
  have zeroes : ∀ x, board bs x = false := fun x => (be x).trans (z _)
  refine ⟨t,bs,len,?_,copies,?_,?_,?_⟩
  · rw [dt,dm,Nat.mul_add]
    exact Nat.le_refl _
  · intro x hx
    obtain ⟨sil,backzero⟩ := bv x hx
    exact backzero (inj _ sil)
  · intro u v x
    simp [mixed,deriv,zeroes]
  · intro _ x
    rw [zeroes,zeroes]

end Slice.Realize

