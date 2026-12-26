import DeltaEightDefs

/- A gate merging the coordinates S must retain enough information in
   one bit. The mask r designates coordinates freely readable at every
   later gate. On a forbidden S, a short list of pairs of faces forces
   inconsistent requirements on any coloring of S together with r. -/
namespace DeltaEight
open DeltaBase List

private def check (s : Nat) (w : Witness) : Bool :=
  (w.x ||| s == w.u ||| s) && (w.y ||| s == w.v ||| s) &&
  (w.x &&& 215 == w.y &&& 215) && (goal w.x != goal w.y) &&
  (w.u &&& 215 == w.v &&& 215) && (goal w.u == goal w.v) &&
  (w.u &&& 215 == w.z &&& 215) && (goal w.u != goal w.z)

private theorem conflict {F : Sig} (h : Faces F) {s : Nat} {w : Witness}
    (hw : check s w = true) :
    w.x ||| s = w.u ||| s ∧ w.y ||| s = w.v ||| s ∧
    (F w.x = F w.u → F w.y = F w.v → False) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,l⟩,m⟩,n⟩ := hw
  refine ⟨a,b,fun p q => ?_⟩
  have first : F w.x ≠ F w.y := fun z => d (h _ _ c z)
  have left : F w.u ≠ F w.z := fun z => n (h _ _ m z)
  have right : F w.v ≠ F w.z := fun z => n (l.trans (h _ _ (e.symm.trans m) z))
  rw [p,q] at first
  exact (by decide +kernel : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False) _ _ _ first left right

theorem essential {F : Sig} (h : Faces F) (j : Nat) (hj : j < 8) :
    ∃ x y : Nat, x ||| 2^j = y ||| 2^j ∧ F x ≠ F y := by
  have good : ∀ i : Fin 8, check (2^i.val) (missing i.val) = true := by decide +kernel
  obtain ⟨a,b,p⟩ := conflict h (good ⟨j,hj⟩)
  by_cases e : F (missing j).x = F (missing j).u
  · exact ⟨_,_,b,p e⟩
  · exact ⟨_,_,a,e⟩

private def equalAt (v : Sig) (c : Clause) : Bool :=
  (v c.i == v c.j) && (v c.l == v c.m)

private def pick (a b c d e f g : Bool) : Sig
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

set_option maxHeartbeats 2000000 in
private theorem collision (k : Fin 7) (v : Sig) :
    ∃ c ∈ pattern k.val, v c.i = v c.j ∧ v c.l = v c.m := by
  have all : ∀ k : Fin 7, ∀ a b c d e f g : Bool,
      (pattern k.val).any (equalAt (pick a b c d e f g)) = true := by decide +kernel
  have bounds : ∀ k : Fin 7, (pattern k.val).all (fun c =>
      decide (c.i < 7 ∧ c.j < 7 ∧ c.l < 7 ∧ c.m < 7)) = true := by decide +kernel
  obtain ⟨c,m,z⟩ := any_eq_true.mp (all k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
  obtain ⟨a,b,d,e⟩ := of_decide_eq_true (all_eq_true.mp (bounds k) _ m)
  have ident (i : Nat) (hi : i < 7) :
      pick (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) i = v i := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [equalAt,ident _ a,ident _ b,ident _ d,ident _ e,Bool.and_eq_true,beq_iff_eq] at z
  exact ⟨c,m,z⟩

private def link (x y p q : Nat) : Bool :=
  x == y || (x == p && y == q) || (x == q && y == p)

private theorem linked (f : Sig) {x y p q : Nat} (e : f p = f q)
    (h : link x y p q = true) : f x = f y := by
  simp only [link,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (rfl|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · rfl
  · exact e
  · exact e.symm

private def key (d : Doc) (j : Nat) := d.keys[j]?.getD 0

private def matchesClause (m : Nat) (d : Doc) (c : Clause) (w : Witness) : Bool :=
  let p := w.x &&& m
  let q := w.u &&& m
  let s := w.y &&& m
  let t := w.v &&& m
  let a := key d c.i
  let b := key d c.j
  let e := key d c.l
  let g := key d c.m
  (link p q a b && link s t e g) || (link p q e g && link s t a b)

private def valid (r : Nat) (d : Doc) : Bool :=
  d.rows.all (check d.mask) &&
    (pattern d.shape.val).all fun c => d.rows.any (matchesClause (r ||| d.mask) d c)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem verified : freeMasks.all (fun r => (docs r).all (valid r)) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem covered : freeMasks.all (fun r => (supports r).all fun s =>
    (supports r).all fun t => decide (s &&& t ≠ 0 ∨ s ||| t ∈ supports r) ||
       (docs r).any (fun d => d.mask == (s ||| t))) = true := by
  decide +kernel

private theorem forbidden {F f : Sig} (h : Faces F) (r : Nat) (hr : r ∈ freeMasks)
    (d : Doc) (hd : d ∈ docs r) (loc : Local (r ||| d.mask) f)
    (pass : ∀ x y : Nat, x ||| d.mask = y ||| d.mask → f x = f y → F x = F y) : False := by
  have validDoc := all_eq_true.mp (all_eq_true.mp verified r hr) d hd
  obtain ⟨checked,all⟩ := Bool.and_eq_true_iff.mp validDoc
  obtain ⟨c,mem,one,two⟩ := collision d.shape (fun j => f (key d j))
  obtain ⟨w,hw,matchw⟩ := any_eq_true.mp (all_eq_true.mp all c mem)
  obtain ⟨a,b,no⟩ := conflict h (all_eq_true.mp checked _ hw)
  have cut (x : Nat) : f x = f (x &&& (r ||| d.mask)) :=
    loc _ _ (by rw [Nat.and_assoc,Nat.and_self])
  refine no (pass _ _ a ?_) (pass _ _ b ?_)
  all_goals
    first | rw [cut w.x,cut w.u] | rw [cut w.y,cut w.v]
    simp only [matchesClause,Bool.or_eq_true,Bool.and_eq_true] at matchw
    rcases matchw with ⟨e,k⟩|⟨e,k⟩ <;> first
      | exact linked f one e | exact linked f two e | exact linked f one k | exact linked f two k

theorem combine {F f : Sig} (h : Faces F) {r s t : Nat} (hr : r ∈ freeMasks)
    (hs : s ∈ supports r) (ht : t ∈ supports r) (dis : s &&& t = 0)
    (loc : Local (r ||| (s ||| t)) f)
    (pass : ∀ x y : Nat, x ||| (s ||| t) = y ||| (s ||| t) → f x = f y → F x = F y) :
    s ||| t ∈ supports r := by
  have v := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp covered r hr) s hs) t ht
  rcases Bool.or_eq_true_iff.mp v with l|k
  · exact (of_decide_eq_true l).resolve_left (fun e => e dis)
  obtain ⟨d,hd,mask⟩ := any_eq_true.mp k
  rw [← beq_iff_eq.mp mask] at loc pass
  exact False.elim (forbidden h r hr d hd loc pass)

end DeltaEight
