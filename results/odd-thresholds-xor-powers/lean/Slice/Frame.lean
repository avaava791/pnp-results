import Slice.Representatives

/-! Linear coordinates on a projected copy and its residual. -/
namespace Slice.Frame
open Slice.Block Slice.Certificate Slice.ResidualParity Slice.Representatives
open Slice.SeedGuard
variable {m d r k D : Nat} {fixed : Bool}

theorem discrepancy {F G : Word d → Bool} (e : Equivalent fixed F G) :
    ∃ (a : Word d → Bool) (t : Bool),
      (∀ x y, a (xorWord x y) = (a x ^^ a y)) ∧
      (fixed = true → ∀ x, a x = false) ∧
      (∀ x, G x = (F x ^^ a x ^^ t)) := by
  let t := F (zero d) ^^ G (zero d)
  refine ⟨fun x => F x ^^ G x ^^ t,t,?_,?_,?_⟩
  · intro x y
    have h := e.second y x (zero d)
    simp only [mixed,deriv,zeroAdd] at h
    have bit : ∀ a b c e f g u v : Bool,
        ((a ^^ b) ^^ (c ^^ e)) = ((f ^^ g) ^^ (u ^^ v)) →
        (a ^^ f ^^ (e ^^ v)) = ((b ^^ g ^^ (e ^^ v)) ^^ (c ^^ u ^^ (e ^^ v))) := by decide
    exact bit _ _ _ _ _ _ _ _ h
  · intro flag x
    dsimp only
    rw [e.constant flag x]
    exact Bool.xor_self _
  · intro x
    have bit : ∀ a b c : Bool, b = (a ^^ (a ^^ b ^^ c) ^^ c) := by decide
    exact bit _ _ _

theorem linearize {M : Word d → Word r} (hm : Aff M)
    (inj : ∀ x y, M x = M y → x = y) (onto : ∀ y, ∃ x, M x = y) :
    ∃ L : Word d → Word r, Lin L ∧ (∀ x, L x = zero r → x = zero d) ∧
      (∀ y, ∃ x, L x = y) ∧ (∀ x, xorWord (M (zero d)) (L x) = M x) ∧ d = r := by
  let L := fun x => xorWord (M (zero d)) (M x)
  have l : Lin L := by
    refine ⟨selfAdd _,?_⟩
    intro x y
    have e : M (xorWord x y) = xorWord (xorWord (M x) (M (zero d))) (M y) := by
      simpa only [add0] using hm x (zero d) y
    unfold L
    rw [e]
    simp only [assoc]
  have iv (x) (hx : L x = zero r) := (inj _ _ ((xor_zero _ _).mp hx)).symm
  have ov (y) : ∃ x, L x = y := by
    obtain ⟨x,hx⟩ := onto (xorWord (M (zero d)) y)
    exact ⟨x,by unfold L;rw [hx,← assoc,selfAdd,zeroAdd]⟩
  refine ⟨L,l,iv,ov,fun x => by unfold L; rw [← assoc,selfAdd,zeroAdd],?_⟩
  have e : project (all d) L = all r := by
    funext y; apply propext
    obtain ⟨x,hx⟩ := ov y
    exact ⟨fun _ => trivial,fun _ => ⟨x,trivial,hx.symm⟩⟩
  have := Layers.image_dim l iv (all_sub d)
  rw [e,all_dim,all_dim] at this
  exact this.symm

structure Coordinates {m : Nat} (fixed : Bool) (b : Piece m) where
  d : Nat
  F : Word d → Bool
  size : d + 2*dimS (Directions b.f (reach b [])) = weightOfCopy b
  project : ∀ {r : Nat} (G : Word r → Bool), Same fixed G F → r = d ∧
    ∃ (z : Word r) (v : Word m → Word r) (_hv : Lin v), (∀ t, ∃ x, v x = t) ∧
      Equivalent fixed (fun x => b.f (b.h x)) (fun x => G (xorWord z (v x))) ∧
      Nonempty (PartChart.Chart fixed b (⟨r,1,fun x => x,G,⟨rfl,fun _ _ => rfl⟩⟩ : Piece r))
  lift : ∀ {D k : Nat} {f : Word D → Bool} {β : Type} {w : β → Nat}
    (A : ∀ z, Word (w z) → Bool) (ts : List β), Copy f b → weightOfCopy b = 2*k →
      Same fixed (observe A ts) F → Nonempty (Chart f k fixed A ts)

/-- A section of the direction quotient after an arbitrary affine
change of its coordinates, including the allowed output correction. -/
structure Adapted (fixed : Bool) (b : Piece m) (G : Word r → Bool) where
  U : Word r → Word b.d
  lin : Lin U
  direct : ∀ x, Directions b.f (reach b []) (U x) → x = zero r
  inside : ∀ x, reach b [] (U x)
  cover : ∀ z, reach b [] z → ∃ x, Directions b.f (reach b []) (xorWord z (U x))
  a : Word b.d
  anchor : reach b [] a
  change : Word r → Bool
  add : ∀ x y, change (xorWord x y) = (change x ^^ change y)
  constant : fixed = true → ∀ x, change x = false
  t : Bool
  value : ∀ x, b.f (xorWord a (U x)) = (G x ^^ change x ^^ t)

variable {b : Piece m} {G : Word r → Bool}

/-- Transport the actual section, and retain its relationship with the
given projection, without assuming a normal form for G. -/
theorem adapt {u : Word d → Word b.d} (hu : Lin u)
    (ind : ∀ x, Directions b.f (reach b []) (u x) → x = zero d)
    (inside : ∀ x, reach b [] (u x))
    (cover : ∀ y, reach b [] y → ∃ x, Directions b.f (reach b []) (xorWord y (u x)))
    (e : Same fixed G (fun x => b.f (u x))) : r = d ∧ Nonempty (Adapted fixed b G) := by
  obtain ⟨M,hm,inj,onto,corr⟩ := e
  obtain ⟨L,l,iv,ov,eq,size⟩ := linearize hm inj onto
  obtain ⟨c,t,add,constant,output⟩ := discrepancy corr
  refine ⟨size,⟨⟨_,Realize.compose l hu,fun x hx => iv x (ind _ hx),
    fun x => inside _,?_,u (M (zero r)),inside _,c,add,constant,t,?_⟩⟩⟩
  · intro z hz
    obtain ⟨y,hy⟩ := cover _ hz
    obtain ⟨x,rfl⟩ := ov y
    exact ⟨x,hy⟩
  · intro x
    rw [← hu.add,eq]
    exact output x

variable (C : Adapted fixed b G)

include C in
theorem chart : Nonempty (PartChart.Chart fixed b
    (⟨r,1,fun x => x,G,⟨rfl,fun _ _ => rfl⟩⟩ : Piece r)) := by
  refine ⟨⟨_,directions_sub b.f (reach_sub _ _),C.U,C.lin,C.direct,?_,fun _ h => h,
    C.a,C.anchor,fun v => C.t ^^ (b.f v ^^ b.f (zero b.d)),C.change,C.add,C.constant,?_⟩⟩
  · intro z
    refine ⟨C.cover _,?_⟩
    rintro ⟨x,h⟩
    exact (sub_translate (reach_sub b []) (C.inside x) z).mp h.1
  · intro x v hv
    rw [hv.2 _ ((reach_sub _ _).add C.anchor (C.inside x)),C.value]
    simp only [Bool.xor_assoc]

def BitAff (F : Word d → Bool) :=
  ∀ x y z, F (xorWord (xorWord x y) z) = (F x ^^ F y ^^ F z)

theorem add_correction {F H E : Word d → Bool} (h : BitAff E)
    (fixedE : fixed = true → ∀ x, E x = E (zero d))
    (eq : ∀ x, F x = (H x ^^ E x)) : Equivalent fixed F H := by
  constructor
  · intro u v x
    have a := h (xorWord x v) x (xorWord x u)
    rw [comm x v,cancel,comm v,assoc,comm u v,← assoc,comm v x] at a
    simp only [mixed,deriv,eq,a]
    have bit : ∀ u v w z a b c : Bool,
      (((u ^^ (a ^^ c ^^ b)) ^^ (v ^^ a)) ^^ ((w ^^ b) ^^ (z ^^ c))) =
        ((u ^^ v) ^^ (w ^^ z)) := by decide
    exact bit _ _ _ _ _ _ _
  · intro flag x
    rw [eq,eq,fixedE flag x]
    simp [Bool.xor_comm]

variable (slope : fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d))

include slope in
theorem adjust {n : Nat} {R : Word n → Word r} {N : Word n → Word b.d}
    (hr : Aff R) (hn : Aff N) (free : ∀ x, Directions b.f (reach b []) (N x)) :
    Equivalent fixed (fun x => b.f (xorWord (xorWord C.a (C.U (R x))) (N x)))
      (fun x => G (R x)) := by
  let E := fun x => C.change (R x) ^^ C.t ^^ b.f (N x) ^^ b.f (zero b.d)
  apply add_correction (E:=E)
  · intro x y z
    have a : b.f (N (xorWord (xorWord x y) z)) = (b.f (N x) ^^ b.f (N y) ^^ b.f (N z)) := by
      rw [hn,(free z).2 _ ((reach_sub _ _).add (free x).1 (free y).1),
        (free y).2 _ (free x).1]
      have bit : ∀ a b c d : Bool, (a ^^ b ^^ d ^^ c ^^ d) = (a ^^ b ^^ c) := by decide
      exact bit _ _ _ _
    unfold E
    rw [a,hr,C.add,C.add]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  · intro flag x
    unfold E
    rw [C.constant flag,C.constant flag,slope flag _ (free x),slope flag _ (free _)]
  · intro x
    rw [(free x).2 _ ((reach_sub _ _).add C.anchor (C.inside _)),C.value]
    simp only [E,Bool.xor_assoc]

include C in
theorem quotient : ∃ (v : Word m → Word r), Lin v ∧ (∀ t, ∃ x, v x = t) ∧
    ∀ x, Directions b.f (reach b []) (xorWord (b.h x) (C.U (v x))) := by
  have hb (x) : reach b [] (b.h x) := ⟨x,by simp [vanish],rfl⟩
  obtain ⟨v,good⟩ := Classical.axiomOfChoice (fun x => C.cover _ (hb x))
  have sub := directions_sub b.f (reach_sub b [])
  have only (x t) (h : Directions b.f (reach b []) (xorWord (b.h x) (C.U t))) : v x = t := by
    have a := sub.add (good x) h
    rw [shuffle,selfAdd,zeroAdd,← C.lin.add] at a
    exact (xor_zero _ _).mp (C.direct _ a)
  refine ⟨v,⟨only _ _ ?_,fun x y => only _ _ ?_⟩,?_, good⟩
  · rw [C.lin.z,b.lin.z,selfAdd]
    exact sub.z
  · rw [b.lin.add,C.lin.add,shuffle]
    exact sub.add (good _) (good _)
  · intro t
    obtain ⟨x,_,e⟩ := C.inside t
    exact ⟨x,only _ _ (by rw [e,selfAdd]; exact sub.z)⟩

include C slope in
theorem read : ∃ (z : Word r) (v : Word m → Word r) (_hv : Lin v),
    (∀ t, ∃ x, v x = t) ∧
    Equivalent fixed (fun x => b.f (b.h x)) (fun x => G (xorWord z (v x))) := by
  obtain ⟨v,l,onto,hv⟩ := quotient C
  obtain ⟨z,hz⟩ := C.cover _ C.anchor
  let N := fun x => xorWord (b.h x) (C.U (v x))
  have ln : Lin N :=
    ⟨by unfold N;rw [b.lin.z,l.z,C.lin.z,selfAdd],
      fun x y => by unfold N;rw [b.lin.add,l.add,C.lin.add,shuffle]⟩
  have e := adjust C slope (offset l z) (offset ln (xorWord C.a (C.U z)))
    (fun x => (directions_sub _ (reach_sub _ _)).add hz (hv x))
  have eq (x) : xorWord (xorWord C.a (C.U (xorWord z (v x))))
        (xorWord (xorWord C.a (C.U z)) (N x)) = b.h x := by
    unfold N
    rw [C.lin.add,← assoc C.a (C.U z) (C.U (v x)),shuffle,selfAdd,zeroAdd,comm (b.h x),← assoc,selfAdd,zeroAdd]
  refine ⟨z,v,l,onto,?_⟩
  simpa only [eq] using e

theorem aff_of_lin {X : Word d → Word r} (l : Lin X) : Aff X := by
  intro x y z
  rw [l.add,l.add]

/- Restore all free coordinates, retaining their possible linear
contribution in the affine convention. -/
include slope in
theorem embedding :
    ∃ (s : Nat) (W : Word (r+s) → Word b.d),
      2*s+r = r + 2*dimS (Directions b.f (reach b [])) ∧
      Lin W ∧ (∀ x, W x = zero b.d → x = zero _) ∧
      Equivalent fixed (fun x => b.f (xorWord C.a (W x))) (fun x => G (back s x)) := by
  obtain ⟨s,u,l,size,inj,span⟩ := Section.basis (directions_sub b.f (reach_sub b []))
  have inside (x) := (span _).mpr ⟨x,rfl⟩
  let W : Word (r+s) → Word b.d :=
    fun x => xorWord (C.U (back s x)) (u (front r s x))
  refine ⟨s,W,by omega,⟨?_,?_⟩,?_,?_⟩
  · unfold W
    rw [(Realize.back_lin r s).z,(Realize.front_lin r s).z,l.z,C.lin.z,selfAdd]
  · intro x y
    unfold W
    rw [(Realize.back_lin r s).add,(Realize.front_lin r s).add,l.add,C.lin.add,shuffle]
  · intro x h
    have e := (xor_zero _ _).mp h
    have z := C.direct _ (by rw [e]; exact inside _)
    refine Realize.joint_zero x (inj _ ?_) z
    exact e.symm.trans ((congrArg C.U z).trans C.lin.z)
  · have a := adjust C slope (aff_of_lin (Realize.back_lin r s))
      (aff_of_lin (Realize.compose (Realize.front_lin r s) l)) (fun x => inside _)
    simpa only [W,assoc] using a

include slope in
theorem restore {f : Word D → Bool} {β : Type} {w : β → Nat}
    (A : ∀ z, Word (w z) → Bool) (ts : List β) (copy : Copy f b)
    (E : Adapted fixed b (observe A ts))
    (size : width w ts + 2*dimS (Directions b.f (reach b [])) = 2*k) :
    Nonempty (Chart f k fixed A ts) := by
  obtain ⟨s,W,num,lin,inj,eq⟩ := embedding E slope
  obtain ⟨h,l,t,rfl⟩ := copy
  refine ⟨⟨s,num.trans size,xorWord t E.a,W,lin,inj,?_⟩⟩
  simpa only [assoc] using eq

theorem exists_coords {m : Nat} (fixed : Bool) (b : Piece m)
    (slope : fixed = true → ∀ v, Directions b.f (reach b []) v → b.f v = b.f (zero b.d)) :
    Nonempty (Coordinates fixed b) := by
  have hr := reach_sub b []
  have hd := directions_sub b.f hr
  obtain ⟨d,u,hu,size,ind,inside,cover⟩ := Section.quotient hd hr (fun _ h => h.1)
  have count : d + 2*dimS (Directions b.f (reach b [])) = weightOfCopy b := by
    unfold weightOfCopy weightOf
    omega
  refine ⟨⟨d,fun x => b.f (u x),count,?_,?_⟩⟩
  · intro r G e
    obtain ⟨dim,⟨E⟩⟩ := adapt hu ind inside cover e
    obtain ⟨z,v,l,onto,out⟩ := read E slope
    exact ⟨dim,z,v,l,onto,out,chart E⟩
  · intro D k f β w A ts cp score e
    obtain ⟨dim,⟨E⟩⟩ := adapt hu ind inside cover e
    exact restore slope A ts cp E (by rw [dim,count,score])

end Slice.Frame
