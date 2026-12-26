import JointGain

/- Total gate cost, optimized over all two-stage realizations of a vector
   of Boolean functions. Private costs are completely unconstrained. -/
namespace TotalMin
open List HalfFamily Cone Cut JointGain Savings
variable {V : Type} {ids : List V} {n b h t : Nat} {f : V → Bits → Bool}

theorem direct (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    WithCap ids n f b h (separate ids n f) := by
  have each (i : V) : ∃ C : Circuit, C.gates.length = solo n f i ∧
      ∀ x ∈ cube n, eval C x [] = f i x := by
    obtain ⟨g,o,l,v⟩ := GateMinimum.optimal [i] n f
    exact ⟨⟨g,o i⟩,l,fun x hx => v x hx i mem_cons_self⟩
  let P : Plan V := ⟨[],[],fun i => Classical.choose (each i)⟩
  refine ⟨P,Nat.zero_le _,Nat.zero_le _,?_,fun x hx i _ =>
    (Classical.choose_spec (each i)).2 x hx⟩
  unfold cost separate
  rw [show P.gates.length = 0 from rfl,Nat.zero_add]
  exact Inline.sum_le (fun i _ => Nat.le_of_eq (Classical.choose_spec (each i)).1)

theorem relax {b' h' t' : Nat} (w : WithCap ids n f b h t) (p : b ≤ b') (q : h ≤ h')
    (r : t ≤ t') : WithCap ids n f b' h' t' := by
  obtain ⟨P,x,y,z,v⟩ := w
  exact ⟨P,Nat.le_trans x p,Nat.le_trans y q,Nat.le_trans z r,v⟩

theorem least (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    ∃ r, ∀ t, WithCap ids n f b h t ↔ r ≤ t := by
  suffices ∀ j, WithCap ids n f b h j → ∃ r, ∀ t, WithCap ids n f b h t ↔ r ≤ t from
    this _ (direct ids n f b h)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro w
    by_cases a : ∃ r, r < j ∧ WithCap ids n f b h r
    · obtain ⟨r,lt,v⟩ := a
      exact ih r lt v
    exact ⟨j,fun _ => ⟨fun v => Nat.le_of_not_lt (fun lt => a ⟨_,lt,v⟩),
      relax w (Nat.le_refl _) (Nat.le_refl _)⟩⟩

noncomputable def value (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :=
  Classical.choose (least ids n f b h)

theorem iff_le : WithCap ids n f b h t ↔ value ids n f b h ≤ t :=
  Classical.choose_spec (least ids n f b h) t

theorem exact (r : Nat) :
    value ids n f b h = r ↔ ∀ k, WithCap ids n f b h k ↔ r ≤ k := by
  simp only [iff_le]
  exact ⟨fun eq => by rw [eq];simp,fun p =>
    Nat.le_antisymm ((p _).mpr (Nat.le_refl _)) ((p _).mp (Nat.le_refl _))⟩

theorem realize (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    ∃ P : Plan V, P.out.length ≤ b ∧ P.gates.length ≤ h ∧
      cost P ids = value ids n f b h ∧ Essential.Correct P ids n f := by
  obtain ⟨P,w,c,l,v⟩ := iff_le.mpr (Nat.le_refl (value ids n f b h))
  exact ⟨P,w,c,Nat.le_antisymm l (iff_le.mp ⟨P,w,c,Nat.le_refl _,v⟩),v⟩

theorem antitone {b' h' : Nat} (p : b ≤ b') (q : h ≤ h') :
    value ids n f b' h' ≤ value ids n f b h :=
  iff_le.mp (relax (iff_le.mpr (Nat.le_refl _)) p q (Nat.le_refl _))

theorem bounds (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    GateMinimum.size ids n f ≤ value ids n f b h ∧ value ids n f b h ≤ separate ids n f := by
  obtain ⟨P,_,_,l,ok⟩ := realize ids n f b h
  obtain ⟨gs,out,len,v⟩ := Inline.compile P ids
  exact ⟨GateMinimum.fits_iff.mp ⟨gs,out,Nat.le_of_eq (len.trans l),
    fun x hx i hi => (v x i hi).trans (ok x hx i hi)⟩,iff_le.mp (direct ..)⟩

theorem duplicate (ids : List V) (n : Nat) (f : V → Bits → Bool) (b h : Nat) :
    separate ids n f ≤ value ids n f b h + (ids.length-1)*h := by
  obtain ⟨P,_,le,t,ok⟩ := realize ids n f b h
  have q := Savings.duplicate ok
  have ub := Nat.mul_le_mul_right P.gates.length (show ids.length ≤ (ids.length-1)+1 by omega)
  have s := Nat.mul_le_mul_left (ids.length-1) le
  rw [Nat.succ_mul] at ub
  unfold cost at t
  omega

theorem zero (ids : List V) (n : Nat) (f : V → Bits → Bool) (b : Nat) :
    value ids n f b 0 = separate ids n f := by
  have d := duplicate ids n f b 0
  simp only [Nat.mul_zero,Nat.add_zero] at d
  exact Nat.le_antisymm (bounds ..).2 d

theorem unchanged {r : V → Bits → Bool} (same : ∀ x ∈ cube n, ∀ i ∈ ids, f i x = r i x)
    (b h : Nat) : value ids n f b h = value ids n r b h := by
  apply (exact _).mpr
  intro t
  rw [← iff_le]
  constructor
  · rintro ⟨P,w,c,l,v⟩
    exact ⟨P,w,c,l,fun x hx i hi => (v x hx i hi).trans (same x hx i hi)⟩
  · rintro ⟨P,w,c,l,v⟩
    exact ⟨P,w,c,l,fun x hx i hi => (v x hx i hi).trans (same x hx i hi).symm⟩

end TotalMin
