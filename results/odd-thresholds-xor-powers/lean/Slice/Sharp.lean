import Slice.Extract

/-!
Exact optima for the same Boolean function on disjoint copies.
Every copy uses an affine map on a common parameter space and their
product must be injective. No prescribed dimension or rate occurs in
Equality. For ambient width D, writing m and m₂ for the two maxima,
2 * (n * D - m) = n * (2 * D - m₂) reduces to 2 * m = n * m₂.
-/
namespace Slice.Sharp
open Slice.Block Slice.Certificate Slice.MachineColour Slice.Realize
open Slice.Layers Slice.TraceLength

variable {D k m n : Nat} {f : Word D → Bool} {fixed : Bool}

/-- An affine flat of precisely m dimensions, with translated copies.
    The fixed flag asks for constant output, otherwise affine suffices. -/
def ExistsDim (f : Word D → Bool) (fixed : Bool) (n m : Nat) : Prop :=
  ∃ bs : List (Piece m), bs.length = n ∧
    (∀ b ∈ bs, Copy f b) ∧ faithful bs ∧ flatOutput bs ∧
    (fixed = true → ∀ x, board bs x = board bs (zero m))

def MaxAt (f : Word D → Bool) (fixed : Bool) (n m : Nat) : Prop :=
  ExistsDim f fixed n m ∧ ∀ t, ExistsDim f fixed n t → t ≤ m

/-- Both optima are taken over actual flats. The reference pair always
    uses the affine convention, including when the output is constant. -/
def Equality (f : Word D → Bool) (fixed : Bool) (n : Nat) : Prop :=
  ∃ m m₂, MaxAt f false 2 m₂ ∧ MaxAt f fixed n m ∧ 2*m = n*m₂

theorem max_unique {u : Nat} (a : MaxAt f fixed n m) (b : MaxAt f fixed n u) :
    m = u :=
  Nat.le_antisymm (b.2 _ a.1) (a.2 _ b.1)

theorem cap (lim : Limit f (2*k)) (h : ExistsDim f fixed n m) :
    m ≤ n*k := by
  obtain ⟨bs,len,cp,inj,aff,_⟩ := h
  have b := Certificate.dimension lim bs cp inj aff
  rw [len, Nat.mul_left_comm] at b
  omega

theorem witness_iff_max (lim : Limit f (2*k)) :
    T f k fixed n ↔ MaxAt f fixed n (n*k) := by
  constructor
  · rintro ⟨m,bs,len,big,cp,inj,aff,out⟩
    have h : ExistsDim f fixed n m := ⟨bs,len,cp,inj,aff,out⟩
    have eq : m = n*k := Nat.le_antisymm (cap lim h) big
    exact ⟨eq ▸ h,fun t ht => cap lim ht⟩
  · rintro ⟨⟨bs,len,cp,inj,aff,out⟩,_⟩
    exact ⟨n*k,bs,len,Nat.le_refl _,cp,inj,aff,out⟩

theorem witness_iff_equality (lim : Limit f (2*k)) (pair : T f k false 2) :
    T f k fixed n ↔ Equality f fixed n := by
  have ref := (witness_iff_max lim).mp pair
  rw [witness_iff_max lim]
  constructor
  · intro h
    exact ⟨n*k,2*k,ref,h,Nat.mul_left_comm 2 n k⟩
  · rintro ⟨u,v,hv,hu,eq⟩
    rw [max_unique hv ref,Nat.mul_left_comm n 2 k] at eq
    have e : u = n*k := by omega
    exact e ▸ hu

variable {α : Type} {step : α → α} {a g : α} {q p r : Nat}
  {A : Tables α q} {H : V α → Word q → Bool}

/-- Repetitions of an identity edge in even multiplicity are balanced
    for every cut, giving a constant zero witness via the edge charts. -/
theorem even_witness (charts : EdgeAtlas step a g f H r) (fixed : Bool) (j : Nat) :
    T f (q+r) fixed (2*j) := by
  let e : V α × V α := (.left a,.right a)
  let es := List.replicate (2*j) e
  have ok : ∀ u ∈ es, Legal step a g u := by
    intro u hu
    have h := (List.mem_replicate.mp hu).2
    rw [h]
    exact .stay a
  have bal : balanced es := by
    intro c
    simp only [crossings,es,List.map_replicate,List.sum_replicate_nat]
    rw [Nat.mul_assoc]
    omega
  simpa only [es,List.length_replicate] using realize charts fixed es ok bal

theorem bound_of_single (s : Single step a g A p f) :
    Limit f (2*(q+(2*q+p))) := by
  rw [show q+(2*q+p) = 3*q+p by omega]
  exact single_limit s

theorem even_max (s : Single step a g A p f)
    (charts : EdgeAtlas step a g f H (2*q+p)) (fixed : Bool) (j : Nat) :
    MaxAt f fixed (2*j) ((2*j)*(q+(2*q+p))) :=
  (witness_iff_max (bound_of_single s)).mp (even_witness charts fixed j)

theorem local_iff (s : Single step a g A p f)
    (charts : EdgeAtlas step a g f H (2*q+p)) (fixed : Bool) (n : Nat) :
    T f (q+(2*q+p)) fixed n ↔ Equality f fixed n :=
  witness_iff_equality (bound_of_single s) (even_witness charts false 1)

theorem interface_of_local (s : Single step a g A p f) (width : 4 < q)
    (charts : EdgeAtlas step a g f H (2*q+p)) (fixed : Bool) :
    Transfer.Interface step a g (Equality f fixed) := by
  have h := Extract.interface_of_local s width charts fixed
  exact ⟨fun n odd eq => h.extract n odd ((local_iff s charts fixed n).mpr eq),
    fun es ok bal odd => (local_iff s charts fixed es.length).mp (h.realize es ok bal odd)⟩

theorem exact_threshold (s : Single step a g A p f) (width : 4 < q)
    (charts : EdgeAtlas step a g f H (2*q+p)) (fixed : Bool)
    (fix : step g = g) (first : First step a g n) :
    Equality f fixed (2 * max n 1 + 1) ∧
    ∀ j, j%2=1 → Equality f fixed j → 2 * max n 1 + 1 ≤ j :=
  Transfer.exact_threshold fix (interface_of_local s width charts fixed) first

theorem finite_iff (s : Single step a g A p f) (width : 4 < q)
    (charts : EdgeAtlas step a g f H (2*q+p)) (fixed : Bool)
    (fix : step g = g) :
    (∃ j, j%2=1 ∧ Equality f fixed j) ↔ Hits step g a :=
  Transfer.finite_iff fix (interface_of_local s width charts fixed)

end Slice.Sharp
