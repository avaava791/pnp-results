module
public import Closure
@[expose] public section
open LocalTree Tree Profile
open scoped Classical
noncomputable section
namespace Enumeration
variable {k r p b : Nat}
abbrev Panel (k r b : Nat) := Fin (k+1) → Sig (k+1) r b
abbrev Grove (k : Nat) := Fin (k+1) → Tree

def pack (f : Fin (k+1) → Test (k+1) p) :=
  ∃ v : Fin p → Bits (k+1), (∀ j, v j (Fin.last k) = true) ∧
    ∀ i, f i v (fun j => v j i)

def floorOK (A : Panel k r b) :=
  ∀ v : Bits (k+1), v (Fin.last k) = false →
    b ≤ ∑ i, if v i then 0 else ((A i).1 v).val

def feasible (k r b : Nat) :=
  ∃ A : Panel k r b, (∀ i, A i ∈ pool i) ∧
    pack (fun i => (A i).2.1) ∧ ¬pack (fun i => (A i).2.2) ∧ floorOK A

def bound (k r : Nat) := (k+1)*r
def M (k r : Nat) := Nat.findGreatest (feasible k r) (bound k r)

def many (e : Fin (k+1) → Nat) (T : Grove k) (p : Nat) :=
  ∃ v : Fin p → Reading, (∀ j, v j (e (Fin.last k)) = true) ∧
    ∀ i, Able (T i) v (fun j => v j (e i))

def high (e : Fin (k+1) → Nat) (T : Grove k) (b : Nat) :=
  ∀ v : Reading, v (e (Fin.last k)) = false →
    b ≤ ∑ i, if v (e i) then 0 else (T i).price b v

variable {e : Fin (k+1) → Nat} {T : Grove k} {A : Panel k r b}

theorem transport (inj : Function.Injective e) {f : Fin (k+1) → Test (k+1) p}
    (ok : ∀ i, correct e (T i) (f i)) :
    pack f ↔ many e T p := by
  constructor
  · rintro ⟨w,h,hw⟩
    choose v hv using fun j => inj.surjective_comp_right (w j)
    have eq : w = fun j => v j ∘ e := (funext hv).symm
    rw [eq] at h hw
    exact ⟨v,h,fun i => (ok i v _).mp (hw i)⟩
  · rintro ⟨v,h,hv⟩
    exact ⟨fun j => v j ∘ e,h,fun i => (ok i v _).mpr (hv i)⟩

theorem priceOK (inj : Function.Injective e) (h : ∀ i, Enc e i (T i) (A i)) :
    floorOK A ↔ high e T b := by
  have atV (v : Reading) :
      (∑ i, if (v ∘ e) i then 0 else ((A i).1 (v ∘ e)).val) =
        ∑ i, if v (e i) then 0 else (T i).price b v := by
    apply Finset.sum_congr rfl
    intro i _
    rw [cost (h i)]
    rfl
  constructor
  · intro ok v off
    rw [← atV]
    exact ok _ off
  · intro ok w off
    obtain ⟨v,rfl⟩ := inj.surjective_comp_right w
    rw [atV]
    exact ok _ off

theorem realize (inj : Function.Injective e) :
    feasible k r b ↔ ∃ T : Grove k, (∀ i, ∃ x : Sig (k+1) r b, Enc e i (T i) x) ∧
      many e T r ∧ ¬many e T (r+1) ∧ high e T b := by
  constructor
  · rintro ⟨A,h,y,n,z⟩
    choose T ht using fun i => reconstruct e (h i)
    exact ⟨T,fun i => ⟨_,ht i⟩,(transport inj (fun i => (tests (ht i)).1)).mp y,
      mt (transport inj (fun i => (tests (ht i)).2)).mpr n,(priceOK inj ht).mp z⟩
  · rintro ⟨T,h,y,n,z⟩
    choose A ha using h
    exact ⟨A,fun i => complete (ha i),(transport inj (fun i => (tests (ha i)).1)).mpr y,
      mt (transport inj (fun i => (tests (ha i)).2)).mp n,(priceOK inj ha).mpr z⟩

#print axioms transport
#print axioms priceOK
#print axioms realize
end Enumeration
end
