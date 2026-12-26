import Ports
import Essential
import Budget

/- A semantic restriction on any one-bit cut. All tests use actual
   outputs, including under the two single-coordinate changes. -/
namespace Rows
open List HalfFamily Cone Ports
variable {n g h : Nat} {f : Bits → Bool} {D E : Circuit}

def Realizes (n : Nat) (f : Bits → Bool) (D E : Circuit) : Prop :=
  ∀ x ∈ cube n, eval D x [eval E x []] = f x

theorem flip_mem {x : Bits} (hx : x ∈ cube n) (a : Nat) :
    flip x a ∈ cube n := (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))

theorem off {a : Nat} (no : ¬ Depends D a) (x m : Bits) :
    eval D (flip x a) m = eval D x m :=
  Classical.byContradiction (fun d => no ⟨x,m,d⟩)

theorem transmitted (ok : Realizes n f D E) {x : Bits} (hx : x ∈ cube n)
    {y : Nat} (live : f (flip x y) ≠ f x) (no : ¬ Depends D y) :
    eval E (flip x y) [] ≠ eval E x [] ∧ (∃ u v w, eval D u v ≠ eval D u w) := by
  rw [← ok _ (flip_mem hx y),← ok x hx,off no] at live
  exact ⟨fun eq => live (congrArg (fun b => eval D x [b]) eq),x,_,_,live⟩

/-- All the missed neighbors of a sensitive input must send the
    same (opposite) bit. The suffix cannot distinguish them even after
    an additional flip that is invisible to the prefix. -/
theorem indistinguishable (ok : Realizes n f D E) {x : Bits} (hx : x ∈ cube n)
    {a y z : Nat} (ny : ¬Depends D y) (nz : ¬Depends D z) (na : ¬Depends E a)
    (ly : f (flip x y) ≠ f x) (lz : f (flip x z) ≠ f x) :
    f (flip (flip x y) a) = f (flip (flip x z) a) := by
  have sym : eval E (flip x y) [] = eval E (flip x z) [] := by
    have sy := (transmitted ok hx ly ny).1
    have sz := (transmitted ok hx lz nz).1
    cases h : eval E x [] <;> cases h' : eval E (flip x y) [] <;>
      cases h'' : eval E (flip x z) [] <;> simp_all
  have ay : a ≠ y := by
    intro eq
    subst a
    exact (transmitted ok hx ly ny).1 (off na _ _)
  have az : a ≠ z := by
    intro eq
    subst a
    exact (transmitted ok hx lz nz).1 (off na _ _)
  rw [← ok _ (flip_mem (flip_mem hx y) a),← ok _ (flip_mem (flip_mem hx z) a),
      off na,off na,sym,commute _ _ _ ay,commute x a z az,off ny,off nz]
where
  commute (x : Bits) (a b : Nat) (ne : a ≠ b) :
      flip (flip x b) a = flip (flip x a) b := by
    unfold Cone.flip
    rw [getElem?_set_ne (Ne.symm ne),getElem?_set_ne ne]
    exact set_comm _ _ (Ne.symm ne)

noncomputable section
open scoped Classical

def seen (C : Circuit) (s : List Nat) := s.filter fun a => decide (Depends C a)
def missed (C : Circuit) (s : List Nat) := s.filter fun a => !(decide (Depends C a))

theorem seen_mem {a : Nat} {s : List Nat} : a ∈ seen D s ↔ a ∈ s ∧ Depends D a := by
  simp [seen]

theorem miss_mem {a : Nat} {s : List Nat} : a ∈ missed D s ↔ a ∈ s ∧ ¬Depends D a := by
  simp [missed]

theorem count {s : List Nat} (nd : s.Nodup) (C : Circuit) :
    (seen C s).length ≤ C.gates.length + 1 :=
  Cone.bound _ _ (nd.sublist filter_sublist) (fun _ ha => (seen_mem.mp ha).2)

theorem miss_count (ok : Realizes n f D E) {x : Bits} (hx : x ∈ cube n)
    {s : List Nat} (nd : s.Nodup)
    (live : ∀ a ∈ s, f (flip x a) ≠ f x) (small : D.gates.length + 1 < s.length) :
    s.length ≤ D.gates.length + (missed D s).length := by
  have partition : (seen D s).length + (missed D s).length = s.length :=
    Sharing.complement_count _ _
  have a := count nd D
  have pos : 0 < (missed D s).length := by omega
  obtain ⟨y,hy⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp pos)
  obtain ⟨mem,no⟩ := miss_mem.mp hy
  have lim := Bank.private_bound D (seen D s) (nd.sublist filter_sublist)
    (fun _ ha => (seen_mem.mp ha).2) (transmitted ok hx (live _ mem) no).2
  omega

/-- An input-derived test on a set of coordinates. It includes those
    coordinates and every coordinate that separates their second flips. -/
def closureAt (s : List Nat) (f : Bits → Bool) (x : Bits) (ys : List Nat) :=
  s.filter (fun a => decide (a ∈ ys ∨ ∃ y ∈ ys, ∃ z ∈ ys,
    f (flip (flip x y) a) ≠ f (flip (flip x z) a)))

theorem required (ok : Realizes n f D E) {x : Bits} (hx : x ∈ cube n)
    {s : List Nat} (live : ∀ a ∈ s, f (flip x a) ≠ f x) {ys : List Nat}
    (sub : ys ⊆ missed D s) {a : Nat} (ha : a ∈ closureAt s f x ys) :
    Depends E a := by
  apply Classical.byContradiction
  intro no
  have m := of_decide_eq_true (mem_filter.mp ha).2
  rcases m with h|⟨y,hy,z,hz,ne⟩
  · have b := miss_mem.mp (sub h)
    exact (transmitted ok hx (live _ b.1) b.2).1 (off no _ _)
  obtain ⟨my,ny⟩ := miss_mem.mp (sub hy)
  obtain ⟨mz,nz⟩ := miss_mem.mp (sub hz)
  exact ne (indistinguishable ok hx ny nz no (live _ my) (live _ mz))

/-- The conclusion contains no representation of the two functions
    inside the circuit. It uses only evaluations of the given target. -/
theorem obstruction {s : List Nat} (nd : s.Nodup) {x : Bits} (hx : x ∈ cube n)
    (live : ∀ a ∈ s, f (flip x a) ≠ f x) (low : g+1 < s.length)
    (one : One n f g h) :
    ∃ ys : List Nat, ys ⊆ s ∧ ys.Nodup ∧ ys.length = s.length-g ∧
      (closureAt s f x ys).length ≤ h+1 := by
  obtain ⟨E,D,eh,dg,ok⟩ := one
  have valid : Realizes n f D E := ok
  have enough := miss_count valid hx nd live (by omega)
  let ys := (missed D s).take (s.length-g)
  have sub : ys.Sublist (missed D s) := take_sublist _ _
  refine ⟨ys,fun _ ha => (miss_mem.mp (sub.subset ha)).1,
    (nd.sublist filter_sublist).sublist sub,length_take_of_le (by omega),?_⟩
  exact Nat.le_trans (Cone.bound E _ (nd.sublist filter_sublist)
    (fun _ ha => required valid hx live sub.subset ha)) (by omega)

end
end Rows
