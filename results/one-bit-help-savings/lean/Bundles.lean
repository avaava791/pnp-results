import Rows
import Corners
import TwoPorts

namespace Bundles
open List HalfFamily Cone Ports Rows
variable {p : List (List Nat)} {n h g : Nat} {f : Bits → Bool}

/-- Nonempty blocks on disjoint coordinates, with no unused data variables. -/
structure Family (p : List (List Nat)) (n : Nat) : Prop where
  distinct : p.flatten.Nodup
  inside : ∀ a ∈ p.flatten, a < n
  full : p.flatten.length = n
  pos : ∀ u ∈ p, u ≠ []
  ne : p ≠ []

theorem of_shape {d : Nat} (s : Shape p n d) (ne : p ≠ []) : Family p n :=
  ⟨s.distinct,s.inside,s.full,
    fun u hu => length_pos_iff.mp (by rw [s.size u hu];exact s.pos),ne⟩

theorem nonempty (s : Family p n) : 0 < n := by
  obtain ⟨u,hu⟩ := exists_mem_of_ne_nil p s.ne
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ (s.pos _ hu)
  rw [← s.full]
  exact length_pos_of_mem (mem_flatten.mpr ⟨_,hu,ha⟩)

/-- The purely combinatorial feasibility test. A partial block can
    suffice by itself. Otherwise the first stage is charged in whole blocks. -/
def Admissible (p : List (List Nat)) (n g h : Nat) :=
  (n-g ≤ h+1 ∧ ∃ u ∈ p, n-g ≤ u.length) ∨
  ∃ a b, (a ++ b : List (List Nat)).Perm p ∧ a ≠ [] ∧
    b.flatten.length ≤ g ∧ a.flatten.length ≤ h+1

theorem includes {x : Bits} {s t : List Nat} (st : t ⊆ s) :
    t ⊆ closureAt s f x t := by
  intro a ha
  exact mem_filter.mpr ⟨st ha,by simp [ha]⟩

/-- In a block touched by the selected inputs, every member separates
    two neighbors unless it is already selected. -/
theorem closure_block (corner : Corners p n f) {ys : List Nat} (sub : ys ⊆ p.flatten)
    (nd : ys.Nodup) {u : List Nat} (hu : u ∈ p) (small : u.length < ys.length)
    {y : Nat} (hy : y ∈ ys) (hyu : y ∈ u) :
    u ⊆ closureAt p.flatten f (replicate n true) ys := by
  have outside : ∃ z ∈ ys, z ∉ u := by
    apply Classical.byContradiction
    intro no
    have inside : ys ⊆ u := fun z hz => Classical.byContradiction (fun e => no ⟨z,hz,e⟩)
    exact Nat.not_le.mpr small (nd.length_le_of_subset inside)
  obtain ⟨z,hz,hzu⟩ := outside
  intro a ha
  by_cases h : a = y
  · subst a
    exact includes sub hy
  have eq := corner.same u hu a ha y hyu h
  have diff := corner.other u hu a ha z (sub hz) hzu
  refine mem_filter.mpr ⟨mem_flatten.mpr ⟨u,hu,ha⟩,decide_eq_true
    (Or.inr ⟨y,hy,z,hz,?_⟩)⟩
  intro bad
  have ly := corner.base y (sub hy)
  have lz := corner.base z (sub hz)
  apply diff
  rw [← bad,eq]
  exact Bool.eq_not_of_ne ly |>.trans (Bool.eq_not_of_ne lz).symm

theorem lower (s : Family p n) (corner : Corners p n f) (one : One n f g h) :
    Admissible p n g h := by
  by_cases lo : g+1 < n
  · have hx : replicate n true ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
    obtain ⟨ys,sub,nd,len,fee⟩ := obstruction s.distinct hx corner.base
      (by rw [s.full];exact lo) one
    rw [s.full] at len
    by_cases big : ∃ u ∈ p, n-g ≤ u.length
    · exact Or.inl ⟨by rw [← len]; exact Nat.le_trans (nd.length_le_of_subset (includes sub)) fee,big⟩
    classical
    let hits (u : List Nat) := decide (∃ a ∈ ys, a ∈ u)
    let a := p.filter hits
    let b := p.filter (fun u => !(hits u))
    have pr : (a ++ b).Perm p := filter_append_perm _ _
    have flat := pr.flatten
    rw [flatten_append] at flat
    have cover : ys ⊆ a.flatten := by
      intro y hy
      obtain ⟨u,hu,hu'⟩ := mem_flatten.mp (sub hy)
      have t : hits u = true := decide_eq_true ⟨y,hy,hu'⟩
      exact mem_flatten.mpr ⟨u,mem_filter.mpr ⟨hu,t⟩,hu'⟩
    have bound : a.flatten ⊆ closureAt p.flatten f (replicate n true) ys := by
      intro x hx
      obtain ⟨u,hu,hx⟩ := mem_flatten.mp hx
      obtain ⟨mem,test⟩ := mem_filter.mp hu
      obtain ⟨y,hy,inU⟩ := of_decide_eq_true test
      have lt : u.length < ys.length := by
        rw [len]
        exact Nat.lt_of_not_ge (fun bad => big ⟨u,mem,bad⟩)
      exact closure_block corner sub nd mem lt hy inU hx
    have up := (nodup_append.mp (flat.symm.nodup s.distinct)).1.length_le_of_subset bound
    have le := nd.length_le_of_subset cover
    have total := flat.length_eq
    rw [length_append,s.full] at total
    refine Or.inr ⟨a,b,pr,?_,by omega,by omega⟩
    intro e
    rw [e,flatten_nil,length_nil] at le
    omega
  · obtain ⟨u,hu⟩ := exists_mem_of_ne_nil _ s.ne
    have a := length_pos_iff.mpr (s.pos _ hu)
    exact Or.inl ⟨by omega,u,hu,by omega⟩

theorem perm_value (x : Bits) {p q : List (List Nat)} (pr : p.Perm q) :
    mix x p = mix x q := by
  induction pr with
  | nil => rfl
  | cons a _ ih => rw [mix,mix,ih]
  | swap a b l =>
    simp only [mix]
    cases atom x a <;> cases atom x b <;> cases mix x l <;> rfl
  | trans _ _ u v => exact u.trans v

theorem relax {g' h' : Nat} (cap : One n f g h) (a : g ≤ g') (b : h ≤ h') :
    One n f g' h' := by
  obtain ⟨E,D,be,bd,v⟩ := cap
  exact ⟨E,D,Nat.le_trans be b,Nat.le_trans bd a,v⟩

theorem upper (s : Family p n) (c : Admissible p n g h) :
    One n (target p) g h := by
  rcases c with ⟨le,u,hu,large⟩|⟨a,b,pr,ne,sb,sa⟩
  · let k := max 1 (n-g)
    have size := length_pos_iff.mpr (s.pos u hu)
    have lt : k ≤ u.length := by unfold k;omega
    have pr := (perm_cons_erase hu).symm
    have good : ∀ v ∈ p.erase u, v ≠ [] := fun v hv => s.pos v (mem_of_mem_erase hv)
    have ok := Aggregate.piece n (u.take k) (u.drop k) (p.erase u)
      (length_pos_iff.mp (by rw [length_take_of_le lt];unfold k;omega)) good
    rw [take_append_drop,length_take_of_le lt,length_drop] at ok
    have total := pr.flatten.length_eq
    rw [flatten_cons,length_append,s.full] at total
    apply (Ports.ext (fun x _ => perm_value x pr)).mp
    exact relax ok (by unfold k at *;omega) (by unfold k at *;omega)
  · have ok := Aggregate.whole n a b ne (fun u hu => s.pos _ (pr.subset hu))
    apply (Ports.ext (fun x _ => perm_value x pr)).mp
    exact relax ok sb (by omega)

theorem exact_one (s : Family p n) :
    One n (target p) g h ↔ Admissible p n g h :=
  ⟨lower s (AtomCorners.general s.distinct s.inside), upper s⟩

end Bundles
