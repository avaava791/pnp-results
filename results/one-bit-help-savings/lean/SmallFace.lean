import SupportSplit

/- A three-dimensional face with odd parity on each of its six
   two-dimensional faces. All other coordinates are held fixed. -/
namespace SmallFace
open HalfFamily Cone Rows
variable {n i j k : Nat} {f g : Bits → Bool} {x : Bits}

def Edge (f : Bits → Bool) (x : Bits) (i j : Nat) :=
  (f x ^^ f (flip x i)) ≠ (f (flip x j) ^^ f (flip (flip x j) i))

def Face (n : Nat) (f : Bits → Bool) (i j k : Nat) :=
  ∃ x ∈ cube n, Edge f x i j ∧ Edge f (flip x k) i j ∧
    Edge f x i k ∧ Edge f (flip x j) i k ∧
    Edge f x j k ∧ Edge f (flip x i) j k

def Mixed (n : Nat) (f : Bits → Bool) (i j : Nat) := ∀ x ∈ cube n, Edge f x i j

def Triangle (n : Nat) (f : Bits → Bool) (s : List Nat) :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, Mixed n f i j ∧ Mixed n f i k ∧ Mixed n f j k

theorem commute (x : Bits) (i j : Nat) : flip (flip x j) i = flip (flip x i) j := by
  by_cases e : i = j
  · rw [e]
  unfold Cone.flip
  rw [List.getElem?_set_ne (Ne.symm e),List.getElem?_set_ne e]
  exact List.set_comm _ _ (Ne.symm e)

theorem edge_symm (h : Edge f x i j) : Edge f x j i := by
  unfold Edge at *
  rw [commute x i j] at h
  revert h
  generalize f x = a
  generalize f (flip x i) = b
  generalize f (flip x j) = c
  generalize f (flip (flip x i) j) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem reverse (h : Face n f i j k) : Face n f i k j := by
  obtain ⟨x,hx,a,b,c,d,e,w⟩ := h
  exact ⟨x,hx,c,d,a,b,edge_symm e,edge_symm w⟩

theorem rotate (h : Face n f i j k) : Face n f j k i := by
  obtain ⟨x,hx,a,b,c,d,e,w⟩ := h
  exact ⟨x,hx,e,w,edge_symm a,edge_symm b,edge_symm c,edge_symm d⟩

theorem edge_congr (eq : ∀ y ∈ cube n, f y = g y) (hx : x ∈ cube n)
    (e : Edge f x i j) : Edge g x i j := by
  unfold Edge at *
  rw [eq _ hx,eq _ (flip_mem hx i),eq _ (flip_mem hx j),
    eq _ (flip_mem (flip_mem hx j) i)] at e
  exact e

theorem face_congr (eq : ∀ y ∈ cube n, f y = g y) (h : Face n f i j k) :
    Face n g i j k := by
  obtain ⟨x,hx,a,b,c,d,e,w⟩ := h
  exact ⟨x,hx,edge_congr eq hx a,edge_congr eq (flip_mem hx k) b,
    edge_congr eq hx c,edge_congr eq (flip_mem hx j) d,
    edge_congr eq hx e,edge_congr eq (flip_mem hx i) w⟩

theorem from_mixed (a : Mixed n f i j) (b : Mixed n f i k) (c : Mixed n f j k) :
    Face n f i j k := by
  have hx : List.replicate n false ∈ cube n := (cube_mem _ _).mpr (List.length_replicate ..)
  exact ⟨_,hx,a _ hx,a _ (flip_mem hx k),b _ hx,b _ (flip_mem hx j),c _ hx,c _ (flip_mem hx i)⟩

end SmallFace
