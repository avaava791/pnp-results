import Ports

/- A single coordinate toggle affects exactly the block containing it.
   At the all-ones input, a second toggle tests block membership. -/
namespace AtomCorners
open List Cone HalfFamily Ports

theorem full_atom (x : Bits) (u : List Nat) :
    atom x u = true ↔ ∀ a ∈ u, x[a]?.getD false = true := by
  induction u with
  | nil => simp [atom]
  | cons a u ih => simp only [atom,Bool.and_eq_true,ih,forall_mem_cons]

theorem away_atom (x : Bits) (u : List Nat) (i : Nat) (no : i ∉ u) :
    atom (flip x i) u = atom x u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [mem_cons,not_or] at no
    rw [atom,atom,flip_other _ _ _ no.1,ih no.2]

theorem away_mix (x : Bits) (p : List (List Nat)) (i : Nat) (no : i ∉ p.flatten) :
    mix (flip x i) p = mix x p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    simp only [flatten_cons,mem_append,not_or] at no
    rw [mix,mix,away_atom _ _ _ no.1,ih no.2]

theorem single {p : List (List Nat)} {u : List Nat} {i : Nat}
    (nd : p.flatten.Nodup) (hu : u ∈ p) (hi : i ∈ u) (x : Bits) :
    mix (flip x i) p = mix x p ↔ atom (flip x i) u = atom x u := by
  induction p with
  | nil => contradiction
  | cons v p ih =>
    obtain ⟨_,tail,apart⟩ := nodup_append.mp (show (v++p.flatten).Nodup from nd)
    rcases mem_cons.mp hu with rfl | h
    · have no : i ∉ p.flatten := fun e => apart i hi i e rfl
      rw [mix,mix,away_mix _ _ _ no]
      cases mix x p <;> cases atom x u <;> cases atom (flip x i) u <;> decide
    · have no : i ∉ v := fun e => apart i e i (mem_flatten.mpr ⟨u,h,hi⟩) rfl
      rw [mix,mix,away_atom _ _ _ no,← ih tail h]
      cases atom x v <;> cases mix x p <;> cases mix (flip x i) p <;> decide

theorem break_atom {u : List Nat} {i : Nat} (hi : i ∈ u) (x : Bits)
    (lt : i < x.length) (ok : atom x u = true) : atom (flip x i) u ≠ atom x u := by
  intro he
  have a := (full_atom _ _).mp (he.trans ok) i hi
  rw [flip_get _ _ lt,(full_atom _ _).mp ok i hi] at a
  contradiction

theorem initial_any {p : List (List Nat)} {n : Nat} (inside : ∀ a ∈ p.flatten, a < n)
    {u : List Nat} (hu : u ∈ p) : atom (replicate n true) u = true := by
  rw [full_atom]
  intro a ha
  have lt := inside a (mem_flatten.mpr ⟨u,hu,ha⟩)
  simp [lt]

theorem general {p : List (List Nat)} {n : Nat} (distinct : p.flatten.Nodup)
    (inside : ∀ a ∈ p.flatten, a < n) :
    Corners p n (target p) := by
  constructor
  · intro i hi
    obtain ⟨u,hu,hui⟩ := mem_flatten.mp hi
    exact fun eq => break_atom hui _ (by simpa using inside i hi) (initial_any inside hu)
      ((single distinct hu hui _).mp eq)
  · intro u hu x hx y hy ne
    have lt : y < (replicate n true).length := by
      simpa using inside y (mem_flatten.mpr ⟨u,hu,hy⟩)
    let r := flip (replicate n true) y
    have zero : r[y]?.getD false = false := by
      dsimp [r]
      rw [flip_get _ _ lt,(full_atom _ _).mp (initial_any inside hu) y hy]
      rfl
    have bad : ∀ a : Bits, a[y]?.getD false = false → atom a u = false := by
      intro a e
      cases hh : atom a u with
      | false => rfl
      | true =>
        have w := (full_atom _ _).mp hh y hy
        rw [e] at w
        contradiction
    apply (single distinct hu hx r).mpr
    rw [bad r zero,bad (flip r x) (by rw [flip_other _ _ _ ne,zero])]
  · intro u hu x hx z _ no
    have lt : x < (flip (replicate n true) z).length := by
      simpa [flip_length] using inside x (mem_flatten.mpr ⟨u,hu,hx⟩)
    have ok := (away_atom (replicate n true) u z no).trans (initial_any inside hu)
    exact fun eq => break_atom hx _ lt ok ((single distinct hu hx _).mp eq)

theorem initial {p : List (List Nat)} {n d : Nat} (h : Shape p n d)
    {u : List Nat} (hu : u ∈ p) : atom (replicate n true) u = true :=
  initial_any h.inside hu

theorem pattern {p : List (List Nat)} {n d : Nat} (h : Shape p n d) :
    Corners p n (target p) := general h.distinct h.inside

end AtomCorners
