import CutLower
import Compile

namespace Cut
open List HalfFamily Cone
variable {V : Type}

theorem xor_append (x : Bits) (s t : List Nat) :
    xorOn x (s++t) = (xorOn x s ^^ xorOn x t) := by
  induction s with
  | nil => simp [xorOn]
  | cons i s ih =>
    rw [cons_append,xorOn,xorOn,ih]
    cases x[i]?.getD false <;> cases xorOn x s <;> cases xorOn x t <;> rfl

theorem xor_perm (x : Bits) {s t : List Nat} (pr : s.Perm t) :
    xorOn x s = xorOn x t := by
  induction pr with
  | nil => rfl
  | cons i _ ih => rw [xorOn,xorOn,ih]
  | swap a b t =>
    simp only [xorOn]
    cases x[a]?.getD false <;> cases x[b]?.getD false <;> cases xorOn x t <;> rfl
  | trans _ _ h g => exact h.trans g

theorem unique_group {ps : List (List V)} (h : ps.flatten.Nodup)
    {g : List V} (hg : g ∈ ps) : g.Nodup ∧
      ∀ r ∈ ps, ∀ i ∈ g, i ∈ r → r = g := by
  induction ps with
  | nil => contradiction
  | cons y ys ih =>
    rw [flatten_cons,nodup_append] at h
    obtain ⟨hy,rest,cross⟩ := h
    rcases mem_cons.mp hg with eq|inside
    · subst g
      refine ⟨hy,?_⟩
      intro r hr i hi hj
      rcases mem_cons.mp hr with e|inc
      · exact e
      exact False.elim (cross i hi i (mem_flatten.mpr ⟨_,inc,hj⟩) rfl)
    · obtain ⟨nd,un⟩ := ih rest inside
      refine ⟨nd,?_⟩
      intro r hr i hi hj
      rcases mem_cons.mp hr with e|inc
      · subst r
        exact False.elim (cross i hj i (mem_flatten.mpr ⟨_,inside,hi⟩) rfl)
      exact un r inc i hi hj

def choose (own : V → List Nat) (t : V → Nat) (i : V) :=
  (own i).take (t i)

def pieces (own : V → List Nat) (t : V → Nat) (g : List V) :=
  g.flatMap (choose own t)

def direct [DecidableEq V] (own : V → List Nat) (t : V → Nat) (g : List V) (i : V) :=
  (own i).drop (t i) ++ pieces own t (g.erase i)

theorem chosen_count {own : V → List Nat} {t : V → Nat} {i : V}
    (fit : t i ≤ (own i).length) : (choose own t i).length = t i :=
  length_take_of_le fit

theorem pieces_size {own : V → List Nat} {t : V → Nat} {g : List V}
    (fit : ∀ i ∈ g, t i ≤ (own i).length) :
    (pieces own t g).length = (g.map t).sum := by
  rw [pieces,length_flatMap]
  exact congrArg List.sum (map_congr_left (fun i hi => chosen_count (fit i hi)))

theorem direct_value [DecidableEq V] {own : V → List Nat} {t : V → Nat}
    {g : List V} {i : V} (hi : i ∈ g) (x : Bits) :
    (xorOn x (direct own t g i) ^^ xorOn x (pieces own t g)) = xorOn x (own i) := by
  have pr : (pieces own t g).Perm (choose own t i ++ pieces own t (g.erase i)) :=
    (perm_cons_erase hi).flatMap_right _
  have join : xorOn x (own i) = (xorOn x (choose own t i) ^^ xorOn x ((own i).drop (t i))) :=
    (xor_append x (choose own t i) _).symm.trans (congrArg (xorOn x) (take_append_drop _ _)) |>.symm
  rw [direct,xor_append,xor_perm x pr,xor_append,join]
  cases xorOn x (choose own t i) <;> cases xorOn x (drop (t i) (own i)) <;>
    cases xorOn x (pieces own t (g.erase i)) <;> rfl

theorem direct_size [DecidableEq V] {own : V → List Nat} {t : V → Nat}
    {g : List V} {i : V} (hi : i ∈ g) (fit : ∀ j ∈ g, t j ≤ (own j).length) :
    (direct own t g i).length + 2*t i = (own i).length + (g.map t).sum := by
  have pr : (pieces own t g).Perm (choose own t i ++ pieces own t (g.erase i)) :=
    (perm_cons_erase hi).flatMap_right _
  have a := pr.length_eq
  rw [pieces_size fit,length_append,chosen_count (fit i hi)] at a
  have b := fit i hi
  rw [direct,length_append,length_drop]
  omega

theorem direct_omits [DecidableEq V] {own : V → List Nat} {t : V → Nat}
    {n : Nat} {ids g : List V} {i : V} (blk : Blocks ids own n) (nd : g.Nodup)
    (sub : g ⊆ ids) (hi : i ∈ g) {a : Nat} (ha : a ∈ choose own t i) :
    a ∉ direct own t g i := by
  have p : (choose own t i ++ (own i).drop (t i)).Nodup := by
    rw [choose,take_append_drop]
    exact blk.distinct _ (sub hi)
  intro h
  rcases mem_append.mp h with h|h
  · exact (nodup_append.mp p).2.2 a ha a h rfl
  obtain ⟨j,hj,h⟩ := mem_flatMap.mp h
  have q := sub (mem_of_mem_erase hj)
  have ne : i ≠ j := by intro e; subst j; exact nd.not_mem_erase hj
  exact blk.apart i (sub hi) j q ne a ((take_sublist (t j) (own j)).subset h)
    ((take_sublist (t i) (own i)).subset ha)

end Cut
