import DeltaTriPrune
import DeltaTriJoin

/- Preserve the lower bound on copies and track the indispensable
   marked wires after fixing a visible pair. No assumption that a
   structurally marked signal still depends on a hidden input is used. -/
namespace DeltaTriTight
open List DeltaBase DeltaTriPrune
abbrev Vec := Nat → Bool
abbrev Point := Vec × Bool × Bool
abbrev Wire := Point → Bool
abbrev Tag := Sum Nat Wire
abbrev raw (i : Nat) : Wire := fun x => x.1 i
abbrev h : Wire := fun x => x.2.1
abbrev k : Wire := fun x => x.2.2

def read : Tag → Wire
  | .inl i => raw i
  | .inr w => w

def input (N : Nat) : List Tag := .inr h :: .inr k :: (range N).map Sum.inl
def start (N : Nat) : List Wire := h :: k :: (range N).map raw
theorem read_input (N : Nat) : (input N).map read = start N := by
  simp only [input,start,map_cons,map_map];rfl

abbrev readOn (r : Point → Point) (t : Tag) : Wire := read t ∘ r
abbrev Can (r : Point → Point) (f : Wire) (b : Nat) (ts : List Tag) :=
  Recipe (f ∘ r) b (ts.map (readOn r))

structure Tight (r : Point → Point) (f : Wire) (b : Nat) (ts : List Tag) : Prop where
  floor : ∀ c, c < b → ¬ Can r f c ts
  need : ∀ u rest, ts.Perm (.inr u :: rest) → ¬ Can r f b rest

variable {r : Point → Point} {f u v : Wire} {b : Nat} {ts ys : List Tag} {t : Tag}

theorem Tight.perm (a : Tight r f b ts) (p : ts.Perm ys) : Tight r f b ys :=
  ⟨fun c l q => a.floor c l (.perm (p.map _) q),fun u xs q => a.need u xs (p.trans q)⟩

theorem Tight.merge (a : Tight r f b (.inr u :: t :: ts)) (g : Op) :
    Tight r f b (.inr (join g u (read t)) :: ts) := by
  constructor
  · intro c lt run
    exact a.floor c lt (.merge (g:=g) run)
  intro w xs p run
  classical
  by_cases e : join g u (read t) = w
  · subst w
    have swap := p.cons_inv
    exact a.need u (t::ts) (.refl _) (extra (.perm (swap.map _) run) _)
  have mem : Sum.inr w ∈ ts :=
    (mem_cons.mp (p.mem_iff.mpr mem_cons_self)).resolve_left
      (by intro z; exact e (Sum.inr.inj z.symm))
  obtain ⟨zs,s⟩ : ∃ zs, ts.Perm (.inr w :: zs) := by
    obtain ⟨l,q,eq⟩ := append_of_mem mem
    rw [eq]; exact ⟨_,perm_middle⟩
  have eq : xs.Perm (.inr (join g u (read t)) :: zs) :=
    (p.symm.trans ((s.cons _).trans (.swap _ _ _))).cons_inv
  apply a.need w (.inr u::t::zs)
  · exact ((s.cons _).cons _).trans (((Perm.swap _ _ _).cons _).trans (.swap _ _ _))
  · exact .merge (g:=g) (.perm (eq.symm.map (readOn r)) run)

theorem Tight.copy (a : Tight r f (b+1) (.inr u :: ts)) :
    Tight r f b (.inr u :: .inr u :: ts) := by
  constructor
  · intro c lt run
    exact a.floor (c+1) (by omega) (.duplicate run)
  intro w xs p run
  classical
  by_cases e : u = w
  · subst w
    exact a.floor b (by omega) (.perm (p.cons_inv.map _) run)
  have mem : Sum.inr w ∈ ts := by
    have m := p.mem_iff.mpr mem_cons_self
    simpa [Ne.symm e] using m
  obtain ⟨zs,s⟩ : ∃ zs, ts.Perm (.inr w :: zs) := by
    obtain ⟨l,q,eq⟩ := append_of_mem mem
    rw [eq]; exact ⟨_,perm_middle⟩
  have eq : xs.Perm (.inr u :: .inr u :: zs) := by
    apply Perm.cons_inv (a:=Sum.inr w)
    exact p.symm.trans (((s.cons _).cons _).trans (((Perm.swap _ _ _).cons _).trans (.swap _ _ _)))
  exact a.need w (.inr u :: zs) ((s.cons _).trans (.swap _ _ _))
    (.duplicate (.perm (eq.symm.map (readOn r)) run))

theorem Tight.no_copy {i : Nat} (a : Tight r f (b+1) (.inl i :: ts))
    (var : Varies (f ∘ r)) (pin : ∃ t, raw i ∘ r = fun _ => t)
    (run : Recipe f b (raw i :: raw i :: ts.map read)) : False := by
  obtain ⟨t,e⟩ := pin
  have z := pull run r
  simp only [map_cons,map_map] at z
  rw [e] at z
  apply a.floor b (by omega)
  change Recipe _ _ ((raw i ∘ r)::ts.map (readOn r))
  rw [e]
  exact drop_const var t z

theorem Tight.no_control {i : Nat} {g : Op}
    (a : Tight r f b (.inr u :: .inl i :: ts))
    (var : Varies (f ∘ r)) {t : Bool} (pin : raw i ∘ r = fun _ => t)
    (ctrl : ∀ x, g x t = g false t)
    (run : Recipe f b (join g u (raw i) :: ts.map read)) : False := by
  have e : join g u (raw i) ∘ r = fun _ => g false t := by
    funext x
    change g _ ((raw i ∘ r) x) = _
    rw [pin]; exact ctrl _
  have z := pull run r
  simp only [map_cons,map_map] at z
  rw [e] at z
  exact a.need u (.inl i :: ts) (.refl _) (extra (drop_const var _ z) _)

end DeltaTriTight
