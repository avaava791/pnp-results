import Mathlib

/-!
# The Z₂ lift lemma for subword reachability (combinatorial core)

Paper statement and the logspace argument: `../manuscript.md`.  This file checks the
*correctness* part:

* `Lift.directed_iff_useful_undirected`: in any directed graph with `ZMod 2` edge labels,
  if `u` reaches `v`, then a directed `u → v` walk with label `b` exists iff an
  undirected walk from `u` to `v` with label `b` exists inside the *useful* edges
  (edges `p → q` with `u ⇝ p` and `q ⇝ v`).
* `Lift.subword_lift_iff`: subword reachability (defined with `List.Sublist`) for a word of
  lifted permutations of `Ω × ZMod 2` is exactly the right-hand side above, on the
  layered graph of the base word.
* `Lift.lamplighter_base_iff`: for translations of `ZMod k` (the base of the imprimitive
  action of `Z₂ ≀ Z_k`), base reachability is subset sum.

The complexity claims (Reingold's undirected reachability in L, Kane's unary subset sum in
L, composition of logspace computations) are not formalized here.
-/

namespace Lift

/-! ## Labelled walks in a directed graph -/

section Graph

variable {V : Type*} (E : V → V → ZMod 2 → Prop)

/-- Directed walks with the sum of their labels. -/
inductive DWalk : V → V → ZMod 2 → Prop
  | refl (u : V) : DWalk u u 0
  | tail {u p q : V} {a b : ZMod 2} : DWalk u p a → E p q b → DWalk u q (a + b)

/-- Directed reachability, labels forgotten. -/
def Reach (u v : V) : Prop := ∃ a, DWalk E u v a

/-- An edge `p → q` lies on some directed `u → v` walk. -/
def Useful (u v p q : V) (a : ZMod 2) : Prop := E p q a ∧ Reach E u p ∧ Reach E q v

/-- Undirected walks from `u` using only useful edges (in either direction). -/
inductive UWalk (u v : V) : V → ZMod 2 → Prop
  | refl : UWalk u v u 0
  | fwd {p q : V} {a b : ZMod 2} : UWalk u v p a → Useful E u v p q b → UWalk u v q (a + b)
  | bwd {p q : V} {a b : ZMod 2} : UWalk u v q a → Useful E u v p q b → UWalk u v p (a + b)

variable {E}

theorem DWalk.trans {u p q : V} {a b : ZMod 2} (h₁ : DWalk E u p a) (h₂ : DWalk E p q b) :
    DWalk E u q (a + b) := by
  induction h₂ with
  | refl => simpa using h₁
  | tail _ he ih => simpa [add_assoc] using DWalk.tail ih he

theorem DWalk.single {p q : V} {b : ZMod 2} (he : E p q b) : DWalk E p q b := by
  simpa using DWalk.tail (DWalk.refl p) he

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_two_values (b a₁ a₂ : ZMod 2) (h : a₁ ≠ a₂) : b = a₁ ∨ b = a₂ := by
  revert b a₁ a₂; decide

/-- Every directed walk from `u` to a vertex that still reaches `v` uses only useful edges. -/
theorem uwalk_of_dwalk {u v p : V} {a : ZMod 2} (h : DWalk E u p a) (hp : Reach E p v) :
    UWalk E u v p a := by
  induction h with
  | refl => exact UWalk.refl
  | @tail p' q a' b hw he ih =>
    obtain ⟨r, hr⟩ := hp
    have hp' : Reach E p' v := ⟨b + r, DWalk.trans (DWalk.single he) hr⟩
    exact UWalk.fwd (ih hp') ⟨he, ⟨a', hw⟩, ⟨r, hr⟩⟩

/-- **The Z₂ lift lemma (combinatorial core).** -/
theorem directed_iff_useful_undirected {u v : V} (hreach : Reach E u v) (b : ZMod 2) :
    DWalk E u v b ↔ UWalk E u v v b := by
  constructor
  · intro h
    exact uwalk_of_dwalk h ⟨0, DWalk.refl v⟩
  · intro hu
    obtain ⟨a₀, h₀⟩ := hreach
    by_cases huniq : ∀ a a', DWalk E u v a → DWalk E u v a' → a = a'
    · -- all directed `u → v` walks have the same label: potentials are well defined
      have upot : ∀ {p : V} {x x' : ZMod 2}, Reach E p v → DWalk E u p x → DWalk E u p x' →
          x = x' := by
        intro p x x' ⟨r, hr⟩ hx hx'
        have := huniq _ _ (hx.trans hr) (hx'.trans hr)
        simpa using this
      have key : ∀ {p : V} {c : ZMod 2}, UWalk E u v p c → ∀ x, DWalk E u p x → c = x := by
        intro p c hc
        induction hc with
        | refl =>
          intro x hx
          exact upot ⟨a₀, h₀⟩ (DWalk.refl u) hx
        | @fwd p q a b' _ hus ih =>
          obtain ⟨he, ⟨x₀, hx₀⟩, hq⟩ := hus
          intro x hx
          rw [ih x₀ hx₀]
          exact upot hq (DWalk.tail hx₀ he) hx
        | @bwd p q a b' _ hus ih =>
          obtain ⟨he, _, hq⟩ := hus
          intro x hx
          have h1 : a = x + b' := ih _ (DWalk.tail hx he)
          rw [h1, add_assoc, zmod2_add_self, add_zero]
      have := key hu a₀ h₀
      subst this
      exact h₀
    · -- two directed walks with different labels: both labels occur
      push Not at huniq
      obtain ⟨a₁, a₂, h₁, h₂, hne⟩ := huniq
      rcases zmod2_two_values b a₁ a₂ hne with rfl | rfl
      · exact h₁
      · exact h₂

end Graph

/-! ## Subword reachability -/

section Subword

variable {α : Type*}

/-- Subword reachability: some subword of `w`, applied left to right, maps `s` to `t`. -/
def SR (w : List (Equiv.Perm α)) (s t : α) : Prop :=
  ∃ l : List (Equiv.Perm α), l.Sublist w ∧ l.foldl (fun x g => g x) s = t

theorem SR_nil {s t : α} : SR [] s t ↔ s = t := by
  simp [SR]

theorem SR_cons {g : Equiv.Perm α} {w : List (Equiv.Perm α)} {s t : α} :
    SR (g :: w) s t ↔ SR w s t ∨ SR w (g s) t := by
  constructor
  · rintro ⟨l, hl, hlt⟩
    rcases List.sublist_cons_iff.mp hl with hl | ⟨r, rfl, hr⟩
    · exact Or.inl ⟨l, hl, hlt⟩
    · exact Or.inr ⟨r, hr, by simpa using hlt⟩
  · rintro (⟨l, hl, hlt⟩ | ⟨l, hl, hlt⟩)
    · exact ⟨l, hl.cons g, hlt⟩
    · exact ⟨g :: l, hl.cons_cons g, by simpa using hlt⟩

/-- Sanity checks on the definition (guarding against a trivially true or false `SR`). -/
example : SR [Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] 0 2 :=
  ⟨_, List.Sublist.refl _, by decide⟩

example : ¬ SR [Equiv.swap (0 : Fin 3) 1] 0 2 := by
  simp only [SR_cons, SR_nil]; decide

/-- A letter of the base word: a permutation of `Ω` and the bit flips `c`. -/
abbrev Letter (Ω : Type*) := Equiv.Perm Ω × (Ω → ZMod 2)

variable {Ω : Type*}

/-- The lifted permutation `(y, b) ↦ (g y, b + c y)` of `Ω × ZMod 2`. -/
def liftPerm (x : Letter Ω) : Equiv.Perm (Ω × ZMod 2) where
  toFun p := (x.1 p.1, p.2 + x.2 p.1)
  invFun p := (x.1.symm p.1, p.2 - x.2 (x.1.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- Layered graph of the base word: a vertex is (remaining suffix, point). -/
def layer : (List (Letter Ω) × Ω) → (List (Letter Ω) × Ω) → ZMod 2 → Prop
  | (x :: w, y), (w', z), a => w' = w ∧ ((z = y ∧ a = 0) ∨ (z = x.1 y ∧ a = x.2 y))
  | ([], _), _, _ => False

/-- Labelled subword runs of the base word. -/
inductive Steps : List (Letter Ω) → Ω → Ω → ZMod 2 → Prop
  | nil (y : Ω) : Steps [] y y 0
  | skip {x : Letter Ω} {w y z a} : Steps w y z a → Steps (x :: w) y z a
  | use {x : Letter Ω} {w y z a} : Steps w (x.1 y) z a → Steps (x :: w) y z (x.2 y + a)

theorem SR_lift_iff_steps (w : List (Letter Ω)) (y₀ y₁ : Ω) (b₀ b₁ : ZMod 2) :
    SR (w.map liftPerm) (y₀, b₀) (y₁, b₁) ↔ ∃ a, Steps w y₀ y₁ a ∧ b₀ + a = b₁ := by
  induction w generalizing y₀ b₀ with
  | nil =>
    simp only [List.map_nil, SR_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨0, Steps.nil _, by simp⟩
    · rintro ⟨a, h, rfl⟩
      cases h; simp
  | cons x w ih =>
    rw [List.map_cons, SR_cons]
    constructor
    · rintro (h | h)
      · obtain ⟨a, ha, hb⟩ := (ih y₀ b₀).mp h
        exact ⟨a, Steps.skip ha, hb⟩
      · have h' : SR (w.map liftPerm) (x.1 y₀, b₀ + x.2 y₀) (y₁, b₁) := by
          simpa [liftPerm] using h
        obtain ⟨a, ha, hb⟩ := (ih _ _).mp h'
        exact ⟨x.2 y₀ + a, Steps.use ha, by rw [← hb]; ring⟩
    · rintro ⟨a, ha, hb⟩
      cases ha with
      | skip ha => exact Or.inl ((ih y₀ b₀).mpr ⟨a, ha, hb⟩)
      | @use _ _ _ _ a' ha =>
        right
        have : SR (w.map liftPerm) (x.1 y₀, b₀ + x.2 y₀) (y₁, b₁) :=
          (ih _ _).mpr ⟨a', ha, by rw [← hb]; ring⟩
        simpa [liftPerm] using this

theorem steps_iff_dwalk (w : List (Letter Ω)) (y z : Ω) (a : ZMod 2) :
    Steps w y z a ↔ DWalk layer (w, y) ([], z) a := by
  constructor
  · intro h
    induction h with
    | nil y => exact DWalk.refl _
    | @skip x w y z a _ ih =>
      have he : layer (x :: w, y) (w, y) 0 := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      simpa using (DWalk.single he).trans ih
    | @use x w y z a _ ih =>
      have he : layer (x :: w, y) (w, x.1 y) (x.2 y) := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      exact (DWalk.single he).trans ih
  · intro h
    -- generalize: a walk to `(s, z)` extends by any run of the suffix `s`
    have key : ∀ {p q : List (Letter Ω) × Ω} {a : ZMod 2}, DWalk layer p q a →
        ∀ z' c, Steps q.1 q.2 z' c → Steps p.1 p.2 z' (a + c) := by
      intro p q a hw
      induction hw with
      | refl => intro z' c hs; simpa using hs
      | @tail p₁ q₁ a₁ b₁ _ he ih =>
        intro z' c hs
        obtain ⟨s₁, x₁⟩ := p₁
        obtain ⟨s₂, x₂⟩ := q₁
        cases s₁ with
        | nil => exact he.elim
        | cons g s =>
          obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := he
          · simpa using ih z' c (Steps.skip hs)
          · simpa [add_assoc] using ih z' _ (Steps.use (x := g) hs)
    simpa using key h z 0 (Steps.nil z)

/-- **Subword reachability in the Z₂ lift**: when the base point `y₀` reaches `y₁` in the base
word, the lifted question is undirected reachability with label `b₀ + b₁` inside the useful
edges of the base layered graph. Usefulness only asks base reachability questions. -/
theorem subword_lift_iff (w : List (Letter Ω)) (y₀ y₁ : Ω) (b₀ b₁ : ZMod 2)
    (hbase : Reach layer (w, y₀) ([], y₁)) :
    SR (w.map liftPerm) (y₀, b₀) (y₁, b₁) ↔
      UWalk layer (w, y₀) ([], y₁) ([], y₁) (b₀ + b₁) := by
  rw [SR_lift_iff_steps, ← directed_iff_useful_undirected hbase]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : b₀ + (b₀ + a) = a := by rw [← add_assoc, zmod2_add_self, zero_add]
    rw [this]; exact (steps_iff_dwalk _ _ _ _).mp ha
  · intro h
    exact ⟨b₀ + b₁, (steps_iff_dwalk _ _ _ _).mpr h, by
      rw [← add_assoc, zmod2_add_self, zero_add]⟩

/-- Without base reachability the lifted question is trivially negative. -/
theorem subword_lift_base {w : List (Letter Ω)} {y₀ y₁ : Ω} {b₀ b₁ : ZMod 2}
    (h : SR (w.map liftPerm) (y₀, b₀) (y₁, b₁)) : Reach layer (w, y₀) ([], y₁) := by
  obtain ⟨a, ha, _⟩ := (SR_lift_iff_steps w y₀ y₁ b₀ b₁).mp h
  exact ⟨a, (steps_iff_dwalk _ _ _ _).mp ha⟩

end Subword

/-! ## The base of the imprimitive lamplighter action is subset sum -/

section Lamplighter

variable {k : ℕ}

/-- A letter of `Z₂ ≀ Z_k` acting on `Z_k × Z₂`: translation by `δ` and lamp flips `c`. -/
def lampLetter (δ : ZMod k) (c : ZMod k → ZMod 2) : Letter (ZMod k) := (Equiv.addRight δ, c)

theorem lamplighter_steps_iff (w : List (ZMod k × (ZMod k → ZMod 2))) (y z : ZMod k) :
    (∃ a, Steps (w.map fun x => lampLetter x.1 x.2) y z a) ↔
      ∃ l : List (ZMod k), l.Sublist (w.map Prod.fst) ∧ y + l.sum = z := by
  induction w generalizing y with
  | nil =>
    constructor
    · rintro ⟨a, h⟩; cases h; exact ⟨[], List.Sublist.slnil, by simp⟩
    · rintro ⟨l, hl, rfl⟩
      rw [List.map_nil, List.sublist_nil.mp hl]
      exact ⟨0, by simpa using Steps.nil y⟩
  | cons x w ih =>
    simp only [List.map_cons]
    constructor
    · rintro ⟨a, h⟩
      cases h with
      | skip h =>
        obtain ⟨l, hl, hz⟩ := (ih y).mp ⟨a, h⟩
        exact ⟨l, hl.cons _, hz⟩
      | use h =>
        obtain ⟨l, hl, hz⟩ := (ih _).mp ⟨_, h⟩
        refine ⟨x.1 :: l, hl.cons_cons _, ?_⟩
        rw [← hz]; simp [lampLetter, add_assoc]
    · rintro ⟨l, hl, hz⟩
      rcases List.sublist_cons_iff.mp hl with hl | ⟨r, rfl, hr⟩
      · obtain ⟨a, h⟩ := (ih y).mpr ⟨l, hl, hz⟩
        exact ⟨a, Steps.skip h⟩
      · obtain ⟨a, h⟩ := (ih (y + x.1)).mpr ⟨r, hr, by rw [← hz]; simp [add_assoc]⟩
        exact ⟨_, Steps.use (x := lampLetter x.1 x.2) (by simpa [lampLetter] using h)⟩

/-- **Lamplighter corollary (combinatorial part)**: base reachability of the imprimitive
action of `Z₂ ≀ Z_k` is subset sum modulo `k` over the translation amounts. -/
theorem lamplighter_base_iff (w : List (ZMod k × (ZMod k → ZMod 2))) (y₀ y₁ : ZMod k) :
    Reach layer (w.map fun x => lampLetter x.1 x.2, y₀) ([], y₁) ↔
      ∃ l : List (ZMod k), l.Sublist (w.map Prod.fst) ∧ y₀ + l.sum = y₁ := by
  rw [← lamplighter_steps_iff]
  constructor
  · rintro ⟨a, h⟩; exact ⟨a, (steps_iff_dwalk _ _ _ _).mpr h⟩
  · rintro ⟨a, h⟩; exact ⟨a, (steps_iff_dwalk _ _ _ _).mp h⟩

end Lamplighter

end Lift

/-! ## The oracle queries are interval subword reachability on the base -/

namespace Lift

section Interval

variable {Ω : Type*}

/-- A layered walk between `(s₁, x)` and `(s₂, z)` is exactly a labelled run of the segment
`m` with `s₁ = m ++ s₂`. So usefulness (`Useful layer`) only asks base subword-reachability
questions on intervals of the word. -/
theorem dwalk_layer_iff {s₁ s₂ : List (Letter Ω)} {x z : Ω} {a : ZMod 2} :
    DWalk layer (s₁, x) (s₂, z) a ↔ ∃ m, s₁ = m ++ s₂ ∧ Steps m x z a := by
  constructor
  · intro h
    have key : ∀ {p q : List (Letter Ω) × Ω} {a : ZMod 2}, DWalk layer p q a →
        ∃ m, p.1 = m ++ q.1 ∧ Steps m p.2 q.2 a := by
      intro p q a hw
      induction hw with
      | refl => exact ⟨[], by simp, Steps.nil _⟩
      | @tail p₁ q₁ a₁ b₁ _ he ih =>
        obtain ⟨m, hm, hs⟩ := ih
        obtain ⟨s, y⟩ := p₁
        obtain ⟨s', z'⟩ := q₁
        cases s with
        | nil => exact he.elim
        | cons g s =>
          obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := he
          · -- append a skipped letter `g` to the segment
            refine ⟨m ++ [g], by simpa using hm, ?_⟩
            have app : ∀ {m : List (Letter Ω)} {x y : Ω} {c : ZMod 2}, Steps m x y c →
                Steps (m ++ [g]) x y c := by
              intro m x y c hs
              induction hs with
              | nil y => exact Steps.skip (Steps.nil y)
              | skip _ ih => exact Steps.skip ih
              | use _ ih => exact Steps.use ih
            simpa using app hs
          · refine ⟨m ++ [g], by simpa using hm, ?_⟩
            have app : ∀ {m : List (Letter Ω)} {x y : Ω} {c : ZMod 2}, Steps m x y c →
                Steps (m ++ [g]) x (g.1 y) (c + g.2 y) := by
              intro m x y c hs
              induction hs with
              | nil y => simpa using Steps.use (x := g) (Steps.nil (g.1 y))
              | skip _ ih => exact Steps.skip ih
              | use _ ih => simpa [add_assoc] using Steps.use ih
            exact app hs
    simpa using key h
  · rintro ⟨m, rfl, hs⟩
    induction hs with
    | nil y => exact DWalk.refl _
    | @skip g m y z a _ ih =>
      have he : layer (g :: (m ++ s₂), y) (m ++ s₂, y) 0 := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      simpa using (DWalk.single he).trans ih
    | @use g m y z a _ ih =>
      have he : layer (g :: (m ++ s₂), y) (m ++ s₂, g.1 y) (g.2 y) := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      exact (DWalk.single he).trans ih

/-- Forgetting labels, runs of a factor are exactly subword reachability for the base word. -/
theorem steps_base_iff (m : List (Letter Ω)) (x z : Ω) :
    (∃ a, Steps m x z a) ↔ SR (m.map Prod.fst) x z := by
  induction m generalizing x with
  | nil =>
    simp only [List.map_nil, SR_nil]
    constructor
    · rintro ⟨a, h⟩; cases h; rfl
    · rintro rfl; exact ⟨0, Steps.nil _⟩
  | cons g m ih =>
    rw [List.map_cons, SR_cons, ← ih x, ← ih (g.1 x)]
    constructor
    · rintro ⟨a, h⟩
      cases h with
      | skip h => exact Or.inl ⟨_, h⟩
      | use h => exact Or.inr ⟨_, h⟩
    · rintro (⟨a, h⟩ | ⟨a, h⟩)
      · exact ⟨a, Steps.skip h⟩
      · exact ⟨_, Steps.use h⟩

/-- **The oracle questions are interval subword reachability.** Reachability between two
vertices of the layered graph is subword reachability of the base word on the factor between
them. -/
theorem reach_layer_iff {s₁ s₂ : List (Letter Ω)} {x z : Ω} :
    Reach layer (s₁, x) (s₂, z) ↔ ∃ m, s₁ = m ++ s₂ ∧ SR (m.map Prod.fst) x z := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨m, hm, hs⟩ := dwalk_layer_iff.mp h
    exact ⟨m, hm, (steps_base_iff m x z).mp ⟨a, hs⟩⟩
  · rintro ⟨m, hm, hs⟩
    obtain ⟨a, ha⟩ := (steps_base_iff m x z).mpr hs
    exact ⟨a, dwalk_layer_iff.mpr ⟨m, hm, ha⟩⟩

end Interval

/-! ## Lamplighter: the whole decision procedure -/

section LamplighterFull

variable {k : ℕ}

/-- **Lamplighter (imprimitive action of `Z₂ ≀ Z_k` on `Z_k × Z₂`)**: subword reachability is
"subset sum of the translations" together with labelled undirected reachability inside the
useful edges, whose usefulness is again subset sum on intervals (`dwalk_layer_iff`,
`lamplighter_base_iff`). -/
theorem lamplighter_iff (w : List (ZMod k × (ZMod k → ZMod 2))) (y₀ y₁ : ZMod k)
    (b₀ b₁ : ZMod 2) :
    SR ((w.map fun x => lampLetter x.1 x.2).map liftPerm) (y₀, b₀) (y₁, b₁) ↔
      (∃ l : List (ZMod k), l.Sublist (w.map Prod.fst) ∧ y₀ + l.sum = y₁) ∧
      UWalk layer (w.map fun x => lampLetter x.1 x.2, y₀) ([], y₁) ([], y₁) (b₀ + b₁) := by
  constructor
  · intro h
    have hb := subword_lift_base h
    exact ⟨(lamplighter_base_iff w y₀ y₁).mp hb, (subword_lift_iff _ _ _ _ _ hb).mp h⟩
  · rintro ⟨hs, hu⟩
    have hb := (lamplighter_base_iff w y₀ y₁).mpr hs
    exact (subword_lift_iff _ _ _ _ _ hb).mpr hu

end LamplighterFull

end Lift
