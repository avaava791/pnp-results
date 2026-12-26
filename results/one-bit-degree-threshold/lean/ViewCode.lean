import Padding
import Guards

/- Exact message count for fixed private observations. The color of a
   joint input is a public word. Only actual inputs and actual words
   constrain the decoder. The output type V may itself be a subtype. -/
namespace ViewCode
open List HalfFamily Cone Cut
variable {X V A : Type}

def Clash (obs : V → X → A) (f : V → X → Bool) (x y : X) :=
  ∃ i, obs i x = obs i y ∧ f i x ≠ f i y

def Proper (xs : List X) (obs : V → X → A) (f : V → X → Bool) (c : X → Nat) :=
  ∀ x ∈ xs, ∀ y ∈ xs, Clash obs f x y → c x ≠ c y

def Decodes (xs : List X) (obs : V → X → A) (f : V → X → Bool) (c : X → Nat) :=
  ∃ D : V → A → Nat → Bool, ∀ x ∈ xs, ∀ i, D i (obs i x) (c x) = f i x

def Fits (xs : List X) (c : X → Nat) (k : Nat) :=
  ∀ x ∈ xs, c x < k

def Colorable (xs : List X) (obs : V → X → A) (f : V → X → Bool) (k : Nat) :=
  ∃ c : X → Nat, Fits xs c k ∧ Proper xs obs f c

def Can (xs : List X) (obs : V → X → A) (f : V → X → Bool) (k : Nat) :=
  ∃ c : X → Nat, Fits xs c k ∧ Decodes xs obs f c

theorem fixed_iff (xs : List X) (obs : V → X → A) (f : V → X → Bool) (c : X → Nat) :
    Decodes xs obs f c ↔ Proper xs obs f c := by
  constructor
  · rintro ⟨D,ok⟩ x hx y hy ⟨i,e,diff⟩ same
    exact diff (by rw [← ok x hx i,← ok y hy i,e,same])
  · intro proper
    classical
    let D := fun i a j => decide (∃ y ∈ xs, obs i y = a ∧ c y = j ∧ f i y = true)
    refine ⟨D,?_⟩
    intro x hx i
    cases h : f i x with
    | true => exact decide_eq_true ⟨x,hx,rfl,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,hy,e,same,yes⟩
      exact proper y hy x hx ⟨i,e,by rw [yes,h];decide⟩ same

theorem can_iff (xs : List X) (obs : V → X → A) (f : V → X → Bool) (k : Nat) :
    Can xs obs f k ↔ Colorable xs obs f k := by
  simp only [Can,Colorable,fixed_iff]

/-- A finite list of possible public values can be numbered even when
    its entries are repeated. -/
theorem number {M : Type} [DecidableEq M] (xs : List X) (obs : V → X → A)
    (f : V → X → Bool) (values : List M) (send : X → M)
    (inRange : ∀ x ∈ xs, send x ∈ values)
    (separate : ∀ x ∈ xs, ∀ y ∈ xs, Clash obs f x y → send x ≠ send y) :
    Can xs obs f values.length := by
  apply (can_iff ..).mpr
  refine ⟨fun x => values.idxOf (send x),fun x hx => idxOf_lt_length_of_mem (inRange x hx),?_⟩
  intro x hx y hy edge same
  apply separate x hx y hy edge
  have xeq := getElem_idxOf (idxOf_lt_length_of_mem (inRange x hx))
  have yeq := getElem_idxOf (idxOf_lt_length_of_mem (inRange y hy))
  change values.idxOf (send x) = values.idxOf (send y) at same
  exact xeq.symm.trans ((getElem_congr (Eq.refl values) same _).trans yeq)

theorem finite (xs : List X) (obs : V → X → A) (f : V → X → Bool) :
    Can xs obs f xs.length := by
  classical
  refine number xs obs f xs id (fun _ hx => hx) ?_
  rintro x _ y _ ⟨i,_,diff⟩ h
  exact diff (congrArg (f i) h)

theorem least_exists (xs : List X) (obs : V → X → A) (f : V → X → Bool) :
    ∃ k, Can xs obs f k ∧ ∀ l, Can xs obs f l → k ≤ l := by
  suffices go : ∀ m, Can xs obs f m →
      ∃ k, Can xs obs f k ∧ ∀ l, Can xs obs f l → k ≤ l from go _ (finite xs obs f)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ok
    by_cases smaller : ∃ l, l < m ∧ Can xs obs f l
    · obtain ⟨l,lt,h⟩ := smaller
      exact ih l lt h
    exact ⟨m,ok,fun l h => Nat.le_of_not_lt (fun e => smaller ⟨l,e,h⟩)⟩

noncomputable def words (xs : List X) (obs : V → X → A) (f : V → X → Bool) :=
  Classical.choose (least_exists xs obs f)

theorem attained (xs : List X) (obs : V → X → A) (f : V → X → Bool) :
    Can xs obs f (words xs obs f) :=
  (Classical.choose_spec (least_exists xs obs f)).1

theorem minimum {xs : List X} {obs : V → X → A} {f : V → X → Bool} {k : Nat}
    (ok : Can xs obs f k) : words xs obs f ≤ k :=
  (Classical.choose_spec (least_exists xs obs f)).2 k ok

theorem exact_iff (xs : List X) (obs : V → X → A) (f : V → X → Bool) (k : Nat) :
    words xs obs f ≤ k ↔ Can xs obs f k := by
  refine ⟨?_,minimum⟩
  intro le
  obtain ⟨c,range,dec⟩ := attained xs obs f
  exact ⟨c,fun x hx => Nat.lt_of_lt_of_le (range x hx) le,dec⟩

theorem chromatic (xs : List X) (obs : V → X → A) (f : V → X → Bool) (k : Nat) :
    words xs obs f ≤ k ↔ Colorable xs obs f k :=
  (exact_iff ..).trans (can_iff ..)

theorem monotone {Y : Type} {xs : List X} {obs : V → X → A} {fine : V → X → Y}
    {f r : V → X → Bool}
    (inc : ∀ x ∈ xs, ∀ y ∈ xs, Clash fine r x y → Clash obs f x y) :
    words xs fine r ≤ words xs obs f := by
  obtain ⟨c,range,proper⟩ := (can_iff ..).mp (attained xs obs f)
  apply (chromatic ..).mpr
  exact ⟨c,range,fun x hx y hy h => proper x hx y hy (inc x hx y hy h)⟩

theorem invariant {xs : List X} (obs : V → X → A) {f r : V → X → Bool}
    (same : ∀ x ∈ xs, ∀ i, f i x = r i x) :
    words xs obs f = words xs obs r := by
  apply Nat.le_antisymm
  · apply monotone
    rintro x hx y hy ⟨i,o,diff⟩
    exact ⟨i,o,by rw [← same x hx i,← same y hy i];exact diff⟩
  · apply monotone
    rintro x hx y hy ⟨i,o,diff⟩
    exact ⟨i,o,by rw [same x hx i,same y hy i];exact diff⟩

def output (P : Plan V) (i : V) (x : Bits) := eval (P.localD i) x (enc P x)

theorem equivalent {P Q : Plan V} {xs : List Bits} (obs : V → Bits → A)
    (same : ∀ x ∈ xs, ∀ i, eval (P.localD i) x (enc P x) = eval (Q.localD i) x (enc Q x)) :
    words xs obs (output P) = words xs obs (output Q) :=
  invariant obs same

/-- Equal observations need only be respected on the same actual
    message fiber. The remaining truth-table entries do not matter. -/
theorem plan (P : Plan V) (xs : List Bits) (obs : V → Bits → A)
    (visible : ∀ x ∈ xs, ∀ y ∈ xs, enc P x = enc P y → ∀ i, obs i x = obs i y →
      output P i x = output P i y) :
    words xs obs (output P) ≤ 2^P.out.length := by
  apply minimum
  rw [← cube_length]
  apply number xs obs (output P) _ (enc P)
  · intro x _
    apply (cube_mem _ _).mpr
    simp [enc,Bank.encode]
  · rintro x hx y hy ⟨i,e,diff⟩ he
    exact diff (visible x hx y hy he i e)

def observed (P : Plan V) (i : V) (x : Bits) (a : Nat) : Bool :=
  if Wire.input a ∈ trace (P.localD i).gates [(P.localD i).out] then x[a]?.getD false else false

theorem from_wires (P : Plan V) (xs : List Bits) :
    words xs (observed P) (output P) ≤ 2^P.out.length := by
  apply plan
  intro x _ y _ e i agree
  unfold output
  rw [e]
  apply trace_sound _ [(P.localD i).out] _ _ _ _ _ mem_cons_self
  intro a ha
  have same := congrFun agree a
  simpa [observed,ha] using same


/-- Guarding may change the executable observations and port count.
    Keep the specified observation functions fixed in this comparison. -/
theorem guards (P : Plan V) (own : V → List Nat) (xs : List Bits) (obs : V → Bits → A) :
    words xs obs (output (Guards.guarded P own)) = words xs obs (output P) :=
  equivalent obs (fun x _ i => Guards.actual P own i x)

def vector (ids : List V) (gs : List Gate) (out : V → Wire)
    (i : {j // j ∈ ids}) (x : Bits) := Cone.read x [] (run x [] gs) (out i.val)

theorem padding [DecidableEq V] (ids : List V) (gs : List Gate) (out : V → Wire)
    (xs : List Bits) (obs : {j // j ∈ ids} → Bits → A) (nd : ids.Nodup)
    (hk : 2 ≤ ids.length) :
    ∃ (gs' : List Gate) (out' : V → Wire),
      gs'.length = gs.length + ids.length + 1 ∧ ids.length ≤ DAG.width gs' out' ids ∧
      words xs obs (vector ids gs' out') = words xs obs (vector ids gs out) := by
  obtain ⟨gs',out',len,width,same⟩ := Padding.padding gs out ids nd hk
  exact ⟨gs',out',len,width,invariant obs (fun x _ i => same x i.val i.property)⟩

theorem clique {xs : List X} {obs : V → X → A} {f : V → X → Bool}
    (s : List X) (sub : s ⊆ xs) (nd : s.Nodup)
    (edges : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Clash obs f x y) :
    s.length ≤ words xs obs f := by
  obtain ⟨c,range,proper⟩ := (can_iff ..).mp (attained xs obs f)
  have unique : (s.map c).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply nd.imp_of_mem
    intro x y hx hy ne
    exact proper x (sub hx) y (sub hy) (edges x hx y hy ne)
  have inc : s.map c ⊆ List.range (words xs obs f) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (range x (sub hx))
  have b := unique.length_le_of_subset inc
  rwa [length_map,length_range] at b

end ViewCode
