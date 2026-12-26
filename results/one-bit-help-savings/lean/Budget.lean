import Essential
import Grouped

/- Private gate budgets. All private circuits may directly read all raw data.
   The bank may expose arbitrarily many taps, including raw wires. -/
namespace Budget
open List HalfFamily Cone Cut
variable {V : Type}

def Can (ids : List V) (n : Nat) (f : V → Bits → Bool) (g : V → Nat) (h : Nat) : Prop :=
  ∃ P : Plan V, Essential.Correct P ids n f ∧
    (∀ i ∈ ids, (P.localD i).gates.length ≤ g i) ∧ P.gates.length ≤ h

theorem congruent {ids : List V} {n : Nat} {f f' : V → Bits → Bool}
    (same : ∀ i ∈ ids, ∀ x ∈ cube n, f i x = f' i x) (g : V → Nat) (h : Nat) :
    Can ids n f g h ↔ Can ids n f' g h := by
  constructor
  · rintro ⟨P,ok,size,cost⟩
    exact ⟨P,fun x hx i hi => (ok x hx i hi).trans (same i hi x hx),size,cost⟩
  · rintro ⟨P,ok,size,cost⟩
    exact ⟨P,fun x hx i hi => (ok x hx i hi).trans (same i hi x hx).symm,size,cost⟩

theorem relax {ids : List V} {n : Nat} {f : V → Bits → Bool}
    {g g' : V → Nat} {h h' : Nat} (cap : Can ids n f g h)
    (larger : ∀ i ∈ ids, g i ≤ g' i) (step : h ≤ h') : Can ids n f g' h' := by
  obtain ⟨P,correct,localSize,bankSize⟩ := cap
  exact ⟨P,correct,fun i hi => Nat.le_trans (localSize i hi) (larger i hi),
    Nat.le_trans bankSize step⟩

/-- Resolve a traced leaf at the common gate list. A residual private
    gate reference after the whole private list is invalid and reads false. -/
def leaf (out : List Wire) : Wire → Wire
  | .message j => out[j]?.getD (.fixed false)
  | .gate _ => .fixed false
  | w => w

def leaves (P : Plan V) (i : V) : List Wire :=
  (trace (P.localD i).gates [(P.localD i).out]).map (leaf P.out)

theorem leaf_value (P : Plan V) (x : Bits) (w : Wire) :
    Cone.read x (enc P x) [] w = Cone.read x [] (run x [] P.gates) (leaf P.out w) := by
  cases w with
  | message j =>
    simp only [enc,Bank.encode,leaf,Cone.read,getElem?_map]
    cases P.out[j]? <;> rfl
  | _ => rfl

theorem trace_joint (gs : List Gate) (ws : List Wire) (x u y v : Bits)
    (same : ∀ w ∈ trace gs ws, Cone.read x u [] w = Cone.read y v [] w) :
    ∀ w ∈ ws, Cone.read x u (run x u gs) w = Cone.read y v (run y v gs) w := by
  induction gs generalizing ws with
  | nil => exact same
  | cons g gs ih =>
    have h := ih (step g ws) same
    intro w hw
    by_cases e : w = .gate 0
    · subst w
      have hl := h g.left (by simp [step,hw])
      have hr := h g.right (by simp [step,hw])
      have both := congr (congrArg g.op hl) hr
      exact both
    · rw [run,run,read_older _ _ _ _ _ e,read_older _ _ _ _ _ e]
      exact h _ (kept g ws hw e)

theorem leaf_agreement (P : Plan V) (js : List V) (x y : Bits)
    (eq : Bank.encode P.gates (js.flatMap (leaves P)) x =
      Bank.encode P.gates (js.flatMap (leaves P)) y) (i : V) (hi : i ∈ js) :
    eval (P.localD i) x (enc P x) = eval (P.localD i) y (enc P y) := by
  have same : ∀ w ∈ js.flatMap (leaves P),
      Cone.read x [] (run x [] P.gates) w = Cone.read y [] (run y [] P.gates) w :=
    List.map_inj_left.mp eq
  apply trace_joint _ [(P.localD i).out] _ _ _ _ _ _ mem_cons_self
  intro w hw
  rw [leaf_value,leaf_value]
  exact same _ (mem_flatMap.mpr ⟨i,hi,mem_map.mpr ⟨w,hw,rfl⟩⟩)

theorem leaf_count (P : Plan V) (js : List V) (g : V → Nat)
    (small : ∀ i ∈ js, (P.localD i).gates.length ≤ g i) :
    (js.flatMap (leaves P)).length ≤ (js.map fun i => g i + 1).sum := by
  rw [length_flatMap]
  apply GateTuran.sum_mono
  intro i hi
  unfold leaves
  rw [length_map]
  exact Nat.le_trans (trace_size _ _) (Nat.add_le_add_right (small i hi) 1)

/-- A cut inequality for every subfamily of outputs and the union of
    their essential raw inputs. Targets may overlap arbitrarily. -/
theorem support_cut {ids : List V} {n : Nat} {f : V → Bits → Bool}
    {g : V → Nat} {h : Nat} (cap : Can ids n f g h)
    (js : List V) (sub : js ⊆ ids) (s : List Nat) (nd : s.Nodup)
    (ess : ∀ a ∈ s, ∃ i ∈ js, ∃ x ∈ cube n, f i (Cone.flip x a) ≠ f i x) :
    s.length ≤ h + (js.map fun i => g i + 1).sum := by
  obtain ⟨P,ok,small,bank⟩ := cap
  apply Nat.le_trans _ (Nat.add_le_add bank (leaf_count P js g (fun i hi => small i (sub hi))))
  apply Bank.bank _ _ _ nd
  intro a ha
  obtain ⟨i,hi,x,hx,diff⟩ := ess a ha
  have hy : Cone.flip x a ∈ cube n :=
    (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))
  refine ⟨x,fun eq => diff ?_⟩
  rw [← ok _ hy i (sub hi),← ok _ hx i (sub hi)]
  exact leaf_agreement P js _ _ eq i hi

def bill (ids : List V) (own : V → List Nat) (g : V → Nat) :=
  (ids.map fun i => (own i).length - 1 - g i).sum

private theorem balance (ids : List V) (own : V → List Nat) (g : V → Nat) :
    let js := ids.filter fun i => decide (g i + 1 < (own i).length)
    bill ids own g + (js.map fun i => g i + 1).sum = (js.flatMap own).length := by
  unfold bill
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    dsimp only at ih ⊢
    rw [map_cons,sum_cons,filter_cons]
    split
    · rename_i yes
      have lt := of_decide_eq_true yes
      rw [map_cons,sum_cons,flatMap_cons,length_append]
      omega
    · rename_i no
      have le : (own i).length ≤ g i + 1 := Nat.le_of_not_lt (fun e => no (decide_eq_true e))
      omega

theorem lower {ids : List V} {own : V → List Nat} {n : Nat}
    {f : V → Bits → Bool} {g : V → Nat} {h : Nat} (blk : Blocks ids own n)
    (goal : Essential.Targets ids own n f) (cap : Can ids n f g h) : bill ids own g ≤ h := by
  let js := ids.filter fun i => decide (g i + 1 < (own i).length)
  have sub : js ⊆ ids := filter_sublist.subset
  have part : Blocks js own n :=
    ⟨blk.unique.sublist filter_sublist,fun i hi => blk.distinct i (sub hi),
      fun i hi => blk.inside i (sub hi),fun i hi j hj => blk.apart i (sub hi) j (sub hj)⟩
  have unique := flat_unique part own (fun _ _ => .refl _)
  have bound := support_cut cap js sub (js.flatMap own) unique (by
    intro a ha
    obtain ⟨i,hi,mem⟩ := mem_flatMap.mp ha
    exact ⟨i,hi,goal.sensitive i (sub hi) a mem⟩)
  rw [← show bill ids own g + (js.map fun i => g i + 1).sum = (js.flatMap own).length from
    balance ids own g] at bound
  exact Nat.le_of_add_le_add_right bound

end Budget
