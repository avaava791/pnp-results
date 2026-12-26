import Std

/-! The undirected graph used to encode a deterministic computation.
A list of edges is balanced when it crosses each two-colouring cut
evenly. Singleton cuts recover the usual degree condition.
No time, space, Boolean table, or graph size assumption is required. -/
namespace Slice.MachineColour
variable {α : Type}

inductive V (α : Type)
  | left : α → V α
  | right : α → V α
  | tip : V α
open V

inductive Hits (step : α → α) (goal : α) : α → Prop
  | here : Hits step goal goal
  | prev {x} : Hits step goal (step x) → Hits step goal x

variable (step : α → α) (start goal : α)
inductive Legal : V α × V α → Prop
  | stay (x) : Legal (left x, right x)
  | tick (x) : Legal (left x, right (step x))
  | beginEdge : Legal (tip, left start)
  | endEdge : Legal (tip, right goal)

def cut (c : V α → Bool) (e : V α × V α) : Nat := if c e.1 = c e.2 then 0 else 1

def crossings (c : V α → Bool) (es : List (V α × V α)) :=
  (es.map (cut c)).sum

def balanced (es : List (V α × V α)) := ∀ c, crossings c es % 2 = 0

def OddWitness : Prop :=
  ∃ es, (∀ e ∈ es, Legal step start goal e) ∧ balanced es ∧ es.length % 2 = 1

theorem cut_add (c : V α → Bool) (x y z : V α) :
    (cut c (x,y) + cut c (y,z)) % 2 = cut c (x,z) := by
  simp only [cut]
  cases c x <;> cases c y <;> cases c z <;> decide

theorem cut_symm (c : V α → Bool) (x y : V α) :
    cut c (x,y) = cut c (y,x) := by simp [cut,eq_comm]

theorem crossing_cons (c : V α → Bool) (e : V α × V α) (es : List (V α × V α)) :
    crossings c (e::es) = cut c e + crossings c es := by simp [crossings]

theorem trace {x : α} (h : Hits step goal x) :
    ∃ es, (∀ e ∈ es, Legal step start goal e) ∧ es.length % 2 = 1 ∧
      ∀ c, crossings c es % 2 = cut c (left x, right goal) := by
  induction h with
  | here =>
    refine ⟨[(left goal,right goal)],?_,rfl,?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      exact he.symm ▸ Legal.stay _
    · intro c
      simp [crossings,cut]
      split <;> decide
  | @prev x h ih =>
    obtain ⟨es,hleg,hl,hcut⟩ := ih
    refine ⟨(left x,right (step x))::(left (step x),right (step x))::es,?_,?_,?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl|rfl|he
      · exact .tick x
      · exact .stay _
      · exact hleg _ he
    · simp only [List.length_cons]
      omega
    · intro c
      rw [crossing_cons,crossing_cons,cut_symm c (left (step x)) (right (step x))]
      have h₁ := cut_add c (right (step x)) (left (step x)) (right goal)
      have h₂ := cut_add c (left x) (right (step x)) (right goal)
      specialize hcut c
      omega

theorem hits_witness (h : Hits step goal start) :
    OddWitness step start goal := by
  obtain ⟨es,hleg,hl,hcut⟩ := trace step start goal h
  refine ⟨(tip,left start)::(tip,right goal)::es,?_,?_,?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact .beginEdge
    · exact .endEdge
    · exact hleg _ he
  · intro c
    rw [crossing_cons,crossing_cons,cut_symm c tip (left start)]
    have := cut_add c (left start) tip (right goal)
    specialize hcut c
    omega
  · simp only [List.length_cons]
    omega

theorem invariant (fix : step goal = goal) (x : α) :
    Hits step goal (step x) ↔ Hits step goal x := by
  refine ⟨Hits.prev,?_⟩
  intro h
  cases h with
  | here => rw [fix]; exact .here
  | prev h => exact h

theorem rejecting_cut (fix : step goal = goal) (no : ¬ Hits step goal start) :
    ∃ c, ∀ e, Legal step start goal e → cut c e = 1 := by
  classical
  let v := fun x => decide (Hits step goal x)
  let c : V α → Bool
    | .left x => v x
    | .right x => !(v x)
    | .tip => true
  refine ⟨c,?_⟩
  intro e h
  cases h with
  | stay x => simp [cut,c]
  | tick x => simp [cut,c,v,invariant step goal fix]
  | beginEdge => simp [cut,c,v,no]
  | endEdge => simp [cut,c,v,show Hits step goal goal from .here]

theorem count_all (c : V α → Bool) (es : List (V α × V α))
    (h : ∀ e ∈ es, cut c e = 1) : crossings c es = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [crossing_cons, h e (by simp),ih (by intro t ht; exact h t (by simp [ht]))]
    simp [Nat.add_comm]

theorem odd_iff (fix : step goal = goal) :
    OddWitness step start goal ↔ Hits step goal start := by
  refine ⟨?_,hits_witness step start goal⟩
  rintro ⟨es,hleg,hbal,odd⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨c,hc⟩ := rejecting_cut step start goal fix hn
  have eq := count_all c es (fun e he => hc e (hleg e he))
  specialize hbal c
  omega

end Slice.MachineColour
