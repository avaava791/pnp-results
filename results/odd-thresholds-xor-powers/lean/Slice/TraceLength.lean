import Slice.MachineColour

namespace Slice.TraceLength
open Slice.MachineColour Slice.MachineColour.V
variable {α : Type}

def run (step : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => run step (step x) n

def First (step : α → α) (x g : α) (n : Nat) :=
  run step x n = g ∧ ∀ i, i < n → run step x i ≠ g

variable (step : α → α) (start goal : α)

theorem tail_first {x : α} {n : Nat} (h : First step x goal (n+1)) :
    First step (step x) goal n := by
  refine ⟨h.1,fun i hi => ?_⟩
  exact h.2 (i+1) (by omega)

theorem ordinary_path (x : α) (n : Nat) (h : run step x (n+1) = goal) :
    ∃ es, (∀ e ∈ es, Legal step start goal e) ∧ es.length = 2*n+1 ∧
      ∀ c, crossings c es % 2 = cut c (left x, right goal) := by
  induction n generalizing x with
  | zero =>
    change step x = goal at h
    refine ⟨[(left x,right goal)],?_,rfl,?_⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst e
      have he : Legal step start goal (left x, right (step x)) := .tick x
      rw [h] at he
      exact he
    · intro c
      simp [crossings,cut]
      split <;> decide
  | succ n ih =>
    obtain ⟨es,hleg,hl,hcut⟩ := ih (step x) h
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

theorem first_witness (n : Nat) (h : First step start goal n) :
    ∃ es, (∀ e ∈ es, Legal step start goal e) ∧ balanced es ∧
             es.length = 2 * max n 1 + 1 := by
  cases n with
  | zero =>
    have h' : start = goal := h.1
    subst start
    refine ⟨[(tip,left goal),(tip,right goal),(left goal,right goal)],?_,?_,rfl⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact .beginEdge
      · exact .endEdge
      · exact .stay _
    · intro c
      have hc := cut_add c (left goal) tip (right goal)
      simp only [crossing_cons,cut_symm c tip (left goal)]
      have z : crossings c [] = 0 := rfl
      omega
  | succ n =>
    obtain ⟨es,hleg,hl,hcut⟩ := ordinary_path step start goal start n h.1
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
end Slice.TraceLength
