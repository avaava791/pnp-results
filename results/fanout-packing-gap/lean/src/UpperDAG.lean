module
public import Real
public import Formula
public import Equality
public import Scale
@[expose] public section
namespace DAG.Graph
open Enumeration LocalTree Tree
open scoped Classical
noncomputable section
variable (G : Graph)

def index := G.roots.orderEmbOfFin G.root_count
def parts : Grove G.shared.card := fun i => (G.tree (G.index i)).erase

theorem indexed (j : Nat) : j ∈ G.roots ↔ ∃ i, G.index i = j := by
  change j ∈ (G.roots : Set Nat) ↔ j ∈ Set.range G.index
  rw [index,Finset.range_orderEmbOfFin]

theorem lastIndex : G.index (Fin.last G.shared.card) = G.out := by
  obtain ⟨i,hi⟩ := (G.indexed G.out).mp (Finset.mem_insert_self _ _)
  have h := G.index.monotone (Fin.le_last i)
  rw [hi] at h
  apply Nat.le_antisymm _ h
  rcases Finset.mem_insert.mp ((G.indexed _).mpr ⟨Fin.last G.shared.card,rfl⟩) with e|e
  · exact e.le
  exact G.inside.mp (Finset.mem_filter.mp e).1

theorem encoded (r b : Nat) (i : Fin (G.shared.card+1)) :
    ∃ x : Sig (G.shared.card+1) r b, Enc G.index i (G.parts i) x := by
  suffices ∀ t : Expr, t.safe (fun j => j ∈ G.shared ∧ j < G.index i) →
      ∃ x : Sig (G.shared.card+1) r b, Enc G.index i t.erase x from
    this _ (G.tree_safe _)
  intro t ok
  induction t with
  | source => exact ⟨_,.base⟩
  | wire j =>
    obtain ⟨u,hu⟩ := (G.indexed j).mp (Finset.mem_insert_of_mem ok.1)
    have lt := ok.2
    rw [← hu] at lt
    rw [← hu]
    exact ⟨_,.tap u (G.index.lt_iff_lt.mp lt)⟩
  | label _ _ ih => exact ih ok
  | join op _ _ ih il =>
    obtain ⟨_,x⟩ := ih ok.1
    obtain ⟨_,y⟩ := il ok.2
    exact ⟨_,.step op x y⟩

theorem many_iff (p : Nat) : many G.index G.parts p ↔ G.Packed p := by
  rw [packed_iff]
  unfold many
  rw [lastIndex]
  constructor
  · rintro ⟨v,o,h⟩
    refine ⟨v,o,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := (G.indexed _).mp hj
    exact h i
  · rintro ⟨v,o,h⟩
    exact ⟨v,o,fun i => h _ ((G.indexed _).mpr ⟨i,rfl⟩)⟩


theorem high_iff (b : Nat) :
    high G.index G.parts b ↔ ∀ n < b, ¬G.Stop n := by
  have total (v : Reading) :
      (∑ i, if v (G.index i) then 0 else (G.parts i).price b v) =
      ∑ j ∈ G.roots, G.due b v j := by
    apply Finset.sum_bij (fun i _ => G.index i)
    · exact fun i _ => (G.indexed _).mpr ⟨i,rfl⟩
    · exact fun _ _ _ _ eq => G.index.injective eq
    · intro j hj
      obtain ⟨i,hi⟩ := (G.indexed j).mp hj
      exact ⟨i,Finset.mem_univ _,hi⟩
    · intro i _
      rfl
  unfold high
  rw [lastIndex]
  constructor
  · intro hi n hn cut
    obtain ⟨A,sub,h⟩ := (G.cut_iff hn).mp cut
    have fresh : G.out ∉ G.shared := by
      intro bad
      have eq := G.root_count
      rw [roots, Finset.insert_eq_of_mem bad] at eq
      omega
    have lb := hi (mask A) (by simp [mask,show G.out ∉ A from fun ha => fresh (sub ha)])
    rw [total] at lb
    exact hn.not_ge (lb.trans h)
  · intro lower v off
    rw [total]
    by_contra! cheap
    apply lower _ cheap
    apply G.lift_no b v _ off
    intro j hj hj0
    have totalJ := G.roots.sum_erase_add (fun i => G.due b v i) hj
    have small : G.due b v j < b := by omega
    simpa [due,hj0] using small

theorem enters {r b : Nat} (yes : G.Packed r) (no : ¬G.Packed (r+1))
    (hi : ∀ n < b, ¬G.Stop n) : feasible G.shared.card r b :=
  (realize G.index.injective).mpr ⟨G.parts,G.encoded r b,
    (G.many_iff r).mpr yes,mt (G.many_iff _).mp no,(G.high_iff b).mpr hi⟩

theorem finite_upper {r : Nat} (yes : G.Packed r) (no : ¬G.Packed (r+1)) :
    G.Stop (M G.shared.card r) := by
  by_contra fail
  have high : ∀ n < M G.shared.card r + 1, ¬G.Stop n := by
    rintro n hn ⟨x,h,d⟩
    exact fail ⟨x,h,d.trans (Nat.le_of_lt_succ hn)⟩
  have small : M G.shared.card r + 1 ≤ bound G.shared.card r := by
    by_contra! bad
    apply high _ bad
    obtain ⟨x,h,d⟩ := G.scaled r no
    exact ⟨x,h,d.trans (Nat.mul_le_mul_right r (by omega))⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest small (G.enters yes no high))

#print axioms encoded
#print axioms many_iff
#print axioms high_iff
#print axioms enters
#print axioms finite_upper
end
end DAG.Graph
