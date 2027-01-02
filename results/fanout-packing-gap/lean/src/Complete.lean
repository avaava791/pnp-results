module
public import Transfer
public import Prune
public import Pad
@[expose] public section
namespace Build
open LocalTree Tree Enumeration DAG
open scoped Classical
noncomputable section

/-- Simultaneous preservation, for all numbers of witnesses and all deletion budgets. -/
theorem compile {k : Nat} (T : Grove k) (v : valid T) :
    ∃ G : Graph, G.shared.card = k ∧ (∀ p, G.Packed p ↔ successful T p) ∧
    ∀ b, G.Stop b ↔ ∃ (a : Inputs T) (w : Reading), semantics T a w ∧ w k = false ∧
      (∑ i, (T i).removed (a i)) ≤ b := by
  obtain ⟨H,le,hp,hs⟩ := (raw v).prune
  obtain ⟨G,card,gp,gs⟩ := H.pad k (le.trans (count v))
  exact ⟨G,card,fun p => (gp p).trans ((hp p).trans (pack_iff v p)),
    fun b => (gs b).trans ((hs b).trans (stop_iff v b))⟩

theorem sharp (k r : Nat) (pos : 0 < r) :
    ∃ G : Graph, G.shared.card = k ∧ G.Packed r ∧ ¬G.Packed (r+1) ∧ G.Exact (M k r) := by
  obtain ⟨T,⟨v,y,n⟩,lb,x,w,hx,o,d⟩ := exactMaximum k r pos
  obtain ⟨G,card,gp,gs⟩ := compile T v
  refine ⟨G,card,(gp r).mpr y,mt (gp _).mp n,
    (gs _).mpr ⟨x,w,hx,o,d.le⟩,?_⟩
  intro b lt stop
  obtain ⟨a,z,ha,hz,da⟩ := (gs b).mp stop
  exact lt.not_ge ((lb a z ha hz).trans da)

/-- Values are measured on finite, live, single-output topologically ordered DAGs. -/
def spectrum (k r : Nat) : Set Nat :=
  {b | ∃ G : Graph, G.shared.card = k ∧ G.Packed r ∧ ¬G.Packed (r+1) ∧ G.Exact b}

theorem dagMaximum (k r : Nat) (pos : 0 < r) :
    IsGreatest (spectrum k r) (M k r) := by
  refine ⟨sharp k r pos,?_⟩
  rintro b ⟨G,card,y,n,_,lb⟩
  have cap := G.finite_upper y n
  rw [card] at cap
  exact le_of_not_gt (fun gt => lb _ gt cap)

/-- Threshold version, allowing any size b (including those beyond the search cap). -/
theorem threshold (k r b : Nat) :
    feasible k r b ↔ ∃ G : Graph, G.shared.card = k ∧ G.Packed r ∧ ¬G.Packed (r+1) ∧
      ∀ n < b, ¬G.Stop n := by
  constructor
  · intro test
    obtain ⟨T,h,_,y,n,lb⟩ := attain test
    have ok : valid T := by
      intro i
      obtain ⟨_,hi⟩ := h i
      exact changeSize hi 0 0
    obtain ⟨G,card,gp,gs⟩ := compile T ok
    refine ⟨G,card,(gp _).mpr y,mt (gp _).mp n,?_⟩
    intro q lt stop
    obtain ⟨a,z,ha,hz,da⟩ := (gs q).mp stop
    exact lt.not_ge ((lb a z ha hz).trans da)
  · rintro ⟨G,card,y,n,lb⟩
    rw [← card]
    exact G.enters y n lb

#print axioms compile
#print axioms sharp
#print axioms dagMaximum
#print axioms threshold
end
end Build
