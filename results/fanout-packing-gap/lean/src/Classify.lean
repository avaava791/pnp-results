module
public import Prefix
public import Equality
@[expose] public section
namespace Pairing
open Enumeration DAG DAG.Graph
variable {m r k : Nat}

theorem exceptional (G : Graph) (count : G.shared.card = 2*m+2)
    (no : ¬G.Packed 16) (bad : ¬G.Stop (19+m*8)) :
    ∃ x y, x ∈ G.shared ∧ y ∈ G.shared ∧ x < y ∧
      (∀ z ∈ G.shared, z ≠ x → y ≤ z) ∧
      let T := G.twoTable 15 (by decide) x y
      9 ≤ T.a ∧ T.a ≤ 11 ∧ 9 ≤ T.c ∧ T.c ≤ T.high ∧ T.high ≤ 11 ∧
      T.high+9 ≤ T.a+T.c := by
  obtain ⟨x,y,hx,hy,lt,lo,v,u,mask,bill⟩ := series G (r:=15) (by decide) count
  refine ⟨x,y,hx,hy,lt,lo,?_⟩
  intro T
  have big : 19 < T.value := by
    apply lt_of_not_ge
    intro small
    apply bad
    exact G.finish no v mask (fun i => (u i).val)
      (fun _ _ e => u.injective (Fin.ext e)) (fun i => (u i).isLt)
      (fun i => (bill i).trans (Nat.add_le_add_right small (m*8)))
  have tr : T.r = 15 := rfl
  have eq : T.value = T.r + T.ceiling := by
    have := T.bound
    unfold Two.Table.ceiling at *
    omega
  obtain ⟨b,_,_,minc,hi⟩ := T.sharp_range eq
  have d := (T.equality.mp eq).1
  have := T.mono
  unfold Two.Table.hi at hi
  unfold Two.Table.delta at d
  unfold Two.Table.ceiling at *
  omega

/-- Within a fixed packing class, a lower test suffices. No existence
    certificate for an attaining cut is needed as input. -/
theorem extremal_iff (G : Graph) (card : G.shared.card = k)
    (yes : G.Packed r) (no : ¬G.Packed (r+1)) :
    G.Exact (M k r) ↔ ∀ A ⊆ G.shared, M k r ≤ G.charge (M k r+1) A := by
  constructor
  · exact fun ex => ((G.equality _).mp ex).1
  intro test
  have cap := G.finite_upper yes no
  rw [card] at cap
  refine ⟨cap,?_⟩
  intro n lt stop
  obtain ⟨A,hA,h⟩ := (G.cut_iff (lt.trans (Nat.lt_succ_self _))).mp stop
  exact lt.not_ge ((test A hA).trans h)

/-- Strict separation from every representation with fewer shared nodes. -/
theorem minimal (m q : Nat) (positive : 0 < q) (G : Graph)
    (yes : G.Packed (2*q+1)) (no : ¬G.Packed (2*q+1+1))
    (lb : ∀ n < (m+1)*(q+1)+(2*q+1), ¬G.Stop n) :
    2*(m+1)+1 ≤ G.shared.card := by
  by_contra! small
  have bound := G.finite_upper yes no
  have cmp : M G.shared.card (2*q+1) ≤ M (2*m+2) (2*q+1) := by
    obtain ⟨X,c,y,n,e⟩ := (Build.dagMaximum G.shared.card (2*q+1) (by omega)).1
    obtain ⟨Y,cy,py,sy⟩ := X.pad (2*m+2) (by omega)
    exact (Build.dagMaximum (2*m+2) (2*q+1) (by omega)).2
      ⟨Y,cy,(py _).mpr y,mt (py _).mp n,(sy _).mpr e.1,
        fun i l => mt (sy _).mp (e.2 i l)⟩
  have le := cmp.trans (evenM m _ (by omega))
  rw [show (2*q+1+2)/2 = q+1 by omega] at le
  rw [Nat.succ_mul] at lb
  exact lb _ (by omega) bound

#print axioms exceptional
#print axioms extremal_iff
#print axioms minimal
end Pairing
