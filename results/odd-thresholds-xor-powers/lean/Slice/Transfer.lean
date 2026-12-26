import Slice.Incidence
import Slice.MachineIncidence
import Slice.Distance

/-!
A statement connecting the rank, matching, cut and exact-length parts.
The interface hypotheses left to the geometric construction are explicit.
No assumption that the selected edges are balanced or form a walk.
-/
namespace Slice.Transfer
open Slice.Block Slice.EvenLabels Slice.MachineColour Slice.MachineIncidence
open Slice.TraceLength

variable {α : Type} {step : α → α} {a g : α} {n : Nat}

def widthTag : Option (V α) → Nat
  | none => 6
  | some _ => 1

theorem units (f : Nat) (es : List (V α × V α)) :
    ((expanded f es).map widthTag).sum = 2 * (3*f + es.length) := by
  have h : ((endpoints es).map widthTag).sum = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show endpoints (e::es) = some e.1 :: some e.2 :: endpoints es from rfl]
      simp only [List.map_cons, List.sum_cons, ih, widthTag, List.length_cons]
      omega
  unfold expanded
  rw [List.map_append, List.sum_append, h, List.map_replicate, List.sum_replicate_nat]
  simp [widthTag]
  omega

/-- The hypotheses about the output of the projection step.
    The dimension before omitting the free word on each edge is t.
    Its projection uses m parameters. -/
structure Expansion (step : α → α) (a g : α) (n : Nat) where
  full : Nat
  es : List (V α × V α)
  count : n = full + es.length
  legal : ∀ e ∈ es, Legal step a g e
  m : Nat
  k : Nat
  q : Nat
  t : Nat
  big : 3*n*q ≤ t
  hk : 2 ≤ k
  hq : 2*k < q
  xs : List (Piece m)
  lab : Piece m → Option (V α)
  perm : (xs.map lab).Perm (expanded full es)
  width : ∀ b ∈ xs, b.units = widthTag (lab b) ∧ b.d = b.units*q
  third : ∀ b ∈ xs, ThirdAt k b
  labels : RigidLabels 0 xs lab
  flat : flatOutput xs
  inj : faithful xs
  proj : Word t → Word m
  lin : Lin proj
  extra : List (Piece t)
  number : extra.length = es.length
  cap : ∀ b ∈ extra, b.d ≤ 2*q
  joint : ∀ u, proj u = zero m → vanish extra u → u = zero t

theorem output (E : Expansion step a g n) (odd : n%2=1) :
    balanced E.es ∧ E.es.length%2 = 1 ∧ E.es.length ≤ n := by
  have un : unitCount E.xs = 2*(3*E.full+E.es.length) := by
    have h : E.xs.map Piece.units = (E.xs.map E.lab).map widthTag := by
      rw [List.map_map]
      exact List.map_congr_left (fun b hb => (E.width b hb).1)
    unfold unitCount
    rw [h, (E.perm.map widthTag).sum_nat]
    exact units E.full E.es
  have ew (b) (hb : b ∈ E.xs) : 0 < b.units ∧ b.d = b.units*E.q ∧ ThirdAt E.k b := by
    obtain ⟨v,w⟩ := E.width b hb
    refine ⟨?_,w,E.third b hb⟩
    rw [v]
    cases E.lab b <;> simp [widthTag]
  have hw : ∀ b ∈ E.xs, regularWidth E.q E.k b := by
    intro b hb
    have w := ew b hb
    exact ⟨w.1,w.2.1,third_implies_strong b E.hk w.2.2⟩
  have hq := E.hq
  have hk := E.hk
  have upper := (flag_balance E.xs E.flat E.inj (by omega) (by omega) hw).1
  have lower := Incidence.retained_rank E.proj E.lin E.extra E.cap E.joint
  rw [E.number, ← Nat.mul_assoc, Nat.mul_comm E.es.length 2] at lower
  have cnt := E.count
  have big := E.big
  have scale : 3*n*E.q = (3*E.full+E.es.length)*E.q + (2*E.es.length)*E.q := by
    rw [← Nat.add_mul]
    exact congrArg (fun x => x * E.q) (show 3*n = 3*E.full+E.es.length+2*E.es.length by omega)
  rw [scale] at big
  have eq : unitCount E.xs * E.q = 2*(E.m+0) := by
    rw [un,Nat.mul_assoc] at upper ⊢
    omega
  have mat := near_matching E.xs E.flat E.inj E.hk (q:=E.q) (e:=0)
      (by omega) ew eq (by omega)
  obtain ⟨ev,bal⟩ := matching_balanced E.xs E.lab mat E.labels E.full E.es E.perm
  exact ⟨bal,by omega,by omega⟩

/-- T is a predicate on counts. Witness extraction supplies the
    expansion data and the converse uses the product of matched edges. -/
structure Interface (step : α → α) (a g : α) (T : Nat → Prop) : Prop where
  extract : ∀ n, n%2 = 1 → T n → Nonempty (Expansion step a g n)
  realize : ∀ es : List (V α × V α), (∀ e ∈ es, Legal step a g e) →
      balanced es → es.length%2 = 1 → T es.length

theorem finite_iff {T : Nat → Prop} (fix : step g = g) (h : Interface step a g T) :
    (∃ n, n%2=1 ∧ T n) ↔ Hits step g a := by
  rw [← odd_iff step a g fix]
  constructor
  · rintro ⟨j,odd,ok⟩
    obtain ⟨E⟩ := h.extract j odd ok
    have b := output E odd
    exact ⟨E.es,E.legal,b.1,b.2.1⟩
  · rintro ⟨es,legal,b,o⟩
    exact ⟨es.length,o,h.realize es legal b o⟩

theorem exact_threshold {T : Nat → Prop} (fix : step g = g)
    (h : Interface step a g T) (first : First step a g n) :
    T (2 * max n 1 + 1) ∧ (∀ j, j%2=1 → T j → 2 * max n 1 + 1 ≤ j) := by
  obtain ⟨⟨es,legal,bal,odd,len⟩,lower⟩ := Distance.exact_minimum step a g fix first
  constructor
  · rw [← len]
    exact h.realize es legal bal odd
  · intro j hj tj
    obtain ⟨E⟩ := h.extract j hj tj
    have b := output E hj
    exact Nat.le_trans (lower _ E.legal b.1 b.2.1) b.2.2
end Slice.Transfer
