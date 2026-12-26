import Label
import Rounded
import EssentialCost
import Optimum

/- All public statements here start with one gate list and its
   output wires. The ownership information is computed by Label.scan. -/
namespace DAG
open Cone Cut HalfFamily List GatePartition
variable {V : Type} [DecidableEq V]

def Computes (gs : List Gate) (out : V → Wire) (ids : List V) (n : Nat)
    (f : V → Bits → Bool) : Prop :=
  ∀ x ∈ cube n, ∀ i ∈ ids, Cone.read x [] (run x [] gs) (out i) = f i x

def width (gs : List Gate) (out : V → Wire) (ids : List V) :=
  (Label.entries gs out ids).countP Split.exposed

def privateSize (gs : List Gate) (out : V → Wire) (ids : List V) (i : V) :=
  (Split.component (some i) (Label.entries gs out ids)).length

variable {gs : List Gate} {out : V → Wire} {ids : List V} {n : Nat}
  {own : V → List Nat} {f : V → Bits → Bool}

theorem transfer (nd : ids.Nodup) (ok : Computes gs out ids n f) :
    let P := Label.plan gs out ids
    cost P ids = gs.length ∧ P.out.length = width gs out ids ∧
      Essential.Correct P ids n f := by
  obtain ⟨sz,ln,_,sim,_⟩ := Label.preserve gs out ids nd
  exact ⟨sz,ln,fun x hx i hi => (sim x i hi).trans (ok x hx i hi)⟩

/-- No hypothesis on the shared part, its number of ports or the
    missing inputs. At most b of the private parts beat n_i - 1. -/
theorem short (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Computes gs out ids n f) :
    (ids.filter fun i => decide (privateSize gs out ids i + 1 < (own i).length)).length
      ≤ width gs out ids := by
  obtain ⟨_,eq,valid⟩ := transfer blk.unique ok
  rw [← eq]
  exact Essential.small_bound blk goal valid

theorem limited (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Computes gs out ids n f) :
    @List.length V (ids.filter (fun i =>
      @decide (Essential.Limited (Label.plan gs out ids) own i) (Classical.propDecidable _)))
      ≤ width gs out ids := by
  obtain ⟨_,eq,valid⟩ := transfer blk.unique ok
  rw [← eq]
  exact Essential.limited_bound blk goal valid

/-- Structural version. The only extra input is a positive integer d
    bounding the ratio of other missing bits read to own missing bits. -/
theorem ratio (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Computes gs out ids n f) (d : Nat)
    (few : let P := Label.plan gs out ids
           ∀ i ∈ ids, Rounded.cross ids (Rounded.omitted P own) (Rounded.wired P) i <
             (Rounded.omitted P own i).length * d) :
    ids.length ≤ width gs out ids * d := by
  obtain ⟨_,eq,valid⟩ := transfer blk.unique ok
  rw [← eq]
  exact Rounded.wires blk goal valid d few

theorem integer (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Computes gs out ids n f) (w : V → Nat) (D : Nat)
    (fees : let P := Label.plan gs out ids
            let m := Rounded.omitted P own
            ∀ i ∈ ids, ((m i).length + Rounded.cross ids m (Rounded.wired P) i) * w i <
              (m i).length * (D+1)) :
    (ids.map w).sum ≤ width gs out ids * D := by
  obtain ⟨_,eq,valid⟩ := transfer blk.unique ok
  rw [← eq]
  let P := Label.plan gs out ids
  exact Rounded.tasks (miss:=Rounded.omitted P own) blk goal valid (fun _ _ => filter_sublist)
    (Rounded.wired P) (fun i _ => Rounded.wired_sound P i) (by
      intro i _ a ha
      simpa using (mem_filter.mp ha).2) w D fees

/-- Actual gate count of the original DAG. There is no duplication
    factor in front of gs.length, even if outputs share many ancestors. -/
theorem gate_lower (blk : Blocks ids own n) (goal : Essential.Targets ids own n f)
    (ok : Computes gs out ids n f) (t : V → Nat) (pos : ∀ i ∈ ids, 0 < t i)
    (omissions : ∀ i ∈ ids, t i ≤ (Rounded.omitted (Label.plan gs out ids) own i).length) :
    ∃ p : List (List V), p.flatten.Perm ids ∧ p.length ≤ width gs out ids ∧
      (∀ g ∈ p, g ≠ []) ∧ (ids.flatMap own).length + price t p ≤
        gs.length + width gs out ids := by
  obtain ⟨sz,eq,valid⟩ := transfer blk.unique ok
  rw [← sz,← eq]
  apply Essential.lower blk goal valid pos
  intro i hi
  apply Nat.le_trans (omissions i hi)
  apply List.Nodup.length_le_of_subset ((blk.distinct i hi).filter _)
  intro a ha
  obtain ⟨inside,nw⟩ := mem_filter.mp ha
  apply Essential.hidden_mem.mpr
  refine ⟨inside,fun dep => ?_⟩
  have read := Rounded.wired_sound _ _ _ dep
  simp [read] at nw

theorem parity_cut (blk : Blocks ids own n)
    (ok : Computes gs out ids n (fun i x => xorOn x (own i))) :
    let P := Label.plan gs out ids
    ∃ m ∈ cube (width gs out ids), Large P n m ∧
      ∃ parts : List (List V), parts.flatten.Perm (active P n m own ids) ∧
        parts.length ≤ width gs out ids ∧ (∀ g ∈ parts, g ≠ []) ∧
        (ids.flatMap own).length + price (fun i => (lost P n m own i).length) parts +
          (active P n m own ids).length ≤ gs.length + width gs out ids + ids.length := by
  obtain ⟨sz,eq,valid⟩ := transfer blk.unique ok
  rw [← eq,← sz]
  exact cut_bound blk valid

end DAG
