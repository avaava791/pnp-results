import Invariant
import Aggregate

/- Compile a bank and arbitrarily many private circuits into a single
   binary DAG. Out-of-range private references must still read false. -/
namespace Inline
open List HalfFamily Cone Cut Front Aggregate
variable {V : Type} {ids : List V} {n : Nat} {f : V → Bits → Bool}

theorem splice (P : Plan V) (rest ds : List Gate) :
    ∃ (front : List Gate) (tr : Wire → Wire), front.length = ds.length ∧
      ∀ x w, Cone.read x [] (run x [] (front ++ rest ++ P.gates)) (tr w) =
        Cone.read x (enc P x) (run x (enc P x) ds) w := by
  induction ds with
  | nil =>
    refine ⟨[],fun w => push rest.length (Budget.leaf P.out w),rfl,?_⟩
    intro x w
    rw [nil_append,carry]
    exact (Budget.leaf_value P x w).symm
  | cons g ds ih =>
    obtain ⟨front,tr,len,ok⟩ := ih
    let q := Gate.mk g.op (tr g.left) (tr g.right)
    let step := fun w => if w = Wire.gate 0 then Wire.gate 0 else push 1 (tr (older w))
    refine ⟨q :: front, step, by simp [len],?_⟩
    intro x w
    unfold step
    split
    · rename_i is
      subst w
      have h := congr (congrArg g.op (ok x g.left)) (ok x g.right)
      exact h
    · rename_i other
      rw [cons_append,cons_append,show q :: (front ++ rest ++ P.gates) =
        [q] ++ (front ++ rest ++ P.gates) from rfl]
      have cr := carry (front ++ rest ++ P.gates) [q] x [] (tr (older w))
      simp only [length_cons,length_nil] at cr
      rw [cr,ok,run,
        read_older _ _ _ _ _ other]

theorem assemble (P : Plan V) (ids : List V) :
    ∃ (front : List Gate) (out : V → Wire),
      front.length = (ids.map fun i => (P.localD i).gates.length).sum ∧
      ∀ x, ∀ i ∈ ids, Cone.read x [] (run x [] (front ++ P.gates)) (out i) =
        eval (P.localD i) x (enc P x) := by
  classical
  induction ids with
  | nil => exact ⟨[],fun _ => .fixed false,rfl,by simp⟩
  | cons i ids ih =>
    obtain ⟨rest,out,len,ok⟩ := ih
    obtain ⟨front,tr,sz,valid⟩ := splice P rest (P.localD i).gates
    refine ⟨front ++ rest, fun j =>
      if j = i then tr (P.localD i).out else push front.length (out j),
      by simp [len,sz],?_⟩
    intro x j hj
    dsimp only
    split
    · rename_i e
      subst j
      exact valid x (P.localD i).out
    · rename_i e
      rw [append_assoc,carry]
      exact ok x j ((mem_cons.mp hj).resolve_left e)

theorem compile (P : Plan V) (ids : List V) :
    ∃ (gs : List Gate) (out : V → Wire), gs.length = cost P ids ∧
      ∀ x, ∀ i ∈ ids, Front.funOf gs out i x = ViewCode.output P i x := by
  obtain ⟨front,out,sz,ok⟩ := assemble P ids
  exact ⟨front ++ P.gates,out,by rw [length_append,sz,cost,Nat.add_comm],ok⟩

theorem sum_le {a b : V → Nat} (le : ∀ i ∈ ids, a i ≤ b i) :
    (ids.map a).sum ≤ (ids.map b).sum := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [map_cons,sum_cons]
    exact Nat.add_le_add (le i mem_cons_self) (ih (fun j hj => le j (mem_cons_of_mem _ hj)))

def Fits (ids : List V) (n : Nat) (f : V → Bits → Bool) (s : Nat) :=
  ∃ (gs : List Gate) (out : V → Wire), gs.length ≤ s ∧ DAG.Computes gs out ids n f

theorem fit {b h : Nat} {g : V → Nat} (can : Can ids n f b g h) :
    Fits ids n f (h + (ids.map g).sum) := by
  obtain ⟨P,_,hs,ss,ok⟩ := can
  obtain ⟨gs,out,len,val⟩ := compile P ids
  refine ⟨gs,out,?_,fun x hx i hi => (val x i hi).trans (ok x hx i hi)⟩
  rw [len,cost]
  exact Nat.add_le_add hs (sum_le ss)

/-- Complete equivalence with ordinary total gate count. One has to
    minimize over budgets, including choices where sharing disappears. -/
theorem equivalent (nd : ids.Nodup) (s : Nat) :
    Fits ids n f s ↔ ∃ (b : Nat) (g : V → Nat) (h : Nat),
      costAt ids n f b g = some h ∧ h + (ids.map g).sum ≤ s := by
  classical
  constructor
  · rintro ⟨gs,out,le,ok⟩
    obtain ⟨k,eq,cap⟩ := from_dag gs out ok nd
    exact ⟨_,_,k,eq,Nat.le_trans cap le⟩
  · rintro ⟨b,g,h,eq,le⟩
    obtain ⟨gs,out,l,ok⟩ := fit (((Front.exact _).mp eq h).mpr (Nat.le_refl h))
    exact ⟨gs,out,Nat.le_trans l le,ok⟩

end Inline
