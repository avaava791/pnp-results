import Fibers
import Bank
import Achieve

namespace Cut
open List HalfFamily Cone

/-- An ordered bank of shared wires followed by disjoint private DAGs.
Both stages may read any raw input. A raw wire or a constant is allowed
among the bank outputs. The bank's own message input is empty. -/
structure Plan (V : Type) where
  gates : List Gate
  out : List Wire
  localD : V → Circuit

variable {V : Type}

def enc (P : Plan V) := Bank.encode P.gates P.out
def cost (P : Plan V) (ids : List V) :=
  P.gates.length + (ids.map fun i => (P.localD i).gates.length).sum

def xorOn (x : Bits) : List Nat → Bool
  | [] => false
  | a::r => (x[a]?.getD false) ^^ xorOn x r

theorem away (x : Bits) (i : Nat) (s : List Nat) (h : i ∉ s) :
    xorOn (Cone.flip x i) s = xorOn x s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [mem_cons, not_or] at h
    rw [xorOn,xorOn,flip_other _ _ _ h.1,ih h.2]

theorem toggle (x : Bits) (i : Nat) (s : List Nat) (h : i ∈ s)
    (nd : s.Nodup) (lt : i < x.length) :
    xorOn (Cone.flip x i) s = !(xorOn x s) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨ha,ns⟩ := nodup_cons.mp nd
    rw [xorOn,xorOn]
    by_cases e : i = a
    · subst a
      rw [flip_get _ _ lt,away _ _ _ ha]
      cases x[i]?.getD false <;> cases xorOn x s <;> rfl
    · rw [flip_other _ _ _ e,ih ((mem_cons.mp h).resolve_left e) ns]
      cases x[a]?.getD false <;> cases xorOn x s <;> rfl

structure Blocks (ids : List V) (own : V → List Nat) (n : Nat) : Prop where
  unique : ids.Nodup
  distinct : ∀ i ∈ ids, (own i).Nodup
  inside : ∀ i ∈ ids, ∀ a ∈ own i, a < n
  apart : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ a ∈ own j, a ∉ own i

def Solves (P : Plan V) (ids : List V) (own : V → List Nat) (n : Nat) :=
  ∀ x ∈ cube n, ∀ i ∈ ids, eval (P.localD i) x (enc P x) = xorOn x (own i)

/-- Dependence after substituting m is tested on the entire ambient
cube, even for inputs whose actual bank value is different. -/
def Reads (P : Plan V) (n : Nat) (m : Bits) (i : V) (a : Nat) :=
  ∃ x ∈ cube n, eval (P.localD i) (Cone.flip x a) m ≠ eval (P.localD i) x m

noncomputable section
open scoped Classical

def sees (P : Plan V) (n : Nat) (m : Bits) (i : V) (a : Nat) : Bool :=
  decide (Reads P n m i a)

def lost (P : Plan V) (n : Nat) (m : Bits) (own : V → List Nat) (i : V) :=
  (own i).filter (fun a => !(sees P n m i a))

def Large (P : Plan V) (n : Nat) (m : Bits) :=
  2^n < 2^(P.out.length+1) * (Fibers.fiber (enc P) n m).length

theorem large_exists (P : Plan V) (n : Nat) :
    ∃ m ∈ cube P.out.length, Large P n m :=
  by
    obtain ⟨m,hm,g⟩ := Fibers.heavy (enc P) n P.out.length (by intros; simp [enc,Bank.encode])
    refine ⟨m,hm,?_⟩
    unfold Large
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

theorem witness {P : Plan V} {n : Nat} {m : Bits} (big : Large P n m) :
    ∃ x ∈ cube n, enc P x = m := by
  have h : 0 < (Fibers.fiber (enc P) n m).length := by
    apply Nat.lt_of_not_ge
    intro e
    unfold Large at big
    rw [show (Fibers.fiber (enc P) n m).length = 0 by omega,Nat.mul_zero] at big
    exact Nat.not_lt_zero _ big
  obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp h)
  exact ⟨x,(mem_filter.mp hx).1,beq_iff_eq.mp (mem_filter.mp hx).2⟩

theorem lost_mem {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat} {i : V} {a : Nat} :
    a ∈ lost P n m own i ↔ a ∈ own i ∧ ¬ Reads P n m i a := by
  simp [lost,sees]

theorem unchanged {P : Plan V} {n : Nat} {m : Bits} {i : V} {a : Nat}
    (d : ¬Reads P n m i a) {x : Bits} (hx : x ∈ cube n) :
    eval (P.localD i) (Cone.flip x a) m = eval (P.localD i) x m :=
  Classical.byContradiction fun e => d ⟨x,hx,e⟩

theorem required_wire {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n)
    (big : Large P n m) {i : V} (hi : i ∈ ids) {a : Nat} (ha : a ∈ lost P n m own i) :
    (∃ x, enc P (Cone.flip x a) ≠ enc P x) ∧
    (∃ x u v, eval (P.localD i) x u ≠ eval (P.localD i) x v) := by
  obtain ⟨x,hx,eq⟩ := witness big
  obtain ⟨mem,miss⟩ := lost_mem.mp ha
  have l : a < x.length := by rw [(cube_mem n x).mp hx]; exact blk.inside _ hi a mem
  have hy : Cone.flip x a ∈ cube n :=
    (cube_mem _ _).mpr ((flip_length _ _).trans ((cube_mem _ _).mp hx))
  have diff : eval (P.localD i) (Cone.flip x a) (enc P (Cone.flip x a)) ≠
      eval (P.localD i) (Cone.flip x a) m := by
    rw [ok _ hy i hi,unchanged miss hx,← eq,ok _ hx i hi,toggle x a _ mem (blk.distinct i hi) l]
    cases xorOn x (own i) <;> decide
  refine ⟨⟨x,?_⟩,⟨_,_,_,diff⟩⟩
  intro e
  exact diff (congrArg _ (e.trans eq))

theorem flat_unique {ids : List V} {own : V → List Nat} {n : Nat}
    (blk : Blocks ids own n) (f : V → List Nat)
    (sub : ∀ i ∈ ids, (f i).Sublist (own i)) : (ids.flatMap f).Nodup := by
  have go : ∀ js : List V, js ⊆ ids → js.Nodup → (js.flatMap f).Nodup := by
    intro js
    induction js with
    | nil => simp
    | cons i js ih =>
      intro inc nd
      obtain ⟨hi,tail⟩ := cons_subset.mp inc
      obtain ⟨absent,nd'⟩ := nodup_cons.mp nd
      rw [flatMap_cons]
      refine nodup_append.mpr ⟨(blk.distinct i hi).sublist (sub i hi),ih tail nd',?_⟩
      intro a ha b hb e
      obtain ⟨j,hj,hb⟩ := mem_flatMap.mp hb
      subst b
      exact blk.apart i hi j (tail hj) (fun eq => absent (eq.symm ▸ hj)) a
        ((sub j (tail hj)).subset hb) ((sub i hi).subset ha)
  exact go ids (fun _ h => h) blk.unique

theorem bank_lower {P : Plan V} {n : Nat} {m : Bits} {own : V → List Nat}
    {ids : List V} (blk : Blocks ids own n) (ok : Solves P ids own n) (big : Large P n m) :
    (ids.flatMap (lost P n m own)).length ≤ P.gates.length + P.out.length := by
  apply Bank.bank _ _ _ (flat_unique blk _ (fun _ _ => filter_sublist))
  intro a ha
  obtain ⟨i,hi,mem⟩ := mem_flatMap.mp ha
  exact (required_wire blk ok big hi mem).1

end
end Cut
