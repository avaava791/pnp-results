import FullTree
import Rows
import TailMin

/- In a one-bit decomposition saturating the source lower bound,
   every gate on either side is charged to a distinct data input.
   The sensitivity witnesses need not occur at a common point. -/
namespace SupportSplit
open List Cone HalfFamily Rows

variable {n : Nat} {s : List Nat} {f : Bits → Bool} {E D : Circuit}

theorem miss_count (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (ok : Realizes n f D E) (small : D.gates.length + 1 < s.length) :
    s.length ≤ D.gates.length + (missed D s).length ∧
    ∃ x y z, eval D x y ≠ eval D x z := by
  have partition : (seen D s).length + (missed D s).length = s.length :=
    Sharing.complement_count _ _
  have l := count nd D
  have pos : 0 < (missed D s).length := by omega
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp pos)
  obtain ⟨mem,no⟩ := miss_mem.mp ha
  obtain ⟨x,hx,ax⟩ := live a mem
  have use := (transmitted ok hx ax no).2
  have lim := Bank.private_bound D (seen D s) (nd.sublist filter_sublist)
    (fun _ hy => (seen_mem.mp hy).2) use
  exact ⟨by omega,use⟩

theorem essential (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (ok : Realizes n f D E) :
    ∀ a ∈ missed D s, ∃ x ∈ cube n, eval E (flip x a) [] ≠ eval E x [] := by
  intro a ha
  obtain ⟨mem,no⟩ := miss_mem.mp ha
  obtain ⟨x,hx,ax⟩ := live a mem
  exact ⟨x,hx,(transmitted ok hx ax no).1⟩

theorem saturate (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (ok : Realizes n f D E) (tight : s.length = E.gates.length + D.gates.length + 1)
    (pos : 0 < E.gates.length) :
    (missed D s).length = E.gates.length + 1 ∧ (seen D s).length = D.gates.length := by
  have partition : (seen D s).length + (missed D s).length = s.length :=
    Sharing.complement_count _ _
  have enough := (miss_count nd live ok (by omega)).1
  have all (a) (ha : a ∈ missed D s) : Depends E a := by
    obtain ⟨x,_,d⟩ := essential live ok a ha
    exact ⟨x,[],d⟩
  have cap := Cone.bound E (missed D s) (nd.sublist filter_sublist) all
  omega

theorem partition (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (ok : Realizes n f D E) (tight : s.length = E.gates.length + D.gates.length + 1)
    (pos : 0 < E.gates.length) (a : Nat) :
    (Depends E a ↔ a ∈ missed D s) ∧ (Depends D a ↔ a ∈ seen D s) := by
  have e (b) (hb : b ∈ missed D s) : Depends E b := by
    obtain ⟨x,_,d⟩ := essential live ok b hb
    exact ⟨x,[],d⟩
  have p (b) (hb : b ∈ seen D s) := (seen_mem.mp hb).2
  obtain ⟨ec,dc⟩ := saturate nd live ok tight pos
  refine ⟨⟨?_,e a⟩,⟨?_,p a⟩⟩
  · intro ha
    apply Classical.byContradiction
    intro no
    have md : (a :: missed D s).Nodup := nodup_cons.mpr ⟨no,nd.sublist filter_sublist⟩
    have le := Cone.bound E _ md (by simp only [forall_mem_cons]; exact ⟨ha,e⟩)
    rw [length_cons] at le
    omega
  · intro ha
    apply Classical.byContradiction
    intro no
    have md : (a :: seen D s).Nodup := nodup_cons.mpr ⟨no,nd.sublist filter_sublist⟩
    have use := (miss_count nd live ok (by omega)).2
    have le := Bank.private_bound D _ md (by simp only [forall_mem_cons]; exact ⟨ha,p⟩) use
    rw [length_cons] at le
    omega

theorem children (nd : s.Nodup)
    (live : ∀ a ∈ s, ∃ x ∈ cube n, f (flip x a) ≠ f x)
    (ok : Realizes n f D E) (tight : s.length = E.gates.length + D.gates.length + 1)
    (pos : 0 < E.gates.length) :
    ∃ (U V : Circuit) (op : Bool → Bool → Bool),
      U.gates.length + V.gates.length + 1 = E.gates.length ∧
      ∀ x : Bits, eval E x [] = op (eval U x []) (eval V x []) := by
  have ec := (saturate nd live ok tight pos).1
  apply FullTree.split_root (nd.sublist filter_sublist) ec _ pos
  intro a ha
  obtain ⟨x,_,d⟩ := essential live ok a ha
  exact ⟨x,d⟩

end SupportSplit
