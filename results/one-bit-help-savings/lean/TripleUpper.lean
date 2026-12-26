import TripleSpec
import Grouped

/- Upper bounds require only nonempty lists. All circuits below are
   correct on arbitrary bit strings, even for overlapping blocks. -/
namespace TripleUpper
open List HalfFamily Cone Cut Compile TripleSpec Ports
open Aggregate (push)
variable {A B C : List Nat}

/-- A parity of m raw inputs uses m-1 gates when m is positive. -/
theorem parity {s : List Nat} (ne : s ≠ []) :
    ∃ D : Circuit, D.gates.length = s.length-1 ∧
      ∀ x m, eval D x m = xorOn x s := by
  obtain ⟨i,t,rfl⟩ := exists_cons_of_ne_nil ne
  let start : State := ⟨[],.input i,[]⟩
  let u := chain t start
  refine ⟨⟨u.gates,u.acc⟩,?_,?_⟩
  · change (chain t start).gates.length = _
    rw [(chain_size t start).1]
    simp [start]
  · intro x m
    change value (chain t start) x m = _
    rw [chain_value,xorOn,Bool.xor_comm]
    rfl

/-- Keep a wire live while extending the accumulator. -/
private theorem keep (s : State) (vs : List Nat) (w : Wire) (x m : Bits) :
    Cone.read x m (run x m (chain vs s).gates) (push vs.length w) =
      Cone.read x m (run x m s.gates) w := by
  induction vs with
  | nil => cases w <;> simp [chain,push]
  | cons i vs ih =>
    cases w with
    | gate j =>
      simp only [chain,emit,length_cons,run,push,Cone.read,Nat.succ_add,getElem?_cons_succ]
      exact ih
    | _ => rfl

/-- Use the accumulator twice, with no duplication of its gates. -/
private theorem fork (s : State) (A B : List Nat) :
    ∃ D : Circuit, D.gates.length = s.gates.length + A.length + B.length + 1 ∧
      ∀ x m, eval D x m = ((xorOn x A ^^ value s x m) && (xorOn x B ^^ value s x m)) := by
  let l := chain A s
  let u : State := ⟨l.gates,push A.length s.acc,[]⟩
  let r := chain B u
  let last : Gate := ⟨Bool.and,push B.length l.acc,r.acc⟩
  refine ⟨⟨last::r.gates,.gate 0⟩,?_,?_⟩
  · change (last::(chain B u).gates).length = _
    rw [length_cons,(chain_size B u).1]
    change (chain A s).gates.length + B.length + 1 = _
    rw [(chain_size A s).1]
  · intro x m
    have restore : value u x m = value s x m := keep s A s.acc x m
    change (Cone.read x m (run x m (chain B u).gates) (push B.length l.acc) &&
      value (chain B u) x m) = _
    rw [keep,chain_value,restore]
    change (value (chain A s) x m && _) = _
    rw [chain_value]

/-- Share the parity of the first g+1 entries of C. The decoder
    finishes C once, then extends this result along two branches. -/
theorem narrowPartial (n : Nat) (_a : A ≠ []) (_b : B ≠ []) (c : C ≠ [])
    {g : Nat} (h : g ≤ C.length-1) :
    One n (q A B C) (A.length+B.length+C.length-g) g := by
  have pos := length_pos_iff.mpr c
  have fit : g+1 ≤ C.length := by omega
  have ne : C.take (g+1) ≠ [] := length_pos_iff.mp
    (by rw [length_take_of_le fit]; omega)
  obtain ⟨E,le,ve⟩ := parity ne
  let start : State := ⟨[],.message 0,[]⟩
  let s := chain (C.drop (g+1)) start
  obtain ⟨D,ld,vd⟩ := fork s A B
  refine ⟨E,D,?_,?_,?_⟩
  · rw [le,length_take_of_le fit]
    omega
  · have ls : s.gates.length = C.length - (g+1) := by
      unfold s
      rw [(chain_size _ _).1,length_drop]
      simp [start]
    rw [ld,ls]
    omega
  · intro x _
    have ac : value s x [eval E x []] = xorOn x C := by
      rw [ve]
      unfold s
      rw [chain_value,Bool.xor_comm]
      exact (xor_append x (C.take (g+1)) (C.drop (g+1))).symm.trans
        (congrArg (xorOn x) (take_append_drop _ _))
    rw [vd,ac,q]

theorem narrow (n : Nat) (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) :
    One n (q A B C) (A.length+B.length+1) (C.length-1) := by
  have pos := length_pos_iff.mpr c
  have v := narrowPartial n a b c (Nat.le_refl _)
  rwa [show A.length+B.length+C.length-(C.length-1) = A.length+B.length+1 by omega] at v

theorem solo (n : Nat) (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) :
    TailMin.solo n (q A B C) ≤ A.length+B.length+C.length := by
  simpa using ScalarCost.bound (narrowPartial n a b c (Nat.zero_le _))

/-- Share A xor C. When it holds, B xor C is equivalent to A = B. -/
theorem wide (n : Nat) (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) :
    One n (q A B C) (A.length+B.length) (C.length+A.length-1) := by
  have pa := length_pos_iff.mpr a
  have pb := length_pos_iff.mpr b
  have pc := length_pos_iff.mpr c
  have l : C ++ A ≠ [] := length_pos_iff.mp (by rw [length_append]; omega)
  have r : A ++ B ≠ [] := length_pos_iff.mp (by rw [length_append]; omega)
  obtain ⟨E,le,ve⟩ := parity l
  obtain ⟨Y,ly,vy⟩ := parity r
  let gate : Gate := ⟨fun u v => u && !v,.message 0,Y.out⟩
  let D : Circuit := ⟨gate::Y.gates,.gate 0⟩
  refine ⟨E,D,?_,?_,?_⟩
  · exact Nat.le_of_eq (by rw [le,length_append])
  · change (gate::Y.gates).length ≤ _
    rw [length_cons,ly,length_append]
    omega
  · intro x _
    change (eval E x [] && !(eval Y x [eval E x []])) = _
    rw [ve,vy,xor_append,xor_append,q]
    cases xorOn x A <;> cases xorOn x B <;> cases xorOn x C <;> rfl

end TripleUpper
