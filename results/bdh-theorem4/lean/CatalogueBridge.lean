/- Every program of the earlier catalogue is represented, with no
   restrictions on number of states, clock parameters or work tapes. -/
import MachineSemantics

namespace MultiBridge
open Turing
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def encodeDir : SignType → Dir
  | .zero => none
  | .neg => some false
  | .pos => some true
@[simp] theorem sign_encode (d : SignType) : sign (encodeDir d) = d := by cases d <;> rfl

variable {k n : ℕ}
@[simp] theorem next_val (q : Fin (n+1)) : nextQ n q.val = q := by
  exact Fin.ext (Nat.mod_eq_of_lt q.isLt)

def instrOf (a : Action k Bool (Fin (n+1))) : Instr :=
  (encodeDir a.inputTape, List.ofFn (fun i => ((a.workTapes i).1, encodeDir (a.workTapes i).2)),
   a.output, a.state.map Fin.val)
theorem action_instr (a : Action k Bool (Fin (n+1))) : action k n (instrOf a) = a := by
  have h (s : Option (Fin (n+1))) : (s.map Fin.val).map (nextQ n) = s := by
    cases s <;> simp
  cases a with
  | mk i t b s =>
    simp only [action, instrOf, sign_encode, h]
    congr 1
    funext x
    simp [List.getD_eq_getElem?_getD, x.isLt]

def keyOf (x : PNP.Read k (n+1)) : Key := (x.1.val, x.2.1, List.ofFn x.2.2)
theorem key_inj : Function.Injective (keyOf (k := k) (n := n)) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  simp only [keyOf, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext h.2.1 (List.ofFn_injective h.2.2))

def rulesOf (t : PNP.Table k (n+1)) : Rules :=
  t.map fun y => (keyOf y.1,instrOf y.2)
theorem lookup_agrees (t : PNP.Table k (n+1)) (x : PNP.Read k (n+1)) :
    action k n (probe (keyOf x) (rulesOf t) halt) = PNP.lookup t x := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨a,b⟩ := y
    simp only [rulesOf, List.map_cons, probe_cons, key_inj.eq_iff, PNP.lookup]
    by_cases hx : x = a
    · simp [hx, action_instr]
    · simp only [hx, ite_false]
      exact ih

def coreOf (u : Fin (n+1)) (t : PNP.Table k (n+1)) : Core := ((k,n),u.val,rulesOf t)
theorem machine_eq (u : Fin (n+1)) (t : PNP.Table k (n+1)) :
    actual (coreOf u t) = PNP.machine u t := by
  simp only [actual, coreOf, PNP.machine, next_val]
  congr 1
  funext q a w
  exact lookup_agrees t (q,a,w)

theorem check_eq (u : Fin (n+1)) (t : PNP.Table k (n+1)) (c d : ℕ) (φ : PNP.Formula) :
    ok (result (coreOf u t,c,d) (PNP.encodeCNF φ)) (PNP.satBit φ) ↔
      PNP.check ⟨k,n+1,u,t,c,d⟩ φ = true := by
  rw [ok_spec, PNP.check_spec]
  simp only [machine_eq]
  rfl

def fail (m : ℕ) (φ : PNP.Formula) : Prop :=
  ¬ ok (result (desc m) (PNP.encodeCNF φ)) (PNP.satBit φ)

theorem catalogue_exact : PNP.Statement ↔ ∃ m, ∀ φ, ¬ fail m φ := by
  rw [PNP.statement_iff]
  constructor
  · intro h
    obtain ⟨⟨k,n,u,t,c,d⟩,hw⟩ := PNP.table_form.mp h
    cases n with
    | zero => exact Fin.elim0 u
    | succ n =>
      refine ⟨Encodable.encode ((coreOf u t,c,d) : Desc), fun φ => ?_⟩
      rw [fail, desc_onto, check_eq]
      exact not_not.mpr (hw φ)
  · rintro ⟨m,h⟩
    let p := desc m
    refine PNP.clock_form.mpr ⟨p.1.1.1, Fin (p.1.1.2 + 1), inferInstance, actual p.1,
      p.2.1, p.2.2, fun φ => ?_⟩
    exact (ok_spec p (PNP.encodeCNF φ) (PNP.satBit φ)).mp (not_not.mp (h φ))

end MultiBridge
