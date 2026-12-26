/- Correctness of the interpreter for *every* step count.
   Each descriptor denotes an actual finite-state CSLib multi-tape machine. -/
import RawMachine
import Questions

namespace MultiBridge
open Turing
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def value (p : Pos) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
def sign : Dir → SignType
  | none => .zero
  | some false => .neg
  | some true => .pos

theorem canon_iff (x y : Pos) : canon x = canon y ↔ value x = value y := by
  simp only [canon, Prod.mk.injEq, value]
  omega

theorem shift_value (p : Pos) (d : Dir) :
    value (shift p d) = value p + ((sign d).cast : ℤ) := by
  rcases d with _ | (_|_) <;> simp [sign, shift, value, SignType.cast] <;> omega

theorem move_eq {n : ℕ} (i : Fin (n + 2)) (d : Dir) :
    move n i.val d = (moveInputPos i (sign d)).val := by
  have h := val_moveInputPos_eq i (sign d)
  have he := i.isLt
  rcases d with _ | (_|_) <;> simp [sign, move, SignType.cast] at h ⊢ <;> omega

variable {k n : ℕ} {w : List Bool}
theorem input_eq {Q : Type} (z : Cfg k Bool Q w) :
    inSym w z.inputPos.val = z.inputSymbol := by
  have hi := z.inputPos.isLt
  by_cases h : z.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (.inl h)]
    simp [inSym,h]
  by_cases e : z.inputPos.val = w.length + 1
  · rw [inputSymbol_eq_none_of_boundary (.inr e)]
    simp [inSym,e]
  have b : z.inputPos.val - 1 < w.length := by omega
  rw [inputSymbolInner (z.inputPos.val - 1) (by omega) b]
  simp [inSym,h,b]

def TapeRel (t : Tape) (p : ℤ) (f : ℤ → Cell) : Prop :=
  value t.1 = p ∧ ∀ x : Pos, probe (canon x) t.2 none = f (value x)
theorem empty_rel : TapeRel empty 0 (fun _ => none) :=
  ⟨by simp [empty,value],fun _ => rfl⟩

theorem read_eq {t : Tape} {p : ℤ} {f : ℤ → Cell} (r : TapeRel t p f) :
    readCell t = f p := (r.2 t.1).trans (congrArg f r.1)

def put (f : ℤ → Cell) (p : ℤ) (v : Option Cell) : ℤ → Cell :=
  match v with
  | none => f
  | some b => Function.update f p b

theorem write_rel {t : Tape} {p : ℤ} {f : ℤ → Cell} (r : TapeRel t p f) (o : Op) :
    TapeRel (writeMove t o) (p + ((sign o.2).cast : ℤ)) (put f p o.1) := by
  refine ⟨by simp only [writeMove, shift_value, r.1], ?_⟩
  intro x
  simp only [writeMove, probe_cons, canon_iff, r.1, r.2, read_eq r]
  by_cases h : value x = p <;> cases hv : o.1 <;> simp [put,h]

theorem map_range_get {α : Type} (g : ℕ → α) (i : Fin k) (d : α) :
    ((List.range k).map g).getD i.val d = g i.val := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

def nextQ (n : ℕ) (q : ℕ) : Fin (n+1) := ⟨q%(n+1), Nat.mod_lt _ (by omega)⟩
def action (k n : ℕ) (a : Instr) : Action k Bool (Fin (n+1)) :=
  ⟨sign a.1, fun i => let u := a.2.1.getD i.val quiet
                      (u.1, sign u.2), a.2.2.1, a.2.2.2.map (nextQ n)⟩
def actual (p : Core) : MultiTapeTM p.1.1 Bool (Fin (p.1.2 + 1)) :=
  MultiTapeTM.ofTr (nextQ p.1.2 p.2.1) fun q u v =>
    action p.1.1 p.1.2 (probe (q.val,u,List.ofFn v) p.2.2 halt)

structure Rel (s : Snap) (z : Cfg k Bool (Fin (n+1)) w) : Prop where
  state : s.1 = z.state.map Fin.val
  input : s.2.1 = z.inputPos.val
  tapes : ∀ i : Fin k, TapeRel (s.2.2.1.getD i.val empty) (z.workTapePos i) (z.workTapes i)
  output : s.2.2.2 = z.output

theorem init_rel (p : Core) (w : List Bool) :
    Rel (initial p) ((actual p).initCfg w) := by
  refine ⟨rfl,?_,?_,rfl⟩
  · change 1 = (1 : Fin (w.length+2)).val
    simp
  · intro i
    simp only [initial,map_range_get]
    exact empty_rel

theorem read_all_eq {s : Snap} {z : Cfg k Bool (Fin (n+1)) w} (r : Rel s z) :
    readAll k s.2.2.1 = List.ofFn z.workTapeSymbols := by
  apply List.ext_getElem
  · simp [readAll]
  · intro i hi he
    have hi' : i < k := by simpa using he
    simpa [readAll, Cfg.workTapeSymbols] using read_eq (r.tapes ⟨i,hi'⟩)

theorem act_rel {s : Snap} {z : Cfg k Bool (Fin (n+1)) w} (r : Rel s z) (a : Instr) :
    Rel (act (k,n) w.length s a) ((action k n a).apply z) := by
  constructor
  · simp only [act, Action.apply, action, Option.map_map, Function.comp_def, nextQ]
  · simp only [act, r.input, move_eq, Action.apply, action]
  · intro i
    simp only [act, changeAll, map_range_get]
    have hr := write_rel (r.tapes i) (a.2.1.getD i.val quiet)
    cases h : (a.2.1.getD i.val quiet).1 <;> simp only [Action.apply, action, h, put] at hr ⊢ <;> exact hr
  · simp only [act, r.output, Action.apply, action]

theorem step_rel (p : Core) (s : Snap) (z : Cfg p.1.1 Bool (Fin (p.1.2+1)) w)
    (r : Rel s z) : Rel (step p w s) ((actual p).step z) := by
  cases h : z.state with
  | none =>
    rw [MultiTapeTM.step_of_halt h]
    simpa only [step, r.state, h, Option.map_none, ite_true] using r
  | some q =>
    rw [MultiTapeTM.step_of_state h]
    simp only [step, fetch, r.state, r.input, input_eq, read_all_eq r, h,
      Option.map_some, Option.getD_some, reduceCtorEq, ite_false, actual, MultiTapeTM.tr_ofTr]
    exact act_rel r _

theorem run_rel (p : Core) (w : List Bool) (t : ℕ) :
    Rel ((step p w)^[t] (initial p)) ((actual p).runFrom ((actual p).initCfg w) t) := by
  change Rel _ ((actual p).step^[t] ((actual p).initCfg w))
  induction t with
  | zero => exact init_rel p w
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_rel _ _ _ ih

theorem ok_spec (p : Desc) (w : List Bool) (b : Bool) :
    ok (result p w) b ↔ PNP.Ended
      ((actual p.1).runFrom ((actual p.1).initCfg w) (PNP.clock p.2.1 p.2.2 w.length)) b := by
  have r := run_rel p.1 w (PNP.clock p.2.1 p.2.2 w.length)
  unfold ok result
  unfold PNP.clock at r
  rw [r.state, r.output]
  simp [PNP.Ended, PNP.clock]

end MultiBridge
