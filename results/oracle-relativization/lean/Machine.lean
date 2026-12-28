import Oracle
namespace Clocked
open Rel

-- Infinite blank tape represented by two finite lists. Right includes the head.
abbrev Tape := List (Option Bool)
structure State where
  pc : Nat
  left : Tape
  right : Tape
  query : Word -- reversed
  choices : Word

def start (x c : Word) : State := ⟨0,[],x.map some,[],c⟩
inductive Action where
  | stop (accept : Bool)
  | next (s : State)
  | ask (q : Word) (yes no : State)

-- Table rows are triples (opcode, target, alternative), indexed by
-- 3 * pc + symbol, where blank, zero, one have indices 0,1,2.
abbrev Table := List Nat
def execOp (s : State) (op u v : Nat) : Action :=
  let go := {s with pc := u}
  let choice := s.choices.headD false
  let shift (b : Option Bool) := {go with left := b :: s.left, right := s.right.tail}
  let back (b : Option Bool) := {go with left := s.left.tail, right := s.left.headD none :: b :: s.right.tail}
  match op with
  | 1 => .stop true
  | 2 => .ask s.query.reverse {go with query := []} {go with pc := v, query := []}
  | 3 => .next {shift (s.right.headD none) with query := choice :: s.query, choices := s.choices.tail}
  | 4 => .next (shift none)
  | 5 => .next (shift (some false))
  | 6 => .next (shift (some true))
  | 7 => .next (back none)
  | 8 => .next (back (some false))
  | 9 => .next (back (some true))
  | 10 => .next {go with query := false :: s.query}
  | 11 => .next {go with query := true :: s.query}
  | 12 => .next {go with pc := if choice then u else v, choices := s.choices.tail}
  | _ => .stop false

def step (t : Table) (s : State) : Action :=
  let sym := match s.right.headD none with
    | none => 0 | some false => 1 | some true => 2
  let i := 3 * (3*s.pc + sym)
  let op := t.getD i 0
  let u := t.getD (i+1) 0
  let v := t.getD (i+2) 0
  execOp s op u v

-- Oracle answers are semantic. The evaluator records actual adaptive queries.
open Classical in
noncomputable def run (t : Table) (a : Oracle) : Nat → State → Bool × List Word
  | 0, _ => (false,[])
  | n+1, s =>
    match step t s with
    | .stop r => (r,[])
    | .next z => run t a n z
    | .ask q y z =>
      let out := run t a n (if a q then y else z)
      (out.1, q :: out.2)

theorem budget (t : Table) (a : Oracle) (n : Nat) (s : State) :
    (run t a n s).2.length ≤ n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split
    · simp
    · exact Nat.le.step (ih _)
    · exact Nat.succ_le_succ (ih _)

open Classical in
theorem replay (t : Table) (a b : Oracle) (n : Nat) (s : State)
    (agree : ∀ q ∈ (run t a n s).2, a q ↔ b q) :
    run t a n s = run t b n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run] at agree
    rw [run,run]
    cases e : step t s with
    | stop r => rfl
    | next z => exact ih z (by simpa only [e] using agree)
    | ask q y z =>
      simp only [e,List.mem_cons] at agree
      have he := agree q (Or.inl rfl)
      have rest := ih (if a q then y else z) (fun v hv => agree v (Or.inr hv))
      simp only [← he,rest]

-- Arbitrarily large input lengths where the explicit clock is below 2^n.
theorem square (k : Nat) (h : 5 ≤ k) : k*k < 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 4
    · subst k; decide
    have h5 : 5 ≤ k := by omega
    specialize ih h5
    have := Nat.mul_le_mul_right k h5
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem gap (d lo : Nat) : ∃ n : Nat, lo ≤ n ∧ (n+2)^d < 2^n := by
  generalize ek : d+lo+5 = k
  have hk : 5 ≤ k := by omega
  have h := square k hk
  have big := Nat.mul_le_mul_right k hk
  refine ⟨2^k,by omega,?_⟩
  have small : (k+1)*d < 2^k := by
    have m := Nat.mul_le_mul_left (k+1) (show d+1 ≤ k by omega)
    rw [Nat.mul_succ,Nat.succ_mul k k] at m
    omega
  have e : 2^k+2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
  have a := Nat.pow_le_pow_left e d
  rw [← Nat.pow_mul] at a
  exact Nat.lt_of_le_of_lt a (Nat.pow_lt_pow_of_lt (by decide) small)

-- Count all finite tables and exponents. The inverse need not run inside a machine.
def pair : Nat → Nat → Nat
  | 0, b => 2*b+1
  | a+1, b => 2*pair a b

theorem pairInj (a b c d : Nat) (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> rw [pair,pair] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => rw [pair,pair] at h; omega
    | succ c =>
      rw [pair,pair] at h
      have := ih c (by omega)
      omega

def pack : Table → Nat
  | [] => 0
  | x::xs => pair x (pack xs) + 1

theorem packInj (s t : Table) (h : pack s = pack t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [pack]
  | cons x xs ih =>
    cases t with
    | nil => simp [pack] at h
    | cons y ys =>
      simp only [pack,Nat.succ.injEq] at h
      obtain ⟨rfl,e⟩ := pairInj _ _ _ _ h
      rw [ih ys e]

structure Program where
  degree : Nat
  table : Table

def code (p : Program) := pair p.degree (pack p.table)

theorem codeInj (p q : Program) (h : code p = code q) : p = q := by
  obtain ⟨d,t⟩ := p
  obtain ⟨e,u⟩ := q
  obtain ⟨rfl,eq⟩ := pairInj d (pack t) e (pack u) h
  rw [packInj t u eq]

open Classical in
noncomputable def decode (i : Nat) : Program :=
  if h : ∃ p, code p = i then choose h else ⟨0,[]⟩

theorem decodeCode (p : Program) : decode (code p) = p := by
  have h : ∃ q, code q = code p := ⟨p,rfl⟩
  rw [decode,dif_pos h]
  exact codeInj _ _ (Classical.choose_spec h)

def accepts (p : Program) (a : Oracle) (c x : Word) :=
  (run p.table a ((x.length+2)^p.degree) (start x c)).1 = true
def Det : Family := fun a L => ∃ p, L = accepts p a []
-- Programs can disable the choice tape. With it enabled, acceptance
-- means that some finite choice sequence makes the program accept.
def NonDet : Family := fun a L => ∃ p, ∃ enabled : Bool,
  L = fun x => ∃ c : Word, accepts p a (if enabled then c else []) x

theorem inclusion (a : Oracle) (L : Lang) (h : Det a L) : NonDet a L := by
  obtain ⟨p,rfl⟩ := h
  refine ⟨p,false,?_⟩
  funext x
  exact propext ⟨fun hx => ⟨[],hx⟩,fun ⟨_,hx⟩ => hx⟩

-- Queries may repeat. An explicit finite bound suffices for freezing a stage.
def limit : List Word → Nat
  | [] => 0
  | w::ws => w.length+1+limit ws

theorem below (qs : List Word) (w : Word) (mem : w ∈ qs) : w.length < limit qs := by
  induction qs with
  | nil => simp at mem
  | cons v vs ih =>
    rw [limit]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · specialize ih h; omega

-- State 0: on blank, query and branch to pc 1 (yes) or 2 (no).
-- Otherwise guess a bit, push it, move right and loop. 1 accepts, 2 rejects.
def witness : Program := ⟨1,[2,1,2, 3,0,0, 3,0,0, 1,0,0]⟩

def picks : Nat → Word → Word
  | 0, _ => []
  | n+1, c => c.headD false :: picks n c.tail

theorem picksLen (n : Nat) (c : Word) : (picks n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [picks,ih]

theorem picksSelf (w : Word) : picks w.length w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [picks,ih]

open Classical in
theorem witnessRun (a : Oracle) (x c q : Word) (l : Tape) :
    (run witness.table a (x.length+2) ⟨0,l,x.map some,q,c⟩).1 = true ↔
      a (q.reverse ++ picks x.length c) := by
  induction x generalizing c q l with
  | nil =>
    change (run witness.table a 1 (if a q.reverse then
      (⟨1,l,[],[],c⟩ : State) else ⟨2,l,[],[],c⟩)).1 = true ↔ _
    simp only [List.length_nil,picks,List.append_nil]
    by_cases e : a q.reverse
    · rw [if_pos e]; exact iff_of_true rfl e
    · rw [if_neg e]; exact iff_of_false (by change ¬(false = true); decide) e
  | cons b bs ih =>
    have aux := ih c.tail (c.headD false :: q) (some b :: l)
    rw [List.reverse_cons,List.append_assoc] at aux
    cases b <;> exact aux

theorem hitIn (a : Oracle) : NonDet a (hit a) := by
  refine ⟨witness,true,?_⟩
  funext x
  apply propext
  have spec (c : Word) : accepts witness a c x ↔ a (picks x.length c) := by
    unfold accepts
    change (run witness.table a ((x.length+2)^1) (start x c)).1 = true ↔ _
    rw [Nat.pow_one]
    exact witnessRun a x c [] []
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨w,(spec w).mpr ?_⟩
    rw [← hw,picksSelf]
    exact h
  · rintro ⟨c,h⟩
    exact ⟨_,picksLen _ c,(spec c).mp h⟩

noncomputable def traces : Traces Det NonDet where
  run := fun i a => accepts (decode i) a []
  covers := by
    rintro a L ⟨p,rfl⟩
    exact ⟨code p, by simp only [decodeCode]⟩
  short := by
    intro i a lo
    let p := decode i
    obtain ⟨n,hn,small⟩ := gap p.degree lo
    let x := List.replicate n false
    have hx : x.length = n := by simp [x]
    let steps := (x.length+2)^p.degree
    let qs := (run p.table a steps (start x [])).2
    refine ⟨x,qs,limit qs,by omega,?_,below qs,?_⟩
    · apply Nat.lt_of_le_of_lt (budget _ _ _ _)
      dsimp only [steps]
      rw [hx]
      exact small
    · intro b hb
      change accepts p a [] x ↔ accepts p b [] x
      unfold accepts
      rw [replay p.table a b _ _ hb]
  guess := hitIn

theorem strict : ∃ b, (∀ L, Det b L → NonDet b L) ∧
    NonDet b (hit b) ∧ ¬ Det b (hit b) := by
  obtain ⟨b,h⟩ := Rel.outside traces
  exact ⟨b,inclusion b,hitIn b,h⟩

theorem separation : ∃ b, Det b ≠ NonDet b := Rel.separate traces
#print axioms budget
#print axioms replay
#print axioms gap
#print axioms hitIn
#print axioms traces
#print axioms strict
#print axioms separation
end Clocked
