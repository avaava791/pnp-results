import Padding

/-!
# Computable oracles for both outcomes

`Padding.lean` and `Machine.lean` obtain the two oracles through `Classical.choose`
(the fixed point, the stage sequence and `decode`). Here both oracles are ordinary
Lean definitions without `noncomputable`, and the two outcomes are proved again for
these particular definitions.

"Computable" means: a total Lean program `Word → Bool`, accepted by the compiler, whose
definition does not depend on `Classical.choice` (checked with `#print axioms`). The
correspondence with Mathlib's `Computable` / `ComputablePred` is not proved here.
-/

namespace Clocked.Comp
open Rel Clocked Clocked.Pad

/-! ## Bool-valued oracles and a computable evaluator -/

def toO (g : Word → Bool) : Oracle := fun w => g w = true

def runB (t : Table) (g : Word → Bool) : Nat → State → Bool × List Word
  | 0, _ => (false,[])
  | n+1, s =>
    match step t s with
    | .stop r => (r,[])
    | .next z => runB t g n z
    | .ask q y z =>
      let out := runB t g n (if g q then y else z)
      (out.1, q :: out.2)

theorem runEq (t : Table) (g : Word → Bool) (n : Nat) (s : State) :
    run t (toO g) n s = runB t g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,runB]
    cases step t s with
    | stop r => rfl
    | next z => exact ih z
    | ask q y z =>
      by_cases h : g q = true
      · simp only [toO,h,if_true,ih]
      · have h' : g q = false := by simpa using h
        simp only [toO,h',if_false,ih]

def acceptsB (p : Program) (g : Word → Bool) (c x : Word) : Bool :=
  (runB p.table g ((x.length+2)^p.degree) (start x c)).1

theorem acceptsEq (p : Program) (g : Word → Bool) (c x : Word) :
    accepts p (toO g) c x ↔ acceptsB p g c x = true := by
  unfold accepts acceptsB
  rw [runEq]

/-! ## A computable inverse of `code` -/

def unpair (n : Nat) : Nat × Nat :=
  if n = 0 then (0,0)
  else if n % 2 = 1 then (0, n/2)
  else let r := unpair (n/2); (r.1+1, r.2)
termination_by n
decreasing_by omega

theorem pairPos (a b : Nat) : 0 < pair a b := by
  induction a with
  | zero => simp [pair]
  | succ a ih => simp only [pair]; omega

theorem unpairPair (a b : Nat) : unpair (pair a b) = (a,b) := by
  induction a with
  | zero =>
    rw [unpair]
    simp only [pair]
    rw [if_neg (by omega),if_pos (by omega)]
    congr 2; omega
  | succ a ih =>
    have hp := pairPos a b
    rw [unpair]
    simp only [pair]
    rw [if_neg (by omega),if_neg (by omega)]
    rw [show 2 * pair a b / 2 = pair a b by omega,ih]

theorem unpairLe (m : Nat) : (unpair m).2 ≤ m := by
  rw [unpair]
  by_cases h0 : m = 0
  · rw [if_pos h0]; simp
  · rw [if_neg h0]
    by_cases h1 : m % 2 = 1
    · rw [if_pos h1]; dsimp only; omega
    · rw [if_neg h1]
      have := unpairLe (m/2)
      dsimp only; omega
termination_by m
decreasing_by omega

def unpack (n : Nat) : Table :=
  if h : n = 0 then [] else
    (unpair (n-1)).1 :: unpack (unpair (n-1)).2
termination_by n
decreasing_by have := unpairLe (n-1); omega

theorem unpackPack (t : Table) : unpack (pack t) = t := by
  induction t with
  | nil => rw [unpack]; simp [pack]
  | cons x xs ih =>
    rw [unpack]
    simp only [pack]
    rw [dif_neg (by omega),Nat.add_sub_cancel,unpairPair]
    simp only [ih]

def decodeC (i : Nat) : Program :=
  ⟨(unpair i).1, unpack (unpair i).2⟩

theorem decodeCode (p : Program) : decodeC (code p) = p := by
  obtain ⟨d,t⟩ := p
  simp only [decodeC,code,unpairPair,unpackPack]

/-! ## Choice strings only matter up to the clock -/

theorem picksSucc (n : Nat) (c d : Word) (h : picks (n+1) c = picks (n+1) d) :
    c.headD false = d.headD false ∧ picks n c.tail = picks n d.tail := by
  simp only [picks,List.cons.injEq] at h
  exact h

theorem picksPrefix (n : Nat) (c d : Word) (h : picks (n+1) c = picks (n+1) d) :
    picks n c = picks n d := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1,h2⟩ := picksSucc _ _ _ h
    simp only [picks,h1,ih _ _ h2]

theorem picksPicks (n : Nat) (c : Word) : picks n (picks n c) = picks n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [picks,List.headD_cons,List.tail_cons,ih]

-- Two states that differ only in their choice strings.
def same (s z : State) : Prop :=
  s.pc = z.pc ∧ s.left = z.left ∧ s.right = z.right ∧ s.query = z.query

def ActRel (n : Nat) : Action → Action → Prop
  | .stop r, .stop r' => r = r'
  | .next u, .next u' => same u u' ∧ picks n u.choices = picks n u'.choices
  | .ask q y w, .ask q' y' w' => q = q' ∧ same y y' ∧ same w w' ∧
      picks n y.choices = picks n y'.choices ∧ picks n w.choices = picks n w'.choices
  | _, _ => False

theorem sameExec (n pc : Nat) (l r : Tape) (q c c' : Word)
    (hc : picks (n+1) c = picks (n+1) c') (op u v : Nat) :
    ActRel n (execOp ⟨pc,l,r,q,c⟩ op u v) (execOp ⟨pc,l,r,q,c'⟩ op u v) := by
  obtain ⟨c1,c2⟩ := picksSucc _ _ _ hc
  have p := picksPrefix _ _ _ hc
  simp only [List.headD] at c1
  rcases op with _|_|_|_|_|_|_|_|_|_|_|_|_|k
  all_goals simp_all [execOp,ActRel,same,List.headD]

theorem sameStep (t : Table) (s z : State) (h : same s z) (n : Nat)
    (hc : picks (n+1) s.choices = picks (n+1) z.choices) :
    ActRel n (step t s) (step t z) := by
  obtain ⟨s1,s2,s3,s4⟩ := h
  obtain ⟨pc,l,r,q,c⟩ := s
  obtain ⟨pc',l',r',q',c'⟩ := z
  simp only at s1 s2 s3 s4 hc
  subst s1 s2 s3 s4
  exact sameExec _ _ _ _ _ _ _ hc _ _ _

theorem runChoices (t : Table) (a : Oracle) (n : Nat) (s z : State) (h : same s z)
    (hc : picks n s.choices = picks n z.choices) : run t a n s = run t a n z := by
  induction n generalizing s z with
  | zero => rfl
  | succ n ih =>
    have k := sameStep t s z h n hc
    rw [run,run]
    revert k
    cases step t s <;> cases step t z <;> intro k <;> simp only [ActRel] at k
    · rw [k]
    · exact ih _ _ k.1 k.2
    · obtain ⟨rfl,k1,k2,k3,k4⟩ := k
      simp only
      split
      · rw [ih _ _ k1 k3]
      · rw [ih _ _ k2 k4]

theorem acceptsPicks (p : Program) (a : Oracle) (c x : Word) :
    accepts p a c x ↔ accepts p a (picks ((x.length+2)^p.degree) c) x := by
  unfold accepts
  rw [runChoices p.table a _ (start x c) (start x (picks ((x.length+2)^p.degree) c))
    ⟨rfl,rfl,rfl,rfl⟩ (picksPicks _ c).symm]

/-! ## Finite word lists -/

def allLen : Nat → List Word
  | 0 => [[]]
  | n+1 => (allLen n).bind (fun w => [false::w, true::w])

theorem memAllLen (n : Nat) (w : Word) : w ∈ allLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [allLen]
  | succ n ih =>
    simp only [allLen,List.mem_bind,List.mem_cons,List.mem_singleton,List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨v,hv,rfl|rfl⟩ <;> simp [(ih v).mp hv]
    · intro h
      cases w with
      | nil => simp at h
      | cons b bs =>
        refine ⟨bs,(ih bs).mpr (by simpa using h),?_⟩
        cases b <;> simp

def upTo (n : Nat) : List Word := (List.range (n+1)).bind allLen

theorem memUpTo (n : Nat) (w : Word) : w ∈ upTo n ↔ w.length ≤ n := by
  simp only [upTo,List.mem_bind,List.mem_range,memAllLen]
  constructor
  · rintro ⟨m,hm,rfl⟩; omega
  · intro h; exact ⟨w.length,by omega,rfl⟩

theorem picksMem (n : Nat) (c : Word) : picks n c ∈ allLen n :=
  (memAllLen _ _).mpr (picksLen n c)

/-! ## The equality oracle `oracleA` -/

def programC (i : Nat) : Program := decodeC (i/2)
def languageC (i : Nat) (a : Oracle) (x : Word) :=
  ∃ c : Word, accepts (programC i) a (if enabled i then c else []) x
def addressC (i : Nat) (x : Word) := addr i (programC i).degree x

theorem enumerateC (a : Oracle) (L : Lang) (h : NonDet a L) : ∃ i, L = languageC i a := by
  obtain ⟨p,e,rfl⟩ := h
  let i := 2*code p + (if e then 1 else 0)
  have hd : i / 2 = code p := by dsimp [i]; split <;> omega
  have he : enabled i = e := by
    cases e <;> simp [enabled,i] <;> omega
  refine ⟨i,?_⟩
  funext x
  simp only [languageC,programC,hd,decodeCode,he]

theorem longC (i : Nat) (x : Word) :
    (x.length+2)^(programC i).degree ≤ (addressC i x).length := by
  have e := enough (programC i).degree (x.length+2)
  simp only [addressC,addr,List.length_append,List.length_replicate,size]
  rw [show x.length+((programC i).degree+2) = x.length+2+(programC i).degree by omega]
  omega

theorem localRunC (i : Nat) (x : Word) (a b : Oracle)
    (h : Agree (addressC i x).length a b) : languageC i a x ↔ languageC i b x := by
  unfold languageC
  apply exists_congr
  intro c
  let p := programC i
  let s := start x (if enabled i then c else [])
  have r := replay p.table a b ((x.length+2)^p.degree) s (by
    intro q hq
    apply h
    have e := lengthBound _ _ _ _ _ hq
    have h0 : s.query.length = 0 := rfl
    rw [h0,Nat.zero_add] at e
    exact Nat.lt_of_lt_of_le e (longC i x))
  exact iff_of_eq (congrArg (fun z : Bool × List Word => z.1 = true) r)

def paddingC : Padding Det NonDet where
  run := languageC
  addr := addressC
  inj := by
    intro i x j y h
    simp only [addressC,addr,List.append_assoc] at h
    have e := stripTag _ _ _ _ h
    exact ⟨e.1,stripBody _ _ _ _ e.2⟩
  short := localRunC
  covers := enumerateC
  read := fun a i => reader i (programC i).degree a
  incl := inclusion

-- `Rel.collapse`, for a given fixed point instead of the one from `Rel.fixed`.
theorem collapseAt {P N : Family} (p : Padding P N) (a : Oracle)
    (ha : (fun w => ∃ i x, p.addr i x = w ∧ p.run i a x) = a) : P a = N a := by
  funext L
  apply propext
  refine ⟨p.incl a L,?_⟩
  intro h
  obtain ⟨i,rfl⟩ := p.covers a L h
  have eq : p.run i a = fun x => a (p.addr i x) := by
    funext x
    apply propext
    have bit := congrFun ha (p.addr i x)
    rw [← bit]
    constructor
    · exact fun hx => ⟨i,x,rfl,hx⟩
    · rintro ⟨j,y,e,hj⟩
      obtain ⟨rfl,rfl⟩ := p.inj _ _ _ _ e
      exact hj
  rw [eq]
  exact p.read a i

def fC (a : Oracle) (w : Word) : Prop := ∃ i x, addressC i x = w ∧ languageC i a x

theorem earlierC : Earlier fC := by
  intro a b w e
  constructor
  · rintro ⟨i,x,rfl,h⟩
    exact ⟨i,x,rfl,(localRunC i x a b e).mp h⟩
  · rintro ⟨i,x,rfl,h⟩
    exact ⟨i,x,rfl,(localRunC i x a b e).mpr h⟩

def languageB (i : Nat) (g : Word → Bool) (x : Word) : Bool :=
  if enabled i then
    (allLen ((x.length+2)^(programC i).degree)).any (fun c => acceptsB (programC i) g c x)
  else acceptsB (programC i) g [] x

theorem languageSpec (i : Nat) (g : Word → Bool) (x : Word) :
    languageC i (toO g) x ↔ languageB i g x = true := by
  unfold languageC languageB
  cases enabled i with
  | false =>
    simp only [if_false,Bool.false_eq_true]
    rw [← acceptsEq]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨[],h⟩⟩
  | true =>
    simp only [if_true,List.any_eq_true,← acceptsEq]
    constructor
    · rintro ⟨c,h⟩
      exact ⟨_,picksMem _ c,(acceptsPicks _ _ c x).mp h⟩
    · rintro ⟨c,_,h⟩
      exact ⟨c,h⟩

theorem tagLen (i : Nat) : (tagWord i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tagWord,ih]

theorem bodyLen (x : Word) : (body x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [body,ih]; omega

theorem addressLen (i : Nat) (x : Word) :
    i+1 ≤ (addressC i x).length ∧ x.length ≤ (addressC i x).length := by
  simp only [addressC,addr,List.length_append,tagLen,bodyLen]
  omega

def decF (g : Word → Bool) (w : Word) : Bool :=
  (List.range (w.length+1)).any fun i =>
    (upTo w.length).any fun x => decide (addressC i x = w) && languageB i g x

theorem decSpec (g : Word → Bool) (w : Word) : decF g w = true ↔ fC (toO g) w := by
  simp only [decF,fC,List.any_eq_true,List.mem_range,memUpTo,Bool.and_eq_true,
    decide_eq_true_eq,languageSpec]
  constructor
  · rintro ⟨i,_,x,_,e,h⟩
    exact ⟨i,x,e,h⟩
  · rintro ⟨i,x,rfl,h⟩
    have := addressLen i x
    exact ⟨i,by omega,x,this.2,rfl,h⟩

/-- The equality oracle, by recursion on the length of the word. -/
def oracleA (w : Word) : Bool :=
  decF (fun q => if q.length < w.length then oracleA q else false) w
termination_by w.length
decreasing_by simp_wf; assumption

theorem oracleAFixed : fC (toO oracleA) = toO oracleA := by
  funext w
  apply propext
  have unfold : oracleA w =
      decF (fun q => if q.length < w.length then oracleA q else false) w := by
    rw [oracleA]
  change fC (toO oracleA) w ↔ oracleA w = true
  rw [unfold,decSpec]
  apply earlierC
  intro q hq
  simp only [toO,if_pos hq]

theorem equalityC : Det (toO oracleA) = NonDet (toO oracleA) :=
  collapseAt paddingC (toO oracleA) oracleAFixed

/-! ## The separation oracle `oracleB` -/

def firstMissing (n : Nat) (qs : List Word) : Word :=
  ((allLen n).find? (fun w => !(decide (w ∈ qs)))).getD (List.replicate n false)

theorem firstMissingSpec (n : Nat) (qs : List Word) (h : qs.length < 2^n) :
    (firstMissing n qs).length = n ∧ firstMissing n qs ∉ qs := by
  obtain ⟨w,hw,miss⟩ := missing n qs h
  unfold firstMissing
  cases e : (allLen n).find? (fun w => !(decide (w ∈ qs))) with
  | none =>
    have := List.find?_eq_none.mp e w ((memAllLen _ _).mpr hw)
    simp [miss] at this
  | some v =>
    have hv := List.find?_some e
    have mv := List.mem_of_find?_eq_some e
    simp only [Option.getD_some]
    refine ⟨(memAllLen _ _).mp mv,?_⟩
    simpa using hv

structure CStage where
  cut : Nat
  bits : Word → Bool

def width (d lo : Nat) : Nat := 2^(d+lo+5)

def nextC (i : Nat) (s : CStage) : CStage :=
  let p := decodeC i
  let n := width p.degree s.cut
  let out := runB p.table s.bits ((n+2)^p.degree) (start (List.replicate n false) [])
  let w := firstMissing n out.2
  ⟨limit out.2 + n + 1, fun v => s.bits v || (decide (v = w) && !out.1)⟩

def seqC : Nat → CStage
  | 0 => ⟨0,fun _ => false⟩
  | i+1 => nextC i (seqC i)

/-- The separation oracle: stage `|w|+1` already decides `w`. -/
def oracleB (w : Word) : Bool := (seqC (w.length+1)).bits w

theorem gapAt (d lo : Nat) : lo ≤ width d lo ∧ (width d lo+2)^d < 2^(width d lo) := by
  generalize ek : d+lo+5 = k
  have hw : width d lo = 2^k := by rw [width,ek]
  rw [hw]
  have hk : 5 ≤ k := by omega
  have h := square k hk
  have big := Nat.mul_le_mul_right k hk
  refine ⟨by omega,?_⟩
  have small : (k+1)*d < 2^k := by
    have m := Nat.mul_le_mul_left (k+1) (show d+1 ≤ k by omega)
    rw [Nat.mul_succ,Nat.succ_mul k k] at m
    omega
  have e : 2^k+2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
  have a := Nat.pow_le_pow_left e d
  rw [← Nat.pow_mul] at a
  exact Nat.lt_of_le_of_lt a (Nat.pow_lt_pow_of_lt (by decide) small)

def Bounded (s : CStage) := ∀ w, s.bits w = true → w.length < s.cut
def ExtC (s t : CStage) := s.cut ≤ t.cut ∧ ∀ w, w.length < s.cut → s.bits w = t.bits w

theorem nextFacts (i : Nat) (s : CStage) (hs : Bounded s) :
    Bounded (nextC i s) ∧ ExtC s (nextC i s) ∧ s.cut+1 ≤ (nextC i s).cut ∧
    ∀ b : Oracle, Agree (nextC i s).cut (toO (nextC i s).bits) b →
      hit b ≠ accepts (decodeC i) b [] := by
  let p := decodeC i
  obtain ⟨n,hn⟩ : ∃ n, n = width p.degree s.cut := ⟨_,rfl⟩
  let x := List.replicate n false
  let out := runB p.table s.bits ((n+2)^p.degree) (start x [])
  let qs := out.2
  let w := firstMissing n qs
  have hx : x.length = n := by simp [x]
  obtain ⟨lo,small⟩ := gapAt p.degree s.cut
  rw [← hn] at lo small
  have hq : qs = (run p.table (toO s.bits) ((x.length+2)^p.degree) (start x [])).2 := by
    rw [runEq,hx]
  have fewer : qs.length < 2^n := by
    rw [hq]
    exact Nat.lt_of_le_of_lt (budget _ _ _ _) (by rw [hx]; exact small)
  obtain ⟨hw,miss⟩ := firstMissingSpec n qs fewer
  replace hw : w.length = n := hw
  replace miss : w ∉ qs := miss
  have bitsEq (v : Word) : (nextC i s).bits v = (s.bits v || (decide (v = w) && !out.1)) := by
    subst hn; rfl
  have cutEq : (nextC i s).cut = limit qs + n + 1 := by subst hn; rfl
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro v hv
    rw [bitsEq] at hv
    rw [cutEq]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
    rcases hv with h|⟨rfl,_⟩
    · have := hs v h; omega
    · omega
  · rw [cutEq]; omega
  · intro v hv
    have ne : v ≠ w := by intro e; subst e; omega
    rw [bitsEq]; simp [ne]
  · rw [cutEq]; omega
  · intro b hb eq
    have acc : accepts p (toO s.bits) [] x ↔ out.1 = true := by
      rw [acceptsEq]; unfold acceptsB; rw [hx]
    have same : accepts p (toO s.bits) [] x ↔ accepts p b [] x := by
      unfold accepts
      rw [replay p.table (toO s.bits) b _ _ ?_]
      intro v hv
      rw [← hq] at hv
      have ne : v ≠ w := by intro e; subst e; exact miss hv
      have ev := hb v (by rw [cutEq]; have := below qs v hv; omega)
      simp only [toO,bitsEq,ne,decide_False,Bool.false_and,Bool.or_false] at ev
      exact ev
    have diag : hit b x ↔ out.1 = false := by
      constructor
      · rintro ⟨v,hv,bv⟩
        have tv := (hb v (by rw [cutEq,hv,hx]; omega)).mpr bv
        simp only [toO,bitsEq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true'] at tv
        rcases tv with old|⟨_,add⟩
        · have := hs v old; omega
        · exact add
      · intro hn
        refine ⟨w,by rw [hw,hx],(hb w (by rw [cutEq]; omega)).mp ?_⟩
        simp [toO,bitsEq,hn]
    rw [eq,← same,acc] at diag
    cases out.1 <;> simp at diag

theorem seqFacts (i : Nat) : Bounded (seqC i) ∧ i ≤ (seqC i).cut := by
  induction i with
  | zero => exact ⟨fun _ h => by simp [seqC] at h,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨b,_,_,_⟩ := nextFacts i (seqC i) ih.1
    exact ⟨b,by have := ih.2; simp only [seqC]; omega⟩

theorem growsC (i j : Nat) (h : i ≤ j) : ExtC (seqC i) (seqC j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have nxt := (nextFacts j (seqC j) (seqFacts j).1).2.1
    exact ⟨Nat.le_trans a nxt.1,fun w hw =>
      (b w hw).trans (nxt.2 w (Nat.lt_of_lt_of_le hw a))⟩

theorem limitB (j : Nat) : Agree (seqC j).cut (toO (seqC j).bits) (toO oracleB) := by
  intro w hw
  change (seqC j).bits w = true ↔ (seqC (w.length+1)).bits w = true
  rcases Nat.le_total j (w.length+1) with h|h
  · rw [(growsC _ _ h).2 w hw]
  · have := (seqFacts (w.length+1)).2
    rw [(growsC _ _ h).2 w (by omega)]

theorem outsideB : ¬ Det (toO oracleB) (hit (toO oracleB)) := by
  rintro ⟨p,hp⟩
  have d := (nextFacts (code p) (seqC (code p)) (seqFacts _).1).2.2.2
  rw [decodeCode] at d
  exact d (toO oracleB) (limitB (code p+1)) hp

theorem separationC : Det (toO oracleB) ≠ NonDet (toO oracleB) :=
  fun eq => outsideB (eq.symm ▸ hitIn (toO oracleB))

theorem twoComputable :
    toO oracleA ≠ toO oracleB ∧
    Det (toO oracleA) = NonDet (toO oracleA) ∧
    Det (toO oracleB) ≠ NonDet (toO oracleB) :=
  ⟨fun e => separationC (e ▸ equalityC),equalityC,separationC⟩

#print axioms runEq
#print axioms decodeCode
#print axioms runChoices
#print axioms languageSpec
#print axioms decSpec
#print axioms oracleA
#print axioms oracleAFixed
#print axioms equalityC
#print axioms oracleB
#print axioms outsideB
#print axioms separationC
#print axioms twoComputable
end Clocked.Comp
