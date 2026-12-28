import Std
namespace Rel
abbrev Word := List Bool
abbrev Oracle := Word → Prop
abbrev Lang := Word → Prop
abbrev Family := Oracle → Lang → Prop

def Agree (n : Nat) (a b : Oracle) := ∀ w : Word, w.length < n → (a w ↔ b w)

-- Equality side. A bit at length n may depend on all strictly shorter bits.
def Earlier (f : Oracle → Oracle) :=
  ∀ a b w, Agree w.length a b → (f a w ↔ f b w)

def iter (f : Oracle → Oracle) : Nat → Oracle
  | 0 => fun _ => False
  | n+1 => f (iter f n)

theorem stable {f : Oracle → Oracle} (hf : Earlier f) (n j : Nat) (hj : n ≤ j) :
    Agree n (iter f n) (iter f j) := by
  induction n generalizing j with
  | zero => intro w hw; omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro w hw
      exact hf _ _ w (fun v hv => ih j (by omega) v (by omega))

theorem fixed {f : Oracle → Oracle} (hf : Earlier f) : ∃ a, f a = a := by
  let a : Oracle := fun w => iter f (w.length+1) w
  refine ⟨a,?_⟩
  funext w
  apply propext
  change f a w ↔ f (iter f w.length) w
  apply hf
  intro v hv
  exact stable hf (v.length+1) w.length hv v (by omega)

-- N programs have a padded address. Deterministic programs can read it.
structure Padding (P N : Family) where
  run : Nat → Oracle → Lang
  addr : Nat → Word → Word
  inj : ∀ i x j y, addr i x = addr j y → i = j ∧ x = y
  short : ∀ i x a b, Agree (addr i x).length a b → (run i a x ↔ run i b x)
  covers : ∀ a L, N a L → ∃ i, L = run i a
  read : ∀ a i, P a (fun x => a (addr i x))
  incl : ∀ a L, P a L → N a L

variable {P N : Family}
theorem collapse (p : Padding P N) : ∃ a, P a = N a := by
  let f : Oracle → Oracle := fun a w => ∃ i x, p.addr i x = w ∧ p.run i a x
  have hf : Earlier f := by
    intro a b w e
    constructor
    · rintro ⟨i,x,rfl,h⟩
      exact ⟨i,x,rfl,(p.short i x a b e).mp h⟩
    · rintro ⟨i,x,rfl,h⟩
      exact ⟨i,x,rfl,(p.short i x a b e).mpr h⟩
  obtain ⟨a,ha⟩ := fixed hf
  refine ⟨a,?_⟩
  funext L
  apply propext
  refine ⟨p.incl a L,?_⟩
  intro h
  obtain ⟨i,rfl⟩ := p.covers a L h
  have eq : p.run i a = fun x => a (p.addr i x) := by
    funext x
    apply propext
    have bit : f a (p.addr i x) = a (p.addr i x) := congrFun ha _
    rw [← bit]
    constructor
    · exact fun hx => ⟨i,x,rfl,hx⟩
    · rintro ⟨j,y,e,hj⟩
      obtain ⟨rfl,rfl⟩ := p.inj _ _ _ _ e
      exact hj
  rw [eq]
  exact p.read a i

-- Separation side. Find a word missed by a short list, even with repeats.
def headBit (w : Word) := w.headD false

theorem splitCount (qs : List Word) :
    (qs.filter headBit).length + (qs.filter (fun w => !(headBit w))).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons w ws ih =>
    cases h : headBit w <;> simp [List.filter_cons,h] <;> omega

theorem missing (n : Nat) (qs : List Word) (h : qs.length < 2^n) :
    ∃ w : Word, w.length = n ∧ w ∉ qs := by
  induction n generalizing qs with
  | zero =>
    cases qs with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons => simp at h; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have cnt := splitCount qs
    by_cases e : (qs.filter headBit).length < 2^n
    · obtain ⟨w,hw,hn⟩ := ih ((qs.filter headBit).map List.tail) (by simpa)
      refine ⟨true::w,by simp [hw],fun mem => hn ?_⟩
      exact List.mem_map.mpr ⟨true::w,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
    · obtain ⟨w,hw,hn⟩ := ih ((qs.filter (fun v => !(headBit v))).map List.tail)
        (by rw [List.length_map]; omega)
      refine ⟨false::w,by simp [hw],fun mem => hn ?_⟩
      exact List.mem_map.mpr ⟨false::w,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩

def hit (a : Oracle) (x : Word) := ∃ w : Word, w.length = x.length ∧ a w

-- For every machine, arbitrarily far out, a trace with < 2^n queries
-- determines the answer. The queries are allowed to depend on the oracle.
structure Traces (P N : Family) where
  run : Nat → Oracle → Lang
  covers : ∀ a L, P a L → ∃ i, L = run i a
  short : ∀ i (a : Oracle) (lo : Nat), ∃ (x : Word) (qs : List Word) (m : Nat),
    lo ≤ x.length ∧ qs.length < 2^x.length ∧ (∀ v ∈ qs, v.length < m) ∧
    ∀ b : Oracle, (∀ v ∈ qs, a v ↔ b v) → (run i a x ↔ run i b x)
  guess : ∀ a, N a (hit a)

structure Stage where
  cut : Nat
  bits : Oracle
  bounded : ∀ w, bits w → w.length < cut

def Ext (s t : Stage) := s.cut ≤ t.cut ∧ Agree s.cut s.bits t.bits

theorem step (d : Traces P N) (i : Nat) (s : Stage) :
    ∃ t : Stage, Ext s t ∧ ∀ b, Agree t.cut t.bits b → hit b ≠ d.run i b := by
  obtain ⟨x,qs,m,lo,small,bound,tr⟩ := d.short i s.bits s.cut
  obtain ⟨w,hw,miss⟩ := missing x.length qs small
  let t : Stage := {
    cut := m + x.length + 1
    bits := fun v => s.bits v ∨ (v = w ∧ ¬d.run i s.bits x)
    bounded := by
      rintro v (h|⟨rfl,_⟩)
      · have := s.bounded v h; omega
      · omega }
  refine ⟨t,⟨by dsimp [t]; omega,?_⟩,?_⟩
  · intro v hv
    have ne : v ≠ w := by intro he; subst v; omega
    simp [t,ne]
  · intro b hb eq
    have same : d.run i s.bits x ↔ d.run i b x := by
      apply tr
      intro v hv
      have ne : v ≠ w := by intro he; subst v; exact miss hv
      have ev := hb v (by dsimp [t]; have := bound v hv; omega)
      simpa [t,ne] using ev
    have diag : hit b x ↔ ¬d.run i s.bits x := by
      constructor
      · rintro ⟨v,hv,bv⟩
        have tv := (hb v (by dsimp [t]; omega)).mpr bv
        rcases tv with old | add
        · have := s.bounded v old; omega
        · exact add.2
      · intro hn
        exact ⟨w,hw,(hb w (by dsimp [t]; omega)).mp (Or.inr ⟨rfl,hn⟩)⟩
    rw [eq,← same] at diag
    exact iff_not_self diag

noncomputable def seqSt (d : Traces P N) : Nat → Stage
  | 0 => ⟨0,fun _ => False,by simp⟩
  | i+1 => Classical.choose (step d i (seqSt d i))

theorem grows (d : Traces P N) (i j : Nat) (h : i ≤ j) :
    Ext (seqSt d i) (seqSt d j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _,fun _ _ => Iff.rfl⟩
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact ⟨Nat.le_refl _,fun _ _ => Iff.rfl⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have nxt : Ext (seqSt d j) (seqSt d (j+1)) :=
      (Classical.choose_spec (step d j (seqSt d j))).1
    exact ⟨Nat.le_trans a nxt.1,fun w hw =>
      (b w hw).trans (nxt.2 w (Nat.lt_of_lt_of_le hw a))⟩

theorem outside (d : Traces P N) : ∃ b, ¬ P b (hit b) := by
  let b : Oracle := fun w => ∃ i, (seqSt d i).bits w
  have limit (j : Nat) : Agree (seqSt d j).cut (seqSt d j).bits b := by
    intro w hw
    refine ⟨fun h => ⟨j,h⟩,?_⟩
    rintro ⟨i,hi⟩
    rcases Nat.le_total i j with h|h
    · exact ((grows d i j h).2 w ((seqSt d i).bounded w hi)).mp hi
    · exact ((grows d j i h).2 w hw).mpr hi
  refine ⟨b,fun mem => ?_⟩
  obtain ⟨i,hi⟩ := d.covers b _ mem
  exact (Classical.choose_spec (step d i (seqSt d i))).2 b (limit (i+1)) hi

theorem separate (d : Traces P N) : ∃ b, P b ≠ N b := by
  obtain ⟨b,h⟩ := outside d
  exact ⟨b,fun eq => h (eq.symm ▸ d.guess b)⟩

theorem both (p : Padding P N) (d : Traces P N) :
    ∃ a b, a ≠ b ∧ P a = N a ∧ P b ≠ N b := by
  obtain ⟨a,ha⟩ := collapse p
  obtain ⟨b,hb⟩ := separate d
  exact ⟨a,b,fun e => hb (e ▸ ha),ha,hb⟩

theorem sameImpossible (P N : Family) (a : Oracle) : ¬(P a = N a ∧ P a ≠ N a) :=
  fun h => h.2 h.1

-- An explicit example, NOT the polynomial-time machine classes.
namespace Example
def addr : Nat → Word → Word
  | 0,x => false::x
  | i+1,x => true::addr i x

theorem addrLen (i : Nat) (x : Word) : (addr i x).length = x.length+i+1 := by
  induction i with
  | zero => simp [addr]
  | succ i ih => simp [addr,ih]; omega

theorem injective (i : Nat) (x : Word) (j : Nat) (y : Word)
    (e : addr i x = addr j y) : i = j ∧ x = y := by
  induction i generalizing j with
  | zero => cases j <;> simp [addr] at * <;> assumption
  | succ i ih =>
    cases j with
    | zero => simp [addr] at e
    | succ j =>
      have h := ih j (by simpa [addr] using e)
      exact ⟨congrArg Nat.succ h.1,h.2⟩

def readAt (i : Nat) (a : Oracle) : Lang := fun x => a (addr i x)
def prog : Nat → Oracle → Lang
  | 0 => hit
  | i+1 => readAt i

def D : Family := fun a L => ∃ i, L = readAt i a
def E : Family := fun a L => ∃ i, L = prog i a

def pad : Padding D E where
  run := prog
  addr := addr
  inj := injective
  short := by
    intro i x a b ag
    cases i with
    | zero =>
      change hit a x ↔ hit b x
      unfold hit
      apply exists_congr
      intro w
      constructor
      · rintro ⟨h,t⟩
        exact ⟨h,(ag w (by rw [addrLen]; omega)).mp t⟩
      · rintro ⟨h,t⟩
        exact ⟨h,(ag w (by rw [addrLen]; omega)).mpr t⟩
    | succ i => exact ag (addr i x) (by rw [addrLen,addrLen]; omega)
  covers := fun _ _ h => h
  read := fun _ i => ⟨i,rfl⟩
  incl := by
    rintro a L ⟨i,rfl⟩
    exact ⟨i+1,rfl⟩

def traces : Traces D E where
  run := readAt
  covers := fun _ _ h => h
  short := by
    intro i a lo
    let x := List.replicate (lo+1) true
    have hx : x.length = lo+1 := by simp [x]
    refine ⟨x,[addr i x],(addr i x).length+1,by omega,?_,?_,?_⟩
    · rw [hx,Nat.pow_succ]
      have hp : 0 < 2^lo := Nat.pow_pos (by decide)
      simp only [List.length_cons,List.length_nil]
      omega
    · intro v hv
      simp at hv
      rw [hv]; omega
    · intro b ag
      exact ag _ (by simp)
  guess := fun _ => ⟨0,rfl⟩

theorem concrete : ∃ a b, a ≠ b ∧ D a = E a ∧ D b ≠ E b :=
  both pad traces
-- Audit: one prefix read can be nonconstant, but the two outcomes
-- already occur at particularly simple oracles.
theorem nonconstant : ∃ a L, D a L ∧ L [] ∧ ¬ L [true] := by
  let a : Oracle := fun w => w = [false]
  exact ⟨a,readAt 0 a,⟨0,rfl⟩,rfl,by change ¬ ([false,true] = [false]); decide⟩

theorem emptyEqual : D (fun _ => False) = E (fun _ => False) := by
  funext L
  apply propext
  refine ⟨pad.incl _ L,?_⟩
  rintro ⟨i,rfl⟩
  cases i with
  | zero =>
    refine ⟨0,?_⟩
    funext x
    apply propext
    simp [prog,hit,readAt]
  | succ i => exact ⟨i,rfl⟩

theorem singletonDifferent : D (fun w => w = []) ≠ E (fun w => w = []) := by
  let a : Oracle := fun w => w = []
  intro eq
  have mem : D a (hit a) := by rw [show D a = E a from eq]; exact traces.guess a
  obtain ⟨i,h⟩ := mem
  have yes : hit a [] := ⟨[],rfl,rfl⟩
  rw [h] at yes
  have len := congrArg List.length (show addr i [] = [] from yes)
  rw [addrLen] at len
  simp at len
end Example

theorem noUniformAnswer (p : Padding P N) (d : Traces P N) :
    (¬ ∀ a, P a = N a) ∧ (¬ ∀ a, P a ≠ N a) := by
  obtain ⟨a,b,_,ha,hb⟩ := both p d
  exact ⟨fun h => hb (h b),fun h => h a ha⟩

#print axioms Example.nonconstant
#print axioms Example.emptyEqual
#print axioms Example.singletonDifferent
#print axioms outside
#print axioms noUniformAnswer
#print axioms fixed
#print axioms collapse
#print axioms missing
#print axioms separate
#print axioms both
#print axioms sameImpossible
#print axioms Example.concrete
end Rel
