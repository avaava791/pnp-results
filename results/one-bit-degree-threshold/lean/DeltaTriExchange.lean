import DeltaTriAnchorLower
import DeltaReduce

/- Pair permutations cost no gates. For the limit alone it suffices
   to prove the lower bound for the first two multipliers. For the
   improved finite bound there are four fixed pairs of roles. -/
namespace DeltaTriExchange
open DeltaTri (term sums)
open DeltaForm (Vec)
open DeltaTriCheck (Encodes Target)
open DeltaSpec (value)

def Lower (N H : Nat) (F : Target) (i j : Nat) : Prop :=
  ∀ C, Encodes C N i j F → H ≤ C.gates.length

def exchange (a b i : Nat) : Nat :=
  if i/2 = a then 2*b + i%2
  else if i/2 = b then 2*a + i%2
  else i

variable {a b n i j N H : Nat} {F : Target}

theorem involution (a b i : Nat) : exchange a b (exchange a b i) = i := by
  unfold exchange
  repeat' split <;> try omega

private theorem in_range (ha : a < n) (hb : b < n) (room : 2*n ≤ N) (hi : i < N) :
    exchange a b i < N := by
  unfold exchange
  repeat' split <;> try omega

theorem transfer (ha : a < n) (hb : b < n) (room : 2*n ≤ N)
    (keep : ∀ x : Vec, F (fun k => x (exchange a b k)) = F x)
    (bound : Lower N H F (exchange a b i) (exchange a b j)) :
    Lower N H F i j := by
  intro C ok
  obtain ⟨K,d,len,acts⟩ := DeltaReduce.route C N N (exchange a b) (fun _ => false)
    (fun _ h => in_range ha hb room h)
  simp only [Bool.xor_false] at acts
  rw [← len]
  apply bound
  intro x y agree same
  rw [acts,acts] at same
  have inj (s t : Nat) (e : exchange a b s = exchange a b t) : s = t := by
    rw [← involution a b s,e,involution]
  rw [← keep x,← keep y]
  apply ok
  · intro l hl li lj
    exact agree _ (in_range ha hb room hl) (fun e => li (inj _ _ e)) (fun e => lj (inj _ _ e))
  · cases d <;> simpa using same

private theorem on_pair (a b t c : Nat) (hc : c ≤ 1) (x : Vec) :
    term t c (fun k => x (exchange a b k)) =
    (if t = a then term b c x else if t = b then term a c x else term t c x) := by
  simp [term,exchange,show (2*t+c)/2=t by omega,show (2*t+c)%2=c by omega,
    show 2*t/2=t by omega,show 2*t%2=0 by omega]
  (repeat' split) <;> first | rfl | omega

private def flag (t a : Nat) (v : Bool) := if a < t then v else false

private theorem step (t a : Nat) (v : Bool) :
    flag (t+1) a v = (flag t a v ^^ (if t=a then v else false)) := by
  by_cases h : t=a
  · simp [flag,h]
  simp [flag,h,show a < t+1 ↔ a < t by omega]

theorem invariant (ha : a < n) (hb : b < n) (x : Vec) (c : Nat) (hc : c ≤ 1) :
    sums n c (fun k => x (exchange a b k)) = sums n c x := by
  let v := term a c x ^^ term b c x
  have at_t (t : Nat) :
      term t c (fun k => x (exchange a b k)) =
        (term t c x ^^ (if t=a then v else false) ^^ (if t=b then v else false)) := by
    rw [on_pair _ _ _ _ hc]
    by_cases p : t=a <;> by_cases q : t=b
    · subst t; subst b; simp [v]
    · subst t; simp [q,v]
    · subst t; simp [p,v,Bool.xor_comm,Bool.xor_left_comm]
    · simp [p,q]
  have prefix_sum (t : Nat) :
      sums t c (fun k => x (exchange a b k)) = (sums t c x ^^ flag t a v ^^ flag t b v) := by
    induction t with
    | zero => simp [flag,sums]
    | succ t ih =>
      rw [sums,sums,ih,at_t,step,step]
      simp only [Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]
  simpa [flag,ha,hb] using prefix_sum n

private theorem core (ha : a < n) (hb : b < n) :
    Lower (2*n) (3*n-1) (DeltaTri.goal n) (exchange a b i) (exchange a b j) →
    Lower (2*n) (3*n-1) (DeltaTri.goal n) i j := by
  apply transfer ha hb (Nat.le_refl _)
  intro x
  rw [DeltaTri.goal,DeltaTri.goal,invariant ha hb _ 1 (by decide),invariant ha hb _ 0 (by decide)]

private theorem offsets (ha : a < n) (hb : b < n) :
    Lower (2*n+2) (3*n+1) (DeltaTriAnchor.goal n) (exchange a b i) (exchange a b j) →
    Lower (2*n+2) (3*n+1) (DeltaTriAnchor.goal n) i j := by
  apply transfer ha hb (by omega)
  intro x
  have e (l : Nat) (hl : 2*n ≤ l) : exchange a b l = l := by
    unfold exchange
    split <;> first | omega | split <;> omega
  rw [DeltaTriAnchor.goal,DeltaTriAnchor.goal,invariant ha hb _ 1 (by decide),
    invariant ha hb _ 0 (by decide),e _ (by omega),e _ (by omega)]

private theorem first (hi : i%2 = 0) :
    exchange (i/2) 0 i = 0 := by simp [exchange,hi]

private theorem away (hi : i%2=0) (lt : i+1<j) :
    exchange (i/2) 0 j = j := by
  unfold exchange
  (repeat' split) <;> omega

private theorem next (hj : j%2=0) (lt : 0<j) :
    exchange (j/2) 1 0 = 0 ∧ exchange (j/2) 1 j = 2 := by
  simp [exchange,show 0 ≠ j/2 by omega,hj]

def FirstPair (n : Nat) := Lower (2*n) (3*n-1) (DeltaTri.goal n) 0 2

theorem pair_iff (hn : 3 ≤ n) : DeltaTri.PairBound n ↔ FirstPair n := by
  constructor
  · intro h
    exact h 0 2 (by unfold DeltaTri.Free; omega) (by unfold DeltaTri.Free; omega) (by decide)
  intro h i j hi hj lt
  obtain ⟨hi,ei⟩ := hi
  obtain ⟨hj,ej⟩ := hj
  apply core (n:=n) (i:=i) (j:=j) (a:=i/2) (b:=0) (by omega) (by omega)
  rw [first ei,away ei (by omega)]
  apply core (a:=j/2) (b:=1) (by omega) (by omega)
  obtain ⟨p,q⟩ := next ej (by omega)
  rw [p,q]
  exact h

/-- There are four representative omissions, even as n grows. -/
def FourPairs (n : Nat) : Prop :=
  let L := Lower (2*n+2) (3*n+1) (DeltaTriAnchor.goal n)
  L 0 2 ∧ L 0 (2*n) ∧ L 0 (2*n+1) ∧ L (2*n) (2*n+1)

theorem four_iff (hn : 3 ≤ n) : DeltaTriAnchor.PairBound n ↔ FourPairs n := by
  constructor
  · intro h
    have a : DeltaTriAnchor.Free n 0 := by unfold DeltaTriAnchor.Free; omega
    have b : DeltaTriAnchor.Free n 2 := by unfold DeltaTriAnchor.Free; omega
    have c : DeltaTriAnchor.Free n (2*n) := by unfold DeltaTriAnchor.Free; omega
    have d : DeltaTriAnchor.Free n (2*n+1) := by unfold DeltaTriAnchor.Free; omega
    exact ⟨h _ _ a b (by decide),h _ _ a c (by omega),h _ _ a d (by omega),
      h _ _ c d (by omega)⟩
  intro h i j hi hj lt
  obtain ⟨l,r,s,t⟩ := h
  unfold DeltaTriAnchor.Free at hi hj
  by_cases ib : i < 2*n
  · have ei : i%2 = 0 := by omega
    apply offsets (n:=n) (i:=i) (j:=j) (a:=i/2) (b:=0) (by omega) (by omega)
    rw [first ei,away ei (by omega)]
    obtain hj'|eq|eq : j<2*n ∨ j=2*n ∨ j=2*n+1 := by omega
    · have ej : j%2 = 0 := by omega
      apply offsets (a:=j/2) (b:=1) (by omega) (by omega)
      obtain ⟨p,q⟩ := next ej (by omega)
      rw [p,q]
      exact l
    · rw [eq];exact r
    · rw [eq];exact s
  · have e : i=2*n := by omega
    have d : j=2*n+1 := by omega
    rw [e,d]
    exact t

theorem first_limit (h : ∀ n, 3 ≤ n → FirstPair n) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, DeltaTri.Optimal H d ∧ d ≤ H ∧ j*(H-d) < H :=
  DeltaTri.reduced_limit (fun n hn => (pair_iff hn).mpr (h n hn)) j

theorem four_reduce (h : ∀ n, 3 ≤ n → FourPairs n) : DeltaTriAnchor.TwoOmissions :=
  DeltaTriAnchor.of_pairs (fun n hn => (four_iff hn).mpr (h n hn))

theorem four_bounds (h : ∀ n, 3 ≤ n → FourPairs n) (H : Nat) (pos : 1 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ d ≤ MaxAffine.rate H ∧ MaxAffine.rate H ≤ H ∧
      (H-d)*(H-d+12) ≤ 8*H :=
  DeltaTriAnchor.bounds (four_reduce h) H pos

end DeltaTriExchange
