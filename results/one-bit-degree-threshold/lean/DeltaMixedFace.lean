import DeltaMixedDefs
import DeltaRank

/- On the face b=1 the score isolates one point of the hidden square.
   A shift of the inputs preserving the encoder up to complementation
   must preserve the partition of this face. -/
namespace DeltaMixed
open DeltaForm DeltaSpec Cone

private theorem exchange : ∀ a b c : Bool,
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide +kernel

theorem sum_agree (n c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i < 3*n, x i = y i) :
    sum n c x = sum n c y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,ih fun i hi => h i (by omega)]
    rw [term,term,h (3*n) (by omega),h (3*n+c) (by omega)]

theorem sum_diff {n j : Nat} (hj : j < n) (c : Nat) (hc : c ≤ 2) (x y : Vec)
    (h : ∀ i, i < 3*j ∨ 3*j+2 < i → x i = y i) :
    (sum n c x ^^ sum n c y) = (term j c x ^^ term j c y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases e : j = n
    · subst j
      rw [sum_agree n c hc x y (fun i hi => h i (.inl hi))]
      exact (by decide +kernel : ∀ a b c : Bool,
        ((c ^^ a) ^^ (c ^^ b)) = (a ^^ b)) _ _ _
    · have step : term n c x = term n c y := by
        rw [term,term,h (3*n) (.inr (by omega)),h (3*n+c) (.inr (by omega))]
      rw [step,exchange,ih (by omega)]

private def add (x d : Vec) : Vec := fun i => x i ^^ d i

private theorem sum_period {t : Nat} (d : Vec) (c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (e : Bool) (h : ∀ z : Vec, sum t c (add z d) = (sum t c z ^^ e)) :
    ∀ j < t, d (3*j) = false ∧ d (3*j+c) = false := by
  intro j hj
  let O : Vec := fun _ => false
  have test (a b : Bool) : (((a ^^ d (3*j)) && (b ^^ d (3*j+c))) ^^
      (d (3*j) && d (3*j+c))) = (a && b) := by
    let z : Vec := fun i => if i = 3*j then a else if i = 3*j+c then b else false
    have outside (i : Nat) (hi : i < 3*j ∨ 3*j+2 < i) : z i = O i := by
      simp [z,O,show i ≠ 3*j by omega,show i ≠ 3*j+c by omega]
    have r := sum_diff hj c hc' (add z d) (add O d)
      (fun i hi => by simp only [add,outside i hi])
    rw [h,h,exchange,sum_diff hj c hc' z O outside] at r
    simpa [term,add,z,O,show c ≠ 0 by omega] using r.symm
  exact (by decide +kernel : ∀ p q : Bool,
    (∀ a b : Bool, (((a ^^ p) && (b ^^ q)) ^^ (p && q)) = (a && b)) →
      p = false ∧ q = false) _ _ test


variable {C : Circuit} {t : Nat}

def score (u v a b y x h : Bool) : Bool :=
  ((u ^^ x) ^^ (h && a)) && ((v ^^ y) ^^ (h && b))

def face (t : Nat) (z : Vec) (a b y x h : Bool) : Vec := fun i =>
  if i = 3*t then a else if i = 3*t+1 then b else if i = 3*t+2 then y
  else if i = 3*t+3 then x else if i = 3*t+4 then h else z i

theorem onFace (t : Nat) (z : Vec) (a b y x h : Bool) :
    target t (face t z a b y x h) = score (sum t 1 z) (sum t 2 z) a b y x h := by
  have pre (i : Nat) (hi : i < 3*t) : face t z a b y x h i = z i := by
    unfold face
    repeat' first | rfl | omega | split
  unfold target
  rw [sum_agree _ 1 (by decide) _ z pre,sum_agree _ 2 (by decide) _ z pre]
  simp +arith [face,score]

def answer (C : Circuit) (t : Nat) (z : Vec) (a b y x h : Bool) : Bool :=
  value C (3*t+5) (face t z a b y x h)

theorem determines (ok : Omits C t) (z : Vec) (a b y x h r s : Bool)
    (e : answer C t z a b y x h = answer C t z a b y r s) :
    score (sum t 1 z) (sum t 2 z) a b y x h = score (sum t 1 z) (sum t 2 z) a b y r s := by
  rw [← onFace,← onFace]
  refine ok _ _ (fun i hi => ?_) e
  simp [face,show i ≠ 3*t+3 by omega,show i ≠ 3*t+4 by omega]

theorem varied : ∀ u v a y : Bool, ∃ x h r s : Bool,
    score u v a true y x h ≠ score u v a true y r s := by decide +kernel

theorem signs (ok : Omits C t) (z : Vec) (a y : Bool) :
    ∃ p : Bool, ∀ x h, answer C t z a true y x h =
      (score (sum t 1 z) (sum t 2 z) a true y x h ^^ p) := by
  let g := answer C t z a true y
  let q := score (sum t 1 z) (sum t 2 z) a true y
  have det := determines ok z a true y
  obtain ⟨x,h,r,s,ne⟩ := varied (sum t 1 z) (sum t 2 z) a y
  have d1 : g x h ≠ g r s := fun e => ne (det _ _ _ _ e)
  refine ⟨g x h ^^ q x h, fun i j => ?_⟩
  change g i j = (q i j ^^ (g x h ^^ q x h))
  exact (by decide +kernel : ∀ a b c u v w : Bool, a ≠ b → u ≠ v →
      (c=a → w=u) → (c=b → w=v) → c = (w ^^ (a ^^ u))) _ _ _ _ _ _
    d1 ne (det _ _ _ _) (det _ _ _ _)

private theorem rigidity : ∀ da db q p dh : Bool,
    (∀ a y x h r s : Bool,
      score false false a true y x h = score false false a true y r s →
      score false false (a ^^ da) (true ^^ db) (y ^^ q) (x ^^ p) (h ^^ dh) =
      score false false (a ^^ da) (true ^^ db) (y ^^ q) (r ^^ p) (s ^^ dh)) →
    da = false ∧ db = false ∧ q = false ∧ p = false ∧ dh = false := by
  decide +kernel

private theorem plus (t : Nat) (z d : Vec) (a b y x h : Bool) :
    add (face t z a b y x h) d =
      face t (add z d) (a ^^ d (3*t)) (b ^^ d (3*t+1)) (y ^^ d (3*t+2))
        (x ^^ d (3*t+3)) (h ^^ d (3*t+4)) := by
  funext i
  simp only [add,face]
  repeat' first | rfl | (subst i; rfl) | split

private theorem normal (A B A' B' a b x y h dx dy : Bool) :
    score A' B' a b ((y ^^ B) ^^ dy) ((x ^^ A) ^^ dx) h =
      score false false a b (y ^^ ((B ^^ dy) ^^ B')) (x ^^ ((A ^^ dx) ^^ A')) h := by
  have r : ∀ u v w z : Bool, (u ^^ ((v ^^ w) ^^ z)) = (v ^^ ((w ^^ z) ^^ u)) :=
    by decide +kernel
  simp only [score,Bool.false_xor,r A' x A dx,r B' y B dy]

theorem rigid (ok : Omits C t) : DeltaRank.NoPeriod C (3*t+5) := by
  intro u v rel
  let d : Vec := fun i => u i ^^ v i
  let e := value C (3*t+5) u ^^ value C (3*t+5) v
  have drift (z : Vec) :
      d (3*t) = false ∧ d (3*t+1) = false ∧
      sum t 2 (add z d) = (sum t 2 z ^^ d (3*t+2)) ∧
      sum t 1 (add z d) = (sum t 1 z ^^ d (3*t+3)) ∧ d (3*t+4) = false := by
    let A := sum t 1 z
    let B := sum t 2 z
    let A' := sum t 1 (add z d)
    let B' := sum t 2 (add z d)
    have r := rigidity (d (3*t)) (d (3*t+1)) ((B ^^ d (3*t+2)) ^^ B')
      ((A ^^ d (3*t+3)) ^^ A') (d (3*t+4))
    have same : ∀ a b : Bool, (a ^^ b) = false → b = a := by decide +kernel
    suffices h : d (3*t) = false ∧ d (3*t+1) = false ∧
      ((B ^^ d (3*t+2)) ^^ B') = false ∧ ((A ^^ d (3*t+3)) ^^ A') = false ∧
      d (3*t+4) = false from
      ⟨h.1,h.2.1,same _ _ h.2.2.1,same _ _ h.2.2.2.1,h.2.2.2.2⟩
    apply r
    intro a y x h l k eq
    obtain ⟨p,hp⟩ := signs ok z a (y ^^ B)
    have s (i j : Bool) : score (sum t 1 z) (sum t 2 z) a true (y ^^ B) (i ^^ A) j =
        score false false a true y i j := by
      have simpX : ∀ i u : Bool, (u ^^ (i ^^ u)) = i := by decide +kernel
      simp only [score,A,B,simpX,Bool.false_xor]
    have tr (i j : Bool) :
        answer C t (add z d) (a ^^ d (3*t)) (true ^^ d (3*t+1)) ((y ^^ B) ^^ d (3*t+2))
          ((i ^^ A) ^^ d (3*t+3)) (j ^^ d (3*t+4)) =
        ((score false false a true y i j ^^ p) ^^ e) := by
      rw [← s,← hp]
      unfold answer
      rw [← plus]
      exact rel _
    have comp := determines ok _ _ _ _ _ _ _ _ ((tr x h).trans (by rw [eq,tr]))
    rw [normal,normal] at comp
    exact comp
  have left := sum_period (t:=t) d 1 (by omega) (by omega) _ (fun z => (drift z).2.2.2.1)
  have right := sum_period (t:=t) d 2 (by omega) (by omega) _ (fun z => (drift z).2.2.1)
  have empty (i : Nat) (hi : i < 3*t) : d i = false := by
    have l := left (i/3) (by omega)
    have r := right (i/3) (by omega)
    rcases (show i = 3*(i/3) ∨ i = 3*(i/3)+1 ∨ i = 3*(i/3)+2 by omega) with h | h | h
    · exact h.symm ▸ l.1
    · exact h.symm ▸ l.2
    · exact h.symm ▸ r.2
  obtain ⟨a,b,y,x,h⟩ := drift u
  rw [sum_agree t 1 (by omega) (add u d) u (fun i hi => by simp [add,empty i hi])] at x
  rw [sum_agree t 2 (by omega) (add u d) u (fun i hi => by simp [add,empty i hi])] at y
  have unxor : ∀ a b : Bool, a = (a ^^ b) → b = false := by decide +kernel
  intro i hi
  apply (by decide +kernel : ∀ a b : Bool, (a ^^ b) = false → a = b)
  change d i = false
  rcases (show i < 3*t ∨ i = 3*t ∨ i = 3*t+1 ∨ i = 3*t+2 ∨ i = 3*t+3 ∨ i = 3*t+4 by omega)
    with l | rfl | rfl | rfl | rfl | rfl
  · exact empty i l
  · exact a
  · exact b
  · exact unxor _ _ y
  · exact unxor _ _ x
  · exact h

end DeltaMixed
