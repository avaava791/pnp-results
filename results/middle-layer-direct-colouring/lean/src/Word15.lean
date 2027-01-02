import Pairs15
/-! Pointwise correctness of the paired-word colors. -/
namespace Color15
namespace WordProof
set_option maxHeartbeats 1000000

abbrev Signed (z : Int) := z = 1 ∨ z = -1
def Valid (x : Word) (z : Int) := if weight x = 0 then Signed z else z = 0

theorem signBit (a : Bool) : Signed (s a) := by cases a <;> decide
theorem signProd {p q : Int} (h : Signed p) (k : Signed q) : Signed (p*q) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> decide

theorem times {x : Word} {p q : Int} (a : Signed p) (b : Valid x q) : Valid x (p*q) := by
  unfold Valid at *
  split at b
  · rename_i h
    rw [ite_eq_left h]
    exact signProd a b
  · rename_i h
    rw [ite_eq_right h,b,Int.mul_zero]

theorem parity (x : Word) : (weight x - x.length) % 2 = 0 := by
  induction x with
  | nil => decide
  | cons a x ih =>
    cases a <;> simp only [weight,List.length_cons] <;>
      first | (rw [show s true = 1 by rfl]; omega) | (rw [show s false = -1 by rfl]; omega)

theorem unbalanced {x : Word} {n : Nat} (l : x.length = n) (h : n%2 ≠ 0) :
    weight x ≠ 0 := by
  have := parity x
  omega

theorem pairData (x : Word) :
    singles (neg x) = neg (singles x) ∧ solid (neg x) = neg (solid x) ∧
    (x.length%2 = 0 →
     (singles x).length + (solid x).length = x.length/2 ∧ weight x = 2 * weight (solid x)) := by
  match x with
  | [] => decide
  | [a] => exact ⟨rfl,rfl,fun h => by contradiction⟩
  | a::b::x =>
    obtain ⟨hs,hz,hw⟩ := pairData x
    have nc (u : Bool) (t : Word) : neg (u::t) = (!u)::neg t := rfl
    refine ⟨?_,?_,?_⟩
    · cases a <;> cases b <;> simp [nc,singles,hs]
    · cases a <;> cases b <;> simp [nc,solid,hz]
    · intro e
      simp only [List.length_cons] at e
      obtain ⟨l,w⟩ := hw (by omega)
      cases a <;> cases b <;> simp [singles,solid,weight,s] <;> omega

theorem weightNeg (x : Word) : weight (neg x) = -weight x := by
  induction x with
  | nil => decide
  | cons a x ih =>
    have nc : neg (a::x) = (!a)::neg x := rfl
    rw [nc,weight,weight,ih]
    cases a <;> simp [s] <;> omega

theorem pointNeg (z : Word) (h : 0 < z.length) : point 0 (neg z) = -point 0 z := by
  cases z with
  | nil => contradiction
  | cons a z => cases a <;> rfl

theorem pointValid (z : Word) : Signed (point 0 z) := signBit _

theorem validStar (z : Word) : Valid z (star z) := by
  unfold Valid star
  split
  · exact pointValid z
  · rfl

theorem oddStar (z : Word) (h : 0 < z.length) : star (neg z) = -star z := by
  unfold star
  simp only [weightNeg,Int.neg_eq_zero, pointNeg z h]
  split <;> simp

theorem validOk (z : Word) (r : Nat) : Valid z (ok r z) := by
  unfold Valid ok
  split
  · exact Or.inl rfl
  · rfl

theorem evenOk (z : Word) (r : Nat) : ok r (neg z) = ok r z := by
  simp [ok,weightNeg]

theorem lengthNeg (x : Word) : (neg x).length = x.length := by simp [neg]
theorem nilNeg (x : Word) : neg x = [] ↔ x = [] := by simp [neg]

theorem sg (b : Bool) : s (!b) = -s b := by cases b <;> rfl

theorem charNeg (t : Nat) (x : Word) : char t (neg x) = (-1 : Int)^t * char t x := by
  induction t generalizing x with
  | zero => simp [char]
  | succ n ih =>
    cases x with
    | nil => simp [neg,char]
    | cons a y =>
      have nc : neg (a::y) = (!a)::neg y := rfl
      rw [nc,char,char,sg,ih,Int.pow_succ,Int.neg_mul]
      simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_neg,Int.neg_mul]

theorem charSigned (t : Nat) (x : Word) (h : t ≤ x.length) : Signed (char t x) := by
  induction t generalizing x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases x with
    | nil => contradiction
    | cons a y =>
      rw [char]
      exact signProd (signBit a) (ih y (Nat.le_of_succ_le_succ h))

theorem charShort (t : Nat) (x : Word) (h : x.length < t) : char t x = 0 := by
  induction t generalizing x with
  | zero => omega
  | succ n ih =>
    cases x with
    | nil => rfl
    | cons a y => rw [char,ih y (Nat.lt_of_succ_lt_succ h),Int.mul_zero]

theorem validCompress {x y : Word} (h : weight x = 2*weight y) (z : Int) :
    Valid x z ↔ Valid y z := by
  have eq : weight x = 0 ↔ weight y = 0 := by omega
  simp only [Valid,eq]


theorem c1 (u : Word) : char 1 (neg u) = -char 1 u := by simp [charNeg]
theorem c2 (u : Word) : char 2 (neg u) = char 2 u := by
  rw [charNeg,show (-1 : Int)^2 = 1 by decide,Int.one_mul]
theorem c3 (u : Word) : char 3 (neg u) = -char 3 u := by
  rw [charNeg,show (-1 : Int)^3 = -1 by decide,Int.neg_mul,Int.one_mul]

def helpCore (m : Nat) (u z : Word) : Int :=
  (if u=[] then help m z else 0) +
  char 1 u * (if u.length=1 ∧ weight z=0 then point 0 z else 0) +
  char 2 u * ok u.length z

theorem helpEq (n : Nat) (x : Word) (e : n%2 = 0) (g : 4 ≤ n) :
    help n x = helpCore (n/2) (singles x) (solid x) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [help,ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl

theorem helpOne (m : Nat) (u z : Word) (l : u.length = 1) :
    helpCore m u z = char 1 u * star z := by
  have ne : u ≠ [] := by intro e; simp [e] at l
  simp [helpCore,ne,l,star,charShort 2 u (by omega)]

theorem helpMany (m : Nat) (u z : Word) (l : 2 ≤ u.length) :
    helpCore m u z = char 2 u * ok u.length z := by
  have ne : u ≠ [] := by intro e; simp [e] at l
  simp [helpCore,ne,show u.length ≠ 1 by omega]

theorem helpWord (n : Nat) (x : Word) (l : x.length=n) (ge : 1 ≤ n) :
    help n (neg x) = help n x ∧ Valid x (help n x) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases e : n%2 = 0
    · by_cases low : n=2
      · rw [low]
        have eq (a : Word) : help 2 a = ok 0 a := by rw [help]; rfl
        rw [eq,eq]
        exact ⟨evenOk _ _,validOk _ _⟩
      have g : 4 ≤ n := by omega
      obtain ⟨su,so,p⟩ := pairData x
      obtain ⟨len,w⟩ := p (by omega)
      rw [helpEq n _ e g,helpEq n _ e g,su,so,validCompress w]
      generalize hu : singles x = u at *
      generalize hz : solid x = z at *
      by_cases none : u=[]
      · rw [none] at len ⊢
        simp only [List.length_nil] at len
        have ih' := ih (n/2) (by omega) z (by omega) (by omega)
        simpa [helpCore,neg,char,show neg z = z.map (!·) by rfl] using ih'
      by_cases one : u.length=1
      · rw [helpOne _ (neg u) _ (by rw [lengthNeg,one]),helpOne _ _ _ one,c1,
          oddStar z (by omega),Int.neg_mul_neg]
        exact ⟨rfl,times (charSigned _ _ (by omega)) (validStar z)⟩
      have gt : 2 ≤ u.length := by
        have nz : 0 < u.length := List.length_pos_iff.mpr none
        omega
      rw [helpMany _ (neg u) _ (by rw [lengthNeg]; exact gt),helpMany _ _ _ gt,c2,lengthNeg,evenOk]
      exact ⟨rfl,times (charSigned _ _ gt) (validOk _ _)⟩
    · have no := unbalanced l e
      cases n with
      | zero => omega
      | succ n =>
        have eq (a : Word) : help (n+1) a = 0 := by rw [help,ite_eq_left e]
        simp [eq,Valid,no]


def hit (b : Bool) (u z : Word) : Int :=
  if z=[] ∧ u.all (· == b) then 1 else 0

def delta (u z : Word) := hit true u z - hit false u z

theorem hitNeg (b : Bool) (u z : Word) : hit b (neg u) (neg z) = hit (!b) u z := by
  have a : (neg u).all (· == b) = u.all (· == !b) := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      have nc : neg (i::u) = (!i)::neg u := rfl
      rw [nc,List.all_cons,List.all_cons,ih]
      cases i <;> cases b <;> rfl
  simp only [hit,nilNeg,a]

theorem deltaNeg (u z : Word) : delta (neg u) (neg z) = -delta u z := by
  unfold delta
  rw [hitNeg,hitNeg]
  change hit false u z - hit true u z = _
  omega

theorem deltaZero (u z : Word) (h : 0 < z.length) : delta u z = 0 := by
  have ne : z ≠ [] := by intro t; simp [t] at h
  simp [delta,hit,ne]

def paintCore (m : Nat) (u z : Word) : Int :=
  (if u=[] then paint m z else 0) +
  char 1 u * (if u.length=1 then help (m-1) z else 0) +
  char 2 u * options u.length z +
  char 3 u * ok u.length z -
  2 * special (m-1) * delta u z

theorem paintEq (n : Nat) (x : Word) (e : n%2 = 0) (g : 6 ≤ n) :
    paint n x = paintCore (n/2) (singles x) (solid x) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [paint,ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl

theorem paintNil (m : Nat) (z : Word) (h : 0 < z.length) :
    paintCore m [] z = paint m z := by
  simp [paintCore,deltaZero _ _ h,char]

theorem paintOne (m : Nat) (u z : Word) (l : u.length=1) (h : 0 < z.length) :
    paintCore m u z = char 1 u * help (m-1) z := by
  have ne : u ≠ [] := by intro e; simp [e] at l
  simp [paintCore,ne,l,deltaZero _ _ h,charShort 2 u (by omega),charShort 3 u (by omega)]

theorem paintTwo (m : Nat) (u z : Word) (l : u.length=2) (h : 0 < z.length) :
    paintCore m u z = char 2 u * star z := by
  have ne : u ≠ [] := by intro e; simp [e] at l
  simp [paintCore,ne,l,deltaZero _ _ h,charShort 3 u (by omega),options,star]

theorem paintMany (m : Nat) (u z : Word) (l : 3 ≤ u.length) :
    paintCore m u z = char 3 u * ok u.length z - 2 * special (m-1) * delta u z := by
  have ne : u ≠ [] := by intro e; simp [e] at l
  simp [paintCore,ne,show u.length ≠ 1 by omega,options,show u.length ≠ 2 by omega]

theorem allAligned (u : Word) (b : Bool) (h : 3 ≤ u.length)
    (eq : u.all (· == b) = true) :
    char 3 u = s b ∧ u.all (· == !b) = false := by
  match u with
  | [] | [_] | [_,_] => contradiction
  | a::c::d::xs =>
    simp at eq
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    cases d <;> simp [char,s]

theorem finalFlip (m : Nat) (u : Word) (h : 3 ≤ u.length) :
    Signed (char 3 u - 2 * special m * delta u []) := by
  unfold special
  split
  · by_cases allT : u.all (· == true) = true
    · obtain ⟨eq,ne⟩ := allAligned u true h allT
      change u.all (· == false) = false at ne
      simp only [delta,hit,allT,ne,eq]
      decide
    · by_cases allF : u.all (· == false) = true
      · obtain ⟨eq,ne⟩ := allAligned u false h allF
        change u.all (· == true) = false at ne
        simp only [delta,hit,allF,ne,eq]
        decide
      · simpa only [delta,hit,and_true,true_and,ite_eq_right allF,ite_eq_right allT,
          Int.sub_zero,Int.mul_zero] using charSigned 3 u h
  · simpa using charSigned 3 u h


theorem paintBig (m : Nat) (u z : Word) (h : 3 ≤ u.length) :
    paintCore m (neg u) (neg z) = -paintCore m u z ∧ Valid z (paintCore m u z) := by
  rw [paintMany _ _ _ (by rw [lengthNeg]; exact h),paintMany _ _ _ h,
    c3,lengthNeg,evenOk,deltaNeg,Int.neg_mul,Int.mul_neg]
  constructor
  · omega
  · by_cases no : z=[]
    · rw [no]
      simpa only [ok,weight,ite_true,Int.mul_one,Valid] using finalFlip (m-1) u h
    · rw [deltaZero _ z (List.length_pos_iff.mpr no),Int.mul_zero,Int.sub_zero]
      exact times (charSigned _ _ h) (validOk _ _)

theorem paintWord (n : Nat) (x : Word) (l : x.length=n) (ge : 3 ≤ n) :
    paint n (neg x) = -paint n x ∧ Valid x (paint n x) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases e : n%2 = 0
    · by_cases low : n=4
      · rw [low]
        have eq (a : Word) : paint 4 a = star a := by rw [paint]; rfl
        rw [eq,eq]
        exact ⟨oddStar _ (by omega),validStar _⟩
      have g : 6 ≤ n := by omega
      obtain ⟨su,so,p⟩ := pairData x
      obtain ⟨len,w⟩ := p (by omega)
      rw [paintEq n _ e g,paintEq n _ e g,su,so,validCompress w]
      generalize hu : singles x = u at *
      generalize hz : solid x = z at *
      by_cases none : u=[]
      · rw [none] at len ⊢
        simp only [List.length_nil] at len
        have ih' := ih (n/2) (by omega) z (by omega) (by omega)
        rw [show neg [] = [] by rfl,paintNil _ _ (by rw [lengthNeg]; omega),paintNil _ _ (by omega)]
        exact ih'
      by_cases one : u.length=1
      · have hl : z.length = n/2 - 1 := by omega
        have a := helpWord _ _ hl (by omega)
        rw [paintOne _ (neg u) _ (by rw [lengthNeg,one]) (by rw [lengthNeg]; omega),
          paintOne _ _ _ one (by omega),c1,a.1,Int.neg_mul]
        exact ⟨rfl,times (charSigned _ _ (by omega)) a.2⟩
      by_cases two : u.length=2
      · rw [paintTwo _ (neg u) _ (by rw [lengthNeg,two]) (by rw [lengthNeg]; omega),
          paintTwo _ _ _ two (by omega),c2,oddStar z (by omega),Int.mul_neg]
        exact ⟨rfl,times (charSigned _ _ (by omega)) (validStar z)⟩
      have nz : 0 < u.length := List.length_pos_iff.mpr none
      exact paintBig _ u z (by omega)
    · have no := unbalanced l e
      cases n with
      | zero => omega
      | succ n =>
        have eq (a : Word) : paint (n+1) a = 0 := by rw [paint,ite_eq_left (Or.inr e)]
        simp [eq,Valid,no]

end WordProof

theorem helps (n : Nat) (x : Word) (l : x.length=n) (ge : 1 ≤ n) :
    help n (neg x) = help n x ∧
    (if weight x = 0 then help n x = 1 ∨ help n x = -1 else help n x = 0) :=
  WordProof.helpWord n x l ge

theorem paints (n : Nat) (x : Word) (l : x.length=n) (ge : 4 ≤ n) :
    paint n (neg x) = -paint n x ∧
    (if weight x = 0 then paint n x = 1 ∨ paint n x = -1 else paint n x = 0) :=
  WordProof.paintWord n x l (by omega)

#print axioms helps
#print axioms paints
end Color15
