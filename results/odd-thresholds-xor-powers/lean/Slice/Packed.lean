import Slice.Encoding

/-! A bit-level realization of the outer selector. Each input contains the
two fallback halves, the header, consecutive dot-product challenges and
the inner argument. The input functions are the inner Boolean tables and
a Boolean test, together with binary coordinates for the field. -/
namespace Slice.Packed
open Slice.Block Slice.SeedGuard Slice.Selector Slice.Challenge Slice.Realize
open Slice.Layers Slice.MachineColour
open Lean.Grind

variable {p k ℓ n q h : Nat} {K α : Type}

def pairBits (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => pairBits k i + k + k

theorem pairBits_eq (k ℓ : Nat) : pairBits k ℓ = ℓ*(2*k) := by
  induction ℓ with
  | zero => simp [pairBits]
  | succ i ih => rw [pairBits,ih,Nat.succ_mul i (2*k)]; omega

/-- The first pair uses the first 2k bits, and so on. -/
def pairs (k : Nat) : (i : Nat) → (u : Word n → Word (pairBits k i)) → Lin u →
    List (Token n k)
  | 0,_,_ => []
  | i+1,u,hu =>
    let l := compose hu (back_lin (pairBits k i + k) k)
    ⟨fun y => front (pairBits k i+k) k (u y),fun y => front (pairBits k i) k (back k (u y)),
      zero k,zero k,compose hu (front_lin _ k),compose l (front_lin _ k)⟩ ::
      pairs k i _ (compose l (back_lin (pairBits k i) k))

theorem num_pairs {u : Word n → Word (pairBits k ℓ)} (hu : Lin u) :
    (pairs k ℓ u hu).length = ℓ := by
  induction ℓ with
  | zero => rfl
  | succ i ih => rw [pairs,List.length_cons,ih]

theorem read_pairs {u : Word n → Word (pairBits k ℓ)} (hu : Lin u)
    (P : Word n → Prop) (x : Word n) :
    rest (pairs k ℓ u hu) P x → P x ∧ u x = zero _ := by
  induction ℓ generalizing P with
  | zero =>
    intro h
    refine ⟨h,?_⟩
    have uniq (w : Word 0) : w = zero 0 := by cases w; rfl
    exact uniq _
  | succ i ih =>
    rw [pairs,rest]
    intro h
    obtain ⟨⟨⟨hp,h₁⟩,h₂⟩,h₃⟩ := ih _ _ h
    exact ⟨hp,joint_zero _ h₁ (joint_zero _ h₂ h₃)⟩

structure Four (d p : Nat) where
  a : Word d → Word p
  b : Word d → Word p
  c : Word d → Word p
  e : Word d → Word p
  la : Lin a
  lb : Lin b
  lc : Lin c
  le : Lin e
  total : ∀ x y, a x = a y → b x = b y → c x = c y → e x = e y → x = y

theorem unique {x y : Word (n+p)} (a : front n p x = front n p y)
    (b : back p x = back p y) : x = y := by
  calc
    x = join (front n p x) (back p x) := (rejoin p x).symm
    _ = y := by rw [a,b,rejoin]

def four (p : Nat) : Four (4*p) p := by
  rw [show 4*p=p+p+p+p by omega]
  exact ⟨front _ p,fun y => front _ p (back p y),
    fun y => front p p (back p (back p y)),fun y => back p (back p (back p y)),
    front_lin _ _,compose (back_lin _ _) (front_lin _ _),
    compose (compose (back_lin _ _) (back_lin _ _)) (front_lin _ _),
    compose (compose (back_lin _ _) (back_lin _ _)) (back_lin _ _),
    fun _ _ h₁ h₂ h₃ h₄ => unique h₁ (unique h₂ (unique h₃ h₄))⟩

variable [Field K]

/-- An additive bijection is the only field-coordinate input. -/
structure Basis (K : Type) [Field K] (p : Nat) where
  read : Word p → K
  write : K → Word p
  rd : ∀ x, read (write x) = x
  wr : ∀ x, write (read x) = x
  add : ∀ x y, read (xorWord x y) = read x + read y

variable (B : Basis K p)

abbrev spanBits (p k ℓ : Nat) := pairBits k ℓ + 4*p

def header (k ℓ : Nat) : Header K (spanBits p k ℓ) p k where
  head := front _ (4*p)
  linear := front_lin _ _
  challenges := pairs k ℓ _ (back_lin _ (4*p))
  faithful x h := by
    obtain ⟨⟨_,a⟩,b⟩ := read_pairs (k:=k) (ℓ:=ℓ) (back_lin _ (4*p)) _ x h
    exact joint_zero _ a b
  seed x := B.read ((four p).a x)
  cube x := B.read ((four p).b x)
  payload x := B.read ((four p).c x)
  slope x := B.read ((four p).e x)
  decode x y ha hb hc he := by
    have e (x y : Word p) (h : B.read x = B.read y) : x = y := by
      simpa only [B.wr] using congrArg B.write h
    exact (four p).total x y (e _ _ ha) (e _ _ hb) (e _ _ hc) (e _ _ he)
  third x := (four p).c (front _ (4*p) x)
  thirdLin := compose (front_lin _ _) (four p).lc
  thirdWord _ _ eq := congrArg B.read eq

def code (k ℓ : Nat) : Encoding.Code (header B k ℓ) where
  enc := B.write
  inj a b h := by simpa only [B.rd] using congrArg B.read h
  zeroed := by
    have z := B.add (zero p) (zero p)
    rw [selfAdd] at z
    have e : B.read (zero p) = 0 := by grind
    rw [← e,B.wr]
  plus a b := by
    have e := B.add (B.write a) (B.write b)
    rw [B.rd,B.rd] at e
    rw [← e,B.wr]
  additive := by
    intro E h x y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;>
      simp only [header,(front_lin _ _).add,(four p).la.add,(four p).lb.add,
        (four p).lc.add,(four p).le.add,B.add]

theorem num_header (k ℓ : Nat) : (header B k ℓ).challenges.length = ℓ :=
  num_pairs _

abbrev half (p q : Nat) := 3*p+3*q+1
abbrev side (p q : Nat) := 3*p+6*q+1
abbrev W (p q ℓ : Nat) := spanBits p (side p q) ℓ
abbrev D (p q ℓ : Nat) := 6*q+(W p q ℓ+2*half p q)

theorem width (p q ℓ : Nat) :
    D p q ℓ = 6*q+(4*p+ℓ*(2*(3*p+6*q+1))+2*(3*p+3*q+1)) := by
  unfold D W half side spanBits
  rw [pairBits_eq,Nat.add_comm _ (4*p)]

variable {T : α → α} {a g : α} {A : Tables α q}
  (test : K → List Bool → Bool) (bits : K → Word (6*q) → Bool)

/-- The inner family is tested on one occurrence at a time. A single
successful seed must support every *individual* edge over one vertex
table. No matching, joint witness, or outer geometry occurs here. -/
structure Inner (T : α → α) (a g : α) (A : Tables α q) (ℓ h : Nat) : Prop where
  hh : 2 ≤ h
  hq : 2*h ≤ q
  big : 4 < q
  tests : ∀ s, (∀ l : List Bool, l.length = ℓ → test s l = true) →
    Charts.Whole A (bits s) ∧ Charts.Core T a g A h (bits s)
  success : ∃ (s : K) (H : V α → Word q → Bool),
    (∀ l : List Bool, l.length = ℓ → test s l = true) ∧ EdgeAtlas T a g (bits s) H (2*q)

variable (pad : 6*q+3 ≤ p) (inner : Inner test bits T a g A ℓ h)

include pad inner in
theorem family :
    Encoding.Family (fun s l => test s l = true) bits
      (header B (side p q) ℓ) T a g A (half p q) h := by
  refine ⟨?_,?_,by omega,by unfold side; omega,inner.hh,inner.hq,inner.big,?_,?_⟩
  · rw [num_header]
    unfold spanBits
    rw [pairBits_eq,Nat.add_comm]
  · unfold half
    omega
  · rw [num_header]
    exact inner.tests
  · rw [num_header]
    exact inner.success

variable [DecidableEq K]

/-- Boolean evaluation, without a search for the good seed or access to an
oracle for universal validity. The field, test, and inner functions are
parameters. This definition makes no claim about circuit size. -/
def compute (ℓ : Nat) (x : Word (D p q ℓ)) : Bool :=
  let C := header B (side p q) ℓ
  let I := Raw.layout (W p q ℓ) q (half p q)
  let y := I.W x
  let ω := C.head y
  let s := C.seed ω
  let challenge := C.challenges.map (fun c => value c y)
  if C.cube ω = s^3 ∧ C.slope ω = s * C.payload ω ∧ test s challenge = true then
    bits s (I.X x)
  else dot (I.U x) (I.V x)

theorem agrees (ℓ : Nat) :
    compute B test bits ℓ =
    Raw.output (header B (side p q) ℓ) (fun s l => test s l = true) bits
      (Raw.layout (W p q ℓ) q (half p q)) := by
  funext x
  unfold compute Raw.output Raw.Accept
  dsimp only
  congr

variable [IsCharP K 2]
include inner pad

theorem transfer (fixed : Bool) :
    Transfer.Interface T a g (Sharp.Equality (compute B test bits ℓ) fixed) := by
  rw [agrees]
  exact Encoding.transfer (code B _ _) _ bits (family B test bits pad inner) fixed

theorem threshold (fixed : Bool) (fix : T g = g) (hit : TraceLength.First T a g n) :
    CounterFamily.First (compute B test bits ℓ) fixed (2*max n 1+1) :=
  ⟨by omega, Transfer.exact_threshold fix (transfer B test bits pad inner fixed) hit⟩

theorem finite_iff (fixed : Bool) (fix : T g = g) :
    (∃ j, j%2=1 ∧ Sharp.Equality (compute B test bits ℓ) fixed j) ↔ Hits T g a :=
  Transfer.finite_iff fix (transfer B test bits pad inner fixed)

theorem cutoff (fixed : Bool) (fix : T g = g) (hit : TraceLength.First T a g n) (s : Nat) :
    (∃ j, j%2=1 ∧ Sharp.Equality (compute B test bits ℓ) fixed j ∧ j ≤ 2^(s+1)+1)
      ↔ n ≤ 2^s := by
  obtain ⟨odd,yes,least⟩ := threshold B test bits pad inner fixed fix hit
  have : 0 < 2^s := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨j,oj,hj,le⟩
    have := least j oj hj
    omega
  · exact fun h => ⟨_,odd,yes,by omega⟩

theorem recover {s N num den : Nat} (fixed : Bool) (fix : T g = g)
    (hit : TraceLength.First T a g N) (slack : n+2 ≤ s)
    (gap : N ≤ 2^s ∨ 2^(s*s) ≤ N)
    (estimate : ∃ L, CounterFamily.First (compute B test bits ℓ) fixed L ∧
      Gap.Estimates n L num den) :
    num < 2^(2*s)*den ↔ N ≤ 2^s := by
  obtain ⟨_,⟨odd,yes,least⟩,est⟩ := estimate
  exact Gap.recover fix (transfer B test bits pad inner fixed) hit slack gap odd yes least est

end Slice.Packed
