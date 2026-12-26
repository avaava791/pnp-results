import DeltaDegree

/- The parity-gated inner product. Even positions are the multipliers
   and odd positions their coefficients. -/
namespace DeltaTri
open Cone HalfFamily DeltaSpec
open DeltaForm (Vec)
open DeltaCore (pack inside get)
open DeltaRank (word)

def term (j c : Nat) (x : Vec) := x (2*j) && x (2*j+c)
def sums : Nat → Nat → Vec → Bool
  | 0, _, _ => false
  | t+1, c, x => sums t c x ^^ term t c x

def goal (n : Nat) (x : Vec) := sums n 1 x && sums n 0 x
def fn (n : Nat) (x : Bits) := goal n (pack x)
def Free (n i : Nat) := i < 2*n ∧ i%2=0
def Agrees (n i j : Nat) (x y : Vec) :=
  ∀ a < 2*n, a ≠ i → a ≠ j → x a = y a
def Encodes (C : Circuit) (n i j : Nat) :=
  ∀ x y, Agrees n i j x y → value C (2*n) x = value C (2*n) y → goal n x = goal n y

theorem project (n : Nat) (x : Vec) : fn n (word (2*n) x) = goal n x := by
  have h (t : Nat) (ht : t ≤ n) (c : Nat) (hc : c ≤ 1) :
      sums t c (pack (word (2*n) x)) = sums t c x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [sums,sums,ih (by omega),term,term,get x (by omega),get x (by omega)]
  rw [fn,goal,goal,h n (by omega) 1 (by decide),h n (by omega) 0 (by decide)]

theorem upper (n : Nat) (hn : 0 < n) : TailMin.solo (2*n) (fn n) ≤ 3*n-1 := by
  have a (t : Nat) : Aggregate.Realizes t (fun x _ => sums (t+1) 0 (pack x)) := by
    induction t with
    | zero => simpa [sums,term,pack] using Aggregate.raw 0
    | succ t ih =>
      simpa [sums,term,pack] using Aggregate.join ih (Aggregate.raw (2*(t+1))) Bool.xor
  have b (t : Nat) : Aggregate.Realizes (2*t+1) (fun x _ => sums (t+1) 1 (pack x)) := by
    induction t with
    | zero => simpa [sums,term,pack] using Aggregate.join (Aggregate.raw 0) (Aggregate.raw 1) Bool.and
    | succ t ih =>
      have p := Aggregate.join (Aggregate.raw (2*(t+1))) (Aggregate.raw (2*(t+1)+1)) Bool.and
      have h := Aggregate.join ih p Bool.xor
      rw [show 2*t+1+(0+0+1)+1 = 2*(t+1)+1 by omega] at h
      exact h
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  obtain ⟨D,len,ok⟩ := Aggregate.circuit (Aggregate.join (b t) (a t) Bool.and)
  exact Nat.le_trans (TailMin.solo_le (D:=D) (fun x _ => ok x [])) (by omega)

open DeltaDegree in
theorem degree (n : Nat) {k w P} (path : DeltaExpand.Path (2*n) k w P) :
    AtMost (2*n+k) 3 (fun x => fn n (P x)) := by
  have a (t : Nat) (ht : t ≤ n) :
      AtMost (2*n+k) 1 (fun x => sums t 0 (pack (P x))) := by
    induction t with
    | zero => exact .raise (.const false) (by omega)
    | succ t ih =>
      refine .agree (.add (ih (by omega)) (linear path (2*t) (by omega))) ?_
      intro x _
      simp only [sums,term,Nat.add_zero,Bool.and_self]
  have b (t : Nat) (ht : t ≤ n) :
      AtMost (2*n+k) 2 (fun x => sums t 1 (pack (P x))) := by
    induction t with
    | zero => exact .raise (.const false) (by omega)
    | succ t ih =>
      exact .add (ih (by omega)) (.product (linear path (2*t) (by omega))
        (linear path (2*t+1) (by omega)))
  exact .product (b n (by omega)) (a n (by omega))

def put (a : Nat) (x z : Vec) (i : Nat) := if a ≤ i ∧ i ≤ a+1 then x i else z i
def clip (j i : Nat) := if i < 2*j then i else i-2
def insertAt (j : Nat) (d x : Vec) := put (2*j) d (fun i => x (clip j i))

variable {t j : Nat}
private theorem unchanged (s : Nat) (le : s ≤ j) (d x : Vec) (c : Nat) (hc : c ≤ 1) :
    sums s c (insertAt j d x) = sums s c x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have a : 2*s < 2*j := by omega
    have b : 2*s+c < 2*j := by omega
    rw [sums,sums,ih (by omega)]
    simp [term,insertAt,put,clip,a,b,Nat.not_le_of_lt a,Nat.not_le_of_lt b]

theorem sum_eq (hj : j < t+1) (d x : Vec) (c : Nat) (hc : c ≤ 1) :
    sums (t+1) c (insertAt j d x) = (sums t c x ^^ term j c d) := by
  induction t with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [sums,term,insertAt,put,hc]
  | succ t ih =>
    by_cases e : j = t+1
    · subst j
      rw [sums,unchanged _ (Nat.le_refl _) _ _ _ hc]
      simp [term,insertAt,put,hc]
    · have a : 2*j+1 < 2*(t+1) := by omega
      have b : 2*j+1 < 2*(t+1)+c := by omega
      have u : term (t+1) c (insertAt j d x) = term t c x := by
        simp [term,insertAt,put,clip,Nat.not_le_of_lt a,Nat.not_le_of_lt b,
          show ¬ (2*(t+1)<2*j) by omega, show ¬ (2*(t+1)+c<2*j) by omega,
          show 2*(t+1)-2=2*t by omega,show 2*(t+1)+c-2=2*t+c by omega]
      rw [sums,ih (by omega),u,sums,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (term j c d)]


end DeltaTri

