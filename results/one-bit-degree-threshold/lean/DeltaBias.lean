import DeltaReduce

/- The two affine offsets count as independent heavy coordinates. -/
namespace DeltaBias
open DeltaForm DeltaSpec Cone

def goal (n : Nat) (x : Vec) : Bool :=
  (sum n 1 x ^^ x (3*n)) && (sum n 2 x ^^ x (3*n+1))

def Free (n i : Nat) : Prop := i < 3*n+2 ∧ (i%3 = 0 ∨ i = 3*n+1)

def Agrees (n i j : Nat) (x y : Vec) :=
  ∀ a < 3*n+2, a ≠ i → a ≠ j → x a = y a

def Encodes (C : Circuit) (n i j : Nat) :=
  ∀ x y, Agrees n i j x y → value C (3*n+2) x = value C (3*n+2) y → goal n x = goal n y

theorem pair_goal (n : Nat) (x : Vec) (h k : Bool) :
    goal n (pair n x h k) = ((h ^^ sum n 1 x) && (k ^^ sum n 2 x)) := by
  have eq (c : Nat) (hc : c ≤ 2) (m : Nat) (hm : m ≤ n) :
      sum m c (pair n x h k) = sum m c x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sum,sum,ih (by omega)]
      simp [term,pair,show 3*m ≠ 3*n by omega,show 3*m ≠ 3*n+1 by omega,
        show 3*m+c ≠ 3*n by omega,show 3*m+c ≠ 3*n+1 by omega]
  rw [goal,eq 1 (by decide) n (by omega),eq 2 (by decide) n (by omega)]
  simp [pair,Bool.xor_comm]

theorem offsets {n : Nat} {C : Circuit} (ok : Encodes C n (3*n) (3*n+1)) :
    4*n+1 ≤ C.gates.length := by
  apply DeltaReduce.lower C n
  intro x
  let f := fun h k => value C (3*n+2) (pair n x h k)
  have e (h k u v : Bool) (hf : f h k = f u v) :
      ((h ^^ sum n 1 x) && (k ^^ sum n 2 x)) = ((u ^^ sum n 1 x) && (v ^^ sum n 2 x)) := by
    rw [← pair_goal,← pair_goal]
    exact ok _ _ (fun a _ ha hb => by simp [pair,ha,hb]) hf
  let p := sum n 1 x
  let q := sum n 2 x
  refine ⟨f p q,fun h k => ?_⟩
  have sep : f p q ≠ f (!p) (!q) := by
    intro bad
    have := e _ _ _ _ bad
    simp [p,q] at this
  have yes := e h k (!p) (!q)
  have no := e h k p q
  change f h k = (((h ^^ p) && (k ^^ q)) ^^ f p q)
  change f h k = f p q → ((h ^^ p) && (k ^^ q)) = _ at no
  simp only [p,q,Bool.xor_self,Bool.not_xor_self,Bool.and_self] at no yes
  exact (by decide +kernel : ∀ a b c d : Bool, b ≠ c → (a=b → d=false) →
    (a=c → d=true) → a=(d ^^ b)) _ _ _ _ sep no yes

end DeltaBias
