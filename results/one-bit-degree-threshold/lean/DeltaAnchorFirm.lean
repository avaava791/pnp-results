import DeltaTriLocks
import DeltaAnchorRank
import DeltaAnchorFacts

/- The offset cases share a single induction. A full visible pair
   contributes one to the duplication bound. The last two free inputs
   can be frozen, leaving the fixed-coefficient problem. -/
namespace DeltaTriTight
open DeltaTri (insertAt term put clip sum_eq sums)
variable {m i j b : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

private theorem Shape.trim (sh : Shape (m+1) a p q f) (hj : j < m+1) (w : Bool) :
    Shape m a (p ^^ w) (q ^^ w) (f ∘ pin j (fun _ => w)) := by
  let r := insertAt j (fun _ => w)
  have last (x : Vec) (i : Nat) (hi : 2*j+1 < i) : r x i = x (i-2) := by
    simp [r,insertAt,put,clip,show ¬ i < 2*j by omega,show ¬ i ≤ 2*j+1 by omega]
  have first (x : Vec) : L (m+1) a p (r x) = L m a (p ^^ w) x := by
    rw [L,L,last _ _ (by omega),show 2*(m+1)-2=2*m by omega]
    unfold r
    rw [sum_eq hj _ _ _ (by decide)]
    simp only [term,Bool.and_self,Bool.xor_assoc,Bool.xor_comm]
  have second (x : Vec) : M (m+1) a p q (r x) = M m a (p ^^ w) (q ^^ w) x := by
    rw [M,M,first,last _ _ (by omega),show 2*(m+1)+1-2=2*m+1 by omega]
    unfold r
    rw [sum_eq hj _ _ _ (by decide)]
    simp only [term,Bool.and_self,Bool.xor_assoc,Bool.xor_comm]
  constructor
  · intro x t
    rw [←first x]
    exact sh.left (r x) t
  intro x s
  rw [←second x]
  exact sh.right (r x) s

private theorem Shape.fix (sh : Shape m none p q f) (w : Bool) :
    Shape m (some w) (p ^^ w) q (f ∘ pin m (fun _ => w)) := by
  let r := insertAt m (fun _ => w)
  have small (x : Vec) (c : Nat) (hc : c ≤ 1) : sums m c (r x) = sums m c x := by
    have z := sum_eq (Nat.lt_succ_self m) (fun _ => w) x c hc
    change sums (m+1) c (r x) = _ at z
    rw [sums,term,term] at z
    have e (t : Nat) (ht : t ≤ 1) : r x (2*m+t) = w := by
      simp [r,insertAt,put,show 2*m+t ≤ 2*m+1 by omega]
    rw [e _ hc,show r x (2*m) = w from e 0 (by decide)] at z
    simpa using congrArg (fun t => t ^^ (w && w)) z
  have first (x : Vec) : L m none p (r x) = L m (some w) (p ^^ w) x := by
    rw [L,L,small _ _ (by decide)]
    simp [r,insertAt,put,Bool.xor_comm]
  have second (x : Vec) : M m none p q (r x) = M m (some w) (p ^^ w) q x := by
    rw [M,M,first,small _ _ (by decide)]
    simp [r,insertAt,put]
  constructor
  · intro x t; rw [←first x];exact sh.left (r x) t
  intro x s; rw [←second x];exact sh.right (r x) s

private theorem shapeLocks (sh : Shape m a p q f) (old : ∀ l, m=l+1 → Firm l a)
    (same : a=none → ∀ v, Firm m (some v)) (low : b < m+(if a.isSome then 0 else 1)) :
    Locks (size m a) f b (input (size m a)) := by
  intro i hi t
  by_cases small : i < 2*m
  · cases m with
    | zero => omega
    | succ l =>
      have e := sh.trim (j:=i/2) (by omega) t
      refine ⟨pin (i/2) (fun _ => t),fix_raw (d:=fun _ => t) (by omega) (by omega),
        e.both.hidden.varies,locked (by unfold size;omega) e.both ?_⟩
      intro c run
      rw [show size (l+1) a - 2 = size l a by unfold size;omega] at run
      have h := old l rfl _ _ _ e _ run
      omega
  cases a with
  | some v => simp [size] at hi;omega
  | none =>
    simp [size] at hi
    have e := sh.fix t
    refine ⟨pin m (fun _ => t),fix_raw (d:=fun _ => t) (by omega) (by omega),
      e.both.hidden.varies,locked (by simp [size]) e.both ?_⟩
    intro c run
    rw [show size m none - 2 = size m (some t) by simp [size]] at run
    have h := same rfl t _ _ _ e _ run
    simp at low h
    omega

private theorem advance (old : ∀ l, m=l+1 → Firm l a)
    (same : a=none → ∀ v, Firm m (some v)) : Firm m a := by
  intro p q f sh b run
  apply Nat.le_of_not_gt
  intro low
  have room : 2 ≤ size m a := by unfold size;split <;> split at low <;> omega
  have sl : Slice id (size m a) (size m a) :=
    ⟨rfl,rfl,fun _ _ => rfl,fun _ hi le => False.elim (Nat.not_le_of_gt hi le)⟩
  obtain ⟨_,le,_,nd,z⟩ := extract sl room sh.separate sh.both.hidden run (shapeLocks sh old same low)
  exact Nat.not_le_of_gt low (Nat.le_trans (sh.lower nd z) le)

theorem firm (m : Nat) (a : Option Bool) : Firm m a := by
  have step (n : Nat) (prev : ∀ l, n=l+1 → ∀ v, Firm l v) (v : Option Bool) : Firm n v := by
    have fixed (b : Bool) : Firm n (some b) :=
      advance (fun l eq => prev l eq _) (by intro e;contradiction)
    exact advance (fun l eq => prev l eq _) (fun _ => fixed)
  induction m generalizing a with
  | zero => exact step 0 (by intro l eq;omega) a
  | succ m ih =>
    apply step
    intro l eq v
    have z : m=l := by omega
    subst l
    exact ih v

end DeltaTriTight
