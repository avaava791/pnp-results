import DeltaTriLocks
import DeltaTriJoinLower
import DeltaTriTightSmall
import DeltaTriToPair

/- No outstanding finite checks or circuit hypotheses. For a putative
   counterexample each visible bit admits both restrictions. The locks
   transfer through a live-signal derivation, turning it into a path
   problem on a complementary-coefficient slice. -/
namespace DeltaTriTight
open DeltaBase
variable {m b : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

private theorem locks (enc : Enc (m+1) a p q f) (old : Hard m a)
    (same : a=none → ∀ t, Hard (m+1) (some t)) (low : b < req (m+1) a) :
    Locks (size (m+1) a) f b (input (size (m+1) a)) := by
  intro i hi t
  by_cases e : i < 2*(m+1)
  · let d : Vec := fun _ => t
    let j := i/2
    have hj : j < m+1 := by unfold j; omega
    have sub := enc.pin hj d
    refine ⟨pin j d,fix_raw (d:=d) (by unfold j;omega) (by unfold j;omega),
      sub.both.hidden.varies,locked (by unfold size;omega) sub.both ?_⟩
    intro c run
    rw [show size (m+1) a - 2 = size m a by unfold size;omega] at run
    have h := old _ _ _ sub _ run
    unfold req at low h
    omega
  cases a with
  | some w => simp [size] at hi;omega
  | none =>
    simp [size] at hi
    let v := if i=2*(m+1) then t else !t
    let d := coefs v (m+1)
    have sub := enc.freeze v
    refine ⟨pin (m+1) d,?_,sub.both.hidden.varies,locked (by simp [size]) sub.both ?_⟩
    · rw [fix_raw (by omega) (by omega)]
      simp [d,coefs,v]; split <;> simp
    intro c run
    rw [show size (m+1) none - 2 = size (m+1) (some v) by simp [size]] at run
    have h := same rfl v _ _ _ sub _ run
    simp [req] at low h
    omega

private theorem step (hm : 1 ≤ m) (old : Hard m a)
    (same : a=none → ∀ t, Hard (m+1) (some t)) : Hard (m+1) a := by
  intro p q f enc b run
  by_cases low : b < req (m+1) a
  · have lock := locks enc old same low
    obtain ⟨d,le,is,nd,r⟩ := extract (slice_ok _ _) (by unfold size;omega)
      (enc.separate (by omega)) enc.both.hidden run lock
    have ⟨mix,flip⟩ := enc.restrict.mixed
    cases a with
    | none => exact Nat.le_trans (DeltaTriJoin.lower (by omega) nd mix flip r) le
    | some w => exact Nat.le_trans (DeltaTriJoin.lower_mixed (by omega) nd mix flip r) le
  omega

theorem hard (m : Nat) (hm : 1 ≤ m) (a : Option Bool) : Hard m a := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    by_cases z : m=0
    · subst m; exact small a
    have old := ih (by omega)
    have mixed (v : Bool) : Hard (m+1) (some v) :=
      step (by omega) (old _) (by intro e;contradiction)
    exact step (by omega) (old a) (fun _ => mixed)

end DeltaTriTight

namespace DeltaTri
open DeltaTriExchange
theorem pair_all (n : Nat) (hn : 3 ≤ n) : PairBound n :=
  (pair_iff hn).mpr (DeltaTriTight.toPair hn
    (fun m hm => DeltaTriTight.hard m (by omega) none))

theorem cubic_bounds (H : Nat) (pos : 1 ≤ H) :
    ∃ d, Optimal H d ∧ d ≤ MaxAffine.rate H ∧ MaxAffine.rate H ≤ H ∧
      (H-d)*(H-d+4) ≤ 8*H := reduced pair_all H pos

theorem cubic_limit (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, Optimal H d ∧ d ≤ H ∧ j*(H-d) < H :=
  reduced_limit pair_all j

end DeltaTri
