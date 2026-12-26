import DeltaMixed
import DeltaBias

/- Route the selected triple to (h,a,b) and the offsets to (x,y).
   Interchanging the two columns handles the second choice of offset. -/
namespace DeltaBias
open Cone DeltaForm DeltaSpec DeltaReduce

private def pivot (t i k : Nat) : Nat :=
  if 3*i ≤ k ∧ k ≤ 3*i+2 then
    if k = 3*i then 3*t+4 else 3*t+(k-3*i-1)
  else if k = 3*(t+1) then 3*t+3
  else if k = 3*(t+1)+1 then 3*t+2 else clip i k

private theorem pivot_goal {t i : Nat} (hi : i < t+1) (z : Vec) :
    goal (t+1) (fun k => z (pivot t i k)) = DeltaMixed.target t z := by
  let u : Vec := fun k => z (pivot t i k)
  have matchSum (c : Nat) (hc : c ≤ 2) :
      sum (t+1) c u = (sum t c z ^^ term i c u) := by
    rw [← sum_eq hi u z c hc]
    apply DeltaMixed.sum_agree _ _ hc
    intro k hk
    unfold insertAt put
    split
    · rfl
    · simp [u,pivot,show ¬ (3*i ≤ k ∧ k ≤ 3*i+2) by assumption,
        show k ≠ 3*(t+1) by omega,show k ≠ 3*(t+1)+1 by omega]
  have p : u (3*i) = z (3*t+4) := by simp [u,pivot]
  have a : u (3*i+1) = z (3*t) := by simp +arith [u,pivot]
  have b : u (3*i+2) = z (3*t+1) := by simp +arith [u,pivot]
  have x : u (3*(t+1)) = z (3*t+3) := by
    simp [u,pivot,show ¬ 3*(t+1) ≤ 3*i+2 by omega]
  have y : u (3*(t+1)+1) = z (3*t+2) := by
    simp [u,pivot,show ¬ 3*(t+1)+1 ≤ 3*i+2 by omega]
  change goal (t+1) u = _
  rw [goal,matchSum 1 (by decide),matchSum 2 (by decide),term,term,p,a,b,x,y]
  have exch : ∀ a b c : Bool, ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by
    decide +kernel
  rw [exch,exch (sum t 2 z)]
  rfl

private theorem leftMixed {C : Circuit} {t i : Nat} (hi : i < t+1)
    (ok : Encodes C (t+1) (3*i) (3*(t+1))) : 4*(t+1)+1 ≤ C.gates.length := by
  obtain ⟨D,b,len,v⟩ := route C (3*(t+1)+2) (3*t+5) (pivot t i) (fun _ => false)
    (by
      intro k hk
      unfold pivot clip
      repeat' first | omega | split)
  have good : DeltaMixed.Omits D t := by
    intro z w eq same
    simp only [v,Bool.xor_false,Bool.xor_left_inj] at same
    rw [← pivot_goal hi,← pivot_goal hi]
    apply ok _ _ _ same
    intro k hk ki kj
    apply eq
    unfold pivot clip
    repeat' first | omega | split
  have h := DeltaMixed.lower D t good
  omega

private def exchange (n k : Nat) : Nat :=
  if k = 3*n then 3*n+1 else if k = 3*n+1 then 3*n else
    if k%3 = 0 then k else if k%3 = 1 then k+1 else k-1

private theorem exchange_goal (n : Nat) (z : Vec) :
    goal n (fun k => z (exchange n k)) = goal n z := by
  let u : Vec := fun k => z (exchange n k)
  have flip (m : Nat) (h : m ≤ n) : sum m 1 u = sum m 2 z ∧ sum m 2 u = sum m 1 z := by
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      have same : u (3*m) = z (3*m) := by
        unfold u exchange
        apply congrArg z
        repeat' first | omega | split
      have first : u (3*m+1) = z (3*m+2) := by
        unfold u exchange
        apply congrArg z
        repeat' first | omega | split
      have second : u (3*m+2) = z (3*m+1) := by
        unfold u exchange
        apply congrArg z
        repeat' first | omega | split
      simp only [sum,l,r,term,same,first,second,and_self]
  obtain ⟨l,r⟩ := flip n (Nat.le_refl _)
  change goal n u = _
  rw [goal,goal,l,r,show u (3*n) = z (3*n+1) by simp [u,exchange],
    show u (3*n+1) = z (3*n) by simp [u,exchange],Bool.and_comm]

theorem mixed {C : Circuit} {n i l : Nat} (hi : i < n) (hl : l = 3*n ∨ l = 3*n+1)
    (ok : Encodes C n (3*i) l) : 4*n+1 ≤ C.gates.length := by
  cases n with
  | zero => omega
  | succ t =>
    rcases hl with rfl|rfl
    · exact leftMixed hi ok
    obtain ⟨D,b,len,v⟩ := route C (3*(t+1)+2) (3*(t+1)+2) (exchange (t+1)) (fun _ => false)
      (by
        intro k hk
        unfold exchange
        repeat' first | omega | split)
    rw [← len]
    apply leftMixed hi
    intro z w eq same
    simp only [v,Bool.xor_false,Bool.xor_left_inj] at same
    rw [← exchange_goal (t+1) z,← exchange_goal (t+1) w]
    apply ok _ _ _ same
    intro k hk ki kj
    apply eq <;> unfold exchange <;> repeat' first | omega | split

end DeltaBias
