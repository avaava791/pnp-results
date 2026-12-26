import DeltaBiasThree
import DeltaSquare
import DeltaFix

namespace DeltaBias
open DeltaForm DeltaSpec Cone DeltaFix
open DeltaCore (target)

private def off (n : Nat) := [3*n,3*n+1]
private def zero : Vec := fun _ => false

private theorem restrict_goal (n : Nat) (x d : Vec) :
    goal n (DeltaFix.insert (off n) d id x) =
    ((sum n 1 x ^^ d (3*n)) && (sum n 2 x ^^ d (3*n+1))) := by
  have e : DeltaFix.insert (off n) d id x = pair n x (d (3*n)) (d (3*n+1)) := by
    funext a
    simp only [DeltaFix.insert,off,List.mem_cons,List.not_mem_nil,or_false,id_eq,pair]
    by_cases ha : a = 3*n
    · subst a;simp
    by_cases hb : a = 3*n+1
    · subst a;simp
    simp [ha,hb]
  rw [e,pair_goal,Bool.xor_comm,Bool.xor_comm (d (3*n+1))]

private def probe (i j : Nat) (b c : Bool) : Vec := fun l =>
  if l=3*i then b else if l=3*j then c else decide (l=3*i+1 ∨ l=3*j+2)

private theorem read_probe {i j n : Nat} (ij : i < j) (hj : j < n) (b c : Bool) :
    sum n 1 (probe i j b c) = b ∧ sum n 2 (probe i j b c) = c := by
  constructor
  · have a : sum n 1 (probe i j b c) = (b ^^ false) := by
      apply DeltaThree.two _ _ _ _ (Nat.ne_of_lt ij) _ (by omega) hj
      intro t
      by_cases ti : t = i
      · subst t; simp [term,probe,show 3*i+1 ≠ 3*j by omega]
      · have h : probe i j b c (3*t+1) = false := by
          unfold probe
          split <;> first | omega | split <;> first | omega | simp;omega
        rw [term,h];simp [ti]
    simpa using a
  · have a : sum n 2 (probe i j b c) = (false ^^ c) := by
      apply DeltaThree.two _ _ _ _ (Nat.ne_of_lt ij) _ (by omega) hj
      intro t
      by_cases tj : t = j
      · subst t; simp [term,probe,show 3*j+2 ≠ 3*i by omega,show 3*j ≠ 3*i by omega,
          show j ≠ i by omega]
      · have h : probe i j b c (3*t+2) = false := by
          unfold probe
          split <;> first | omega | split <;> first | omega | simp;omega
        rw [term,h];simp [tj]
    simpa using a

private theorem live_bit : ∀ (f : Bool → Bool → Bool) (u v : Bool),
    (∀ b c h k, f b c = f h k →
      ((b ^^ u) && (c ^^ v)) = ((h ^^ u) && (k ^^ v))) →
      u ≠ v → f false false = f true true := by
  intro f u v ok ne
  have a := ok false false (!u) (!v)
  have b := ok true true (!u) (!v)
  exact (by decide +kernel : ∀ x y z p q : Bool, (x=z →
      ((false ^^ p) && (false ^^ q)) = ((!p ^^ p) && (!q ^^ q))) →
      (y=z → ((true ^^ p) && (true ^^ q)) = ((!p ^^ p) && (!q ^^ q))) →
      p ≠ q → x=y) _ _ _ _ _ a b ne

/-- On a slice with two independent columns, a single offset flip
    changes the partition of the four hidden assignments. -/
theorem regular {i j n : Nat} {C : Circuit} (ij : i < j) (hj : j < n)
    (ok : Encodes C n (3*i) (3*j)) : 4*n+1 ≤ C.gates.length := by
  let f := fun d b c => value C (3*n+2) (DeltaFix.insert (off n) d id (probe i j b c))
  have sep (d : Vec) (b c u v : Bool) (h : f d b c = f d u v) :
      ((b ^^ d (3*n)) && (c ^^ d (3*n+1))) = ((u ^^ d (3*n)) && (v ^^ d (3*n+1))) := by
    have a := ok _ _ (by
      intro l _ li lj
      simp [DeltaFix.insert,probe,li,lj]) h
    rw [restrict_goal,restrict_goal,(read_probe ij hj b c).1,(read_probe ij hj b c).2,
      (read_probe ij hj u v).1,(read_probe ij hj u v).2] at a
    exact a
  have diff : f zero false false ≠ f zero true true := by
    intro h
    exact Bool.false_ne_true (sep zero _ _ _ _ h)
  have live (l : Nat) (hl : l ∈ off n) : ∃ x, value C (3*n+2) (DeltaFix.insert (off n) zero id x) ≠
      value C (3*n+2) (DeltaFix.insert (off n) (toggle zero l) id x) := by
    apply Classical.byContradiction
    intro no
    let d := toggle zero l
    have same (b c : Bool) : f zero b c = f d b c :=
      Classical.byContradiction fun ne => no ⟨probe i j b c,ne⟩
    apply diff
    rw [same,same]
    apply live_bit _ _ _ (sep d)
    simp only [off,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> simp [d,toggle,zero]
  obtain ⟨K,len,b,v⟩ := save_general C (3*n+2) (3*n) (off n) zero id
    (by simp [off]) (by simp [off]) (by simp [off];intros;omega)
    ⟨_,_,diff⟩ live 0 (.inl rfl)
  let S := [3*i,3*j]
  have valid : DeltaCore.Valid n S := by
    refine ⟨by simp [S];omega,?_⟩
    intro l hl
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨j,hj,rfl⟩
  have carries : DeltaCore.Carries n S (fun x => eval K x []) := by
    intro x y agree eq
    change value K (3*n) x = value K (3*n) y at eq
    rw [v,v,Bool.xor_left_inj] at eq
    have a := ok _ _ (by
      intro l hl li lj
      by_cases m : l ∈ off n
      · simp [DeltaFix.insert,m]
      have lt : l < 3*n := by simp [off] at m;omega
      simp [DeltaFix.insert,m,agree l lt (by simp [S,li,lj])]) eq
    simpa only [restrict_goal,zero,Bool.xor_false,target] using a
  have low := DeltaSquare.pair n (by omega) S valid (by simp [S]) _ carries
  have high := TailMin.solo_le (n:=3*n) (f:=fun x => eval K x []) (D:=K) (fun _ _ => rfl)
  change K.gates.length + (2+0) ≤ C.gates.length at len
  omega

end DeltaBias
