import DeltaTriAnchorRows
import DeltaTriAnchorWeight
import DeltaTriResult
import DeltaTriCheck

/- Factoring out the only unbounded circuit-size hypothesis. The
   response condition and both small sizes are unconditional. -/
namespace DeltaTriAnchor
open Cone HalfFamily DeltaSpec LiftMap LiftSpec
open DeltaCore (pack get inside)
open DeltaTri (sums term turn)
open DeltaForm (Vec)
open DeltaRank (word)
open DeltaDescent (miss)

def PairBound (n : Nat) : Prop :=
  ∀ i j, Free n i → Free n j → i < j → ∀ C, Encodes C n i j → 3*n+1 ≤ C.gates.length

private theorem table02 :
    DeltaTriCheck.Certificate (goal 1) 4 0 2 19 1 0
      [0x2383fa0201006406bf51ffff, 0x5a438b48707e002d21c1f800, 0x7dfc78020000881027e607ff, 0x5c7c0b8f8180002e3e060000] := by
  unfold DeltaTriCheck.Certificate
  decide +kernel

private theorem table03 :
    DeltaTriCheck.Certificate (goal 1) 4 0 3 13 1 0
      [0x187c344122e29fb7, 0x1c77e3b81ff8ee07f, 0x1ff8ffc7e03ff1f80, 0x1c70920000021d048] := by
  unfold DeltaTriCheck.Certificate
  decide +kernel

private theorem table23 :
    DeltaTriCheck.Certificate (goal 1) 4 2 3 18 1 0
      [0x2e438b90e0f800b90e0f800, 0x2c7c0b1f030000b1f030000, 0x13bff21100851095aab7fff, 0x11bc7902000220615f387ff] := by
  unfold DeltaTriCheck.Certificate
  decide +kernel

theorem one : PairBound 1 := by
  intro i j hi hj lt C ok
  unfold Free at hi hj
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ :
      (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
  · exact DeltaTriCheck.estimate (C:=C) (goal:=goal 1) (m:=4) (k:=0) (i:=0) (j:=2) ok table02
  · exact DeltaTriCheck.estimate (C:=C) (goal:=goal 1) (m:=4) (k:=0) (i:=0) (j:=3) ok table03
  · exact DeltaTriCheck.estimate (C:=C) (goal:=goal 1) (m:=4) (k:=0) (i:=2) (j:=3) ok table23

theorem two : PairBound 2 := by
  intro i j hi hj lt C ok
  have agree (x : Vec) : goal 2 x = DeltaTriSmall.goal x := by
    simp [goal,DeltaTriSmall.goal,sums,term,Bool.xor_comm]
  apply DeltaTriSmall.lower (i:=i) (j:=j) _ _ lt
  · intro x y h e
    rw [← agree,← agree]
    exact ok x y h e
  · unfold Free at hi
    simp [DeltaTriSmall.heavy]
    omega
  · unfold Free at hj
    simp [DeltaTriSmall.heavy]
    omega

theorem project (n : Nat) (x : Vec) : fn n (word (2*n+2) x) = goal n x := by
  have h (t : Nat) (ht : t ≤ n) (c : Nat) (hc : c ≤ 1) :
      sums t c (pack (word (2*n+2) x)) = sums t c x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [sums,sums,ih (by omega),term,term,get x (by omega),get x (by omega)]
  rw [fn,goal,goal,h n (by omega) 1 (by decide),h n (by omega) 0 (by decide),
    get x (by omega),get x (by omega)]

theorem robust {V : Nat → Bool} {n i j : Nat} (hi : Free n i) (hj : Free n j) (ij : i < j)
    (vi : V i = false) (vj : V j = false)
    (lower : ∀ C, Encodes C n i j → 3*n+1 ≤ C.gates.length) :
    Robust (2*n+2) (3*n+1) (fn n) V := by
  let w := word (2*n+2)
  have same (x y : Vec) (e : Agrees n i j x y) : Same (2*n+2) V (w x) (w y) := by
    intro l hl v
    have f := e l hl (by intro h;subst l;simp [vi] at v) (by intro h;subst l;simp [vj] at v)
    simp [w,word,hl,f]
  constructor
  · intro E sm
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_lt sm (lower E _)
    intro x y e eq
    rw [← project,← project]
    exact Classical.byContradiction fun ne => no ⟨_,inside _ _,_,inside _ _,same _ _ e,eq,ne⟩
  intro a ha
  obtain ⟨x,y,z,h,k,p,q,r⟩ := triple hi hj ij ha
  have flip_w (v : Vec) : flip (w v) a = w (turn a v) := by
    have len : (w v).length = 2*n+2 := by simp [w,word]
    apply bits_eq (n:=2*n+2) (by rw [flip_length,len]) (by simp [w,word])
    intro b hb
    by_cases e : a = b
    · subst b
      rw [flip_get _ _ (by omega)]
      change (!pack (word _ v) a) = pack (word _ (turn a v)) a
      rw [get _ ha,get _ ha]
      simp [turn]
    · rw [flip_other _ _ _ e]
      simp [w,word,hb,turn,Ne.symm e]
  have ans (v : Vec) : response (fn n) a (w v) = resp n a v := by
    rw [response,flip_w]
    unfold w
    rw [project,project];rfl
  refine ⟨_,inside _ _,_,inside _ _,_,inside _ _,same _ _ h,same _ _ k,?_⟩
  change Three _ _ (w x) (w y) (w z)
  simp only [Three,ans]
  exact ⟨p,q,r⟩

private theorem marked (n : Nat) :
    (heavy n).Nodup ∧ ∀ i ∈ heavy n, Free n i := by
  obtain ⟨nd,h⟩ := DeltaTri.valid n
  constructor
  · rw [heavy,List.nodup_append]
    refine ⟨nd,?_,?_⟩
    · simp
    · intro i hi b hj
      obtain ⟨a,_⟩ := h i hi
      simp at hj
      omega
  · intro i hi
    rw [heavy,List.mem_append] at hi
    unfold Free
    rcases hi with hi|hi
    · obtain ⟨a,b⟩ := h i hi
      omega
    · simp at hi
      omega

theorem robust_pair {n : Nat} {V : Nat → Bool} (bound : PairBound n) (two : 2 ≤ (miss (heavy n) V).length) :
    Robust (2*n+2) (3*n+1) (fn n) V := by
  obtain ⟨nd,v⟩ := marked n
  have d : (miss (heavy n) V).Nodup := nd.filter _
  obtain ⟨i,j,ne,hi,hj⟩ : ∃ i j, i ≠ j ∧ i ∈ miss (heavy n) V ∧ j ∈ miss (heavy n) V := by
    generalize miss (heavy n) V = l at two d ⊢
    match l with
    | [] => simp at two
    | [_] => simp at two
    | i::j::s =>
      exact ⟨i,j,fun eq => (List.nodup_cons.mp d).1 (by simp [eq]),by simp,by simp⟩
  obtain ⟨ui,vi⟩ := List.mem_filter.mp hi
  obtain ⟨uj,vj⟩ := List.mem_filter.mp hj
  simp only [Bool.not_eq_true'] at vi vj
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact robust (v i ui) (v j uj) h vi vj (bound _ _ (v i ui) (v j uj) h)
  · exact robust (v j uj) (v i ui) h vj vi (bound _ _ (v j uj) (v i ui) h)

theorem of_pairs (h : ∀ n, 3 ≤ n → PairBound n) : TwoOmissions := by
  intro n hn V twoMiss
  apply robust_pair _ twoMiss
  obtain rfl|rfl|ge : n=1 ∨ n=2 ∨ 3 ≤ n := by omega
  · exact one
  · exact two
  · exact h n ge

theorem reduced (h : ∀ n, 3 ≤ n → PairBound n) (H : Nat) (pos : 1 ≤ H) :
    ∃ d, DeltaTri.Optimal H d ∧ d ≤ MaxAffine.rate H ∧ MaxAffine.rate H ≤ H ∧
      (H-d)*(H-d+12) ≤ 8*H :=
  bounds (of_pairs h) H pos

theorem reduced_limit (h : ∀ n, 3 ≤ n → PairBound n) (j : Nat) :
    ∃ H₀, ∀ H ≥ H₀, ∃ d, DeltaTri.Optimal H d ∧ d ≤ H ∧ j*(H-d) < H :=
  limit (of_pairs h) j

theorem exact_size {n : Nat} (hn : 1 ≤ n) (h : PairBound n) :
    TailMin.solo (2*n+2) (fn n) = 3*n+1 := by
  obtain ⟨C,len,v⟩ := TailMin.solo_optimal (2*n+2) (fn n)
  refine Nat.le_antisymm (upper n) ?_
  rw [← len]
  apply h 0 2 (by unfold Free;omega) (by unfold Free;omega) (by decide)
  intro x y _ eq
  rw [← project,← project,← v _ (inside _ _),← v _ (inside _ _)]
  exact eq

end DeltaTriAnchor
