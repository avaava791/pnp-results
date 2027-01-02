module
public import Complete
public import TwoDAG
@[expose] public section
open LocalTree Tree Profile Enumeration
open scoped Classical
namespace Triangle
variable {p : Nat}

def base (m : Nat) : Tree :=
  .either (.both (.tap 0) (.tap 1)) (.both (.either (.tap 0) (.tap 1)) (bundle m))

def extra (m : Nat) : Nat → Tree
  | 0 => base m
  | n+1 => .either (extra m n) .leaf

def family (m n : Nat) : Grove 2 := fun i => if i.val = 2 then extra m n else bundle m

theorem legal (m n : Nat) : valid (family m n) := by
  intro i
  unfold family
  split
  · next eq =>
      have h0 : ∃ x : Sig 3 0 0, Enc Fin.val i (.tap 0) x :=
        ⟨_,.tap (⟨0,by decide⟩ : Fin 3) (by change 0 < i.val; omega)⟩
      have h1 : ∃ x : Sig 3 0 0, Enc Fin.val i (.tap 1) x :=
        ⟨_,.tap (⟨1,by decide⟩ : Fin 3) (by change 1 < i.val; omega)⟩
      obtain ⟨_,a⟩ := h0
      obtain ⟨_,b⟩ := h1
      obtain ⟨_,c⟩ := wired (r:=0) (b:=0) i m
      induction n with
      | zero =>
        exact ⟨_,.step false (.step true a b) (.step true (.step false a b) c)⟩
      | succ n ih =>
        obtain ⟨_,h⟩ := ih
        exact ⟨_,.step false h .base⟩
  · exact wired i m

def num (a : Bits p) := (Finset.univ.filter (fun i => a i = true)).card

theorem sum_num (a : Bits p) : num a = ∑ i, if a i then 1 else (0 : Nat) := by
  rw [← Finset.sum_filter]
  simp [num]

theorem split_num (a b : Bits p) :
    num a = num (fun i => a i && b i) + num (fun i => a i && !(b i)) := by
  rw [sum_num,sum_num,sum_num,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> cases b i <;> simp

theorem demand (m n : Nat) (v : Fin p → Reading) (a : Bits p)
    (h : Able (extra m n) v a) :
    2*num a ≤ num (fun i => v i 0) + num (fun i => v i 1) + (m+1) + 2*n := by
  induction n generalizing a with
  | succ n ih =>
    obtain ⟨b,l,r⟩ := (either_iff _ _ _ _).mp h
    have one : num (fun i => a i && !(b i)) ≤ 1 := capacity 0 v _ r
    have := ih _ l
    rw [split_num a b]
    omega
  | zero =>
    obtain ⟨b,l,r⟩ := (either_iff _ _ _ _).mp h
    obtain ⟨x,y⟩ := (both_iff _ _ _ _).mp l
    obtain ⟨z,u⟩ := (both_iff _ _ _ _).mp r
    have bound : num (fun i => a i && !(b i)) ≤ m+1 := capacity m v _ u
    obtain ⟨c,f,g⟩ := (either_iff _ _ _ _).mp z
    rw [tap_iff] at x y f g
    have key : 2*num a ≤ num (fun i => v i 0) + num (fun i => v i 1) +
        num (fun i => a i && !(b i)) := by
      rw [sum_num,sum_num,sum_num,sum_num,Nat.two_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      specialize x i
      specialize y i
      specialize f i
      specialize g i
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at *
      by_cases ai : a i = true
      · cases bi : b i
        · cases ci : c i
          · rw [g ⟨⟨ai,bi⟩,ci⟩]; simp [ai]
          · rw [f ⟨⟨ai,bi⟩,ci⟩]; simp [ai]
        · rw [x ⟨ai,bi⟩,y ⟨ai,bi⟩]; simp [ai]
      · simp [ai]
    omega


theorem tooMany (m n : Nat) (h : 3*(m+1)+2*n < 2*p) :
    ¬successful (family m n) p := by
  intro s
  obtain ⟨v,out,f⟩ := (exactPack (order (legal m n))).mp s
  have a : num (fun i => v i 0) ≤ m+1 := capacity m v _ (f 0)
  have b : num (fun i => v i 1) ≤ m+1 := capacity m v _ (f 1)
  have d := demand m n v (fun i => v i 2) (f 2)
  have eq : num (fun i => v i 2) = p := by
    change ∀ j, v j 2 = true at out
    simp [num,out]
  omega

theorem extraCost (m n cap : Nat) (v : Reading) :
    (extra m n).price cap v = min cap ((base m).price cap v + n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.min_eq_right]
    · rfl
    · simp [base,price]
  | succ n ih =>
    rw [extra,price,ih,price]
    omega

theorem protect (m n : Nat) : resistant (family m n) (2*(m+1)+n) := by
  apply protection
  intro v out
  change v 2 = false at out
  have all : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [all,Finset.sum_insert (by decide),Finset.sum_pair (by decide)]
  let b := 2*(m+1)+n
  change b ≤ (if v 0 then 0 else (bundle m).price b v) +
    ((if v 1 then 0 else (bundle m).price b v) +
    (if v 2 then 0 else (extra m n).price b v))
  rw [out,extraCost,base]
  cases a : v 0 <;> cases c : v 1 <;>
    simp only [price,bundlePrice,a,c,Bool.false_eq_true,ite_false,ite_true] <;>
    unfold b <;> omega

theorem exampleDAG (r : Nat) (hr : 0 < r) :
    ∃ G : DAG.Graph, G.shared.card = 2 ∧ G.Packed r ∧ ¬G.Packed (r+1) ∧
      G.Exact (r+(r+2)/3) := by
  let m := 2*((r+2)/3)-2
  let n := r+(r+2)/3-2*(m+1)
  have val : 2*(m+1)+n = r+(r+2)/3 := by unfold n m; omega
  have large : 3*(m+1)+2*n < 2*(r+1) := by unfold n m; omega
  obtain ⟨G,card,packs,stops⟩ := Build.compile _ (legal m n)
  have no := mt (packs (r+1)).mp (tooMany m n large)
  have lb : ∀ b < r+(r+2)/3, ¬G.Stop b := by
    intro b lt stop
    obtain ⟨x,w,h,o,d⟩ := (stops b).mp stop
    have := protect m n x w h o
    omega
  refine ⟨G,card,?_,no,G.two_upper hr no card,lb⟩
  by_contra absent
  cases r with
  | zero => omega
  | succ r =>
    by_cases zero : r = 0
    · subst r
      have stop := G.upper 1 absent
      simp [Upper.H] at stop
      exact lb 0 (by decide) stop
    · exact lb _ (by omega : r+(r+2)/3 < r+1+(r+1+2)/3) (G.two_upper (by omega) absent card)

theorem two (r : Nat) (hr : 0 < r) : M 2 r = r+(r+2)/3 := by
  apply le_antisymm
  · obtain ⟨G,card,_,no,_,lb⟩ := Build.sharp 2 r hr
    exact le_of_not_gt (fun lt => lb _ lt (G.two_upper hr no card))
  · exact (Build.dagMaximum 2 r hr).2 (exampleDAG r hr)

#print axioms demand
#print axioms tooMany
#print axioms protect
#print axioms exampleDAG
#print axioms two
end Triangle
