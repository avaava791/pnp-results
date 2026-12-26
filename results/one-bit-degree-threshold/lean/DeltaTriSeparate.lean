import DeltaTriClean
import DeltaTriProblem
import DeltaTriPin

/- Visible separation. A nonconstant two-hidden-bit face forces the
   encoder's partition, recorded by three differences from row 00.
   For two visible pairs a small table gives three rows of each pair
   of selected inputs, with pairwise distinguishable partitions. -/
namespace DeltaTriTight
open DeltaBase
open DeltaTri (insertAt put clip)

variable {m i j : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

private def label (g : Op) :=
  (g false false ^^ g false true, g false false ^^ g true false,
    g false false ^^ g true true)
private def zero := (false,false,false)

private theorem Enc.label_eq (enc : Enc m a p q f) (x : Vec)
    (active : label (target m a p q x) ≠ zero) :
    label (target m a p q x) = label (fun s t => f (x,s,t)) := by
  have h (s t : Bool) :
      (target m a p q x false false ^^ target m a p q x s t) =
      (f (x,false,false) ^^ f (x,s,t)) := by
    by_cases same : f (x,false,false) = f (x,s,t)
    · rw [enc x _ _ _ _ same,same];simp
    have diff : target m a p q x false false ≠ target m a p q x s t := by
      intro eq
      apply active
      have all (u v : Bool) :
          target m a p q x false false = target m a p q x u v := by
        have : f (x,false,false) = f (x,u,v) ∨ f (x,s,t) = f (x,u,v) :=
          (by decide : ∀ a b c : Bool, a ≠ b → a=c ∨ b=c) _ _ _ same
        rcases this with e|e
        · exact enc _ _ _ _ _ e
        exact eq.trans (enc _ _ _ _ _ e)
      unfold label zero
      rw [← all false true,← all true false,← all true true]
      simp
    exact (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a ^^ b) = (c ^^ d)) _ _ _ _ diff same
  unfold label
  exact congr (congrArg Prod.mk (h false true))
    (congr (congrArg Prod.mk (h true false)) (h true true))

private def distinct (m : Nat) (a : Option Bool) (p q : Bool) (x y : Vec) : Bool :=
  let u := label (target m a p q x)
  let v := label (target m a p q y)
  decide (u ≠ zero ∧ v ≠ zero ∧ u ≠ v)

private theorem Enc.differ (enc : Enc m a p q f) {x y : Vec}
    (good : distinct m a p q x y) : ∃ s t, f (x,s,t) ≠ f (y,s,t) := by
  unfold distinct at good
  obtain ⟨vx,vy,ne⟩ := of_decide_eq_true good
  apply Classical.byContradiction
  intro none
  apply ne
  rw [enc.label_eq x vx,enc.label_eq y vy]
  congr 1
  funext s t
  exact Classical.byContradiction (fun h => none ⟨s,t,h⟩)

private def row (i j w d : Nat) : Vec := fun l =>
  if l=i then w.testBit 0 else if l=j then w.testBit 1 else d.testBit l

/-- Each table entry gives the third row (the first two are 00 and
    10), and three background assignments, one for each pair of rows.
    Coordinates are numbered from the least significant bit. -/
private def table (p q : Bool) : Nat → Nat → Nat × Nat × Nat × Nat
  | 0,1 => (3,16,16,16)
  | 0,2 => (2,16,16,18)
  | 0,3 => (2,16,20,16)
  | 0,4 => (2,32,if q then 0 else 12,if q then 0 else 2)
  | 0,5 => (2,16,if q then 0 else 12,if q then 0 else 2)
  | 1,2 => (2,17,16,16)
  | 1,3 => (2,17,20,17)
  | 1,4 => (2,33,if q then 0 else 12,if q then 0 else 1)
  | 1,5 => (2,17,if q then 0 else 12,if q then 0 else 1)
  | 2,3 => (3,16,16,16)
  | 2,4 => (2,32,if q then 0 else 3,if q then 0 else 3)
  | 2,5 => (2,16,if q then 0 else 3,if q then 0 else 3)
  | 3,4 => (2,36,if q then 0 else 3,if q then 0 else 3)
  | 3,5 => (2,20,if q then 0 else 3,if q then 0 else 3)
  | 4,5 => (2,if q then 0 else 3,if q then 0 else 3,if p then 1 else 0)
  | _,_ => (0,0,0,0)

private def edge (a : Option Bool) (p q : Bool) (i j w v d : Nat) :=
  distinct 2 a p q (row i j w d) (row i j v d)

private def check (a : Option Bool) (p q : Bool) (i j : Nat) : Bool :=
  let (w,d,e,t) := table p q i j
  edge a p q i j 0 1 d && edge a p q i j 0 w e && edge a p q i j 1 w t

set_option maxHeartbeats 2000000 in
private theorem checked :
    ∀ a : Option Bool, ∀ p q : Bool, ∀ i j : Fin 6,
      i.val < j.val → j.val < size 2 a → check a p q i j := by
  intro a
  cases a with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

private def Broken (f : Wire) (i j : Nat) (g : Op) : Prop :=
  ∃ x y : Point, x.2 = y.2 ∧ (∀ l, l ≠ i → l ≠ j → raw l x = raw l y) ∧
    g (raw i x) (raw j x) = g (raw i y) (raw j y) ∧ f x ≠ f y

private theorem Enc.two (enc : Enc 2 a p q f) (order : i < j)
    (bound : j < size 2 a) (g : Op) : Broken f i j g := by
  let code := fun w : Nat => g (w.testBit 0) (w.testBit 1)
  have collision {w v d : Nat} (e : edge a p q i j w v d) (eq : code w = code v) :
      Broken f i j g := by
    obtain ⟨s,t,ne⟩ := enc.differ (x:=row i j w d) (y:=row i j v d) e
    refine ⟨(row i j w d,s,t),(row i j v d,s,t),rfl,?_,?_,ne⟩
    · intro l li lj
      simp [raw,row,li,lj]
    simpa [raw,row,Ne.symm (Nat.ne_of_lt order),code] using eq
  have t : j < 6 := by unfold size at bound; split at bound <;> omega
  have cert := checked a p q ⟨i,by omega⟩ ⟨j,t⟩ order bound
  change check a p q i j = true at cert
  let z := table p q i j
  have data : edge a p q i j 0 1 z.2.1 ∧ edge a p q i j 0 z.1 z.2.2.1 ∧
      edge a p q i j 1 z.1 z.2.2.2 := by
    unfold check at cert
    simpa only [z,Bool.and_eq_true,and_assoc] using cert
  have pigeon : code 0 = code 1 ∨ code 0 = code z.1 ∨ code 1 = code z.1 :=
    (by decide : ∀ a b c : Bool, a=b ∨ a=c ∨ b=c) _ _ _
  rcases pigeon with eq|eq|eq
  · exact collision data.1 eq
  · exact collision data.2.1 eq
  exact collision data.2.2 eq

private theorem two_separate (enc : Enc 2 a p q f) : Separate (size 2 a) f := by
  intro i hi j hj ne g
  rcases Nat.lt_or_gt_of_ne ne with lo|lo
  · exact enc.two lo hj g
  obtain ⟨x,y,e,raw,op,diff⟩ := enc.two lo hi (fun u v => g v u)
  exact ⟨x,y,e,fun l h b => raw l b h,op,diff⟩

private def Away (t i : Nat) := i < 2*t ∨ 2*t+1 < i

private theorem skip (i j : Nat) : ∃ t < 3, Away t i ∧ Away t j := by
  by_cases h : Away 0 i ∧ Away 0 j
  · exact ⟨0,by decide,h⟩
  by_cases s : Away 1 i ∧ Away 1 j
  · exact ⟨1,by decide,s⟩
  refine ⟨2,by decide,?_⟩
  unfold Away at h s ⊢
  omega

private theorem forget {t : Nat} (x : Point) (hi : Away t i) :
    raw i (pin t (fun _ => false) x) = raw (clip t i) x := by
  have h : ¬(2*t ≤ i ∧ i ≤ 2*t+1) := by unfold Away at hi;omega
  simp [pin,raw,insertAt,put,h]

private theorem clip_ne {t : Nat} (hi : Away t i) (hj : Away t j) (ne : i ≠ j) :
    clip t i ≠ clip t j := by
  unfold Away at hi hj
  unfold clip
  split <;> split <;> omega

private theorem clip_lt {t : Nat} (ht : t < m+1) (hi : Away t i) (e : i < size (m+1) a) :
    clip t i < size m a := by
  unfold Away at hi
  unfold size at e ⊢
  unfold clip
  split <;> omega

/-- No two visible sources can enter one binary gate as their sole
    common use. Keep the selected coordinates and remove another pair
    until only two ordinary pairs remain. -/
theorem Enc.separate (enc : Enc m a p q f) (hm : 2 ≤ m) : Separate (size m a) f := by
  induction m generalizing p q f with
  | zero => omega
  | succ m ih =>
    by_cases e : m+1 = 2
    · have t : m=1 := by omega
      subst m
      exact two_separate enc
    intro i hi j hj ne g
    obtain ⟨t,small,li,lj⟩ := skip i j
    have ht : t < m+1 := by omega
    let r := DeltaTriTight.pin t (fun _ => false)
    have sub := ih (enc.pin ht (fun _ => false)) (by omega)
    obtain ⟨x,y,eq,rest,col,diff⟩ := sub (clip t i) (clip_lt ht li hi)
      (clip t j) (clip_lt ht lj hj) (clip_ne li lj ne) g
    refine ⟨r x,r y,eq,?_,?_,diff⟩
    · intro l ni nj
      by_cases h : Away t l
      · exact (forget x h).trans
          ((rest _ (clip_ne h li ni) (clip_ne h lj nj)).trans (forget y h).symm)
      have hit : 2*t ≤ l ∧ l ≤ 2*t+1 := by unfold Away at h;omega
      simp [r,DeltaTriTight.pin,raw,insertAt,put,hit]
    unfold r
    rw [forget x li,forget x lj,forget y li,forget y lj]
    exact col

end DeltaTriTight
