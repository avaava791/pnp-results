import DeltaAnchorBasic

/- Distinguishing two visible coordinates in the anchor problems. At
   most two ordinary pairs are needed for three distinguishable rows.
   A row comparison may use its own visible background. -/
namespace DeltaTriTight
open DeltaBase
open DeltaTri (insertAt put clip sum_eq term)

variable {m i j : Nat} {a : Option Bool} {p q : Bool} {f : Wire}

private def labelA (m : Nat) (a : Option Bool) (p q : Bool) (x : Vec) :=
  (L m a p x, M m a p q x)

private theorem Shape.differA (sh : Shape m a p q f) {x y : Vec}
    (ne : labelA m a p q x ≠ labelA m a p q y) :
    ∃ s t, f (x,s,t) ≠ f (y,s,t) := by
  apply Classical.byContradiction
  intro no
  have eq (s t : Bool) : f (x,s,t) = f (y,s,t) :=
    Classical.byContradiction (fun h => no ⟨s,t,h⟩)
  apply ne
  apply Prod.ext
  · have e := sh.left x false
    rw [eq,eq true false,sh.left] at e
    simpa [labelA] using e.symm
  have e := sh.right x false
  rw [eq,eq false true,sh.right] at e
  simpa [labelA] using e.symm

private def rowA (i j w d : Nat) : Vec := fun l =>
  if l=i then w.testBit 0 else if l=j then w.testBit 1 else decide (l=d)

/- The selected rows are 00, 10 and the low two bits of w.
   The three remaining entries are the positions to set to one
   in the background for comparisons (0,1), (0,w), (1,w).
   Position 6 is outside all small instances. -/
private def tableA (m : Nat) (p : Bool) (i j : Nat) : Nat × Nat × Nat × Nat :=
  let ci := i ^^^ 1
  let cj := j ^^^ 1
  let last := decide (2*m ≤ j)
  if i/2 = j/2 then (if last && !p then 2 else 3,6,6,6)
  else if j%2 = 0 then
    if i%2 = 0 then (2,6,6,if last then ci else cj)
    else (2,ci,6,6)
  else if last then (2,ci,if p then cj else 6,if p then cj else 6)
  else (2,ci,cj,ci)

private def edgeA (m : Nat) (a : Option Bool) (p q : Bool) (i j w v d : Nat) :=
  decide (labelA m a p q (rowA i j w d) ≠ labelA m a p q (rowA i j v d))

private def checkA (m : Nat) (a : Option Bool) (p q : Bool) (i j : Nat) : Bool :=
  let (w,d,e,t) := tableA m p i j
  edgeA m a p q i j 0 1 d && edgeA m a p q i j 0 w e && edgeA m a p q i j 1 w t

set_option maxHeartbeats 2000000 in
private theorem checkedA :
    ∀ a : Option Bool, ∀ m : Fin 3, ∀ p q : Bool, ∀ i j : Fin 6,
      i.val < j.val → j.val < size m a → checkA m a p q i j := by
  intro a
  cases a with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

private def BrokenA (f : Wire) (i j : Nat) (g : Op) : Prop :=
  ∃ x y : Point, x.2 = y.2 ∧ (∀ l, l ≠ i → l ≠ j → raw l x = raw l y) ∧
    g (raw i x) (raw j x) = g (raw i y) (raw j y) ∧ f x ≠ f y

private theorem Shape.smallA (sh : Shape m a p q f) (hm : m < 3) (order : i < j)
    (bound : j < size m a) (g : Op) : BrokenA f i j g := by
  let code := fun w : Nat => g (w.testBit 0) (w.testBit 1)
  have collision {w v d : Nat} (e : edgeA m a p q i j w v d) (eq : code w = code v) :
      BrokenA f i j g := by
    have good : labelA m a p q (rowA i j w d) ≠ labelA m a p q (rowA i j v d) :=
      of_decide_eq_true e
    obtain ⟨s,t,ne⟩ := sh.differA good
    refine ⟨(rowA i j w d,s,t),(rowA i j v d,s,t),rfl,?_,?_,ne⟩
    · intro l li lj
      simp [raw,rowA,li,lj]
    simpa [raw,rowA,Ne.symm (Nat.ne_of_lt order),code] using eq
  have t : j < 6 := by unfold size at bound; split at bound <;> omega
  have cert := checkedA a ⟨m,hm⟩ p q ⟨i,by omega⟩ ⟨j,t⟩ order bound
  change checkA m a p q i j = true at cert
  let z := tableA m p i j
  have data : edgeA m a p q i j 0 1 z.2.1 ∧ edgeA m a p q i j 0 z.1 z.2.2.1 ∧
      edgeA m a p q i j 1 z.1 z.2.2.2 := by
    unfold checkA at cert
    simpa only [z,Bool.and_eq_true,and_assoc] using cert
  have pigeon : code 0 = code 1 ∨ code 0 = code z.1 ∨ code 1 = code z.1 :=
    (by decide : ∀ a b c : Bool, a=b ∨ a=c ∨ b=c) _ _ _
  rcases pigeon with eq|eq|eq
  · exact collision data.1 eq
  · exact collision data.2.1 eq
  exact collision data.2.2 eq

private theorem Shape.smallSep (sh : Shape m a p q f) (hm : m < 3) : Separate (size m a) f := by
  intro i hi j hj ne g
  rcases Nat.lt_or_gt_of_ne ne with lo|lo
  · exact sh.smallA hm lo hj g
  obtain ⟨x,y,e,raw,op,diff⟩ := sh.smallA hm lo hi (fun u v => g v u)
  exact ⟨x,y,e,fun l h b => raw l b h,op,diff⟩

private theorem Shape.pinZeroA (sh : Shape (m+1) a p q f) (hj : j < m+1) :
    Shape m a p q (f ∘ pin j (fun _ => false)) := by
  let r := insertAt j (fun _ => false)
  have last (x : Vec) (i : Nat) (hi : 2*j+1 < i) : r x i = x (i-2) := by
    simp [r,insertAt,put,clip,show ¬ i < 2*j by omega,show ¬ i ≤ 2*j+1 by omega]
  have first (x : Vec) : L (m+1) a p (r x) = L m a p x := by
    rw [L,L,last _ _ (by omega),show 2*(m+1)-2=2*m by omega]
    unfold r
    rw [sum_eq hj _ _ _ (by decide)]
    simp [term]
  have second (x : Vec) : M (m+1) a p q (r x) = M m a p q x := by
    rw [M,M,first,last _ _ (by omega),show 2*(m+1)+1-2=2*m+1 by omega]
    unfold r
    rw [sum_eq hj _ _ _ (by decide)]
    simp [term]
  constructor
  · intro x t
    rw [←first x]
    exact sh.left (r x) t
  intro x s
  rw [←second x]
  exact sh.right (r x) s

private def AwayA (t i : Nat) := i < 2*t ∨ 2*t+1 < i

private theorem skipA (i j : Nat) : ∃ t < 3, AwayA t i ∧ AwayA t j := by
  by_cases h : AwayA 0 i ∧ AwayA 0 j
  · exact ⟨0,by decide,h⟩
  by_cases s : AwayA 1 i ∧ AwayA 1 j
  · exact ⟨1,by decide,s⟩
  refine ⟨2,by decide,?_⟩
  unfold AwayA at h s ⊢
  omega

private theorem forgetA {t : Nat} (x : Point) (hi : AwayA t i) :
    raw i (pin t (fun _ => false) x) = raw (clip t i) x := by
  have h : ¬(2*t ≤ i ∧ i ≤ 2*t+1) := by unfold AwayA at hi;omega
  simp [pin,raw,insertAt,put,h]

private theorem clip_neA {t : Nat} (hi : AwayA t i) (hj : AwayA t j) (ne : i ≠ j) :
    clip t i ≠ clip t j := by
  unfold AwayA at hi hj
  unfold clip
  split <;> split <;> omega

private theorem clip_ltA {t : Nat} (ht : t < m+1) (hi : AwayA t i) (e : i < size (m+1) a) :
    clip t i < size m a := by
  unfold AwayA at hi
  unfold size at e ⊢
  unfold clip
  split <;> omega

/-- Pin an ordinary pair disjoint from the two chosen coordinates to
    zero until at most two ordinary pairs remain. -/
theorem Shape.separate (sh : Shape m a p q f) : Separate (size m a) f := by
  induction m generalizing f with
  | zero => exact sh.smallSep (by decide)
  | succ m ih =>
    by_cases e : m+1 < 3
    · exact sh.smallSep e
    intro i hi j hj ne g
    obtain ⟨t,small,li,lj⟩ := skipA i j
    have ht : t < m+1 := by omega
    let r := DeltaTriTight.pin t (fun _ => false)
    have sub := ih (sh.pinZeroA ht)
    obtain ⟨x,y,eq,rest,col,diff⟩ := sub (clip t i) (clip_ltA ht li hi)
      (clip t j) (clip_ltA ht lj hj) (clip_neA li lj ne) g
    refine ⟨r x,r y,eq,?_,?_,diff⟩
    · intro l ni nj
      by_cases h : AwayA t l
      · exact (forgetA x h).trans
          ((rest _ (clip_neA h li ni) (clip_neA h lj nj)).trans (forgetA y h).symm)
      have hit : 2*t ≤ l ∧ l ≤ 2*t+1 := by unfold AwayA at h;omega
      simp [r,DeltaTriTight.pin,raw,insertAt,put,hit]
    unfold r
    rw [forgetA x li,forgetA x lj,forgetA y li,forgetA y lj]
    exact col

end DeltaTriTight
