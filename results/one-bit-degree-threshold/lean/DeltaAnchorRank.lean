import DeltaAnchorShape

/- Rank obstruction for the two anchor cases. On the slice s = 0 record
   both operands of each join. Collisions force the translation law
   regardless of the truth table at the join. -/
namespace DeltaTriTight
open List DeltaTriRank
open DeltaTri (sums term)
open DeltaTriPath (Signal source other)

private def atZero (g : Signal) : Fn := fun x t => g x false t

private theorem xorLaw {g u : Fn} {x y : V} {a b : Bool}
    (l : Law g x y a b) (r : Law u x y a b) :
    Law (fun z t => g z t ^^ u z t) x y a b := by
  intro z t
  dsimp only
  rw [l z t,r z t]
  simp only [Bool.xor_comm,Bool.xor_left_comm]

private theorem constLaw {x y : V} {a b : Bool} (c : Bool) :
    Law (fun _ _ => c) x y a b := by
  intro z t
  simp

private theorem traceJoins {f : Signal} {gs : List Signal} {is : List Nat} {d : Nat}
    (run : DeltaTriJoin.Recipe f gs is d) :
    ∃ key : V → Bool → List Bool, (∀ x a, (key x a).length + 2 = 2*(gs.length + d)) ∧
      ∀ x y a b, (∀ g ∈ gs, Law (atZero g) x y a b) →
        key x a = key y b → Law (atZero f) x y a b := by
  induction run with
  | done => exact ⟨fun _ _ => [],fun _ _ => rfl,fun _ _ _ _ h _ => h _ mem_cons_self⟩
  | perm w _ _ ih =>
    obtain ⟨key,len,ok⟩ := ih
    rw [w.length_eq]
    exact ⟨key,len,fun x y a b h => ok x y a b (fun g hg => h g (w.mem_iff.mpr hg))⟩
  | copy _ ih =>
    obtain ⟨key,len,ok⟩ := ih
    refine ⟨key,fun x a => ?_,fun x y a b h =>
      ok x y a b (fun g hg => h g (by simpa using hg))⟩
    specialize len x a
    simp only [length_cons] at len ⊢
    omega
  | @bit gs is g d i c _ ih =>
    obtain ⟨key,len,ok⟩ := ih
    refine ⟨key,len,fun x y a b h => ok x y a b ?_⟩
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · have inp : Law (fun z _ => z i) x y a b := fun _ _ => rfl
      exact xorLaw (xorLaw (h _ mem_cons_self) inp) (constLaw c)
    exact h u (mem_cons_of_mem _ hu)
  | sign c _ ih =>
    obtain ⟨key,len,ok⟩ := ih
    refine ⟨key,len,fun x y a b h => ok x y a b ?_⟩
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · exact xorLaw (h _ mem_cons_self) (constLaw c)
    exact h u (mem_cons_of_mem _ hu)
  | @join gs is g l d op _ ih =>
    obtain ⟨key,len,ok⟩ := ih
    refine ⟨fun x t => atZero g x t :: atZero l x t :: key x t,fun x t => ?_,?_⟩
    · specialize len x t
      simp only [length_cons] at len ⊢
      omega
    intro x y a b h eq
    simp only [cons.injEq] at eq
    apply ok x y a b _ eq.2.2
    intro u hu
    rcases mem_cons.mp hu with rfl|hu
    · have left := h g mem_cons_self
      have right := h l (mem_cons_of_mem _ mem_cons_self)
      change Law (fun z t => op (atZero g z t) (atZero l z t)) x y a b
      intro z t
      dsimp only
      rw [left z t,right z t,eq.1,eq.2.1]
      simp
    exact h u (mem_cons_of_mem _ (mem_cons_of_mem _ hu))

private theorem traceWitness {f : Wire} {is : List Nat} {d : Nat}
    (run : DeltaTriJoin.Recipe (proj id f) [source,other] is d) :
    Witness (fun x t => f (x,false,t)) (d+1) := by
  obtain ⟨key,len,ok⟩ := traceJoins run
  refine ⟨key,fun x a => ?_,fun x y a b => ok x y a b ?_⟩
  · specialize len x a
    simp only [length_cons,length_nil] at len
    omega
  intro g hg
  rcases mem_cons.mp hg with rfl|hg
  · exact constLaw false
  rw [mem_singleton.mp hg]
  exact fun _ _ => rfl

private theorem parityAffine (m : Nat) : Affine (sums m 0) := by
  induction m with
  | zero => exact .const _
  | succ m ih =>
    have e : sums (m+1) 0 = fun x => sums m 0 x ^^ x (2*m) := by
      funext x
      simp [sums,term]
    rw [e]
    exact ih.add (.raw _)

/- Use y' = 1 + P + y + p as the new even coordinate. The hidden-bit
   difference becomes the inner product on m+1 pairs, up to q. -/
private def shearY (m : Nat) (p : Bool) (x : V) : V := fun i =>
  if i=2*m then sums m 0 x ^^ x (2*m) ^^ p ^^ true else x i

private theorem affineY (m : Nat) (p : Bool) : AffMap (shearY m p) := by
  intro z x y
  funext i
  by_cases e : i=2*m
  · have form := (((parityAffine m).add (.raw (2*m))).add (.const p)).add (.const true)
    simpa only [shearY,shift,DeltaRank.shift,e,ite_true] using form z x y
  simp only [shearY,shift,DeltaRank.shift,e,ite_false]

private theorem shearSums (m : Nat) (p : Bool) (x : V) (c : Nat) (hc : c ≤ 1) :
    sums m c (shearY m p x) = sums m c x := by
  suffices ∀ j ≤ m, sums j c (shearY m p x) = sums j c x from this m (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sums,sums,ih (by omega),term,term]
    simp only [shearY,show 2*j ≠ 2*m by omega,show 2*j+c ≠ 2*m by omega,ite_false]

private theorem shearM (m : Nat) (p q : Bool) (x : V) :
    M m none p q (shearY m p x) = (sums (m+1) 1 x ^^ q) := by
  rw [M,L,shearSums _ _ _ _ (by decide),shearSums _ _ _ _ (by decide)]
  rw [show sums (m+1) 1 x = (sums m 1 x ^^ term m 1 x) by rfl,term]
  simp only [Option.getD_none,Option.isSome_none,Bool.false_eq_true,ite_false,
    shearY,show 2*m+1 ≠ 2*m by omega,ite_true]
  exact (by decide +kernel : ∀ a b u v q p : Bool,
    (a ^^ q ^^ (v && !(b ^^ (b ^^ u ^^ p ^^ true) ^^ p))) = (a ^^ (u && v) ^^ q))
    _ _ _ _ _ _

private theorem fixedM (m : Nat) (c p q : Bool) : ∃ u, Affine u ∧
    ∀ x, M m (some c) p q x = (sums m 1 x ^^ u x) := by
  cases c
  · exact ⟨_,Affine.const q,by simp [M]⟩
  refine ⟨_,(Affine.const q).add (((parityAffine m).add (.const p)).add (.const true)),?_⟩
  intro x
  simp [M,L]

/-- With two marked sources, d copies permit d+1 joins. The difference
    in the remaining hidden variable needs one more join than the
    number of nondegenerate visible pairs. The visible XOR inputs may
    even repeat. -/
theorem Shape.lower {m d : Nat} {a : Option Bool} {p q : Bool} {f : Wire} {is : List Nat}
    (sh : Shape m a p q f) (nd : is.Nodup)
    (run : DeltaTriJoin.Recipe (proj id f) [source,other] is d) :
    m + (if a.isSome then 0 else 1) ≤ d := by
  let _ := nd
  have w := traceWitness run
  have diff (x : Vec) : (f (x,false,false) ^^ f (x,false,true)) = M m a p q x :=
    by simpa using sh.right x false
  cases a with
  | none =>
    change m+1 ≤ d
    have bound := DeltaTriRank.free (w.comp (affineY m p))
      (Nat.succ_pos m) (Affine.const q) (fun x => (diff _).trans (shearM m p q x))
    omega
  | some c =>
    change m ≤ d
    by_cases hm : 0 < m
    · obtain ⟨u,aff,eq⟩ := fixedM m c p q
      have bound := DeltaTriRank.free w hm aff (fun x => (diff x).trans (eq x))
      omega
    omega

end DeltaTriTight
