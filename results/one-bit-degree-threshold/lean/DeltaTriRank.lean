import DeltaTriCore

/- Rank lower bound for an arbitrary affine circuit with sequential products.
   Record the two operands at each product.  A collision is an affine
   translation for the output.  Its hidden-bit difference cannot have
   such a translation on any nontrivial pair block. -/
namespace DeltaTriRank
open HalfFamily List
open DeltaTri (sums term insertAt put clip sum_eq)

abbrev V := Nat → Bool
abbrev Fn := V → Bool → Bool
abbrev shift := DeltaRank.shift

def Affine (f : V → Bool) : Prop :=
  ∀ z x y, f (shift z x y) = (f z ^^ (f x ^^ f y))

def AffMap (T : V → V) : Prop :=
  ∀ z x y, T (shift z x y) = shift (T z) (T x) (T y)

def Law (f : Fn) (x y : V) (a b : Bool) : Prop :=
  ∀ z s, f (shift z x y) (s ^^ (a ^^ b)) = (f z s ^^ (f x a ^^ f y b))

/-- A table of at most 2p bits whose collisions force the translation law.
    The operands of p products are one such table. -/
def Witness (f : Fn) (p : Nat) : Prop :=
  ∃ recd : V → Bool → Bits, (∀ x a, (recd x a).length = 2*p) ∧
    ∀ x y a b, recd x a = recd y b → Law f x y a b

/-- The free affine closure of raw inputs, the hidden bit, and prior products. -/
inductive Span (gs : List Fn) : Fn → Prop
| raw (i : Nat) : Span gs (fun x _ => x i)
| hidden : Span gs (fun _ s => s)
| fixed (c : Bool) : Span gs (fun _ _ => c)
| prior {g : Fn} (h : g ∈ gs) : Span gs g
| xor {g h : Fn} : Span gs g → Span gs h → Span gs (fun x s => g x s ^^ h x s)

/-- The products need not be disjoint. Both operands can use the entire
    free affine closure of all previously computed products. -/
inductive Program (f : Fn) : List Fn → Nat → Prop
| done {gs : List Fn} : Span gs f → Program f gs 0
| step {gs : List Fn} {a b : Fn} {p : Nat} : Span gs a → Span gs b →
    Program f ((fun x s => a x s && b x s) :: gs) p → Program f gs (p+1)

variable {f g : Fn} {x y : V} {a b : Bool} {p m i : Nat} {gs : List Fn}
  {u v : V → Bool} {T : V → V}

theorem Span.law (h : Span gs f) (good : ∀ g ∈ gs, Law g x y a b) : Law f x y a b := by
  induction h with
  | raw => exact fun _ _ => rfl
  | hidden => exact fun _ _ => rfl
  | fixed c => intro;intro;cases c <;> rfl
  | prior h => exact good _ h
  | xor _ _ ih jh =>
    intro z s
    dsimp only
    rw [ih z s,jh z s]
    simp only [Bool.xor_comm,Bool.xor_left_comm]

private theorem Program.table (h : Program f gs p) :
    ∃ recd : V → Bool → Bits, (∀ x a, (recd x a).length = 2*p) ∧
      ∀ x y a b, (∀ g ∈ gs, Law g x y a b) → recd x a = recd y b → Law f x y a b := by
  induction h with
  | done h => exact ⟨fun _ _ => [],fun _ _ => rfl,fun _ _ _ _ good _ => h.law good⟩
  | @step gs l r p left right _ ih =>
    obtain ⟨recd,len,law⟩ := ih
    refine ⟨fun x s => l x s :: r x s :: recd x s,fun x s => ?_,?_⟩
    · rw [length_cons,length_cons,len];omega
    intro x y a b good eq
    simp only [cons.injEq] at eq
    apply law x y a b _ eq.2.2
    intro u hu
    rcases mem_cons.mp hu with rfl|h
    · intro z s
      dsimp only
      rw [left.law good z s,right.law good z s,eq.1,eq.2.1]
      simp
    exact good u h

theorem Program.witness (h : Program f [] p) : Witness f p := by
  obtain ⟨recd,len,law⟩ := h.table
  exact ⟨recd,len,fun x y a b => law x y a b (by simp)⟩

theorem Witness.comp (h : Witness f p) (law : AffMap T) :
    Witness (fun x s => f (T x) s) p := by
  obtain ⟨r,l,ok⟩ := h
  refine ⟨fun x s => r (T x) s,fun x s => l _ _,fun x y a b e z s => ?_⟩
  dsimp only
  rw [law]
  exact ok (T x) (T y) a b e (T z) s

theorem Affine.const (b : Bool) : Affine (fun _ => b) :=
  fun _ _ _ => by cases b <;> rfl

theorem Affine.raw (i : Nat) : Affine (fun x => x i) := fun _ _ _ => rfl

theorem Affine.add (hu : Affine u) (hv : Affine v) :
    Affine (fun x => u x ^^ v x) := by
  intro z x y
  dsimp only
  rw [hu,hv]
  simp only [Bool.xor_comm,Bool.xor_left_comm]

theorem Affine.comp (hu : Affine u) (law : AffMap T) : Affine (fun x => u (T x)) := by
  intro z x y
  dsimp only
  rw [law,hu]

private def zero : V := fun _ => false
private def unit (i : Nat) : V := fun j => decide (j = i)
private def flipAt (x : V) (i : Nat) : V := shift x (unit i) zero

private theorem initial_eq (m : Nat) (x y : V) (e : ∀ i < 2*m, x i = y i) :
    sums m 1 x = sums m 1 y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sums,sums,ih (fun i hi => e i (by omega))]
    simp only [term,e (2*m) (by omega),e (2*m+1) (by omega)]

private theorem partials (hi : i < m) (z : V) :
    (sums m 1 (flipAt z (2*i)) ^^ sums m 1 z) = z (2*i+1) ∧
    (sums m 1 (flipAt z (2*i+1)) ^^ sums m 1 z) = z (2*i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i
      have same (k) (hk : 2*m ≤ k) : sums m 1 (flipAt z k) = sums m 1 z := by
        apply initial_eq
        intro j hj
        simp [flipAt,shift,DeltaRank.shift,unit,zero,show j ≠ k by omega]
      rw [sums,sums,sums,same _ (by omega),same _ (by omega)]
      simp only [term,flipAt,shift,DeltaRank.shift,unit,zero,Bool.xor_false,
        decide_true,decide_false,show 2*m ≠ 2*m+1 by omega,show 2*m+1 ≠ 2*m by omega]
      cases sums m 1 z <;> cases z (2*m) <;> cases z (2*m+1) <;> decide
    have top (k) (hk : k < 2*m) : term m 1 (flipAt z k) = term m 1 z := by
      simp [term,flipAt,shift,DeltaRank.shift,unit,zero,show 2*m ≠ k by omega,
        show 2*m+1 ≠ k by omega]
    rw [sums,sums,sums,top _ (by omega),top _ (by omega)]
    have cancel : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide
    rw [cancel,cancel]
    exact ih (by omega)

/-- A translation preserving a nondegenerate inner product up to a
    constant fixes every one of its 2m coordinates. -/
private theorem rigid {c : Bool}
    (h : ∀ z, sums m 1 (shift z x y) = (sums m 1 z ^^ c)) :
    ∀ j < 2*m, x j = y j := by
  have eq (j : Nat) :
      (sums m 1 (flipAt (shift zero x y) j) ^^ sums m 1 (shift zero x y)) =
      (sums m 1 (flipAt zero j) ^^ sums m 1 zero) := by
    have e : flipAt (shift zero x y) j = shift (flipAt zero j) x y := by
      funext k
      simp [flipAt,shift,DeltaRank.shift,zero,Bool.xor_comm]
    rw [e,h,h]
    exact (by decide : ∀ u v c : Bool, ((u ^^ c) ^^ (v ^^ c)) = (u ^^ v)) _ _ _
  intro j hj
  let k := j/2
  have hk : k < m := by unfold k;omega
  have both (z) := partials hk z
  have z : shift zero x y j = zero j := by
    rcases (show j = 2*k ∨ j = 2*k+1 from by unfold k;omega) with e|e
    · rw [e,← (both (shift zero x y)).2,← (both zero).2,eq]
    · rw [e,← (both (shift zero x y)).1,← (both zero).1,eq]
  simpa [zero,shift,DeltaRank.shift] using z

private theorem separate (hu : Affine u) (hm : 0 < m)
    (target : ∀ z, (f z false ^^ f z true) = (sums m 1 z ^^ u z))
    (h : Law f x y a b) (endEq : ∀ i, 2*m ≤ i → x i = y i) :
    x = y ∧ a = b := by
  have rigidQ (z : V) : sums m 1 (shift z x y) = (sums m 1 z ^^ (u x ^^ u y)) := by
    have same : (f (shift z x y) false ^^ f (shift z x y) true) =
        (f z false ^^ f z true) := by
      have eq := congr (congrArg Bool.xor (h z false)) (h z true)
      cases e : (a ^^ b) <;> rw [e] at eq
      · simpa [Bool.xor_comm,Bool.xor_left_comm] using eq
      · simpa [Bool.xor_comm,Bool.xor_left_comm] using eq
    rw [target,target,hu] at same
    revert same
    exact (by decide : ∀ i j u v : Bool,
      (i ^^ (u ^^ v)) = (j ^^ u) → i = (j ^^ v)) _ _ _ _
  have same : x = y := funext fun i => by
    by_cases hi : i < 2*m
    · exact rigid rigidQ i hi
    · exact endEq i (by omega)
  subst y
  refine ⟨rfl,?_⟩
  by_cases e : a = b
  · exact e
  exfalso
  have cst (z : V) : sums m 1 z = (u z ^^ (f x a ^^ f x b)) := by
    have w := h z false
    rw [show shift z x x = z by funext k;simp [shift,DeltaRank.shift],
      (by decide : ∀ i j : Bool, i ≠ j → (i ^^ j) = true) a b e] at w
    have v := target z
    rw [← show (false ^^ true) = true from rfl,w] at v
    revert v
    exact (by decide : ∀ p q l r : Bool,
      (p ^^ (p ^^ q)) = (l ^^ r) → l = (r ^^ q)) _ _ _ _
  have t : ∀ z, sums m 1 (shift z (unit 0) zero) =
      (sums m 1 z ^^ (u (unit 0) ^^ u zero)) := by
    intro z
    rw [cst,hu,cst]
    rw [Bool.xor_right_comm]
  have no := rigid t 0 (by omega)
  contradiction

theorem free (w : Witness f p) (hm : 0 < m) (hu : Affine u)
    (target : ∀ x, (f x false ^^ f x true) = (sums m 1 x ^^ u x)) :
    m+1 ≤ p := by
  obtain ⟨recorder,len,law⟩ := w
  let key := fun (s : Bits) => recorder (DeltaCore.pack s.tail) (s[0]?.getD false)
  have inj : ∀ x ∈ cube (2*m+1), ∀ y ∈ cube (2*m+1), key x = key y → x = y := by
    intro x hx y hy
    rw [cube_mem] at hx hy
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        simp only [length_cons,Nat.succ.injEq] at hx hy
        intro e
        have outside (i) (hi : 2*m ≤ i) : DeltaCore.pack x i = DeltaCore.pack y i := by
          simp only [DeltaCore.pack,getElem?_eq_none (show x.length ≤ i by omega),
            getElem?_eq_none (show y.length ≤ i by omega)]
        have both := separate hu hm target (law (DeltaCore.pack x) (DeltaCore.pack y) a b e) outside
        rw [both.2]
        apply congrArg (List.cons b)
        apply List.ext_getElem (by omega)
        intro i ix iy
        simpa [DeltaCore.pack,ix,iy] using congrFun both.1 i
  have sub : (cube (2*m+1)).map key ⊆ cube (2*p) := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_map.mp hb
    exact (cube_mem _ _).mpr (len _ _)
  have le := (map_nd key _ (cube_nodup _) inj).length_le_of_subset sub
  rw [length_map,cube_length,cube_length] at le
  apply Nat.le_of_not_gt
  intro small
  exact Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 2*p < 2*m+1 by omega)) le

private theorem Affine.flat (hu : Affine u) (b : Nat)
    (nil : ∀ j < b, u (unit j) = u zero) (tail : ∀ j, b ≤ j → x j = false) :
    u x = u zero := by
  induction b generalizing x with
  | zero =>
    have e : x = zero := funext fun k => tail k (Nat.zero_le k)
    rw [e]
  | succ b ih =>
    by_cases e : x b = false
    · apply ih (fun j hj => nil j (by omega))
      intro j hj
      by_cases d : j=b
      · rw [d];exact e
      exact tail j (by omega)
    have t : u (flipAt x b) = u zero := by
      apply ih (fun j hj => nil j (by omega))
      intro j hj
      by_cases d : j=b
      · subst j;simp [flipAt,shift,DeltaRank.shift,unit,zero,e]
      simp [flipAt,shift,DeltaRank.shift,unit,zero,d,tail j (by omega)]
    simpa [flipAt,hu _ (unit b) zero,nil b (by omega)] using t

private def crop (m : Nat) (x : V) : V := fun k => if k < 2*m then x k else false
private def hole (m j : Nat) (x : V) := insertAt j zero (crop m x)

private theorem crop_q (x : V) :
    sums m 1 (crop m x) = sums m 1 x := by
  apply initial_eq
  intro j hj; simp [crop,hj]

private theorem hole_ok (m j : Nat) : AffMap (hole m j) := by
  intro z x y
  funext k
  simp only [hole,insertAt,put,crop,zero,shift,DeltaRank.shift]
  split
  · rfl
  split <;> rfl

private theorem hole_zero (m j : Nat) : hole m j zero = zero := by
  funext k
  simp [hole,insertAt,put,crop,zero]

private theorem hole_q {j : Nat} (h : j < m+1) (x : V) :
    sums (m+1) 1 (hole m j x) = sums m 1 x := by
  rw [hole,sum_eq h _ _ _ (by decide),crop_q];simp [term,zero]

private theorem flip_hole {j i : Nat} (hj : j < m+1)
    (lo : 2*j ≤ i) (hi : i ≤ 2*j+1) (x : V) :
    sums (m+1) 1 (flipAt (hole m j x) i) = sums m 1 x := by
  have eq : flipAt (hole m j x) i = insertAt j (unit i) (crop m x) := by
    funext k
    simp only [flipAt,shift,DeltaRank.shift,hole,insertAt,put,unit,zero]
    split
    · simp
    · rename_i e
      simp [show k ≠ i from by omega]
  rw [eq,sum_eq hj _ _ _ (by decide),crop_q]
  rcases (show i = 2*j ∨ i = 2*j+1 by omega) with e|e
  · simp [term,unit,e]
  · simp [term,unit,e]

/-- One homogeneous equation costs at most one symplectic pair. Fix the
    partner to zero and solve for a pivot in its pair, preserving the
    remaining inner product exactly. -/
private theorem reduce (m : Nat) (hu : Affine u) :
    ∃ T : V → V, AffMap T ∧ T zero = zero ∧ (∀ x, u (T x) = u zero) ∧
      ∀ x, sums (m+1) 1 (T x) = sums m 1 x := by
  by_cases piv : ∃ i < 2*(m+1), u (unit i) ≠ u zero
  · obtain ⟨i,hi,ne⟩ := piv
    let j := i/2
    have lo : 2*j ≤ i := by unfold j;omega
    have up : i ≤ 2*j+1 := by unfold j;omega
    have hj : j < m+1 := by omega
    let D := fun x => u (hole m j x) ^^ u zero
    let T : V → V := fun x k => hole m j x k ^^ (decide (k = i) && D x)
    have lin : Affine D := (hu.comp (hole_ok _ _)).add (Affine.const _)
    have app : AffMap T := by
      intro z x y
      funext k
      have c : Affine (fun x => hole m j x k) := fun z x y => congrFun (hole_ok m j z x y) k
      by_cases e : k=i
      · simpa only [T,shift,DeltaRank.shift,e,decide_true,Bool.true_and] using
          c.add lin z x y
      · simpa only [T,shift,DeltaRank.shift,e,decide_false,Bool.false_and,Bool.xor_false] using
          c z x y
    have eq (x) : T x = if D x then flipAt (hole m j x) i else hole m j x := by
      funext k
      cases a : D x <;> simp [T,a,flipAt,shift,DeltaRank.shift,unit,zero]
    refine ⟨T,app,by rw [eq];simp [D,hole_zero],?_,?_⟩
    · intro x
      rw [eq]
      unfold D flipAt
      split
      · rename_i yes
        rw [hu]
        revert ne yes
        exact (by decide : ∀ p q r : Bool,
          q ≠ r → (p ^^ r) = true → (p ^^ (q ^^ r)) = r) _ _ _
      · rename_i no
        revert no
        exact (by decide : ∀ p q : Bool, ¬(p ^^ q) = true → p = q) _ _
    · intro x
      rw [eq]
      split
      · exact flip_hole hj lo up x
      · exact hole_q hj x
  refine ⟨hole m 0,hole_ok _ _,hole_zero _ _,?_,hole_q (by omega)⟩
  intro x
  apply hu.flat (2*(m+1)) (fun i hi => Classical.byContradiction fun h => piv ⟨i,hi,h⟩)
  intro k hk
  simp [hole,insertAt,put,clip,crop,show ¬ k ≤ 1 by omega,show ¬ k-2 < 2*m by omega]

private def translate (z x : V) : V := fun i => x i ^^ z i

private theorem translate_map (v : V) : AffMap (translate v) := by
  intro z x y
  funext k
  simp [translate,shift,DeltaRank.shift,Bool.xor_comm,Bool.xor_left_comm]

private theorem AffMap.then_map {U : V → V} (h : AffMap T) (r : AffMap U) :
    AffMap (fun x => U (T x)) := by
  intro z x y
  dsimp only
  rw [h,r]

private theorem correction (z : V) (m : Nat) :
    Affine (fun x => sums m 1 (translate z x) ^^ sums m 1 x) := by
  induction m with
  | zero => exact Affine.const false
  | succ m ih =>
    have one : Affine (fun x => term m 1 (translate z x) ^^ term m 1 x) := by
      intro a b c
      dsimp only [term,translate,shift,DeltaRank.shift]
      exact (by decide +kernel : ∀ a b c d e f g h : Bool,
        (((a ^^ (b ^^ c) ^^ g) && (d ^^ (e ^^ f) ^^ h)) ^^
         ((a ^^ (b ^^ c)) && (d ^^ (e ^^ f)))) =
        ((((a ^^ g) && (d ^^ h)) ^^ (a && d)) ^^
         ((((b ^^ g) && (e ^^ h)) ^^ (b && e)) ^^
          (((c ^^ g) && (f ^^ h)) ^^ (c && f))))) _ _ _ _ _ _ _ _
    have eq : (fun x => sums (m+1) 1 (translate z x) ^^ sums (m+1) 1 x) =
        (fun x => (sums m 1 (translate z x) ^^ sums m 1 x) ^^
          (term m 1 (translate z x) ^^ term m 1 x)) := by
      funext x
      rw [sums,sums]
      simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
    rw [eq]
    exact ih.add one

/-- The affine equations are written as forms that must vanish.
    No independence assumption is needed. -/
def Satisfies (cs : List (V → Bool)) (x : V) := ∀ h ∈ cs, h x = false

theorem lower {cs : List (V → Bool)} (w : Witness f p)
    (size : cs.length < m) (forms : ∀ h ∈ cs, Affine h)
    (sol : ∃ z, Satisfies cs z) (hu : Affine u)
    (target : ∀ x, Satisfies cs x →
      (f x false ^^ f x true) = (sums m 1 x ^^ u x)) :
    m+1 ≤ p + cs.length := by
  induction m generalizing cs f u with
  | zero => omega
  | succ m ih =>
    cases cs with
    | nil => exact free w size hu (fun x => target x (by simp [Satisfies]))
    | cons g cs =>
      obtain ⟨z,sol⟩ := sol
      have hg := forms g mem_cons_self
      obtain ⟨T,lin,t0,off,quad⟩ := reduce m hg
      let U := fun x => translate z (T x)
      have app : AffMap U := lin.then_map (translate_map z)
      have fix (x) : g (U x) = false := by
        have eq : U x = shift (T x) z zero := by
          funext i;simp [U,translate,shift,DeltaRank.shift,zero]
        rw [eq,hg,off,sol g mem_cons_self]
        simp
      let rs := cs.map fun h x => h (U x)
      have hr : ∀ h ∈ rs, Affine h := by
        intro h mem
        obtain ⟨a,inCs,rfl⟩ := mem_map.mp mem
        exact (forms a (mem_cons_of_mem _ inCs)).comp app
      have start : Satisfies rs zero := by
        intro h mem
        obtain ⟨a,inCs,rfl⟩ := mem_map.mp mem
        have e : U zero = z := by
          funext k; simp [U,t0,translate,zero]
        dsimp only
        rw [e,sol a (mem_cons_of_mem _ inCs)]
      have pull (x : V) (ok : Satisfies rs x) : Satisfies (g::cs) (U x) := by
        intro h hh
        rcases mem_cons.mp hh with rfl|inCs
        · exact fix x
        exact ok (fun y => h (U y)) (mem_map.mpr ⟨h,inCs,rfl⟩)
      have next := ((correction z (m+1)).comp lin).add (hu.comp app)
      have len : rs.length = cs.length := length_map _
      have cost := ih (w.comp app) (by rw [len];rw [length_cons] at size;omega : rs.length < m)
        hr ⟨zero,start⟩ next (by
          intro x ok
          rw [target (U x) (pull x ok),quad]
          change (sums (m+1) 1 (U x) ^^ u (U x)) =
            (sums m 1 x ^^ ((sums (m+1) 1 (U x) ^^ sums m 1 x) ^^ u (U x)))
          simp [Bool.xor_left_comm,Bool.xor_comm])
      rw [length_cons];omega

theorem Program.lower {cs : List (V → Bool)} (prog : Program f [] p)
    (size : cs.length < m) (forms : ∀ h ∈ cs, Affine h)
    (sol : ∃ z, Satisfies cs z) (hu : Affine u)
    (target : ∀ x, Satisfies cs x →
      (f x false ^^ f x true) = (sums m 1 x ^^ u x)) :
    m+1 ≤ p + cs.length :=
  DeltaTriRank.lower prog.witness size forms sol hu target

/-- Direct bridge to the binary-gate circuit model. Each input may be
    an affine function of the visible vector and the hidden bit jointly. -/
def AffineInputs (input : V → Bool → V) :=
  ∀ x y z a b s, input (shift z x y) (s ^^ (a ^^ b)) =
    shift (input z s) (input x a) (input y b)

theorem of_circuit (C : Cone.Circuit) (n : Nat) {input : V → Bool → V}
    (h : AffineInputs input) :
    Witness (fun x a => DeltaSpec.value C n (input x a)) (C.gates.filter DeltaSpec.nl).length := by
  refine ⟨fun x a => DeltaRank.record n (input x a) C.gates,
    fun x a => DeltaRank.record_len _ _ _,?_⟩
  intro x y a b e z s
  dsimp only
  rw [h]
  exact DeltaRank.translate e (input z s) C.out

theorem circuit_lower (C : Cone.Circuit) (n : Nat) {input : V → Bool → V}
    (h : AffineInputs input) {cs : List (V → Bool)}
    (size : cs.length < m) (forms : ∀ g ∈ cs, Affine g)
    (sol : ∃ z, Satisfies cs z) (hu : Affine u)
    (target : ∀ x, Satisfies cs x →
      (DeltaSpec.value C n (input x false) ^^ DeltaSpec.value C n (input x true)) =
        (sums m 1 x ^^ u x)) :
    m+1 ≤ (C.gates.filter DeltaSpec.nl).length + cs.length :=
  lower (of_circuit C n h) size forms sol hu target

end DeltaTriRank
