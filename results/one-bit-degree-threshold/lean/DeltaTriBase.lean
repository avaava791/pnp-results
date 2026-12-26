import DeltaTokens
import DeltaSpec
import DeltaRank

/- Hide the first coordinate of each of two ordered pairs.
   On the three nonconstant faces the encoder is determined up to
   complementation on each face. Modulo global complementation this
   gives four separation tests. Bit 16*x+y of a mask marks the ordered
   row pair (x,y), with row coordinates h,a,k,b from low to high.

   The two words of a key evaluate a live signal on x and y. Their
   bitwise XOR records which pairs it distinguishes. A viable list of
   live signals must jointly distinguish at least one entire test.
   The finite recursion tries every binary truth table modulo output
   polarity and permits at most one duplication. All mask constants
   and both negative search results are checked by the kernel. -/
namespace DeltaTri
open Cone DeltaSpec DeltaBase List

private abbrev Key := Nat × Nat
private def columns : List Key :=
  [(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa),
   (0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
    0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc),
   (0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
    0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0),
   (0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,
    0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)]

private def masks : List Nat :=
  [0x5808a7c45808a7c4a7c45808580858085808580800000000a7c4580800000000,
   0x6b0894c494c46b0894c46b0894c494c46b086b080000000094c46b0800000000,
   0x6bc4940894086bc494086bc49408940894089408000000006bc4940800000000,
   0x58c4a70858c4a708a70858c458c458c4a708a7080000000058c4a70800000000]

private def piece (a b c : Bool) (s t : Nat) : Nat :=
  (if a then s else 0) ^^^ (if b then t else 0) ^^^ (if c then s &&& t else 0)

private def op (s t : Key) (a b c : Bool) : Key :=
  (piece a b c s.1 t.1, piece a b c s.2 t.2)

private def sep : List Key → Nat
  | [] => 0
  | t :: ts => (t.1 ^^^ t.2) ||| sep ts

private def fits (ts : List Key) : Bool :=
  let k := sep ts
  masks.any (fun m => m &&& k == m)

private def allOps (s t : Key) (P : Key → Bool) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    P (op s t a b c)

private def dead : Nat → Nat → List Key → Bool
  | 0,_,ts => !fits ts
  | d+1,b,ts =>
    !fits ts || (decide (1 < ts.length) && ts.all fun s =>
      ((b == 0) || dead d 0 (s::ts)) &&
      (ts.erase s).all fun t => allOps s t fun z =>
        dead d b (z :: (ts.erase s).erase t))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem test : dead 4 1 columns = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem test0 : dead 3 0 ((0,0) :: columns) = true := by decide +kernel

private abbrev Sig := Nat → Bool
private def row (x i : Nat) := x.testBit i
private def goal (x : Nat) :=
  (((row x 0 && row x 1) ^^ (row x 2 && row x 3)) && (row x 0 ^^ row x 2))
private def active (x : Nat) := row x 1 || row x 3
private def phase (a b c : Bool) (x : Nat) :=
  if row x 1 then (if row x 3 then c else a) else b
private def off (x : Nat) := if row x 1 then (if row x 3 then 10 else 2) else 8
private def on (x : Nat) := if row x 1 then (if row x 3 then 11 else 3) else 12

private def Faces (F : Sig) :=
  ∀ x y, row x 1 = row y 1 → row x 3 = row y 3 → F x = F y → goal x = goal y

variable {F : Sig}

private theorem colors (h : Faces F) (x : Nat) (ax : active x = true) :
    F x = (goal x ^^ phase (F 2) (F 8) (F 10) x) := by
  have facts : row (off x) 1 = row x 1 ∧ row (off x) 3 = row x 3 ∧
      row (on x) 1 = row x 1 ∧ row (on x) 3 = row x 3 ∧
      goal (off x) = false ∧ goal (on x) = true ∧
      phase (F 2) (F 8) (F 10) x = F (off x) := by
    unfold active at ax
    unfold off on phase
    cases h1 : row x 1 <;> cases h3 : row x 3
    · simp [h1,h3] at ax
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d,e,f,g⟩ := facts
  have neq : F (off x) ≠ F (on x) := by
    intro eq
    have w := h _ _ (a.trans c.symm) (b.trans d.symm) eq
    simp [e,f] at w
  rw [g]
  have l := h _ _ a b
  have r := h _ _ c d
  rw [e] at l
  rw [f] at r
  exact (by decide +kernel : ∀ p q t u : Bool, p ≠ q → (p=t → false=u) →
    (q=t → true=u) → t = (u ^^ p)) _ _ _ _ neq l r

private def Distinct (F : Sig) (m : Nat) :=
  m < 2^256 ∧ ∀ x < 16, ∀ y < 16, m.testBit (16*x+y) = true → F x ≠ F y

set_option maxHeartbeats 3000000 in
private theorem contrast (h : Faces F) : ∃ m ∈ masks, Distinct F m := by
  have test : ∀ a b c : Bool, ∃ m ∈ masks, m < 2^256 ∧ ∀ x y : Fin 16,
      m.testBit (16*x.val+y.val) = true →
      active x = true ∧ active y = true ∧
      (goal x ^^ phase a b c x) ≠ (goal y ^^ phase a b c y) := by
    decide +kernel
  obtain ⟨m,mem,small,v⟩ := test (F 2) (F 8) (F 10)
  refine ⟨m,mem,small,fun x hx y hy eq => ?_⟩
  obtain ⟨u,w,ne⟩ := v ⟨x,hx⟩ ⟨y,hy⟩ eq
  rw [colors h x u,colors h y w]
  exact ne

private def raw (i : Nat) : Sig := fun x => row x i

private theorem needs (h : Faces F) : Needs F raw 4 := by
  have v : ∀ m ∈ masks, ∀ i : Fin 4, ∃ x y : Fin 16,
      m.testBit (16*x.val + y.val) = true ∧ ∀ j : Fin 4, j ≠ i → raw j x = raw j y := by
    decide +kernel
  obtain ⟨m,hm,_,diff⟩ := contrast h
  intro i hi
  obtain ⟨x,y,e,same⟩ := v m hm ⟨i,hi⟩
  exact ⟨x,y,fun j hj ne => same ⟨j,hj⟩ (fun eq => ne (congrArg Fin.val eq)),
    diff _ x.isLt _ y.isLt e⟩

private def Represents (f : Sig) (s : Key) :=
  ∃ r : Bool, ∀ x < 16, ∀ y < 16,
    f x = (s.1.testBit (16*x+y) ^^ r) ∧ f y = (s.2.testBit (16*x+y) ^^ r)

private theorem represents_raw (i : Nat) (hi : i < 4) :
    Represents (raw i) (columns[i]?.getD (0,0)) := by
  have test : ∀ i : Fin 4, ∀ x y : Fin 16, let s := columns[i.val]?.getD (0,0)
      raw i x = s.1.testBit (16*x.val+y.val) ∧ raw i y = s.2.testBit (16*x.val+y.val) := by
    decide +kernel
  refine ⟨false,fun x hx y hy => ?_⟩
  simp only [Bool.xor_false]
  exact test ⟨i,hi⟩ ⟨x,hx⟩ ⟨y,hy⟩

private def poly (a b c u v : Bool) :=
  (a && u) ^^ (b && v) ^^ (c && (u && v))

private theorem read_piece (a b c : Bool) (s t i : Nat) :
    (piece a b c s t).testBit i = poly a b c (s.testBit i) (t.testBit i) := by
  cases a <;> cases b <;> cases c <;> simp [piece,poly,Nat.testBit_xor,Nat.testBit_and]

private theorem table (g : Op) (r q : Bool) :
    ∃ a b c : Bool, ∀ u v : Bool,
      g (u ^^ r) (v ^^ q) = (poly a b c u v ^^ g r q) := by
  let f := fun u v => g (u ^^ r) (v ^^ q)
  have t : ∀ k l m n : Bool, ∃ a b c : Bool, ∀ u v : Bool,
      (if u then (if v then n else m) else (if v then l else k)) =
      (poly a b c u v ^^ k) := by decide +kernel
  obtain ⟨a,b,c,w⟩ := t (f false false) (f false true) (f true false) (f true true)
  refine ⟨a,b,c,fun u v => ?_⟩
  have e : f false false = g r q := by simp [f]
  rw [← e]
  change f u v = _
  specialize w u v
  cases u <;> cases v <;> exact w

private theorem merge_rep {f h : Sig} {s t : Key} (g : Op)
    (u : Represents f s) (v : Represents h t) :
    ∃ a b c : Bool, Represents (join g f h) (op s t a b c) := by
  obtain ⟨r,p⟩ := u
  obtain ⟨q,l⟩ := v
  obtain ⟨a,b,c,w⟩ := table g r q
  refine ⟨a,b,c,g r q,fun x hx y hy => ?_⟩
  obtain ⟨p1,p2⟩ := p x hx y hy
  obtain ⟨l1,l2⟩ := l x hx y hy
  simp only [join,op,read_piece]
  exact ⟨by rw [p1,l1,w],by rw [p2,l2,w]⟩

private abbrev Item := Sig × Key
private def Aligned (us : List Item) (fs : List Sig) (ts : List Key) :=
  us.map Prod.fst = fs ∧ (us.map Prod.snd).Perm ts ∧
    ∀ t ∈ us, Represents t.1 t.2

private theorem same_pair (ts : List Key) (i : Nat) (h : (sep ts).testBit i = false) :
    ∀ s ∈ ts, s.1.testBit i = s.2.testBit i := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [sep,Nat.testBit_or,Nat.testBit_xor] at h
    have both := (by decide +kernel : ∀ a b c : Bool,
      ((a ^^ b) || c) = false → a = b ∧ c = false) _ _ _ h
    intro s hs
    rcases mem_cons.mp hs with rfl|u
    · exact both.1
    · exact ih both.2 _ u

private theorem feasible {fs : List Sig} {us : List Item} {ts : List Key}
    (h : Faces F) (based : Based F fs) (matchup : Aligned us fs ts) : fits ts = true := by
  obtain ⟨eq,perm,rep⟩ := matchup
  obtain ⟨m,hm,small,diff⟩ := contrast h
  refine any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have yes : ∀ t : Bool, ¬t = false → t = true := by decide
  by_cases flag : m.testBit i = false
  · simp [flag]
  have sz : i < 256 := by
    apply Nat.lt_of_not_ge
    intro le
    exact flag (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) le)))
  by_cases used : (sep ts).testBit i = false
  · exfalso
    let x := i/16
    let y := i%16
    have hx : x < 16 := by unfold x;omega
    have hy : y < 16 := by unfold y;omega
    have key : 16*x+y=i := by unfold x y;omega
    apply diff x hx y hy (by rw [key];exact yes _ flag)
    rw [← eq] at based
    apply based
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hf
    obtain ⟨r,g⟩ := rep u hu
    obtain ⟨l,k⟩ := g x hx y hy
    have same := same_pair ts i used u.2 (perm.mem_iff.mp (mem_map_of_mem hu))
    rw [l,k,key,same]
  simp [yes _ used]

private theorem each {P : Key → Bool} {s t : Key} (pass : allOps s t P = true)
    (a b c : Bool) : P (op s t a b c) = true := by
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  exact all_eq_true.mp (all_eq_true.mp (all_eq_true.mp pass a (mem a)) b (mem b)) c (mem c)

private theorem impossible {b d k : Nat} {fs : List Sig} {us : List Item} {ts : List Key}
    (h : Faces F) (use : Recipe F b fs) (le : b ≤ k) (budget : k ≤ 1)
    (matchup : Aligned us fs ts) (cert : dead d k ts = true) : False := by
  induction use generalizing d k us ts with
  | terminal out =>
    have yes := feasible h out matchup
    have length := matchup.2.1.length_eq
    have e := congrArg List.length matchup.1
    rw [length_map] at e length
    have l : ts.length = 1 := length.symm.trans e
    cases d <;> simp [dead,yes,l] at cert
  | @merge b g f r fs use ih =>
    have yes := feasible h (Recipe.merge use).based matchup
    cases d with
    | zero => simp [dead,yes] at cert
    | succ d =>
      simp only [dead,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
      obtain ⟨eq,p,rep⟩ := matchup
      obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
      obtain ⟨v,ys,rfl,rfl,eq'⟩ := map_eq_cons_iff.mp e
      rw [map_cons,map_cons] at p
      obtain ⟨hu,pu⟩ := cons_perm_iff_perm_erase.mp p
      obtain ⟨hv,pv⟩ := cons_perm_iff_perm_erase.mp pu
      have uv := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).2 v.2 hv
      obtain ⟨a,b',c,ok⟩ := merge_rep g (rep u mem_cons_self)
        (rep v (mem_cons_of_mem _ mem_cons_self))
      let t := (join g u.1 v.1,op u.2 v.2 a b' c)
      apply ih le budget (us:=t :: ys) _ (each uv a b' c)
      refine ⟨by rw [map_cons,eq'],pv.cons _,?_⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact ok
      · exact rep z (mem_cons_of_mem _ (mem_cons_of_mem _ hz))
  | @duplicate b f fs use ih =>
    have yes := feasible h (Recipe.duplicate use).based matchup
    cases d with
    | zero => simp [dead,yes] at cert
    | succ d =>
      simp only [dead,yes,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cert
      obtain ⟨eq,p,rep⟩ := matchup
      obtain ⟨u,xs,rfl,rfl,e⟩ := map_eq_cons_iff.mp eq
      have hu : u.2 ∈ ts := p.mem_iff.mp (mem_map_of_mem mem_cons_self)
      have more := (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).1
      rw [show k = 1 by omega] at more
      have chk : dead d 0 (u.2::ts) = true := more
      apply ih (by omega) (by omega) (us:=u::u::xs) _ chk
      refine ⟨by rw [map_cons,map_cons,e],p.cons _,?_⟩
      intro z hz
      exact rep z (by simpa using hz)
  | perm s _ ih =>
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨vs,e,q⟩ := DeltaTokens.lift_perm s eq
    exact ih le budget ⟨e,(q.map Prod.snd).symm.trans p,
      fun t ht => rep t (q.mem_iff.mpr ht)⟩ cert

private def seed : List Item := (range 4).map fun i => (raw i,columns[i]?.getD (0,0))
private theorem initial : Aligned seed ((range 4).map raw) columns := by
  refine ⟨rfl,Perm.refl _,?_⟩
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
  exact represents_raw i (mem_range.mp hi)

private theorem extra {s : Key} {f : Sig} (h : Represents f s) :
    Aligned ((f,s)::seed) (f::(range 4).map raw) (s::columns) := by
  refine ⟨rfl,Perm.refl _,?_⟩
  intro t ht
  rcases mem_cons.mp ht with rfl|ht
  · exact h
  · exact initial.2.2 t ht

private theorem duplicate_case {s : Key} (hs : s ∈ columns) :
    dead 3 0 (s::columns) = true := by
  have chk := test
  rw [dead] at chk
  rw [show fits columns = true by decide +kernel, Bool.not_true,Bool.false_or] at chk
  have hit := all_eq_true.mp (Bool.and_eq_true_iff.mp chk).2 s hs
  exact (Bool.and_eq_true_iff.mp hit).1

theorem base (C : Circuit) (ok : ∀ z w : Nat → Bool,
    z 1 = w 1 → z 3 = w 3 → value C 4 z = value C 4 w →
    (((z 0 && z 1) ^^ (z 2 && z 3)) && (z 0 ^^ z 2)) =
    (((w 0 && w 1) ^^ (w 2 && w 3)) && (w 0 ^^ w 2))) :
    5 ≤ C.gates.length := by
  let F : Sig := fun x => value C 4 (row x)
  have h : Faces F := fun x y => ok (row x) (row y)
  let inp := fun x => DeltaRank.word 4 (row x)
  have valid (i : Nat) : Allowed raw 4 (fun x => (inp x)[i]?.getD false) := by
    by_cases hi : i < 4
    · exact .inl ⟨i,hi,funext fun x => by simp [inp,DeltaRank.raw,hi,raw]⟩
    · exact .inr ⟨false,funext fun x => by simp [inp,DeltaRank.raw,hi]⟩
  obtain ⟨b,xs,cap,allowed,use⟩ := start C inp raw 4 valid (fun _ => rfl) (needs h)
  apply Nat.le_of_not_gt
  intro lt
  cases xs with
  | nil =>
    rw [append_nil] at use
    exact impossible h use (by omega) (by omega) initial test
  | cons f fs =>
    rw [length_cons] at cap
    have empty : fs = [] := eq_nil_of_length_eq_zero (by omega)
    subst fs
    have recp := Recipe.perm perm_append_comm use
    rcases allowed f mem_cons_self with ⟨i,hi,rfl⟩|⟨c,rfl⟩
    · have mem : columns[i]?.getD (0,0) ∈ columns := by
        have lt : i < columns.length := hi
        rw [getElem?_eq_getElem lt,Option.getD_some]
        exact getElem_mem lt
      exact impossible h recp (by omega) (by omega)
        (extra (represents_raw i hi)) (duplicate_case mem)
    · have con : Represents (fun _ => c) (0,0) := by
        refine ⟨c,fun x _ y _ => ?_⟩
        simp
      exact impossible h recp (by omega) (by omega) (extra con) test0

end DeltaTri
