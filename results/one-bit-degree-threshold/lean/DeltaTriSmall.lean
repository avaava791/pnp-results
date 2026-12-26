import DeltaTokens
import DeltaSpec
import DeltaRank

namespace DeltaTriSmall
open Cone DeltaSpec DeltaBase List

def goal (z : Nat → Bool) : Bool :=
  (((z 0 && z 1) ^^ (z 2 && z 3) ^^ z 4) && (z 0 ^^ z 2 ^^ z 5))

def Encodes (C : Circuit) (i j : Nat) : Prop :=
  ∀ z w : Nat → Bool, (∀ k < 6, k ≠ i → k ≠ j → z k = w k) →
    value C 6 z = value C 6 w → goal z = goal w

def heavy : List Nat := [0,2,4,5]

/- The hidden pair leaves four visible coordinates. For each choice
   we use a finite list of witnesses, with five rows (x,u,y,v,z) per
   witness. The rows x,y agree on the visible coordinates and give
   different targets, while u,v,z agree on the visible coordinates
   and only z gives a different target. Every encoder separates x,y
   and identifies u,v. Consequently, at any intermediate step at
   least one live signal must separate x,u or y,v.

   A column stores its values on all five lists of rows as consecutive
   blocks of n bits. XOR, AND, and shifts check the witnesses together.
   The kernel checks both their validity and the exhaustive search
   through possible merges with at most one duplicated signal. -/
private def piece (a b c : Bool) (s t : Nat) : Nat :=
  (if a then s else 0) ^^^ (if b then t else 0) ^^^ (if c then s &&& t else 0)

private def sep (n : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => (t ^^^ (t >>> n)) ||| sep n ts

private def fits (n : Nat) (ts : List Nat) : Bool :=
  let k := sep n ts
  let full := (2^n)-1
  ((k ||| (k >>> (n+n))) &&& full) == full

private def allOps (s t : Nat) (P : Nat → Bool) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    P (piece a b c s t)

private def dead (n : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,ts => !fits n ts
  | d+1,b,ts =>
    !fits n ts || (decide (1 < ts.length) && ts.all fun s =>
      ((b == 0) || dead n d 0 (s::ts)) &&
      (ts.erase s).all fun t => decide (s > t) || allOps s t fun z =>
        dead n d b (z :: (ts.erase s).erase t))

private abbrev Sig := Nat → Bool
private def row (cols : List Nat) (x i : Nat) :=
  (cols[i]?.getD 0).testBit x

private def raw (cols : List Nat) (i : Nat) : Sig := fun x => row cols x i

private def agree (i j : Nat) (x y : Nat → Bool) : Bool :=
  (range 6).all fun a => a == i || a == j || x a == y a

private def check (i j n : Nat) (cols : List Nat) (t : Nat) : Bool :=
  let x := row cols t
  let u := row cols (n+t)
  let y := row cols (n+n+t)
  let v := row cols (n+(n+n+t))
  let z := row cols (4*n+t)
  agree i j x y && (goal x != goal y) && agree i j u v &&
    (goal u == goal v) && agree i j u z && (goal u != goal z)

private def distinguishes (n : Nat) (F : Sig) :=
  ∀ t < n, F t = F (n+t) → F (n+n+t) = F (n+(n+n+t)) → False

private def essential (n : Nat) (cols : List Nat) : Bool :=
  (range 6).all fun i => (range n).any fun t =>
    agree i i (row cols t) (row cols (n+t)) &&
    agree i i (row cols (n+n+t)) (row cols (n+(n+n+t)))

variable {F : Sig} {n i j : Nat} {cols : List Nat} {C : Circuit}

private theorem agrees {x y : Nat → Bool} (h : agree i j x y = true) :
    ∀ a < 6, a ≠ i → a ≠ j → x a = y a := by
  intro a ha l r
  simpa [l,r] using all_eq_true.mp h a (mem_range.mpr ha)

private theorem requires (ok : Encodes C i j)
    (test : (range n).all (check i j n cols) = true) :
    distinguishes n (fun x => value C 6 (row cols x)) := by
  intro t ht a b
  have h := all_eq_true.mp test _ (mem_range.mpr ht)
  simp only [check,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,u⟩,v⟩ := h
  have xy : value C 6 (row cols t) ≠ value C 6 (row cols (n+n+t)) :=
    fun e => q (ok _ _ (agrees p) e)
  have uz : value C 6 (row cols (n+t)) ≠ value C 6 (row cols (4*n+t)) :=
    fun e => v (ok _ _ (agrees u) e)
  have vz : value C 6 (row cols (n+(n+n+t))) ≠ value C 6 (row cols (4*n+t)) :=
    fun e => v (s.trans (ok _ _ (fun l h f g =>
      (agrees r l h f g).symm.trans (agrees u l h f g)) e))
  dsimp only at a b
  rw [a,b] at xy
  exact (by decide +kernel : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False) _ _ _ xy uz vz

private theorem needs (h : distinguishes n F) (e : essential n cols = true) :
    Needs F (raw cols) 6 := by
  intro i hi
  obtain ⟨t,ht,a⟩ := any_eq_true.mp (all_eq_true.mp e _ (mem_range.mpr hi))
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  by_cases eq : F t = F (n+t)
  · exact ⟨_,_,fun a ha ne => agrees v a ha ne ne,h _ (mem_range.mp ht) eq⟩
  · exact ⟨_,_,fun a ha ne => agrees u a ha ne ne,eq⟩

private def Represents (f : Sig) (s : Nat) :=
  ∃ r : Bool, ∀ x, f x = (s.testBit x ^^ r)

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


private theorem merge_rep {f h : Sig} {s t : Nat} (g : Op)
    (u : Represents f s) (v : Represents h t) :
    ∃ a b c : Bool, Represents (join g f h) (piece a b c s t) := by
  obtain ⟨r,p⟩ := u
  obtain ⟨q,l⟩ := v
  obtain ⟨a,b,c,w⟩ := table g r q
  exact ⟨a,b,c,g r q,fun x => by rw [join,p,l,w,read_piece]⟩

private abbrev Item := Sig × Nat
private def Aligned (us : List Item) (fs : List Sig) (ts : List Nat) :=
  us.map Prod.fst = fs ∧ (us.map Prod.snd).Perm ts ∧
    ∀ t ∈ us, Represents t.1 t.2

private theorem same_pair (ts : List Nat) (i : Nat) (h : (sep n ts).testBit i = false) :
    ∀ s ∈ ts, s.testBit i = s.testBit (n+i) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [sep,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight] at h
    have both := (by decide +kernel : ∀ a b c : Bool,
      ((a ^^ b) || c) = false → a = b ∧ c = false) _ _ _ h
    intro s hs
    rcases mem_cons.mp hs with rfl|u
    · exact both.1
    · exact ih both.2 _ u

private theorem feasible {fs : List Sig} {us : List Item} {ts : List Nat}
    (h : distinguishes n F) (based : Based F fs) (matchup : Aligned us fs ts) :
    fits n ts = true := by
  obtain ⟨eq,perm,rep⟩ := matchup
  rw [← eq] at based
  have force (t : Nat) (ht : (sep n ts).testBit t = false) : F t = F (n+t) := by
    apply based
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hf
    obtain ⟨r,g⟩ := rep u hu
    have same := same_pair ts t ht u.2 (perm.mem_iff.mp (mem_map_of_mem hu))
    rw [g,g,same]
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · cases a : (sep n ts).testBit i <;> cases b : (sep n ts).testBit (n+n+i)
    · exact False.elim (h i hi (force i a) (force _ b))
    all_goals rfl
  · simp [hi]

private theorem each {P : Nat → Bool} {s t : Nat} (pass : allOps s t P = true)
    (a b c : Bool) : P (piece a b c s t) = true := by
  have mem (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  exact all_eq_true.mp (all_eq_true.mp (all_eq_true.mp pass a (mem a)) b (mem b)) c (mem c)

private theorem impossible {b d k : Nat} {fs : List Sig} {us : List Item} {ts : List Nat}
    (h : distinguishes n F) (use : Recipe F b fs) (le : b ≤ k) (budget : k ≤ 1)
    (matchup : Aligned us fs ts) (cert : dead n d k ts = true) : False := by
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
      obtain ⟨a,b',c,ok⟩ := merge_rep g (rep u mem_cons_self)
        (rep v (mem_cons_of_mem _ mem_cons_self))
      let t := (join g u.1 v.1,piece a b' c u.2 v.2)
      have next : dead n d k (t.2 :: (ts.erase u.2).erase v.2) = true := by
        by_cases lt : u.2 > v.2
        · have swapped : (v.2 :: u.2 :: ys.map Prod.snd).Perm ts :=
            (Perm.swap _ _ _).trans p
          obtain ⟨l,rest⟩ := cons_perm_iff_perm_erase.mp swapped
          have r := rest.mem_iff.mp mem_cons_self
          have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 v.2 l)).2 _ r
          rw [show decide (v.2 > u.2) = false by simp; omega,Bool.false_or] at br
          have flip : t.2 = piece b' a c v.2 u.2 := by
            change piece a b' c u.2 v.2 = _
            rw [piece,piece,Nat.and_comm u.2 v.2,Nat.xor_comm (if a then u.2 else 0)]
          rw [flip,erase_comm]
          exact each br b' a c
        · have br := all_eq_true.mp (Bool.and_eq_true_iff.mp (all_eq_true.mp cert.2 u.2 hu)).2 v.2 hv
          rw [show decide (u.2 > v.2) = false by simp [lt],Bool.false_or] at br
          exact each br a b' c
      apply ih le budget (us:=t :: ys) _ next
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
      have chk : dead n d 0 (u.2::ts) = true := more
      apply ih (by omega) (by omega) (us:=u::u::xs) _ chk
      refine ⟨by rw [map_cons,map_cons,e],p.cons _,?_⟩
      intro z hz
      exact rep z (by simpa using hz)
  | perm s _ ih =>
    obtain ⟨eq,p,rep⟩ := matchup
    obtain ⟨vs,e,q⟩ := DeltaTokens.lift_perm s eq
    exact ih le budget ⟨e,(q.map Prod.snd).symm.trans p,
      fun t ht => rep t (q.mem_iff.mpr ht)⟩ cert

private def seed (cs : List Nat) : List Item :=
  (range 6).map fun i => (raw cs i,cs[i]?.getD 0)

private theorem rep (i : Nat) : Represents (raw cols i) (cols[i]?.getD 0) :=
  ⟨false,fun _ => (Bool.xor_false _).symm⟩

private theorem initial (len : cols.length = 6) :
    Aligned (seed cols) ((range 6).map (raw cols)) cols := by
  have eq : (seed cols).map Prod.snd = cols := by
    apply List.ext_getElem (by simp [seed,len])
    intro i hi hj
    simp [seed,hj]
  refine ⟨by rw [seed,map_map]; rfl,eq ▸ Perm.refl _,?_⟩
  intro t ht
  obtain ⟨k,_,rfl⟩ := mem_map.mp ht
  exact rep k

private theorem extra {s : Nat} {f : Sig} (len : cols.length = 6) (h : Represents f s) :
    Aligned ((f,s)::seed cols) (f::(range 6).map (raw cols)) (s::cols) := by
  refine ⟨by rw [map_cons,(initial len).1],(initial len).2.1.cons _,?_⟩
  intro t ht
  rcases mem_cons.mp ht with rfl|ht
  · exact h
  · exact (initial len).2.2 t ht

private def Certificate (i j n : Nat) (cols : List Nat) :=
  cols.length = 6 ∧ (range n).all (check i j n cols) = true ∧
  essential n cols = true ∧ fits n cols = true ∧
  dead n 5 1 cols = true ∧ dead n 4 0 (0::cols) = true

private theorem estimate (ok : Encodes C i j) (cert : Certificate i j n cols) :
    7 ≤ C.gates.length := by
  obtain ⟨len,valid,essen,fit,test,test0⟩ := cert
  have h := requires ok valid
  let inp := fun x => DeltaRank.word 6 (row cols x)
  have allowed (i : Nat) : Allowed (raw cols) 6 (fun x => (inp x)[i]?.getD false) := by
    by_cases hi : i < 6
    · exact .inl ⟨i,hi,funext fun x => by simp [inp,DeltaRank.raw,hi,raw]⟩
    · exact .inr ⟨false,funext fun x => by simp [inp,DeltaRank.raw,hi]⟩
  obtain ⟨b,xs,cap,le,use⟩ := start C inp (raw cols) 6 allowed (fun _ => rfl) (needs h essen)
  apply Nat.le_of_not_gt
  intro lt
  cases xs with
  | nil =>
    rw [append_nil] at use
    exact impossible h use (by omega) (by omega) (initial len) test
  | cons f fs =>
    rw [length_cons] at cap
    have empty : fs = [] := eq_nil_of_length_eq_zero (by omega)
    subst fs
    have recp := Recipe.perm perm_append_comm use
    rcases le f mem_cons_self with ⟨i,hi,rfl⟩|⟨c,rfl⟩
    · have mem : cols[i]?.getD 0 ∈ cols := by
        have small : i < cols.length := by omega
        rw [getElem?_eq_getElem small,Option.getD_some]
        exact getElem_mem small
      rw [dead,fit,Bool.not_true,Bool.false_or] at test
      have hit := all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 _ mem
      have cert' : dead n 4 0 (cols[i]?.getD 0 :: cols) = true :=
        (Bool.and_eq_true_iff.mp hit).1
      exact impossible h recp (by omega) (by omega) (extra len (rep i)) cert'
    · have con : Represents (fun _ => c) 0 := ⟨c,fun x => by simp⟩
      exact impossible h recp (by omega) (by omega) (extra len con) test0

private def cols5 : List Nat :=
  [0x670f976c6c82cde9702eb3f3ff33ca807fb9f55fb19090481083290093601912818900,
   0x7789f667cd67857789f667cd6785f71665730e63957789f667cd6785f71665730e6395,
   0x88712b93910312f79fdd77effd2fa1ad7f7eeaad6e0000042060d4201632a621618420,
   0xf9f6499832987af9f6499832987a62f32ab842507ef9f6499832987a62f32ab842507e,
   0x6200ba3fde80006200ba3fde80d4f90ccbbfcc80006200ba3fde80d4f90ccbbfcc8,
   0x10308027ee000010308027ee01cef4f08aa4ce800010308027ee01cef4f08aa4ce8]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test5 : Certificate 0 2 56 cols5 := by
  unfold Certificate
  decide +kernel

private def cols17 : List Nat :=
  [0x256fcfff6b2f4bd9b6f77d9df676bfdbd7bc7997ec25c9febd604000000040c08118086f090b1650204,
   0x208e6d0dc886502e48239b437221940b938debcbceae3d06f48239b437221940b938debcbceae3d06f4,
   0x189220009450b5bbc624880025142d6ef10b7c41a7572afab8624880025142d6ef10b7c41a7572afab8,
   0x2a0400010419b9800a81000041066e6071b3cc06b5c28bb800a81000041066e6071b3cc06b5c28bb8,
   0x1ff3b2f2b7f9ae4e770f93635e8ddc4d59d3e52ff3ebff7bd7001000110009040402441f76000ac7010,
   0x20210000080011d00808400002000474168b92ef08914d3d20808400002000474168b92ef08914d3d2]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test17 : Certificate 0 4 66 cols17 := by
  unfold Certificate
  decide +kernel

private def cols20 : List Nat :=
  [0x38644221461d5bbc0e191088518756ef01c43813f5759fab80e191088518756ef01c43813f5759fab8,
   0x5ea0208004c9b98017a8082001326e61c0eb7a8ea6c98bb8017a8082001326e61c0eb7a8ea6c98bb8,
   0x347dbaddeb1e2bd9b3eadf7bfe7b7fdbd6fb6997de2694febd0c000000008340810319e4920b2460204,
   0x209c24142980602e482709050a60180b923acef766bd3e06f482709050a60180b923acef766bd3e06f4,
   0x1fe5dfcbd6ff1e4e74d7a88d0eccbc4d5975f03dd1fbbf7bd700080090840084040823a1cd010927010,
   0x80401000080011d02010040002000474198d1b5f08a22d3d22010040002000474198d1b5f08a22d3d2]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test20 : Certificate 2 4 66 cols20 := by
  unfold Certificate
  decide +kernel

private def cols33 : List Nat :=
  [0x2ffc1cf35ed9e47bf87fe1106ccf73fc89eee28e11cec8000082509308c10e185b48144118,
   0x7ffffffbfffffbdfffffff7fffff7a9f8bf11bdb6ba77ffffffdfffffdea7e2fc46f6dae9d,
   0x438ba1a4a937a6687174349526f4cd24bde7c7e0f79da1c5d0d2549bd33492f79f1f83de76,
   0x826a2d0222d272104d45a0445a4e467b27fd260f49d84135168111693919ec9ff4983d276,
   0x5001438c8103b98a0028719020773151c4a83f1d0a642800a1c64081dcc54712a0fc742990,
   0x138842a8081139cb8ff7beffffeb7b718927ffed8f7f2601da0001002104c1e4008061c420]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test33 : Certificate 0 5 59 cols33 := by
  unfold Certificate
  decide +kernel

private def cols36 : List Nat :=
  [0xc71141b9c6a74a5c71141b9c6a74a5df61f932f7256b5c71141b9c6a74a5df61f932f7256b5,
   0x124003b11a234b1124003b11a234b1715c778986374b5124003b11a234b1715c778986374b5,
   0x5ddefd737f56c97bf1f7fa4dcbb328bf4afaf5d993baa202000888089108207584d985a1108,
   0xffd7fed7ffffffcffd7fed7ffffffc4f7efca8fd72edcffd7fed7ffffffc4f7efca8fd72edc,
   0xa029021d828a74aa029021d828a74aa4ef6a7fa8ea342a029021d828a74aa4ef6a7fa8ea342,
   0x65104215460e74cfaefbdfbbbfdd3cba4661fffbae57d9a031c001830020daaac0041863020]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test36 : Certificate 2 5 60 cols36 := by
  unfold Certificate
  decide +kernel

private def cols48 : List Nat :=
  [0x90400110a6101ab81208002214c203570445383f889d536ef04820008853080d5c1114e0fe22754dbbc,
   0x38c0482f8509398007180905f0a12731b86373aeefb120ee001c602417c2849cc6e18dcebbbec483b8,
   0x4464000001102159888c80000022042b3190b91d174cc2ede6a2320000008810acc642e4745d330bb79a,
   0x1c4041530080be000388082a601017c147f72d1fdd4ac3fc000e2020a980405f051fdcb47f752b0ff0,
   0x7ffbfffff5fefece770c32d851c62e26aceb89a14a3aeddef5c00000000500008080503fe800a0a07010,
   0x329fffeef48edf0df9ff4d25af4ff5ff633f1561353fe83dfe44300000001890180085b3160343480300]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem test48 : Certificate 4 5 67 cols48 := by
  unfold Certificate
  decide +kernel

theorem lower {C : Circuit} {i j : Nat} (hi : i ∈ heavy) (hj : j ∈ heavy)
    (lt : i < j) (ok : Encodes C i j) : 7 ≤ C.gates.length := by
  simp [heavy] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | omega | exact estimate ok test5 | exact estimate ok test17 |
      exact estimate ok test20 | exact estimate ok test33 | exact estimate ok test36 |
      exact estimate ok test48

end DeltaTriSmall
