import SmallCert
import Bundles

/- Interpret each selected truth-table witness on a family of actual
   signals. No independence of the signals is required. -/
namespace SmallCore
open MaskSpec MaskShapes List SmallMasks SmallSplit HalfFamily Ports SmallCert

theorem bit_mem {xs : List Nat} {t : Nat} (h : (bitset xs).testBit t = true) : t ∈ xs := by
  induction xs with
  | nil => simp [bitset] at h
  | cons x xs ih =>
    change (((1 <<< x) ||| bitset xs : Nat).testBit t) = true at h
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [show 1 = 2^0 by rfl,Nat.testBit_two_pow] at h
      simp at h
      exact mem_cons.mpr (.inl (by omega))
    · exact mem_cons_of_mem _ (ih h)

open Cone Cut
variable {n a d u v t T : Nat} {q : Bits → Bool} {σ : Nat → Nat}
  {p s : List Nat} {rs : List (Nat × Nat)}

theorem paste (l : Cost n u a) (r : Cost n v d) (h : t ∈ codes u v) :
    Cost n t (a+d+1) := by
  obtain ⟨U,lu,rfl⟩ := l
  obtain ⟨V,lv,rfl⟩ := r
  obtain ⟨op,e⟩ := encode h
  let J : Circuit := ⟨KeepChild.patch op V,.gate 0⟩
  let A : Plan Unit := ⟨U.gates,[U.out],fun _ => J⟩
  obtain ⟨gs,out,len,val⟩ := Inline.compile A [()]
  refine ⟨⟨gs,out ()⟩,?_,?_⟩
  · change gs.length = _
    simp [len,A,cost,J,KeepChild.patch_size,lu,lv,Nat.add_assoc]
  · rw [← e]
    apply congruent
    intro x _
    exact (val x () mem_cons_self).trans (KeepChild.supplies U V op x 0)

def Carries (n : Nat) (σ : Nat → Nat) (s : List Nat) (a : Nat) :=
  ∀ T ∈ s, ∃ t, Sim σ T t ∧ Cost n t a

theorem extra {U : Nat} (l : Sim σ U u) (r : Cost n u a) (h : Carries n σ s a) :
    Carries n σ (U::s) a := by
  intro W hw
  rcases mem_cons.mp hw with rfl|m
  · exact ⟨_,l,r⟩
  · exact h _ m

theorem union (l : Carries n σ p a) (r : Carries n σ s a) :
    Carries n σ (p++s) a := by
  intro W hw
  rcases mem_append.mp hw with m|m
  · exact l _ m
  · exact r _ m

theorem merged (l : Carries n σ p a) (r : Carries n σ s d)
    (h : T ∈ joinCodes p s) : ∃ t, Sim σ T t ∧ Cost n t (a+d+1) := by
  obtain ⟨U,hu,V,hv,e⟩ := in_join.mp h
  obtain ⟨u,lu,cu⟩ := l _ hu
  obtain ⟨v,lv,cv⟩ := r _ hv
  obtain ⟨t,ht,st⟩ := MaskShapes.push lu lv _ e
  exact ⟨_,st,paste cu cv ht⟩

theorem in_rows (h : verify p s rs = true) (ht : T ∈ rows rs) :
    T ∈ joinCodes p s := by
  obtain ⟨⟨x,y⟩,hm,e⟩ := mem_flatMap.mp ht
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (all_eq_true.mp h _ hm)
  exact in_join.mpr ⟨x,bit_mem a,y,bit_mem b,e⟩

theorem pair (l : Carries n σ p a) (r : Carries n σ s d)
    (h : verify p s rs = true) : Carries n σ (rows rs) (a+d+1) :=
  fun _ ht => merged l r (in_rows h ht)

theorem final_pair (l : Carries n σ p a) (r : Carries n σ s d)
    (h : verify p s rs = true) (ht : T ∈ rows rs) (st : Sim σ T (mask n q)) :
    One n q (d+1) a := by
  obtain ⟨U,hu,V,hv,e⟩ := in_join.mp (in_rows h ht)
  obtain ⟨u,lu,cu⟩ := l _ hu
  obtain ⟨v,lv,cv⟩ := r _ hv
  obtain ⟨t,hv',st'⟩ := MaskShapes.push lu lv _ e
  have eq : t = mask n q := Nat.eq_of_testBit_eq (fun i => (st' i).trans (st i).symm)
  exact SmallSplit.join cu cv (eq ▸ hv')

def Good (n : Nat) (q : Bits → Bool) :=
  One n q 4 3 ∨ One n q 3 4 ∨ One n q 3 5

def idx (g b x y i : Nat) : Nat :=
  (g.testBit i).toNat + 2*(b.testBit i).toNat + 4*(x.testBit i).toNat + 8*(y.testBit i).toNat

theorem four_inputs (g b x y : Nat) :
    let σ := idx g b x y
    Sim σ P g ∧ Sim σ R b ∧ Sim σ L x ∧ Sim σ Z y := by
  intro σ
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> unfold σ idx <;>
    cases g.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

variable {g b x y h z : Nat}

theorem dep_result (cg : Cost n g 1) (cb : Cost n b 0) (cx : Cost n x 0) (cy : Cost n y 0)
    (hm : (bitset depOut).testBit T = true) (st : Sim (idx g b x y) T (mask n q)) :
    Good n q := by
  obtain ⟨sg,sb,sx,sy⟩ := four_inputs g b x y
  let σ := idx g b x y
  have c0 : Carries n σ dep0 0 :=
    extra sb cb (extra sx cx (extra sy cy (fun _ h => False.elim (not_mem_nil h))))
  have c1 : Carries n σ dep1 1 := extra sg cg (fun _ => merged c0 c0)
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := dependency
  have c2 : Carries n σ dep2 2 := pair c0 c1 w1
  have c3 : Carries n σ dep3 3 := union (pair c0 c2 w2) (pair c1 c1 w3)
  have c5 : Carries n σ dep5 5 := pair c2 c2 w4
  rcases mem_append.mp (bit_mem hm) with l|r
  · exact .inl (final_pair c3 c3 w5 l st)
  · exact .inr (.inr (Bundles.relax (final_pair c5 c1 w6 r st) (by decide) (by decide)))

theorem dep_left (cg : Cost n g 1) (cb : Cost n b 0) (cx : Cost n x 0) (cy : Cost n y 0)
    (hh : h ∈ codes g b) (ha : a ∈ codes h x) (hz : z ∈ codes h y)
    (hv : v ∈ codes z g) (e : mask n q ∈ codes a v) : Good n q := by
  obtain ⟨sg,sb,sx,sy⟩ := four_inputs g b x y
  obtain ⟨H,hH,sh⟩ := pull sg sb hh
  obtain ⟨A,hA,sa⟩ := pull sh sx ha
  obtain ⟨C,hC,sc⟩ := pull sh sy hz
  obtain ⟨B,hB,sv⟩ := pull sc sg hv
  obtain ⟨W,hW,st⟩ := pull sa sv e
  exact dep_result cg cb cx cy (dvalid H hH A hA C hC B hB W hW) st

theorem dep_right (cg : Cost n g 1) (cb : Cost n b 0) (cx : Cost n x 0) (cy : Cost n y 0)
    (hh : h ∈ codes g b) (ha : a ∈ codes h x) (hz : z ∈ codes g y)
    (hv : v ∈ codes z h) (e : mask n q ∈ codes a v) : Good n q := by
  obtain ⟨sg,sb,sx,sy⟩ := four_inputs g b x y
  obtain ⟨H,hH,sh⟩ := pull sg sb hh
  obtain ⟨A,hA,sa⟩ := pull sh sx ha
  obtain ⟨C,hC,sc⟩ := pull sg sy hz
  obtain ⟨B,hB,sv⟩ := pull sc sh hv
  obtain ⟨W,hW,st⟩ := pull sa sv e
  exact dep_result cg cb cx cy (evalid H hH A hA C hC B hB W hW) st

theorem ind_pair (cg : Cost n g 1) (ch : Cost n h 1) (cy : Cost n y 0)
    (ha : a ∈ codes g h) (hz : z ∈ codes g y)
    (hv : v ∈ codes z h) (e : mask n q ∈ codes a v) : Good n q := by
  obtain ⟨sg,sh,_,sy⟩ := four_inputs g h y y
  obtain ⟨A,hA,sa⟩ := pull sg sh ha
  obtain ⟨C,hC,sc⟩ := pull sg sy hz
  obtain ⟨B,hB,sv⟩ := pull sc sh hv
  obtain ⟨W,hW,st⟩ := pull sa sv e
  let σ := idx g h y y
  have c0 : Carries n σ ind0 0 := extra sy cy (fun _ h => False.elim (not_mem_nil h))
  have c1 : Carries n σ ind1 1 := extra sg cg (extra sh ch (fun _ => merged c0 c0))
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := independent
  have c2 : Carries n σ ind2 2 := pair c0 c1 w1
  have c3 : Carries n σ ind3 3 := union (pair c0 c2 w2) (pair c1 c1 w3)
  have c4 : Carries n σ ind4 4 := union (pair c0 c3 w4) (pair c1 c2 w5)
  exact .inr (.inl (final_pair c4 c2 w6 (bit_mem (ivalid A hA C hC B hB W hW)) st))

theorem ind_both (cg : Cost n g 1) (ch : Cost n h 1) (cy : Cost n y 0)
    (ha : a ∈ codes g h) (hz : z ∈ codes g h)
    (hv : v ∈ codes z y) (e : mask n q ∈ codes a v) : Good n q := by
  obtain ⟨sg,sh,_,sy⟩ := four_inputs g h y y
  obtain ⟨A,hA,sa⟩ := pull sg sh ha
  obtain ⟨C,hC,sc⟩ := pull sg sh hz
  obtain ⟨B,hB,sv⟩ := pull sc sy hv
  obtain ⟨W,hW,st⟩ := pull sa sv e
  let σ := idx g h y y
  have c0 : Carries n σ ind0 0 := extra sy cy (fun _ h => False.elim (not_mem_nil h))
  have c1 : Carries n σ ind1 1 := extra sg cg (extra sh ch (fun _ => merged c0 c0))
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := independent
  have c2 : Carries n σ ind2 2 := pair c0 c1 w1
  have c3 : Carries n σ ind3 3 := union (pair c0 c2 w2) (pair c1 c1 w3)
  have c4 : Carries n σ ind4 4 := union (pair c0 c3 w4) (pair c1 c2 w5)
  exact .inr (.inl (final_pair c4 c2 w6 (bit_mem (jvalid A hA C hC B hB W hW)) st))

end SmallCore
