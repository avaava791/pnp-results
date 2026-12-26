import MaskBridge

/- At most four normalized gates can be unfolded to a formula without
   increasing their number. The two nontrivial cases are certified by
   universal three-variable tables, then specialized bit by bit. -/
namespace MaskShapes
open List MaskSpec

def comb (A B : Nat → Prop) (t : Nat) :=
  ∃ x, A x ∧ ∃ y, B y ∧ t ∈ codes x y

def f0 (s : List Nat) (t : Nat) := t ∈ s
def f1 (s : List Nat) := comb (f0 s) (f0 s)
def f2 (s : List Nat) := comb (f0 s) (f1 s)
def f3 (s : List Nat) (t : Nat) := comb (f0 s) (f2 s) t ∨ comb (f1 s) (f1 s) t
def f4 (s : List Nat) (t : Nat) := comb (f0 s) (f3 s) t ∨ comb (f1 s) (f2 s) t

theorem code_iff {x y t : Nat} : t ∈ codes x y ↔
    ∃ op : Bool → Bool → Bool, op false false = false ∧
      ∀ i, t.testBit i = op (x.testBit i) (y.testBit i) := by
  constructor
  · intro h
    simp only [codes,mem_cons,not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨fun _ _ => false,rfl,by simp⟩
    · exact ⟨fun a _ => a,rfl,fun _ => rfl⟩
    · exact ⟨fun _ b => b,rfl,fun _ => rfl⟩
    · exact ⟨fun a b => a && b,rfl,by simp [Nat.testBit_and]⟩
    · exact ⟨fun a b => a || b,rfl,by simp [Nat.testBit_or]⟩
    · exact ⟨fun a b => a ^^ b,rfl,by simp [Nat.testBit_xor]⟩
    · exact ⟨fun a b => a ^^ (a && b),rfl,by simp [Nat.testBit_xor,Nat.testBit_and]⟩
    · exact ⟨fun a b => b ^^ (a && b),rfl,by simp [Nat.testBit_xor,Nat.testBit_and]⟩
  · rintro ⟨op,z,e⟩
    have eq : t = MaskBridge.select op x y := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [e,MaskBridge.selected _ z]
    rw [eq]
    exact MaskBridge.legal _ _ _

theorem sw {x y t : Nat} (h : t ∈ codes x y) : t ∈ codes y x := by
  obtain ⟨op,z,e⟩ := code_iff.mp h
  exact code_iff.mpr ⟨fun a b => op b a,z,e⟩

theorem absorb {g x a t : Nat} (h : a ∈ codes g x) (k : t ∈ codes g a) :
    t ∈ codes g x := by
  obtain ⟨op,z,e⟩ := code_iff.mp h
  obtain ⟨op',z',e'⟩ := code_iff.mp k
  refine code_iff.mpr ⟨fun p q => op' p (op p q),by simp only [z,z'],?_⟩
  intro i
  rw [e',e]

abbrev G := 0xaa
abbrev X := 0xcc
abbrev Y := 0xf0

def row (g x y i : Nat) : Nat :=
  (g.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

def Sim (σ : Nat → Nat) (a b : Nat) := ∀ i, b.testBit i = a.testBit (σ i)

theorem inputs (g x y : Nat) :
    Sim (row g x y) G g ∧ Sim (row g x y) X x ∧ Sim (row g x y) Y y := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;> unfold row <;>
    cases g.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

theorem pull {σ : Nat → Nat} {a b x y t : Nat} (hx : Sim σ a x) (hy : Sim σ b y)
    (h : t ∈ codes x y) : ∃ T ∈ codes a b, Sim σ T t := by
  obtain ⟨op,z,e⟩ := code_iff.mp h
  refine ⟨_,MaskBridge.legal op a b,fun i => ?_⟩
  rw [e,hx i,hy i,MaskBridge.selected _ z]

def Fwd (σ : Nat → Nat) (p q : List Nat) := ∀ a ∈ p, ∃ b ∈ q, Sim σ a b

theorem single {σ : Nat → Nat} {a x : Nat} (h : Sim σ a x) : Fwd σ [a] [x] := by
  intro b hb
  obtain rfl := mem_singleton.mp hb
  exact ⟨_,mem_cons_self,h⟩

theorem push {σ : Nat → Nat} {a b x y : Nat} (hx : Sim σ a x) (hy : Sim σ b y) :
    Fwd σ (codes a b) (codes x y) := by
  intro T h
  obtain ⟨op,z,e⟩ := code_iff.mp h
  refine ⟨_,MaskBridge.legal op x y,fun i => ?_⟩
  rw [e,MaskBridge.selected _ z,hx i,hy i]

def joinCodes (p q : List Nat) := p.flatMap fun x => q.flatMap fun y => codes x y

theorem in_join {p q : List Nat} {t : Nat} :
    t ∈ joinCodes p q ↔ ∃ x ∈ p, ∃ y ∈ q, t ∈ codes x y := by simp [joinCodes]

theorem join_fwd {σ : Nat → Nat} {a b x y : List Nat} (hx : Fwd σ a x) (hy : Fwd σ b y) :
    Fwd σ (joinCodes a b) (joinCodes x y) := by
  intro T h
  obtain ⟨u,hu,v,hv,k⟩ := in_join.mp h
  obtain ⟨p,hp,sp⟩ := hx _ hu
  obtain ⟨q,hq,sq⟩ := hy _ hv
  obtain ⟨t,ht,st⟩ := push sp sq _ k
  exact ⟨t,in_join.mpr ⟨_,hp,_,hq,ht⟩,st⟩

theorem union_fwd {σ : Nat → Nat} {a b x y : List Nat} (hx : Fwd σ a x) (hy : Fwd σ b y) :
    Fwd σ (a ++ b) (x ++ y) := by
  intro T h
  rcases mem_append.mp h with h|h
  · obtain ⟨t,ht,st⟩ := hx _ h
    exact ⟨t,mem_append.mpr (.inl ht),st⟩
  · obtain ⟨t,ht,st⟩ := hy _ h
    exact ⟨t,mem_append.mpr (.inr ht),st⟩

/- Each of these three templates uses g once. The x and y inputs are free. -/
def goals (g x y : Nat) :=
  joinCodes (joinCodes (codes g x) [x]) [y] ++
  joinCodes (codes g y) (codes x y) ++
  joinCodes (joinCodes (codes x y) [g]) [x]

theorem transfer {g x y T t : Nat} (h : T ∈ goals G X Y) (e : Sim (row g x y) T t) :
    t ∈ goals g x y := by
  obtain ⟨hg,hx,hy⟩ := inputs g x y
  have f : Fwd (row g x y) (goals G X Y) (goals g x y) :=
    union_fwd (union_fwd
      (join_fwd (join_fwd (push hg hx) (single hx)) (single hy))
      (join_fwd (push hg hy) (push hx hy)))
      (join_fwd (join_fwd (push hx hy) (single hg)) (single hx))
  obtain ⟨u,hu,su⟩ := f _ h
  have eq : t = u := Nat.eq_of_testBit_eq (fun i => (e i).trans (su i).symm)
  exact eq.symm ▸ hu

theorem formula {s : List Nat} {g x y t : Nat} (hg : f1 s g) (hx : x ∈ s) (hy : y ∈ s)
    (h : t ∈ goals g x y) : f4 s t := by
  simp only [goals,mem_append,in_join,mem_singleton] at h
  rcases h with ((⟨b,⟨a,ha,p,rfl,hb⟩,q',rfl,e⟩|⟨a,ha,b,hb,e⟩)|⟨b,⟨a,ha,p,rfl,hb⟩,q',rfl,e⟩)
  · have h₂ : f2 s a := ⟨_,hx,g,hg,sw ha⟩
    have h₃ : f3 s b := .inl ⟨_,hx,a,h₂,sw hb⟩
    exact .inl ⟨_,hy,b,h₃,sw e⟩
  · exact .inr ⟨b,⟨x,hx,y,hy,hb⟩,a,⟨y,hy,g,hg,sw ha⟩,sw e⟩
  · have h₃ : f3 s b := .inr ⟨a,⟨_,hx,y,hy,ha⟩,_,hg,hb⟩
    exact .inl ⟨_,hx,b,h₃,sw e⟩

theorem up1 {s : List Nat} {t : Nat} (h : f0 s t) : f1 s t :=
  ⟨t,h,t,h,by simp [codes]⟩

theorem up2 {s : List Nat} {t : Nat} (h : f1 s t) : f2 s t := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,hx,y,up1 hy,e⟩

theorem up3 {s : List Nat} {t : Nat} (h : f2 s t) : f3 s t := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact .inl ⟨x,hx,y,up2 hy,e⟩

theorem split1 {s : List Nat} {g t : Nat} (hg : f1 s g) (h : f1 (g::s) t) :
    f1 s t ∨ ∃ x ∈ s, t ∈ codes g x := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  rcases mem_cons.mp hx with rfl|px <;> rcases mem_cons.mp hy with rfl|hy
  · obtain ⟨u,hu,_⟩ := hg
    exact .inr ⟨u,hu,absorb (by simp [codes]) e⟩
  · exact .inr ⟨_,hy,e⟩
  · exact .inr ⟨_,px,sw e⟩
  · exact .inl ⟨_,px,_,hy,e⟩

theorem inc1 {s : List Nat} {g t : Nat} (hg : f1 s g) (h : f1 (g::s) t) : f2 s t := by
  rcases split1 hg h with v|⟨x,hx,e⟩
  · exact up2 v
  · exact ⟨x,hx,g,hg,sw e⟩

theorem split2 {s : List Nat} {g t : Nat} (hg : f1 s g) (h : f2 (g::s) t) :
    f2 s t ∨ (∃ a, f1 s a ∧ t ∈ codes g a) ∨
      (∃ x ∈ s, ∃ y ∈ s, ∃ a ∈ codes g x, t ∈ codes a y) := by
  obtain ⟨y,hy,a,ha,e⟩ := h
  rcases mem_cons.mp hy with rfl|hy <;> rcases split1 hg ha with v|⟨x,hx,eq⟩
  · exact .inr (.inl ⟨a,v,e⟩)
  · exact .inl ⟨x,hx,_,hg,sw (absorb eq e)⟩
  · exact .inl ⟨y,hy,a,v,e⟩
  · exact .inr (.inr ⟨x,hx,y,hy,a,eq,sw e⟩)

theorem inc2 {s : List Nat} {g t : Nat} (hg : f1 s g) (h : f2 (g::s) t) : f3 s t := by
  rcases split2 hg h with v|⟨a,ha,e⟩|⟨x,hx,y,hy,a,ha,e⟩
  · exact up3 v
  · exact .inr ⟨g,hg,a,ha,e⟩
  · exact .inl ⟨y,hy,a,⟨x,hx,g,hg,sw ha⟩,sw e⟩

theorem one {s : List Nat} {t : Nat} (h : reach s 1 t) : f1 s t := by
  obtain ⟨g,hg,h'⟩ := h
  rcases mem_cons.mp (show t ∈ g::s from h') with eq|v
  · exact eq.symm ▸ (show f1 s g from hg)
  · exact up1 v

theorem two {s : List Nat} {t : Nat} (h : reach s 2 t) : f2 s t := by
  obtain ⟨g,hg,h'⟩ := h
  exact inc1 hg (one h')

theorem three {s : List Nat} {t : Nat} (h : reach s 3 t) : f3 s t := by
  obtain ⟨g,hg,h'⟩ := h
  exact inc2 hg (two h')

/- These are the two possible reconvergences with three gates left.
   The tables only have eight rows, independently of input mask width. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
theorem diamond_table :
    ∀ a ∈ codes G X, ∀ b ∈ codes G Y, ∀ t ∈ codes a b, t ∈ goals G X Y := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
theorem chain_table :
    ∀ a ∈ codes G X, ∀ b ∈ codes a Y, ∀ t ∈ codes G b, t ∈ goals G X Y := by
  decide +kernel

theorem diamond {s : List Nat} {g x y a b t : Nat}
    (hg : f1 s g) (hx : x ∈ s) (hy : y ∈ s)
    (ha : a ∈ codes g x) (hb : b ∈ codes g y) (ht : t ∈ codes a b) : f4 s t := by
  obtain ⟨sg,sx,sy⟩ := inputs g x y
  obtain ⟨A,hA,sa⟩ := pull sg sx ha
  obtain ⟨B,hB,sb⟩ := pull sg sy hb
  obtain ⟨T,hT,st⟩ := pull sa sb ht
  exact formula hg hx hy (transfer (diamond_table A hA B hB T hT) st)

theorem chain {s : List Nat} {g x y a b t : Nat}
    (hg : f1 s g) (hx : x ∈ s) (hy : y ∈ s)
    (ha : a ∈ codes g x) (hb : b ∈ codes a y) (ht : t ∈ codes g b) : f4 s t := by
  obtain ⟨sg,sx,sy⟩ := inputs g x y
  obtain ⟨A,hA,sa⟩ := pull sg sx ha
  obtain ⟨B,hB,sb⟩ := pull sa sy hb
  obtain ⟨T,hT,st⟩ := pull sg sb ht
  exact formula hg hx hy (transfer (chain_table A hA B hB T hT) st)

theorem four {s : List Nat} {t : Nat} (h : reach s 4 t) : f4 s t := by
  obtain ⟨g,hg,h'⟩ := h
  rcases three h' with ⟨z,hz,b,hb,e⟩|⟨a,ha,b,hb,e⟩
  · rcases mem_cons.mp hz with rfl|v
    · rcases split2 hg hb with v|⟨a,ha,w⟩|⟨x,hx,y,hy,a,ha,w⟩
      · exact .inr ⟨_,hg,b,v,e⟩
      · exact .inr ⟨_,hg,a,up2 ha,absorb w e⟩
      · exact chain hg hx hy ha w e
    · exact .inl ⟨z,v,b,inc2 hg hb,e⟩
  · rcases split1 hg ha with v|⟨x,hx,va⟩
    · exact .inr ⟨a,v,b,inc1 hg hb,e⟩
    · rcases split1 hg hb with w|⟨y,hy,vb⟩
      · exact .inr ⟨b,w,a,inc1 hg ha,sw e⟩
      · exact diamond hg hx hy va vb e

end MaskShapes
