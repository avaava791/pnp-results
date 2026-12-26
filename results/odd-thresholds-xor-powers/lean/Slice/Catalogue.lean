import Slice.FlatCodes
import Slice.Coset

/-!
From per-projection lists of residual parts to a tight joint list.
No assumption that any part is matched or any list of labels balances.
A copy may carry an affine output correction in the affine convention.
-/
namespace Slice.Catalogue
open Slice.Block Slice.Certificate Slice.UpperIntrinsic Slice.SeedGuard
open Slice.ResidualParity

variable {D m k : Nat} {fixed : Bool} {β ρ : Type}

def label (lab : ∀ d, (Word d → Bool) → β) (b : Piece m) := lab b.d b.f

def Invariant (fixed : Bool) (lab : ∀ d, (Word d → Bool) → β) :=
  ∀ {n} (b c : Piece n), Coset.SameType fixed b c → label lab b = label lab c

def Split (fixed : Bool) (k : Nat) (pool : List ρ) (parts : ρ → List β)
    (lab : ∀ d, (Word d → Bool) → β) (b : Piece m) :=
  ∃ t ∈ pool, ∃ ys : List (Piece m), ys.map (label lab) = parts t ∧
    (∀ y ∈ ys, Coset.Part y) ∧
    Equivalent fixed (fun x => b.f (b.h x)) (board ys) ∧
    Coset.width ys + 2*dimS (Directions b.f (reach b [])) = 2*k

theorem quiet (b : Piece m) (xs : List (Piece m))
    (eq : Equivalent fixed (fun x => b.f (b.h x)) (board xs))
    {v : Word m} (h : vanish xs v) : Directions b.f (reach b []) (b.h v) := by
  have shift : ∀ t, board xs (xorWord t v) = board xs t := by
    clear eq
    induction xs with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro t
      simp only [board,c.lin.add,h c (by simp),add0,ih (fun a ha => h _ (by simp [ha]))]
  refine ⟨⟨v,by simp [vanish],rfl⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  have mix : mixed b.f (b.h v) (b.h x) (zero b.d) = false := by
    have e := eq.second v x (zero m)
    have z : mixed (board xs) v x (zero m) = false := by
      simp only [mixed,deriv,shift,Bool.xor_self]
    rw [z] at e
    simpa only [mixed,deriv,b.lin.add,b.lin.z] using e
  have e := (Coset.mixed_iff _ _ _ _).mp mix
  simpa only [zeroAdd] using (Coset.translated_diff _ _ _).mp e

theorem kernel (b : Piece m) (xs : List (Piece m))
    (eq : Equivalent fixed (fun x => b.f (b.h x)) (board xs))
    (P : Word m → Prop) (hp : Block.Sub P) (zeroes : ∀ u, P u → vanish xs u) :
    dimS P ≤ dimS (trim P b.h) + dimS (Directions b.f (reach b [])) := by
  have incl : ∀ u, project P b.h u → Directions b.f (reach b []) u := by
    rintro _ ⟨u,hu,rfl⟩
    exact quiet b xs eq (zeroes u hu)
  have := dim_subset (project_sub hp b.lin) (directions_sub b.f (reach_sub b [])) incl
  have := rank_nullity hp b.lin
  omega

variable {pool : List ρ} {parts : ρ → List β} {lab : ∀ d, (Word d → Bool) → β}

theorem collect (bs : List (Piece m))
    (split : ∀ b ∈ bs, Split fixed k pool parts lab b) :
    ∃ ts : List ρ, ts ⊆ pool ∧ ts.length = bs.length ∧
    ∃ ys : List (Piece m), ys.map (label lab) = ts.flatMap parts ∧
    (∀ y ∈ ys, Coset.Part y) ∧ Equivalent fixed (board bs) (board ys) ∧
    ∀ P : Word m → Prop, Block.Sub P → (∀ u, P u → vanish ys u) →
       2*dimS P + Coset.width ys ≤ 2*dimS (Extract.cut P bs) + 2*(bs.length*k) := by
  induction bs with
  | nil =>
    refine ⟨[],by simp,rfl,[],rfl,by simp,⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,?_⟩
    intro P _ _
    have eq : Extract.cut P [] = P := by funext x; simp [Extract.cut,vanish]
    simp [Coset.width,eq]
  | cons b bs ih =>
    obtain ⟨t,ht,xs,hx,good,eq,size⟩ := split b (by simp)
    obtain ⟨ts,sub,num,ys,hy,ok,eq',loss⟩ := ih (fun c hc => split c (by simp [hc]))
    refine ⟨t::ts,List.cons_subset.mpr ⟨ht,sub⟩,by simp [num],xs++ys,
      by simp [hx,hy],?_,?_,?_⟩
    · intro y h
      exact (List.mem_append.mp h).elim (good y) (ok y)
    · have ap : board (xs++ys) = fun x => board xs x ^^ board ys x := by
        funext x
        clear size hx good eq
        induction xs with
        | nil => simp [board]
        | cons a as ih => simp [board,ih]
      rw [ap]
      exact combine eq eq'
    · intro P hp hz
      have l := kernel b xs eq P hp (fun x hx a ha => hz x hx a (by simp [ha]))
      have r := loss _ (trim_sub hp b.lin) (fun x hx a ha => hz x hx.1 a (by simp [ha]))
      have ecut : Extract.cut (trim P b.h) bs = Extract.cut P (b::bs) := by
        funext x; simp [Extract.cut,trim,vanish,and_assoc]
      have ew : Coset.width (xs++ys) = Coset.width xs + Coset.width ys := by
        simp [Coset.width]
      rw [ecut] at r
      rw [ew,List.length_cons,Nat.succ_mul bs.length k]
      omega

theorem compress (ys : List (Piece m))
    (ok : ∀ b ∈ ys, Coset.Part b)
    (flat : flatOutput ys) (eq : fixed = true → ∀ x, board ys x = board ys (zero m))
    (size : 2*dimS (vanish ys) + Coset.width ys ≤ 2*m)
    (inv : Invariant fixed lab) : Paired (ys.map (label lab)) := by
  obtain ⟨r,u,hu,dim,inj,cover⟩ := Section.complement (vanish_sub ys)
  let zs := ys.map (Layers.pull hu)
  have faith : faithful zs := fun x hx => inj _ ((Layers.pull_zero hu ys x).mp hx)
  have part : ∀ c ∈ zs, Coset.Part c := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    have s := ok _ hb
    refine ⟨s.pos,?_,s.lim,s.noCut,s.indec⟩
    intro v
    obtain ⟨z,rfl⟩ := s.onto v
    obtain ⟨x,hx⟩ := cover z
    have e := hx b hb
    rw [b.lin.add,xor_zero] at e
    exact ⟨x,e.symm⟩
  have aff : flatOutput zs := by
    intro x y z
    simpa only [zs,mixed,deriv,Layers.pull_board,hu.add] using flat (u x) (u y) (u z)
  have e : Coset.width zs = Coset.width ys := by
    unfold Coset.width zs
    rw [List.map_map]
    rfl
  have count := Coset.budget [] zs part (by simpa using aff)
  rw [List.nil_append,faithful_dim zs faith] at count
  have empty : vanish ([] : List (Piece r)) = all r := by funext x; simp [vanish,all]
  rw [empty,all_dim] at count
  have tight : Coset.Tight zs := ⟨part,faith,aff,by omega⟩
  have out : fixed = true → ∀ x, board zs x = board zs (zero r) := by
    intro hf x
    simpa only [zs,Layers.pull_board,hu.z] using eq hf (u x)
  have names : zs.map (label lab) = ys.map (label lab) := by
    unfold zs
    rw [List.map_map]
    rfl
  rw [← names]
  exact Coset.paired_types tight out _ (fun b _ c _ => inv b c)

theorem extract {f : Word D → Bool} (bs : List (Piece m))
    (split : ∀ b ∈ bs, Split fixed k pool parts lab b) (inv : Invariant fixed lab)
    (hw : Witness f fixed bs) (size : m = bs.length*k) :
    RepeatAt pool parts bs.length := by
  obtain ⟨ts,sub,num,ys,names,ok,eq,loss⟩ := collect bs split
  have out : fixed = true → ∀ x, board ys x = board ys (zero m) := by
    intro hf x
    have obs := eq.constant hf x
    rw [hw.2.2.2 hf x] at obs
    exact Bool.xor_right_inj.mp obs
  have aff : flatOutput ys := fun x y z =>
    (eq.second x y z).symm.trans (hw.2.2.1 x y z)
  have cut_zero : dimS (Extract.cut (vanish ys) bs) = 0 := by
    have cz : Extract.cut (vanish ys) bs = vanish bs := by
      funext x
      apply propext
      exact ⟨fun hx => hx.2,fun hx => ⟨(hw.2.1 x hx).symm ▸ (vanish_sub ys).z,hx⟩⟩
    rw [cz,faithful_dim bs hw.2.1]
  have cap := loss _ (vanish_sub ys) (fun _ h => h)
  exact ⟨ts,sub,num,names ▸ compress ys ok aff out (by omega) inv⟩
