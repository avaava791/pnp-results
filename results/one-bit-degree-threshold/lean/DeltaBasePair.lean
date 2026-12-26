import DeltaBase

/- A criterion for ruling out circuits with just one extra gate.
   If one signal r is duplicated, the first merge involving two
   coordinates other than r has a very restricted truth table. -/
namespace DeltaBase
open Cone List

abbrev Row := Nat → Bool
abbrev Column := Signal Row

def bit (i : Nat) : Column := fun x => x i

def Reads (n i : Nat) (f : Column) : Prop :=
  ∃ x y : Row, (∀ j < n, j ≠ i → x j = y j) ∧ f x ≠ f y

def Compress (n : Nat) (F : Column) (i j : Nat) (f : Column) : Prop :=
  ∀ x y : Row, (∀ k < n, k ≠ i → k ≠ j → x k = y k) → f x = f y → F x = F y

/-- Even after arbitrary local changes controlled by r, the pair i,j
    cannot be replaced by its one-bit combination. -/
def Rigid (n : Nat) (F : Column) : Prop :=
  ∀ r i j : Nat, r < n → i < j → j < n → i ≠ r → j ≠ r →
    ∀ g u v : Op, ¬ Compress n F i j (fun x => g (u (x r) (x i)) (v (x r) (x j)))

variable {n i j r b : Nat} {F f f' h : Column} {fs : List Column}

theorem Rigid.ordered (rigid : Rigid n F)
    (hr : r < n) (hi : i < n) (hj : j < n) (ne : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (g u v : Op) : ¬ Compress n F i j (fun x => g (u (x r) (x i)) (v (x r) (x j))) := by
  intro fit
  by_cases lt : i < j
  · exact rigid r i j hr lt hj ir jr g u v fit
  · apply rigid r j i hr (by omega) hi jr ir (fun a b => g b a) v u
    intro x y eq
    exact fit x y (fun k hk ki kj => eq k hk kj ki)

private theorem third (hn : 3 ≤ n) (i j : Nat) : ∃ r < n, r ≠ i ∧ r ≠ j := by
  by_cases h0 : 0 ≠ i ∧ 0 ≠ j
  · exact ⟨0,by omega,h0⟩
  by_cases h1 : 1 ≠ i ∧ 1 ≠ j
  · exact ⟨1,by omega,h1⟩
  exact ⟨2,by omega,by omega⟩

theorem Rigid.needs (rigid : Rigid n F) (hn : 3 ≤ n) : Needs F bit n := by
  intro i hi
  obtain ⟨j,hj,ji,_⟩ := third hn i i
  obtain ⟨r,hr,ri,rj⟩ := third hn i j
  apply Classical.byContradiction
  intro no
  apply rigid.ordered hr hi hj ji.symm ri.symm rj.symm
    (fun _ b => b) (fun _ b => b) (fun _ b => b)
  intro x y same eq
  apply Classical.byContradiction
  intro ne
  apply no
  refine ⟨x,y,?_,ne⟩
  intro k hk ki
  by_cases kj : k = j
  · subst k; exact eq
  · exact same k hk ki kj

private def Solo (n r : Nat) (f : Column) : Prop :=
  ∃ i < n, ∃ u : Op, ∀ x, f x = u (x r) (x i)

private def Sep (n r : Nat) (f h : Column) : Prop :=
  ∀ i < n, i ≠ r → Reads n i f → ¬ Reads n i h

private def Light (n r : Nat) (fs : List Column) : Prop :=
  (∀ f ∈ fs, Solo n r f) ∧ fs.Pairwise (Sep n r)

private theorem Light.perm {gs : List Column} (l : Light n r fs) (p : fs.Perm gs) :
    Light n r gs := by
  refine ⟨fun f hf => l.1 f (p.mem_iff.mpr hf),?_⟩
  exact (p.pairwise_iff (R := Sep n r) (by
    intro f g sep i hi ir rg rf
    exact sep i hi ir rf rg)).mp l.2

private theorem rawReads (n i : Nat) : Reads n i (bit i) := by
  refine ⟨fun _ => false,fun k => decide (k=i),?_,by simp [bit]⟩
  intro j _ ne
  simp [ne]

private theorem readIndex (hi : i < n) (use : Reads n j (bit i)) : i = j := by
  obtain ⟨x,y,eq,ne⟩ := use
  exact Classical.byContradiction fun ij => ne (eq i hi ij)

private theorem rawLight (n r : Nat) : Light n r ((range n).map bit) := by
  constructor
  · intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hf
    exact ⟨i,mem_range.mp hi,fun _ a => a,fun _ => rfl⟩
  · apply pairwise_map.mpr
    apply pairwise_iff_getElem.mpr
    intro i j hi hj lt k hk _ ri rj
    rw [getElem_range] at ri rj
    rw [length_range] at hi hj
    have a := readIndex hi ri
    have b := readIndex hj rj
    omega

private theorem Light.add (l : Light n r fs) (hr : r < n)
    (eq : ∃ u : Bool → Bool, ∀ x, f x = u (x r)) :
    Light n r (f :: fs) := by
  obtain ⟨u,hu⟩ := eq
  constructor
  · intro g hg
    rcases mem_cons.mp hg with rfl|h
    · exact ⟨r,hr,fun a _ => u a,hu⟩
    · exact l.1 g h
  · apply pairwise_cons.mpr
    refine ⟨?_,l.2⟩
    intro g _ i _ ir use
    obtain ⟨x,y,same,ne⟩ := use
    exact False.elim (ne (by rw [hu,hu,same r hr ir.symm]))

private theorem Light.block (rigid : Rigid n F) (hr : r < n)
    (l : Light n r (f :: h :: fs)) (hi : i < n) (hj : j < n)
    (ir : i ≠ r) (jr : j ≠ r)
    (fi : Reads n i f) (hj' : Reads n j h)
    (u v g : Op) (hu : ∀ x, f x = u (x r) (x i)) (hv : ∀ x, h x = v (x r) (x j))
    (based : Based F (join g f h :: fs)) : False := by
  obtain ⟨sf,p⟩ := pairwise_cons.mp l.2
  obtain ⟨sh,_⟩ := pairwise_cons.mp p
  have ij : i ≠ j := by
    intro e; subst j
    exact sf h mem_cons_self i hi ir fi hj'
  apply rigid.ordered hr hi hj ij ir jr g u v
  intro x y same eq
  apply based x y
  intro a ha
  rcases mem_cons.mp ha with rfl|ha
  · unfold join
    rw [hu,hu,hv,hv]
    exact eq
  · let z : Row := fun k => if k = i then y k else x k
    apply Eq.trans (b := a z)
    · apply Classical.byContradiction
      intro ne
      exact sf a (mem_cons_of_mem _ ha) i hi ir fi ⟨x,z,by
        intro k _ ki; simp [z,ki], ne⟩
    · apply Classical.byContradiction
      intro ne
      apply sh a ha j hj jr hj'
      refine ⟨z,y,?_,ne⟩
      intro k hk kj
      unfold z
      split
      · rfl
      · exact same k hk (by assumption) kj

private theorem unary {u : Op} (ir : i ≠ r)
    (hu : ∀ x, f x = u (x r) (x i)) (no : ¬ Reads n i f) :
    ∃ p : Bool → Bool, ∀ x, f x = p (x r) := by
  refine ⟨fun a => u a false,?_⟩
  intro x
  let y : Row := fun k => if k = i then false else x k
  have eq : f x = f y :=
    Classical.byContradiction fun ne =>
      no ⟨x,y,by intro k _ ki; simp [y,ki],ne⟩
  rw [eq,hu]
  simp [y,ir.symm]

private theorem Light.step (rigid : Rigid n F) (hr : r < n)
    (l : Light n r (f :: h :: fs)) (g : Op)
    (based : Based F (join g f h :: fs)) : Light n r (join g f h :: fs) := by
  obtain ⟨sf,p⟩ := pairwise_cons.mp l.2
  obtain ⟨sh,rest⟩ := pairwise_cons.mp p
  constructor
  · intro a ha
    rcases mem_cons.mp ha with rfl|ha
    · obtain ⟨i,hi,u,hu⟩ := l.1 f mem_cons_self
      obtain ⟨j,hj,v,hv⟩ := l.1 h (by simp)
      by_cases fi : i ≠ r ∧ Reads n i f
      · by_cases hj' : j ≠ r ∧ Reads n j h
        · exact False.elim (l.block rigid hr hi hj fi.1 hj'.1 fi.2 hj'.2 u v g hu hv based)
        have s : ∃ q : Bool → Bool, ∀ x, h x = q (x r) := by
          by_cases jr : j = r
          · subst j; exact ⟨fun a => v a a,hv⟩
          · exact unary jr hv (fun use => hj' ⟨jr,use⟩)
        obtain ⟨q,hq⟩ := s
        exact ⟨i,hi,fun a b => g (u a b) (q a),by intro x; rw [join,hu,hq]⟩
      · have s : ∃ q : Bool → Bool, ∀ x, f x = q (x r) := by
          by_cases ir : i = r
          · subst i; exact ⟨fun a => u a a,hu⟩
          · exact unary ir hu (fun use => fi ⟨ir,use⟩)
        obtain ⟨q,hq⟩ := s
        exact ⟨j,hj,fun a b => g (q a) (v a b),by intro x; rw [join,hv,hq]⟩
    · exact l.1 a (mem_cons_of_mem _ (mem_cons_of_mem _ ha))
  · apply pairwise_cons.mpr
    refine ⟨?_,rest⟩
    intro a ha i hi ir use ra
    obtain ⟨x,y,eq,ne⟩ := use
    have ef : f x = f y := Classical.byContradiction fun bad =>
      sf a (mem_cons_of_mem _ ha) i hi ir ⟨x,y,eq,bad⟩ ra
    have eh : h x = h y := Classical.byContradiction fun bad =>
      sh a ha i hi ir ⟨x,y,eq,bad⟩ ra
    exact ne (by rw [join,join,ef,eh])

private theorem terminal (rigid : Rigid n F) (hn : 3 ≤ n) (hr : r < n)
    (l : Light n r [f]) (based : Based F [f]) : False := by
  obtain ⟨i,hi,u,hu⟩ := l.1 f mem_cons_self
  obtain ⟨k,hk,ki,kr⟩ := third hn i r
  obtain ⟨x,y,same,ne⟩ := rigid.needs hn k hk
  apply ne
  apply based
  intro g hg
  obtain rfl := mem_singleton.mp hg
  rw [hu,hu]
  exact congr (congrArg u (same r hr kr.symm)) (same i hi ki.symm)

private theorem tree (rigid : Rigid n F) (hn : 3 ≤ n) (hr : r < n)
    (recp : Recipe F b fs) (z : b = 0) (l : Light n r fs) : False := by
  induction recp with
  | terminal h => exact terminal rigid hn hr l h
  | merge recp ih => exact ih z (l.step rigid hr _ recp.based)
  | duplicate => contradiction
  | perm p _ ih => exact ih z (l.perm p)

private theorem one (rigid : Rigid n F) (hn : 3 ≤ n)
    (recp : Recipe F b fs) (small : b ≤ 1)
    (raw : ((range n).map bit).Perm fs) : False := by
  induction recp with
  | terminal h => exact terminal rigid hn (show 0<n by omega) ((rawLight n 0).perm raw) h
  | @merge b g f h rest recp _ =>
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (raw.mem_iff.mpr (mem_cons_self (a:=f)))
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (raw.mem_iff.mpr (show h ∈ _ from by simp))
    obtain ⟨r,hr,ri,rj⟩ := third hn i j
    exact ((rawLight n r).perm raw).block rigid hr (mem_range.mp hi) (mem_range.mp hj)
      ri.symm rj.symm (rawReads n i) (rawReads n j) (fun _ a => a) (fun _ a => a) g
      (fun _ => rfl) (fun _ => rfl) recp.based
  | @duplicate b u rest recp _ =>
    obtain ⟨r,hr,rfl⟩ := mem_map.mp (raw.mem_iff.mpr (mem_cons_self (a:=u)))
    exact tree rigid hn (mem_range.mp hr) recp (by omega)
      (((rawLight n r).perm raw).add (mem_range.mp hr) ⟨id,fun _ => rfl⟩)
  | perm p _ ih => exact ih small (raw.trans p)

theorem Rigid.lower (rigid : Rigid n F) (hn : 3 ≤ n)
    (C : Circuit) (inputs : Row → List Bool)
    (ok : ∀ i : Nat, Allowed bit n (fun x => (inputs x)[i]?.getD false))
    (eq : ∀ x, F x = eval C (inputs x) []) : n + 1 ≤ C.gates.length := by
  obtain ⟨b,extra,le,allowed,recp⟩ := start C inputs bit n ok eq (rigid.needs hn)
  apply Nat.le_of_not_gt
  intro lt
  cases extra with
  | nil =>
    rw [append_nil] at recp
    exact one rigid hn recp (by omega) (Perm.refl _)
  | cons f xs =>
    rw [length_cons] at le
    have h : xs = [] := length_eq_zero_iff.mp (by omega)
    subst xs
    have recp' := Recipe.perm perm_append_comm recp
    rcases allowed f mem_cons_self with ⟨r,hr,rfl⟩|⟨c,rfl⟩
    · exact tree rigid hn hr recp' (by omega)
        ((rawLight n r).add hr ⟨id,fun _ => rfl⟩)
    · exact tree rigid hn (show 0<n by omega) recp' (by omega)
        ((rawLight n 0).add (by omega) ⟨fun _ => c,fun _ => rfl⟩)

end DeltaBase
