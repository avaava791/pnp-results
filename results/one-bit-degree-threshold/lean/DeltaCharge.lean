import CenterGate
import DeltaSpec

/- A restriction with finitely many one-coordinate perturbations.
   A flat wire may carry one unpaid direction. Each additional direction
   can be entered in a ledger when a gate disappears. A gate controlled
   by a perturbed raw input can disappear without any such entry. -/
namespace DeltaCharge
open List Cone CenterGate

variable {X : Type}
abbrev W (X : Type) := Scene X → X → Bool
def sig (gs : List Gate) (w : Wire) : W X := fun A => val A gs w
def join (f r : W X) (op : Bool → Bool → Bool) : W X :=
  fun A x => op (f A x) (r A x)

variable (A : Scene X) (B : Nat → Scene X) (z : X)
def Flat (f : W X) := ∀ x, f A x = f A z
def Off (f : W X) (i : Nat) := ∀ x, f (B i) x = f A x
def Null (f : W X) := Flat A z f ∧ ∀ i, Off A B f i
def One (f : W X) (i : Nat) := Flat A z f ∧ ¬Off A B f i ∧ ∀ j, j ≠ i → Off A B f j
def Fits (L : List Nat) (f : W X) :=
  (∀ i, i ∉ L → Off A B f i) ∨ (Flat A z f ∧ ∃ j, ∀ i, i ∉ L → i ≠ j → Off A B f i)

def Forces (i : Nat) (g : Gate) (gs : List Gate) :=
  (One A B z (sig gs g.left) i ∧
    ∀ b, g.op (val A gs g.left z) b = g.op (val A gs g.left z) false) ∨
  (One A B z (sig gs g.right) i ∧
    ∀ b, g.op b (val A gs g.right z) = g.op false (val A gs g.right z))

def Touch (g : Gate) (gs : List Gate) :=
  Flat A z (sig gs g.left) ∨ Flat A z (sig gs g.right)
def EmptyIn (g : Gate) (gs : List Gate) :=
  Null A B z (sig gs g.left) ∨ Null A B z (sig gs g.right)
def Bonus (g : Gate) (gs : List Gate) :=
  (∃ i, Forces A B z i g gs) ∨ EmptyIn A B z g gs

def Has (P : Gate → List Gate → Prop) : List Gate → Prop
  | [] => False
  | g::gs => P g gs ∨ Has P gs

open Classical in
noncomputable def count (P : Gate → List Gate → Prop) : List Gate → Nat
  | [] => 0
  | g::gs => count P gs + if P g gs then 1 else 0

variable {A B z} {P Q R : Gate → List Gate → Prop} {gs : List Gate}
  {g : Gate} {L U : List Nat} {f r : W X} {i j : Nat}

theorem Has.map (h : Has P gs) (sub : ∀ g s, P g s → R g s) : Has R gs := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rcases h with h|h
    · exact Or.inl (sub _ _ h)
    · exact Or.inr (ih h)

theorem Has.pos (h : Has P gs) : 0 < count P gs := by
  classical
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [count]
    rcases h with h|h
    · rw [ite_eq_left h];omega
    · have := ih h;omega

theorem same_place (p : ∀ g s, P g s → R g s) (q : ∀ g s, Q g s → R g s)
    (h : Has P gs) (u : Has Q gs) (n : count R gs < 2) :
    Has (fun g s => P g s ∧ Q g s) gs := by
  classical
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [count] at n
    rcases h with h|h <;> rcases u with u|u
    · exact Or.inl ⟨h,u⟩
    · rw [ite_eq_left (p _ _ h)] at n; have := (u.map q).pos;omega
    · rw [ite_eq_left (q _ _ u)] at n; have := (h.map p).pos;omega
    · exact Or.inr (ih h u (by omega))

private theorem Fits.up (h : Fits A B z L f) (sub : L ⊆ U) : Fits A B z U f := by
  rcases h with e|⟨a,j,e⟩
  · exact Or.inl fun i hi => e i (fun m => hi (sub m))
  · exact Or.inr ⟨a,j,fun i hi => e i (fun m => hi (sub m))⟩

private theorem Fits.pay (h : Fits A B z L f) :
    ∃ i, ∀ j, j ∉ i::L → Off A B f j := by
  rcases h with e|⟨_,i,e⟩
  · exact ⟨0,fun j m => e j (fun u => m (mem_cons_of_mem _ u))⟩
  · exact ⟨i,fun j m => e j (fun u => m (mem_cons_of_mem _ u)) (fun p => m (mem_cons.mpr (.inl p)))⟩

private theorem paired (op : Bool → Bool → Bool) (p : Off A B f i) (q : Off A B r i) :
    Off A B (join f r op) i :=
  fun x => by unfold join; rw [p x,q x]

private theorem inherited (op : Bool → Bool → Bool) (l : Fits A B z L f)
    (p : Flat A z r) (q : ∀ i, i ∉ L → Off A B r i) :
    Fits A B z L (join f r op) := by
  rcases l with l|⟨a,i,h⟩
  · exact Or.inl fun j m => paired _ (l j m) (q j m)
  · exact Or.inr ⟨fun x => by unfold join; rw [a x,p x],i,
      fun j m d => paired _ (h j m d) (q j m)⟩

private theorem swap (op : Bool → Bool → Bool) (l : Fits A B z L r)
    (p : Flat A z f) (q : ∀ i, i ∉ L → Off A B f i) :
    Fits A B z L (join f r op) :=
  inherited (fun x y => op y x) l p q

private theorem forced (h : Forces A B z i g gs) :
    Flat A z (sig (g::gs) (.gate 0)) ∧ ∀ j, j ≠ i → Off A B (sig (g::gs) (.gate 0)) j := by
  change Flat A z (join (sig gs g.left) (sig gs g.right) g.op) ∧ _
  rcases h with ⟨⟨u,_,v⟩,c⟩|⟨⟨u,_,v⟩,c⟩
  · constructor
    · intro x
      unfold join
      rw [u x]
      exact (c _).trans (c _).symm
    · intro j d x
      change g.op (sig gs g.left (B j) x) _ = g.op (sig gs g.left A x) _
      rw [v j d x,u x]
      exact (c _).trans (c _).symm
  · constructor
    · intro x
      unfold join
      rw [u x]
      exact (c _).trans (c _).symm
    · intro j d x
      change g.op _ (sig gs g.right (B j) x) = g.op _ (sig gs g.right A x)
      rw [v j d x,u x]
      exact (c _).trans (c _).symm

private theorem bonus_touch (h : Bonus A B z g gs) : Touch A z g gs := by
  rcases h with ⟨_,⟨p,_⟩|⟨p,_⟩⟩|⟨p,_⟩|⟨p,_⟩
  · exact Or.inl p.1
  · exact Or.inr p.1
  · exact Or.inl p
  · exact Or.inr p

private theorem local_step (a : Fits A B z L (sig gs g.left))
    (b : Fits A B z L (sig gs g.right)) :
    ∃ U : List Nat, L ⊆ U ∧
      U.length + count (Bonus A B z) (g::gs) + count (Touch A z) gs ≤
        L.length + count (Bonus A B z) gs + count (Touch A z) (g::gs) ∧
      Fits A B z U (sig (g::gs) (.gate 0)) := by
  classical
  simp only [count]
  by_cases h : Bonus A B z g gs
  · rw [ite_eq_left h,ite_eq_left (bonus_touch h)]
    refine ⟨L,Subset.refl _,by omega,?_⟩
    rcases h with ⟨i,h⟩|⟨p,q⟩|⟨p,q⟩
    · exact Or.inr ⟨(forced h).1,i,fun j _ => (forced h).2 j⟩
    · exact swap g.op b p (fun j _ => q j)
    · exact inherited g.op a p (fun j _ => q j)
  rw [ite_eq_right h]
  by_cases touch : Touch A z g gs
  · rw [ite_eq_left touch]
    rcases touch with l|r
    · obtain ⟨i,q⟩ := a.pay
      exact ⟨i::L,subset_cons_of_subset _ (Subset.refl _),by rw [length_cons];omega,
        swap g.op (b.up (subset_cons_of_subset _ (Subset.refl _))) l q⟩
    · obtain ⟨i,q⟩ := b.pay
      exact ⟨i::L,subset_cons_of_subset _ (Subset.refl _),by rw [length_cons];omega,
        inherited g.op (a.up (subset_cons_of_subset _ (Subset.refl _))) r q⟩
  rw [ite_eq_right touch]
  refine ⟨L,Subset.refl _,by omega,Or.inl fun i hi => ?_⟩
  exact paired g.op ((a.resolve_right fun l => touch (Or.inl l.1)) i hi)
    ((b.resolve_right fun r => touch (Or.inr r.1)) i hi)

theorem ledger (init : ∀ w, Fits A B z [] (sig [] w)) (s : List Gate) :
    ∃ L : List Nat, L.length + count (Bonus A B z) s ≤ count (Touch A z) s ∧
      ∀ w, Fits A B z L (sig s w) := by
  induction s with
  | nil => exact ⟨[],by simp [count],init⟩
  | cons g gs ih =>
    obtain ⟨L,le,h⟩ := ih
    obtain ⟨U,sub,a,b⟩ := local_step (g:=g) (h _) (h _)
    refine ⟨U,by omega,fun w => ?_⟩
    by_cases top : w = .gate 0
    · subst w; exact b
    · have eq : (sig (g::gs) w : W X) = sig gs (older w) := funext fun D => before D _ _ _ top
      rw [eq];exact (h _).up sub

private theorem compile (A D : Scene X) (z : X)
    (start : ∀ w, ∃ y, val D [] y = norm z (val A [] w)) (s : List Gate) :
    ∃ (qs : List Gate) (tr : Wire → Wire), qs.length + count (Touch A z) s ≤ s.length ∧
      ∀ w, val D qs (tr w) = norm z (val A s w) := by
  classical
  induction s with
  | nil => exact ⟨[],fun w => (start w).choose,by simp [count],fun w => (start w).choose_spec⟩
  | cons g gs ih =>
    obtain ⟨qs,tr,le,map⟩ := ih
    rw [count,length_cons]
    by_cases h : Touch A z g gs
    · obtain ⟨w,hw⟩ := flatten A D z g gs qs tr map h
      rw [ite_eq_left h]
      refine ⟨qs,fun a => if a = .gate 0 then w else tr (older a),by omega,?_⟩
      intro j
      dsimp only
      split
      · rename_i e; subst j;exact hw
      · rename_i e;rw [before A g gs j e]; exact map _
    · rw [ite_eq_right h]
      let op := fun y u => g.op (y ^^ val A gs g.left z) (u ^^ val A gs g.right z)
          ^^ At A g gs z
      let next := Gate.mk op (tr g.left) (tr g.right)
      refine ⟨next :: qs,fun a => if a = .gate 0 then .gate 0 else
        Aggregate.push 1 (tr (older a)),by simp; omega,?_⟩
      intro j
      dsimp only
      split
      · rename_i e; subst j
        funext x
        change op (val D qs (tr g.left) x) (val D qs (tr g.right) x) = _
        rw [map,map]
        simp only [op,norm,Bool.xor_assoc,Bool.xor_self,Bool.xor_false];rfl
      · rename_i e
        rw [before A g gs j e,← map]
        funext x
        exact Aggregate.carry qs [next] (D.raw x) (D.msg x) (tr (older j))

def Minimal (C : Circuit) :=
  ∀ K : Circuit, (∀ x, eval K x [] = eval C x []) → C.gates.length ≤ K.gates.length

private def Skip (A : Scene X) (B : Nat → Scene X) (z : X) (g : Gate) (s : List Gate) :=
  Null A B z (sig (g::s) (.gate 0))

private theorem trim (s : List Gate) (none : ¬Has (EmptyIn A B z) s) :
    ∃ qs : List Gate, qs.length + count (Skip A B z) s ≤ s.length ∧
      ∀ w, ¬Null A B z (sig s w) → ∃ y,
        ∀ x, Cone.read x [] (run x [] qs) y = Cone.read x [] (run x [] s) w := by
  classical
  induction s with
  | nil => exact ⟨[],by simp [count],fun w _ => ⟨w,fun _ => rfl⟩⟩
  | cons g gs ih =>
    obtain ⟨qs,le,map⟩ := ih (fun m => none (.inr m))
    have prev (w : Wire) (e : w ≠ .gate 0) (p : ¬Null A B z (sig (g::gs) w)) :
        ∃ y, ∀ x, Cone.read x [] (run x [] qs) y = Cone.read x [] (run x [] (g::gs)) w := by
      have h : (sig (g::gs) w : W X) = sig gs (older w) := funext fun D => before D _ _ _ e
      rw [h] at p
      obtain ⟨y,v⟩ := map _ p
      exact ⟨y,fun x => (v x).trans (read_older _ _ _ _ _ e).symm⟩
    rw [count,length_cons]
    by_cases sk : Skip A B z g gs
    · rw [ite_eq_left sk]
      exact ⟨qs,by omega,fun w p => prev w (fun h => p (h.symm ▸ sk)) p⟩
    rw [ite_eq_right sk]
    obtain ⟨u,h⟩ := map g.left (fun e => none (.inl (.inl e)))
    obtain ⟨v,k⟩ := map g.right (fun e => none (.inl (.inr e)))
    let f : Gate := ⟨g.op,u,v⟩
    refine ⟨f::qs,by rw [length_cons];omega,fun w p => ?_⟩
    by_cases e : w = .gate 0
    · subst w
      refine ⟨.gate 0,fun x => ?_⟩
      change g.op (Cone.read x [] (run x [] qs) u) (Cone.read x [] (run x [] qs) v) = _
      rw [h,k];rfl
    · obtain ⟨a,r⟩ := prev _ e p
      exact ⟨Aggregate.push 1 a,fun x => (Aggregate.carry qs [f] x [] a).trans (r x)⟩

private theorem unique (h : One A B z f i) (k : One A B z f j) : i = j :=
  Classical.byContradiction fun d => k.2.1 (h.2.2 j (Ne.symm d))

private theorem two_marks (d : i ≠ j)
    (p : Forces A B z i g gs) (q : Forces A B z j g gs) :
    Skip A B z g gs ∧ ¬ EmptyIn A B z g gs := by
  constructor
  · refine ⟨(forced p).1,fun k => ?_⟩
    by_cases e : k = i
    · exact (forced q).2 k (by omega)
    · exact (forced p).2 k e
  · rcases p with ⟨l,_⟩|⟨l,_⟩ <;> rcases q with ⟨r,_⟩|⟨r,_⟩
    · exact False.elim (d (unique l r))
    · exact fun h => h.elim (fun a => l.2.1 (a.2 i)) (fun b => r.2.1 (b.2 j))
    · exact fun h => h.elim (fun a => r.2.1 (a.2 j)) (fun b => l.2.1 (b.2 i))
    · exact False.elim (d (unique l r))

theorem two {C : Circuit} (minimal : Minimal C)
    (nf : ¬Flat A z (sig C.gates C.out)) (d : i ≠ j)
    (p : Has (Forces A B z i) C.gates) (q : Has (Forces A B z j) C.gates) :
    2 ≤ count (Bonus A B z) C.gates := by
  apply Nat.le_of_not_lt
  intro small
  have both := same_place (fun _ _ h => Or.inl ⟨i,h⟩) (fun _ _ h => Or.inl ⟨j,h⟩) p q small
  have no : ¬Has (EmptyIn A B z) C.gates := by
    intro emp
    have clash := same_place (fun _ _ h => Or.inl ⟨i,h.1⟩) (fun _ _ h => Or.inr h) both emp small
    have v : Has (fun _ _ => False) C.gates :=
      clash.map fun _ _ h => (two_marks d h.1.1 h.1.2).2 h.2
    suffices ∀ gs, ¬Has (fun _ _ => False) gs from this _ v
    intro gs
    induction gs with
    | nil => exact fun h => h
    | cons g gs ih => exact fun h => h.elim id ih
  have u : Has (Skip A B z) C.gates := both.map fun _ _ h => (two_marks d h.1 h.2).1
  obtain ⟨qs,le,map⟩ := trim C.gates no
  obtain ⟨y,eq⟩ := map C.out (fun h => nf h.1)
  have a : C.gates.length ≤ qs.length := minimal ⟨qs,y⟩ eq
  have b := u.pos
  omega

theorem save (A D : Scene X) (B : Nat → Scene X) (z : X) (C : Circuit)
    (R : List Nat) (nd : R.Nodup) (extra : Nat)
    (start : ∀ w, ∃ y, val D [] y = norm z (val A [] w))
    (init : ∀ w, Fits A B z [] (sig [] w))
    (nf : ¬Flat A z (sig C.gates C.out))
    (live : ∀ i ∈ R, ¬Off A B (sig C.gates C.out) i)
    (bonus : extra ≤ count (Bonus A B z) C.gates) :
    ∃ K : Circuit, K.gates.length + (R.length + extra) ≤ C.gates.length ∧
      ∀ x, val D K.gates K.out x = (val A C.gates C.out x ^^ val A C.gates C.out z) := by
  obtain ⟨L,pay,all⟩ := ledger init C.gates
  have sub : R ⊆ L := fun i hi => Classical.byContradiction fun out =>
    live i hi ((all C.out).resolve_right (fun h => nf h.1) i out)
  have size := nd.length_le_of_subset sub
  obtain ⟨qs,tr,le,map⟩ := compile A D z start C.gates
  exact ⟨⟨qs,tr C.out⟩,by change qs.length + _ ≤ _;omega,fun x => congrFun (map _) x⟩

end DeltaCharge
