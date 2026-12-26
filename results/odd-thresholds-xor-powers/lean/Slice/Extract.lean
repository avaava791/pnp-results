import Slice.Layers
/-! A joint certificate gives a Transfer.Expansion. Only single-input
restrictions occur in the hypotheses. No decomposition of the joint
witness or independent-copy constraint is supplied to the proof. -/
namespace Slice.Extract
open Slice.Block Slice.Certificate Slice.Layers Slice.SeedGuard Slice.Realize
open Slice.MachineColour Slice.MachineIncidence Slice.Transfer
variable {D m q p : Nat} {α : Type} {step : α → α} {a g : α} {A : Tables α q}
  {f : Word D → Bool}

def cut (P : Word m → Prop) (bs : List (Piece m)) (u : Word m) :=
  P u ∧ vanish bs u

theorem kernel_step (b : Piece m) (xs : List (Piece m))
    (eq : ∀ t, b.f (b.h t) = board xs t)
    (P : Word m → Prop) (hp : Block.Sub P) (zeroes : ∀ u, P u → vanish xs u) :
    dimS P ≤ dimS (trim P b.h) + dimS (Directions b.f (reach b [])) := by
  have h : ∀ x u, vanish xs u → board xs (xorWord x u) = board xs x := by
    intro x u h
    clear zeroes eq
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      simp only [board,c.lin.add,h c (by simp),add0,ih (fun y hy => h _ (by simp [hy]))]
  have incl : ∀ u, project P b.h u → Directions b.f (reach b []) u := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨⟨u,fun y hy => (List.not_mem_nil hy).elim,rfl⟩,?_⟩
    rintro _ ⟨x,_,rfl⟩
    have e := h (zero m) u (zeroes u hu)
    rw [zeroAdd] at e
    unfold Diff
    rw [← b.lin.add,← b.lin.z,eq,eq,eq,eq,h _ u (zeroes u hu),e]
    simp
  have := dim_subset (project_sub hp b.lin) (directions_sub b.f (reach_sub b [])) incl
  have := rank_nullity hp b.lin
  omega

theorem collect (s : Single step a g A p f) (bs : List (Piece m))
    (cp : ∀ b ∈ bs, Copy f b) (tight : ∀ b ∈ bs, weightOfCopy b = 2*(3*q+p)) :
    ∃ (j : Nat) (es : List (V α × V α)) (xs : List (Piece m)),
    bs.length = j + es.length ∧ (∀ e ∈ es, Legal step a g e) ∧
    (xs.map (name A.label)).Perm (expanded j es) ∧
    (∀ b ∈ xs, Atom A b) ∧ (∀ x, board bs x = board xs x) ∧
    ∀ P : Word m → Prop, Block.Sub P → (∀ u, P u → vanish xs u) →
      dimS P ≤ dimS (cut P bs) + bs.length*p + es.length*(2*q) := by
  induction bs with
  | nil =>
    refine ⟨0,[],[],by simp,by simp,by simp [expanded,endpoints],by simp,fun _ => rfl,?_⟩
    intro P hp _
    have h : cut P [] = P := by funext x; simp [cut,vanish]
    simp [h]
  | cons b bs ih =>
    obtain ⟨j,es,ys,num,legal,perm,ok,out,bound⟩ :=
      ih (fun t ht => cp t (by simp [ht])) (fun t ht => tight t (by simp [ht]))
    obtain ⟨e,xs,le,names,atoms,val,cap⟩ :=
      copy_pieces s (cp b (by simp)) (tight b (by simp))
    let k := if e.isSome then j else j+1
    refine ⟨k,e.toList++es,xs++ys,?_,?_,?_,?_,?_,?_⟩
    · cases e <;> simp [k,num] <;> omega
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact le _ (by simpa using ht)
      exact legal _ ht
    · rw [List.map_append,names]
      have mid := perm.append_left (edgeNames e)
      apply mid.trans
      cases e with
      | none => simp [k,edgeNames,expanded,List.replicate_succ]
      | some e =>
        simp only [k,Option.isSome_some,ite_true,Option.toList_some,List.singleton_append,
          edgeNames,expanded,endpoints,List.flatMap_cons]
        exact List.Perm.append_right _ (List.perm_append_comm (l₁:=[some e.1,some e.2])
          (l₂:=List.replicate j none)) |>.trans (by simp)
    · intro t ht
      exact (List.mem_append.mp ht).elim (atoms t) (ok t)
    · intro x
      have ap : ∀ us : List (Piece m), board (us++ys) x = (board us x ^^ board ys x) := by
        intro us
        induction us with
        | nil => simp [board]
        | cons u us h => simp [board,h]
      rw [board,val,out,ap]
    · intro P hp hz
      have l := kernel_step b xs val P hp (fun x hx c hc => hz x hx c (by simp [hc]))
      have r := bound _ (trim_sub hp b.lin) (fun x hx c hc => hz x hx.1 c (by simp [hc]))
      have ecut : cut (trim P b.h) bs = cut P (b::bs) := by
        funext x; simp [cut,trim,vanish,and_assoc]
      rw [ecut] at r
      rw [List.length_cons,List.length_append,Nat.succ_mul,Nat.add_mul]
      omega

/-- Restore one coordinate word per edge after compression. These are
coordinates of the omitted directions. Only their rank is used. -/
theorem restore (r n w : Nat) : ∃ (t : Nat) (π : Word t → Word r) (us : List (Piece t)),
    t = r+n*w ∧ Lin π ∧ us.length = n ∧ (∀ b ∈ us, b.d ≤ w) ∧
    ∀ u, π u = zero r → vanish us u → u = zero t := by
  induction n with
  | zero => exact ⟨r,id,[],by simp,⟨rfl,fun _ _ => rfl⟩,rfl,by simp,fun _ h _ => h⟩
  | succ n ih =>
    obtain ⟨t,π,us,h,lin,num,cap,k⟩ := ih
    let b : Piece (t+w) := ⟨w,1,front t w,fun _ => false,front_lin t w⟩
    refine ⟨t+w,fun x => π (back w x),b::us.map (weaken w),?_,
      compose (back_lin t w) lin,by simp [num],?_,?_⟩
    · rw [h,Nat.succ_mul,Nat.add_assoc]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact Nat.le_refl _
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      exact cap _ hx
    · intro x pre hz
      exact joint_zero x (hz b (by simp))
        (k _ pre (vanish_weaken us x (fun y hy => hz y (by simp [hy]))))

theorem extract (s : Single step a g A p f) (width : 4 < q) {n : Nat} {fixed : Bool}
    (wit : T f (q+(2*q+p)) fixed n) : Nonempty (Expansion step a g n) := by
  obtain ⟨m,bs,rfl,big,cp,faith,aff,_⟩ := wit
  rw [show q+(2*q+p) = 3*q+p by omega] at big
  have tight := tight_each (single_limit s) bs cp faith aff (by
    rw [Nat.mul_left_comm]; omega)
  obtain ⟨j,es,xs,num,legal,perm,ok,val,bound⟩ := collect s bs cp tight
  have flat : flatOutput xs := by
    rw [show flatOutput xs = (∀ u v x, mixed (board xs) u v x = false) from rfl,← funext val]
    exact aff
  have loss := bound _ (vanish_sub xs) (fun _ h => h)
  have tr : dimS (cut (vanish xs) bs) = 0 := by
    have sub : Block.Sub (cut (vanish xs) bs) := by
      exact ⟨⟨(vanish_sub xs).z,(vanish_sub bs).z⟩,fun x y =>
        ⟨(vanish_sub xs).add x.1 y.1,(vanish_sub bs).add x.2 y.2⟩⟩
    have h := dim_subset sub (vanish_sub bs) (fun _ hx => hx.2)
    rw [faithful_dim _ faith] at h
    omega
  obtain ⟨r,ys,rank,atoms,inj,yflat,names⟩ := compress xs ok flat
  obtain ⟨t,π,us,dim,lin,len,cap,detect⟩ := restore r es.length (2*q)
  refine ⟨⟨j,es,num,legal,r,2,q,t,?_,by decide,width,ys,name A.label,
    names ▸ perm,fun y hy => ⟨(atoms _ hy).2.1,(atoms _ hy).2.2.1⟩,
    fun y hy => atom_third (atoms _ hy) 2,rigid ys atoms,yflat,inj,π,lin,us,len,cap,detect⟩⟩
  rw [Nat.mul_add,Nat.mul_left_comm] at big
  rw [Nat.mul_assoc]
  omega

/-- Single-copy hypotheses suffice for both output conditions. -/
theorem interface_of_local (s : Single step a g A p f) (width : 4 < q)
    {H : V α → Word q → Bool} (charts : EdgeAtlas step a g f H (2*q+p))
    (fixed : Bool) :
    Interface step a g (T f (q+(2*q+p)) fixed) :=
  ⟨fun _ _ => extract s width,fun es ok bal _ => realize charts fixed es ok bal⟩

end Slice.Extract
