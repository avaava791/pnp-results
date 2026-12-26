import FreshXor
import CopyBlocks
import KeepChild

/- Attach one fresh raw bit to each listed output. Every port/gate
   budget can be held fixed as these new bits are introduced. -/
namespace TagList
open List HalfFamily Cone Cut CenterPlan TotalMin FreshXor
variable {V : Type} [DecidableEq V] {ids js : List V} {n : Nat} {q : Bits → Bool}

def add (q : Bits → Bool) : List V → V → Bits → Bool
  | [] => fun _ => q
  | i :: is => FreshXor.attach i (add q is)

theorem origin (z : q (base n) = false) (js : List V) (i : V) :
    add q js i (base (n+js.length)) = false := by
  induction js with
  | nil => exact z
  | cons j js ih =>
    rw [length_cons,Nat.add_succ,show base (n+js.length+1) = false::base (n+js.length)
      from replicate_succ]
    simp [add,FreshXor.attach,ih]

theorem live (on : ∃ x ∈ cube n, q x = true) (js : List V) (i : V) :
    Active (n+js.length) (add q js) i := by
  induction js with
  | nil => exact on
  | cons j js ih =>
    obtain ⟨x,hx,v⟩ := ih
    rw [length_cons,Nat.add_succ]
    exact ⟨_,FreshXor.extra hx false,by simp [add,FreshXor.attach,v]⟩

theorem lift (z : q (base n) = false) (on : ∃ x ∈ cube n, q x = true)
    (nd : ids.Nodup) (sub : js ⊆ ids) (b h : Nat) :
    value ids (n+js.length) (add q js) b h =
      value ids n (fun _ => q) b h + js.length := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    have g : Grounded ids (n+js.length) (add q js) := fun j _ => origin z js j
    have hi := sub mem_cons_self
    rw [length_cons,Nat.add_succ,add,FreshXor.exact g nd hi (live on js i),
      ih (fun _ l => sub (mem_cons_of_mem _ l)),Nat.add_assoc]

theorem distinct (z : q (base n) = false) {i j : V} (hi : i ∈ js) (diff : i ≠ j) :
    ∃ x ∈ cube (n+js.length), add q js i x ≠ add q js j x := by
  induction js with
  | nil => contradiction
  | cons a js ih =>
    rw [length_cons,Nat.add_succ]
    rw [add]
    rcases mem_cons.mp hi with eq|mem
    · subst a
      have hx : base (n+js.length) ∈ cube (n+js.length) := by simp [base,cube_mem]
      exact ⟨_,FreshXor.extra hx true,by simp [FreshXor.attach,Ne.symm diff,origin z]⟩
    · obtain ⟨x,hx,v⟩ := ih mem
      exact ⟨_,FreshXor.extra hx false,by simpa [FreshXor.attach] using v⟩

def Sensitive (n : Nat) (q : Bits → Bool) (a : Nat) :=
  ∃ x ∈ cube n, q (Cone.flip x a) ≠ q x

theorem old {a : Nat} (s : Sensitive n q a) (js : List V) (i : V) :
    Sensitive (n+js.length) (add q js i) (a+js.length) := by
  induction js with
  | nil => exact s
  | cons j js ih =>
    obtain ⟨x,hx,d⟩ := ih
    rw [length_cons,Nat.add_succ,Nat.add_succ]
    refine ⟨_,FreshXor.extra hx false,?_⟩
    have e : Cone.flip (false::x) (a+js.length+1) = false::Cone.flip x (a+js.length) := by
      simp [Cone.flip]
    rw [e]
    simpa [add,FreshXor.attach] using d

theorem fresh {i : V} (hi : i ∈ js) (n : Nat) (q : Bits → Bool) :
    ∃ a, a < js.length ∧ Sensitive (n+js.length) (add q js i) a := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    rw [length_cons,Nat.add_succ]
    rcases mem_cons.mp hi with eq|mem
    · subst j
      have hx : base (n+js.length) ∈ cube (n+js.length) := by simp [base,cube_mem]
      refine ⟨0,Nat.succ_pos _,_,FreshXor.extra hx false,?_⟩
      simp [add,Cone.flip,FreshXor.attach]
    · obtain ⟨a,lt,x,hx,d⟩ := ih mem
      refine ⟨a+1,by omega,_,FreshXor.extra hx false,?_⟩
      have e : Cone.flip (false::x) (a+1) = false::Cone.flip x a := by simp [Cone.flip]
      rw [e]
      simpa [add,FreshXor.attach] using d

theorem support {s : List Nat} (nd : s.Nodup) (sens : ∀ a ∈ s, Sensitive n q a)
    {i : V} (hi : i ∈ js) :
    ∃ u : List Nat, u.Nodup ∧ u.length = s.length + 1 ∧
      ∀ a ∈ u, Sensitive (n+js.length) (add q js i) a := by
  obtain ⟨a,lt,new⟩ := fresh hi n q
  let w := s.map (fun t => t+js.length)
  have aw : a ∉ w := by
    intro hit
    obtain ⟨x,_,e⟩ := mem_map.mp hit
    omega
  have wn : w.Nodup := HalfFamily.map_nd _ _ nd (fun x _ y _ e => by omega)
  refine ⟨a :: w,nodup_cons.mpr ⟨aw,wn⟩,by simp [w],?_⟩
  intro x hx
  rcases mem_cons.mp hx with rfl|hx
  · exact new
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact old (sens y hy) js i

end TagList
