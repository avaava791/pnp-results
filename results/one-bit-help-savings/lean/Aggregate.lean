import Ports

/- Binary gate implementations of both types of one-bit decompositions
   for an XOR of ANDs. Gates may use raw inputs and the tail port. -/
namespace Aggregate
open List HalfFamily Cone Ports

abbrev Op := Bool → Bool → Bool
abbrev Fn := Bits → Bits → Bool

/-- A block of k gates that can be placed after any prior gate list. -/
def Realizes (k : Nat) (f : Fn) : Prop :=
  ∀ gs : List Gate, ∃ front : List Gate, ∃ w : Wire,
    front.length = k ∧
    ∀ x m, Cone.read x m (run x m (front ++ gs)) w = f x m

def push : Nat → Wire → Wire
  | k,.gate i => .gate (k+i)
  | _,w => w

theorem carry (gs front : List Gate) (x m : Bits) (w : Wire) :
    Cone.read x m (run x m (front ++ gs)) (push front.length w) =
      Cone.read x m (run x m gs) w := by
  induction front with
  | nil => cases w <;> simp [push]
  | cons g s ih =>
    cases w with
    | gate i =>
      simp only [length_cons,cons_append,run,push,Cone.read,Nat.succ_add,getElem?_cons_succ]
      exact ih
    | _ => rfl

theorem join {p q : Nat} {a b : Fn} (ra : Realizes p a) (rb : Realizes q b) (op : Op) :
    Realizes (p + q + 1) (fun x m => op (a x m) (b x m)) := by
  intro gs
  obtain ⟨u,w,lu,hu⟩ := ra gs
  obtain ⟨v,z,lv,hv⟩ := rb (u ++ gs)
  let g : Gate := ⟨op,push v.length w,z⟩
  refine ⟨g :: v ++ u,.gate 0,?_,?_⟩
  · simp [lu,lv,Nat.add_comm]
  · intro x m
    rw [append_assoc,cons_append]
    change op (Cone.read x m (run x m (v ++ (u ++ gs))) (push v.length w))
        (Cone.read x m (run x m (v ++ (u ++ gs))) z) = _
    rw [carry,hu,hv]

theorem circuit {k : Nat} {f : Fn} (r : Realizes k f) :
    ∃ C : Circuit, C.gates.length = k ∧ ∀ x m, eval C x m = f x m := by
  obtain ⟨gs,w,len,h⟩ := r []
  rw [append_nil] at h
  exact ⟨⟨gs,w⟩,len,h⟩

theorem raw (i : Nat) : Realizes 0 (fun x _ => x[i]?.getD false) :=
  fun _ => ⟨[],.input i,rfl,fun _ _ => rfl⟩

theorem port : Realizes 0 (fun _ m => m[0]?.getD false) :=
  fun _ => ⟨[],.message 0,rfl,fun _ _ => rfl⟩

theorem and_more {k : Nat} {f : Fn} (r : Realizes k f) (s : List Nat) :
    Realizes (s.length + k) (fun x m => atom x s && f x m) := by
  induction s with
  | nil => simpa [atom] using r
  | cons i s ih =>
    have u := join (raw i) ih Bool.and
    simpa [atom,Nat.succ_add,Bool.and_assoc] using u

theorem leaf {s : List Nat} (ne : s ≠ []) :
    Realizes (s.length - 1) (fun x _ => atom x s) := by
  obtain ⟨i,s,rfl⟩ := exists_cons_of_ne_nil ne
  have a := and_more (raw i) s
  have eq : (fun (x _ : Bits) => atom x s && x[i]?.getD false) =
      fun (x _ : Bits) => atom x (i :: s) := by
    funext x m
    exact Bool.and_comm ..
  rw [eq] at a
  simpa using a

theorem xor_more {k : Nat} {f : Fn} (r : Realizes k f) (p : List (List Nat))
    (good : ∀ s ∈ p, s ≠ []) :
    Realizes (p.flatten.length + k) (fun x m => mix x p ^^ f x m) := by
  induction p with
  | nil => simpa [mix] using r
  | cons s p ih =>
    have ne := good s mem_cons_self
    have u := join (leaf ne) (ih (fun t ht => good t (mem_cons_of_mem _ ht))) Bool.xor
    have pos := length_pos_iff.mpr ne
    rw [show s.length - 1 + (p.flatten.length + k) + 1 =
      (s :: p).flatten.length + k by rw [flatten_cons,length_append];omega] at u
    simpa only [mix,Bool.xor_assoc] using u

theorem chunk {p : List (List Nat)} (ne : p ≠ []) (good : ∀ s ∈ p, s ≠ []) :
    Realizes (p.flatten.length - 1) (fun x _ => mix x p) := by
  obtain ⟨s,p,rfl⟩ := exists_cons_of_ne_nil ne
  have nn := good s mem_cons_self
  have u := xor_more (leaf nn) p (fun t ht => good t (mem_cons_of_mem _ ht))
  have pos := length_pos_iff.mpr nn
  have eq : (fun (x _ : Bits) => mix x p ^^ atom x s) =
      fun (x _ : Bits) => mix x (s :: p) := by
    funext x m
    exact Bool.xor_comm ..
  rw [eq] at u
  rw [flatten_cons,length_append,show s.length + p.flatten.length - 1 =
    p.flatten.length + (s.length-1) by omega]
  exact u

theorem mix_join (x : Bits) (p q : List (List Nat)) :
    mix x (p ++ q) = (mix x p ^^ mix x q) := by
  induction p with
  | nil => simp [mix]
  | cons u p ih => rw [cons_append,mix,mix,ih,Bool.xor_assoc]

theorem atom_join (x : Bits) (s t : List Nat) :
    atom x (s ++ t) = (atom x s && atom x t) := by
  induction s with
  | nil => simp [atom]
  | cons u s ih => rw [cons_append,atom,atom,ih,Bool.and_assoc]

theorem size {p : List (List Nat)} {d : Nat} (sz : ∀ s ∈ p, s.length = d) :
    p.flatten.length = p.length * d := by
  induction p with
  | nil => simp
  | cons s p ih =>
    rw [flatten_cons,length_append,length_cons,Nat.add_mul,Nat.one_mul,sz s mem_cons_self,
      ih (fun t ht => sz t (mem_cons_of_mem _ ht)),Nat.add_comm]


/-- Compute a nonempty list of whole blocks at the bank, then all
    remaining blocks at the tail. The blocks may have different sizes. -/
theorem whole (n : Nat) (p q : List (List Nat)) (ne : p ≠ [])
    (good : ∀ s ∈ p ++ q, s ≠ []) :
    One n (target (p ++ q)) q.flatten.length (p.flatten.length-1) := by
  obtain ⟨E,lenE,valE⟩ := circuit (chunk ne (fun s hs => good s (mem_append_left _ hs)))
  obtain ⟨D,lenD,valD⟩ := circuit (xor_more port q (fun s hs => good s (mem_append_right _ hs)))
  refine ⟨E,D,Nat.le_of_eq lenE,Nat.le_of_eq (lenD.trans (Nat.add_zero _)),?_⟩
  intro x _
  rw [valD,valE,target,mix_join]
  exact Bool.xor_comm ..

/-- Compute a nonempty piece of one block at the bank, then finish that
    block and handle all subsequent blocks at the tail. -/
theorem piece (n : Nat) (s t : List Nat) (p : List (List Nat))
    (ne : s ≠ []) (good : ∀ u ∈ p, u ≠ []) :
    One n (target ((s ++ t) :: p)) (p.flatten.length + t.length) (s.length-1) := by
  obtain ⟨E,lenE,valE⟩ := circuit (leaf ne)
  obtain ⟨D,lenD,valD⟩ := circuit (xor_more (and_more port t) p good)
  refine ⟨E,D,Nat.le_of_eq lenE,Nat.le_of_eq lenD,?_⟩
  intro x _
  rw [valD,valE,target,mix,atom_join,Bool.and_comm (atom x s),Bool.xor_comm (atom x t && _)]
  rfl

theorem blocks {p : List (List Nat)} {n d : Nat} (h : Shape p n d)
    (L : Nat) (lo : 1 ≤ L) (hi : L ≤ p.length) :
    One n (target p) ((p.length - L)*d) (L*d-1) := by
  have pos : ∀ s ∈ p, s ≠ [] := fun s hs =>
    length_pos_iff.mp (by rw [h.size s hs]; exact h.pos)
  have ne : p.take L ≠ [] := length_pos_iff.mp (by rw [length_take_of_le hi];exact lo)
  have b := whole n (p.take L) (p.drop L) ne (by rw [take_append_drop];exact pos)
  have a : (p.take L).flatten.length = L*d := by
    rw [size (fun s hs => h.size s ((take_sublist L p).subset hs)),length_take_of_le hi]
  have c : (p.drop L).flatten.length = (p.length - L)*d := by
    rw [size (fun s hs => h.size s ((drop_sublist L p).subset hs)),length_drop]
  rw [take_append_drop,a,c] at b
  exact b

theorem initial {p : List (List Nat)} {n d : Nat} (h : Shape p n d)
    (ne : p ≠ []) (L : Nat) (lo : 1 ≤ L) (hi : L ≤ d) :
    One n (target p) (n - L) (L-1) := by
  obtain ⟨s,p,rfl⟩ := exists_cons_of_ne_nil ne
  have hs := h.size s mem_cons_self
  have fit : L ≤ s.length := by omega
  have valid : s.take L ≠ [] := length_pos_iff.mp (by rw [length_take_of_le fit];exact lo)
  have b := piece n (s.take L) (s.drop L) p valid (fun t ht =>
    length_pos_iff.mp (by rw [h.size t (mem_cons_of_mem _ ht)]; exact h.pos))
  have full := h.full
  rw [flatten_cons,length_append] at full
  rw [take_append_drop,length_drop,length_take_of_le fit,
    show p.flatten.length + (s.length-L) = n-L by omega] at b
  exact b

end Aggregate
