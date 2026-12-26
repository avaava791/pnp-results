import MaskShapes
import KeepChild

/- Mask calculus for arbitrary input dimension. A mask centers a function
   at the all-false row. A wire can carry either polarity. To recover an
   exact output we absorb polarity choices into the final binary gate. -/
namespace SmallMasks
open List HalfFamily MaskSpec MaskShapes Cone TailMin

def base (n : Nat) : Bits := replicate n false

def mask (n : Nat) (f : Bits → Bool) :=
  MaskBridge.pack (cube n) (fun x => f x ^^ f (base n))

theorem base_mem (n : Nat) : base n ∈ cube n :=
  (cube_mem _ _).mpr (length_replicate ..)

theorem congruent {n : Nat} {f g : Bits → Bool} (eq : ∀ x ∈ cube n, f x = g x) :
    mask n f = mask n g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,MaskBridge.at_bit]
  cases e : (cube n)[i]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.getD_some,eq _ (mem_of_getElem? e),eq _ (base_mem n)]

theorem constant (n : Nat) (b : Bool) : mask n (fun _ => b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,MaskBridge.at_bit]
  cases (cube n)[i]? <;> simp

theorem bit {n i : Nat} {x : Bits} (h : (cube n)[i]? = some x) (f : Bits → Bool) :
    (mask n f).testBit i = (f x ^^ f (base n)) := by
  simp [mask,MaskBridge.at_bit,h]

theorem gate (n : Nat) (op : Bool → Bool → Bool) (f g : Bits → Bool) :
    mask n (fun x => op (f x) (g x)) ∈ codes (mask n f) (mask n g) := by
  let adj := fun a b => op (a ^^ f (base n)) (b ^^ g (base n)) ^^ op (f (base n)) (g (base n))
  refine code_iff.mpr ⟨adj,by simp [adj],?_⟩
  intro i
  cases h : (cube n)[i]? with
  | none => simp [mask,MaskBridge.at_bit,h,adj]
  | some x => rw [bit h,bit h,bit h]; simp [adj]

theorem decode {n : Nat} {f g q : Bits → Bool}
    (e : mask n q ∈ codes (mask n f) (mask n g)) :
    ∃ op : Bool → Bool → Bool, ∀ x ∈ cube n, op (f x) (g x) = q x := by
  obtain ⟨op,_,h⟩ := code_iff.mp e
  refine ⟨fun a b => op (a ^^ f (base n)) (b ^^ g (base n)) ^^ q (base n),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iff_getElem?.mp hx
  have eq := h i
  rw [bit hi,bit hi,bit hi] at eq
  simp [← eq]

theorem encode {n t : Nat} {f g : Bits → Bool}
    (e : t ∈ codes (mask n f) (mask n g)) :
    ∃ op : Bool → Bool → Bool, mask n (fun x => op (f x) (g x)) = t := by
  obtain ⟨op,z,h⟩ := code_iff.mp e
  refine ⟨fun a b => op (a ^^ f (base n)) (b ^^ g (base n)),?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [h]
  cases hi : (cube n)[i]? with
  | none => simp [mask,MaskBridge.at_bit,hi,z]
  | some x => rw [bit hi,bit hi,bit hi]; simp [z]

def raw (n : Nat) : List Nat :=
  0 :: (range n).map (fun j => mask n (fun x => x[j]?.getD false))

def wire (gs : List Gate) (w : Wire) (x : Bits) := Cone.read x [] (run x [] gs) w

def Seen (n : Nat) (gs : List Gate) (s : List Nat) :=
  ∀ w, mask n (wire gs w) ∈ s

theorem start (n : Nat) : Seen n [] (raw n) := by
  intro w
  cases w with
  | input j =>
    change mask n (fun x => x[j]?.getD false) ∈ raw n
    by_cases lt : j < n
    · exact mem_cons_of_mem _ (mem_map.mpr ⟨j,mem_range.mpr lt,rfl⟩)
    · have eq : mask n (fun x => x[j]?.getD false) = mask n (fun _ => false) := by
        apply congruent
        intro x hx
        have le : x.length ≤ j := by rw [(cube_mem _ _).mp hx]; omega
        simp [getElem?_eq_none le]
      rw [eq,constant]
      exact mem_cons_self
  | message _ | gate _ =>
    change mask n (fun _ => false) ∈ raw n
    rw [constant]
    exact mem_cons_self
  | fixed b =>
    change mask n (fun _ => b) ∈ raw n
    rw [constant]
    exact mem_cons_self

theorem update {n : Nat} {s : List Nat} {gs : List Gate} (c : Seen n gs s) (g : Gate) :
    ∃ u, MaskSpec.step s u ∧ Seen n (g::gs) (u::s) := by
  refine ⟨mask n (wire (g::gs) (.gate 0)),
    ⟨_,c g.left,_,c g.right,gate n g.op _ _⟩,?_⟩
  intro w
  by_cases e : w = .gate 0
  · subst w
    exact mem_cons_self
  · have eq : wire (g::gs) w = wire gs (older w) := by
      funext x
      exact read_older _ _ _ _ _ e
    rw [eq]
    exact mem_cons_of_mem _ (c _)

theorem walk {n : Nat} (gs : List Gate) (z k : Nat)
    (done : ∀ t, Seen n gs t → reach t k z) :
    reach (raw n) (gs.length + k) z := by
  induction gs generalizing k with
  | nil => rw [length_nil,Nat.zero_add]; exact done _ (start n)
  | cons g gs ih =>
    rw [length_cons,Nat.succ_add]
    apply ih (k+1)
    intro t c
    obtain ⟨u,ok,cover⟩ := update c g
    exact ⟨u,ok,done _ cover⟩

theorem from_solo {n H : Nat} {q : Bits → Bool} (h : solo n q = H) :
    reach (raw n) H (mask n q) := by
  obtain ⟨E,sz,v⟩ := solo_optimal n q
  have eq : mask n (wire E.gates E.out) = mask n q := congruent v
  rw [← eq,← h,← sz]
  exact walk E.gates _ 0 (fun _ c => c E.out)

def Available (n : Nat) (s : List Nat) (a : Nat) :=
  ∃ gs : List Gate, gs.length = a ∧ ∀ t ∈ s, ∃ w : Wire, mask n (wire gs w) = t

theorem initial (n : Nat) : Available n (raw n) 0 := by
  refine ⟨[],rfl,?_⟩
  intro t ht
  rcases mem_cons.mp ht with rfl|h
  · exact ⟨.fixed false,constant n false⟩
  · obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact ⟨.input j,rfl⟩

theorem extend {n a t : Nat} {s : List Nat} (av : Available n s a) (h : MaskSpec.step s t) :
    Available n (t::s) (a+1) := by
  obtain ⟨gs,sz,p⟩ := av
  obtain ⟨u,hu,v,hv,e⟩ := h
  obtain ⟨w,rfl⟩ := p _ hu
  obtain ⟨z,rfl⟩ := p _ hv
  obtain ⟨op,eq⟩ := encode e
  let g : Gate := ⟨op,w,z⟩
  refine ⟨g::gs,by simp [sz],?_⟩
  intro m hm
  rcases mem_cons.mp hm with rfl|old
  · exact ⟨.gate 0,eq⟩
  · obtain ⟨w,hw⟩ := p _ old
    have k : wire (g::gs) (Aggregate.push 1 w) = wire gs w := by
      funext x
      exact Aggregate.carry gs [g] x [] w
    exact ⟨_,by rw [k,hw]⟩

theorem take_prefix {n a d t : Nat} {s : List Nat} (av : Available n s a)
    (r : Nat) (h : reach s (r+d) t) :
    ∃ s', Available n s' (a+r) ∧ reach s' d t := by
  induction r generalizing a s with
  | zero => rw [Nat.zero_add] at h; exact ⟨s,av,h⟩
  | succ r ih =>
    rw [Nat.succ_add] at h
    obtain ⟨u,hu,rest⟩ := h
    have p := ih (extend av hu) rest
    rwa [Nat.add_right_comm a 1 r, Nat.add_assoc] at p

end SmallMasks
