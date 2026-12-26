import CenterGate

/- Compress an arbitrary two-stage plan on the slice where its
   first raw input is false. No restriction on the number of ports. -/
namespace CenterPlan
open List HalfFamily Cone Cut CenterGate
variable {V : Type} {ids : List V} {n : Nat}

def old (b : Bool) (msg : Bits → Bits) : Scene Bits :=
  ⟨fun x => b::x,msg⟩
def fresh (msg : Bits → Bits) : Scene Bits := ⟨id,msg⟩
def base (n : Nat) := replicate n false
def nilMsg : Bits → Bits := fun _ => []

theorem base_bit (n i : Nat) : (base n)[i]?.getD false = false := by
  simp [base,getElem?_replicate]
  split <;> rfl

def bit (msg : Bits → Bits) (i : Nat) (x : Bits) := (msg x)[i]?.getD false

theorem first (n : Nat) (H : Prop) (m u v : Bits → Bits)
    (sim : ∀ i, bit v i = norm (base n) (bit m i))
    (same : H → ∀ i, Good (base n) (bit m i) (bit u i)) (gs : List Gate) :
    ∃ (qs : List Gate) (tr : Wire → Wire), qs.length ≤ gs.length ∧
      (∀ w, val (fresh v) qs (tr w) = norm (base n) (val (old false m) gs w)) ∧
      (H → qs.length = gs.length →
        ∀ w, Good (base n) (val (old false m) gs w) (val (old true u) gs w)) := by
  apply CenterGate.compile
  · intro w
    cases w with
    | gate _ => exact ⟨.fixed false,rfl⟩
    | fixed b => cases b <;> exact ⟨.fixed false,rfl⟩
    | input i =>
      cases i with
      | zero => exact ⟨.fixed false,rfl⟩
      | succ j =>
        refine ⟨.input j,funext fun x => ?_⟩
        change x[j]?.getD false = (x[j]?.getD false ^^ (base n)[j]?.getD false)
        rw [base_bit,Bool.xor_false]
    | message i => exact ⟨.message i,sim i⟩
  · intro h w
    cases w with
    | gate _ | fixed _ => exact Or.inr (fun _ => rfl)
    | input i =>
      cases i with
      | zero => exact Or.inl (fun _ => rfl)
      | succ _ => exact Or.inr (fun _ => rfl)
    | message i => exact same h i

def view (P : Plan V) (b : Bool) (x : Bits) := enc P (b::x)

theorem bank (P : Plan V) (n : Nat) :
    ∃ (qs : List Gate) (out : List Wire), qs.length ≤ P.gates.length ∧
      out.length = P.out.length ∧
      (∀ i, bit (Bank.encode qs out) i = norm (base n) (bit (view P false) i)) ∧
      (qs.length = P.gates.length →
        ∀ i, Good (base n) (bit (view P false) i) (bit (view P true) i)) := by
  have nil (i : Nat) : bit nilMsg i = norm (base n) (bit nilMsg i) := by
    funext x
    simp [bit,nilMsg,norm]
  obtain ⟨qs,tr,le,map,good⟩ := first n True _ nilMsg _ nil
    (fun _ _ => Or.inr (fun _ => rfl)) P.gates
  refine ⟨qs,P.out.map tr,le,length_map _,?_,?_⟩
  · intro i
    funext x
    simp only [bit,norm,view,enc,Bank.encode,getElem?_map]
    cases P.out[i]? with
    | none => rfl
    | some w => exact congrFun (map w) x
  · intro e i
    unfold bit view enc Bank.encode
    simp only [getElem?_map]
    cases P.out[i]? with
    | none => exact Or.inl (fun _ => rfl)
    | some w => exact good trivial e w

theorem plan (P : Plan V) (n : Nat) :
    ∃ Q : Plan V, Q.gates.length ≤ P.gates.length ∧ Q.out.length = P.out.length ∧
      (∀ i, (Q.localD i).gates.length ≤ (P.localD i).gates.length) ∧
      (∀ i, ViewCode.output Q i =
        norm (base n) (fun x => ViewCode.output P i (false::x))) ∧
      (Q.gates.length = P.gates.length → ∀ i,
        (Q.localD i).gates.length = (P.localD i).gates.length →
        Good (base n) (fun x => ViewCode.output P i (false::x))
          (fun x => ViewCode.output P i (true::x))) := by
  obtain ⟨qs,out,le,len,sim,good⟩ := bank P n
  have each (i : V) : ∃ D : Circuit,
      D.gates.length ≤ (P.localD i).gates.length ∧
      (fun x => eval D x (Bank.encode qs out x)) =
        norm (base n) (fun x => ViewCode.output P i (false::x)) ∧
      (qs.length = P.gates.length → D.gates.length = (P.localD i).gates.length →
        Good (base n) (fun x => ViewCode.output P i (false::x))
          (fun x => ViewCode.output P i (true::x))) := by
    obtain ⟨ds,tr,l,ok,stable⟩ := first n _ _ _ _ sim good (P.localD i).gates
    exact ⟨⟨ds,tr (P.localD i).out⟩,l,ok _,fun h eq => stable h eq _⟩
  let Q : Plan V := ⟨qs,out,fun i => Classical.choose (each i)⟩
  exact ⟨Q,le,len,fun i => (Classical.choose_spec (each i)).1,
    fun i => (Classical.choose_spec (each i)).2.1,fun eq i =>
      (Classical.choose_spec (each i)).2.2 eq⟩

theorem strict_sum {a b : V → Nat} (h : ∀ i, a i ≤ b i) {i : V} (hi : i ∈ ids)
    (lt : a i < b i) : (ids.map a).sum < (ids.map b).sum := by
  induction ids with
  | nil => contradiction
  | cons j ids ih =>
    rw [map_cons,map_cons,sum_cons,sum_cons]
    rcases mem_cons.mp hi with rfl|inside
    · have le := Inline.sum_le (ids:=ids) (a:=a) (b:=b) (fun k _ => h k)
      omega
    · have s := ih inside
      have hh := h j
      omega

end CenterPlan
