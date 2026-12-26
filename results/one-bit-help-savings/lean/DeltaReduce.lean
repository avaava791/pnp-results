import DeltaErase
import DeltaPoly
import DeltaForm
import DeltaRank
import TailTable

/- Closing the anchored induction. One triple can be removed whenever
   a nonlinear gate reads one of its three raw inputs. The residual
   constant shifts are absorbed into the tables of gates reading the
   two distinguished coordinates. -/
namespace DeltaReduce
open Cone DeltaSpec DeltaForm List
variable {t j n m : Nat}

/-- Routing unbounded indices to fixed false also accounts for reads
    beyond the old input length. -/
private def source (n m : Nat) (p : Nat → Nat) : Wire → Wire
  | .input i => if i < n ∧ p i < m then .input (p i) else .fixed false
  | w => w

private def phase (n : Nat) (d : Vec) : Wire → Bool
  | .input i => if i < n then d i else false
  | _ => false

private def convert (n m : Nat) (p : Nat → Nat) (d : Vec) (g : Gate) : Gate :=
  ⟨fun u v => g.op (u ^^ phase n d g.left) (v ^^ phase n d g.right),
    source n m p g.left, source n m p g.right⟩

/-- Use indices outside the new input array to supply constants.
    No gate is spent on input polarities, and the global output may flip. -/
theorem route_full (C : Circuit) (n m : Nat) (p : Nat → Nat) (d : Vec) :
    ∃ (K : Circuit) (b : Bool), K.gates.length = C.gates.length ∧
    ∀ x : Vec, value K m x =
       (value C n (fun i => (if p i < m then x (p i) else false) ^^ d i) ^^ b) := by
  let K := Circuit.mk (C.gates.map (convert n m p d)) (source n m p C.out)
  refine ⟨K,phase n d C.out,List.length_map ..,?_⟩
  intro x
  let y := fun i => (if p i < m then x (p i) else false) ^^ d i
  have readEq (s : List Bool) (w : Wire) :
      (Cone.read (DeltaRank.word m x) [] s (source n m p w) ^^ phase n d w) =
        Cone.read (DeltaRank.word n y) [] s w := by
    cases w with
    | input i =>
      by_cases hi : i < n
      · by_cases hp : p i < m <;> simp [source,hi,hp,Cone.read,phase,DeltaRank.raw,y]
      · simp [source,hi,Cone.read,phase,DeltaRank.raw]
    | _ => simp [source,phase,Cone.read]
  have sim (gs : List Gate) : run (DeltaRank.word m x) [] (gs.map (convert n m p d)) =
      run (DeltaRank.word n y) [] gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [map_cons,run,ih,convert,readEq]
  change Cone.read (DeltaRank.word m x) [] (run (DeltaRank.word m x) [] (C.gates.map (convert n m p d)))
      (source n m p C.out) =
    (Cone.read (DeltaRank.word n y) [] (run (DeltaRank.word n y) [] C.gates) C.out ^^ phase n d C.out)
  rw [sim,← readEq,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem route (C : Circuit) (n m : Nat) (p : Nat → Nat) (d : Vec)
    (small : ∀ i < n, p i < m) :
    ∃ (K : Circuit) (b : Bool), K.gates.length = C.gates.length ∧
    ∀ x : Vec, value K m x = (value C n (fun i => x (p i) ^^ d i) ^^ b) := by
  obtain ⟨K,b,l,v⟩ := route_full C n m p d
  refine ⟨K,b,l,fun x => ?_⟩
  have eq : (range n).map (fun i => (if p i < m then x (p i) else false) ^^ d i) =
      (range n).map (fun i => x (p i) ^^ d i) :=
    map_eq_map_iff.mpr (fun i h => by rw [ite_eq_left (small i (mem_range.mp h))])
  rw [v,value,eq]
  rfl

def clip (j i : Nat) := if i < 3*j then i else i-3
def insertAt (j : Nat) (d x : Vec) := put (3*j) d (fun i => x (clip j i))
def correction (t j : Nat) (d : Vec) : Vec := fun i =>
  if i = 3*(t+1) then term j 1 d else if i = 3*(t+1)+1 then term j 2 d else false

theorem pair_eq (hj : j < t+1) (d x : Vec) (h k : Bool) :
    put (3*j) d (fun i => pair t x h k (clip j i) ^^ correction t j d i) =
    pair (t+1) (insertAt j d x) (h ^^ term j 1 d) (k ^^ term j 2 d) := by
  funext i
  by_cases a : i = 3*(t+1)
  · subst i
    simp [put,correction,pair,clip,show ¬ (3*(t+1) < 3*j) by omega,
      show ¬ (3*(t+1) ≤ 3*j+2) by omega,show 3*(t+1)-3=3*t by omega]
  by_cases b : i = 3*(t+1)+1
  · subst i
    simp [put,correction,pair,clip,show ¬ (3*(t+1)+1 < 3*j) by omega,
      show ¬ (3*(t+1)+1 ≤ 3*j+2) by omega,show 3*(t+1)+1-3=3*t+1 by omega]
  simp only [insertAt,put,correction,pair,ite_eq_right a,ite_eq_right b,Bool.xor_false]
  split
  · rfl
  · have h0 : clip j i ≠ 3*t := by unfold clip;split <;> omega
    have h1 : clip j i ≠ 3*t+1 := by unfold clip;split <;> omega
    rw [ite_eq_right h0,ite_eq_right h1]

private theorem unchanged (s : Nat) (le : s ≤ j) (d x : Vec) (c : Nat) (hc : c ≤ 2) :
    DeltaForm.sum s c (insertAt j d x) = DeltaForm.sum s c x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have a : 3*s < 3*j := by omega
    have b : 3*s+c < 3*j := by omega
    rw [DeltaForm.sum,DeltaForm.sum,ih (by omega)]
    simp [term,insertAt,put,clip,a,b,Nat.not_le_of_lt a,Nat.not_le_of_lt b]

theorem sum_eq (hj : j < t+1) (d x : Vec) (c : Nat) (hc : c ≤ 2) :
    DeltaForm.sum (t+1) c (insertAt j d x) = (DeltaForm.sum t c x ^^ term j c d) := by
  induction t with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [DeltaForm.sum,term,insertAt,put,hc]
  | succ t ih =>
    by_cases e : j = t+1
    · subst j
      rw [DeltaForm.sum,unchanged _ (Nat.le_refl _) _ _ _ hc]
      simp [term,insertAt,put,hc]
    · have a : 3*j+2 < 3*(t+1) := by omega
      have b : 3*j+2 < 3*(t+1)+c := by omega
      have u : term (t+1) c (insertAt j d x) = term t c x := by
        simp [term,insertAt,put,clip,Nat.not_le_of_lt a,Nat.not_le_of_lt b,
          show ¬ (3*(t+1)<3*j) by omega, show ¬ (3*(t+1)+c<3*j) by omega,
          show 3*(t+1)-3=3*t by omega,show 3*(t+1)+c-3=3*t+c by omega]
      rw [DeltaForm.sum,ih (by omega),u,DeltaForm.sum,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (term j c d)]

theorem erase_step (C K : Circuit) (hj : j < t+1) (ok : Anchored C (t+1))
    (d : Vec) (b : Bool)
    (v : ∀ z : Vec, value K (3*(t+1)+2) z = (value C (3*(t+1)+2) (put (3*j) d z) ^^ b)) :
    ∃ D : Circuit, D.gates.length = K.gates.length ∧ Anchored D t := by
  obtain ⟨D,r,l,val⟩ := route K (3*(t+1)+2) (3*t+2) (clip j) (correction t j d)
    (fun i hi => by unfold clip; split <;> omega)
  refine ⟨D,l,?_⟩
  intro x
  obtain ⟨s,valid⟩ := ok (insertAt j d x)
  refine ⟨s ^^ (b ^^ r),?_⟩
  intro h k
  rw [val,v,pair_eq hj,valid,sum_eq hj d x 1 (by decide),sum_eq hj d x 2 (by decide)]
  have off : ∀ u v w : Bool, ((u ^^ v) ^^ (w ^^ v)) = (u ^^ w) := by decide
  rw [off _ (term j 1 d),off _ (term j 2 d),Bool.xor_assoc,Bool.xor_assoc]

/-- Reorder the first t+1 triples by placing the final triple in slot
    j and shifting the intervening ones one slot to the right. -/
def move (t j i : Nat) :=
  if 3*j ≤ i ∧ i ≤ 3*j+2 then 3*t+(i-3*j) else clip j i

theorem shift_sum (hj : j < t+1) (x : Vec) (c : Nat) (hc : c ≤ 2) :
    DeltaForm.sum (t+1) c (fun i => x (move t j i)) = DeltaForm.sum (t+1) c x := by
  let d : Vec := fun i => x (3*t+(i-3*j))
  have e : (fun i => x (move t j i)) = insertAt j d x := by
    funext i
    unfold move insertAt put
    split <;> rfl
  rw [e,sum_eq hj d x c hc,DeltaForm.sum]
  simp [term,d]

theorem balance (gs : List Gate) :
    (gs.filter nl).length + (gs.filter (fun g => !nl g)).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases eq : nl g <;> simp [eq] <;> omega

theorem isolated (C : Circuit) (t : Nat) (ok : Anchored C t)
    (avoid : ∀ g ∈ C.gates, nl g = true → ∀ i < 3*t,
      g.left ≠ .input i ∧ g.right ≠ .input i) :
    4*t+1 ≤ C.gates.length := by
  have no : DeltaRank.NoPeriod C (3*t+2) := DeltaPoly.rigid C t ok
  have a := DeltaRank.bound C (3*t+2) no
  have b := DeltaRank.affine_bound_no_out C (3*t) _ avoid no (by omega)
  have c := balance C.gates
  omega

theorem lower_with
    (erase : ∀ (C : Circuit) (n a : Nat), a+2 < n →
      (∃ g ∈ C.gates, nl g = true ∧ ∃ i, a ≤ i ∧ i ≤ a+2 ∧
        (g.left = .input i ∨ g.right = .input i)) →
      (∀ x y : Vec, ((x a && x (a+1)) ≠ (y a && y (a+1)) ∨
        (x a && x (a+2)) ≠ (y a && y (a+2))) →
        ∃ z : Vec, value C n (put a x z) ≠ value C n (put a y z)) →
      (∀ x : Vec, ∃ y z : Vec, value C n (put a x y) ≠ value C n (put a x z)) →
      ∃ (K : Circuit) (x : Vec) (b : Bool), K.gates.length + 4 ≤ C.gates.length ∧
        ∀ z : Vec, value K n z = (value C n (put a x z) ^^ b))
    (C : Circuit) (t : Nat) (ok : Anchored C t) : 4*t+1 ≤ C.gates.length := by
  induction t generalizing C with
  | zero => exact isolated C 0 ok (fun _ _ _ _ l => by omega)
  | succ t ih =>
    by_cases used : ∃ g ∈ C.gates, nl g = true ∧ ∃ i < 3*(t+1),
        g.left = .input i ∨ g.right = .input i
    · obtain ⟨g,hg,gn,i,hi,inp⟩ := used
      let j := i/3
      have hj : j < t+1 := by unfold j; omega
      obtain ⟨K,x,b,le,v⟩ := erase C (3*(t+1)+2) (3*j) (by omega)
        ⟨g,hg,gn,i,by unfold j; omega,by unfold j; omega,inp⟩
        (DeltaPoly.sep C _ ok j hj) (DeltaPoly.non C _ ok j hj)
      obtain ⟨D,len,a⟩ := erase_step C K hj ok x b v
      have h := ih D a
      omega
    · apply isolated C _ ok
      intro g hg h i l
      exact ⟨fun e => used ⟨g,hg,h,i,l,Or.inl e⟩,fun e => used ⟨g,hg,h,i,l,Or.inr e⟩⟩

theorem lower (C : Circuit) (t : Nat) (ok : Anchored C t) : 4*t+1 ≤ C.gates.length :=
  lower_with DeltaErase.erase C t ok

end DeltaReduce
