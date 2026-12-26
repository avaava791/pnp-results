import Interference
import Stable

/- Exact total cost of the shared-core family on a single unrestricted
   multi-output binary DAG. The number of outputs is positive. -/
namespace JointCircuit
open List HalfFamily Cone Joint Front Aggregate Cut
variable {V : Type} {n d : Nat} {ids : List V} {u v : List Nat} {leaf : V → Nat}

theorem lower (s : Setting ids n d u v leaf) (ne : ids ≠ []) (nd : (ids.map leaf).Nodup)
    {gs : List Gate} {out : V → Wire} (ok : DAG.Computes gs out ids n (task u v leaf)) :
    2*d + ids.length - 1 ≤ gs.length := by
  obtain ⟨i,hi⟩ := exists_mem_of_ne_nil _ ne
  have both (j : V) : [u,v,[leaf j]].flatten = (u ++ v) ++ [leaf j] := by simp
  have main : (u ++ v).Nodup := by
    have t := s.nd i hi
    rw [both] at t
    exact (nodup_append.mp t).1
  let all := (u ++ v) ++ ids.map leaf
  have unique : all.Nodup := by
    refine nodup_append.mpr ⟨main,nd,?_⟩
    intro a ha b hb eq
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    exact tag_out s hj (eq ▸ ha)
  let x := replicate n true
  have hx : x ∈ cube n := (cube_mem _ _).mpr (length_replicate ..)
  have need : ∀ a ∈ all, Stable.Needed ids n (task u v leaf) a := by
    intro a ha
    rcases mem_append.mp ha with mem|mem
    · exact ⟨i,hi,x,hx,(AtomCorners.general (s.nd i hi) (s.range i hi)).base a
        (by rw [both];exact mem_append_left _ mem)⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp mem
    exact ⟨j,hj,x,hx,(AtomCorners.general (s.nd j hj) (s.range j hj)).base _ (by simp)⟩
  have pos : 0 < u.length := by rw [s.hu];have := s.hd;omega
  obtain ⟨z,hz⟩ := exists_mem_of_ne_nil _ (length_pos_iff.mp pos)
  have b := Stable.common ok all unique need z (fun j hj =>
    ⟨x,hx,(AtomCorners.general (s.nd j hj) (s.range j hj)).base z (by simp [hz])⟩)
  unfold all at b
  rw [length_append,length_append,length_map,s.hu,s.hv] at b
  omega

def fan (w : Wire) : List Nat → List Gate
  | [] => []
  | a :: z => ⟨Bool.xor,push z.length w,.input a⟩ :: fan w z

theorem fan_length (w : Wire) (z : List Nat) : (fan w z).length = z.length := by
  induction z <;> simp_all [fan]

theorem fan_run (w : Wire) (z : List Nat) (gs : List Gate) (x : Bits) :
    run x [] (fan w z ++ gs) =
      (z.map fun a => Cone.read x [] (run x [] gs) w ^^ x[a]?.getD false) ++ run x [] gs := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have h := carry gs (fan w z) x [] w
    rw [fan_length] at h
    rw [fan,map_cons,cons_append,cons_append,run]
    change (Cone.read x [] (run x [] (fan w z ++ gs)) (push z.length w) ^^ x[a]?.getD false)
      :: run x [] (fan w z ++ gs) = _
    rw [h,ih]

theorem upper (s : Setting ids n d u v leaf) :
    ∃ (gs : List Gate) (out : V → Wire), gs.length = 2*d + ids.length - 1 ∧
      DAG.Computes gs out ids n (task u v leaf) := by
  classical
  have hd := s.hd
  have nu : u ≠ [] := length_pos_iff.mp (by rw [s.hu];omega)
  have nv : v ≠ [] := length_pos_iff.mp (by rw [s.hv];omega)
  obtain ⟨C,len,val⟩ := circuit (chunk (p:=[u,v]) (by simp) (by simp [nu,nv]))
  let gs := fan C.out (ids.map leaf) ++ C.gates
  refine ⟨gs,fun i => .gate (ids.idxOf i),?_,?_⟩
  · unfold gs
    rw [length_append,fan_length,length_map,len]
    simp only [flatten_cons,flatten_nil,length_append,length_nil,s.hu,s.hv]
    omega
  · intro x _ i hi
    let f := fun a : Nat => Cone.read x [] (run x [] C.gates) C.out ^^ x[a]?.getD false
    have lt := idxOf_lt_length_of_mem hi
    have small : ids.idxOf i < ((ids.map leaf).map f).length := by simpa using lt
    unfold gs
    rw [fan_run]
    change ((((ids.map leaf).map f) ++ run x [] C.gates)[ids.idxOf i]?).getD false = _
    rw [getElem?_append_left small,getElem?_map,getElem?_map,getElem?_eq_getElem lt,getElem_idxOf lt]
    change (eval C x [] ^^ x[leaf i]?.getD false) = Ports.target [u,v,[leaf i]] x
    rw [val,SharedUpper.core]
    rfl

/-- With zero private gates each output reads only one raw wire, a
    bank port, or a constant. These can all be returned by the bank DAG. -/
theorem zero_lower (s : Setting ids n d u v leaf) (ne : ids ≠ []) (nd : (ids.map leaf).Nodup)
    {b h : Nat} (c : Front.Can ids n (task u v leaf) b (fun _ => 0) h) :
    2*d + ids.length - 1 ≤ h := by
  obtain ⟨P,_,sz,no,ok⟩ := c
  apply Nat.le_trans _ sz
  apply lower s ne nd (out:=fun i => Budget.leaf P.out (P.localD i).out)
  intro x hx i hi
  have nil : (P.localD i).gates = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (no i hi))
  have e := ok x hx i hi
  rw [eval,nil,run,Budget.leaf_value] at e
  exact e

end JointCircuit
