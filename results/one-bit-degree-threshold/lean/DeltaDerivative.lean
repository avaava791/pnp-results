import DeltaCone
import CenterGate
import KeepChild

/- Offload a cofactor and pay only for a first difference and two gates.
   Neither an affine difference nor a cheap cofactor is assumed to be
   present as an internal signal of an optimum circuit. -/
namespace DeltaDerivative
open List HalfFamily Cone CenterGate DeltaCone
open TailMin (solo fee solo_le solo_optimal)

variable {N H d i : Nat} {f : Bits → Bool}

/-- One-coordinate Boolean difference on the full cube. -/
def diff (f : Bits → Bool) (i : Nat) (x : Bits) := f x ^^ f (flip x i)

/-- A live input has a cofactor computable strictly below H, up to polarity.
    The polarity is absorbed by the decoder's last gate. -/
theorem cofactor (size : solo N f = H) (pos : 0 < H)
    (live : ∃ x ∈ cube N, ∃ y ∈ cube N,
      (∀ j < N, j ≠ i → x[j]?.getD false = y[j]?.getD false) ∧ f x ≠ f y) :
    ∃ E : Bits → Bool, solo N E < H ∧
      ∃ c : Bool, ∀ x ∈ cube N, (E x ^^ c) = f (x.set i false) := by
  obtain ⟨C,len,ok⟩ := solo_optimal N f
  rw [size] at len
  let A : Scene Bits := ⟨fun x => x.set i false,fun _ => []⟩
  let D : Scene Bits := ⟨id,fun _ => []⟩
  have start (w : Wire) : ∃ y, val D [] y = norm [] (val A [] w) := by
    cases w with
    | input j =>
      by_cases e : i = j
      · subst j
        refine ⟨.fixed false,funext fun x => ?_⟩
        simp [val,A,norm,Cone.read,getElem?_set]
        split <;> rfl
      · exact ⟨.input j,funext fun x => by simp [val,D,A,norm,Cone.read,getElem?_set_ne e]⟩
    | fixed b => cases b <;> exact ⟨.fixed false,rfl⟩
    | _ => exact ⟨.fixed false,rfl⟩
  have init (_ : True) (w : Wire) : Good [] (val A [] w) (val D [] w) := by
    cases w with
    | input j =>
      by_cases e : i = j
      · subst j
        left; intro x
        simp [val,A,Cone.read,getElem?_set]
        split <;> rfl
      · exact Or.inr (fun x => by simp [val,D,A,Cone.read,getElem?_set_ne e])
    | _ => exact Or.inr (fun _ => rfl)
  obtain ⟨qs,tr,le,map,good⟩ := CenterGate.compile A D D [] True start init C.gates
  have eq (x : Bits) (hx : x ∈ cube N) :
      val A C.gates C.out x = f (x.set i false) :=
    ok _ ((cube_mem _ _).mpr (by rw [length_set,(cube_mem _ _).mp hx]))
  by_cases lt : qs.length < H
  · let K : Circuit := ⟨qs,tr C.out⟩
    refine ⟨fun x => eval K x [],Nat.lt_of_le_of_lt (solo_le (D:=K) (fun _ _ => rfl)) lt,
      val A C.gates C.out [],fun x hx => ?_⟩
    change (val D qs (tr C.out) x ^^ _) = _
    rw [map, norm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,eq x hx]
  rcases good trivial (by omega) C.out with flat|same
  · let K : Circuit := ⟨[],.fixed false⟩
    refine ⟨fun _ => false,Nat.lt_of_le_of_lt (solo_le (D:=K) (fun _ _ => rfl)) pos,
      val A C.gates C.out [],fun x hx => ?_⟩
    rw [Bool.false_xor,← flat x,eq x hx]
  obtain ⟨x,hx,y,hy,hxy,ne⟩ := live
  have lx := (cube_mem _ _).mp hx
  have ly := (cube_mem _ _).mp hy
  have equal : x.set i false = y.set i false := by
    apply List.ext_getElem (by simp [lx,ly])
    intro j hj hk
    have jn : j < N := by simpa [lx] using hj
    by_cases e : j = i
    · subst j; simp
    · have h := hxy j jn e
      rw [getElem?_eq_getElem (by omega),getElem?_eq_getElem (by omega)] at h
      simpa [getElem_set,e,Ne.symm e] using h
  exfalso; apply ne
  have atx : f (x.set i false) = f x := (eq x hx).symm.trans ((same x).trans (ok x hx))
  have aty : f (y.set i false) = f y := (eq y hy).symm.trans ((same y).trans (ok y hy))
  rw [← atx,← aty,equal]

/-- Costs include an AND and a final XOR, with both polarities free. -/
theorem bound (hard : Hard N H d f) (pos : 0 < H) (hi : i < N)
    (live : ∃ x ∈ cube N, ∃ y ∈ cube N,
      (∀ j < N, j ≠ i → x[j]?.getD false = y[j]?.getD false) ∧ f x ≠ f y)
    (b : Bool) : d ≤ solo N (fun x => diff f i x ^^ b) + 2 := by
  obtain ⟨E,cheap,c,v⟩ := cofactor hard.1 pos live
  obtain ⟨C,len,ok⟩ := solo_optimal N (fun x => diff f i x ^^ b)
  let T := TailTable.change KeepChild.clear C
  let gate := Gate.mk (fun u z => u && (z ^^ b)) (.input i) T.out
  let last := Gate.mk (fun m z => m ^^ c ^^ z) (.message 0) (.gate 0)
  let D : Circuit := ⟨last :: gate :: T.gates,.gate 0⟩
  apply Nat.le_trans (hard.2 E cheap)
  refine TailMin.iff_le.mp ⟨D,?_,fun x hx => ?_⟩
  · change T.gates.length + 2 ≤ _
    rw [show T.gates.length = C.gates.length from TailTable.length_eq _ _,len]
    exact Nat.le_refl _
  · have atx : eval T x [E x] = (diff f i x ^^ b) := by
      rw [← ok x hx]
      apply TailTable.change_ok
      intro s w
      cases w <;> rfl
    change (E x ^^ c ^^ (x[i]?.getD false && (eval T x [E x] ^^ b))) = f x
    rw [atx,Bool.xor_assoc (diff f i x),Bool.xor_self,Bool.xor_false,v x hx]
    have ix : i < x.length := by rw [(cube_mem _ _).mp hx]; exact hi
    cases h : x[i]?.getD false with
    | false =>
      have e := h
      rw [getElem?_eq_getElem ix,Option.getD_some] at e
      rw [Bool.false_and,Bool.xor_false,← e,set_getElem_self ix]
    | true =>
      rw [Bool.true_and,diff,Cone.flip,h]
      simp [Bool.xor_comm,Bool.xor_left_comm]

/-- XOR over a list of raw positions, with empty sum zero. -/
def parity : List Nat → Bits → Bool
  | [],_ => false
  | i::s,x => x[i]?.getD false ^^ parity s x

theorem realize (s : List Nat) :
    Aggregate.Realizes (s.length-1) (fun x _ => parity s x) := by
  induction s with
  | nil => exact fun _ => ⟨[],.fixed false,rfl,fun _ _ => rfl⟩
  | cons i s ih =>
    cases s with
    | nil => simpa [parity] using Aggregate.raw i
    | cons j t =>
      rw [length_cons,length_cons,Nat.add_sub_cancel]
      have z := Aggregate.join (Aggregate.raw i) ih Bool.xor
      simpa [parity] using z

/-- Characterization of degree at most two by affine first differences. -/
def Quadratic (N : Nat) (f : Bits → Bool) :=
  ∀ i < N, ∃ (s : List Nat) (b : Bool), s.Nodup ∧ i ∉ s ∧
    (∀ j ∈ s, j < N) ∧ ∀ x ∈ cube N, diff f i x = (parity s x ^^ b)

/-- The bound applies even if only one essential input has an affine difference. -/
theorem affine (hard : Hard N H d f) (pos : 0 < H) (hi : i < N)
    (essential : Essential N f) (s : List Nat) (b : Bool)
    (h : ∀ x ∈ cube N, diff f i x = (parity s x ^^ b)) :
    d ≤ s.length - 1 + 2 := by
  obtain ⟨D,len,ok⟩ := Aggregate.circuit (realize s)
  have u : solo N (fun x => diff f i x ^^ b) ≤ D.gates.length := by
    apply solo_le (D:=D)
    intro x hx
    rw [ok,h x hx,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rw [len] at u
  exact Nat.le_trans (bound hard pos hi (essential i hi) b) (Nat.add_le_add_right u 2)

theorem quadratic (hard : Hard N H d f) (essential : Essential N f)
    (quad : Quadratic N f) (hn : 2 ≤ N) :
    d ≤ N ∧ H ≤ (H-d+3)*(H-d)+1 := by
  obtain ⟨s,b,nd,out,r,h⟩ := quad 0 (by omega)
  have len : (0 :: s).length ≤ (List.range N).length := by
    apply (nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
    intro j hj
    rcases mem_cons.mp hj with rfl|u
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (r j u)
  rw [length_cons,length_range] at len
  obtain ⟨size,cone⟩ := DeltaCone.bound hard essential
  have a := affine hard (by omega) (by omega : 0 < N) essential s b h
  exact ⟨by omega,Nat.le_trans cone (Nat.add_le_add_right
    (Nat.mul_le_mul_right (H-d) (by omega)) 1)⟩

end DeltaDerivative
