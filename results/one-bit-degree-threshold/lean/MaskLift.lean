import MaskCheck
import MaskSets

/- Substitute the true values of one port into symbolic five-input
   tables. A solver may use the port repeatedly and re-read all inputs. -/
namespace MaskLift
open List MaskSpec MaskShapes MaskSets MaskCheck Lane

def rowAt (a j : Nat) : Nat :=
  if j < 16 then (if a.testBit j then 16+j else j) else 32

def substAt (a x : Nat) : Nat :=
  let l := x &&& 65535
  l ^^^ ((l ^^^ (x >>> 16)) &&& a)

theorem low {s : List Nat} {u n : Nat} (h : reach s n u)
    (init : ∀ x ∈ s, x < 2^16) : u < 2^16 := by
  induction n generalizing s with
  | zero => exact init u h
  | succ n ih =>
    obtain ⟨g,⟨x,hx,y,hy,w⟩,d⟩ := h
    apply ih d
    intro z hz
    rcases mem_cons.mp hz with rfl|m
    · have a := init x hx
      have b := init y hy
      have c := Nat.and_lt_two_pow x b
      simp only [codes,mem_cons,not_mem_nil,or_false] at w
      rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · exact a
      · exact b
      · exact c
      · exact Nat.or_lt_two_pow a b
      · exact Nat.xor_lt_two_pow a b
      · exact Nat.xor_lt_two_pow a c
      · exact Nat.xor_lt_two_pow b c
    · exact init z m

theorem sim {a x : Nat} (ha : a < 2^16) (hx : x < 2^32) :
    Sim (rowAt a) x (substAt a x) := by
  intro j
  simp only [substAt,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    show 65535 = 2^16-1 by decide,Nat.testBit_two_pow_sub_one,rowAt]
  by_cases lt : j < 16
  · cases a.testBit j <;> simp [lt]
  · have bad := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide) (show 16 ≤ j by omega)))
    simp [lt,bad,Nat.testBit_lt_two_pow hx]

theorem packing {a x i : Nat} (hi : i < 1225) (eq : lane allA i = a) (hx : x < 2^32) :
    lane (build x) i = substAt a x := by
  have lo := Nat.and_lt_two_pow x (show 65535 < 2^16 by decide)
  have up : x >>> 16 < 2^16 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide),← Nat.pow_add]
    exact hx
  rw [build,lxor,land,tile_lane (show x &&& 65535 < 65536 from lo) hi,
    tile_lane (show (x &&& 65535) ^^^ (x >>> 16) < 65536 from Nat.xor_lt_two_pow lo up) hi,eq]
  rfl

def Lift (a : Nat) (H G : Nat → Prop) :=
  ∀ t, H t → ∃ x, G x ∧ x < 2^32 ∧ Sim (rowAt a) x t

theorem inputs_ok : (TwoMask.simple.all fun a =>
    (a::raw).all fun t => s0.any fun x => (decide (x < 2^32) && substAt a x == t)) = true := by
  decide +kernel

theorem start {a : Nat} (ha : a ∈ TwoMask.simple) (lt : a < 2^16) :
    Lift a (f0 (a::raw)) (f0 s0) := by
  intro t ht
  obtain ⟨x,hx,b⟩ := any_eq_true.mp (all_eq_true.mp (all_eq_true.mp inputs_ok _ ha) _ ht)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  exact ⟨x,hx,b.1,b.2 ▸ sim lt b.1⟩

theorem extend {a : Nat} {H I G J : Nat → Prop} (l : Lift a H G) (r : Lift a I J) :
    Lift a (comb H I) (comb G J) := by
  rintro t ⟨u,hu,v,hv,h⟩
  obtain ⟨x,xg,xb,xs⟩ := l _ hu
  obtain ⟨y,yg,yb,ys⟩ := r _ hv
  obtain ⟨z,hz,sz⟩ := pull xs ys h
  refine ⟨z,⟨x,xg,y,yg,hz⟩,?_,sz⟩
  have c := Nat.and_lt_two_pow x yb
  simp only [codes,mem_cons,not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · exact xb
  · exact yb
  · exact c
  · exact Nat.or_lt_two_pow xb yb
  · exact Nat.xor_lt_two_pow xb yb
  · exact Nat.xor_lt_two_pow xb c
  · exact Nat.xor_lt_two_pow yb c

theorem stage3 {a : Nat} (l : Lift a (f0 (a::raw)) (f0 s0)) :
    Lift a (f3 (a::raw)) (f3 s0) := by
  have m := extend l l
  intro t h
  rcases h with h|h
  · obtain ⟨x,hx,b,s⟩ := extend l (extend l m) t h
    exact ⟨x,Or.inl hx,b,s⟩
  · obtain ⟨x,hx,b,s⟩ := extend m m t h
    exact ⟨x,Or.inr hx,b,s⟩

theorem close {a i : Nat} {H I G J : Nat → Prop} {S T : List Nat}
    (lt : a < 2^16) (b : i < 1225) (ea : lane allA i = a)
    (l : Lift a H G) (r : Lift a I J)
    (left : ∀ x, G x → x ∈ S) (right : ∀ y, J y → y ∈ T)
    (ok : test S T = true) : ¬ comb H I (lane allT i) := by
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨x,xg,xb,xs⟩ := l _ hu
  obtain ⟨y,yg,yb,ys⟩ := r _ hv
  have lx : u = lane (build x) i := by
    rw [packing b ea xb]
    exact Nat.eq_of_testBit_eq (fun j => (xs j).trans (sim lt xb j).symm)
  have ly : v = lane (build y) i := by
    rw [packing b ea yb]
    exact Nat.eq_of_testBit_eq (fun j => (ys j).trans (sim lt yb j).symm)
  rw [lx,ly] at h
  exact excluded (all_eq_true.mp (all_eq_true.mp ok x (left _ xg)) y (right _ yg)) b h rfl

end MaskLift
