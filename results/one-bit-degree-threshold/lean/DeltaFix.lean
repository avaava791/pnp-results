import DeltaCharge
import DeltaPos
import DeltaForm
import DeltaRank

/- Restrict a finite set of input positions to a word M and route
   all remaining inputs through p. The output polarity is immaterial. -/
namespace DeltaFix
open Cone CenterGate DeltaCharge DeltaSpec DeltaForm DeltaCases

def insert (R : List Nat) (M : Vec) (p : Nat → Nat) (x : Vec) : Vec :=
  fun i => if i ∈ R then M i else x (p i)
def toggle (M : Vec) (i : Nat) : Vec := fun j => if j=i then !M j else M j

private def scene (n : Nat) (f : Vec → Vec) : Scene Vec :=
  ⟨fun x => DeltaRank.word n (f x),fun _ => []⟩
private def base (n : Nat) (R : List Nat) (M : Vec) (p : Nat → Nat) :=
  scene n (insert R M p)
private def pert (n : Nat) (R : List Nat) (M : Vec) (p : Nat → Nat) (i : Nat) :=
  base n R (toggle M i) p
private def zero : Vec := fun _ => false

variable {C : Circuit} {n m i j : Nat} {p : Nat → Nat} {M : Vec} {R : List Nat}

private theorem one (hi : i < n) (mem : i ∈ R) (s : List Gate) :
    One (base n R M p) (pert n R M p) zero (sig s (.input i)) i := by
  have valA (x : Vec) : sig s (.input i) (base n R M p) x = M i := by
    simp [sig,val,base,scene,Cone.read,DeltaRank.raw,hi,insert,mem]
  refine ⟨fun x => (valA x).trans (valA _).symm,?_,?_⟩
  · intro bad
    have e := bad zero
    rw [valA] at e
    simp [sig,val,pert,base,scene,Cone.read,DeltaRank.raw,hi,insert,mem,toggle] at e
  · intro j ne x
    rw [valA]
    simp [sig,val,pert,base,scene,Cone.read,DeltaRank.raw,hi,insert,mem,toggle,Ne.symm ne]

private theorem forced (hi : i < n) (mem : i ∈ R) (c : ctrl C i (M i)) :
    Has (Forces (base n R M p) (pert n R M p) zero i) C.gates := by
  obtain ⟨g,h,_,v⟩ := c
  suffices ∀ s, g ∈ s → Has (Forces (base n R M p) (pert n R M p) zero i) s from this _ h
  intro s
  induction s with
  | nil => simp
  | cons a s ih =>
    intro k
    rcases List.mem_cons.mp k with rfl|k
    · left
      rcases v with ⟨u,q⟩|⟨u,q⟩
      · left;rw [u]
        exact ⟨one hi mem _,by simpa [val,base,scene,Cone.read,DeltaRank.raw,hi,insert,mem] using q⟩
      · right;rw [u]
        exact ⟨one hi mem _,by simpa [val,base,scene,Cone.read,DeltaRank.raw,hi,insert,mem] using q⟩
    · exact Or.inr (ih k)

theorem save_general (C : Circuit) (n m : Nat) (R : List Nat) (M : Vec) (p : Nat → Nat)
    (nd : R.Nodup) (bounds : ∀ i ∈ R, i < n)
    (range : ∀ i < n, i ∉ R → p i < m)
    (non : ∃ x y, value C n (insert R M p x) ≠ value C n (insert R M p y))
    (live : ∀ i ∈ R, ∃ x, value C n (insert R M p x) ≠
        value C n (insert R (toggle M i) p x))
    (extra : Nat)
    (controls : extra = 0 ∨ (extra = 1 ∧ ∃ i ∈ R, ctrl C i (M i)) ∨
      (extra = 2 ∧ Minimal C ∧ ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ ctrl C i (M i) ∧ ctrl C j (M j))) :
    ∃ K : Circuit, K.gates.length + (R.length+extra) ≤ C.gates.length ∧
      ∃ b, ∀ x, value K m x = (value C n (insert R M p x) ^^ b) := by
  let A := base n R M p
  let B := pert n R M p
  let D := scene m id
  have nf : ¬ Flat A zero (sig C.gates C.out) := by
    obtain ⟨x,y,h⟩ := non
    exact fun e => h ((e x).trans (e y).symm)
  have cost : extra ≤ DeltaCharge.count (Bonus A B zero) C.gates := by
    rcases controls with rfl|controls
    · exact Nat.zero_le _
    rcases controls with ⟨rfl,i,hi,u⟩|⟨rfl,min,i,hi,j,hj,d,a,b⟩
    · have hit : Has (Forces A B zero i) C.gates := forced (bounds i hi) hi u
      exact Has.pos (P:=Bonus A B zero) (hit.map fun _ _ e => Or.inl ⟨_,e⟩)
    · exact DeltaCharge.two min nf d (forced (bounds i hi) hi a) (forced (bounds j hj) hj b)
  have start (w : Wire) : ∃ y, val D [] y = norm zero (val A [] w) := by
    cases w with
    | input i =>
      by_cases h : i < n ∧ i ∉ R
      · refine ⟨.input (p i),funext fun x => ?_⟩
        simp [A,D,base,scene,val,norm,Cone.read,DeltaRank.raw,h.1,h.2,insert,
          range i h.1 h.2,zero]
      refine ⟨.fixed false,funext fun x => ?_⟩
      by_cases e : i < n
      · have he : i ∈ R := Classical.byContradiction fun no => h ⟨e,no⟩
        simp [A,base,scene,val,norm,Cone.read,DeltaRank.raw,e,insert,he]
      · simp [A,base,scene,val,norm,Cone.read,DeltaRank.raw,e]
    | fixed b => cases b <;> exact ⟨.fixed false,rfl⟩
    | _ => exact ⟨.fixed false,rfl⟩
  have init (w : Wire) : Fits A B zero [] (sig [] w) := by
    cases w with
    | input i =>
      by_cases h : i < n ∧ i ∈ R
      · have q : One A B zero (sig [] (.input i)) i := one h.1 h.2 _
        exact .inr ⟨q.1,i,fun j _ => q.2.2 j⟩
      left; intro j _ x
      by_cases e : i < n
      · have he : i ∉ R := fun u => h ⟨e,u⟩
        simp [A,B,base,pert,scene,sig,val,Cone.read,DeltaRank.raw,e,insert,he]
      · simp [A,B,base,pert,scene,sig,val,Cone.read,DeltaRank.raw,e]
    | _ => exact .inl fun _ _ _ => rfl
  have active (i) (hi : i ∈ R) : ¬ Off A B (sig C.gates C.out) i := by
    obtain ⟨x,h⟩ := live i hi
    exact fun u => h (u x).symm
  obtain ⟨K,len,w⟩ := DeltaCharge.save A D B zero C R nd extra start init nf active cost
  exact ⟨K,len,_,w⟩

theorem save (C : Circuit) (n m : Nat) (R : List Nat) (M : Vec) (p : Nat → Nat)
    (nd : R.Nodup) (bounds : ∀ i ∈ R, i < n)
    (range : ∀ i < n, i ∉ R → p i < m)
    (non : ∃ x y, value C n (insert R M p x) ≠ value C n (insert R M p y))
    (live : ∀ i ∈ R, ∃ x, value C n (insert R M p x) ≠
        value C n (insert R (toggle M i) p x))
    (extra : Nat)
    (controls : (extra = 1 ∧ ∃ i ∈ R, ctrl C i (M i)) ∨
      (extra = 2 ∧ Minimal C ∧ ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ ctrl C i (M i) ∧ ctrl C j (M j))) :
    ∃ K : Circuit, K.gates.length + (R.length+extra) ≤ C.gates.length ∧
      ∃ b, ∀ x, value K m x = (value C n (insert R M p x) ^^ b) :=
  save_general C n m R M p nd bounds range non live extra (.inr controls)

end DeltaFix
