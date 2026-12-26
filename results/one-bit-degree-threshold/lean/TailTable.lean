import TailMin

/- Regard a one-port tail as an ordinary circuit on n+1 variables.
   The first variable is the port. Only the row selected by u(x)
   is prescribed. The other row can be any Boolean function. -/
namespace TailTable
open List HalfFamily Cone TailMin

def change (r : Wire → Wire) (D : Circuit) : Circuit :=
  ⟨D.gates.map (fun g => ⟨g.op,r g.left,r g.right⟩), r D.out⟩

theorem length_eq (r : Wire → Wire) (D : Circuit) :
    (change r D).gates.length = D.gates.length := by simp [change]

theorem change_ok (r : Wire → Wire) (D : Circuit) (x m y p : Bits)
    (h : ∀ s w, Cone.read x m s (r w) = Cone.read y p s w) :
    eval (change r D) x m = eval D y p := by
  have aux (gs : List Gate) :
      run x m (gs.map (fun g => ⟨g.op,r g.left,r g.right⟩)) = run y p gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [map_cons,run,ih,h]
  simp only [eval,change,aux,h]

def expose : Wire → Wire
  | .input j => .input (j+1)
  | .message 0 => .input 0
  | .message (_+1) => .fixed false
  | w => w

def plug : Wire → Wire
  | .input 0 => .message 0
  | .input (i+1) => .input i
  | .message _ => .fixed false
  | w => w

theorem expose_ok (D : Circuit) (x : Bits) (b : Bool) :
    eval (change expose D) (b::x) [] = eval D x [b] := by
  apply change_ok
  intro s w
  cases w with
  | message j => cases j <;> rfl
  | _ => rfl

theorem plug_ok (D : Circuit) (x : Bits) (b : Bool) :
    eval (change plug D) x [b] = eval D (b::x) [] := by
  apply change_ok
  intro s w
  cases w with
  | input j => cases j <;> rfl
  | _ => rfl

def Fills (n : Nat) (u f r : Bits → Bool) :=
  ∀ x ∈ cube n, r (u x :: x) = f x

theorem completion_iff (n : Nat) (u f : Bits → Bool) (k : Nat) :
    fee n u f ≤ k ↔ ∃ r, Fills n u f r ∧ solo (n+1) r ≤ k := by
  constructor
  · intro le
    obtain ⟨D,l,v⟩ := iff_le.mpr le
    refine ⟨fun y => eval (change expose D) y [],?_,?_⟩
    · intro x hx
      exact (expose_ok D x (u x)).trans (v x hx)
    · exact Nat.le_trans (solo_le (n:=n+1) (D:=change expose D) (fun _ _ => rfl))
        ((length_eq expose D).symm ▸ l)
  · rintro ⟨r,h,le⟩
    obtain ⟨D,l,v⟩ := solo_optimal (n+1) r
    refine iff_le.mp ⟨change plug D,by rw [length_eq,l]; exact le,?_⟩
    intro x hx
    have valid : u x :: x ∈ cube (n+1) :=
      (cube_mem _ _).mpr (by rw [length_cons,(cube_mem _ _).mp hx])
    rw [plug_ok,v _ valid,h x hx]

theorem exact (n : Nat) (u f : Bits → Bool) :
    (∃ r, Fills n u f r ∧ solo (n+1) r = fee n u f) ∧
    ∀ r, Fills n u f r → fee n u f ≤ solo (n+1) r := by
  have lo (r) (h : Fills n u f r) :=
    (completion_iff n u f _).mpr ⟨r,h,Nat.le_refl _⟩
  obtain ⟨r,h,le⟩ := (completion_iff n u f _).mp (Nat.le_refl _)
  exact ⟨⟨r,h,Nat.le_antisymm le (lo r h)⟩,lo⟩

theorem optimal_split (n : Nat) (u f : Bits → Bool) :
    solo n f = solo n u + fee n u f ↔
      ∃ E D : Circuit, E.gates.length + D.gates.length = solo n f ∧
        (∀ x ∈ cube n, eval E x [] = u x) ∧
        ∀ x ∈ cube n, eval D x [eval E x []] = f x := by
  constructor
  · intro h
    obtain ⟨E,le,ve⟩ := solo_optimal n u
    obtain ⟨D,ld,vd⟩ := optimal n u f
    exact ⟨E,D,by rw [le,ld,h],ve,fun x hx => by rw [ve x hx,vd x hx]⟩
  · rintro ⟨E,D,c,ve,vd⟩
    have h := solo_le ve
    have d : fee n u f ≤ D.gates.length :=
      iff_le.mp ⟨D,Nat.le_refl _,fun x hx => by rw [← ve x hx,vd x hx]⟩
    exact Nat.le_antisymm (lower n u f) (by omega)

end TailTable
