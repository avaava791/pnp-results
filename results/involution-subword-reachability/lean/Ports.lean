import Std
namespace Ports

abbrev P := Bool × Bool

def route (p : P) (a b : Bool) : P := (p.1 ^^ a,p.2 ^^ b)

theorem localUnique (p q : P) :
    ∃ z : P, route p z.1 z.2 = q ∧
      ∀ w : P, route p w.1 w.2 = q → w=z := by
  refine ⟨(p.1 ^^ q.1,p.2 ^^ q.2),?_,?_⟩
  · rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [route]
  · rintro ⟨c,d⟩
    rcases p with ⟨a,b⟩
    rcases q with ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [route] <;> grind

variable {X V : Type}

inductive Path {D : Type} (E : D → D → Prop) : Nat → D → D → Prop
  | nil (x) : Path E 0 x x
  | cons {n x y z} : E x y → Path E n y z → Path E (n+1) x z

theorem bound (E : X → X → Prop) (h : X → Nat)
    (cap : ∀ x y, E x y → h y ≤ h x + 1)
    {n : Nat} {x y : X} (p : Path E n x y) : h y ≤ h x + n := by
  induction p with
  | nil => omega
  | @cons n x y z a _ ih =>
    have := cap x y a
    omega

theorem tight (E : X → X → Prop) (h : X → Nat)
    (cap : ∀ x y, E x y → h y ≤ h x + 1)
    {n : Nat} {x y : X} (p : Path E n x y) (eq : h y = h x + n) :
    Path (fun x y => E x y ∧ h y = h x + 1) n x y := by
  induction p with
  | nil => exact .nil _
  | @cons n x y z a b ih =>
    have := cap x y a
    have := bound E h cap b
    exact .cons ⟨a,by omega⟩ (ih (by omega))

theorem project (E : X → X → Prop) (F : V → V → Prop) (π : X → V)
    (sound : ∀ x y, E x y → F (π x) (π y))
    {n : Nat} {x y : X} (p : Path E n x y) : Path F n (π x) (π y) := by
  induction p with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (sound _ _ a) ih

theorem realize (E : X → X → Prop) (F : V → V → Prop) (π : X → V)
    (complete : ∀ x v, F (π x) v → ∃ y, E x y ∧ π y = v)
    {n : Nat} {s t : V} (p : Path F n s t) (x : X) (start : π x = s) :
    ∃ y, Path E n x y ∧ π y = t := by
  induction p generalizing x with
  | nil => exact ⟨x,.nil x,start⟩
  | @cons n a b c edge _ ih =>
    obtain ⟨z,hz,e⟩ := complete x b (by rwa [start])
    obtain ⟨y,hy,ey⟩ := ih z e
    exact ⟨y,.cons hz hy,ey⟩

theorem final_iff (E : X → X → Prop) (F : V → V → Prop)
    (π : X → V) (h : X → Nat) (t : V) (endPort : X)
    (cap : ∀ x y, E x y → h y ≤ h x + 1)
    (sound : ∀ x y, E x y → h y = h x + 1 → F (π x) (π y))
    (complete : ∀ x v, F (π x) v → ∃ y, E x y ∧ π y = v)
    (last : ∀ x, E x endPort ∧ h endPort = h x + 1 → π x = t)
    (finish : ∀ x, π x = t → E x endPort)
    (n : Nat) (s : X) (height : h endPort = h s + (n+1)) :
    Path E (n+1) s endPort ↔ Path F n (π s) t := by
  constructor
  · intro p
    have q := tight E h cap p height
    clear p height
    induction n generalizing s with
    | zero =>
      cases q with
      | cons a b =>
        cases b
        rw [last _ a]
        exact .nil _
    | succ n ih =>
      cases q with
      | cons a b => exact .cons (sound _ _ a.1 a.2) (ih _ b)
  · intro p
    obtain ⟨y,hy,ey⟩ := realize E F π complete p s rfl
    have append {k : Nat} {x z : X} (w : Path E k x z)
        (a : E z endPort) : Path E (k+1) x endPort := by
      induction w with
      | nil => exact .cons a (.nil _)
      | cons e _ ih => exact .cons e (ih a)
    exact append hy (finish y ey)
end Ports

namespace Ports
variable {X : Type}

-- Shift heights by one. Each block consists of local switches and a wire step.
def block (L W : X → X → Prop) (x y : X) := ∃ u, L x u ∧ W u y

theorem avoidDead (L W : X → X → Prop) (h : X → Nat)
    (flat : ∀ x u, L x u → h u = h x)
    (cap : ∀ u y, W u y → h y ≤ h u + 1)
    {n : Nat} {s t : X} (start : h s > 0) (finish : h t = h s + n)
    (p : Path (block L W) n s t) :
    Path (fun x y => h x > 0 ∧ ∃ u, L x u ∧ h u > 0 ∧ W u y ∧ h y = h u + 1) n s t := by
  have inc : ∀ x y, block L W x y → h y ≤ h x + 1 := by
    rintro x y ⟨u,a,b⟩
    rw [← flat x u a]
    exact cap u y b
  have q := tight _ h inc p finish
  clear p finish
  induction q with
  | nil => exact .nil _
  | @cons k x y z a _ ih =>
    rcases a with ⟨⟨u,l,w⟩,rise⟩
    have := flat x u l
    exact .cons ⟨start,u,l,by omega,w,by omega⟩ (ih (by omega))

def conflict (O : X → Prop) (F G : X → X) := ∃ x, O x ∧ F (G x) ≠ G (F x)

theorem triangle (O : X → Prop) (A B C : X → X) (s u v d₁ d₂ d₃ : X)
    (src : O s) (closed : ∀ x, O x → O (A x) ∧ O (B x) ∧ O (C x))
    (entry : B (A s) = u) (link : C u = d₁)
    (a1 : A d₁ = d₂) (a2 : A d₂ = d₁) (a3 : A d₃ = d₃)
    (b1 : B d₁ = d₁) (b2 : B d₂ = d₃)
    (c1 : C d₁ = u) (c2 : C d₂ = d₂) (c3 : C d₃ = v)
    (ne : d₃ ≠ d₁) (nu : d₁ ≠ u) (nv : d₃ ≠ v) :
    O d₁ ∧ O d₂ ∧ O d₃ ∧ conflict O A B ∧ conflict O A C ∧ conflict O B C := by
  have hu := (closed _ (closed _ src).1).2.1
  rw [entry] at hu
  have h1 := (closed _ hu).2.2
  rw [link] at h1
  have h2 := (closed _ h1).1
  rw [a1] at h2
  have h3 := (closed _ h2).2.1
  rw [b2] at h3
  refine ⟨h1,h2,h3,⟨d₂,h2,?_⟩,⟨d₂,h2,?_⟩,⟨d₂,h2,?_⟩⟩
  · rwa [b2,a3,a2,b1]
  · rwa [c2,a2,c1]
  · rwa [c2,b2,c3]

#print axioms avoidDead
#print axioms triangle
end Ports
