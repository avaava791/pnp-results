module
/- A marked list records both the costs and an arbitrary choice of positions.
   The objective uses integers so that a negative excess is meaningful. -/
@[expose] public section
namespace Upper

abbrev Marked := List (Nat × Bool)

def values (xs : Marked) := xs.map Prod.fst

def yes : Marked → Nat
  | [] => 0
  | (_,b)::xs => (if b then 1 else 0) + yes xs

def no : Marked → Nat
  | [] => 0
  | (_,b)::xs => (if b then 0 else 1) + no xs

def weight : Marked → Nat
  | [] => 0
  | (a,b)::xs => (if b then a else 0) + weight xs

-- Count an unmarked position preceding a marked position.
def inversions : Marked → Nat
  | [] => 0
  | (_,b)::xs => (if b then 0 else yes xs) + inversions xs

theorem total (xs : Marked) : yes xs + no xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,b⟩ := x
    cases b <;> simp [yes,no] <;> omega

@[simp] theorem yes_append (xs ys : Marked) : yes (xs ++ ys) = yes xs + yes ys := by
  induction xs with
  | nil => simp [yes]
  | cons x xs ih => obtain ⟨_,_⟩ := x; simp [yes,ih,Nat.add_assoc]

@[simp] theorem weight_append (xs ys : Marked) :
    weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => obtain ⟨_,_⟩ := x; simp [weight,ih,Nat.add_assoc]

@[simp] theorem inv_append (xs ys : Marked) :
    inversions (xs ++ ys) = inversions xs + inversions ys + no xs * yes ys := by
  induction xs with
  | nil => simp [inversions,no]
  | cons x xs ih =>
    obtain ⟨_,b⟩ := x
    cases b <;> simp [inversions,no,ih,Nat.add_mul] <;> omega

def tag (b : Bool) (xs : List Nat) := xs.map (fun x => (x,b))

@[simp] theorem values_tag (xs : List Nat) (b : Bool) : values (tag b xs) = xs := by
  simp [tag,values,Function.comp_def]

theorem mark_all (xs : List Nat) :
    yes (tag true xs) = xs.length ∧ weight (tag true xs) = xs.sum ∧
    inversions (tag true xs) = 0 ∧ no (tag true xs) = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [show tag true (x::xs) = (x,true)::tag true xs from rfl,yes,weight,
      inversions,no,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    simp [Nat.add_comm]

theorem mark_none (xs : List Nat) :
    yes (tag false xs) = 0 ∧ weight (tag false xs) = 0 ∧ inversions (tag false xs) = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp [show tag false (x::xs) = (x,false)::tag false xs from rfl,yes,weight,
      inversions,ih.1,ih.2.1,ih.2.2]

theorem shape (xs : Marked) :
    (∃ a b, xs = tag true a ++ tag false b) ∨
    (∃ u v x y, xs = u ++ (x,false)::(y,true)::v) := by
  induction xs with
  | nil => exact .inl ⟨[],[],rfl⟩
  | cons entry xs ih =>
    rcases ih with ⟨a,b,rfl⟩|⟨u,v,x,y,rfl⟩
    · obtain ⟨x,f⟩ := entry
      cases f with
      | true => exact .inl ⟨x::a,b,rfl⟩
      | false =>
        cases a with
        | nil => exact .inl ⟨[],x::b,rfl⟩
        | cons y a => exact .inr ⟨[],tag true a ++ tag false b,x,y,rfl⟩
    · exact .inr ⟨entry::u,v,x,y,rfl⟩

def options : List Nat → List Marked
  | [] => [[]]
  | x::xs => (options xs).map (List.cons (x,false)) ++
             (options xs).map (List.cons (x,true))

theorem mem_options (a : Marked) (xs : List Nat) : a ∈ options xs ↔ values a = xs := by
  induction xs generalizing a with
  | nil => simp [options,values]
  | cons x xs ih =>
    cases a with
    | nil => simp [values,options]
    | cons t a =>
      obtain ⟨y,b⟩ := t
      cases b <;> simp [options,values,ih,eq_comm] <;> exact and_comm

def score (scale cap : Nat) (a : Marked) : Int :=
  (scale : Int) * ((weight a : Int) + inversions a + (yes a : Int) * yes a)
    - (cap : Int) * yes a

-- Prefer larger excess. Break ties by choosing fewer positions.
def Better (scale cap : Nat) (a b : Marked) :=
  score scale cap b ≤ score scale cap a ∧
  (yes b < yes a → score scale cap b < score scale cap a)

theorem best_list (scale cap : Nat) (a : Marked) (xs : List Marked) :
    ∃ b ∈ a::xs, ∀ c ∈ a::xs, Better scale cap b c := by
  induction xs generalizing a with
  | nil => exact ⟨a,List.mem_cons_self,by simp [Better]⟩
  | cons y ys ih =>
    obtain ⟨b,mem,high⟩ := ih y
    by_cases h : Better scale cap a b
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with eq|rest
      · subst c; simp [Better]
      · have := high c rest
        unfold Better at *
        omega
    · refine ⟨b,List.mem_cons_of_mem _ mem,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with eq|rest
      · subst c
        unfold Better at *
        omega
      · exact high c rest

theorem best (scale cap : Nat) (a : Marked) :
    ∃ b, values b = values a ∧ ∀ c, values c = values a → Better scale cap b c := by
  have mem := (mem_options a (values a)).mpr rfl
  generalize eq : options (values a) = l at mem
  cases l with
  | nil => cases mem
  | cons x xs =>
    obtain ⟨b,hb,high⟩ := best_list scale cap x xs
    rw [←eq] at hb high
    exact ⟨b,(mem_options b _).mp hb,fun c hc => high c ((mem_options c _).mpr hc)⟩

#print axioms inv_append
#print axioms shape
#print axioms best
end Upper
