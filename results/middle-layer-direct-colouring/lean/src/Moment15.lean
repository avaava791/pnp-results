import Pairs15
namespace Color15
variable {n : Nat}

theorem linear (n : Nat) (F G : Word → Int) :
    E n (fun x => F x + G x) = E n F + E n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [E,ih]; omega

theorem scale (n : Nat) (F : Word → Int) (a : Int) :
    E n (fun x => a*F x) = a*E n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [E,ih,Int.mul_add]

theorem minus_E (n : Nat) (F G : Word → Int) :
    E n (fun x => F x - G x) = E n F - E n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [E,ih]; omega

theorem zero_E (n : Nat) : E n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [E,ih]; rfl

theorem pairs (m : Nat) (F : Word → Int) :
    E (2*(m+1)) F = E (2*m) (fun x =>
      (F (false::false::x) + F (false::true::x)) +
      (F (true::false::x) + F (true::true::x))) := by
  rw [Nat.mul_succ,E,E,E,linear,linear,linear]

theorem mode_sum (m t : Nat) (F : Nat → Word → Int) : E (2*m) (mode (t+1) F) = 0 := by
  induction m generalizing F with
  | zero => simp [E,mode,singles,char]
  | succ m ih =>
    rw [pairs]
    have eq (x : Word) :
        (mode (t+1) F (false::false::x) + mode (t+1) F (false::true::x)) +
        (mode (t+1) F (true::false::x) + mode (t+1) F (true::true::x)) =
        mode (t+1) (fun r z => F r (false::z)) x +
        mode (t+1) (fun r z => F r (true::z)) x := by
      simp [mode,singles,solid,char,s]; grind
    simp only [eq,linear,ih,Int.add_zero]

def M (n : Nat) (F : Word → Int) (i : Nat) := E n (fun x => F x * point i x)

theorem mode_M (m t : Nat) (F : Nat → Word → Int) (i : Nat) :
    M (2*m) (mode (t+2) F) i = 0 := by
  induction m generalizing F i with
  | zero => simp [M,E,mode,singles,char]
  | succ m ih =>
    unfold M at *
    rw [pairs]
    match i with
    | 0 =>
      have eq (x : Word) :
          (mode (t+2) F (false::false::x)*point 0 (false::false::x) +
           mode (t+2) F (false::true::x)*point 0 (false::true::x)) +
          (mode (t+2) F (true::false::x)*point 0 (true::false::x) +
           mode (t+2) F (true::true::x)*point 0 (true::true::x)) =
          mode (t+2) (fun r z => F r (true::z) - F r (false::z)) x +
          2 * mode (t+1) (fun r z => F (r+1) z) x := by
        simp [mode,singles,solid,char,point,s,Int.mul_sub]; grind
      simp only [eq,linear,scale,mode_sum]; rfl
    | 1 =>
      have eq (x : Word) :
          (mode (t+2) F (false::false::x)*point 1 (false::false::x) +
           mode (t+2) F (false::true::x)*point 1 (false::true::x)) +
          (mode (t+2) F (true::false::x)*point 1 (true::false::x) +
           mode (t+2) F (true::true::x)*point 1 (true::true::x)) =
          mode (t+2) (fun r z => F r (true::z) - F r (false::z)) x -
          2 * mode (t+1) (fun r z => F (r+1) z) x := by
        simp [mode,singles,solid,char,point,s,Int.mul_sub]; grind
      simp only [eq,minus_E,scale,mode_sum]; rfl
    | j+2 =>
      have eq (x : Word) :
          (mode (t+2) F (false::false::x)*point (j+2) (false::false::x) +
           mode (t+2) F (false::true::x)*point (j+2) (false::true::x)) +
          (mode (t+2) F (true::false::x)*point (j+2) (true::false::x) +
           mode (t+2) F (true::true::x)*point (j+2) (true::true::x)) =
          mode (t+2) (fun r z => F r (true::z) + F r (false::z)) x * point j x := by
        simp [mode,singles,solid,char,point,s,Int.mul_add]; grind
      simp only [eq,ih]

theorem pack_sum (m : Nat) (F : Word → Int) : E (2*m) (pack F) = E m F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [pairs]
    have eq (x : Word) :
        (pack F (false::false::x) + pack F (false::true::x)) +
        (pack F (true::false::x) + pack F (true::true::x)) =
        pack (fun z => F (false::z)) x + pack (fun z => F (true::z)) x := by
      simp [pack,singles,solid]
    simp only [eq,linear,ih]
    rfl

theorem pack_M (m : Nat) (F : Word → Int) (i : Nat) (l : i < 2*m) :
    M (2*m) (pack F) i = M m F (i/2) := by
  induction m generalizing F i with
  | zero => omega
  | succ m ih =>
    unfold M at *
    rw [pairs,E]
    match i with
    | 0 | 1 =>
      simp [pack,singles,solid,point,s]
      all_goals
        have p := pack_sum m (fun x => -F (false::x))
        have q := pack_sum m (fun x => F (true::x))
        unfold pack at p q
        rw [linear,← p,← q]; congr 2; funext x; split <;> simp
    | j+2 =>
      simp only [show (j+2)/2 = j/2+1 by omega]
      have eq (x : Word) :
          (pack F (false::false::x)*point (j+2) (false::false::x) +
           pack F (false::true::x)*point (j+2) (false::true::x)) +
          (pack F (true::false::x)*point (j+2) (true::false::x) +
           pack F (true::true::x)*point (j+2) (true::true::x)) =
          pack (fun z => F (false::z)) x * point j x +
          pack (fun z => F (true::z)) x * point j x := by
        simp [pack,singles,solid,point]
      simp only [eq,linear,ih _ j (by omega)]
      rfl

theorem lone_M (m : Nat) (F : Word → Int) (i : Nat) (l : i < 2*m) :
    M (2*m) (lone F) i = (if i%2=0 then 2 else -2) * E (m-1) F := by
  induction m generalizing F i with
  | zero => omega
  | succ m ih =>
    unfold M at *
    rw [pairs]
    match i with
    | 0 =>
      have eq (x : Word) :
          (lone F (false::false::x)*point 0 (false::false::x) +
           lone F (false::true::x)*point 0 (false::true::x)) +
          (lone F (true::false::x)*point 0 (true::false::x) +
           lone F (true::true::x)*point 0 (true::true::x)) =
          mode 1 (fun r z => if r=1 then F (true::z) - F (false::z) else 0) x + 2 * pack F x := by
        simp [lone,mode,char,singles,solid,point,s,pack]; split <;> split <;> grind
      simp only [eq,linear,mode_sum,scale,pack_sum,Int.zero_add]; rfl
    | 1 =>
      have eq (x : Word) :
          (lone F (false::false::x)*point 1 (false::false::x) +
           lone F (false::true::x)*point 1 (false::true::x)) +
          (lone F (true::false::x)*point 1 (true::false::x) +
           lone F (true::true::x)*point 1 (true::true::x)) =
          mode 1 (fun r z => if r=1 then F (true::z) - F (false::z) else 0) x + (-2) * pack F x := by
        simp [lone,mode,char,singles,solid,point,s,pack]; split <;> split <;> grind
      simp only [eq,linear,mode_sum,scale,pack_sum,Int.zero_add]; rfl
    | j+2 =>
      have eq (x : Word) :
          (lone F (false::false::x)*point (j+2) (false::false::x) +
           lone F (false::true::x)*point (j+2) (false::true::x)) +
          (lone F (true::false::x)*point (j+2) (true::false::x) +
           lone F (true::true::x)*point (j+2) (true::true::x)) =
          lone (fun z => F (false::z)) x * point j x +
          lone (fun z => F (true::z)) x * point j x := by
        simp [lone,mode,singles,solid,char,point,s]; grind
      simp only [eq,linear,ih _ j (by omega),show (j+2)%2=j%2 by omega]
      have h : (m-1).succ=m := by omega
      rw [Nat.add_sub_cancel,← Int.mul_add,← E,h]

end Color15
