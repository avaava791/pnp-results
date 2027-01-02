import Moment15
namespace Color15

theorem log_dbl (n : Nat) (l : 0 < n) : (2*n).log2 = n.log2+1 := by
  obtain ⟨a,b⟩ := (Nat.log2_eq_iff (by omega : n ≠ 0)).mp (rfl : n.log2 = n.log2)
  apply (Nat.log2_eq_iff (by omega : 2*n≠0)).mpr
  rw [Nat.pow_succ 2 (n.log2+1),Nat.pow_succ]
  rw [Nat.pow_succ] at b
  constructor <;> omega

theorem sp_odd (n : Nat) (l : n%2 ≠ 0) : special n = 0 := by
  unfold special
  split
  · rename_i h
    cases e : n.log2 with
    | zero => rw [e] at h; simp at h; omega
    | succ k => rw [e,Nat.pow_succ] at h; omega
  · rfl

theorem sp_double (m : Nat) (l : 2 ≤ m) : special (2*m) = special m := by
  unfold special
  rw [log_dbl m (by omega),Nat.pow_succ]
  split <;> split <;> omega

theorem helper_sum (n : Nat) : E n (help n) = 2*special n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n ≤ 2
    · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide +kernel
    by_cases par : n%2 ≠ 0
    · have h : help n = fun _ => 0 := by
        funext x; cases n with
        | zero => contradiction
        | succ n => rw [help,ite_eq_left par]
      rw [h,zero_E,sp_odd n par]; rfl
    let m := n/2
    have e : n=2*m := by unfold m; omega
    have ml : 2 ≤ m := by omega
    have h : help n = fun x => pack (help m) x +
        mode 1 (fun r z => if r=1 ∧ weight z=0 then point 0 z else 0) x +
        mode 2 ok x := by
      funext x
      cases n with
      | zero => omega
      | succ n => rw [help,ite_eq_right par,ite_eq_right (by omega)]
    rw [h,e,linear,linear,pack_sum,mode_sum m 0,mode_sum m 1,ih m (by omega),sp_double m ml]
    omega

theorem flat_sum (m : Nat) (b : Bool) : E (2*m) (flat b) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairs]
    have eq (x : Word) :
        (flat b (false::false::x) + flat b (false::true::x)) +
        (flat b (true::false::x) + flat b (true::true::x)) = flat b x := by
      cases b <;> simp [flat,singles,solid]
    simp only [eq,ih]

def dir (i : Nat) : Int := if i%2=0 then 1 else -1

theorem flat_M (m : Nat) (b : Bool) (i : Nat) (l : i < 2*m) :
    M (2*m) (flat b) i = dir i * s b := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    unfold M at *
    rw [pairs]
    match i with
    | 0 | 1 =>
      have u := flat_sum m b
      have z := scale (2*m) (flat b) (-1)
      unfold flat at u z
      cases b <;> simp [flat,solid,singles,point,dir,s] at u z ⊢ <;> omega
    | j+2 =>
      have h := ih j (by omega)
      have e : dir (j+2)=dir j := by unfold dir; rw [show (j+2)%2=j%2 by omega]
      rw [e,← h]
      cases b <;> simp [point,flat,solid,singles]

theorem paint_step (m i : Nat) (l : 3 ≤ m) (u : i < 2*m) :
    M (2*m) (paint (2*m)) i = M m (paint m) (i/2) := by
  have h : paint (2*m) = fun x =>
      pack (paint m) x + lone (help (m-1)) x + mode 2 options x + mode 3 ok x -
      2*special (m-1)*(flat true x - flat false x) := by
    generalize e : 2*m = n
    funext x
    cases n with
    | zero => omega
    | succ n =>
      rw [paint,ite_eq_right (by omega),ite_eq_right (by omega),show (n+1)/2=m by omega]
  have a := pack_M m (paint m) i u
  have b := lone_M m (help (m-1)) i u
  rw [helper_sum] at b
  have c := mode_M m 0 options i
  have d := mode_M m 1 ok i
  have p := flat_M m true i u
  have q := flat_M m false i u
  unfold M at *
  rw [h]
  simp only [Int.sub_mul,Int.add_mul]
  rw [minus_E,linear,linear,linear,a,b,c,d]
  simp only [Int.mul_assoc]
  rw [scale,scale]
  simp only [Int.sub_mul]
  rw [minus_E,p,q]
  unfold dir s
  split <;> simp <;> grind


def expected (n i : Nat) : Int := special n * (if i < n/4 then 6 else -2)

theorem paint_M (n i : Nat) (l : 3 ≤ n) (u : i < n) :
    M n (paint n) i = expected n i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases p : n%2 ≠ 0
    · have h : paint n = fun _ => 0 := by
        funext x; cases n with
        | zero => contradiction
        | succ n => rw [paint,ite_eq_left (by omega)]
      simp only [h,M,expected,sp_odd n p,Int.zero_mul,zero_E]
    by_cases low : n ≤ 4
    · have e : n=4 := by omega
      subst n
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
    let m := n/2
    have e : n=2*m := by unfold m; omega
    have less : i/2 < m := by omega
    rw [e,paint_step m i (by omega) (by omega),ih m (by omega) (i/2) (by omega) less]
    unfold expected
    rw [sp_double _ (by omega)]
    by_cases z : special m=0
    · rw [z]; simp
    · have h : m%4 = 0 := by
        unfold special at z
        split at z
        · rename_i a
          cases v : m.log2 with
          | zero => rw [v] at a; simp at a; omega
          | succ k =>
            cases k with
            | zero => rw [v] at a; omega
            | succ k => rw [v,Nat.pow_succ,Nat.pow_succ] at a; omega
        · contradiction
      split <;> split <;> first | rfl | omega

#print axioms helper_sum
#print axioms paint_step
#print axioms paint_M
end Color15
