/-
  Kintali "NEXP ⊄ TC0_nu" 補題4.1（素なマッチングの恒等式）の検証。
  恒等式 (3) は、σ と α を展開すると次の組合せ条件と同値になる:
    D-マッチング上の F2 係数 g について
      (a) Σ_M g_M = 1
      (b) 1 ≤ |Q| ≤ D-1 の部分マッチング Q それぞれで Σ_{M ⊇ Q} g_M = 0
  （G((z_S+σα_S)_S,α)+G(z,α) を展開すると、各単項式 σ·α_{[κ]\∪Q}·∏_{S∈Q} z_S の
    係数がちょうど Σ_{M⊋Q} g_M になるため。）
  ここでは小さい (r,D) について、明示的な g を与えて (a)(b) をカーネルの `decide` で確かめる。
  スロット（[κ] の r 元部分集合）はビットマスクで表す。Mathlib 不使用・標準公理のみ。
-/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n == 0 then 0 else n % 2 + popcount fuel (n / 2)

def slotsOf (κ r : Nat) : List Nat :=
  (List.range (2 ^ κ)).filter (fun s => popcount (κ + 1) s == r)

/-- 昇順に並んだ、互いに素な k 個のスロットの列（= 大きさ k のマッチング）。 -/
def matchingsAux : List Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | [], _+1, _ => []
  | s :: rest, k+1, used =>
      (if s &&& used == 0 then (matchingsAux rest k (used ||| s)).map (s :: ·) else [])
        ++ matchingsAux rest (k+1) used

def matchings (κ r k : Nat) : List (List Nat) := matchingsAux (slotsOf κ r) k 0

def containsAll (M Q : List Nat) : Bool := Q.all (fun s => M.contains s)

/-- 補題4.1の組合せ条件。G は g_M = 1 となる D-マッチングの一覧。 -/
def lemma41Check (r D : Nat) (G : List (List Nat)) : Bool :=
  let κ := r * D + D - 1
  let all := matchings κ r D
  G.all (fun M => all.contains M) &&
  (List.range D).all (fun k =>
    (matchings κ r k).all (fun Q =>
      (G.countP (fun M => containsAll M Q)) % 2 == (if k == 0 then 1 else 0)))

theorem lemma41_r1_D2 : lemma41Check 1 2 [[1,2],[1,4],[2,4]] = true := by decide

theorem lemma41_r2_D2 : lemma41Check 2 2 [[6,9],[6,17],[9,20],[10,17],[10,20]] = true := by decide

theorem lemma41_r3_D2 : lemma41Check 3 2 [[28,35],[28,67],[35,88],[38,81],[38,88],[44,67],[44,81]] = true := by decide

theorem lemma41_r1_D4 : lemma41Check 1 4 [[1,2,4,8],[1,2,4,16],[1,2,4,32],[1,2,4,64],[1,2,8,16],[1,2,8,32],[1,2,8,64],[1,2,16,32],[1,2,16,64],[1,2,32,64],[1,4,8,16],[1,4,8,32],[1,4,8,64],[1,4,16,32],[1,4,16,64],[1,4,32,64],[1,8,16,32],[1,8,16,64],[1,8,32,64],[1,16,32,64],[2,4,8,16],[2,4,8,32],[2,4,8,64],[2,4,16,32],[2,4,16,64],[2,4,32,64],[2,8,16,32],[2,8,16,64],[2,8,32,64],[2,16,32,64],[4,8,16,32],[4,8,16,64],[4,8,32,64],[4,16,32,64],[8,16,32,64]] = true := by decide
