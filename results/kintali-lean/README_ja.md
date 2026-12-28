# Kintali論文（NEXP ⊄ TC⁰ / NSUBEXP ⊄ NC¹）の部分的な Lean 化（v0.1.0、2026-12-28、未査読）

著者：avaava791。

Lean のコードは `lean/`（Lean v4.33 の lake パッケージ。`KBridge` と `Kintali` の2つのライブラリ）。英語版：[README.md](README.md)。Fortnow の Lean 化（GitHub fortnow/ai-papers@78c4185 の `nexp-nc1-lean`）に依存している。

## 1. 結論

- **補題2.1（短い exposing 写像）を証明した。** 主張は Fortnow の Lemma 4.2 の形（入力の長さが等しい N、γ-exposing、o(1) を「すべての ε」で書く形）で、`Kintali.short_lemma`。Kintali の Lemma 2.1 の字面（長さの異なる2入力、「積 xᵢyⱼ が γ−1 で good」、効く定数つき）とは、`exposing_of_good` と部分入力への制限（`Kintali.exposing_restrict`）を通して同じ内容になる。Fortnow が仮定のまま残していた `NC1.Bridge.ShortLemma` を `KBridge.shortLemma` として証明し、彼のファイルから補題5.1（`NC1.Level.SplitLemma`）も無条件に従う（`KBridge.splitLemma`）。
- **3.3節（命題7.1の帰納段）を証明した。** Fortnow が「材料は証明済み、ラベルの構成と組み立てが未完」としていた `NC1.Level.LevelStep` を `KBridge.Step.levelStep` として証明した。その結果、命題7.1（`NC1.Level.PropLevel`）と「補題A」（NC¹ の公式の通信プロトコルの補題、`NC1.Level.LemmaA`）が無条件に通る（`KBridge.Step.propLevel`, `KBridge.Step.lemmaA`）。どれも Fortnow 自身の定義した命題そのもので、言い換えではない。
- **6章の TC⁰ → 有界ファンインの変換を証明した。** 段落「Replacing majority and other unbounded gates」の部分。深さ d・ファンイン F 以下の AND/OR/多数決回路を、深さ d·(6⌈log F⌉ + 4⌈log(F+1)⌉ + 5) 以下のファンイン2の公式に変換する（`KBridge.TC0.toFormula`）。多数決ゲート（⌈k/2⌉ 個以上が1なら1、論文と同じ約束）は、3対2圧縮器の Wallace 木、桁上げ加算、⌈k/2⌉ との比較で作る（`majF`、`eval_majF`）。さらにこれを Fortnow の補題Aに通し、深さ H・ファンイン (n+1)^A 以下の TC⁰ 回路の通信量の評価を得た（`KBridge.TC0.tc0_hasCost`、論文にはない形の系）。
- 公理はすべて `[propext, Classical.choice, Quot.sound]`。`sorry`・`admit`・新しい公理・`native_decide` などは使っていない。
- **論文の誤りは見つかっていない。** 別に小さいパラメータでの総当たり（2〜6章、3.3節、補題5.1）も行い、違反は見つからなかった。3.2節の補間は「親のチーム」の族でとる必要があり、論文の書き方には補うべきところがある。
- **形式化していないもの**：
  - (a) 定理そのもの。Fortnow の `NC1.Bridge.contradiction` は NEXP ⊄ NC¹ を、古典的な部分（`encode`, `easy`, `machine`：非決定性時間の階層定理、easy witness、機械の構成）を仮定として導く。これらは形式化していない。Kintali の NSUBEXP ⊄ NC¹ の形、6章の #SAT アルゴリズム（定理6.1）と8章から NEXP ⊄ TC⁰ を導く部分も形式化していない。
  - (b) 拡大体 E への詰め込みを使う Kintali 版の補題3.1の組み立て。Fortnow は単一の体で書き直しており、`levelStep` もその形で証明した。詰め込みの代数（`lean/Kintali/Labels.lean`）とスロット単位の復元式（`lean/Kintali/Recover.lean`）は別に証明してあるが、`levelStep` では使っていない。組み立てには Fortnow の枠組み（座標ごとの射影で書かれている）をスロット単位で作り直す必要がある。
  - TC⁰ 回路は木（`TC` 型）で表した。回路を木に展開しても深さとファンインは変わらないが、その展開は形式化していない。
- 注意：Fortnow の形式化は「人のレビューなし」と彼のファイルに書かれている。本報告の Lean も AI（Claude）が書いたもので、人のレビューは受けていない。言えるのは「Fortnow の定義のもとで、Lean が通した」まで。

## 2. 主な定理（主張文はそのまま複写）

`lean/Kintali/Asymp.lean`：
```lean
theorem short_lemma : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    ∃ (γ : ℕ) (O : Type) (_ : Fintype O) (c : O → Fin N → Fin N → Bit),
      1 ≤ γ ∧ (γ : ℝ) ≤ (N : ℝ) ^ ε ∧ (Fintype.card O : ℝ) ≤ (N : ℝ) ^ (1 + ε) ∧
      Exposing (fun x y o => ∑ i, ∑ j, c o i j * x i * y j) γ
```

`lean/Kintali/Short.lean`（有限の形）：
```lean
theorem short_exposing (r : ℕ) (hb : 1 ≤ b) (hh₀ : 64 * (b + 1) ≤ h₀)
    (hr : Fintype.card σ ≤ 2 ^ r) :
    Exposing (Bmap (σ := σ) b h₀) (dlev b r b + 1)
```

`lean/Kintali/Labels.lean`（3.3節「Labels and child calls」「Splitting the second sum」）：
```lean
theorem member_card [Fintype E] (Z : Finset K) (F : C2 E v M) (A : C3 E d v M) (c : K) :
    (univ.filter fun b => Member Z F A c b).card ≤ Z.card * (v - 1)

theorem exists_viewer (e : Module.Basis (Fin r) K E) (hv : 2 ≤ v) (hM : 1 ≤ M)
    {ι : Type} (Ms : Finset ι) (j : ι → Fin r → α) (hj : ∀ S ∈ Ms, Function.Injective (j S))
    (disj : ∀ S ∈ Ms, ∀ S' ∈ Ms, ∀ ℓ ℓ', j S ℓ = j S' ℓ' → S = S')
    (s : α → C3 K d v M) (b : ι → E) (c : K) (Z : Finset K) (hZ : Z.Nonempty) :
    ∃ f : α → C2 K v M, ∀ S ∈ Ms,
      Member Z (pack2 e (j S) f) (pack3 e (j S) s) c (b S)

theorem projected_member (e : Fin r → E) (j : Fin r → α) (ζ ζ' : α → C3 K d v M)
    (f : α → C2 K v M) (Z : Finset K) (β : K) (hβ : β ∈ Z) (c : K) (b : E)
    (hf : ∀ ℓ k, ∑ l, f (j ℓ) k l * β ^ (l : ℕ) =
      ∑ i, ∑ l, ζ (j ℓ) i k l * c ^ (i : ℕ) * β ^ (l : ℕ))
    (hkey : evalY (pack3 e j ζ - pack3 e j ζ') b = 0)
    (hc : specL (pack3 e j ζ - pack3 e j ζ') (algebraMap K E c) (algebraMap K E β) ≠ 0) :
    Member Z (pack2 e j f) (pack3 e j ζ') c b
```
ほかに `pack3_ne`, `bad_beta_card`, `bad_c_card`, `exists_good_beta`, `projected_miss`。

`lean/Kintali/Recover.lean`（3.3節「Recovering the arguments」「Publishing the first sum」）：
```lean
theorem recover (G : (Finset α → Bit) → (α → Bit) → Bit)
    (h3 : ∀ z x σ, G (fun S => z S + σ * aP x S) x + G z x = σ * aP x univ)
    (lab : ρ → α → Lab) (hinj : Function.Injective lab) (a : ρ → Bit)
    (z : ρ → ρ → Finset α → Bit) (ζ : ρ) :
    a ζ = ∑ ζ', (G (z ζ ζ') (eqv lab ζ ζ') +
      G (fun S => z ζ ζ' S + a ζ' * aP (eqv lab ζ ζ') S) (eqv lab ζ ζ'))

theorem first_sum (Mt : Finset (Finset (Finset α))) (g : Finset (Finset α) → Bit)
    (lab : ρ → α → Lab) (φ : Finset α → ρ → B → Key) (σ : Finset α → B → ρ → Bit) (ζ : ρ) :
    ∑ ζ', Gform Mt g (zS φ σ ζ ζ') (eqv lab ζ ζ') =
      ∑ M ∈ Mt, g M * ∑ bt : M → B, Pub lab φ σ M bt (key lab φ M bt ζ)
```
ほかに `zprime_of_agree`, `zprime_of_differ`, `second_sum`。

気づいた点：(4) は (3) とラベルの一意性だけから、`z` の選び方によらず成り立つ。論文の `z_S` の選び方が効くのは第2和の分解（一致するスロットで `z'_S = 0`）だけ。

`lean/KBridge.lean` と `lean/KBridge/LevelStep.lean`（Fortnow のプロジェクト上）：
```lean
theorem shortLemma : NC1.Bridge.ShortLemma
theorem splitLemma : NC1.Level.SplitLemma
theorem levelStep : LevelStep          -- NC1.Level.LevelStep
theorem propLevel : PropLevel          -- NC1.Level.PropLevel
theorem lemmaA : LemmaA                -- NC1.Level.LemmaA
```
`levelStep` の組み立てに使った新しい部品：`StepLabels.lean`（具体的なラベル、チーム U_b(S,s)、その非空性と取りこぼし数、積を見る人）、`StepSecond.lean`（β の選び方、射影チーム V_l(β,s̄)、取りこぼし数）、`StepKey.lean`（第1和の鍵を、マッチングによらない小さい型に入れる。放送量の評価に必要）、`StepMisc.lean`（余分な人を捨てる、制限の数え上げ）。

`lean/KBridge/TC0.lean`, `lean/KBridge/TC0Cost.lean`：
```lean
theorem eval_majF (x : Cube n) (k : ℕ) (f : Fin k → Formula n) :
    (majF k f).eval x = decide ((k + 1) / 2 ≤ (univ.filter fun i => (f i).eval x = true).card)

theorem toFormula (F : ℕ) : ∀ t : TC n, t.fanin ≤ F →
    ∃ φ : Formula n, (∀ x, φ.eval x = t.eval x) ∧ φ.depth ≤ t.depth * cost F

theorem tc0_hasCost (H A : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ I : Blocks n (2 ^ (Nat.log 2 n / 32)),
    ∀ t : TC n, t.depth ≤ H → t.fanin ≤ (n + 1) ^ A → HasCost I t.eval (Nat.sqrt n)
```
`Formula`, `Cube`, `Blocks`, `HasCost` は Fortnow の定義。`TC.depth` は否定も1段と数え、ファンイン0のゲートも許す（定理はすべての H について述べるので影響しない）。

## 3. ビルドの手順と出力

必要なもの：elan（Lean のツールチェーン管理）。`lean/lean-toolchain` が Lean v4.33.0 を指定し、依存（Fortnow のリポジトリ、Mathlib v4.33.0 ほか）は `lean/lake-manifest.json` の版で取得される。
```
cd lean
lake exe cache get      # Mathlib のビルド済みファイル（なければソースからビルド）
lake build
Build completed successfully (2654 jobs).
lake env lean scripts/Axioms.lean          # KBridge の定理
lake env lean scripts/AxiomsKintali.lean   # Kintali の定理
grep -rnE "\bsorry\b|\badmit\b|^axiom|native_decide|implemented_by|@\[extern" Kintali KBridge *.lean
（該当なし）
```
`lean/Kintali/` は `lean/lakefile.toml` の `KintaliB` として Fortnow の定義（`NC1Referee4` の `Det`, `mono`, `Poly`, `Vis`, `Low`, `Exposing`, `Good` など）を読み込んでビルドされる。

`lean41-smallcases/Lemma41.lean` は Mathlib なしの単独ファイル（Lean v4.37.1、`lean-toolchain` あり）。

## 4. `#print axioms`

```
'Kintali.short_exposing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.exposing_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.short_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.member_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.exists_viewer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.pack3_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.bad_beta_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.bad_c_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.projected_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.exists_good_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Labels.projected_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Recover.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Recover.first_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kintali.Recover.second_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.shortLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.splitLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.Step.levelStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.Step.propLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.Step.lemmaA' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.TC0.eval_majF' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.TC0.toFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
'KBridge.TC0.tc0_hasCost' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. 先行研究との比較

- Fortnow（GitHub fortnow/ai-papers、`nexp-nc1-lean`、約1.4万行、Lean v4.33）：Kintali に沿った NEXP ⊄ NC¹ の直接証明の Lean 化。補題2.2・4.1・5.1は証明済み、2.3と3.2節は補題2.1（`Bridge.ShortLemma`）を仮定して証明、3.3節（`Level.LevelStep`）は部品だけ証明済みで本体は未証明だった。部品は係数を K に置いた簡略版で、Kintali の拡大体 E への詰め込みは扱っていない。本報告はこの2つの空き（`ShortLemma` と `LevelStep`）を埋めた。Fortnow のコードは写さず、パッケージとして依存している。
- @lechmazur による Lean 化の言及があるが、リポジトリは非公開で、誤りの報告は見当たらない（https://github.com/jaredec/todayinai/issues/372 、2026-12-27 確認）。
- Web 検索「Kintali NEXP TC0 NC1 error」「Kintali NEXP lean」：誤りの指摘・他の Lean 化は見つからず（2026-12-27）。

## 6. まとめ

Fortnow の枠組みで、NEXP ⊄ NC¹ の新しい中身（補題2.1から補題Aまで）と、TC⁰ を NC¹ に落とす変換が機械検証された。残りは古典的な部分の形式化と、Kintali 版の詰め込みラベルでの組み立て。

## 7. 閉じた道

なし。

## 8. 使ったモデル

Claude Opus 5.5。査読は別の Claude セッションが1回行った。
