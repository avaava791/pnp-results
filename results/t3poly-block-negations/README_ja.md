# 互いに素なブロックの単調な合成を少ない NOT で計算する（Lean で検証）

**avaava791 · v0.1.1 · 2026年12月26日 · 査読なし**  
[英語版 README](README.md) · [構成と証明（英語）](PROOF.md) · [Lean のプロジェクト](lean/) · [引用](CITATION.cff)

## 要旨

N 入力の単調関数 `f(x) = Φ(h_1(x|_{Z_1}), …, h_K(x|_{Z_K}))` を考える。ブロック `Z_v` は**互いに素**で、それぞれ高々 m 変数。各 `h_v` は単調で、大きさ `N^a` の（一般の）回路を持ち、`Φ` は大きさ `N^a` の単調回路で与えられる。このとき、十分大きい N で、f は大きさ `N^(a+3)`（`m ≤ ⌊log N⌋^k` のとき）または `N^(a+5)`（任意の `m ≥ 2`）、NOT が高々 `log N − log log N + log log m + 3` 個の回路で計算できる。これを CSLib Frontier の回路の定義の上で Lean 4 により証明した。構成は、各ブロックの重みの範囲を幅およそ `log N / log m` の帯に分け、帯の閾値を1つの反転器でまとめて否定するもの。Kardeş の「P/poly の単調関数は各定数 c について `⌈log N⌉ − c` 個の NOT で足りる」の証明の初等的な精密化である。

## 主張とその状態

| 主張 | 状態 | 場所 |
|---|---|---|
| `M4bT3poly.t3poly_polylog`（`2 ≤ m ≤ ⌊log₂ N⌋^k`、`A ≥ a+3` で大きさ `≤ N^A`、NOT `≤ log₂N − log₂log₂N + log₂log₂m + 3`、十分大きい N） | **Lean で検証** | `lean/M4bT3poly/Main.lean`、主張文は `lean/Statement.lean` |
| `M4bT3poly.t3poly_general`（任意の `m ≥ 2`、`A ≥ a+5`、同じ NOT の上界） | **Lean で検証** | 同上 |
| `M4bT3poly.core`（任意の帯の幅 `D ≥ 1` で NOT `≤ Nat.clog 2 (N / D + 1)`、大きさは明示した多項式。漸近ではない） | **Lean で検証** | `lean/M4bT3poly/Construction.lean` |
| `M4bT3poly.not_bound`（`D = Nat.log (m+1) N + 1` で `Nat.clog 2 (N / D + 1)` が上の右辺以下。全ての `N, m ≥ 2`） | **Lean で検証** | `lean/M4bT3poly/NotBound.lean` |
| 漸近形（m が定数なら `log N − log log N + O(1)`、m が polylog なら `log N − log log N + O(log log log N)` など） | Lean の主張からの紙の上の読み替え（Lean の主張ではない） | `PROOF.md` §6 |
| Kardeş の再帰多数決の族への適用（多項式サイズ・NOT `log n − log log n + O(log log log n)` 個） | 紙の上の系（当てはめは形式化していない） | `PROOF.md` §6 |
| 多項式サイズで `log N − log log N − O(1)` 個の NOT が必要という下界（半クリークなど） | **引用した既知の結果**（CSLib Frontier）。この成果ではない | 英語版の Prior work |
| ブロックが重なる場合 | ここでは扱わない（台が重なる局所族は別の紙の上のノート） | [`local-families-negations`](../local-families-negations/) |
| P/poly の全ての単調関数で Fischer の上界から `ω(1)`（または `Ω(log log N)`）個を節約できるか | **未解決** | — |

## 主張しないこと

- 下界は示していない。示したのは、制限された単調関数のクラス（互いに素なブロックの単調な合成）の上界だけである。
- Lean の定理は定数 3 を明示した上界で、指数 `a`・`A`・`k` は自然数。`a, A, k` だけで決まる閾値より大きい N で成り立つ。`O(·)` の形は Lean の主張ではない。
- m がおよそ `N^(1/8)` より大きいと、`t3poly_general` の上界は Fischer の `⌈log(N+1)⌉` より弱い（正しいことは変わらない）。境目 `N^(1/8)` は実数の対数で比べた目安で、丸めの項 `⌈log₂(N+1)⌉ − log₂N` を無視している（[PROOF.md §6](PROOF.md)）。
- P 対 NP など、計算量クラスの分離は何も解決しない。NP の自然な関数が多くの NOT を要することも示さない。

## 定義

主張文の定義はすべて CSLib Frontier `56275dc9`（CSLib `b4c4db6e`、Mathlib `3b556f81` を固定）のもので、このプロジェクトでは主張文に現れる定義をしていない。`Circuit.size` は定数・NOT・使われないゲートを含む全ゲート数、NOT の数は `Program.cost Boolean.notCost`（全ての NOT を数える）、外側は `Monotone.signature`（定数・2入力 AND・2入力 OR）の回路。主張文の全文は英語版と `lean/Statement.lean` にある（証明を書く前に文面を固定した）。

## 先行研究

- 最も近いのは Kardeş（arXiv:2612.00464、定理 1.3 ＝定理 5.2、補題 5.1）。重みの範囲を定数幅の帯に分け、帯の閾値だけを反転器で否定する。この成果は同じ骨組みを各ブロックの中で使う。初等的な精密化で、専門家には既知の可能性がある。同論文にはブロック型・局所的な関数の節はなく、同じ記述は見つからなかった。
- 反転器：Markov（1958）、Fischer（1975）、Beals–Nishino–Tanaka（1998）。
- 下界（この成果ではない）：CSLib Frontier の `Cslib.Circuits.Boolean.Signed.halfClique_negations`（半クリーク、`⌊log N⌋ − ⌊log⌊log N⌋⌋ − D_A`）、Kardeş の `log n − (4+ε) log log n`、Cruz の完全マッチングの OR。
- 方法の限界：Thompson の命題3（互いに素な難しいコピーによる論法は `log N − log log N − O(1)` 程度まで）。この成果はその裏側（そうした型の関数は実際にその程度の NOT で計算できる）を補う。
- 2026年12月26日 02:55〜03:10 UTC に GitHub（CSLib Frontier の PR・履歴、リポジトリ・コード検索）、alphaXiv、Web（x.com を含む）で検索した。語の一覧は英語版にある。Jukna のオンライン補遺（web.vu.lt）はこの環境から開けず、Google Scholar も使えなかった。この検索は優先権を確定しない。

## AI の利用

研究の方向と公開は著者が決めた。構成、主張文の案、Lean の形式化、この文章は Anthropic の Claude が作った。OpenAI のモデルによる独立の反証の点検（主張と構成・CSLib Frontier の定義の照合、再ビルド、公理の再監査）で反例と定義のずれは見つからず、表記の訂正（`N/D` の床、NOT の上界が「高々」であること、`D = 1` の正確な条件）は `PROOF.md` に反映した。人による査読はない。

## v0.1.1 での変更

v0.1.0 に対する独立の AI の点検（2026年12月26日）の指摘による変更。Lean のファイルは変えていない。

- PROOF.md §6 と「主張しないこと」（2言語）：Fischer の上界との比較で、境目 `m ≈ N^(1/8)` は丸めの項 `⌈log₂(N+1)⌉ − log₂N` を無視した、実数の対数で比べた目安であることを書き足した。

## 引用

`CITATION.cff` を参照。ライセンスはコードが Apache-2.0、文章とログが CC BY 4.0。
