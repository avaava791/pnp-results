# XOR 冪のパリティ証明書における奇数閾値（日本語概要）

**avaava791 · v0.1.1 · 2026年12月26日 · 査読前**  
[原稿（PDF、英語）](paper/odd-thresholds.pdf) · [英語版 README](README.md) · [検証の手引き（英語）](VERIFICATION.md) · [引用](CITATION.cff)

## 要旨

$d$ ビットのブール関数 $f$ の互いに素な $j$ 個のコピーの XOR を考える。$a_f(j)$・$C_f(j)$ を、この XOR がアフィン（定数）になる $(\mathbb F_2^d)^j$ のアフィン部分空間の最小余次元とする。パリティ方程式はどのコピーをまたいでもよい。$\alpha_f=a_f(2)$ とおくと、$R\in\{a,C\}$ について常に $2R_f(j)\ge j\alpha_f$ で、$a_f(2i)=i\alpha_f$ が成り立つ。等号が成り立つ最小の**奇数** $j$ を $L_R(f)$、$d$ ビットの関数にわたる有限な $L_R(f)$ の最大値を $M_R(d)$ とする。先行の成果 [xor-parity-certificates](../xor-parity-certificates/) では $\log_2 M_R(d)$ が線形に増えるかどうかが未解決だった。本成果はその位数を決める（定理A）。

$$
\frac{d^2}{36}-O(d\log d)\ \le\ \log_2 M_R(d)\ <\ \left\lfloor\frac{(d+1)^2}{8}\right\rfloor+3
$$

よって両方の規約で $M_R(d)=2^{\Theta(d^2)}$。$f$ が回路で与えられるとき、$L_R(f)<\infty$ の判定は PSPACE 完全である。$L_R(f)\le K$ の判定は約束 $L_a=L_C<\infty$ の下でも PSPACE 困難で、同じ約束の下で $L_R$ を倍率 $2^{n^\varepsilon}$ 以内で多項式時間に近似できれば P = PSPACE となる（定理B）。

## 主張とその状態

| 主張 | 状態 |
|---|---|
| 下界 $2R_f(j)\ge j\alpha_f$ と、射影次元の総和が最小の証人での分解不能な剰余の対（補題2.1・2.2） | 先行の成果からの再掲（証明も収録）。上界の一部として Lean で検証 |
| **上界** $\log_2 M_R(d)<\lfloor(d+1)^2/8\rfloor+3$（命題2.5） | 紙の上の証明。**仮定なしで Lean で検証**（自前の有限ビットのモデル、`Slice.Cost.maximum_upper`） |
| 一つの奇数 $8\cdot2^{\lfloor(d+1)^2/8\rfloor}-1$ での等号と有限性の同値、階数による判定基準 | 紙の上の証明。Lean で検証（`Slice.WidthTest.finite_iff`、`Slice.Extremal.finite_iff`）。`Extremal.finite_iff` の行列は `Classical.choice` で選んだ目録（`Slice.Bounds.Local` を満たす任意のもの）から作る。同値性はどの目録についても証明されている（`Slice.Bounds.finite`）ので、§5.1 の行列にも当てはまる |
| 矩形補題と桁上げのタグ | 紙の上の証明。単独の補題として Lean で検証（`Slice.Rectangle.maximal_rectangle`、`Slice.Carry.edge_iff`）。ブール関数の構成との対応は紙の上 |
| **下界** $\log_2 M_R(d)\ge d^2/36-O(d\log d)$（多項式サイズの非一様回路、$L_a=L_C$） | 紙の上の証明（§§3–4）。Lean では**条件付きのみ**：`Slice.Cost.growth` は `CounterFamily.Geometry` を、`Slice.FailureRows.growth` は `Construction` を仮定する。どちらも §4 の幾何の核心を述べたもので、表の存在（補題4.1）は Lean にしていない |
| 有限性判定の PSPACE 所属 | 紙の上の証明（§5）。階数の判定基準は Lean で検証、多項式空間のアルゴリズムは未形式化 |
| **PSPACE 困難性**、閾値判定の困難性、$2^{n^\varepsilon}$ の近似困難性 | 紙の上の証明（§§6–7）。Lean では**条件付きのみ**：`Slice.Packed.transfer` などは `Packed.Inner`（受理される種の表が局所テストを満たし、全ての種で共通のラベル付けを持ち、良い種が存在すること）を仮定する。種をまたいだラベルの分離（補題6.1）、一様な回路、計算量クラスの結論は紙の上 |
| 遷移グラフでの初到達時刻の式 $L=2\max(N,1)+1$ | 紙の上の証明。Lean で検証（`Slice.Distance.exact_minimum`、`Slice.MachineColour.odd_iff`） |
| ベント関数では $L_C\in\{1,\infty\}$ | 紙の上の証明（Leander の学位論文の系4.13を引用） |
| 4ビットの全関数の1コピーの費用、3,413個の小さい遷移での最小辺列 | 計算機で確かめた有限の場合 |
| 偶数での対角構成、パリティ複雑性の尺度、簡潔グラフの枠組み、成分を計算できる行列の階数 | 引用した既知の結果・標準的な技法 |
| $\log_2 M_R(d)/d^2$ の主係数、閾値判定問題の所属、表の決定的な選び方 | 未解決 |

## 示していないこと

- **仮定なしで Lean にした主な限界は上界だけ。** 定理Aの下界と定理Bの困難性は、仮定（`Geometry`・`Construction`、`Packed.Inner`・`Design`）からの含意としてだけ形式化した。これらの仮定は §4・§6 の幾何の核心を含み、具体的な関数や回路がそれを満たすことは Lean で示していない。仮定は定理の引数であって公理ではないので、`#print axioms` の出力には現れない。
- **入力の形式。** PSPACE に関する結果は、$f$ が回路で与えられる場合の主張。長さ $T=2^d$ の真理値表で与えると、有限性は時間 $2^{O((d+1)^2)}=T^{O(\log T)}$ で判定できる（§5.1）。真理値表版は準多項式時間で解けるので、PSPACE 困難とは考えにくい。
- **P 対 PSPACE。** 関係は実質ない。新しい PSPACE 完全問題が一つ増えただけで、任意の PSPACE 完全問題と同じく、その超多項式時間の下界は P ≠ PSPACE と同値であり、そのような下界は示していない。P 対 NP・P 対 PSPACE の解決や独立性は主張しない。
- **既知の部分。** 偶数での等号（$a_f(2m)=m\alpha_f$）の基になる対角構成は O'Donnell–Sun–Tan–Wright–Zhao の §6 にある（等式そのものには二つの旗の下界と最適な対の反復も使う）。困難性の骨格（簡潔に記述された構成グラフ）と所属の骨格（多項式空間で成分を計算できる指数サイズの行列の階数、Mulmuley・Berkowitz の方法）は標準的な技法。提案する新しい部分は、一つのブール関数の最適な制限への符号化、アフィン切断による数え上げ、行列の閉路による下界。
- **明示性。** 下界の関数は存在証明で得たもので、1,024ビットの例も含めて真理値表や係数は与えていない。
- 対象は奇数での**ちょうどの**等号。1コピーあたりの費用は誤差 $O(d/j)$ で必ず $\alpha_f/2$ に近づく。

## 先行研究と新規性の確認

2026年12月26日（UTC 03:00〜03:10 ごろ）、arXiv（alphaXiv の全文検索）、Web、GitHub のコードと issue の検索、X と Google Scholar（サイトを絞った Web 検索）で、“parity kill number”、“first odd equality”、“odd threshold”（XOR・parity と組み合わせ）、“XOR powers” と “parity certificate”、XOR とアフィン制限、“parity decision trees” と “direct sum”、PSPACE 完全とアフィン制限・正規性・回路、などを調べた。主定理のどちらかを述べた先行は見つからなかった。X と Google Scholar の網羅性は限られ、この検索は先取権を保証しない。詳しくは英語版の該当節。

## AI の利用

研究の方向と公開は著者が決めた。構成と証明、原稿、反例探し、Lean の形式化には OpenAI の ChatGPT と Codex を大きく使った。Anthropic の Claude が論証の査読と、この公開版の準備（原稿の小さな修正を含む）を行った。人間の独立な査読は受けていない。

## v0.1.1 での変更

v0.1.0 に対する独立の AI の点検（2026年12月26日）の指摘による変更。原稿（PDF と TeX。版の表示は 0.1.0 のまま）と Lean のプロジェクトは変えていない。

- VERIFICATION.md §1：存在しない定数名 `Slice.dimS` を、正しい `Slice.Block.dimS` に直した。
- 主張の表と VERIFICATION.md §2：`Slice.Extremal.finite_iff` の行列は `Classical.choice` で選んだ目録（`Slice.Bounds.Local` を満たす任意のもの）から作ること、同値性はどの目録についても証明されている（`Slice.Bounds.finite`）ので §5.1 の行列にも当てはまることを書き添えた。

## 引用

[CITATION.cff](CITATION.cff) を参照。ライセンスはコードが Apache-2.0、文章とログが CC BY 4.0。
