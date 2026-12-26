# PA＋真の Π₁ 文での P ≠ NP の可証性に関する Ben-David–Halevi の特徴づけの Lean による形式化

**avaava791 · v0.1.1 · 2026年12月26日 · 査読なし**  
[English README](README.md) · [短報（PDF）](paper/bdh_lean.pdf) · [LaTeX ソース](paper/bdh_lean.tex) · [Lean プロジェクト](lean/) · [引用](CITATION.cff)

## 概要

Ben-David と Halevi（Technion TR 714）は、PA に標準自然数で真な Π₁ 文を全て加えた理論 T が P ≠ NP を証明できるのは、多項式時間機械が SAT で誤る速さが PA 可証全域関数（同じことだが、ε₀ 未満の α についての速増加（Wainer）階層の F_α）で抑えられるときに限ることを示した（定理4）。本成果は、この特徴づけを Foundation ライブラリの一階の PA の上で Lean 4 により検証したもの。我々の分け方で (a)〜(d) の全部を、Wainer 形 (d) の両方向も含めて、Wainer の必要十分条件に外部の全域性・支配の仮定（公理）を足さずに証明した。元の定理どおり、(a) は A が真であることを、一般形は誤り関係が原始再帰的であることを仮定する。任意の原始再帰的な誤り関係について示し、1テープの Turing 機械（時計 |N|^k + k）による SAT と、CSLib の決定性多テープ Turing 機械で SAT を多項式時間・多項式空間で判定することの2通りに適用した。監査した定理は 250 個で、`#print axioms` の出力は `propext`・`Classical.choice`・`Quot.sound` の範囲だけ。

[先行研究](#先行研究)の節に書いた範囲で調べた限り、一階の PA の上での初の機械検証である。Ben-David–Halevi にならった抽象的な推論の段（一階の PA と Wainer 階層は扱わない）は、[CSLib Frontier](https://github.com/cslib-community/cslib-frontier) の `BenDavidHaleviBridge`（2026年12月9日に追加）にある。

**既知の定理の機械検証であり、P 対 NP を解決するものではない。P 対 NP がどの理論から独立である・ないとも主張しない。**

## 主張とその状態

| 主張 | 状態 | 場所 |
|---|---|---|
| 任意の原始再帰的な誤り関係についての (a)〜(c) | Lean で検証 | `lean/BDHTheorem4.lean` |
| 1テープ版 SAT（`ErrSAT2`）の (a)〜(c)、(b) の PA 可証全域関数の形と入力の長さの形 | Lean で検証 | `lean/BDHMain.lean` |
| 有限リストの定義と無限理論 T（`PAall`）での可証性の同値（`infinite_iff`） | Lean で検証 | `lean/InfinitePA.lean` |
| 1テープ版の (d) の両方向（`bdh_d_iff`・`epsilon_iff`・`epsilon_decision_iff`） | Lean で検証、仮定なし | `lean/BDHOrdinal.lean` |
| 各 `ONote.fastGrowing o` の全域性を PA が証明する（`pa_total`） | Lean で検証（AlphaCentauri から移植） | `lean/ReverseTotal.lean`、`lean/PORT.md` |
| CSLib の上の多テープ版（`multi_meaning`・`positive_multi`・`negative_multi`・`decided_multi`・`independent_multi`） | Lean で検証、仮定なし | `lean/MultiLight.lean`・`lean/MultiFull.lean` |
| 旧い入力の符号 `cnfOfNat` には対数個の節しか入らない（`cnfOfNat_length_le`） | Lean で検証。そのせいで「SAT ∈ P」が自明に真になる点は紙の上の議論 | `lean/BDHEncoding.lean` |
| 1テープ・時計 \|N\|^k + k の P と標準の P の同値、`cnf2` の多項式時間計算可能性、Cook–Levin | 形式化していない（標準的な議論） | — |
| 右辺（誤りの上界）の成否、P ≠ NP、独立性 | 主張しない・未解決 | — |

## 主張しないこと

- P 対 NP を解決しない。P 対 NP が T や PA から独立である・T や PA で決まる、のどちらも示さない。`independent_multi` は、T からの独立が何を意味するかの特徴づけにすぎない。
- (b)・(d) の右辺（SAT の機械の誤りの上界）は、証明も反証もしていない。
- 理論は PA 単独ではなく、真の Π₁ 文を全て加えたもの。
- 使った上流の定理（Wainer の分類、Parsons の定理）の優先権は主張しない。

## 先行研究

- **CSLib Frontier** の `BenDavidHaleviBridge`（2026年12月9日に追加）は、Ben-David–Halevi にならった抽象的な推論の段（推論の体系の抽象的なインターフェースと、その真の Π₁ による拡張、SAT ∉ P と「SAT ∈ P」の文が導けないことの同値など）を形式化している。その文書のとおり、一階の PA への具体化はしておらず、速増加階層も扱っていない。(a)・`positive_multi` は同じ考え方。(b)・(d)・`negative_multi`・`independent_multi` に当たるものは見つからなかった。
- **Wainer の分類**は、goodstein-independence（ここで使う上界）、T. Morris のフォーク（`wainer_classification`、両半分）、AlphaCentauri（各段の全域性、Buchholz–Wainer の上界）に先行の形式化がある。AlphaCentauri には別の目的で PA＋真の Π₁ 文（`paTruePi1`）の定義もある。いずれも SAT や Ben-David–Halevi には触れない。
- 2026年12月26日に、GitHub（コード・リポジトリ・プルリクエストの検索）、関係するライブラリのソース、arXiv（alphaXiv 経由）、Web 検索（Lean Zulip のアーカイブを含む）で調べた。X の投稿は直接確かめられなかった。Lean のパッケージ索引にある2つのリポジトリ（`Mintpath/p_ne_np`・`khanukov/pnp3`）は開けなかった（索引の説明は P ≠ NP そのものについてで、Ben-David–Halevi ではない）。検索語の一覧は [README.md](README.md) にある。
- 調べた範囲では、BDH 定理4 の一階の PA の上での初の機械検証である。(b)〜(d) の機械検証は、どの枠組みでも見つからなかった。(a)・`positive_multi` は CSLib Frontier に抽象的な形で同じ考え方がある。これは上の検索の範囲に限った判断で、優先権を確定するものではない。

## Lean

- ツールチェーンは Lean 4.34.0（`lean/lean-toolchain`）。依存の版は `lean/lake-manifest.json` に固定。複写した上流のファイルとライセンスは `lean/README.md`。
- ビルド：`cd lean && lake exe cache get && lake build`
- 公理：`for f in Axioms*.lean; do lake env lean "$f"; done`、出力は `lean/axioms.log`。

## AI の利用

研究の方向と公開の判断は著者が行った。Lean のコード、検査、文書は AI（Anthropic の Claude、多テープ版と順序数の方向の一部は OpenAI のモデル）で作った。定義の退化の点検は、コードを書いていない AI の読み手が行った。人間の専門家による点検は受けていない。

## v0.1.1 での変更

v0.1.0 に対する独立の AI の点検（2026年12月26日）の指摘による変更。Lean のファイルは変えていない。

- 概要（2言語）と短報：「主張に仮定を置かず」を、「Wainer の必要十分条件に外部の全域性・支配の仮定（公理）を足していない」という正確な言い方に改めた。元の書き方では、(a) が A が真であることを、一般形が誤り関係の原始再帰性を仮定することが隠れていた。
- 日本語版の主張の表：`|N|^k + k` の縦線を英語版と同じくエスケープし、表の区切りと解釈されないようにした。

## 引用

[CITATION.cff](CITATION.cff) を参照。
