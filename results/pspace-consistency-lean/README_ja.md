# 意味論的な回路検査の文から BPP を導く判定条件の Lean による検証（定理 A\*（PV₁ 版）の紙の上の証明つき）

**avaava791 · v0.1.1 · 2026年12月26日 · 査読なし**  
[原稿（英語）](MANUSCRIPT.md) · [English README](README.md) · [Lean](lean/) · [引用](CITATION.cff)

英語版の README.md が正本です。この文書はその要約で、内容は英語版と同じです。

## 要旨

定理 A\*（PV₁ 版）は、次の主張です。Cook の理論 PV₁ が「PSPACE ⊆ P/poly」の局所検査による定式化 $\mathrm{ID}^c$ を証明するなら、$\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$ である。

この公開に含まれるものは二つです。

- 定理 A\*（PV₁ 版）の紙の上の証明（原稿 §2〜4）。
- その BPP の半分の**変形**を Lean 4 で形式化したもの。

Lean の定理 `PspaceBridge.Stage3.pspace_bridge_final` は cslib-frontier の上に作りました。この定理によれば、PSPACE 困難な QBF の値の言語には多項式時間のインスタンス検査器があり、すべての $A\in\mathrm{PSPACE}$ とすべての $c$ について次が成り立ちます。

- 検査器を使った文 $\forall x\,\exists C\,\forall z\,\varphi_c$ は、「$A$ とその補集合に大きさ $n^c+c$ 以下の回路の符号がある」ことを表す（両向きを証明済み。回路の向きはその言語についての回路を仮定する）。
- この文が `pvTrue` の意味論的帰結なら、$A\in\mathrm{BPP}$ である。

`pvTrue` は、すべての多項式時間関数を記号に持つ言語で、真な全称文をすべて集めた理論です。この言語で書いた真な全称理論（たとえば PV₁ を標準的に解釈したもの）はすべて `pvTrue` に含まれます。ただし、PV₁ そのものは形式化していません。

証明では、cslib-frontier にある KPT の Lean の証明から多項式時間の「生徒」を取り出し、乱択の検査器と対戦させます。Lean の主張が依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけです。

## 主張と状態

| 主張 | 状態 |
|---|---|
| `pspace_bridge_final`（検査器の完全性と健全性を定理文に含む。(1) 文が真なら回路がある、(2) `anchoredLanguage` に小さい回路があれば（たとえば `PPoly` なら）文が真、(3) `pvTrue` ⊨ 文 なら $A\in\mathrm{BPP}$） | **Lean で検証**（標準の3公理のみ、cslib-frontier `2d2ad40`） |
| 任意の健全な検査器についての一般形 `bpp_of_pv_proves_circuits_of_checker` | **Lean で検証** |
| `pvTrue` についての KPT（多項式時間の生徒）。真な全称理論は `pvTrue` に含まれる | **Lean で検証**（KPT 自体は cslib-frontier の定理） |
| 定理 A\*（PV₁）：$\mathrm{PV}_1\vdash\mathrm{ID}^c$ ⇒ $\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$（教師模倣補題と鎖の議論による） | **紙の上の証明のみ**（AI による点検だけで、人の査読はない）。形式化していない |
| $\mathrm{ID}^c$ の剛性と、$\mathbb N$ での「$\exists c\,\mathrm{ID}^c$ ⇔ PSPACE ⊆ P/poly」 | **紙の上の証明のみ**（概略。ビット単位の符号は載せていない） |
| 系 1′（PV₁）：$\mathrm{PSPACE}\not\subseteq\mathrm{BPP}\cap\mathrm{BH}$ なら $\mathrm{PV}_1\cup\{\neg\mathrm{ID}^c\}_c$ は無矛盾 | **紙の上の証明のみ**。計算量の仮定つきで、$\mathrm{ID}^c$ についての主張。Atserias–Müller の定式化についての主張ではない |
| KPT、IP = PSPACE による MA の基準線、BH と $\mathrm P^{\mathrm{NP}}_{tt}$ の型 | **引用した既知の結果** |
| PV₁ での証明可能性から `pvTrue` ⊨ への翻訳。$\varphi_c$ と $\mathrm{ID}^c$ の同値、$\varphi_c$ と標準の「PSPACE ⊆ P/poly」の同値。`anchoredLanguage` ∈ PSPACE | **していない**（紙の上でも Lean でも） |
| PV₁ や $S^1_2$ が PSPACE ⊄ P/poly と無矛盾か（Atserias–Müller の問い） | **未解決**。扱っていない |

## 主張しないこと

- P 対 PSPACE、P 対 NP を解決しない。計算量の階層の分離も示さない。
- 無矛盾性・独立性・証明不可能性は示さない。系 1′ は紙の上の条件つきの主張で、特定の文 $\mathrm{ID}^c$ についてのものにすぎない。
- Lean の定理は「PV₁ が PSPACE ⊆ P/poly を証明すれば PSPACE ⊆ BPP」ではない。違いは三つある。
  - 仮定は `pvTrue` からの意味論的帰結で、PV₁ での導出ではない。
  - 文は $\varphi_c$ である。これは、$A$ と $A^c$ を同じ `anchoredLanguage` へ移す二つの帰着 $r$・$r'$ の上の回路の符号を、検査器（乱数は全称で量化）で確かめる文で、$\mathrm{ID}^c$ でも標準の定式化でもない。
  - これらの間の翻訳は形式化していない。
- 定理 A\* の BH の半分と、教師模倣補題は形式化していない。Lean の証明では、教師模倣補題の代わりに cslib-frontier の検査器の健全性を使った。
- 方法が新しいとは主張しない。独立の点検は、BPP の半分を専門家は CKKO21 と KKO13 から見て取れるものと見なすだろう、と判断した。

## Lean で仮定として置いているもの

`pspace_bridge_final` には引数がなく、仮定として使う構造の欄もありません。仮定はすべて、定理文の中の含意の前件として現れます。

- (1) 文が標準モデル `List Bool` で真であること。
- (2) `anchoredLanguage` に符号の長さが $m^d+d$ 以下の回路があること、または `anchoredLanguage ∈ PPoly`。
- (3) `pvTrue ⊨ ∀x∃C∀z φ_c`。

次の三つは仮定ではなく、cslib-frontier で標準の公理だけから証明された定理です。

- KPT の定理（`kpt_student_teacher_witnessing_iff`）。
- 検査器の存在（`exists_checker_anchoredLanguage`）。
- `anchoredLanguage` の PSPACE 困難性（`anchoredLanguage_pspaceHard`）。

一般形 `bpp_of_pv_proves_circuits_of_checker` は、次を引数に取ります。

- 検査器 `chk` とその健全性 `hsound`。
- 多項式時間の帰着 `r`・`r'`（`hr`・`hr'`・`hred`・`hred'`）。
- `h : pvTrue ⊨ ∀x∃C∀z φ_c`。

**名前についての注意。** Lean の名前 `bpp_of_pv_proves_circuits_of_checker`・`bpp_of_pv_proves_circuits`・`bpp_of_pv_proves_circuits_pspace` には「proves」とありますが、仮定は `pvTrue` からの意味論的帰結（`Theory.ModelsBoundedFormula pvTrue`）で、PV₁ やほかの証明体系での導出ではありません。監査の記録と合わせるため、名前は変えていません。

(2) には限界があります。固定した版の cslib-frontier は `anchoredLanguage ∈ PSPACE` を証明していません。そのため (2) は、「PSPACE ⊆ P/poly」から導くのではなく、`anchoredLanguage` の回路を直接仮定しています。

## 先行研究の再調査

2026年12月26日 03:09〜03:30 UTC に、次の場所で調べ直しました。

- GitHub のコード・リポジトリ・issue。
- cslib-frontier の最新の main。
- arXiv（alphaXiv 経由）。
- Web。

12月21〜22日の調査では、CKKO21・AM26・KO17・BKO20 など（英語版に一覧）を読んでいます。

「有界算術での PSPACE ⊆ P/poly（の定式化）の証明から PSPACE ⊆ BPP が出る」という主張は、どこにも書かれていませんでした。その Lean による形式化も見つかりませんでした。ただし、これは先取権の証明にはなりません。方法そのものは標準的なものと考えています。

## Lean

- ツールチェーンは `leanprover/lean4:v4.38.0-rc2`。
- 依存は cslib-frontier `2d2ad40`（CSLib `b4c4db6`、Mathlib `3b556f8` を含む）で、`lean/lake-manifest.json` で固定しています。
- ビルドと監査は `cd lean && lake exe cache get && lake build`、続けて `lake env lean Axioms.lean`。
- 監査の結果は `lean/axioms.log` にあり、26 個の定理すべてが標準の3公理のみに依存します。
- `PspaceLean/StudentTeacher.lean` は、同じ著者の別の開発から、主定理に要る一つのファイルだけを入れたものです。
- `.lean` のファイルはすべてこの研究のために書いたもので、上流のファイルの複写はありません。

## AI の利用

研究の問いを選び、公開を承認したのは著者です。

- Anthropic's Claude が、Lean の形式化、紙の上の証明、この文書、文献の調査を行いました。
- 別の AI のセッションが、反証の点検を行いました。
- OpenAI's models が、紙の上の部分の一部を査読しました。

人による査読はまだ受けていません。

## v0.1.1 での変更

v0.1.0 に対する独立の AI の点検（2026年12月26日）の指摘による変更。Lean の主張と証明は変えていません。

- 題名（README 2言語、CITATION.cff、原稿）：元の題名「Feasible proofs of PSPACE ⊆ P/poly give BPP algorithms: a Lean formalisation of the BPP half of Theorem A\* (PV₁ version)」は、Lean が PV₁ 版の含意そのものを証明したと読めました。新しい題名では、Lean の変形（検査器を使った文についての意味論的な仮定）と紙の定理を分けて名指ししています。
- Lean のコメントだけ：`Stage3.lean` と `Stage3Sanity.lean` の三つの docstring が、`pvTrue`（または PV₁）がその文を「証明する」と書いていました。型のとおり「その文が `pvTrue` の意味論的帰結である」に直しました。名前に「proves」を含むことの注意も上に足しました。手元でビルドと監査をやり直しました。
- 「主張しないこと」：$\varphi_c$ の説明を、「PSPACE 困難な一つの言語とその補集合の回路」から、「$A$ と $A^c$ を同じ `anchoredLanguage` へ移す二つの帰着の上の回路の符号」に正確にしました。
- 原稿 §4（定理 A の証明）：KPT の生徒の停止の議論を精密にしました。実行が止まった候補が全ての検査に通るとは限りません。必要なのは、$k$ 回すべてで真の反例を受け取ることはあり得ないことで、早く止まったときの誤答は、TS の各呼び出しの条件付きの誤差の和で抑えます。

## 引用

[CITATION.cff](CITATION.cff) を見てください。
