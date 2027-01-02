# pnp-results

著者：avaava791（個人研究者）。英語版：[README.md](README.md)。

P対NP問題に向けた長期の研究（回路の下界、証明複雑性、P対NPの証明可能性）の成果を公開する場所。成果ごとに `results/` の下にフォルダを分け、原稿・Lean 4 のソース・検証の記録を置く。

**ここにある成果はどれも P対NP を解決しておらず、解決を主張もしない。** 各成果には、何をどの計算モデルで証明したか、何を証明していないかを明記する。

## 成果の一覧

| # | 日付 | 成果 | 分野 | 状態 | 場所 |
|---|---|---|---|---|---|
| 1 | 2026-11-29 | 誤りつきの疎な線形方程式系＋カウンタの 3-CNF に対する tree-like Res(⊕) の指数下界（v0.1.1） | 証明複雑性 | 紙の上で証明、一部を Lean 4 で形式化、計算機援用の部分の一部は独立に未検証、未査読 | 別のリポジトリ：[avaava791/h1-treelike-resxor](https://github.com/avaava791/h1-treelike-resxor)、DOI [10.5281/zenodo.24644947](https://doi.org/10.5281/zenodo.24644947) |
| 2 | 2026-12-26 | ブール関数の XOR 合成におけるパリティ証明書の等号条件（v0.1.0） | ブール関数論 | 紙上証明、条件付きマッチング補題を Lean 4 で検証、有限例の検算、未査読 | [日本語概要と原稿](results/xor-parity-certificates/README_ja.md) |
| 3 | 2026-12-26 | PA＋真の Π₁ 文での P ≠ NP の可証性に関する Ben-David–Halevi の特徴づけの Lean による形式化（v0.1.1） | P対NPの証明可能性 | 既知の定理の Lean 4 による機械検証（監査した定理 250 個、標準の公理だけ）、未査読 | [日本語概要と短報](results/bdh-theorem4/README_ja.md) |
| 4 | 2026-12-26 | XOR 冪のパリティ証明書の奇数閾値：M_R(d) = 2^Θ(d²) と有限性の判定の PSPACE 完全性（v0.1.1） | ブール関数論、計算量 | 紙上証明、上界は Lean 4 で仮定なしに検証、下界と困難性は条件付きでのみ Lean 化、有限例の検算、未査読 | [日本語概要と原稿](results/odd-thresholds-xor-powers/README_ja.md) |
| 5 | 2026-12-26 | 互いに素なブロックの単調合成に要る NOT ゲートの上界（v0.1.1） | 否定数の限られた回路 | 上界を CSLib Frontier の上で Lean 4 により検証（標準の公理だけ）、漸近形は紙の上の読み替え、未査読 | [日本語概要と Lean](results/t3poly-block-negations/README_ja.md) |
| 6 | 2026-12-26 | 台が重なる局所的な関数の単調合成に要る NOT ゲートの上界（v0.1.1） | 否定数の限られた回路 | 紙上証明、AI による点検、有限例の検算、Lean 化なし、未査読 | [日本語概要と原稿](results/local-families-negations/README_ja.md) |
| 7 | 2026-12-26 | 安い補助の1ビットが節約できる回路規模は消えゆく割合だけ：D(H)/H → 1（v0.1.0） | 回路計算量 | 下界を Lean 4（標準ライブラリのみ）で検証、より強い平方根の評価は未確認として除外、未査読 | [日本語概要と Lean](results/one-bit-help-savings/README_ja.md) |
| 8 | 2026-12-26 | 意味論的な回路検査の文から BPP を導く判定条件の Lean による検証（定理 A*（PV₁ 版）の紙の上の証明つき）（v0.1.1） | 有界算術、計算量 | 変形を CSLib Frontier の上で Lean 4 により検証（PV₁ での導出ではなく真な全称文からの意味論的帰結）、定理の全体は紙の上だけ、未査読 | [日本語概要と Lean](results/pspace-consistency-lean/README_ja.md) |
| 9 | 2026-12-26 | 安い1ビットを与えた後に残る回路規模の割合は、二次以下で $2/3$、三次以下で $1$ に収束（v0.1.0） | 回路計算量 | 有限評価と収束の整数評価を Lean 4 で検証、未査読 | [日本語概要と短報](results/one-bit-degree-threshold/README_ja.md) |
| 10 | 2026-12-28 | Kintali「NEXP ⊄ TC⁰ / NSUBEXP ⊄ NC¹」の部分的な Lean 化：補題2.1、3.3節の帰納段、TC⁰ → NC¹ の変換（Fortnow の Lean 化に残っていた2つの空きを埋めた）（v0.1.0） | 回路の下界 | Fortnow の定義の上で Lean 4 により検証（標準の公理だけ）、最終定理の古典的な部分と詰め込みラベルでの組み立ては未形式化、論文の誤りは見つからず、未査読 | [日本語の報告と Lean](results/kintali-lean/README_ja.md) |
| 11 | 2026-12-28 | 各層で二択の到達性と干渉グラフが道になる場合（v0.1.0） | 空間計算量 | 明示的な置換表での紙上証明。L 対 NL は未解決。未査読。 | [英語原稿](results/two-choices-per-layer/Path.pdf)・[概要](results/two-choices-per-layer/) |
| 12 | 2026-12-29 | 対合の語の部分語到達性：非可換グラフによる L／NL 完全の二分（v0.1.0） | 空間計算量 | 紙上証明、総当たりの検算、局所補題を Lean 4 で検査。L 対 NL は未解決。新規性は未確定。未査読。 | [日本語概要](results/involution-subword-reachability/README_ja.md)・[英語原稿](results/involution-subword-reachability/manuscript.md) |
| 13 | 2026-12-30 | 部分語到達性の Z₂ の持ち上げ：自然な作用のランプライター群は L（v0.1.0） | 空間計算量 | 帰着の正しさを Lean 4（Mathlib）で検査（標準の公理だけ）。L に入ることは紙上（Reingold、Kane、合成）。系2・3 は成果12 に条件づき。新規性は未確定。未査読。 | [日本語概要](results/z2-lift-subword-reachability/README_ja.md)・[英語原稿](results/z2-lift-subword-reachability/manuscript.md) |
| 14 | 2027-01-02 | 単調回路で「詰め込み＝被覆」を壊すには分岐点がいくつ要るか：ν と分岐点の数を固定した τ の最大値の広い範囲での厳密値と、深さ2の式（v0.1.0） | 単調回路 | 全パラメータの下界と、r ≤ 7、r = 9、k ≤ 3、k と r がともに奇数での厳密値を Lean 4（Mathlib）で検査（標準の公理だけ）。一般の予想は未解決。1970年代の分岐数の文献は本文未確認。未査読。 | [日本語概要](results/fanout-packing-gap/README_ja.md)・[英語原稿](results/fanout-packing-gap/paper/main.pdf) |
| 15 | 2027-01-02 | 補集合どうしが異なる色になる中間層の釣り合った彩色を線形時間で決める規則：Bárány–Lim の注記への答え、2の冪も含む全ての m で一つの規則（v0.1.0） | 極値組合せ論 | 彩色の定理を、規則を書き換えた同値な形について Lean 4（core のみ）で検査（標準の公理だけ）。本文の規則との一致は計算機で確認。計算量と系は紙の上。存在は既知（Brace–Daykin 1972、原文は未確認）。未査読。 | [日本語概要](results/middle-layer-direct-colouring/README_ja.md)・[英語原稿](results/middle-layer-direct-colouring/paper/paper.md) |
| 16 | 2027-01-02 | {0,…,q−1}^4 の tight で既約な部分立方体分割の最小の大きさは、全ての q ≥ 2 でちょうど 3q(q−1)+1：Filmus らの予想4 の n = 4 の場合（v0.1.0） | 組合せ論（部分立方体分割） | 下界、上界の構成、最小値を Lean 4（Mathlib）で検査（標準の公理だけ）。OpenAI の Codex による独立の査読で誤りは見つからなかった。調べた範囲では q ≥ 7 で新しい。n ≥ 5 は未解決。未査読。 | [日本語概要](results/subcube-partitions-dim4/README_ja.md)・[英語原稿](results/subcube-partitions-dim4/paper/main.pdf) |

新しい成果は `results/<名前>/` のフォルダとして足す（雛形は [`results/_template/`](results/_template/)）。

## 公開の基準

- **Lean で検証した主張**には、ビルドの手順、ツールチェーンと依存の版の固定、`#print axioms` の出力を付ける。認める公理は標準の3つ（`propext`・`Classical.choice`・`Quot.sound`）だけ。`sorry` を含むものは「文だけ」と明記する。
- **定義を明記する。** 標準のライブラリ（Mathlib・CSLib）の定義でなく自前の定義を使う場合は、その違いを書く。
- **新規性**は、GitHub・arXiv・X・論文を調べてから主張する。検索した語と場所を成果ごとに記録する。
- **各成果には「主張と状態」の表**を付け、証明済み・計算機援用・引用・未解決を区別する。
- 成果は到達した時点で、日付と版のついた記録として公開する。

## AI の使い方

導出・計算・点検・Lean の形式化・文書は AI（主に Anthropic の Claude、ほかに OpenAI のモデル）を使って作る。著者は方針と判断を行う。各フォルダに別の記載がない限り、人の専門家の査読は受けていない。

## 引用

引用の仕方は各成果のフォルダに書く（フォルダ内の `CITATION.cff`、ある場合は Zenodo の DOI）。

## ライセンス

コード（`*.lean`・`*.py`・`*.sh`・`*.toml`・設定の `*.json`）は Apache-2.0（[`LICENSE`](LICENSE)）。原稿・文書（`*.md`）とスクリプトが出したデータ・ログは CC BY 4.0（[`LICENSE-TEXT`](LICENSE-TEXT)）。
