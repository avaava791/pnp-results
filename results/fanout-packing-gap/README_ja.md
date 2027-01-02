# 単調回路で「詰め込み＝被覆」を壊すには分岐点がいくつ要るか

[原稿（PDF、英語）](paper/main.pdf)・avaava791・v0.1.0・2027年1月2日・研究ノート、未査読

## 概要

単一出力の単調 AND/OR 回路で、出力を真にする入力集合（証人）の互いに素な最大本数を ν、出力を偽にするために消す入力の最少数を τ とする（極小真集合の族のマッチング数と横断数）。分岐のない回路（read-once）では τ = ν。入力も含めて出次数2以上の頂点がちょうど k 個、ν = r の回路での τ の最大を M(k, r) と書く。p = r + 1、H = ⌊p²/4⌋ として候補式 B(k, r) を与え、全ての k ≥ 0, r ≥ 1 で B ≤ M ≤ B + ⌊p/4⌋ を示した。さらに r ≤ 7、r = 9、k ≤ 3、k と r がともに奇数、および明示的な数値条件の範囲で M = B を示した。深さ2（単調 DNF）では最大値が r + max_{0≤t≤min(k,r)} (k − t − ⌊k/(t+1)⌋) になる。証明済みと書いた定理はすべて Lean 4＋Mathlib で検査済み（標準の公理だけ）。全ての k, r で M = B と予想する。最小の未決は r = 8、k ≥ 4。

B(k, r) は、k = 0 なら r、正の偶数 k ≤ r なら r + ⌊k²p/(4(k+1)) + 1/2⌋、それ以外は r + ⌈(k−1)H/p⌉。

## 主張と状態

| 主張 | 状態 | 場所 |
|---|---|---|
| 全ての k, r で B ≤ M | Lean で検査（標準の公理だけ） | `Lower.uniform` |
| 上界（M ≤ r + ⌊kH/p⌋ ほか、M ≤ B + ⌊p/4⌋） | Lean で検査 | `Lower.cap_bound`、`Lower.error_bound` |
| r ≤ 7 または r = 9 で M = B（全ての k） | Lean で検査 | `Lower.initial` |
| k ≤ 3、k と r がともに奇数、数値条件の範囲で M = B | Lean で検査 | `Lower.settled`、`Lower.resolved` |
| 有限探索で定義した M が回路での τ の最大に等しい | Lean で検査 | `Build.dagMaximum` |
| 最小反例の制約（k ≥ 4、r = 8 または r ≥ 10 など） | Lean で検査 | `Lower.remaining` |
| 深さ2の厳密な最大値 | Lean で検査 | `DnfFormula.transversalNum_le_MDNF` ほか |
| sup τ/ν = ⌊k/2⌋ + 1 など | 紙の上（Lean の主張から短く導出） | 原稿 系3.4 |
| r = 17 の全ての k、k = 4（4 ≤ r ≤ 63）で M = B | 手証明＋有限計算の報告。未形式化、こちらでは未査読 | 原稿 注意3.7 |
| 全ての k, r で M = B | 未解決（予想） | 原稿 §7 |

## 主張しないこと

- P対NP には関係しない。
- 予想は未解決。Lean では、偶数 r ≥ 8 かつ k ≥ 4 のすべてと、奇数 r ≥ 11 の一部の偶数 k が残っている。
- 新規性は確定していない。Hayes（1974、1975）と Macii（1995）の fanout index の本文は読めなかった。抄録と引用先からは「関数ごとに分岐数を最小にする量」で、ν と τ は扱っていない。
- 深さ2の式は初等的で、単独の新しい結果とは主張しない。

## Lean

- `lean/` フォルダ。Lean 4.36.0、Mathlib v4.36.0（コミット fc4f59e5）を `lake-manifest.json` で固定。
- 検査：`cd lean && bash scripts/verify.sh`（禁止語の検査、Mathlib のキャッシュ取得、作り直し、公理の報告の検査）。公理の報告は372件（本体359、深さ2が13）で、すべて `propext`・`Classical.choice`・`Quot.sound` だけ（`lean/axioms.log`）。CI は使っていない。
- 各ファイルの出所は `lean/PROVENANCE.md`。

## AI の利用

問題は著者が立てた。候補式、証明、主な Lean の形式化は OpenAI の Codex/GPT が作った。Anthropic の Claude（Opus 5.5、Fable 5.2）が深さ2の式の Lean 化、Lean の再ビルドと突き合わせ、先行研究の調査、原稿の執筆、1回の査読（主な開発とは別のモデル系統）をした。方向づけと公開の判断は著者。専門家による査読はない。

## 引用

[CITATION.cff](CITATION.cff) を参照。
