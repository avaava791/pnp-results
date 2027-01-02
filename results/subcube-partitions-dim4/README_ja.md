# {0,…,q−1}^4 の tight で既約な部分立方体分割の最小の大きさ

[論文（PDF、英語）](paper/main.pdf)・avaava791・v0.1.0・2027年1月2日・研究論文、未査読

## 概要

[q]^n = {0,…,q−1}^n を部分立方体に分けたものを部分立方体分割という。どの座標もどれかの部分で固定されているとき tight、2個以上で全部ではない部分の和が部分立方体になることがないとき既約という。Filmus, Hirsch, Kurz, Ihringer, Riazanov, Smal, Vinyals（*Irreducible subcube partitions*、arXiv:2212.14685v4 の予想4。Electronic Journal of Combinatorics 30(3) (2023), P3.29 では予想66）は、n ≥ 3、q ≥ 2 で [q]^n の tight で既約な部分立方体分割の最小の大きさが (n−1)q(q−1)+1 だと予想した。彼らは上界と n = 3 の場合を証明し、n = 4 は q ≤ 6 で計算機で確かめていた。本論文は n = 4 の場合を全ての q ≥ 2 で証明する。[q]^4 の tight で既約な部分立方体分割は必ず 3q(q−1)+1 個以上の部分を持つので、最小値はちょうど 3q(q−1)+1 になる。証明は、2次元の部分が座標をどう固定するかで「星」の場合と「三角形」の場合に分かれる。下界、上界の構成（全ての n ≥ 3）、最小値は Lean 4＋Mathlib で検査済み（標準の公理だけ）。

## 主張と状態

| 主張 | 状態 | 場所 |
|---|---|---|
| q ≥ 2 で [q]^4 の tight で既約な部分立方体分割は 3q(q−1)+1 個以上の部分を持つ | Lean で検査（標準の公理だけ） | `lean/src/SubcubeFour.lean`：`APos` |
| Filmus らの上界（定理3.3）：全ての n ≥ 3、q ≥ 2 で (n−1)q(q−1)+1 個の tight で既約な分割がある | Lean で検査（既知の定理の形式化） | `lean/src/Upper.lean`：`SubcubeFour.Upper.upper_bound_general` |
| n = 4 の最小値は全ての q ≥ 2 でちょうど 3q(q−1)+1 | Lean で検査 | `lean/src/Exact.lean`：`min_size_eq` |
| 最小を達成する具体的な分割（q = 2 で7個・星の型、q = 3 で19個・三角形の型） | Lean で検査（カーネルの `decide`） | `lean/src/Witness.lean`：`QPos_sharp_at_two`、`QPos_sharp_at_three`、`F2_type`、`F3_type` |
| Lean の定義が Filmus らの定義（定義2.2、2.3、3.1）と同じであること | 論文で説明（§6 形式的な検証）。独立した AI の査読（Codex）で確認 | `lean/src/Q.lean` |
| n ≥ 5 の予想4 | 本論文では未解決 | 論文 §8 |

## 主張しないこと

- P対NP には関係しない。
- n ≥ 5 の予想4は扱っていない。論文では n = 5 を未解決の問いとして挙げている。
- 新規性：調べた範囲では、下界は q ≥ 7 で新しい。q ≤ 6 は Filmus らが計算機で確かめていた。q = 2 は2026年12月に全ての n で解決済み（arXiv:2612.42118、Yuval Filmus の紹介。独立に Y. Niu が Lean の形式化つきで証明）。上界の構成は Filmus らのもの。文献の調査で優先権までは保証できない。
- 人間の専門家の査読は受けていない。

## 定義

`lean/src/Q.lean` の自前の定義（Mathlib に部分立方体分割はない）：`Subcube.Cube q n := Fin n → Option (Fin q)`（`none` は自由な座標）、その点集合 `Cube.pts`、`IsPartition`（点集合が互いに素で `Fin n → Fin q` を覆う）、`Reducible`（1 < |G| < |F| のある部分族 G の和が部分立方体）、`Tight`（どの座標もどれかの部分で固定される）、主張 `QPos`。Filmus らの定義2.2、2.3、3.1 を文字どおり写したもの。分割は語の `Finset` で表す。q ≥ 2 ではどの語も点集合が空でなく、分割の異なる部分は異なる語なので、これで失うものはない。主定理がこれらの定義を指していることの確かめ方は `lean/REPRODUCE.md` §4 にある。

## 先行研究と新規性の確認

2027年1月1日に調べ、1月2日に調べ直した。arXiv（alphaXiv 経由。語：subcube partition、irreducible subcube partition、tight irreducible、q-ary。2212.14685 の v1 と v4、雑誌版、2612.42118、Niu の論文は全文を読んだ）、一般のウェブ検索、GitHub のコードとリポジトリの検索（"irreducible subcube partition"、"tight irreducible"、"SubcubePartition"、"2212.14685"、3q(q−1)+1 の Lean での書き方）、Hexagon のプレプリント、`formal-conjectures` リポジトリ、MathOverflow と Math StackExchange、ウェブ検索経由の X（該当なし）。最も近い先行研究：Filmus ら（予想、上界、n = 3、計算機での確認）、二元の場合 q = 2（arXiv:2612.42118、Niu の Lean つきの証明）、二元の分割を展開したものに限った最小値の Niu による全ての n での Lean の証明（一般の q 元の場合は未解決として残している）。arxiv.org、Semantic Scholar、OpenAlex はこちらの環境から届かず、引用している論文の一覧は系統的には作れていない。Google Scholar は使っていない。詳しくは論文 §7。

## Lean

- `lean/` フォルダ。Lean 4.34.1、Mathlib v4.34.1（コミット d13f23b7）を `lake-manifest.json` で固定。
- 検査：`cd lean && bash scripts/verify.sh`（SHA-256、共通の先頭 `Q.lean`、禁止語の検査、Mathlib のキャッシュ取得、5つのファイルの型検査、公理の報告の検査）。公理の報告は63件で、すべて `propext`・`Classical.choice`・`Quot.sound` だけ（`lean/axioms.log`）。オプションは1つの定理（`SubcubeFour.Main.coreK`）の `set_option maxHeartbeats 2000000 in` だけ。CI は使っていない。
- どのファイルも単独で完結し（`import Mathlib` だけ）、先頭は `Q.lean` とバイト単位で同じ。手順と期待される出力は `lean/REPRODUCE.md`、出所は `lean/PROVENANCE.md`。

## AI の利用

問題（Filmus らの予想4）は著者が選んだ。証明の発見と形式化には AI を大きく使った。Anthropic の Claude が証明を見つけ、Lean の開発と論文を書き、文献を調べた。OpenAI の Codex が独立に2回査読し（Filmus らとの定義の照合、Lean のファイルの作り直し、論文の Lean の札の照合。最終の判定は「survives」で、数学の誤りは見つからなかった）、勧められた論文と手順書の直しを反映した。方針と公開の判断は著者。人間の専門家の査読は受けていない。

## 引用

[CITATION.cff](CITATION.cff) を参照。
