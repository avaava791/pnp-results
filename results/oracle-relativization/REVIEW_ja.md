# 査読ガイド

1975年の Baker–Gill–Solovay の既知定理の骨格を独自の機械モデルで形式化したものです。数学的な新規性は主張しません。

## 4点の査読箇所

1. **量化子**　[Machine.lean 173–179行](lean/Machine.lean#L173) の Det は「ある p が存在し、L = accepts p a []」です。言語の等号は全入力での一致を意味します。p は有限表と次数を持ち、全入力に共通です。時計は (n+2)^d で、時間切れは拒否です。全入力で停止命令に到達することを別途要求する定義ではありません。
2. **適応性**　[命令の解釈と実行](lean/Machine.lean#L23) を参照してください。命令2は yes と no の遷移先を別々に持ち、run はオラクルの返答を見て次の状態を選びます。replay が固定するのは実際に通った経路上の問い合わせです。全質問の事前決定は仮定しません。
3. **段階の保護**　[Oracle.lean 127行以降](lean/Oracle.lean#L127) の step では、新しい語の長さは前の cut 以上です。前段階の全質問は cut 未満なので、過去のどの質問よりも厳密に長くなります。同じ段階では長さだけでは保護できないため、missing で今回の質問列に現れない語を選びます。新しい cut は質問長の上界 m と入力長の和に1を足した値です。grows と outside はこの不変条件を極限まで運びます。
4. **hit の認識**　[Machine.lean 203行以降](lean/Machine.lean#L203) に実際の表があります。状態0で非空白を読む間、命令3で1ビット選んで書き、右に移動します。空白を読むと命令2で問い合わせ、状態1なら受理し、状態2なら表外の既定命令で拒否します。witnessRun と hitIn が空入力も含めた n+2 ステップの動作を証明します。

## 一致側で追加したもの

[Padding.lean](lean/Padding.lean) の reader は固定した番号 i と次数 d に対し、通常の有限表を持つ決定性プログラムの存在を証明します。専用の一括書き込み命令は追加していません。Machine.lean の命令の解釈部分は execOp に分離しました。

- アドレスは「1を i 個、0、各入力ビット b を 1b にした列、0、パディング」です。i は選択モードも含みます。時間 t はプログラムと入力長から決まるため、末尾にはちょうど t 個でなく t 個以上の1を使えます。
- [assembly](lean/Padding.lean#L142) でラベル付き命令を通常の表に変換します。[scan](lean/Padding.lean#L258) は作業区間の各位置に印を付け、残りの区間を再帰的に走査して印を戻します。区間長は n+d+2、深さは d です。深さ0で d! 個の1を書き、Pascal の漸化式から十分な長さが得られます。
- [writing と finish](lean/Padding.lean#L409) はアドレスを書いた後に問い合わせがちょうど1回行われることを示します。polyTime は入力より先に時計の指数を固定します。表の生成や番号そのものが短いという主張はありません。
- [lengthBound](lean/Padding.lean#L18) は空の問い合わせバッファから t ステップで発行できる質問が長さ t 未満であることを示します。localRun で短い語への依存だけを残し、Rel.fixed で自己参照を解消します。

## 計算可能なオラクル（Computable.lean）

Padding.lean と Machine.lean ではオラクルを Classical.choose で取り出していました。[Computable.lean](lean/Computable.lean) では両方を `noncomputable` のない通常の定義 `Word → Bool` として与え、同じ結論を証明し直しています。

- decodeC は番号の逆写像を再帰で計算します。decodeCode が code の左逆であることを示します。
- 選択列は時計の長さまでしか効かないことを runChoices と acceptsPicks で示し、非決定性の受理を有限の探索に直します（languageSpec）。
- oracleA は語の長さについての再帰で定義し、自分より短い語だけを参照します。oracleAFixed が、一致側の作用素の固定点であることを示します。
- oracleB は明示的な段階関数 nextC で作ります。入力長は 2^(d+cut+5) と具体的に決め、未質問の語は一定の順で最初のものを取ります。長さ |w| の語は段階 |w|+1 で確定します。
- `#print axioms oracleA` と `#print axioms oracleB` はどちらも `[propext, Quot.sound]` で、定義は Classical.choice に依存しません。

これは Lean の中での計算可能性です。Mathlib の Computable との対応は証明していません。また評価は非常に遅く、時間の上界は主張しません。

## 限界と再現

標準的なオラクル機械との多項式時間を保つ同値性、Mathlib の Computable との対応、オラクルの計算時間の上界、オラクルなしの P 対 NP は未証明です。簡易例 Example は独立した教材で、最終定理では使いません。

このディレクトリで cd lean の後に bash verify.sh を実行してください。Lean 4.12.0 と Std を使い、ビルドと公理ログの照合を行います。
