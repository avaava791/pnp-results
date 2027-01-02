# Review (one round, 2 January 2027) and response

Verdict of the referee-style review: minor revision; no mathematical errors found. The reviewer rebuilt the Lean files, reproduced all checks and tested the Lean definition against the rule on 11,700 extra inputs up to m = 129.

| Point | Response |
|---|---|
| R1 Lean theorems are about the indicator-sum form `paint`, not the literal rule | Stated in the abstract and the Verification paragraph, with a term-by-term correspondence, a table of Lean names, and the random test up to m = 129 added to `lean/scripts/verify.sh`. A Lean proof of the equality is left for later. |
| R2 Complexity was only a sketch | Moved to Proposition 2 with a stated model (word-RAM; O(m log m) on a Turing machine) and a proof: tail recursion, one deletion, explicit index maps, correction test, input promise. |
| R3 Shallow-circuit remark | Deleted. |
| R4 Catalan and parity in Section 5 | Direct identity and parity proof via N = C(2m,m)/2, explicit zero-sum translate. |
| R5, R6 Gaps in the degree proof and Lemma 4 | Added d^{(m)} notation, freedom of orientations, m ≥ 4 and m ≥ 3 remarks, the ceiling identity. |
| R7 Pair statement holds for any antisymmetric colouring | Now Remark 4, stated in that generality. |
| R8 Unverifiable citations | Dropped Cameron–Frankl–Kantor Theorem 2.8 and "to appear in Israel J. Math."; added Ihringer–Kupavskii's remark about Brace–Daykin; original of [2] still unread (stated). |
| R9, R10 Small fixes, reproducibility | Done (ranges in `lean/scripts/verify.sh` match the text, `python3 -I`, `lean/lean-toolchain`). |
| R11 Real name for arXiv | Kept the GitHub handle for the GitHub release; real name to be used at arXiv submission, as planned. |
| Optional | Added worked examples, the odd-m summary, the DP cost, and the link to Bárány–Lim's appendix. Contacting Ihringer or Kupavskii about Brace–Daykin is left to the author. |
