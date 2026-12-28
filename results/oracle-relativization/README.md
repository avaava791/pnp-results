# Oracle relativization for a clocked tape model

Author: avaava791. Review draft v0.1.0, 2026-12-28. Not peer-reviewed. [日本語の査読ガイド](REVIEW_ja.md)

This is a Lean formalization of the structure of the known 1975 Baker–Gill–Solovay argument. It makes no claim of mathematical novelty. The machine definitions here are specific to this project.

## Abstract

For one fixed model of polynomially clocked oracle programs, two different oracles give different answers to the equality question. The equality proof builds a self-referential oracle by increasing query length. A finite transition table writes a padded address and reads a single answer. The separation proof records adaptive queries, finds an unqueried word, and protects earlier stages of a diagonal construction. The concluding theorem in [Padding.lean](lean/Padding.lean#L600) takes no machine-interface hypotheses.

```lean
theorem twoOracles : ∃ a b, a ≠ b ∧ Det a = NonDet a ∧ Det b ≠ NonDet b :=
  Rel.both padding traces
```

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| A strictly length-dependent oracle operator has a fixed point | Lean-checked | [Rel.fixed](lean/Oracle.lean#L29) |
| The diagonal construction separates any families satisfying Traces | Lean-checked, conditional | [Rel.outside](lean/Oracle.lean#L181) |
| The clocked model satisfies Traces, with a specific separating language | Lean-checked | [traces and strict](lean/Machine.lean#L253) |
| A padded reader can be implemented in polynomially many machine steps | Lean-checked | [writing and finish](lean/Padding.lean#L409), [reader](lean/Padding.lean#L514) |
| The same model satisfies Padding and has both oracle outcomes | Lean-checked | [localRun through twoOracles](lean/Padding.lean#L569) |
| Standard relativization result | Cited | Baker, Gill and Solovay (1975) |
| Both outcomes hold for two oracles given as ordinary, computable Lean definitions | Lean-checked | [oracleA, oracleB, twoComputable](lean/Computable.lean) |
| Equivalence with standard oracle Turing machine classes, correspondence with Mathlib's `Computable`, and time bounds for the oracles | Open formalization tasks | See limitations below |

## Definitions

Words are finite Boolean lists. An oracle is a predicate on words. A language class relative to an oracle is a predicate on languages. [Machine.lean](lean/Machine.lean) uses a single work tape with blanks, an append-only query buffer cleared after each query, and an optional one-way choice stream. A program has a finite table and a fixed exponent d. Its clock on length n is (n+2)^d. Timeout rejects. Choosing a finite stream existentially gives nondeterministic acceptance. The deterministic version supplies only zeros. A question can branch to different states based on the answer. The clock counts abstract transitions, including one step per query and at most one bit appended per step. It does not measure Lean evaluation time.

## Proof guide

For equality, index programs together with the choice-mode flag. The reader for fixed index i writes a unary index terminated by zero, input bits b encoded as 1b with a zero terminator, and a run of ones. The input delimiters ensure injectivity. The final run has at least (n+2)^d bits. Its length follows Pascal recursion with base d factorial on a work segment of n+d+2 cells. The cost bound is polynomial in n for fixed i and d. Neither the label count nor the unary code is claimed to be efficient as a function of the program index.

Every question in the indexed computation is strictly shorter than its address. In the fixed point the answer at this address records acceptance of that computation. The reader can therefore decide its language. The operator and the enumeration use classical reasoning. The reader itself uses the same ordinary finite instructions as every other program.

For separation, hit(a) accepts x if a contains a word of length |x|. A finite program guesses that word and queries it. Each deterministic program has an input length where its clock is below the number of words. After recording its actual adaptive trace, we can make hit disagree without changing the trace. Freezing all words below a cutoff protects this disagreement in the limit.

## Computable oracles

[Computable.lean](lean/Computable.lean) removes `Classical.choose` from both constructions and proves the two outcomes again for the resulting definitions.

- `decodeC` inverts the program code by recursion instead of choice.
- A choice stream only matters up to the clock (`runChoices`, `acceptsPicks`), so nondeterministic acceptance becomes a finite search (`languageSpec`).
- `oracleA` is defined by recursion on word length, asking itself only about shorter words. `oracleAFixed` shows it is a fixed point of the operator from the equality proof.
- `oracleB` runs an explicit stage function. Each stage uses an explicit input length 2^(d+cut+5) and the first unqueried word in a fixed order. Stage |w|+1 already decides w.

```lean
theorem twoComputable :
    toO oracleA ≠ toO oracleB ∧
    Det (toO oracleA) = NonDet (toO oracleA) ∧
    Det (toO oracleB) ≠ NonDet (toO oracleB)
```

`#print axioms oracleA` and `#print axioms oracleB` both give `[propext, Quot.sound]`.

## What is not claimed

No result on unrelativized P versus NP or its independence follows. No equivalence with a library definition or a standard machine model is asserted. The fixed point proof does not establish PSPACE completeness. [Computable.lean](lean/Computable.lean) gives both oracles as ordinary Lean definitions of type `Word → Bool`, accepted by the compiler, whose `#print axioms` lists no `Classical.choice`. This shows effectiveness inside Lean only. It is not a proof in Mathlib's `Computable` framework, and no time bound is claimed: evaluating either oracle is astronomically slow. The small prefix example in Oracle.lean is a separate illustration.

## Lean

Use Lean 4.12.0 and Std only. From this result directory with elan installed, run

```sh
cd lean
elan toolchain install "$(cat lean-toolchain)"
bash verify.sh
```

The script runs lake build and checks all four sources directly, comparing the output of #print axioms to [axioms.txt](lean/axioms.txt). The only listed axioms are propext, Classical.choice and Quot.sound; the two oracle definitions use only propext and Quot.sound. The toolchain and Lake manifest are pinned in the same directory.

## Prior work and novelty check

Baker, Gill and Solovay, [Relativizations of the P=?NP Question](https://doi.org/10.1137/0204037), SIAM Journal on Computing 4 (1975), 431–442. The historical result was checked via Aaronson and Wigderson, [Algebrization: A New Barrier in Complexity Theory](https://www.scottaaronson.com/papers/alg.pdf), pp. 1–2 and reference [5]. The original paper was not independently inspected. No priority search or novelty claim is made.

## Use of AI

The author requested the formalization, suggested the padded self-reference approach and identified the audit questions. OpenAI Codex prepared and tested the Lean files and documentation. Anthropic Claude reviewed them and wrote Computable.lean. Independent review is pending.

## How to cite

See [CITATION.cff](CITATION.cff). Code and text are covered by the repository licenses.
