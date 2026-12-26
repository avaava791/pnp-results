# Upstream sources of the reverse direction and changes

The PA-provable totality of the fast-growing functions (`ReverseTotal.pa_total`) is ported from
[FormalizedFormalLogic/AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri/tree/096bc94085d932896ce0da27b14c4c231c1422aa)
(Lean 4.37.0 sources). Copyright 2026 Formalized Formal Logic, Apache License 2.0
([license text](LICENSE-AlphaCentauri)). The right column gives the Git blob ID before porting. The
five files also have the same blob IDs at AlphaCentauri
[d4c452c](https://github.com/FormalizedFormalLogic/AlphaCentauri/tree/d4c452c709792036f9d3e688115ce5c2e5699441).

| Upstream (under `AlphaCentauri/FirstOrder/Arithmetic/`) | File here | Upstream Git blob ID |
|---|---|---|
| [HFS/CourseOfValues.lean](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/096bc94085d932896ce0da27b14c4c231c1422aa/AlphaCentauri/FirstOrder/Arithmetic/HFS/CourseOfValues.lean) | `ReverseTable.lean` | `ab7362a21a1018d4c299507ecc451215d1e4fb73` |
| [OrdinalNotation/Basic.lean](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/096bc94085d932896ce0da27b14c4c231c1422aa/AlphaCentauri/FirstOrder/Arithmetic/OrdinalNotation/Basic.lean) | `ReverseNotation.lean` | `3ca14d185e0d752d22d0cdd15a49b566105da438` |
| [FastGrowing.lean](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/096bc94085d932896ce0da27b14c4c231c1422aa/AlphaCentauri/FirstOrder/Arithmetic/FastGrowing.lean) | `ReverseMachine.lean` | `87d1b5433bb2a4b6cc57b977a33259aff5d2a3e8` |
| [OrdinalNotation/TransfiniteInduction.lean](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/096bc94085d932896ce0da27b14c4c231c1422aa/AlphaCentauri/FirstOrder/Arithmetic/OrdinalNotation/TransfiniteInduction.lean) | `ReverseInduction.lean` | `38598902835bf06b3fb8a590880480c865f5b1a7` |
| [ProvablyTotal/FastGrowing.lean](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/096bc94085d932896ce0da27b14c4c231c1422aa/AlphaCentauri/FirstOrder/Arithmetic/ProvablyTotal/FastGrowing.lean) | `ReverseTotal.lean` | `ada4e58306dc43b9b65dabce4ecbcd239f9d82e2` |

## Porting to Lean 4.34.0

- Module and visibility annotations, dependencies and notation follow the pinned versions. The
  AlphaCentauri actually imported is
  [a633ba6](https://github.com/FormalizedFormalLogic/AlphaCentauri/tree/a633ba63cdebffabd00f793f6e19deb53adfad0a);
  no build products of newer versions are used.
- `ReverseTable` keeps only the construction of the value table for one variable.
  `ReverseNotation` follows the older API and defines locally the same recursion as the pinned
  [encodeONote](https://github.com/FormalizedFormalLogic/AlphaCentauri/blob/a633ba63cdebffabd00f793f6e19deb53adfad0a/AlphaCentauri/ToMathlib/ONote/Epsilon0.lean).
  `ReverseMachine` uses this code and proves agreement with Mathlib's `ONote.fastGrowing`.
- `ReverseInduction` is a PA-only proof using Gentzen's jump and concatenation of terms. The reason
  induction is available is made explicit by the object-language formula `counterFormula`, and the
  argument is reorganized as an external induction on the syntax tree of the ordinal notation. The
  upstream refined estimates for the fragments IΣₙ are not claimed.
- `ReverseTotal` uses the upstream argument on halting of the machine and connects the defining
  formula of `Returns`, its uniqueness in every model of PA and its correctness in ℕ to the older
  API. `EpsilonLevels` uses the pinned `ONote.exists_NF_repr_eq` and `ONote.NF.repr_lt_epsilon0` to
  relate notations and ordinals below ε₀.
- `BDHReverse` and `BDHOrdinal` connect this to the condition of Theorem 4 (b). `DiagonalCheck`
  tests the limits of this connection. No priority of the upstream theorems, and no novelty of the
  ported parts, is claimed.

## Other local definitions with an upstream model

- `ClockBridge.lean`: `Poly` mirrors the eventual power bound of CSLib's
  [`PolynomiallyBounded`](https://github.com/leanprover/cslib/blob/8a8ad7489cdccb007ad7279bfb9d03bbda2229ad/Cslib/Foundations/Data/Nat/PolynomialBound.lean)
  (Copyright 2026 Samuel Schlesinger, Apache-2.0).
- `Formula.lean`: the binary CNF convention follows the abstracts
  [CookLevinAbstract](https://github.com/cslib-community/cslib-frontier/blob/6a5fb39b1da33ce1f41adf0f9b234982e48e33ef/abstracts/ComplexityAbstracts/CookLevinAbstract.lean)
  and [Encoding](https://github.com/cslib-community/cslib-frontier/blob/6a5fb39b1da33ce1f41adf0f9b234982e48e33ef/abstracts/ComplexityAbstracts/Encoding.lean)
  (Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Apache-2.0). `TypedCNF.lean`
  connects it to the decoder `cnf2`.
- `Omega.lean`: the stack approach is inspired by AlphaCentauri d4c452c,
  `FirstOrder/Arithmetic/{FastGrowing,ProvablyTotal/FastGrowing}`.
