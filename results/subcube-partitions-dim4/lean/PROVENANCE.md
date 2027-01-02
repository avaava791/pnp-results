# Provenance

The five Lean files in `src/` were copied unchanged from the private development repository:

* branch `claude/tsugi-swarm-20261231`, commit `9ca2d742c939b4f046524fa757c8cb0979fbb467`, directory `proposals/tsugi-recursive-20261228/complexity/attack/open-n1-04-subcube/release/`.

`Q.lean` is the fixed statement of the problem (the definitions and the statement `QPos`); every other file begins with it byte for byte.

| file | sha256 |
|---|---|
| `Q.lean` | `40aca1a413eacb023bdab36f24804ec8d239ffa322fb738aa86fb80b8e4e7e16` |
| `SubcubeFour.lean` | `dbc1cf0db66948353d146e99d013dfdd20df88152fe59b87bd8577dc8cfd5dd8` |
| `Upper.lean` | `97e6328bf2de1d7c2ea1552e738aace946f332ffd8ae7d8d3bf02388a075bc91` |
| `Exact.lean` | `c2847a3dfba93b7c3b88bc98055488f048b57edff39ee3f587cea8db61353c5d` |
| `Witness.lean` | `d2a26c6687e8d07e18cdd39a27af7bfd4bcaedff5375dad2a408bdf99721127d` |

The same sums are in `SHA256SUMS` (checked by `scripts/verify.sh`). `lakefile.toml` and `lake-manifest.json` pin Mathlib `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, the version used for every check. `scripts/check_tokens.py` and `scripts/check_axioms.py` are the same as in `results/fanout-packing-gap/lean/scripts/`.
