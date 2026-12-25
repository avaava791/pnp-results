# <Title of the result>

Author: avaava791. Version 0.1.0. Date: YYYY-MM-DD. Not peer-reviewed.

## Abstract

<What is proved, in which model. One paragraph.>

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| <Main theorem> | <Lean-checked / proved on paper / computer-assisted / statement only (`sorry`) / open> | <file> |

## What is not claimed

- <e.g. This does not resolve P vs NP.>

## Definitions

<Which definitions are used (Mathlib / CSLib / own). If own, how they differ from the standard ones.>

## Prior work and novelty check

<Closest known results. Where we searched (GitHub, arXiv, X, Google Scholar) and with which terms, and when.>

## Lean

- Toolchain: `lean/lean-toolchain`. Dependencies pinned in `lean/lake-manifest.json`.
- Build: `cd lean && lake exe cache get && lake build`
- Axioms: `lake env lean Axioms.lean` → output in `lean/axioms.log` (only `propext`, `Classical.choice`, `Quot.sound`).

## Use of AI

<Which AI systems were used and for what. What the author decided.>

## How to cite

See `CITATION.cff` in this folder.
