# Weisfeiler–Leman dimension of strongly regular graphs

This Lean 4 project formalises the main statements in
[`wl-srg-version5.tex`](../wl-srg-version5.tex). Start with
[`SRGLogBounds.lean`](SRGLogBounds.lean). The theorem
`SRGLogBounds.logarithmic_bounds` proves that the maximum WL dimension of an
SRG of order `n` is at most `C log₂ n` for all `n ≥ 2` and at least
`c log₂ n` for infinitely many `n`, for absolute positive constants.
`maxDim_mem` proves the maximum is attained.

| Paper | Lean declaration | Status |
|---|---|---|
| Theorem 1.1 | [`SRGLogUpperBound.wl_dim_le_log`](SRGLogUpperBound/MainTheorem.lean) | Proved |
| Theorem 1.2 | [`SRGLogLowerBound.latin_square_lower_bound`](SRGLogLowerBound/MainTheorem.lean) | Proved, including the groups, exact parameters and real logarithmic bound for each graph |
| Consequence of Theorem 1.2 | [`SRGLogLowerBound.infinitely_many_orders`](SRGLogLowerBound/MainTheorem.lean) | Proved with `k ≥ log₂ n / 18530` |
| Theorem 1.3 | [`SRGLogUpperBound.colour_refinement_bound`](SRGLogUpperBound/MainTheorem.lean) | Proved, including ordinary colour refinement, the base and the automorphism bound |

The [upper-bound notes](SRGLogUpperBound/README.md) describe the proof,
including where it reuses earlier estimates. The same individualising set
gives all three conclusions of Theorem 1.3.

## Building

Use the pinned Lean and Mathlib versions, both `v4.34.1`. Run these commands
from `leanproof/`. The cache command is only needed on a new checkout.

```sh
lake exe cache get
lake build
```

For just the lower bound use `lake build SRGLogLowerBound`. To inspect the
statements and their dependencies in Lean, use the following commands.

```lean
import SRGLogBounds

#check SRGLogUpperBound.colour_refinement_bound
#print axioms SRGLogUpperBound.colour_refinement_bound
#print axioms SRGLogUpperBound.wl_dim_le_log
#print axioms SRGLogLowerBound.latin_square_lower_bound
#print axioms SRGLogUpperBound.base_and_automorphism_bound
#print axioms SRGLogBounds.logarithmic_bounds
```

## Definitions and proof libraries

* [`WL/Basic.lean`](WL/Basic.lean) defines `WL.Indist`, `WL.Identifies` and
  `WL.dim`. Histograms are compared in every round. Dimension one uses vertex
  colour refinement from a uniform colouring. Dimensions at least two use
  joint multisets of tuple colours under replacement. The minimum starts at one.
* [`WL/ColourRefinement.lean`](WL/ColourRefinement.lean) defines the partition
  `CR.part` from any initial colouring and the predicate `CR.Discrete`.
  [`WL.lean`](WL.lean) proves `CR.part_iff_colour` and `WL.isLeast_dim`.
  [`WL/PebbleGame.lean`](WL/PebbleGame.lean) proves the implication from
  Duplicator's winning strategy to WL indistinguishability.
* [`SRG`](SRG/) builds on Mathlib's `SimpleGraph.IsSRGWith`, including
  imprimitive graphs, eigenvalue calculations, nets and Steiner systems.
* [`Neumaier`](Neumaier/), [`Metsch`](Metsch/) and [`KLMP`](KLMP/) prove
  the structural results used in the upper bound.
* [`SRGLogUpperBound`](SRGLogUpperBound/) and
  [`SRGLogLowerBound`](SRGLogLowerBound/) contain the two proofs.
