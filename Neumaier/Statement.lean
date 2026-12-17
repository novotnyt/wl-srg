/-
# Neumaier's theorems: the statements

The two results of A. Neumaier, *Strongly regular graphs with smallest eigenvalue `-m`*,
Arch. Math. 33 (1979), 392–400, that are used elsewhere in this project. Both are proved in
`Neumaier/MainTheorem.lean`.

* `NeumaierMuBound` (Theorem 3.1; Theorem 2.6 of the WL paper): `μ ≤ m³ (2m - 3)` for a nontrivial
  strongly regular graph with integral smallest eigenvalue `-m`, `m ≥ 2`. Used for Theorem 1.1
  (Lemma 6.1 of the WL paper, `κ ≤ 8m⁴`). *Nontrivial* means `G ≠ ⊤` and `0 < μ < k`.
* `NeumaierPG` (Theorem 4.5, in the dual form of Koolen–Lv–Markowsky–Park, Theorem 2.3): a partial
  geometry `pg(s, t, α)` (lines of size `s + 1`, `t + 1` lines per point) with at least one point
  and `1 ≤ α ≤ t - 1` has `s ≤ (t - α + 1)² (2α - 1)`. For `α = 1` this is Higman's inequality
  `s ≤ t²` for generalised quadrangles. Used for the Koolen–Lv–Markowsky–Park theorem
  (`KLMP.klmp_main`).
-/
import SRG.Basic
import SRG.PartialGeometry

open Finset

/-- **Neumaier's `μ`-bound** (Neumaier 1979, Theorem 3.1). A nontrivial strongly regular graph
with integral smallest eigenvalue `-m`, `m ≥ 2`, has `μ ≤ m³ (2m - 3)`. -/
def NeumaierMuBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ m : ℕ), G.IsSRGWith n k ℓ μ → G ≠ ⊤ → 0 < μ → μ < k → 2 ≤ m →
    srgEigS k ℓ μ = -(m : ℝ) → μ ≤ m ^ 3 * (2 * m - 3)

/-- **Neumaier's bound for partial geometries**: a nonempty `pg(s, t, α)` with `1 ≤ α ≤ t - 1` has
`s ≤ (t - α + 1)² (2α - 1)`. (Nonemptiness is needed: with no points and no lines, the axioms of
`PartialGeometry` hold for every `s`.) -/
def NeumaierPG : Prop :=
  ∀ (P L : Type) [Fintype P] [DecidableEq P] [Fintype L] (s t α : ℕ),
    PartialGeometry P L s t α → Nonempty P → 1 ≤ α → α + 1 ≤ t →
      s ≤ (t - α + 1) ^ 2 * (2 * α - 1)
