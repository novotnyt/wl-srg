/-
# The statement of the Koolen–Lv–Markowsky–Park theorem

Koolen, Lv, Markowsky and Park, *An improved bound for strongly regular graphs with smallest
eigenvalue `-m`*, arXiv:2506.04964 (v2, January 2026), Theorem 1.3, in the form used for the
upper bound (Theorem 4.1 of the WL paper): a primitive strongly regular graph with smallest
eigenvalue `-m`, `m ≥ 2` an integer, and `λ > 3mμ` is the point graph of a net with `m` parallel
classes or the block graph of a Steiner `2`-design with block size `m`. Since
`3mμ > (8/3) m (μ - 1) - (2/3) μ + 3m - 10/3`, this follows from Theorem 1.3 of the paper.

A net with `m` parallel classes on `q²` points is the same as a system of `m - 2` mutually
orthogonal Latin squares of order `q` (`OrthQuasigroups Q (m - 2)`); its point graph is
`OrthQuasigroups.graph`. The block graph of a Steiner `2`-design is `SteinerSystem.blockGraph`.

It is proved, without hypotheses, in `KLMP/MainTheorem.lean` (`KLMP.klmp`).
-/
import SRG.Basic
import SRG.LatinSquare.Basic
import SRG.Steiner.Basic

/-- **The Koolen–Lv–Markowsky–Park theorem** (for `λ > 3mμ`). A primitive strongly regular graph
with integral least eigenvalue `-m` and `λ > 3mμ` is the point graph of a net with `m` parallel
classes or the block graph of a Steiner `2`-design with block size `m`. -/
def KLMP : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d ℓ μ m : ℕ), G.IsSRGWith n d ℓ μ → G ≠ ⊤ → 0 < μ → μ < d → 2 ≤ m →
    srgEigS d ℓ μ = -(m : ℝ) → 3 * m * μ < ℓ →
    (∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (S : OrthQuasigroups Q (m - 2)),
        Nonempty (G ≃g S.graph)) ∨
    (∃ (P L : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Fintype L) (_ : DecidableEq L)
        (D : SteinerSystem P L m), Nonempty (G ≃g D.blockGraph))
