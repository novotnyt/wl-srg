/-
# Metsch's theorem: the statement

The statement `MetschCliques`, a weak form of Metsch's theorem (K. Metsch, *Improvement of Bruck's
completion theorem*, Des. Codes Cryptogr. 1 (1991); Theorem 2.2 of Koolen–Lv–Markowsky–Park): only
the existence of a large clique through every edge. It is proved as `Metsch.metschCliques`
(`Metsch/MainTheorem.lean`) and used in the proof of the Koolen–Lv–Markowsky–Park theorem
(`KLMP.klmp_main` in `KLMP/Assembly.lean`, with `σ = m + ⌈m / 2⌉ - 1`).
-/
import Mathlib

open Finset

/-- **Metsch's theorem** (weak form): in a non-complete strongly regular graph with `μ ≥ 1`
satisfying `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)` and `λ + 1 > (μ - 1)(2σ - 1)` for some
`σ ≥ 2`, every edge lies in a clique with at least `λ + 2 - (μ - 1)(σ - 1)` vertices. -/
def MetschCliques : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ σ : ℕ), G.IsSRGWith n k ℓ μ → G ≠ ⊤ → 0 < μ → 2 ≤ σ →
    ((μ : ℤ) - 1) * (σ * (σ + 1)) < 2 * (((σ : ℤ) + 1) * (ℓ + 1) - k) →
    ((μ : ℤ) - 1) * (2 * σ - 1) < ℓ + 1 →
    ∀ x y, G.Adj x y → ∃ C : Finset V, G.IsClique (C : Set V) ∧ x ∈ C ∧ y ∈ C ∧
      (ℓ : ℤ) + 2 - ((μ : ℤ) - 1) * (σ - 1) ≤ #C
