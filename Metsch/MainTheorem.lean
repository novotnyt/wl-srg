/-
# Metsch's theorem

The weak form of Metsch's theorem used for the Koolen–Lv–Markowsky–Park theorem (K. Metsch,
*Improvement of Bruck's completion theorem*, Des. Codes Cryptogr. 1 (1991); Theorem 2.2 of
Koolen–Lv–Markowsky–Park), proved as the statement `MetschCliques` (`Metsch/Statement.lean`):

* `metschCliques`: in a non-complete strongly regular graph with `μ ≥ 1` satisfying
  `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)` and `λ + 1 > (μ - 1)(2σ - 1)` for some `σ ≥ 2`, every
  edge lies in a clique with at least `λ + 2 - (μ - 1)(σ - 1)` vertices.

The proof is in `Metsch/Cliques.lean` (`Metsch.exists_large_clique`, stated in `ℕ` for `σ ≥ 1`);
here the conditions are translated from `ℤ`. The hypothesis `G ≠ ⊤` is not used.
-/
import Metsch.Cliques
import Metsch.Statement

namespace Metsch

/-- **Metsch's theorem** (weak form): large cliques through every edge. -/
theorem metschCliques : MetschCliques := by
  intro V _ _ G _ n k ℓ μ σ h _ hμ hσ h1 h2 x y hxy
  have hμ1 : 1 ≤ μ := hμ
  have hσ1 : 1 ≤ σ := by omega
  have hσ2 : 1 ≤ 2 * σ := by omega
  have h1' : (μ - 1) * (σ * (σ + 1)) + 2 * k < 2 * ((σ + 1) * (ℓ + 1)) := by
    zify [hμ1]; linarith
  have h2' : (μ - 1) * (2 * σ - 1) < ℓ + 1 := by
    zify [hμ1, hσ2]; linarith
  obtain ⟨C, hC, hx, hy, hcard⟩ := exists_large_clique h hμ hσ1 h1' h2' hxy
  refine ⟨C, hC, hx, hy, ?_⟩
  zify [hμ1, hσ1] at hcard
  linarith

end Metsch
