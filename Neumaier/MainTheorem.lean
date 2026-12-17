/-
# Neumaier's theorems

The two results of A. Neumaier, *Strongly regular graphs with smallest eigenvalue `-m`*,
Arch. Math. 33 (1979), 392–400, that are used elsewhere in this project, proved here as the
statements `NeumaierMuBound` and `NeumaierPG` (`Neumaier/Statement.lean`):

* `neumaierMuBound` (Theorem 3.1): a strongly regular graph with `G ≠ ⊤`, `0 < μ < k` and smallest
  eigenvalue `-m`, `m ≥ 2` an integer, has `μ ≤ m³ (2m - 3)`;
* `neumaierPG` (Theorem 4.5, in the dual form of Koolen–Lv–Markowsky–Park, Theorem 2.3): a
  partial geometry `pg(s, t, α)` with at least one point and `1 ≤ α ≤ t - 1` has
  `s ≤ (t - α + 1)² (2α - 1)`.

Both rest on two eigenvalue inequalities for strongly regular graphs, proved in
`Neumaier/Krein.lean`: the Krein condition and the absolute bound.
-/
import Neumaier.PG
import Neumaier.Statement

namespace Neumaier

/-- **Neumaier's `μ`-bound** (Neumaier 1979, Theorem 3.1). -/
theorem neumaierMuBound : NeumaierMuBound :=
  fun _ _ _ _ _ _ _ _ _ _ h hG hμ hμk hm hs => mu_le h hG hμ hμk hm hs

/-- **Neumaier's bound for partial geometries** (Neumaier 1979, Theorem 4.5, dual form). -/
theorem neumaierPG : NeumaierPG := by
  intro P L _ _ _ s t α pg hne hα hαt
  classical
  exact pg_bound pg hne hα hαt

end Neumaier
