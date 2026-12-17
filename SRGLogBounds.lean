import WL
import SRGLogUpperBound
import SRGLogLowerBound

/-! # The maximum WL dimension of strongly regular graphs

This file collects the main results of `wl-srg-version5.tex`.

* Theorem 1.1 (`thm:upper`) is `SRGLogUpperBound.wl_dim_le_log`.
* Theorem 1.2 (`thm:lower`) is `SRGLogLowerBound.latin_square_lower_bound`.
* Theorem 1.3 (`thm:base`) is `SRGLogUpperBound.colour_refinement_bound`.
  It uses ordinary colour refinement after individualisation. The same set
  witnesses discreteness and the base property.

The first two theorems imply the bounds on the maximum by order proved below.
-/

namespace SRGLogBounds

/-- All dimensions attained by strongly regular graphs of order `n`. -/
def dimensions (n : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ ∧ WL.dim G = k}

noncomputable def maxDim (n : ℕ) : ℕ := sSup (dimensions n)

theorem dimensions_bdd (n : ℕ) : BddAbove (dimensions n) := by
  refine ⟨n + 2, ?_⟩
  rintro _ ⟨V, _, _, G, _, d, ℓ, μ, h, rfl⟩
  rw [← h.card]
  exact WL.dim_le_card_add_two

/-- The maximum in the paragraph after Theorem 1.2 of `wl-srg-version5.tex`
is attained for every order. The empty graph supplies a witness even when
only trivial strongly regular graphs exist. -/
theorem maxDim_mem (n : ℕ) : maxDim n ∈ dimensions n := by
  apply Nat.sSup_mem _ (dimensions_bdd n)
  refine ⟨_, Fin n, inferInstance, inferInstance, ⊥, inferInstance, 0, 0, 0, ?_, rfl⟩
  simpa only [Fintype.card_fin] using
    (SimpleGraph.bot_strongly_regular (V := Fin n) (ℓ := 0))

/-- Theorems 1.1 and 1.2 of `wl-srg-version5.tex` (`thm:upper`, `thm:lower`).
These give the two logarithmic bounds with the quantifiers on the order made explicit. -/
theorem logarithmic_bounds :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (maxDim n : ℝ) ≤ C * Real.logb 2 n) ∧
    (∃ c : ℝ, 0 < c ∧ Set.Infinite {n : ℕ | 2 ≤ n ∧ c * Real.logb 2 n ≤ (maxDim n : ℝ)}) := by
  constructor
  · obtain ⟨C, hC⟩ := SRGLogUpperBound.wl_dim_le_log
    refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun n hn => ?_⟩
    obtain ⟨V, _, _, G, _, d, ℓ, μ, h, hmax⟩ := maxDim_mem n
    rw [← hmax]
    exact (hC V G n d ℓ μ h hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (WLUpper.logb_nonneg_nat n))
  · refine ⟨1 / 18530, by norm_num, SRGLogLowerBound.infinitely_many_orders.mono ?_⟩
    rintro n ⟨hn, k, d, ℓ, μ, V, W, _, _, _, _, G, H, _, _, hG, -, -, -, hk, hd, -⟩
    have hmem : WL.dim G ∈ dimensions n :=
      ⟨V, inferInstance, inferInstance, G, inferInstance, d, ℓ, μ, hG, rfl⟩
    have hmax : WL.dim G ≤ maxDim n := le_csSup (dimensions_bdd n) hmem
    refine ⟨hn, ?_⟩
    have : (k : ℝ) ≤ maxDim n := by exact_mod_cast (show k ≤ maxDim n by omega)
    linarith

end SRGLogBounds
