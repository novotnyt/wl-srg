import SRGLogUpperBound.Assembly

/-! # The upper bound and ordinary colour refinement

Theorem 1.3 gives one individualising set for all three conclusions. The
proof of Theorem 1.1 uses this construction and treats the exceptional
families and imprimitive graphs separately.
-/
open WLUpper
namespace SRGLogUpperBound

/-- Theorem 1.1 (`thm:upper`) of `wl-srg-version5.tex`. The bound is uniform
over all strongly regular graphs of order at least two. -/
theorem wl_dim_le_log :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → 2 ≤ n → (WL.dim G : ℝ) ≤ C * Real.logb 2 n :=
  upper_bound (half_discrete sparse_case)

/-- Theorem 1.3 (`thm:base`) of `wl-srg-version5.tex`. Primitivity means
connectivity of both G and its complement. Outside the triangular and lattice
families and their complements, individualising S makes ordinary colour
refinement discrete. Every automorphism fixing S pointwise is then trivial,
which also bounds the order of the automorphism group. -/
theorem colour_refinement_bound :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → G.Connected → Gᶜ.Connected →
      ¬ IsTriOrLattice G → ¬ IsTriOrLattice Gᶜ →
      ∃ S : Finset V, (S.card : ℝ) ≤ C * Real.logb 2 n ∧ CR.Discrete G (indivCol S) ∧
        (∀ σ : G ≃g G, (∀ v ∈ S, σ v = v) → σ = RelIso.refl _) ∧
        (Nat.card (G ≃g G) : ℝ) ≤ (n : ℝ) ^ (C * Real.logb 2 n) :=
  colour_refinement_bound_of_sparse sparse_case

/-- The base and group order conclusions of Theorem 1.3 (`thm:base`) in
`wl-srg-version5.tex`, projected from the full colour-refinement result. -/
theorem base_and_automorphism_bound :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → G.Connected → Gᶜ.Connected →
      ¬ IsTriOrLattice G → ¬ IsTriOrLattice Gᶜ →
      ∃ S : Finset V, (S.card : ℝ) ≤ C * Real.logb 2 n ∧
        (∀ σ : G ≃g G, (∀ v ∈ S, σ v = v) → σ = RelIso.refl _) ∧
        (Nat.card (G ≃g G) : ℝ) ≤ (n : ℝ) ^ (C * Real.logb 2 n) := by
  obtain ⟨C,hC⟩ := colour_refinement_bound
  refine ⟨C,fun V _ _ G _ n d ℓ μ h hc hc' ht ht' => ?_⟩
  obtain ⟨S,hs,-,hb,ha⟩ := hC V G n d ℓ μ h hc hc' ht ht'
  exact ⟨S,hs,hb,ha⟩

end SRGLogUpperBound
