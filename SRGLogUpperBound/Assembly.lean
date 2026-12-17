import SRGLogUpperBound.ColourRefinement
import SRGLogUpperBound.Sparse.SlowMain
import SRGLogUpperBound.Trials.Singleton
import SRGLogUpperBound.Trials.Intersections
import SRGLogUpperBound.Trials.Parameters

/-! # Completing the sparse case of Theorem 1.3 in `wl-srg-version5.tex`

Below the balanced range use growth from one vertex. Above it the choice
between edge sampling, growth and a single intersection depends on two
parameters of the common neighbourhood. Each trial is visible to ordinary
colour refinement after individualising its defining vertices.
-/
namespace SRGLogUpperBound
open WLUpper WLUpper.Trial

/-- `T ≤ m^{1/12}` once `n ≥ T^{120}`. -/
theorem rpow12_ge_of_n {T m : ℝ} {n : ℕ} (hT : 0 ≤ T) (hnm : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m)
    (hn : (T ^ 12) ^ 10 ≤ n) : T ≤ m ^ ((1 : ℝ) / 12) := by
  have h1 := m_ge_of_n (by positivity) hnm hn
  have h2 : (T ^ 12) ^ ((1 : ℝ) / 12) ≤ m ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : (T ^ 12) ^ ((1 : ℝ) / 12) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num
  linarith

theorem outside_colour_refinement : OutsideColourRefinement := by
  obtain ⟨ε,c₁,N₁,hε,hbelow⟩ := below
  obtain ⟨bs,c₂,N₂,hbs,hedge⟩ := edge_constants
  obtain ⟨c₃,N₃,hgrow⟩ := growth_constants hbs (cutoff_pos hbs)
  let T := max 4194304 (512*bs)
  let c := max 0 (max (max c₁ c₂) (max c₃ (cost 5 (interQ bs))))
  refine ⟨65536,ε,c,N₁+N₂+N₃+⌈(T^12)^10⌉₊+(2048*45^8+1),by norm_num,hε,le_max_left _ _,
    fun V _ _ G _ n d ℓ μ m H hN hR hκ => ?_⟩
  have hP := H.sparsePair (by omega)
  rcases hκ with hκ' | ⟨-,hμ⟩
  case inr =>
    exact (hbelow V G n d ℓ μ m H hP hR hμ (by omega)).mono
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hT0 : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
  have hnT : (T ^ 12) ^ 10 ≤ (n : ℝ) := by
    have h1 : (T ^ 12) ^ 10 ≤ (⌈(T ^ 12) ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(T ^ 12) ^ 10⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(T ^ 12) ^ 10⌉₊ ≤ n)
    linarith
  have hTR : T ≤ (m : ℝ) ^ ((1 : ℝ) / 12) := rpow12_ge_of_n hT0 hP.m_ge hnT
  have hTm : T ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by have := H.two_le; omega : 1 ≤ m)
    have : (m : ℝ) ^ ((1 : ℝ) / 12) ≤ (m : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hm4 : 4194304 ≤ (m : ℝ) := (le_max_left _ _).trans hTm
  obtain ⟨h, h3, h5, hβ, hβ'⟩ := exists_h H hP hκ' hm4
  have HA : AboveHyp G n d ℓ μ m h := ⟨H, hP, hR, hκ', h3, h5, hβ, hβ'⟩
  by_cases hb : bs < bH n d ℓ μ h
  · exact (hedge V G n d ℓ μ m h HA hb (by omega)).mono
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  push Not at hb
  by_cases hγ : cutoff bs < gammaH n d h
  · exact (hgrow V G n d ℓ μ m h HA hb hγ (by omega)).mono
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsize := (show 512 * bs ≤ T from le_max_right _ _).trans (hTR.trans hR.le)
  exact (intersection HA hbs hb hsize (le_of_not_gt hγ)).mono
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- The sparse case, including small excess and both sides of the balanced range. -/
theorem sparse_case : SparseColourRefinement :=
  sparse_colour_refinement_of_outside smallExcessAdm
    (balancedAdm_of_slow (by norm_num : (0 : ℝ) < 1 / 1000) slowBalancedAdm)
    outside_colour_refinement

end SRGLogUpperBound
