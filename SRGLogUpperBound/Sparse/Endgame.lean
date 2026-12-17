import SRGLogUpperBound.Sparse.Lemma72

open Finset

namespace WLUpper


/-! ### `n` sufficiently large -/

theorem le_rpow_tenth {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : X ^ 10 ≤ n) :
    X ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
  have h1 : (X ^ 10) ^ (((10 : ℕ) : ℝ)⁻¹) = X := Real.pow_rpow_inv_natCast hX (by norm_num)
  have h2 : (1 : ℝ) / 10 = ((10 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h2]
  calc X = (X ^ 10) ^ (((10 : ℕ) : ℝ)⁻¹) := h1.symm
    _ ≤ (n : ℝ) ^ (((10 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hn (by positivity)

theorem le_log_of_exp_le {Y : ℝ} {n : ℕ} (hn : Real.exp Y ≤ n) : Y ≤ Real.log n := by
  have := Real.log_le_log (Real.exp_pos Y) hn
  rwa [Real.log_exp] at this

/-- The union bound of Lemma 7.2: `n² (K m^{-c})ʲ < 1` for `m ≥ n^{1/10}`, `cj ≥ 60` and
`n > Kʲ`. -/
theorem small_fail {n : ℕ} {m c K : ℝ} {j : ℕ} (hn1 : 1 ≤ n) (hm : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m)
    (hc : 0 < c) (hj : 60 ≤ c * j) (hK : 0 ≤ K) (hKn : K ^ j < n) :
    (n : ℝ) ^ 2 * (K * m ^ (-c)) ^ j < 1 := by
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hr : 0 < (n : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hnpos _
  have hq : m ^ (-c) ≤ (n : ℝ) ^ ((1 : ℝ) / 10 * (-c)) := by
    rw [Real.rpow_mul hnpos.le]
    exact Real.rpow_le_rpow_of_nonpos hr hm (by linarith)
  have hq0 : 0 ≤ m ^ (-c) := Real.rpow_nonneg (hr.le.trans hm) _
  have h1 : (K * m ^ (-c)) ^ j ≤ K ^ j * (n : ℝ) ^ ((1 : ℝ) / 10 * (-c) * j) := by
    rw [mul_pow, Real.rpow_mul hnpos.le, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq j) (pow_nonneg hK j)
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 10 * (-c) * j) ≤ (n : ℝ) ^ (-(6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1R (by nlinarith)
  have h3 : (n : ℝ) ^ (-(6 : ℝ)) = ((n : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_neg hnpos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (n : ℝ) ^ 2 * (K ^ j * ((n : ℝ) ^ 6)⁻¹) < 1 := by
    have h6 : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    rw [← mul_assoc, mul_inv_lt_iff₀ h6, one_mul]
    have : (n : ℝ) ^ 2 * K ^ j < (n : ℝ) ^ 2 * n := mul_lt_mul_of_pos_left hKn (by positivity)
    have : (n : ℝ) ^ 2 * n ≤ (n : ℝ) ^ 6 := by
      calc (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1R (by norm_num)
    linarith
  calc (n : ℝ) ^ 2 * (K * m ^ (-c)) ^ j ≤ (n : ℝ) ^ 2 * (K ^ j * ((n : ℝ) ^ 6)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hK j)
    _ < 1 := h4

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

omit [DecidableEq V] in
/-- The threshold of Lemma 3.3 in the sparse range: `λ(μ + 2d) < μ (2|W| - n)` once
`|W| ≥ 3n/4` and `m > 48 C₀`. -/
theorem lemma33_condition (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d)
    (hdn : d ≤ n) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hm48 : 48 * C₀ < m) {w : ℕ} (hw : 3 * n ≤ 4 * w) :
    max ℓ μ * (μ + 2 * d) < μ * (2 * w - n) := by
  obtain ⟨hm, h1, -, -⟩ := hP.consequences hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hR0 : (0 : ℝ) < R := by linarith [hP.R_ge]
  have hdnR : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hC₀ : 0 < C₀ := by
    have h0 : 0 < (d : ℝ) / n * m * R := by positivity
    linarith [hP.s3_hi]
  rw [max_eq_left hμℓ]
  -- `λ ≤ 8Rμ`
  have hℓ : (ℓ : ℝ) ≤ 8 * R * μ := by
    have h1 := hP.lam_le
    have h2 := hP.mu_lo
    nlinarith
  -- `R d ≤ C₀ n / m` and `R μ ≤ C₀ n / m`
  have hRd : R * d * m ≤ C₀ * n := by linarith
  have hRμ : R * μ * m ≤ C₀ * n := by
    have hmu := hP.mu_hi
    have : (μ : ℝ) ≤ d := by
      have : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n := hmu
      have : (d : ℝ) ^ 2 / n ≤ d := by
        rw [div_le_iff₀ hnR]; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ R * m)
    linarith
  have hsum : (8 * R * μ + 16 * R * d) * m ≤ 24 * C₀ * n := by nlinarith
  have hlt : 8 * R * μ + 16 * R * d < n / 2 := by
    by_contra hge
    push Not at hge
    have : (n : ℝ) / 2 * m ≤ (8 * R * μ + 16 * R * d) * m := mul_le_mul_of_nonneg_right hge hm.le
    nlinarith
  have hw' : (n : ℝ) / 2 ≤ ((2 * w - n : ℕ) : ℝ) := by
    have : n ≤ 2 * w := by omega
    push_cast [this]
    have : (3 * n : ℝ) ≤ 4 * w := by exact_mod_cast hw
    linarith
  have key : (ℓ : ℝ) * (μ + 2 * d) < μ * ((2 * w - n : ℕ) : ℝ) := by
    calc (ℓ : ℝ) * (μ + 2 * d) ≤ 8 * R * μ * (μ + 2 * d) :=
          mul_le_mul_of_nonneg_right hℓ (by positivity)
      _ = μ * (8 * R * μ + 16 * R * d) := by ring
      _ < μ * (n / 2) := mul_lt_mul_of_pos_left hlt hμR
      _ ≤ μ * ((2 * w - n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hw' hμR.le
  exact_mod_cast key

omit [Fintype V] in
/-- An enumeration of a finset. -/
theorem exists_enum (S : Finset V) : ∃ s : Fin #S → V, univ.image s = S := by
  refine ⟨fun i => (S.equivFin.symm i : V), ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
  · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩

end WLUpper
