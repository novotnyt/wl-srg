import SRGLogUpperBound.Outside.Grow12Est
import SRGLogUpperBound.Outside.EdgeNums12

namespace WLUpper

/-! ### The constants -/

/-- `K = 4(1 + c_E)`. -/
noncomputable def KG : ℝ := 4 * (1 + cEH 8)

theorem KG_ge : 4 ≤ KG := by unfold KG cEH; nlinarith

theorem KG_div : (1 + cEH 8) / KG = 1 / 4 := by
  unfold KG; have : 0 < 1 + cEH 8 := by unfold cEH; positivity
  field_simp


/-! ### Facts above the balanced range -/

section Facts

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ}

/-- `R² ≤ 32768 m b_h` and `γ_h b_h ≤ 2048`, for `R ≥ 16`. -/
theorem grow_facts {h : ℕ} (H : AboveHyp G n d ℓ μ m h) (hR16 : 16 ≤ edgeExcess d μ m) :
    edgeExcess d μ m ^ 2 ≤ 32768 * m * bH n d ℓ μ h ∧ gammaH n d h * bH n d ℓ μ h ≤ 2048 := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := H.range.basic
  have hl := above_lam H.range H.pair H.kappa_gt
  set R := edgeExcess d μ m with hR
  have hdR : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hμ0 : (0 : ℝ) < μ := by linarith
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hμκ : (μ : ℝ) ≤ κ := H.pair.mu_hi
  have hμlo : κ / 4 ≤ μ := H.pair.mu_lo
  set y : ℝ := (d : ℝ) / n with hy
  set r : ℝ := (ℓ : ℝ) / μ with hr
  have hy0 : 0 < y := by positivity
  have hs3 : 1 / 8 ≤ y * m * R := H.pair.s3_lo
  have hκ0 : 0 < κ := by positivity
  have hrR : R / 16 ≤ r := by
    rw [hr, le_div_iff₀ hμ0]
    have : R * μ ≤ R * κ := mul_le_mul_of_nonneg_left hμκ (by linarith)
    linarith
  have hh := H.h_ge
  have h1 : (R / 16) ^ 3 ≤ r ^ h :=
    calc (R / 16) ^ 3 ≤ (R / 16) ^ h := pow_le_pow_right₀ (by linarith) hh
      _ ≤ r ^ h := pow_le_pow_left₀ (by linarith) hrR h
  have hb : y * (R / 16) ^ 3 ≤ bH n d ℓ μ h := by
    unfold bH; exact mul_le_mul_of_nonneg_left h1 hy0.le
  refine ⟨?_, ?_⟩
  · have e : 32768 * (m : ℝ) * (y * (R / 16) ^ 3) = 8 * (y * m * R) * R ^ 2 := by ring
    have h2 : R ^ 2 ≤ 8 * (y * m * R) * R ^ 2 := by nlinarith [sq_nonneg R]
    calc R ^ 2 ≤ 32768 * (m : ℝ) * (y * (R / 16) ^ 3) := by rw [e]; exact h2
      _ ≤ 32768 * m * bH n d ℓ μ h := by gcongr
  · have e : gammaH n d h * bH n d ℓ μ h = betaH n d ℓ h * (κ / μ) ^ h := by
      unfold gammaH bH betaH
      rw [hκ]
      simp only [div_pow]
      field_simp
      ring
    rw [e]
    have hb2 := H.beta_le
    have h3 : κ / μ ≤ 4 := by rw [div_le_iff₀ hμ0]; linarith
    have h4 : (κ / μ) ^ h ≤ 4 ^ 5 :=
      (pow_le_pow_left₀ (by positivity) h3 h).trans (pow_le_pow_right₀ (by norm_num) H.h_le)
    have h5 : 0 ≤ (κ / μ) ^ h := by positivity
    calc betaH n d ℓ h * (κ / μ) ^ h ≤ 2 * 4 ^ 5 := mul_le_mul hb2 h4 h5 (by norm_num)
      _ = 2048 := by norm_num

end Facts

/-! ### Numerical lemmas for one graph -/

theorem gn_m12 {n m w : ℝ} (hm : 0 < m) (hw1 : 1 ≤ w) (hw100 : w ^ 100 = m)
    (hnw : n ≤ w ^ 1000) : n * (1 / m) ^ 12 ≤ 1 := by
  have h1 : n ≤ m ^ 12 :=
    calc n ≤ w ^ 1000 := hnw
      _ ≤ w ^ 1200 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 100) ^ 12 := by rw [← pow_mul]
      _ = m ^ 12 := by rw [hw100]
  rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
  exact h1

theorem gn_mix {n d m R w bs : ℝ} (hn : 0 < n) (hd1 : 1 ≤ d) (hm : 0 < m) (hm1 : 1 ≤ m)
    (hw1 : 1 ≤ w) (hw100 : w ^ 100 = m) (hnw : n ≤ w ^ 1000) (hR2 : R ^ 2 ≤ 32768 * bs * m)
    (hbs : 0 < bs) (hCw : 6 + 192 * 32768 * bs ≤ w) :
    ((6 + 3 * 8 ^ 2 * R ^ 2) / m ^ 2) ^ 61 * ((n / d) ^ 4 * (n * d)) ≤ 1 := by
  have hd0 : 0 < d := by linarith
  have hw0 : 0 < w := by linarith
  set Cρ : ℝ := 6 + 192 * 32768 * bs with hCρ
  have hCρ1 : 1 ≤ Cρ := by
    rw [hCρ]; have : 0 ≤ 192 * 32768 * bs := by positivity
    linarith
  have hCρ0 : 0 < Cρ := by linarith
  have hρ0 : 0 ≤ (6 + 3 * 8 ^ 2 * R ^ 2) / m ^ 2 := by positivity
  have hρ : (6 + 3 * 8 ^ 2 * R ^ 2) / m ^ 2 ≤ Cρ / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have h1 : 6 + 3 * 8 ^ 2 * R ^ 2 ≤ Cρ * m := by
      rw [hCρ]
      have h2 : 192 * R ^ 2 ≤ 192 * (32768 * bs * m) := by linarith
      have h3 : 6 ≤ 6 * m := by linarith
      linarith
    calc (6 + 3 * 8 ^ 2 * R ^ 2) * m ≤ Cρ * m * m := mul_le_mul_of_nonneg_right h1 hm.le
      _ = Cρ * m ^ 2 := by ring
  have hnd : (n / d) ^ 4 * (n * d) ≤ n ^ 5 := by
    have e : (n / d) ^ 4 * (n * d) = n ^ 5 / d ^ 3 := by
      rw [div_pow]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd1)
  have hX0 : 0 ≤ (n / d) ^ 4 * (n * d) := by positivity
  calc _ ≤ (Cρ / m) ^ 61 * n ^ 5 :=
        mul_le_mul (pow_le_pow_left₀ hρ0 hρ 61) hnd hX0 (by positivity)
    _ = Cρ ^ 61 * n ^ 5 / m ^ 61 := by rw [div_pow]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 : Cρ ^ 61 ≤ w ^ 61 := pow_le_pow_left₀ hCρ0.le hCw 61
        have h2 : n ^ 5 ≤ (w ^ 1000) ^ 5 := pow_le_pow_left₀ hn.le hnw 5
        have h3 : w ^ 61 * (w ^ 1000) ^ 5 ≤ m ^ 61 := by
          rw [← hw100, ← pow_mul, ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hw1 (by norm_num)
        calc Cρ ^ 61 * n ^ 5 ≤ w ^ 61 * (w ^ 1000) ^ 5 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ ≤ _ := h3

end WLUpper
