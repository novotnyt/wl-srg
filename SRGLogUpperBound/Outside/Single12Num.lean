import SRGLogUpperBound.Outside.Single12Fin

open Finset

namespace WLUpper

/-- The growth factor `f`. -/
noncomputable def sgF : ℝ := 128 * (18 + 164 * KP 8 * 8 + 81 / 8 * KP 8 * (2 * 8))

/-- The number of draws per step. -/
noncomputable def sgH : ℕ := ⌈2 * sgF * KN 8⌉₊

/-- `r = hmax/f`. -/
noncomputable def sgR : ℝ := (sgH : ℝ) / sgF

/-- The bound on `c₁`. -/
noncomputable def sgC1 : ℝ := 1 / (8 * sgF * (81 * KP 8 + 1))

noncomputable def sgK3 : ℝ := 3 + 12 * 8 + 4 * 8 ^ 2

noncomputable def sgK4 : ℝ := 3 + 4 * 8 ^ 2

/-- The pair constant of the smoothed case. -/
noncomputable def sgQ2 : ℝ :=
  2 * (8 * sgR ^ 13) + (sgR) ^ 2 * (4 + 8 * sgK3 + 2 * sgK4) * (8 * sgR ^ 12)

/-- The loss `Q`. -/
noncomputable def sgQ : ℝ := 2 ^ 101 * sgGs sgR (sgCw 8) 100 + 2 ^ 13 * sgQ2 + 1

theorem KP8_pos : 0 < KP 8 := by unfold KP KN; norm_num

theorem KP8_ge : 1 ≤ KP 8 := by unfold KP KN; norm_num

theorem KN8_eq : KN 8 = 36 := by unfold KN; norm_num

theorem sgF_pos : 0 < sgF := by unfold sgF; have := KP8_pos; positivity

theorem sgF_ge : 16 ≤ sgF := by
  unfold sgF; have := KP8_pos
  have : 0 ≤ 164 * KP 8 * 8 + 81 / 8 * KP 8 * (2 * 8) := by positivity
  nlinarith

theorem sgH_ge : 2 * sgF * KN 8 ≤ sgH := Nat.le_ceil _

theorem sgH_ge' : sgF ≤ sgH := by
  have h1 := sgH_ge
  have h2 := sgF_pos
  rw [KN8_eq] at h1
  linarith

theorem sgH_pos : 1 ≤ sgH := by
  have h1 := sgH_ge'
  have h2 := sgF_ge
  have : (1 : ℝ) ≤ sgH := by linarith
  exact_mod_cast this

theorem sgR_ge : 1 ≤ sgR := by
  unfold sgR
  rw [le_div_iff₀ sgF_pos, one_mul]
  exact sgH_ge'

theorem sgR_pos : 0 < sgR := by linarith [sgR_ge]

theorem sgC1_pos : 0 < sgC1 := by unfold sgC1; have := KP8_pos; have := sgF_pos; positivity

theorem sgC1_mul : 8 * sgF * sgC1 ≤ 1 := by
  unfold sgC1
  have := KP8_pos; have := sgF_pos
  rw [mul_one_div, div_le_one (by positivity)]
  have : 8 * sgF * 1 ≤ 8 * sgF * (81 * KP 8 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem sgC1_le_one : sgC1 ≤ 1 := by
  have h1 := sgC1_mul
  have h2 := sgF_ge
  have h3 := sgC1_pos
  nlinarith

/-- **The failure bound** of one step is at most `1/2`. -/
theorem sg_fail_ok {c₁ m : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ sgC1) (hm : 81 * KP 8 ≤ m) :
    sgFail 8 sgF c₁ m ≤ 1 / 2 := by
  have hK := KP8_pos
  have hf := sgF_ge
  have hf0 : 0 < sgF := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := le_trans (by linarith [KP8_ge] : (1 : ℝ) ≤ 81 * KP 8) hm
  unfold sgFail
  have hA : (0 : ℝ) < 18 + 164 * KP 8 * 8 + 81 / 8 * KP 8 * (2 * 8) := by positivity
  have e1 : 18 / sgF + 164 * KP 8 * 8 / sgF + 81 / 8 * KP 8 * (2 * 8 / sgF) =
      (18 + 164 * KP 8 * 8 + 81 / 8 * KP 8 * (2 * 8)) / sgF := by ring
  have e2 : (18 + 164 * KP 8 * 8 + 81 / 8 * KP 8 * (2 * 8)) / sgF = 1 / 128 := by
    unfold sgF; field_simp
  have h3 : 81 / 8 * KP 8 * (1 / m) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ hm0]; linarith
  have h4 : sgF * c₁ / m + 2 * 8 * c₁ ≤ 2 * sgF * c₁ := by
    have a1 : sgF * c₁ / m ≤ sgF * c₁ := div_le_self (by positivity) hm1
    have a2 : 2 * 8 * c₁ ≤ sgF * c₁ := by nlinarith
    linarith
  have h5 : 81 / 8 * KP 8 * (2 * sgF * c₁) ≤ 1 / 32 := by
    have a1 : 81 / 8 * KP 8 * (2 * sgF * c₁) ≤ 81 / 8 * KP 8 * (2 * sgF * sgC1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have a2 : 81 / 8 * KP 8 * (2 * sgF * sgC1) = 81 * KP 8 / (32 * (81 * KP 8 + 1)) := by
      unfold sgC1; field_simp; ring
    have a3 : 81 * KP 8 / (32 * (81 * KP 8 + 1)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h6 : 81 / 8 * KP 8 * (sgF * c₁ / m + 2 * 8 * c₁) ≤ 81 / 8 * KP 8 * (2 * sgF * c₁) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have e3 : 18 / sgF + 164 * KP 8 * 8 / sgF + 81 / 8 * KP 8 *
      (1 / m + sgF * c₁ / m + 2 * 8 / sgF + 2 * 8 * c₁) =
      (18 / sgF + 164 * KP 8 * 8 / sgF + 81 / 8 * KP 8 * (2 * 8 / sgF)) +
        81 / 8 * KP 8 * (1 / m) + 81 / 8 * KP 8 * (sgF * c₁ / m + 2 * 8 * c₁) := by ring
  rw [e3, e1, e2]
  linarith

theorem sgQ2_nonneg : 0 ≤ sgQ2 := by
  unfold sgQ2 sgK3 sgK4; have := sgR_pos; positivity

theorem sgGs100_nonneg : 0 ≤ sgGs sgR (sgCw 8) 100 :=
  sgGs_nonneg sgR_pos.le (by linarith [sgCw_ge 8]) 100

theorem sgQ_ge : 1 ≤ sgQ := by
  unfold sgQ; have := sgQ2_nonneg; have := sgGs100_nonneg; nlinarith

theorem sgQ_ge1 {N : ℕ} (hN : N ≤ 100) :
    2 * sgGs sgR (sgCw 8) N / (1 / 2) ^ N ≤ sgQ := by
  have h1 : sgGs sgR (sgCw 8) N ≤ sgGs sgR (sgCw 8) 100 := sgGs_mono sgR_ge (sgCw_ge 8) hN
  have h2 : (2 : ℝ) ^ N ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) hN
  have h0 : 0 ≤ sgGs sgR (sgCw 8) N := sgGs_nonneg sgR_pos.le (by linarith [sgCw_ge 8]) N
  have e : 2 * sgGs sgR (sgCw 8) N / (1 / 2) ^ N = 2 * 2 ^ N * sgGs sgR (sgCw 8) N := by
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  rw [e]
  have h3 : 2 * 2 ^ N * sgGs sgR (sgCw 8) N ≤ 2 * 2 ^ 100 * sgGs sgR (sgCw 8) 100 :=
    mul_le_mul (by linarith) h1 h0 (by positivity)
  have := sgQ2_nonneg
  unfold sgQ
  have e2 : (2 : ℝ) * 2 ^ 100 = 2 ^ 101 := by norm_num
  rw [e2] at h3
  nlinarith

theorem sgQ_ge2 : sgQ2 / (1 / 2) ^ 13 ≤ sgQ := by
  have := sgGs100_nonneg
  have e : sgQ2 / (1 / 2) ^ 13 = 2 ^ 13 * sgQ2 := by
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  rw [e]; unfold sgQ; nlinarith

end WLUpper
