/-
# The slow balanced regime: asymptotic bookkeeping

With `ε = 1/1000` and `Y = m^{1/4000}` we have `m = Y⁴⁰⁰⁰`, `m^{1/4} = Y¹⁰⁰⁰`,
`R > m^{1-ε} = Y³⁹⁹⁶`, `m^{1/1000} = Y⁴` and `log m ≤ 4000 Y`. All the slowly growing quantities of
the slow constructions are bounded by `K·Yᵃ` with small natural exponents `a`, and all numeric
conditions reduce to `A·Yᵃ ≤ Yᵇ` for `a < b` and `Y ≥ A` (`ydom`).
-/
import SRGLogUpperBound.Sparse.SLBranch

open Finset

namespace WLUpper

/-- `A Yᵃ ≤ Yᵇ` for `a < b` and `A ≤ Y`. -/
theorem ydom {Y A : ℝ} {a b : ℕ} (hY : 1 ≤ Y) (hA : A ≤ Y) (hab : a < b) : A * Y ^ a ≤ Y ^ b := by
  have h1 : A * Y ^ a ≤ Y * Y ^ a := mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : Y * Y ^ a = Y ^ (a + 1) := by ring
  have h3 : Y ^ (a + 1) ≤ Y ^ b := pow_le_pow_right₀ hY hab
  linarith

/-- `A Yᵃ ≤ B Yᵇ` for `a < b`, `0 < B` and `A/B ≤ Y`. -/
theorem ydom' {Y A B : ℝ} {a b : ℕ} (hY : 1 ≤ Y) (hB : 0 < B) (hA : A / B ≤ Y) (hab : a < b) :
    A * Y ^ a ≤ B * Y ^ b := by
  have := ydom hY hA hab
  have e : A * Y ^ a = B * (A / B * Y ^ a) := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left this hB.le

/-- The powers of `m` in terms of `Y = m^{1/4000}`. -/
theorem yfacts {m : ℝ} (hm : 1 ≤ m) :
    1 ≤ m ^ ((1 : ℝ) / 4000) ∧ m = (m ^ ((1 : ℝ) / 4000)) ^ 4000 ∧
    m ^ ((1 : ℝ) / 4) = (m ^ ((1 : ℝ) / 4000)) ^ 1000 ∧
    m ^ (1 - (1 : ℝ) / 1000) = (m ^ ((1 : ℝ) / 4000)) ^ 3996 ∧
    m ^ ((1 : ℝ) / 1000) = (m ^ ((1 : ℝ) / 4000)) ^ 4 ∧
    Real.log m ≤ 4000 * m ^ ((1 : ℝ) / 4000) := by
  have hm0 : 0 ≤ m := by linarith
  have hp : ∀ k : ℕ, (m ^ ((1 : ℝ) / 4000)) ^ k = m ^ ((k : ℝ) / 4000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    congr 1; ring
  refine ⟨Real.one_le_rpow hm (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · have hY := Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 4000)
    have e : Real.log m = 4000 * Real.log (m ^ ((1 : ℝ) / 4000)) := by
      rw [Real.log_rpow (by linarith)]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hY)
    linarith

/-- `K Yᵃ/m ≤ K/Y` for `m = Y⁴⁰⁰⁰`, `a < 4000`. -/
theorem ysm {Y K m : ℝ} {a : ℕ} (hY : 1 ≤ Y) (hm : m = Y ^ 4000) (ha : a < 4000) (hK : 0 ≤ K) :
    K * Y ^ a / m ≤ K / Y := by
  have hY0 : 0 < Y := by linarith
  rw [hm, div_le_div_iff₀ (by positivity) hY0]
  have : Y ^ a * Y ≤ Y ^ 4000 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hY ha
  calc K * Y ^ a * Y = K * (Y ^ a * Y) := by ring
    _ ≤ K * Y ^ 4000 := mul_le_mul_of_nonneg_left this hK

/-- `K Yᵃ/R ≤ K/Y` for `R ≥ Y³⁹⁹⁶`, `a < 3996`. -/
theorem ysmR {Y K R : ℝ} {a : ℕ} (hY : 1 ≤ Y) (hR : Y ^ 3996 ≤ R) (ha : a < 3996) (hK : 0 ≤ K) :
    K * Y ^ a / R ≤ K / Y := by
  have hY0 : 0 < Y := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [div_le_div_iff₀ hR0 hY0]
  have : Y ^ a * Y ≤ R := by
    rw [← pow_succ]; exact (pow_le_pow_right₀ hY ha).trans hR
  calc K * Y ^ a * Y = K * (Y ^ a * Y) := by ring
    _ ≤ K * R := mul_le_mul_of_nonneg_left this hK

/-- `K/Y ≤ ε` for `Y ≥ K/ε`. -/
theorem yle {Y K ε : ℝ} (hY0 : 0 < Y) (hε : 0 < ε) (hY : K / ε ≤ Y) : K / Y ≤ ε := by
  rw [div_le_iff₀ hY0]; rw [div_le_iff₀ hε] at hY; linarith

/-- The standing facts of the slow regime in terms of `Y`. -/
structure YReg (Y m R C₀ : ℝ) : Prop where
  Y1 : 1 ≤ Y
  mY : m = Y ^ 4000
  R1 : Y ^ 3996 ≤ R
  R2 : R ≤ C₀ * m
  g : m ≤ Y ^ 4 * R
  C₀1 : 1 ≤ C₀

namespace YReg

variable {Y m R C₀ : ℝ} (H : YReg Y m R C₀)
include H

theorem Y0 : 0 < Y := by linarith [H.Y1]
theorem m1 : 1 ≤ m := by rw [H.mY]; exact one_le_pow₀ H.Y1
theorem m0 : 0 < m := by linarith [H.m1]
theorem R0 : 0 < R := lt_of_lt_of_le (pow_pos H.Y0 _) H.R1
theorem R1' : 1 ≤ R := le_trans (one_le_pow₀ H.Y1) H.R1
theorem mRR : m ≤ R ^ 2 := by
  have h1 : Y ^ 4 ≤ Y ^ 3996 := pow_le_pow_right₀ H.Y1 (by norm_num)
  have h2 : Y ^ 4 * R ≤ R * R := mul_le_mul_of_nonneg_right (h1.trans H.R1) H.R0.le
  nlinarith [H.g]

end YReg

end WLUpper
