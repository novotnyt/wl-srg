import SRGLogUpperBound.Outside.Single12Rec

open Finset Function

set_option linter.unusedSectionVars false

namespace WLUpper

/-! ### The numbers of the last smoothing step -/

theorem sg_pairs_num {n d R hm f κ s' t πU πV K₃ K₄ : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hκ : κ = d ^ 2 / n) (hf : 0 < f) (hR : 1 ≤ R) (hs : R ≤ s') (ht : t = f * κ * s')
    (htR : R ≤ t) (hπU : 0 ≤ πU) (hπV : 0 ≤ πV) (_hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) :
    2 * R * κ * (πV * t / n) + 2 * (hm * (d / n)) ^ 2 * (d ^ 4 * (2 * (πU * s' / n ^ 2) +
      K₃ * (4 * πU * s' ^ 2 / n ^ 2)) + R * (K₄ * d * κ) * (d * (πU * s' / n))) ≤
      (2 * πV + (hm / f) ^ 2 * (4 + 8 * K₃ + 2 * K₄) * πU) * (d * t / n) ^ 2 := by
  have hs0 : 0 < s' := by linarith
  have ht0 : 0 < t := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (d / n) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have e1 : 2 * R * κ * (πV * t / n) = 2 * πV * (R * t) * q := by
    rw [hq, hκ]; field_simp
  have e2 : 2 * (hm * (d / n)) ^ 2 * (d ^ 4 * (2 * (πU * s' / n ^ 2) +
      K₃ * (4 * πU * s' ^ 2 / n ^ 2)) + R * (K₄ * d * κ) * (d * (πU * s' / n))) =
      hm ^ 2 * κ ^ 2 * q * (4 * πU * s' + 8 * K₃ * πU * s' ^ 2 + 2 * K₄ * πU * (R * s')) := by
    rw [hq, hκ]; field_simp; ring
  have e3 : (2 * πV + (hm / f) ^ 2 * (4 + 8 * K₃ + 2 * K₄) * πU) * (d * t / n) ^ 2 =
      2 * πV * t ^ 2 * q + hm ^ 2 * κ ^ 2 * q * ((4 + 8 * K₃ + 2 * K₄) * πU * s' ^ 2) := by
    rw [hq, ht]; field_simp
  rw [e1, e2, e3]
  have h1 : 2 * πV * (R * t) * q ≤ 2 * πV * t ^ 2 * q := by
    have : R * t ≤ t ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * πV := by positivity
    calc 2 * πV * (R * t) * q ≤ 2 * πV * t ^ 2 * q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h2) hq0
      _ = _ := rfl
  have h2 : 4 * πU * s' + 8 * K₃ * πU * s' ^ 2 + 2 * K₄ * πU * (R * s') ≤
      (4 + 8 * K₃ + 2 * K₄) * πU * s' ^ 2 := by
    have hs1 : s' ≤ s' ^ 2 := by nlinarith
    have hRs : R * s' ≤ s' ^ 2 := by nlinarith
    have a1 : 4 * πU * s' ≤ 4 * πU * s' ^ 2 := mul_le_mul_of_nonneg_left hs1 (by positivity)
    have a2 : 2 * K₄ * πU * (R * s') ≤ 2 * K₄ * πU * s' ^ 2 :=
      mul_le_mul_of_nonneg_left hRs (by positivity)
    nlinarith
  have h3 : 0 ≤ hm ^ 2 * κ ^ 2 * q := by positivity
  have := mul_le_mul_of_nonneg_left h2 h3
  linarith

end WLUpper
