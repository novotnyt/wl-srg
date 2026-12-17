/-
# The small/large construction: the numeric conditions

`sl_geom` bounds the quantities in the hypotheses of `slFinal` in terms of bounds
`pl ≤ d/n ≤ ph`, `κl ≤ κ ≤ κh`, `sH ≤ u_H ≤ UH`, `sL ≤ u_L ≤ tL`. `sl_num` derives the numeric
hypotheses of `slFinal` from conditions on these bounds only.
-/
import SRGLogUpperBound.Sparse.SLFinal

open Finset

namespace WLUpper

section SLNum

variable {n d : ℕ}

theorem sl_id2 (hn : 0 < n) (u : ℝ) :
    (d : ℝ) * (d * u / n) ^ 2 = (d : ℝ) ^ 2 / n * ((d : ℝ) / n) * u ^ 2 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

theorem sl_id3 (hn : 0 < n) (u : ℝ) :
    (d : ℝ) * (d * u / n) ^ 3 = (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * u ^ 3 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

theorem sl_id4 (hn : 0 < n) (u : ℝ) :
    (d : ℝ) * (d * u / n) ^ 4 = (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 3 * u ^ 4 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- `d v*/n = δ/(a² (κτ_H²)³)` for `v* = δn⁴/(d⁵(a dτ_H³)²)`. -/
theorem sl_idvs (hn : 0 < n) (hd : 0 < d) {δ a u vs : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hvs : vs = δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (a * (d * (d * u / n) ^ 3)) ^ 2)) :
    d * vs / n = δ / (a ^ 2 * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * u ^ 2) ^ 3) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hvs]; field_simp

/-- `n/(d v_l) = u_H/(u_L (d v*/n))` for `v_l = v* τ_L/τ_H`. -/
theorem sl_idvl (hn : 0 < n) (hd : 0 < d) {vs uL uH : ℝ} (hvs : 0 < vs) (huL : 0 < uL)
    (huH : 0 < uH) :
    (n : ℝ) / (d * (vs * ((d * uL / n) / (d * uH / n)))) = uH / (uL * (d * vs / n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

theorem sl_idvl' (hn : 0 < n) (hd : 0 < d) {vs uL uH m R : ℝ} (hvs : 0 < vs) (huL : 0 < uL)
    (huH : 0 < uH) (hm : 0 < m) :
    R / (m * (vs * ((d * uL / n) / (d * uH / n)))) =
      R * uH * ((d : ℝ) / n) / (m * uL * (d * vs / n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

theorem sl_idA1 (hn : 0 < n) (hd : 0 < d) {vs uL uH k K₀ : ℝ} (hvs : 0 < vs) (huL : 0 < uL)
    (huH : 0 < uH) (hK₀ : 0 < K₀) :
    (d : ℝ) / n * ((k * (d * uL / n)) ^ 2 * (1 / K₀ * (d * (vs * ((d * uL / n) / (d * uH / n)))))) =
      k ^ 2 * ((d : ℝ) / n) * ((d : ℝ) ^ 2 / n) * uL ^ 3 * (d * vs / n) / (uH * K₀) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

theorem sl_idA3 (hn : 0 < n) (hd : 0 < d) {vs uL uH k K₀ : ℝ} (hvs : 0 < vs) (huL : 0 < uL)
    (huH : 0 < uH) (hK₀ : 0 < K₀) :
    (d : ℝ) / n * (k ^ 3 * (d * uL / n) ^ 3 * (1 / K₀ * (d * (vs * ((d * uL / n) / (d * uH / n)))))) =
      k ^ 3 * ((d : ℝ) / n) ^ 2 * ((d : ℝ) ^ 2 / n) * uL ^ 4 * (d * vs / n) / (uH * K₀) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

/-- The point bounds of the small/large construction. -/
theorem sl_geom (hn : 0 < n) (hd : 0 < d) {pl ph κl κh sH UH sL tL uH uL δ k : ℝ}
    (hpl : 0 < pl) (hplo : pl ≤ (d : ℝ) / n) (hphi : (d : ℝ) / n ≤ ph)
    (hκl : 0 < κl) (hκlo : κl ≤ (d : ℝ) ^ 2 / n) (hκhi : (d : ℝ) ^ 2 / n ≤ κh)
    (hsH : 0 < sH) (huH1 : sH ≤ uH) (huH2 : uH ≤ UH) (hsL : 0 < sL) (huL1 : sL ≤ uL)
    (huL2 : uL ≤ tL) (_hδ : 0 < δ) (_hk : 0 < k) :
    κl * pl * sH ^ 2 ≤ (d : ℝ) * (d * uH / n) ^ 2 ∧
    κl * pl ^ 2 * sH ^ 3 ≤ (d : ℝ) * (d * uH / n) ^ 3 ∧
    (d : ℝ) * (d * uH / n) ^ 3 ≤ κh * ph ^ 2 * UH ^ 3 ∧
    κl * pl ^ 3 * sH ^ 4 ≤ (d : ℝ) * (d * uH / n) ^ 4 ∧
    (d : ℝ) * (d * uH / n) ^ 4 ≤ κh * ph ^ 3 * UH ^ 4 ∧
    (d : ℝ) * (d * uL / n) ^ 4 ≤ κh * ph ^ 3 * tL ^ 4 ∧
    κl * pl ^ 2 * sH ^ 2 ≤ (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2 ∧
    (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2 ≤ κh * ph ^ 2 * UH ^ 2 := by
  have huH : 0 < uH := lt_of_lt_of_le hsH huH1
  have huL : 0 < uL := lt_of_lt_of_le hsL huL1
  have hp0 : 0 ≤ (d : ℝ) / n := hpl.le.trans hplo
  have hκ0 : 0 ≤ (d : ℝ) ^ 2 / n := hκl.le.trans hκlo
  rw [sl_id2 hn, sl_id3 hn, sl_id4 hn, sl_id4 hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul (mul_le_mul hκlo hplo hpl.le hκ0) (pow_le_pow_left₀ hsH.le huH1 2)
      (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul hκlo (pow_le_pow_left₀ hpl.le hplo 2) (by positivity) hκ0)
      (pow_le_pow_left₀ hsH.le huH1 3) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul hκhi (pow_le_pow_left₀ hp0 hphi 2) (by positivity)
      (hκ0.trans hκhi)) (pow_le_pow_left₀ huH.le huH2 3) (by positivity)
      (mul_nonneg (hκ0.trans hκhi) (pow_nonneg (hp0.trans hphi) 2))
  · exact mul_le_mul (mul_le_mul hκlo (pow_le_pow_left₀ hpl.le hplo 3) (by positivity) hκ0)
      (pow_le_pow_left₀ hsH.le huH1 4) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul hκhi (pow_le_pow_left₀ hp0 hphi 3) (by positivity)
      (hκ0.trans hκhi)) (pow_le_pow_left₀ huH.le huH2 4) (by positivity)
      (mul_nonneg (hκ0.trans hκhi) (pow_nonneg (hp0.trans hphi) 3))
  · exact mul_le_mul (mul_le_mul hκhi (pow_le_pow_left₀ hp0 hphi 3) (by positivity)
      (hκ0.trans hκhi)) (pow_le_pow_left₀ huL.le huL2 4) (by positivity)
      (mul_nonneg (hκ0.trans hκhi) (pow_nonneg (hp0.trans hphi) 3))
  · exact mul_le_mul (mul_le_mul hκlo (pow_le_pow_left₀ hpl.le hplo 2) (by positivity) hκ0)
      (pow_le_pow_left₀ hsH.le huH1 2) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul hκhi (pow_le_pow_left₀ hp0 hphi 2) (by positivity)
      (hκ0.trans hκhi)) (pow_le_pow_left₀ huH.le huH2 2) (by positivity)
      (mul_nonneg (hκ0.trans hκhi) (pow_nonneg (hp0.trans hphi) 2))

/-- The bounds on the targets of the small/large construction. -/
theorem sl_targets (hn : 0 < n) (hd : 0 < d) {pl ph κl κh sH UH sL uH uL δ k m R K₀ : ℝ}
    {vsLo vsHi : ℝ}
    (hpl : 0 < pl) (hplo : pl ≤ (d : ℝ) / n) (hphi : (d : ℝ) / n ≤ ph)
    (hκl : 0 < κl) (hκlo : κl ≤ (d : ℝ) ^ 2 / n) (hκhi : (d : ℝ) ^ 2 / n ≤ κh)
    (hsH : 0 < sH) (huH1 : sH ≤ uH) (huH2 : uH ≤ UH) (hsL : 0 < sL) (huL1 : sL ≤ uL)
    (hδ : 0 < δ) (hk : 0 < k) (hm : 0 < m) (hR : 0 ≤ R) (hK₀ : 0 < K₀)
    (hvsLo : vsLo = δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (81 * (d * (d * uH / n) ^ 3)) ^ 2))
    (hvsHi : vsHi = δ * (n : ℝ) ^ 4 /
      ((d : ℝ) ^ 5 * (k ^ 3 * (d * (d * uH / n) ^ 3) / 2) ^ 2)) :
    δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) ≤ d * vsLo / n ∧
    d * vsHi / n ≤ 4 * δ / (k ^ 6 * (κl * pl ^ 2 * sH ^ 2) ^ 3) ∧
    R / (m * (vsLo * ((d * uL / n) / (d * uH / n)))) ≤
      R * UH * ph * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) / (m * sL * δ) ∧
    (n : ℝ) / (d * (vsLo * ((d * uL / n) / (d * uH / n)))) ≤
      UH * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) / (sL * δ) ∧
    k ^ 2 * pl * κl * sL ^ 3 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) / (UH * K₀) ≤
      (d : ℝ) / n * ((k * (d * uL / n)) ^ 2 *
        (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n)))))) ∧
    k ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) / (UH * K₀) ≤
      (d : ℝ) / n * (k ^ 3 * (d * uL / n) ^ 3 *
        (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n)))))) := by
  have huH : 0 < uH := lt_of_lt_of_le hsH huH1
  have huL : 0 < uL := lt_of_lt_of_le hsL huL1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨-, -, -, -, -, -, g7, g8⟩ := sl_geom hn hd (tL := uL) hpl hplo hphi hκl hκlo hκhi hsH
    huH1 huH2 hsL huL1 le_rfl hδ hk
  have hZ0 : 0 < (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2 := by positivity
  have hZl0 : 0 < κl * pl ^ 2 * sH ^ 2 := by positivity
  have hvl := sl_idvs hn hd (by norm_num : (0 : ℝ) < 81) huH hvsLo
  have hvsLo0 : 0 < vsLo := by rw [hvsLo]; positivity
  have hdvs0 : 0 < d * vsLo / n := by positivity
  have hlo : δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) ≤ d * vsLo / n := by
    rw [hvl]
    exact div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ0.le g8 3) (by norm_num))
  have hlo0 : 0 < δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) := by
    have : 0 < κh * ph ^ 2 * UH ^ 2 := lt_of_lt_of_le hZ0 g8
    positivity
  have hp0 : 0 < (d : ℝ) / n := by positivity
  have hκ0 : 0 < (d : ℝ) ^ 2 / n := by positivity
  have hph : 0 < ph := lt_of_lt_of_le hp0 hphi
  have hUH : 0 < UH := lt_of_lt_of_le huH huH2
  have hZh : 0 < κh * ph ^ 2 * UH ^ 2 := lt_of_lt_of_le hZ0 g8
  have hX0 : 0 < 81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3 := mul_pos (by norm_num) (pow_pos hZh 3)
  have hUK : 0 ≤ UH * K₀ := (mul_pos hUH hK₀).le
  have hδX : δ ≤ (d * vsLo / n) * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) := by
    rw [div_le_iff₀ hX0] at hlo; linarith
  refine ⟨hlo, ?_, ?_, ?_, ?_, ?_⟩
  · have hvh := sl_idvs hn hd (a := k ^ 3 / 2) (vs := vsHi) (δ := δ) (by positivity) huH
      (by rw [hvsHi]; ring_nf)
    rw [hvh]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (κl * pl ^ 2 * sH ^ 2) ^ 3 ≤ ((d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2) ^ 3 :=
      pow_le_pow_left₀ hZl0.le g7 3
    have e : 4 * δ * ((k ^ 3 / 2) ^ 2 * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2) ^ 3) =
        δ * (k ^ 6 * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 2 * uH ^ 2) ^ 3) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hδ.le
  · rw [sl_idvl' hn hd hvsLo0 huL huH hm]
    rw [div_le_div_iff₀ (mul_pos (mul_pos hm huL) hdvs0) (mul_pos (mul_pos hm hsL) hδ)]
    have h1 : R * uH * ((d : ℝ) / n) ≤ R * UH * ph :=
      mul_le_mul (mul_le_mul_of_nonneg_left huH2 hR) hphi hp0.le (mul_nonneg hR hUH.le)
    have h2 : m * sL * δ ≤ m * uL * ((d * vsLo / n) * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left huL1 hm.le) hδX hδ.le (mul_pos hm huL).le
    calc R * uH * ((d : ℝ) / n) * (m * sL * δ) ≤
          R * UH * ph * (m * uL * ((d * vsLo / n) * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3))) :=
          mul_le_mul h1 h2 (mul_pos (mul_pos hm hsL) hδ).le
            (mul_nonneg (mul_nonneg hR hUH.le) hph.le)
      _ = R * UH * ph * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) * (m * uL * (d * vsLo / n)) := by
          ring
  · rw [sl_idvl hn hd hvsLo0 huL huH]
    rw [div_le_div_iff₀ (mul_pos huL hdvs0) (mul_pos hsL hδ)]
    have h2 : sL * δ ≤ uL * ((d * vsLo / n) * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) :=
      mul_le_mul huL1 hδX hδ.le huL.le
    calc uH * (sL * δ) ≤ UH * (uL * ((d * vsLo / n) * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3))) :=
          mul_le_mul huH2 h2 (mul_pos hsL hδ).le hUH.le
      _ = UH * (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3) * (uL * (d * vsLo / n)) := by ring
  · rw [sl_idA1 hn hd hvsLo0 huL huH hK₀]
    have h1 : k ^ 2 * pl * κl * sL ^ 3 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) ≤
        k ^ 2 * ((d : ℝ) / n) * ((d : ℝ) ^ 2 / n) * uL ^ 3 * (d * vsLo / n) := by
      have := pow_le_pow_left₀ hsL.le huL1 3
      gcongr
    calc k ^ 2 * pl * κl * sL ^ 3 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) / (UH * K₀) ≤
          k ^ 2 * ((d : ℝ) / n) * ((d : ℝ) ^ 2 / n) * uL ^ 3 * (d * vsLo / n) / (UH * K₀) :=
          div_le_div_of_nonneg_right h1 hUK
      _ ≤ k ^ 2 * ((d : ℝ) / n) * ((d : ℝ) ^ 2 / n) * uL ^ 3 * (d * vsLo / n) / (uH * K₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right huH2 hK₀.le)
  · rw [sl_idA3 hn hd hvsLo0 huL huH hK₀]
    have h1 : k ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) ≤
        k ^ 3 * ((d : ℝ) / n) ^ 2 * ((d : ℝ) ^ 2 / n) * uL ^ 4 * (d * vsLo / n) := by
      have := pow_le_pow_left₀ hsL.le huL1 4
      have := pow_le_pow_left₀ hpl.le hplo 2
      gcongr
    calc k ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / (81 ^ 2 * (κh * ph ^ 2 * UH ^ 2) ^ 3)) / (UH * K₀) ≤
          k ^ 3 * ((d : ℝ) / n) ^ 2 * ((d : ℝ) ^ 2 / n) * uL ^ 4 * (d * vsLo / n) / (UH * K₀) :=
          div_le_div_of_nonneg_right h1 hUK
      _ ≤ k ^ 3 * ((d : ℝ) / n) ^ 2 * ((d : ℝ) ^ 2 / n) * uL ^ 4 * (d * vsLo / n) / (uH * K₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right huH2 hK₀.le)

set_option maxHeartbeats 4000000 in
/-- **The numeric conditions of `slFinal`** from conditions on the bounds. -/
theorem sl_num (hn : 0 < n) (hd : 0 < d) {pl ph κl κh sH UH sL tL uH uL δ k m R K₀ K' P Q f₀
      CR c₁ cs kc KA SH Zl Zh Wl Wh X A1 A2 A3 A4 vsLo vsHi : ℝ}
    (hpl : 0 < pl) (hplo : pl ≤ (d : ℝ) / n) (hphi : (d : ℝ) / n ≤ ph)
    (hκl : 0 < κl) (hκlo : κl ≤ (d : ℝ) ^ 2 / n) (hκhi : (d : ℝ) ^ 2 / n ≤ κh)
    (hsH : 0 < sH) (huH1 : sH ≤ uH) (huH2 : uH ≤ UH) (hsL : 0 < sL) (huL1 : sL ≤ uL)
    (huL2 : uL ≤ tL) (hδ : 0 < δ) (hk : 0 < k) (hm : 0 < m) (hR : 0 ≤ R) (hK₀ : 0 < K₀)
    (hK' : 0 ≤ K') (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hf₀ : 0 ≤ f₀) (hCR : 0 ≤ CR) (hKA : 0 ≤ KA)
    (hvsLo : vsLo = δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (81 * (d * (d * uH / n) ^ 3)) ^ 2))
    (hvsHi : vsHi = δ * (n : ℝ) ^ 4 /
      ((d : ℝ) ^ 5 * (k ^ 3 * (d * (d * uH / n) ^ 3) / 2) ^ 2))
    (hZl : Zl = κl * pl ^ 2 * sH ^ 2) (hZh : Zh = κh * ph ^ 2 * UH ^ 2)
    (hWl : Wl = κl * pl ^ 2 * sH ^ 3) (hWh : Wh = κh * ph ^ 2 * UH ^ 3)
    (hX : X = 81 ^ 2 * Zh ^ 3)
    (hA1 : A1 = k ^ 2 * pl * κl * sL ^ 3 * (δ / X) / (UH * K₀))
    (hA2 : A2 = R * UH * ph * X / (m * sL * δ))
    (hA3 : A3 = k ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / X) / (UH * K₀))
    (hA4 : A4 = UH * X / (sL * δ))
    (S1 : ph * UH ≤ 1) (S2 : tL < sH)
    (S3 : P ^ 2 * (1 / (k ^ 2 * (κl * pl * sH ^ 2)) + 2 * (R * ((Q / k) ^ 2 * ph))) ≤
      (k ^ 2 / 12) ^ 2)
    (S4 : 4 / (k ^ 3 * Wl) + 8 * (R * ((Q / k) ^ 3 * ph)) + 162 * R * ph * (Q / k) ^ 3 * Wh / m ≤
      1 / 2)
    (S5 : 2 ≤ k ^ 3 * Wl) (S6 : 81 * ph * Wh ≤ 1) (S7 : 2 * R ≤ CR * (k ^ 3 * Wl))
    (S9 : 4 * δ < k ^ 6 * Zl ^ 3) (S10 : X ≤ m * δ)
    (S11 : 1 < f₀ * (κl * pl ^ 3 * sH ^ 4)) (S12 : Real.exp 1 * f₀ * (κh * ph ^ 3 * tL ^ 4) < 1)
    (S13 : P ^ 2 * (1 / A1 + 2 * ((Q / k) ^ 2 * (K' * (R * ph + A2)))) ≤ (k ^ 2 / 12) ^ 2)
    (S14 : 4 * (Real.exp 1 * f₀) * (ph * UH) ≤ k ^ 4 * (1 / K₀))
    (S15 : P ^ 2 * (1 / (A3 / 2) + 8 * ((Q / k) ^ 3 * (K' * (R * ph + A2)))) ≤
      ((k / 2) ^ 2 / 12) ^ 2)
    (S16 : 2 * P * (2 * ((2 * P / k ^ 2) ^ 3 *
      ((4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2)) * K₀ * A4))) / kc ^ 2 ≤ 1 / 2)
    (S17 : KA * (Q / k) ^ 3 * (K' * (1 + Real.exp 1 * f₀ * (κh * ph ^ 3 * UH ^ 4) / m)) ≤ 9 * m)
    (S18 : K₀ * SH ^ 2 * X ≤ δ * m ^ ((1 : ℝ) / 4)) (S19 : K₀ * SH ^ 2 * ph ^ 2 ≤ δ) :
    d * uH / n ≤ 1 ∧ d * uL / n < d * uH / n ∧
    P ^ 2 * (1 / (d * (k * (d * uH / n)) ^ 2) + 2 * (R * ((Q / k) ^ 2 * ((d : ℝ) / n)))) ≤
      (k ^ 2 / 12) ^ 2 ∧
    4 / (d * (k * (d * uH / n)) ^ 3) + 8 * (R * ((Q / k) ^ 3 * ((d : ℝ) / n))) +
      6 * R * ((d : ℝ) / n) * ((Q / k) ^ 3 * ((d : ℝ) / n)) * ((3 * (d * uH / n)) ^ 3 * n) / m ≤
      1 / 2 ∧
    1 ≤ k ^ 3 * (d * (d * uH / n) ^ 3) / 2 ∧ d * (81 * (d * (d * uH / n) ^ 3)) / n ≤ 1 ∧
    R ≤ CR * (k ^ 3 * (d * (d * uH / n) ^ 3) / 2) ∧
    vsHi < n / d ∧
    1 < f₀ * d * (d * uH / n) ^ 4 ∧ Real.exp 1 * f₀ * d * (d * uL / n) ^ 4 < 1 ∧
    P ^ 2 * (1 / ((d : ℝ) / n * ((k * (d * uL / n)) ^ 2 *
      (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) +
        2 * (R * ((Q / k) ^ 2 * (K' * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n))))))))) ≤ (k ^ 2 / 12) ^ 2 ∧
    4 * (Real.exp 1 * f₀) * (d * uH / n) ≤ k ^ 4 * (1 / K₀) ∧
    P ^ 2 * (1 / ((d : ℝ) / n * (k ^ 3 * (d * uL / n) ^ 3 *
      (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n)))))) / 2) +
        2 * (4 * (R * ((Q / k) ^ 3 * (K' * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n)))))))))) ≤
        ((k / 2) ^ 2 / 12) ^ 2 ∧
    2 * P * (2 * ((2 * P / k ^ 2) ^ 3 *
      ((4 * n / (m ^ 2 * c₁ ^ 2) + 4 * n / (m ^ 2 * cs ^ 2)) * K₀ /
        (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) / kc ^ 2 ≤ 1 / 2 ∧
    KA * (Q / k) ^ 3 * (K' * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) ≤ 9 * m ∧
    d * vsHi / n ≤ 1 ∧ 1 ≤ m * (d * vsLo / n) ∧
    K₀ * (n * SH ^ 2) ≤ d * vsLo * m ^ ((1 : ℝ) / 4) ∧
    1 * K₀ * SH ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have huH : 0 < uH := lt_of_lt_of_le hsH huH1
  have huL : 0 < uL := lt_of_lt_of_le hsL huL1
  have hp0 : 0 < (d : ℝ) / n := by positivity
  have hph : 0 < ph := lt_of_lt_of_le hp0 hphi
  have hUH : 0 < UH := lt_of_lt_of_le huH huH2
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := sl_geom hn hd hpl hplo hphi hκl hκlo hκhi hsH huH1
    huH2 hsL huL1 huL2 hδ hk
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := sl_targets hn hd (uL := uL) (m := m) (R := R) hpl hplo hphi
    hκl hκlo hκhi hsH huH1 huH2 hsL huL1 hδ hk hm hR hK₀ hvsLo hvsHi
  rw [← hZh, ← hX] at t1 t3 t4 t5 t6
  rw [← hA2] at t3
  rw [← hA4] at t4
  rw [← hA1] at t5
  rw [← hA3] at t6
  rw [← hZl] at t2
  rw [← hWl] at g2
  rw [← hWh] at g3
  have hκh : 0 < κh := lt_of_lt_of_le hκl (hκlo.trans hκhi)
  have hZh0 : 0 < Zh := by rw [hZh]; exact mul_pos (mul_pos hκh (pow_pos hph 2)) (pow_pos hUH 2)
  have hZl0 : 0 < Zl := by rw [hZl]; exact mul_pos (mul_pos hκl (pow_pos hpl 2)) (pow_pos hsH 2)
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (by norm_num) (pow_pos hZh0 3)
  have hWl0 : 0 < Wl := by rw [hWl]; exact mul_pos (mul_pos hκl (pow_pos hpl 2)) (pow_pos hsH 3)
  have hW0 : 0 ≤ (d : ℝ) * (d * uH / n) ^ 3 := (lt_of_lt_of_le hWl0 g2).le
  have hef : 0 ≤ Real.exp 1 * f₀ := mul_nonneg (Real.exp_pos 1).le hf₀
  have hA10 : 0 < A1 := by
    rw [hA1]; exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hk 2) hpl) hκl)
      (pow_pos hsL 3)) (div_pos hδ hX0)) (mul_pos hUH hK₀)
  have hA30 : 0 < A3 := by
    rw [hA3]; exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hk 3) (pow_pos hpl 2))
      hκl) (pow_pos hsL 4)) (div_pos hδ hX0)) (mul_pos hUH hK₀)
  have hτH : d * uH / n = (d : ℝ) / n * uH := by ring
  have hτHle : d * uH / n ≤ ph * UH := by
    rw [hτH]; exact mul_le_mul hphi huH2 huH.le hph.le
  have hQk : 0 ≤ Q / k := div_nonneg hQ hk.le
  have hvsLo0 : 0 < vsLo := by rw [hvsLo]; positivity
  have hvl0 : 0 < vsLo * ((d * uL / n) / (d * uH / n)) := by positivity
  -- the parts
  have p1 : d * uH / n ≤ 1 := hτHle.trans S1
  have p2 : d * uL / n < d * uH / n := by
    have : uL < uH := lt_of_le_of_lt huL2 (lt_of_lt_of_le S2 huH1)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this hdR) hnR
  have p3 : P ^ 2 * (1 / (d * (k * (d * uH / n)) ^ 2) + 2 * (R * ((Q / k) ^ 2 * ((d : ℝ) / n)))) ≤
      (k ^ 2 / 12) ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg P)) S3
    · rw [show (d : ℝ) * (k * (d * uH / n)) ^ 2 = k ^ 2 * (d * (d * uH / n) ^ 2) by ring]
      exact one_div_le_one_div_of_le (mul_pos (pow_pos hk 2) (mul_pos (mul_pos hκl hpl)
        (pow_pos hsH 2))) (mul_le_mul_of_nonneg_left g1 (pow_nonneg hk.le 2))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hphi (pow_nonneg hQk 2)) hR) (by norm_num)
  have p4 : 4 / (d * (k * (d * uH / n)) ^ 3) + 8 * (R * ((Q / k) ^ 3 * ((d : ℝ) / n))) +
      6 * R * ((d : ℝ) / n) * ((Q / k) ^ 3 * ((d : ℝ) / n)) * ((3 * (d * uH / n)) ^ 3 * n) / m ≤
      1 / 2 := by
    have e1 : (d : ℝ) * (k * (d * uH / n)) ^ 3 = k ^ 3 * (d * (d * uH / n) ^ 3) := by ring
    have e2 : 6 * R * ((d : ℝ) / n) * ((Q / k) ^ 3 * ((d : ℝ) / n)) * ((3 * (d * uH / n)) ^ 3 * n) /
        m = 162 * R * ((d : ℝ) / n) * (Q / k) ^ 3 * (d * (d * uH / n) ^ 3) / m := by
      field_simp; ring
    rw [e1, e2]
    refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) S4
    · exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos hk 3) hWl0)
        (mul_le_mul_of_nonneg_left g2 (pow_nonneg hk.le 3))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hphi (pow_nonneg hQk 3)) hR) (by norm_num)
    · refine div_le_div_of_nonneg_right ?_ hm.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi
        (mul_nonneg (by norm_num) hR)) (pow_nonneg hQk 3)) g3 hW0
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) hph.le) (pow_nonneg hQk 3))
  have p5 : 1 ≤ k ^ 3 * (d * (d * uH / n) ^ 3) / 2 := by
    have := mul_le_mul_of_nonneg_left g2 (pow_nonneg hk.le 3)
    linarith
  have p6 : d * (81 * (d * (d * uH / n) ^ 3)) / n ≤ 1 := by
    rw [show (d : ℝ) * (81 * (d * (d * uH / n) ^ 3)) / n =
      81 * ((d : ℝ) / n) * (d * (d * uH / n) ^ 3) by ring]
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hphi (by norm_num)) g3 hW0
      (mul_pos (by norm_num) hph).le) S6
  have p7 : R ≤ CR * (k ^ 3 * (d * (d * uH / n) ^ 3) / 2) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g2 (pow_nonneg hk.le 3)) hCR
    linarith
  have hdvsHi : d * vsHi / n < 1 := by
    refine lt_of_le_of_lt t2 ?_
    rw [div_lt_one (mul_pos (pow_pos hk 6) (pow_pos hZl0 3))]; exact S9
  have p8 : vsHi < n / d := by
    rw [lt_div_iff₀ hdR]
    have := hdvsHi
    rw [div_lt_one hnR] at this
    linarith
  have p9 : 1 < f₀ * d * (d * uH / n) ^ 4 := by
    rw [mul_assoc]; exact lt_of_lt_of_le S11 (mul_le_mul_of_nonneg_left g4 hf₀)
  have p10 : Real.exp 1 * f₀ * d * (d * uL / n) ^ 4 < 1 := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left g6 hef) S12
  have hR1 : ∀ q : ℝ, 0 ≤ q → R * (q * (K' * ((d : ℝ) / n +
      1 / (m * (vsLo * ((d * uL / n) / (d * uH / n))))))) ≤ q * (K' * (R * ph + A2)) := by
    intro q hq
    rw [show R * (q * (K' * ((d : ℝ) / n + 1 / (m * (vsLo * ((d * uL / n) / (d * uH / n))))))) =
      q * (K' * (R * ((d : ℝ) / n) + R / (m * (vsLo * ((d * uL / n) / (d * uH / n)))))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hphi hR) t3) hK') hq
  have p11 : P ^ 2 * (1 / ((d : ℝ) / n * ((k * (d * uL / n)) ^ 2 *
      (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) +
        2 * (R * ((Q / k) ^ 2 * (K' * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n))))))))) ≤ (k ^ 2 / 12) ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg P)) S13
    · exact one_div_le_one_div_of_le hA10 t5
    · exact mul_le_mul_of_nonneg_left (hR1 _ (pow_nonneg hQk 2)) (by norm_num)
  have p12 : 4 * (Real.exp 1 * f₀) * (d * uH / n) ≤ k ^ 4 * (1 / K₀) :=
    le_trans (mul_le_mul_of_nonneg_left hτHle (mul_nonneg (by norm_num) hef)) S14
  have p13 : P ^ 2 * (1 / ((d : ℝ) / n * (k ^ 3 * (d * uL / n) ^ 3 *
      (1 / K₀ * (d * (vsLo * ((d * uL / n) / (d * uH / n)))))) / 2) +
        2 * (4 * (R * ((Q / k) ^ 3 * (K' * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n)))))))))) ≤
        ((k / 2) ^ 2 / 12) ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg P)) S15
    · exact one_div_le_one_div_of_le (by positivity)
        (div_le_div_of_nonneg_right t6 (by norm_num : (0 : ℝ) ≤ 2))
    · have := hR1 _ (pow_nonneg hQk 3)
      linarith
  have p14 : 2 * P * (2 * ((2 * P / k ^ 2) ^ 3 *
      ((4 * n / (m ^ 2 * c₁ ^ 2) + 4 * n / (m ^ 2 * cs ^ 2)) * K₀ /
        (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) / kc ^ 2 ≤ 1 / 2 := by
    refine le_trans ?_ S16
    rw [show (4 * n / (m ^ 2 * c₁ ^ 2) + 4 * n / (m ^ 2 * cs ^ 2)) * K₀ /
        (d * (vsLo * ((d * uL / n) / (d * uH / n)))) =
      (4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2)) * K₀ *
        ((n : ℝ) / (d * (vsLo * ((d * uL / n) / (d * uH / n))))) by ring]
    have hB0 : 0 ≤ (4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2)) * K₀ :=
      mul_nonneg (by positivity) hK₀.le
    have hP3 : 0 ≤ (2 * P / k ^ 2) ^ 3 :=
      pow_nonneg (div_nonneg (mul_nonneg (by norm_num) hP) (pow_pos hk 2).le) 3
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t4 hB0) hP3)
      (by norm_num)) (mul_nonneg (by norm_num) hP)) (sq_nonneg _)
  have p15 : KA * (Q / k) ^ 3 * (K' * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) ≤
      9 * m := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g5 hef)
        hm.le) 1) hK') (mul_nonneg hKA (pow_nonneg hQk 3))) S17
  have p16 : d * vsHi / n ≤ 1 := hdvsHi.le
  have p17 : 1 ≤ m * (d * vsLo / n) := by
    have h1 : 1 ≤ m * (δ / X) := by rw [mul_div_assoc', le_div_iff₀ hX0]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left t1 hm.le)
  have p18 : K₀ * (n * SH ^ 2) ≤ d * vsLo * m ^ ((1 : ℝ) / 4) := by
    have h1 : K₀ * SH ^ 2 ≤ δ / X * m ^ ((1 : ℝ) / 4) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hX0]; exact S18
    have h2 : K₀ * SH ^ 2 ≤ d * vsLo / n * m ^ ((1 : ℝ) / 4) :=
      h1.trans (mul_le_mul_of_nonneg_right t1 (by positivity))
    have e : d * vsLo * m ^ ((1 : ℝ) / 4) = n * (d * vsLo / n * m ^ ((1 : ℝ) / 4)) := by
      field_simp
    rw [e, show K₀ * (n * SH ^ 2) = n * (K₀ * SH ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left h2 hnR.le
  have p19 : 1 * K₀ * SH ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2 := by
    have h1 : 1 / ph ≤ (n : ℝ) / d := by
      rw [div_le_div_iff₀ hph hdR, one_mul]
      rw [div_le_iff₀ hnR] at hphi; linarith
    have h2 : (1 / ph) ^ 2 ≤ ((n : ℝ) / d) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : K₀ * SH ^ 2 ≤ δ * (1 / ph) ^ 2 := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]; exact S19
    rw [one_mul]; exact h3.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19⟩

end SLNum

end WLUpper
