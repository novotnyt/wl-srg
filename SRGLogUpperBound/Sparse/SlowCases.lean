/-
# The slow balanced regime: the small/large case

`sl_case_core`: the small/large alternative (`φ̄ < c_φ/k₀`), with all numeric conditions verified
for `Y = m^{1/4000}` above an explicit threshold (`sY₀`), and an explicit bound on the number of
defining vertices (at most `A log m + B` by `vis_sl`, `SlowVis.lean`). The one-step alternative
(`φ̄ ≥ c_φ/k₀`) is `one_case_core` (`SlowOneCase.lean`).
-/
import SRGLogUpperBound.Sparse.SlowFinal

open Finset

namespace WLUpper

namespace YReg

variable {Y m R C₀ : ℝ} (H : YReg Y m R C₀)
include H

/-- `k₁ ≤ K Yᵃ`. -/
theorem k1_le {Cj γ s k₁ KG Kr : ℝ} {a : ℕ} (hCj : 0 ≤ Cj) (hs : 0 < s) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ KG * Y ^ a) (hRs : R / s ≤ Kr * Y ^ a) (_h4 : 4 ≤ a)
    (hk : k₁ ≤ Cj * (γ * s + R) / s + 2) : k₁ ≤ (Cj * (KG + Kr) + 2) * Y ^ a := by
  have hY := H.Y0; have hR := H.R0
  have e : Cj * (γ * s + R) / s = Cj * (γ + R / s) := by field_simp
  rw [e] at hk
  have hYa : 1 ≤ Y ^ a := one_le_pow₀ H.Y1
  calc k₁ ≤ Cj * (γ + R / s) + 2 := hk
    _ ≤ Cj * (KG * Y ^ a + Kr * Y ^ a) + 2 * Y ^ a := by gcongr; linarith
    _ = (Cj * (KG + Kr) + 2) * Y ^ a := by ring

/-- `slowB R C₀ γ s ≤ (3 K_R A₀ + K₂ K_G K_s A₀) M Y⁴` for `R ≤ K_R M`, `s ≤ K_s M`. -/
theorem slowB_le {γ s M KG KR Ks : ℝ} (hC : 0 ≤ C₀) (hγ0 : 0 ≤ γ) (hγ : γ ≤ KG * Y ^ 4)
    (hs0 : 0 ≤ s) (hs : s ≤ Ks * M) (hRM : R ≤ KR * M) (_hM : 0 ≤ M) (_hKs : 0 ≤ Ks) :
    slowB R C₀ γ s ≤ (3 * KR * slowA₀ + sK2 C₀ * KG * Ks * slowA₀) * M * Y ^ 4 := by
  have hY := H.Y0; have hR1 := H.R1'
  have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ H.Y1
  have hK2 : 0 ≤ sK2 C₀ := by unfold sK2; positivity
  have hA : 0 < slowA₀ := by unfold slowA₀; norm_num
  have hKG := Kpow_nonneg hY hγ0 hγ
  unfold slowB
  have h1 : (1 + 2 * R) * slowA₀ ≤ 3 * KR * slowA₀ * M * Y ^ 4 := by
    have : 1 + 2 * R ≤ 3 * (KR * M) := by linarith
    have hKRM : 0 ≤ KR * M := by linarith
    calc (1 + 2 * R) * slowA₀ ≤ 3 * (KR * M) * slowA₀ := by gcongr
      _ = 3 * KR * slowA₀ * M * 1 := by ring
      _ ≤ 3 * KR * slowA₀ * M * Y ^ 4 := by
          have : 0 ≤ 3 * KR * slowA₀ * M := by
            have : 3 * KR * slowA₀ * M = 3 * slowA₀ * (KR * M) := by ring
            rw [this]; positivity
          gcongr
  have h2 : 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * γ * s * slowA₀ ≤
      sK2 C₀ * KG * Ks * slowA₀ * M * Y ^ 4 := by
    have e : 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * γ * s * slowA₀ = sK2 C₀ * γ * s * slowA₀ := by
      unfold sK2; ring
    rw [e]
    calc sK2 C₀ * γ * s * slowA₀ ≤ sK2 C₀ * (KG * Y ^ 4) * (Ks * M) * slowA₀ := by gcongr
      _ = sK2 C₀ * KG * Ks * slowA₀ * M * Y ^ 4 := by ring
  linarith

/-- The pair bound of the large sample. -/
theorem QH_le {k₀ k₁ Λk Λ BH KBH K1 d₀ : ℝ} (hk₀0 : 0 ≤ k₀) (hk₀ : k₀ ≤ 8001 * Y) (hΛk0 : 0 ≤ Λk)
    (hΛk : Λk ≤ Λ * Y ^ 4) (hB0 : 0 ≤ BH) (hB : BH ≤ KBH * m * Y ^ 4) (hk₁0 : 0 < k₁)
    (hk₁ : k₁ ≤ K1 * Y ^ 4) (hd₀ : 0 < d₀) :
    2 * ((k₀ + 1) * Λk * BH) / (1 / (k₀ * k₁) * (d₀ * m)) ≤
      2 * 8002 * Λ * KBH * 8001 * K1 / d₀ * Y ^ 26 := by
  have hY := H.Y0; have hm := H.m0; have hY1 := H.Y1
  rcases eq_or_lt_of_le hk₀0 with h0 | h0
  · rw [← h0]; simp only [zero_mul, div_zero]
    have hΛ : 0 ≤ Λ := Kpow_nonneg hY hΛk0 hΛk
    have hK : 0 ≤ KBH := by
      by_contra hc; push Not at hc
      have : KBH * m * Y ^ 4 < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hm) (by positivity)
      linarith
    have hK1 : 0 ≤ K1 := Kpow_nonneg hY hk₁0.le hk₁
    positivity
  have e : 2 * ((k₀ + 1) * Λk * BH) / (1 / (k₀ * k₁) * (d₀ * m)) =
      2 * (k₀ + 1) * Λk * (BH / m) * k₀ * k₁ / d₀ := by field_simp
  rw [e]
  have hBm : BH / m ≤ KBH * Y ^ 4 := by rw [div_le_iff₀ hm]; linarith
  have hk1 : k₀ + 1 ≤ 8002 * Y := by linarith
  have hBm0 : 0 ≤ BH / m := by positivity
  have hY14 : Y ^ 14 ≤ Y ^ 26 := pow_le_pow_right₀ hY1 (by norm_num)
  have hΛ : 0 ≤ Λ := Kpow_nonneg hY hΛk0 hΛk
  have hK : 0 ≤ KBH := Kpow_nonneg hY hBm0 hBm
  have hK1 : 0 ≤ K1 := Kpow_nonneg hY hk₁0.le hk₁
  calc 2 * (k₀ + 1) * Λk * (BH / m) * k₀ * k₁ / d₀ ≤
        2 * (8002 * Y) * (Λ * Y ^ 4) * (KBH * Y ^ 4) * (8001 * Y) * (K1 * Y ^ 4) / d₀ := by
        gcongr
    _ = 2 * 8002 * Λ * KBH * 8001 * K1 / d₀ * Y ^ 14 := by ring
    _ ≤ 2 * 8002 * Λ * KBH * 8001 * K1 / d₀ * Y ^ 26 := by gcongr

/-- The pair bound of the small sample. -/
theorem QL_le {k₀ k₁ Λk Λ BL KBL K1 c₂ sL : ℝ} (hk₀0 : 0 ≤ k₀) (hk₀ : k₀ ≤ 8001 * Y)
    (hΛk0 : 0 ≤ Λk) (hΛk : Λk ≤ Λ * Y ^ 4) (hB0 : 0 ≤ BL) (hB : BL ≤ KBL * R * Y ^ 4)
    (hk₁0 : 0 < k₁) (hk₁ : k₁ ≤ K1 * Y ^ 8) (hc₂ : 0 < c₂) (hsL0 : 0 < sL)
    (hsL : c₂ * R / (4 * Y ^ 8) ≤ sL) :
    2 * ((k₀ + 1) * Λk * BL) / (1 / (2 * (k₀ * k₁)) * sL) ≤
      2 * 8002 * Λ * KBL * 2 * 8001 * K1 * 4 / c₂ * Y ^ 26 := by
  have hY := H.Y0; have hR := H.R0; have hY1 := H.Y1
  have hΛ : 0 ≤ Λ := Kpow_nonneg hY hΛk0 hΛk
  have hK1 : 0 ≤ K1 := Kpow_nonneg hY hk₁0.le hk₁
  have hBR : BL / R ≤ KBL * Y ^ 4 := by rw [div_le_iff₀ hR]; linarith
  have hBR0 : 0 ≤ BL / R := by positivity
  have hK : 0 ≤ KBL := Kpow_nonneg hY hBR0 hBR
  have e : 2 * ((k₀ + 1) * Λk * BL) / (1 / (2 * (k₀ * k₁)) * sL) =
      2 * (k₀ + 1) * Λk * (BL / R) * 2 * k₀ * k₁ * (R / sL) := by
    rcases eq_or_lt_of_le hk₀0 with h0 | h0
    · rw [← h0]; simp
    field_simp
  rw [e]
  have hRs : R / sL ≤ 4 * Y ^ 8 / c₂ := by
    rw [div_le_div_iff₀ hsL0 hc₂]
    rw [div_le_iff₀ (by positivity)] at hsL
    linarith
  have hk1 : k₀ + 1 ≤ 8002 * Y := by linarith
  calc 2 * (k₀ + 1) * Λk * (BL / R) * 2 * k₀ * k₁ * (R / sL) ≤
        2 * (8002 * Y) * (Λ * Y ^ 4) * (KBL * Y ^ 4) * 2 * (8001 * Y) * (K1 * Y ^ 8) *
          (4 * Y ^ 8 / c₂) := by gcongr
    _ = 2 * 8002 * Λ * KBL * 2 * 8001 * K1 * 4 / c₂ * Y ^ 26 := by field_simp

/-- `U_H = C_j(γ d₀m + R) ≤ C_j(K_G d₀ + C₀) m Y⁴`. -/
theorem UH_le {Cj γ KG d₀ : ℝ} (hCj : 0 ≤ Cj) (hγ0 : 0 ≤ γ) (hγ : γ ≤ KG * Y ^ 4) (hd₀ : 0 < d₀) :
    Cj * (γ * (d₀ * m) + R) ≤ Cj * (KG * d₀ + C₀) * m * Y ^ 4 := by
  have hY := H.Y0; have hm := H.m0; have hC := H.C₀1
  have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ H.Y1
  have hKG := Kpow_nonneg hY hγ0 hγ
  have h1 : γ * (d₀ * m) ≤ KG * d₀ * m * Y ^ 4 := by
    calc γ * (d₀ * m) ≤ KG * Y ^ 4 * (d₀ * m) := by gcongr
      _ = KG * d₀ * m * Y ^ 4 := by ring
  have h2 : R ≤ C₀ * m * Y ^ 4 := by
    have := H.R2
    have : C₀ * m ≤ C₀ * m * Y ^ 4 := le_mul_of_one_le_right (by positivity) hY4
    linarith
  calc Cj * (γ * (d₀ * m) + R) ≤ Cj * (KG * d₀ * m * Y ^ 4 + C₀ * m * Y ^ 4) := by gcongr
    _ = Cj * (KG * d₀ + C₀) * m * Y ^ 4 := by ring

end YReg

section SLCase

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ b₀ : ℝ} [Nonempty V]

set_option maxHeartbeats 16000000 in
open Classical in
/-- **The small/large case** with all numeric conditions verified. -/
theorem sl_case_core (H : SlowReg G n d ℓ μ m R C₀ b₀ (1 / 1000)) (hC₀ : 8 ≤ C₀) (hn2 : 2 ≤ n)
    {Y δ : ℝ} (hYR : YReg Y m R C₀) (hm4 : m ^ ((1 : ℝ) / 4) = Y ^ 1000)
    (hlogn : Real.log n ≤ 40000 * Y) (hδ : 0 < δ)
    (hδS : 4 * δ < sk C₀ b₀ ^ 6 * (sd₀ C₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3)
    (hjq : (sj C₀ b₀ : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀Y : (k₀ : ℝ) ≤ 8001 * Y)
    (hΛk : slowΛ C₀ b₀ ^ k₀ ≤ slowΛ C₀ b₀ * Y ^ 4)
    (hstop : m ≤ (gamJ n d (sj C₀ b₀) / 40) ^ k₀)
    (hφ : (∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m (se₀ C₀ b₀ * R) z) / n < scφ / k₀)
    (hY : sY₀ C₀ b₀ δ ≤ Y) :
    ∃ D : Distr V, AdmDistr G n d δ (sC C₀ b₀) (1 / 4) m R D ∧ ∀ T, 0 < D.w T →
      ∃ S' : Finset V, (#S' : ℝ) ≤
        (Real.log (81 ^ 2 * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 *
            (sCj C₀ b₀ * (gamJ n d (sj C₀ b₀) * (sd₀ C₀ * m) + R)) ^ 2) ^ 3 / δ) +
          Real.log (sCj C₀ b₀ * (gamJ n d (sj C₀ b₀) * (sd₀ C₀ * m) + R) /
            (sc₂ C₀ b₀ * R / (1 + m / R) ^ 2)) + 3) *
          (3 * ((1 + 2 * sj C₀ b₀ * k₀ : ℕ) : ℝ) + ⌈4 * (Real.exp 1 * sf₀ C₀ b₀) /
            (keepC (sk C₀ b₀ / 2) * sk C₀ b₀ ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ *
              ((1 + 2 * sj C₀ b₀ * k₀ : ℕ) : ℝ)) +
          2 * (3 * ((1 + 2 * sj C₀ b₀ * k₀ : ℕ) : ℝ) + 1) ∧ Vis G S' T := by
  have hb₀ := H.b₀_ge
  simp only [sY₀, max_le_iff] at hY
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
    y20, y21⟩ := hY
  have hY1 := hYR.Y1; have hY0 := hYR.Y0; have hm0 := hYR.m0; have hR0 := hYR.R0
  have hR1 := hYR.R1'
  have hC0 : 0 < C₀ := by linarith
  have hb0 : 0 < b₀ := by linarith
  have hmY : Y ≤ m := by
    rw [hYR.mY]; calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4000 := pow_le_pow_right₀ hY1 (by norm_num)
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR0]; exact hYR.g
  have hg0 : 0 ≤ m / R := by positivity
  -- the constants
  have hsk := sk_pos hC₀ hb₀
  have hsd₀ := sd₀_pos hC₀
  have hc₂ := sc₂_pos hC₀ hb₀
  have he₀ := se₀_pos hC₀ hb₀
  have hCj := sCj_pos hC₀ hb₀
  have hΛ1 := sΛ_ge (C₀ := C₀) hb₀
  have hjpos := sj_pos hC₀ hb₀
  have hjR : (1 : ℝ) ≤ sj C₀ b₀ := by exact_mod_cast hjpos
  have hA₀ : 0 < slowA₀ := by unfold slowA₀; norm_num
  have hk₀R : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  -- `γ`
  obtain ⟨hγ80, hγ2, hγΛ, hγg, hγhi⟩ := slow_gam_sj H hC₀ hjq
  set γ := gamJ n d (sj C₀ b₀) with hγdef
  have hγ0 : 0 ≤ γ := by linarith
  have hγY : γ ≤ sKG C₀ b₀ * Y ^ 4 := by
    unfold sKG
    calc γ ≤ sj C₀ b₀ * (b₀ * C₀ * (m / R)) := hγhi
      _ ≤ sj C₀ b₀ * (b₀ * C₀ * Y ^ 4) := by gcongr
      _ = sj C₀ b₀ * b₀ * C₀ * Y ^ 4 := by ring
  -- the thresholds and the slow processes
  set sH := sd₀ C₀ * m with hsH
  set sL := sc₂ C₀ b₀ * R / (1 + m / R) ^ 2 with hsL
  set t := se₀ C₀ b₀ * R with ht
  obtain ⟨sL1, sL2, sL0⟩ := hYR.sL_bounds hc₂
  rw [← hsL] at sL1 sL2 sL0
  have hcE : 0 ≤ cEdge C₀ b₀ (sj C₀ b₀) := by unfold cEdge; positivity
  have hcJ : 0 ≤ cEJ C₀ b₀ := by unfold cEJ; positivity
  have hCjE : 10 * cEJ C₀ b₀ ≤ sCj C₀ b₀ := by unfold sCj; linarith
  have hCjE' : 10 * cEdge C₀ b₀ (sj C₀ b₀) ≤ sCj C₀ b₀ := by unfold sCj; linarith
  have hsHm : sH ≤ m / (30 * C₀) := le_of_eq (by rw [hsH]; unfold sd₀; field_simp)
  have hsH1 : 1 < sH := by
    rw [hsH]; unfold sd₀
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith
  have hsH0 : 0 < sH := by linarith
  have hsLm : sL ≤ m / (30 * C₀) := by
    have h1 : sc₂ C₀ b₀ ≤ 1 / (60 * C₀ ^ 2) := (sc₂_le hC₀ hb₀).trans (se₀_le1 (C₀ := C₀) (b₀ := b₀))
    calc sL ≤ sc₂ C₀ b₀ * R := sL2
      _ ≤ 1 / (60 * C₀ ^ 2) * (C₀ * m) := mul_le_mul h1 hYR.R2 hR0.le (by positivity)
      _ = m / (60 * C₀) := by field_simp
      _ ≤ m / (30 * C₀) := by
          apply div_le_div_of_nonneg_left hm0.le (by positivity); linarith
  have hsL1 : 1 < sL := by
    refine lt_of_lt_of_le ?_ sL1
    rw [lt_div_iff₀ (by positivity), one_mul]
    have h1 : Y ^ 8 * Y ^ 3988 ≤ R := by rw [← pow_add]; exact hYR.R1
    have h2 : 4 / sc₂ C₀ b₀ < Y ^ 3988 := by
      calc 4 / sc₂ C₀ b₀ < Y := by linarith
        _ = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ 3988 := pow_le_pow_right₀ hY1 (by norm_num)
    rw [div_lt_iff₀ hc₂] at h2
    nlinarith [pow_pos hY0 8]
  have HH := slow_hyp H hjpos hjq hγ80 hCjE hCjE' hsH1 hsHm
  have HL := slow_hyp H hjpos hjq hγ80 hCjE hCjE' hsL1 hsLm
  -- the levels
  obtain ⟨hk₁H1, hlevH, hk₁Hle⟩ := lev_facts (Cj := sCj C₀ b₀) (γ := γ) (R := R) hsH0
    (by positivity)
  obtain ⟨hk₁L1, hlevL, hk₁Lle⟩ := lev_facts (Cj := sCj C₀ b₀) (γ := γ) (R := R) sL0
    (by positivity)
  set k₁H := ⌈sCj C₀ b₀ * (γ * sH + R) / sH⌉₊ + 1 with hk₁H
  set k₁L := ⌈sCj C₀ b₀ * (γ * sL + R) / sL⌉₊ + 1 with hk₁L
  have hk₁HR : (1 : ℝ) ≤ k₁H := by exact_mod_cast hk₁H1
  have hk₁LR : (1 : ℝ) ≤ k₁L := by exact_mod_cast hk₁L1
  have hsHmm : sH ≤ m := hsHm.trans (div_le_self hm0.le (by linarith))
  have hsLmm : sL ≤ m := hsLm.trans (div_le_self hm0.le (by linarith))
  -- the overshoot
  have hover : 2 * k₀ * slowA₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n) +
      8 * cO C₀ b₀ * γ * sL / t ≤ 1 / 2 := by
    have h1 : 2 * k₀ * slowA₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n) ≤ 1 / 4 := by
      have : k₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n) ≤ scφ := by
        rw [lt_div_iff₀ (by positivity)] at hφ; linarith
      have e : 2 * k₀ * slowA₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n) =
          2 * slowA₀ * (k₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n)) := by ring
      rw [e]
      calc 2 * slowA₀ * (k₀ * ((∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m t z) / n)) ≤
            2 * slowA₀ * scφ := by gcongr
        _ = 1 / 4 := by unfold scφ; field_simp; ring
    have h2 : 8 * cO C₀ b₀ * γ * sL / t ≤ 1 / 4 := by
      have hcO := cO_pos hC₀ hb₀
      have hsp := sc₂_spec hC₀ hb₀
      have hgg : m / R / (1 + m / R) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have e : 8 * cO C₀ b₀ * γ * sL / t =
          8 * cO C₀ b₀ * γ * sc₂ C₀ b₀ / se₀ C₀ b₀ / (1 + m / R) ^ 2 := by
        rw [hsL, ht]; field_simp
      rw [e]
      have hγ' : γ ≤ sj C₀ b₀ * b₀ * C₀ * (m / R) := by
        calc γ ≤ sj C₀ b₀ * (b₀ * C₀ * (m / R)) := hγhi
          _ = sj C₀ b₀ * b₀ * C₀ * (m / R) := by ring
      calc 8 * cO C₀ b₀ * γ * sc₂ C₀ b₀ / se₀ C₀ b₀ / (1 + m / R) ^ 2 ≤
            8 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀ * (m / R)) * sc₂ C₀ b₀ / se₀ C₀ b₀ /
              (1 + m / R) ^ 2 := by gcongr
        _ = 8 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀) * sc₂ C₀ b₀ / se₀ C₀ b₀ *
              (m / R / (1 + m / R) ^ 2) := by ring
        _ ≤ 8 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀) * sc₂ C₀ b₀ / se₀ C₀ b₀ * 1 := by gcongr
        _ = 1 / 4 := by rw [mul_one, hsp]
    linarith
  -- the level bounds
  have hRsH : R / sH ≤ 30 * C₀ ^ 2 * Y ^ 4 := by
    rw [hsH]; unfold sd₀
    have e : R / (1 / (30 * C₀) * m) = 30 * C₀ * (R / m) := by field_simp
    rw [e]
    have h1 : R / m ≤ C₀ := hYR.Rm
    have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ hY1
    calc 30 * C₀ * (R / m) ≤ 30 * C₀ * C₀ := by gcongr
      _ = 30 * C₀ ^ 2 * 1 := by ring
      _ ≤ 30 * C₀ ^ 2 * Y ^ 4 := by gcongr
  have hk₁HY : (k₁H : ℝ) ≤ sK1H C₀ b₀ * Y ^ 4 :=
    le_of_le_of_eq (hYR.k1_le hCj.le hsH0 hγ0 hγY hRsH le_rfl hk₁Hle) (by unfold sK1H; ring)
  have hRsL : R / sL ≤ 4 / sc₂ C₀ b₀ * Y ^ 8 := by
    rw [div_le_iff₀ sL0]
    rw [div_le_iff₀ (by positivity)] at sL1
    have e : 4 / sc₂ C₀ b₀ * Y ^ 8 * sL = 4 * Y ^ 8 * sL / sc₂ C₀ b₀ := by ring
    rw [e, le_div_iff₀ hc₂]; linarith
  have hγY8 : γ ≤ sKG C₀ b₀ * Y ^ 8 := by
    have : 0 ≤ sKG C₀ b₀ := by unfold sKG; positivity
    exact hγY.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (by norm_num)) this)
  have hk₁LY : (k₁L : ℝ) ≤ sK1L C₀ b₀ * Y ^ 8 :=
    le_of_le_of_eq (hYR.k1_le hCj.le sL0 hγ0 hγY8 hRsL (by norm_num) hk₁Lle) (by unfold sK1L; ring)
  have hK1H0 : 0 ≤ sK1H C₀ b₀ := Kpow_nonneg hY0 (by linarith) hk₁HY
  have hK1L0 : 0 ≤ sK1L C₀ b₀ := Kpow_nonneg hY0 (by linarith) hk₁LY
  -- `PB`
  set PB : ℝ := 4 * slowA₀ * k₀ * (k₁H + k₁L) with hPBdef
  have hPB0 : 0 ≤ PB := by positivity
  have hPBY : PB ≤ sKP C₀ b₀ * Y ^ 9 := by
    have h1 : (k₁H : ℝ) + k₁L ≤ (sK1H C₀ b₀ + sK1L C₀ b₀) * Y ^ 8 := by
      have : Y ^ 4 ≤ Y ^ 8 := pow_le_pow_right₀ hY1 (by norm_num)
      have : sK1H C₀ b₀ * Y ^ 4 ≤ sK1H C₀ b₀ * Y ^ 8 := by gcongr
      nlinarith
    calc PB = 4 * slowA₀ * k₀ * (k₁H + k₁L) := rfl
      _ ≤ 4 * slowA₀ * (8001 * Y) * ((sK1H C₀ b₀ + sK1L C₀ b₀) * Y ^ 8) := by gcongr
      _ = sKP C₀ b₀ * Y ^ 9 := by unfold sKP; ring
  have hPBH : 2 * slowA₀ / (1 / ((k₀ : ℝ) * k₁H)) ≤ PB := by
    rw [div_div_eq_mul_div, div_one, hPBdef]; nlinarith
  have hPBL : 2 * slowA₀ / (1 / (2 * ((k₀ : ℝ) * k₁L))) ≤ PB := by
    rw [div_div_eq_mul_div, div_one, hPBdef]; nlinarith
  have hP1 : 1 ≤ PB := by
    rw [hPBdef]
    have : (1 : ℝ) ≤ 4 * slowA₀ := by unfold slowA₀; norm_num
    have h2 : (1 : ℝ) ≤ k₁H + k₁L := by linarith
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk₀R) h2
    linarith
  -- `QB`
  have hΛk0 : 0 ≤ slowΛ C₀ b₀ ^ k₀ := by positivity
  have hBH0 : 0 ≤ slowB R C₀ γ sH := slowB_nonneg hC0.le hR0.le hγ0 hsH0.le
  have hBL0 : 0 ≤ slowB R C₀ γ sL := slowB_nonneg hC0.le hR0.le hγ0 sL0.le
  have hBH : slowB R C₀ γ sH ≤ sKBH C₀ b₀ * m * Y ^ 4 :=
    le_of_le_of_eq (hYR.slowB_le (M := m) (KR := C₀) (Ks := sd₀ C₀) hC0.le hγ0 hγY hsH0.le
      le_rfl hYR.R2 hm0.le hsd₀.le) (by unfold sKBH; ring)
  have hBL : slowB R C₀ γ sL ≤ sKBL C₀ b₀ * R * Y ^ 4 :=
    le_of_le_of_eq (hYR.slowB_le (M := R) (KR := 1) (Ks := sc₂ C₀ b₀) hC0.le hγ0 hγY sL0.le
      sL2 (by linarith) hR0.le hc₂.le) (by unfold sKBL; ring)
  set QH : ℝ := 2 * ((k₀ + 1) * slowΛ C₀ b₀ ^ k₀ * slowB R C₀ γ sH) /
    (1 / ((k₀ : ℝ) * k₁H) * sH) with hQHdef
  set QL : ℝ := 2 * ((k₀ + 1) * slowΛ C₀ b₀ ^ k₀ * slowB R C₀ γ sL) /
    (1 / (2 * ((k₀ : ℝ) * k₁L)) * sL) with hQLdef
  have hQH0 : 0 ≤ QH := by positivity
  have hQL0 : 0 ≤ QL := by positivity
  have hQHY : QH ≤ sKQH C₀ b₀ * Y ^ 26 :=
    le_of_le_of_eq (hYR.QH_le (by positivity) hk₀Y hΛk0 hΛk hBH0 hBH (by linarith) hk₁HY hsd₀)
      (by unfold sKQH; ring)
  have hQLY : QL ≤ sKQL C₀ b₀ * Y ^ 26 :=
    le_of_le_of_eq (hYR.QL_le (by positivity) hk₀Y hΛk0 hΛk hBL0 hBL (by linarith) hk₁LY hc₂ sL0
      sL1) (by unfold sKQL; ring)
  set QB : ℝ := QH + QL + 1 with hQBdef
  have hQB0 : 0 ≤ QB := by positivity
  have hQ1 : 1 ≤ QB := by linarith
  have hQBY : QB ≤ sKQ C₀ b₀ * Y ^ 26 := by
    have : (1 : ℝ) ≤ Y ^ 26 := one_le_pow₀ hY1
    unfold sKQ; nlinarith
  -- `U_H`, `X`
  set UH : ℝ := sCj C₀ b₀ * (γ * sH + R) with hUHdef
  have hUH0 : 0 < UH := by positivity
  have hUHY : UH ≤ sKU C₀ b₀ * m * Y ^ 4 :=
    le_of_le_of_eq (hYR.UH_le hCj.le hγ0 hγY hsd₀) (by unfold sKU; ring)
  obtain ⟨z1, -⟩ := hYR.slZW hb0 hUH0.le hUHY
  set Zh : ℝ := b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2 with hZhdef
  set Xv : ℝ := 81 ^ 2 * Zh ^ 3 with hXvdef
  have hXv0 : 0 < Xv := by positivity
  have hXv : Xv ≤ sKX C₀ b₀ * Y ^ 48 := by
    have : Zh ^ 3 ≤ (b₀ * C₀ ^ 2 * sKU C₀ b₀ ^ 2 * Y ^ 16) ^ 3 :=
      pow_le_pow_left₀ (by positivity) z1 3
    calc Xv = 81 ^ 2 * Zh ^ 3 := rfl
      _ ≤ 81 ^ 2 * (b₀ * C₀ ^ 2 * sKU C₀ b₀ ^ 2 * Y ^ 16) ^ 3 := by gcongr
      _ = sKX C₀ b₀ * Y ^ 48 := by unfold sKX; ring
  -- `slH`, `kAdj`
  have hkH : 0 ≤ kH C₀ (sCR C₀ b₀) := by
    have := sCR_nonneg hC₀ hb₀
    unfold kH kW kE; positivity
  have hSH0 : 0 ≤ slH C₀ (sCR C₀ b₀) (sc C₀ b₀) PB QB (sJ C₀ b₀) := by
    have := slH_ge_one (J := sJ C₀ b₀) (c := sc C₀ b₀) hC0.le (sCR_nonneg hC₀ hb₀) hsk
      (sk_le hC₀ hb₀) hP1 hQB0 (sJ_pos (C₀ := C₀) (b₀ := b₀))
    linarith
  have hSH : slH C₀ (sCR C₀ b₀) (sc C₀ b₀) PB QB (sJ C₀ b₀) ≤ sKS C₀ b₀ * Y ^ 87 :=
    slH_Y hY1 hkH hsk hPB0 hPBY hQB0 hQBY
  have hKA0 : 0 ≤ kAdj (sc C₀ b₀) PB QB (Real.exp 1 * sf₀ C₀ b₀) (1 / (20 + 2 * C₀)) := by
    unfold kAdj
    have : 0 ≤ QB / keepC (cseq (sc C₀ b₀) 3 / 2) := div_nonneg hQB0 (by unfold keepC; positivity)
    positivity
  have hKA : kAdj (sc C₀ b₀) PB QB (Real.exp 1 * sf₀ C₀ b₀) (1 / (20 + 2 * C₀)) ≤
      sKAc C₀ b₀ * Y ^ 26 := kAdj_Y hY1 hPB0 hPBY hQB0 hQBY
  -- constants
  have hK₀ : (0 : ℝ) < 20 + 2 * C₀ := by linarith
  have hK' : 0 ≤ nuK C₀ := by unfold nuK; positivity
  have hf₀0 : 0 ≤ sf₀ C₀ b₀ := by linarith [sf₀_ge hC₀ hb₀]
  have hcq := scq_pos hC₀ hb₀
  have hcs : 0 < slc C₀ := by
    unfold slc
    have := cN_pos (C₀ := C₀) (Cm := 1) hC0.le one_pos.le
    positivity
  have hkc : 0 < keepC (sk C₀ b₀ / 2) := by unfold keepC; positivity
  have he1 : 48 * se₀ C₀ b₀ * C₀ ^ 2 ≤ scq C₀ b₀ ^ 2 / 80 := by
    have := se₀_le3 (C₀ := C₀) (b₀ := b₀)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have he2 : se₀ C₀ b₀ * C₀ < sd₀ C₀ := by
    have := se₀_le1 (C₀ := C₀) (b₀ := b₀)
    unfold sd₀
    calc se₀ C₀ b₀ * C₀ ≤ 1 / (60 * C₀ ^ 2) * C₀ := by gcongr
      _ = 1 / (60 * C₀) := by field_simp
      _ < 1 / (30 * C₀) := by apply one_div_lt_one_div_of_lt (by positivity); linarith
  have he3 : Real.exp 1 * sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀ ^ 4) < 1 := by
    have h1 := se₀_le2 (C₀ := C₀) (b₀ := b₀)
    have h2 := se₀_le_one (b₀ := b₀) hC₀
    have h4 : se₀ C₀ b₀ ^ 4 ≤ se₀ C₀ b₀ := by
      calc se₀ C₀ b₀ ^ 4 = se₀ C₀ b₀ * se₀ C₀ b₀ ^ 3 := by ring
        _ ≤ se₀ C₀ b₀ * 1 := by gcongr; exact pow_le_one₀ he₀.le h2
        _ = se₀ C₀ b₀ := by ring
    have hf := sf₀_ge hC₀ hb₀
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h5 : sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀) ≤ 1 / 6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)] 
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have h6 : sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀ ^ 4) ≤ 1 / 6 :=
      le_trans (by gcongr) h5
    have h7 : 0 ≤ sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀ ^ 4) := by positivity
    calc Real.exp 1 * sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀ ^ 4) =
          Real.exp 1 * (sf₀ C₀ b₀ * (b₀ * C₀ ^ 4 * se₀ C₀ b₀ ^ 4)) := by ring
      _ ≤ 3 * (1 / 6) := by gcongr
      _ < 1 := by norm_num
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hm4' : (4 : ℝ) ≤ m := le_trans y21 hmY
  -- the small/large construction
  obtain ⟨Dd, hDd, hvis⟩ := slBranch H.srg H.pair H.n_pos H.d_pos hn2 HH HL hk₀ hk₁H1 hk₁L1
    (hsHmm.trans hstop) (hsLmm.trans hstop) hlevH hlevL (by positivity : 0 < t) hover
    (pl := 1 / (C₀ * m * R)) (ph := C₀ / (m * R)) (κl := m ^ 2 / b₀) (κh := b₀ * m ^ 2)
    (UH := UH) (δ := δ) (PB := PB) (QB := QB) (f₀ := sf₀ C₀ b₀) (CR := sCR C₀ b₀)
    (J := sJ C₀ b₀) rfl (by positivity) H.dn_lo H.dn_hi (by positivity) H.kap_lo H.kap_hi hδ hm4'
    hPBH hPBL hP1 (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hQL0) zero_le_one)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left hQH0) zero_le_one) hQ1
    (cq := scq C₀ b₀) (c := sc C₀ b₀) rfl rfl (sJ_pos (C₀ := C₀) (b₀ := b₀)) (sJ_spec hC₀ hb₀) (sf₀_ge hC₀ hb₀)
    (sCR_nonneg hC₀ hb₀) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hYR.slOmega he₀.le hcq he1 hPBY (Kpow_nonneg hY0 hPB0 hPBY) y1)
    (hYR.slSP hsk hPB0 hPBY y2) (hYR.slS1 hUH0.le hUHY y3) (hYR.slS2 he₀.le he2)
    (hYR.slS3 hb0 hsd₀ hsk hPB0 hPBY hQB0 hQBY y4)
    (hYR.slS4 hb0 hsd₀ hsk hQB0 hQBY hUH0.le hUHY rfl rfl y5)
    (hYR.slS5 hb0 hsd₀ hsk rfl y6) (hYR.slS6 hb0 hUH0.le hUHY rfl y7)
    (hYR.slS7 hb0 hsd₀ hsk (sCR_nonneg hC₀ hb₀) rfl (sCR_spec hC₀ hb₀))
    (hYR.slS9 hb0 hsd₀ hsk rfl hδS) (hYR.slS10 hδ hXv y8)
    (hYR.slS11 hb0 hsd₀ hf₀0 (sf₀_spec hC₀ hb₀)) (hYR.slS12 hb0 he₀.le hf₀0 he3)
    (hYR.slS13 hb0 hsk hK₀ hK' hPB0 hPBY hQB0 hQBY hc₂ hδ sL0 sL1 hUH0 hUHY hXv0 hXv rfl rfl y9)
    (hYR.slS14 hf₀0 hsk hK₀ hUH0.le hUHY y10)
    (hYR.slS15 hb0 hsk hK₀ hK' hPB0 hPBY hQB0 hQBY hc₂ hδ sL0 sL1 hUH0 hUHY hXv0 hXv rfl rfl y11)
    (hYR.slS16 hsk hK₀ hPB0 hPBY (by positivity) hcs hkc hc₂ hδ sL0 sL1 hUH0.le hUHY hXv0.le hXv
      rfl y12)
    (hYR.slS17 hb0 hsk hK' hf₀0 hQB0 hQBY hUH0.le hUHY hKA0 hKA y13)
    (hYR.slS18 hK₀ hδ hSH0 hSH hXv0.le hXv hm4 y14) (hYR.slS19 hK₀ hδ hSH0 hSH y15)
    (hYR.slK hm4 y16) (hYR.slLog hlogn0 hlogn y17)
  exact ⟨Dd, hDd, hvis⟩

end SLCase

end WLUpper
