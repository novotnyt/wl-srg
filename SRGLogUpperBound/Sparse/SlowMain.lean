/-
# Proposition 10.1 for slow growth

`slowBalancedAdm : SlowBalancedAdm (1/1000)`: in the balanced range with `R > m^{1-1/1000}`, the
one-step construction (if `φ̄ ≥ c_φ/k₀`) or the small/large construction (otherwise) gives a
`δ`-admissible distribution with constants `(C, 1/4)` whose outcomes are visible after
`O(log n)` individualisations.
-/
import SRGLogUpperBound.Sparse.SlowCases
import SRGLogUpperBound.Sparse.SlowOneCase
import SRGLogUpperBound.Sparse.SlowVis
import SRGLogUpperBound.Sparse.Fast

open Finset

namespace WLUpper

/-- The threshold `δ₁`. -/
noncomputable def sδ₁ (C₀ b₀ : ℝ) : ℝ :=
  min (oLlo C₀ b₀) (min (ok C₀ b₀ ^ 2 * oLlo C₀ b₀ / (81 * (C₀ * nuK C₀)))
    (min (sk C₀ b₀ ^ 6 * (sd₀ C₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 / 8) 1))

/-- The visibility constants of the one-step case. -/
noncomputable def oM (C₀ b₀ : ℝ) : ℝ := 3 * (1 + 2 * (sj C₀ b₀ : ℝ)) +
  ⌈2 * (Real.exp 1 * of₀ C₀ b₀) / (ok C₀ b₀ ^ 3 * (1 / (20 + 2 * C₀)))⌉₊
noncomputable def oA (C₀ b₀ : ℝ) : ℝ :=
  oM C₀ b₀ + 64 * oKY C₀ b₀ * (1 + 2 * (sj C₀ b₀ : ℝ)) / (scφ * se₀ C₀ b₀)
noncomputable def oB (C₀ b₀ : ℝ) : ℝ := (Real.log (2 * C₀ / se₀ C₀ b₀) + 2) * oM C₀ b₀ +
  2 * (16 * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) + 3) * (1 + 2 * (sj C₀ b₀ : ℝ))

/-- The visibility constants of the small/large case. -/
noncomputable def sN (C₀ b₀ : ℝ) : ℝ :=
  ⌈4 * (Real.exp 1 * sf₀ C₀ b₀) / (keepC (sk C₀ b₀ / 2) * sk C₀ b₀ ^ 3 * (1 / (20 + 2 * C₀)))⌉₊
noncomputable def sLA (C₀ b₀ δ : ℝ) : ℝ :=
  Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * (sCj C₀ b₀ * (sKG C₀ b₀ * sd₀ C₀ + 1)) ^ 6 / δ) +
    Real.log (sCj C₀ b₀ * (sKG C₀ b₀ * sd₀ C₀ + 1) / sc₂ C₀ b₀) + 3
noncomputable def sA (C₀ b₀ δ : ℝ) : ℝ :=
  (3 + sN C₀ b₀) * (32 + 2 * (sj C₀ b₀ : ℝ) * (2 * sLA C₀ b₀ δ + 64)) + 24 * (sj C₀ b₀ : ℝ)
noncomputable def sB (C₀ b₀ δ : ℝ) : ℝ :=
  (3 + sN C₀ b₀) * (sLA C₀ b₀ δ + 32 * Real.log (sKG C₀ b₀) +
    2 * (sj C₀ b₀ : ℝ) * (sLA C₀ b₀ δ + 32 * Real.log (sKG C₀ b₀))) + 8 + 12 * (sj C₀ b₀ : ℝ)

section Facts

variable {C₀ b₀ : ℝ} (hC₀ : 8 ≤ C₀) (hb₀ : 1 ≤ b₀)
include hC₀ hb₀

theorem sCj_ge_one : 1 ≤ sCj C₀ b₀ := by
  unfold sCj cEJ cEdge
  have : 0 ≤ C₀ := by linarith
  have : 0 ≤ b₀ := by linarith
  have : 0 ≤ 8 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ + 16 * C₀ ^ 2 * b₀ := by positivity
  have : 0 ≤ (2 * C₀ + (3 + 4 * C₀ ^ 2)) * (10 + 2 * (sj C₀ b₀ : ℝ)) * C₀ ^ 2 * b₀ := by positivity
  linarith

theorem sKG_ge_one : 1 ≤ sKG C₀ b₀ := by
  unfold sKG
  have : (1 : ℝ) ≤ sj C₀ b₀ := by exact_mod_cast sj_pos hC₀ hb₀
  have : 1 ≤ (sj C₀ b₀ : ℝ) * b₀ := one_le_mul_of_one_le_of_one_le this hb₀
  exact one_le_mul_of_one_le_of_one_le this (by linarith)

theorem sLA_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ sLA C₀ b₀ δ := by
  unfold sLA
  have hCj := sCj_ge_one hC₀ hb₀
  have hKG := sKG_ge_one hC₀ hb₀
  have hd₀ := sd₀_pos hC₀
  have hc₂ := sc₂_pos hC₀ hb₀
  have hc₂1 : sc₂ C₀ b₀ ≤ 1 := (sc₂_le hC₀ hb₀).trans (se₀_le_one hC₀)
  set Ku := sCj C₀ b₀ * (sKG C₀ b₀ * sd₀ C₀ + 1)
  have hKu1 : 1 ≤ Ku := by
    have : 1 ≤ sKG C₀ b₀ * sd₀ C₀ + 1 := by
      have := mul_pos (by linarith : (0 : ℝ) < sKG C₀ b₀) hd₀; linarith
    exact one_le_mul_of_one_le_of_one_le hCj this
  have h1 : 0 ≤ Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ, one_mul]
    have h3 : 1 ≤ b₀ ^ 3 := one_le_pow₀ hb₀
    have h4 : 1 ≤ C₀ ^ 6 := one_le_pow₀ (by linarith)
    have h5 : 1 ≤ Ku ^ 6 := one_le_pow₀ hKu1
    have : (1 : ℝ) ≤ 81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h3) h4) h5
    linarith
  have h2 : 0 ≤ Real.log (Ku / sc₂ C₀ b₀) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hc₂, one_mul]; linarith
  linarith

end Facts

set_option maxHeartbeats 16000000 in
/-- **Proposition 10.1 for slow growth** (Sections 10.3–10.5), with `ε = 1/1000`. -/
theorem slowBalancedAdm : SlowBalancedAdm (1 / 1000) := by
  intro C₀ b₀ hC₀ hb₀
  have hC0 : 0 < C₀ := by linarith
  have hb0 : 0 < b₀ := by linarith
  have hoC : 1 ≤ oC C₀ b₀ := by unfold oC prodC; exact le_max_left _ _
  have hsC : 1 ≤ sC C₀ b₀ := by unfold sC prodC; exact le_max_left _ _
  have hLlo := oLlo_pos hC₀ hb₀
  have hok := ok_pos hC₀ hb₀
  have hsk := sk_pos hC₀ hb₀
  have hsd₀ := sd₀_pos hC₀
  have hK' : 0 < nuK C₀ := by unfold nuK; positivity
  have hδ₁ : 0 < sδ₁ C₀ b₀ := by
    unfold sδ₁
    exact lt_min hLlo (lt_min (by positivity) (lt_min (by positivity) one_pos))
  refine ⟨max (oC C₀ b₀) (sC C₀ b₀), le_max_of_le_left hoC, sδ₁ C₀ b₀, hδ₁, fun δ hδ hδδ => ?_⟩
  have hδL : δ ≤ oLlo C₀ b₀ := hδδ.trans (min_le_left _ _)
  have hδK0 : δ ≤ ok C₀ b₀ ^ 2 * oLlo C₀ b₀ / (81 * (C₀ * nuK C₀)) :=
    hδδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδS0 : δ ≤ sk C₀ b₀ ^ 6 * (sd₀ C₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 / 8 :=
    hδδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ1 : δ ≤ 1 :=
    hδδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδK : 81 / 4 * (C₀ * nuK C₀) * (δ / (ok C₀ b₀ ^ 2 * oLlo C₀ b₀)) ≤ 1 / 4 := by
    have h1 : δ / (ok C₀ b₀ ^ 2 * oLlo C₀ b₀) ≤ 1 / (81 * (C₀ * nuK C₀)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [le_div_iff₀ (by positivity)] at hδK0; linarith
    calc 81 / 4 * (C₀ * nuK C₀) * (δ / (ok C₀ b₀ ^ 2 * oLlo C₀ b₀)) ≤
          81 / 4 * (C₀ * nuK C₀) * (1 / (81 * (C₀ * nuK C₀))) := by gcongr
      _ = 1 / 4 := by field_simp
  have hδS : 4 * δ < sk C₀ b₀ ^ 6 * (sd₀ C₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 := by
    have : 0 < sk C₀ b₀ ^ 6 * (sd₀ C₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 := by positivity
    linarith
  set Y₀ := max (max (sY₀ C₀ b₀ δ) (oY₀ C₀ b₀ δ)) 4 with hY₀
  have hY₀4 : 4 ≤ Y₀ := le_max_right _ _
  set K : ℕ := ⌈max (oA C₀ b₀ * Real.log b₀ + oA C₀ b₀ + oB C₀ b₀)
    (sA C₀ b₀ δ * Real.log b₀ + sA C₀ b₀ δ + sB C₀ b₀ δ)⌉₊ with hK
  refine ⟨⌈Y₀ ^ 40000⌉₊ + 2, K, ?_⟩
  intro V _ _ G _ n d ℓ μ m m' R' hSR hP hκlo hκhi hR12 hRε hN
  have hn : 0 < n := by have := hSR.half; omega
  have hd : 0 < d := by have := hSR.mu_pos; have := hSR.mu_lt; omega
  have hdn : d ≤ n := by have := hSR.half; omega
  have hn2 : 2 ≤ n := by have := hSR.half; omega
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff, hSR.srg.card]; exact hn
  have H : SlowReg G n d ℓ μ m' R' C₀ b₀ (1 / 1000) :=
    ⟨hSR.srg, hP, hn, hd, hdn, hκlo, hκhi, hRε, hb₀, by norm_num⟩
  have hm1 := H.m1
  obtain ⟨hY1, hmY, hm4, hm3996, hm1000, hlogm⟩ := yfacts hm1
  set Y := m' ^ ((1 : ℝ) / 4000) with hYdef
  have hg : m' ≤ Y ^ 4 * R' := by
    have := H.g_le
    rw [hm1000, div_le_iff₀ H.R0] at this; exact this
  have hYR : YReg Y m' R' C₀ := ⟨hY1, hmY, by rw [← hm3996]; exact hRε.le, hP.R_le, hg, H.C₀1⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m' := hP.m_ge
  have hYY : Y₀ ≤ Y := by
    have hN' : ((⌈Y₀ ^ 40000⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at hN'
    have h1 : Y₀ ^ 40000 ≤ n := (Nat.le_ceil _).trans (by linarith)
    have hY₀0 : 0 ≤ Y₀ := by linarith
    calc Y₀ = (Y₀ ^ 40000) ^ ((1 : ℝ) / 40000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY₀0]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 40000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 4000) := by
          rw [← Real.rpow_mul hnR.le]; norm_num
      _ ≤ m' ^ ((1 : ℝ) / 4000) := Real.rpow_le_rpow (by positivity) hmn (by norm_num)
  have hsY : sY₀ C₀ b₀ δ ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hYY)
  have hoY : oY₀ C₀ b₀ δ ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hYY)
  have hY4 : 4 ≤ Y := hY₀4.trans hYY
  have hmY' : Y ≤ m' := by
    rw [hmY]; calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4000 := pow_le_pow_right₀ hY1 (by norm_num)
  have hlogn : Real.log n ≤ 40000 * Y := by
    have : Real.log ((n : ℝ) ^ ((1 : ℝ) / 10)) ≤ Real.log m' := Real.log_le_log (by positivity) hmn
    rw [Real.log_rpow hnR] at this
    linarith
  have hjC : (sj C₀ b₀ : ℝ) * C₀ ^ 2 ≤ Y := by
    have hs := hsY
    simp only [sY₀, max_le_iff] at hs
    exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjq : (sj C₀ b₀ : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1 := by
    have hdn' : (d : ℝ) / n ≤ C₀ / m' := H.dn_hi.trans (by
      apply div_le_div_of_nonneg_left hC0.le (by linarith)
      have := H.R1; nlinarith)
    have h0 : 0 ≤ (d : ℝ) / n := by positivity
    have h2 : ((d : ℝ) / n) ^ 2 ≤ (C₀ / m') ^ 2 := pow_le_pow_left₀ h0 hdn' 2
    have hj0 : (0 : ℝ) ≤ sj C₀ b₀ := Nat.cast_nonneg _
    calc (sj C₀ b₀ : ℝ) * ((d : ℝ) / n) ^ 2 ≤ sj C₀ b₀ * (C₀ / m') ^ 2 := by gcongr
      _ = sj C₀ b₀ * C₀ ^ 2 / m' ^ 2 := by ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : m' ≤ m' ^ 2 := by nlinarith
          linarith
  -- `γ` and the stopping time
  obtain ⟨hγ80, hγ2, hγΛ, hγg, hγhi⟩ := slow_gam_sj H hC₀ hjq
  have hm1' : 1 < m' := by linarith
  obtain ⟨hk₀1, hstop, hΛk, hk₀r, hk₀2⟩ := k0_facts hm1' hγ2 (sΛ_ge (C₀ := C₀) hb₀) hγΛ
  set k₀ := ⌈Real.log m' / Real.log (gamJ n d (sj C₀ b₀) / 40)⌉₊ with hk₀def
  rw [hm1000] at hΛk
  have hlm0 : 0 ≤ Real.log m' := Real.log_nonneg hm1
  have hk₀2' : (k₀ : ℝ) ≤ 2 * Real.log m' + 1 := by
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have : Real.log m' / Real.log 2 ≤ 2 * Real.log m' := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hk₀Y : (k₀ : ℝ) ≤ 8001 * Y := by linarith
  have hmb : m' ^ 2 ≤ b₀ * n := by
    have h1 : (d : ℝ) ^ 2 / n ≤ n := by
      rw [div_le_iff₀ hnR]
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    rw [div_le_iff₀ hb0] at hκlo
    nlinarith
  have hKmax : ∀ x : ℝ, x ≤ max (oA C₀ b₀ * Real.log b₀ + oA C₀ b₀ + oB C₀ b₀)
      (sA C₀ b₀ δ * Real.log b₀ + sA C₀ b₀ δ + sB C₀ b₀ δ) → x ≤ K := fun x hx =>
    hx.trans (Nat.le_ceil _)
  -- the dichotomy
  by_cases hφ : scφ / k₀ ≤ (∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m' (se₀ C₀ b₀ * R') z) / n
  · obtain ⟨D, hD, hvis⟩ := one_case_core H hC₀ hn2 hYR hm4 hlogn hδ hδL hδK hjq hk₀1 hk₀Y hφ hoY
    refine ⟨D, hD.mono hδ.le (by linarith) (le_max_left _ _) le_rfl hm1, fun T hT => ?_⟩
    obtain ⟨S, hS, hv⟩ := hvis T hT
    refine ⟨S, ?_, hv⟩
    have he₀ := se₀_pos hC₀ hb₀
    have he₀1 := se₀_le_one (b₀ := b₀) hC₀
    have hM : 0 ≤ oM C₀ b₀ := by unfold oM; positivity
    have hKY : 0 ≤ oKY C₀ b₀ := by
      unfold oKY
      have : 0 ≤ sK2 C₀ := by unfold sK2; positivity
      have : 0 ≤ sKG C₀ b₀ := by unfold sKG; positivity
      have : 0 ≤ slowΛ C₀ b₀ - 1 := by linarith [sΛ_ge (C₀ := C₀) hb₀]
      have : 0 < slowA₀ := by unfold slowA₀; norm_num
      positivity
    have hcφ : 0 < scφ := by unfold scφ slowA₀; norm_num
    have hv1 := vis_one (p := (d : ℝ) / n) (m := m') (R := R') (C₀ := C₀) (e₀ := se₀ C₀ b₀)
      (M := oM C₀ b₀) (KY := oKY C₀ b₀) (cφ := scφ) (k₀ := k₀) (j := sj C₀ b₀) hm1 H.R1 H.C₀1
      he₀ he₀1 H.dn_lo hM hKY hcφ (Nat.cast_nonneg _) hk₀2' (Nat.cast_nonneg _)
    have hA : 0 ≤ oA C₀ b₀ := by unfold oA; positivity
    have hB : 0 ≤ oB C₀ b₀ := by
      unfold oB
      have : 0 ≤ Real.log (2 * C₀ / se₀ C₀ b₀) := by
        apply Real.log_nonneg; rw [le_div_iff₀ he₀]; linarith
      positivity
    have := vis_final (s := (#S : ℝ)) (A := oA C₀ b₀) (B := oB C₀ b₀) (K := K) hn hm1 hb₀ hA hB hmb
      (hS.trans hv1) (hKmax _ (le_max_left _ _))
    exact_mod_cast this
  · push Not at hφ
    obtain ⟨D, hD, hvis⟩ := sl_case_core H hC₀ hn2 hYR hm4 hlogn hδ hδS hjq hk₀1 hk₀Y hΛk hstop hφ
      hsY
    refine ⟨D, hD.mono hδ.le (by linarith) (le_max_right _ _) le_rfl hm1, fun T hT => ?_⟩
    obtain ⟨S, hS, hv⟩ := hvis T hT
    refine ⟨S, ?_, hv⟩
    push_cast at hS
    have hc₂ := sc₂_pos hC₀ hb₀
    have hc₂1 : sc₂ C₀ b₀ ≤ 1 := (sc₂_le hC₀ hb₀).trans (se₀_le_one hC₀)
    have hγ' : gamJ n d (sj C₀ b₀) ≤ sKG C₀ b₀ * (m' / R') := by
      calc gamJ n d (sj C₀ b₀) ≤ sj C₀ b₀ * (b₀ * C₀ * (m' / R')) := hγhi
        _ = sKG C₀ b₀ * (m' / R') := by unfold sKG; ring
    have hN0 : 0 ≤ sN C₀ b₀ := by unfold sN; positivity
    have hv2 := vis_sl (m := m') (R := R') (γ := gamJ n d (sj C₀ b₀)) (k₀ := k₀) (Cj := sCj C₀ b₀)
      (KG := sKG C₀ b₀) (d₀ := sd₀ C₀) (c₂ := sc₂ C₀ b₀) (b₀ := b₀) (C₀ := C₀) (δ := δ)
      (N := sN C₀ b₀) (j := sj C₀ b₀) hm1 H.R1 hδ hδ1 hb₀ H.C₀1 (sCj_ge_one hC₀ hb₀)
      (sKG_ge_one hC₀ hb₀) hsd₀ hc₂ hc₂1 hN0 (Nat.cast_nonneg _) (by linarith) hγ' hγ2 hγg
      (Nat.cast_nonneg _) hk₀r hk₀2'
    have hLA := sLA_nonneg hC₀ hb₀ hδ hδ1
    have hlKG : 0 ≤ Real.log (sKG C₀ b₀) := Real.log_nonneg (sKG_ge_one hC₀ hb₀)
    have hj0 : (0 : ℝ) ≤ sj C₀ b₀ := Nat.cast_nonneg _
    have hA : 0 ≤ sA C₀ b₀ δ := by unfold sA; positivity
    have hB : 0 ≤ sB C₀ b₀ δ := by unfold sB; positivity
    have := vis_final (s := (#S : ℝ)) (A := sA C₀ b₀ δ) (B := sB C₀ b₀ δ) (K := K) hn hm1 hb₀ hA hB
      hmb (hS.trans hv2) (hKmax _ (le_max_right _ _))
    exact_mod_cast this

end WLUpper
