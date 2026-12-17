/-
# The slow balanced regime: the numeric conditions of the one-step alternative

The conditions `SB1`–`SB11` of `oneBranch` for `L_hi = b₀C₀²UB²`, `τ_hi = C₀UB/m`,
`u_lo = e₀R/2`, from bounds `UB ≤ K_U Y`, `PB ≤ K_P Y²`, `QB ≤ K_Q Y`, `JB ≤ K_J Y` and `Y`
large (`SB0`, `SB0'` and the `δ`-part of `SB10` are conditions on the constants).
-/
import SRGLogUpperBound.Sparse.SlowNumSL

open Finset

namespace WLUpper

theorem Kpow_nonneg1 {K x Y : ℝ} (hY : 0 < Y) (hx0 : 0 ≤ x) (hx : x ≤ K * Y) : 0 ≤ K :=
  Kpow_nonneg (a := 1) hY hx0 (by rw [pow_one]; exact hx)

namespace YReg

variable {Y m R C₀ : ℝ} (H : YReg Y m R C₀)
include H

theorem one_Lhi {b₀ UB KU : ℝ} (hb₀ : 0 < b₀) (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) :
    b₀ * C₀ ^ 2 * UB ^ 2 ≤ b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2 := by
  have hC := H.C₀1
  calc b₀ * C₀ ^ 2 * UB ^ 2 ≤ b₀ * C₀ ^ 2 * (KU * Y) ^ 2 := by gcongr
    _ = b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2 := by ring

theorem one_tau {UB KU : ℝ} (_hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) :
    C₀ * UB / m ≤ C₀ * KU * Y / m := by
  have hm := H.m0; have hC := H.C₀1
  refine div_le_div_of_nonneg_right ?_ hm.le
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUB (by linarith)

/-- `JB² L_hi ≤ K Y⁴` with `K = K_J² b₀C₀²K_U²`. -/
theorem one_JL {b₀ UB KU JB KJ : ℝ} (hb₀ : 0 < b₀) (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y)
    (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y) :
    JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ≤ KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4 := by
  have hY := H.Y0
  have hL := H.one_Lhi hb₀ hUB0 hUB
  calc JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ≤ (KJ * Y) ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2) := by
        gcongr
    _ = KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4 := by ring

theorem oneSB1 {b₀ e₀ δ UB KU JB KJ : ℝ} (hb₀ : 0 < b₀) (he₀ : 0 < e₀) (hδ : 0 < δ)
    (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y)
    (hYK : KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) / (e₀ * δ / 2) ≤ Y) :
    JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ≤ e₀ * R / 2 * δ := by
  have hR := H.R0; have hY := H.Y0
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  have hK : 0 ≤ KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) := by
    have := Kpow_nonneg1 hY hUB0 hUB; positivity
  have h2 : KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4 / R ≤ e₀ * δ / 2 :=
    (ysmR (a := 4) H.Y1 H.R1 (by norm_num) hK).trans (yle hY (by positivity) hYK)
  rw [div_le_iff₀ hR] at h2
  linarith

theorem oneSB2 {b₀ δ UB KU JB KJ : ℝ} (hb₀ : 0 < b₀) (hδ : 0 < δ)
    (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y)
    (hYK : KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) / δ ≤ Y) :
    JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ≤ m * δ := by
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  rw [H.mY]
  exact (h.trans (ydom' (a := 4) (b := 4000) H.Y1 hδ hYK (by norm_num))).trans
    (le_of_eq (mul_comm _ _))

theorem oneSB3 {b₀ δ UB KU JB KJ PB KP : ℝ} (hb₀ : 0 < b₀) (hδ : 0 < δ)
    (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y)
    (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 2) (hm4 : m ^ ((1 : ℝ) / 4) = Y ^ 1000)
    (hYK : (20 + 2 * C₀) * KP ^ 6 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / δ ≤ Y) :
    (20 + 2 * C₀) * PB ^ 6 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) ≤ δ * m ^ ((1 : ℝ) / 4) := by
  have hY := H.Y0; have hC := H.C₀1
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  rw [hm4]
  have hP6 : PB ^ 6 ≤ KP ^ 6 * Y ^ 12 := by
    calc PB ^ 6 ≤ (KP * Y ^ 2) ^ 6 := pow_le_pow_left₀ hPB0 hPB 6
      _ = KP ^ 6 * Y ^ 12 := by ring
  calc (20 + 2 * C₀) * PB ^ 6 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) ≤
        (20 + 2 * C₀) * (KP ^ 6 * Y ^ 12) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4) := by
        gcongr
    _ = (20 + 2 * C₀) * KP ^ 6 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) * Y ^ 16 := by ring
    _ ≤ δ * Y ^ 1000 := ydom' H.Y1 hδ hYK (by norm_num)

theorem oneSB4 {δ PB KP : ℝ} (hδ : 0 < δ) (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 2)
    (hYK : (20 + 2 * C₀) * KP ^ 6 * C₀ ^ 2 / δ ≤ Y) :
    (20 + 2 * C₀) * PB ^ 6 * C₀ ^ 2 ≤ δ * m ^ 2 := by
  have hY := H.Y0; have hC := H.C₀1
  rw [H.m2]
  have hP6 : PB ^ 6 ≤ KP ^ 6 * Y ^ 12 := by
    calc PB ^ 6 ≤ (KP * Y ^ 2) ^ 6 := pow_le_pow_left₀ hPB0 hPB 6
      _ = KP ^ 6 * Y ^ 12 := by ring
  calc (20 + 2 * C₀) * PB ^ 6 * C₀ ^ 2 ≤ (20 + 2 * C₀) * (KP ^ 6 * Y ^ 12) * C₀ ^ 2 := by gcongr
    _ = (20 + 2 * C₀) * KP ^ 6 * C₀ ^ 2 * Y ^ 12 := by ring
    _ ≤ δ * Y ^ 8000 := ydom' H.Y1 hδ hYK (by norm_num)

theorem oneSB5 {b₀ δ f₀ UB KU JB KJ : ℝ} (hb₀ : 0 < b₀) (hδ : 0 < δ) (hf₀ : 0 ≤ f₀)
    (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y)
    (hYK : f₀ * KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) ^ 2 * (C₀ * KU) / δ ≤ Y) :
    f₀ * JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ^ 2 * (C₀ * UB / m) ≤ δ := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have hL := H.one_Lhi hb₀ hUB0 hUB
  have ht := H.one_tau hUB0 hUB
  have hJ2 : JB ^ 2 ≤ KJ ^ 2 * Y ^ 2 := by
    calc JB ^ 2 ≤ (KJ * Y) ^ 2 := pow_le_pow_left₀ hJB0 hJB 2
      _ = KJ ^ 2 * Y ^ 2 := by ring
  calc f₀ * JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2) ^ 2 * (C₀ * UB / m) ≤
        f₀ * (KJ ^ 2 * Y ^ 2) * (b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2) ^ 2 * (C₀ * KU * Y / m) := by gcongr
    _ = f₀ * KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) ^ 2 * (C₀ * KU) * Y ^ 7 / m := by ring
    _ ≤ f₀ * KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) ^ 2 * (C₀ * KU) / Y :=
        ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ δ := yle hY hδ hYK

theorem oneSB5' {b₀ f₀ UB KU : ℝ} (hb₀ : 0 < b₀) (hf₀ : 0 ≤ f₀) (hUB0 : 0 ≤ UB)
    (hUB : UB ≤ KU * Y) (hYK : Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * KU ^ 2) * (C₀ * KU) / (1 / 2) ≤ Y) :
    Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * UB ^ 2) * (C₀ * UB / m) < 1 := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have hL := H.one_Lhi hb₀ hUB0 hUB
  have ht := H.one_tau hUB0 hUB
  have : Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * UB ^ 2) * (C₀ * UB / m) ≤ 1 / 2 := by
    calc Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * UB ^ 2) * (C₀ * UB / m) ≤
          Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2) * (C₀ * KU * Y / m) := by gcongr
      _ = Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * KU ^ 2) * (C₀ * KU) * Y ^ 3 / m := by ring
      _ ≤ Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * KU ^ 2) * (C₀ * KU) / Y :=
          ysm H.Y1 H.mY (by norm_num) (by positivity)
      _ ≤ 1 / 2 := yle hY (by norm_num) hYK
  linarith

theorem oneSB6 {UB KU JB KJ PB KP : ℝ} (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB)
    (hJB : JB ≤ KJ * Y) (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 2)
    (hYK : KJ * KP * (C₀ * KU) ≤ Y) : JB * PB * (C₀ * UB / m) ≤ 1 := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have hKJ := Kpow_nonneg (a := 1) hY hJB0 (by rw [pow_one]; exact hJB)
  have hKP := Kpow_nonneg hY hPB0 hPB
  have ht := H.one_tau hUB0 hUB
  calc JB * PB * (C₀ * UB / m) ≤ (KJ * Y) * (KP * Y ^ 2) * (C₀ * KU * Y / m) := by gcongr
    _ = KJ * KP * (C₀ * KU) * Y ^ 4 / m := by ring
    _ ≤ KJ * KP * (C₀ * KU) / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ 1 := yle hY one_pos (by rw [div_one]; exact hYK)

theorem oneSB6' {UB KU : ℝ} (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hYK : C₀ * KU ≤ Y) :
    C₀ * UB / m ≤ 1 := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have ht := H.one_tau hUB0 hUB
  calc C₀ * UB / m ≤ C₀ * KU * Y ^ 1 / m := by rw [pow_one]; exact ht
    _ ≤ C₀ * KU / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ 1 := yle hY one_pos (by rw [div_one]; exact hYK)

theorem oneSB7 {f₀ k : ℝ} (hf₀ : 0 ≤ f₀) (hk : 0 < k)
    (hYK : 8 * (Real.exp 1 * f₀) * C₀ / (k ^ 3 * (1 / (20 + 2 * C₀))) ≤ Y) :
    8 * (Real.exp 1 * f₀) * (C₀ / m) ≤ k ^ 3 * (1 / (20 + 2 * C₀)) := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  calc 8 * (Real.exp 1 * f₀) * (C₀ / m) = 8 * (Real.exp 1 * f₀) * C₀ * Y ^ 0 / m := by ring
    _ ≤ 8 * (Real.exp 1 * f₀) * C₀ / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ k ^ 3 * (1 / (20 + 2 * C₀)) := yle hY (by positivity) hYK

theorem oneSB8 {b₀ e₀ δ c₁ k UB KU JB KJ PB KP : ℝ} (hb₀ : 0 < b₀) (he₀ : 0 < e₀) (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hk : 0 < k) (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB)
    (hJB : JB ≤ KJ * Y) (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 2)
    (hYK : (2 * KP / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) /
      (c₁ ^ 2 * (e₀ / (2 * C₀)) * δ)) / (1 / 18) ≤ Y) :
    (2 * PB / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
      (c₁ ^ 2 * m * (e₀ / (2 * C₀)) * δ)) ≤ 1 / 18 := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  have hKP := Kpow_nonneg hY hPB0 hPB
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  calc (2 * PB / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
        (c₁ ^ 2 * m * (e₀ / (2 * C₀)) * δ)) ≤
        (2 * (KP * Y ^ 2) / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) *
          (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4) / (c₁ ^ 2 * m * (e₀ / (2 * C₀)) * δ)) := by
        gcongr
    _ = (2 * KP / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) /
          (c₁ ^ 2 * (e₀ / (2 * C₀)) * δ)) * Y ^ 10 / m := by field_simp
    _ ≤ (2 * KP / k ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) /
          (c₁ ^ 2 * (e₀ / (2 * C₀)) * δ)) / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ 1 / 18 := yle hY (by norm_num) hYK

/-- The common inner bound of `SB9` and `SB10`. -/
theorem one_inner {b₀ e₀ δ UB KU JB KJ : ℝ} (hb₀ : 0 < b₀) (he₀ : 0 < e₀) (hδ : 0 < δ)
    (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y) :
    C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (m * (e₀ * R / 2) * δ) ≤
      (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ)) * Y ^ 4 / m := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  have e : R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (m * (e₀ * R / 2) * δ) =
      2 / (e₀ * δ) * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / m := by field_simp
  rw [e]
  have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ H.Y1
  have h1 : C₀ / m ≤ C₀ * Y ^ 4 / m := by gcongr; exact le_mul_of_one_le_right (by linarith) hY4
  have h2 : 2 / (e₀ * δ) * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / m ≤
      2 / (e₀ * δ) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4) / m := by gcongr
  calc C₀ / m + 2 / (e₀ * δ) * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / m ≤
        C₀ * Y ^ 4 / m + 2 / (e₀ * δ) * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 4) / m :=
        add_le_add h1 h2
    _ = (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ)) * Y ^ 4 / m := by ring

theorem oneSB9 {b₀ e₀ δ k K' UB KU JB KJ PB KP QB KQ : ℝ} (hb₀ : 0 < b₀) (he₀ : 0 < e₀)
    (hδ : 0 < δ) (hk : 0 < k) (hK' : 0 ≤ K') (hUB0 : 0 ≤ UB) (hUB : UB ≤ KU * Y)
    (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y) (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 2)
    (hQB0 : 0 ≤ QB) (hQB : QB ≤ KQ * Y)
    (hYK : KP ^ 2 * ((20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) +
      2 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ))))) /
        (k ^ 2 / 12) ^ 2 ≤ Y) :
    PB ^ 2 * ((20 + 2 * C₀) * JB ^ 2 / (k ^ 2 * (e₀ * R / 2) * δ) +
      2 * ((QB / k) ^ 3 * (K' * (C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
        (m * (e₀ * R / 2) * δ))))) ≤ (k ^ 2 / 12) ^ 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  have hKP := Kpow_nonneg hY hPB0 hPB
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have hKQ := Kpow_nonneg (a := 1) hY hQB0 (by rw [pow_one]; exact hQB)
  have hin := H.one_inner hb₀ he₀ hδ hUB0 hUB hJB0 hJB
  have hRm : 1 / R ≤ Y ^ 4 / m := by
    rw [div_le_div_iff₀ hR hm, one_mul]; exact H.g
  have b1 : (20 + 2 * C₀) * JB ^ 2 / (k ^ 2 * (e₀ * R / 2) * δ) ≤
      (20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) * Y ^ 6 / m := by
    have e : (20 + 2 * C₀) * JB ^ 2 / (k ^ 2 * (e₀ * R / 2) * δ) =
        (20 + 2 * C₀) * JB ^ 2 * 2 / (k ^ 2 * e₀ * δ) * (1 / R) := by field_simp
    rw [e]
    have hJ2 : JB ^ 2 ≤ KJ ^ 2 * Y ^ 2 := by
      calc JB ^ 2 ≤ (KJ * Y) ^ 2 := pow_le_pow_left₀ hJB0 hJB 2
        _ = KJ ^ 2 * Y ^ 2 := by ring
    calc (20 + 2 * C₀) * JB ^ 2 * 2 / (k ^ 2 * e₀ * δ) * (1 / R) ≤
          (20 + 2 * C₀) * (KJ ^ 2 * Y ^ 2) * 2 / (k ^ 2 * e₀ * δ) * (Y ^ 4 / m) := by gcongr
      _ = (20 + 2 * C₀) * KJ ^ 2 * 2 / (k ^ 2 * e₀ * δ) * Y ^ 6 / m := by ring
      _ ≤ (20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) * Y ^ 6 / m := by
          apply div_le_div_of_nonneg_right _ hm.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hX : 0 ≤ (20 + 2 * C₀) * KJ ^ 2 := by positivity
          nlinarith
  have hQ3 : (QB / k) ^ 3 ≤ KQ ^ 3 / k ^ 3 * Y ^ 3 := by
    rw [div_pow]
    calc QB ^ 3 / k ^ 3 ≤ (KQ * Y) ^ 3 / k ^ 3 := by gcongr
      _ = KQ ^ 3 / k ^ 3 * Y ^ 3 := by ring
  have hP2 : PB ^ 2 ≤ KP ^ 2 * Y ^ 4 := by
    calc PB ^ 2 ≤ (KP * Y ^ 2) ^ 2 := pow_le_pow_left₀ hPB0 hPB 2
      _ = KP ^ 2 * Y ^ 4 := by ring
  have hY2 : Y ^ 6 ≤ Y ^ 7 := pow_le_pow_right₀ H.Y1 (by norm_num)
  have b1' : (20 + 2 * C₀) * JB ^ 2 / (k ^ 2 * (e₀ * R / 2) * δ) ≤
      (20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) * Y ^ 7 / m := b1.trans (by gcongr)
  have hin0 : 0 ≤ C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (m * (e₀ * R / 2) * δ) := by
    positivity
  calc PB ^ 2 * ((20 + 2 * C₀) * JB ^ 2 / (k ^ 2 * (e₀ * R / 2) * δ) +
        2 * ((QB / k) ^ 3 * (K' * (C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
          (m * (e₀ * R / 2) * δ))))) ≤
        KP ^ 2 * Y ^ 4 * ((20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) * Y ^ 7 / m +
          2 * (KQ ^ 3 / k ^ 3 * Y ^ 3 * (K' * ((C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) /
            (e₀ * δ)) * Y ^ 4 / m)))) := by gcongr
    _ = KP ^ 2 * ((20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) +
          2 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ))))) *
          Y ^ 11 / m := by ring
    _ ≤ KP ^ 2 * ((20 + 2 * C₀) * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) +
          2 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ))))) /
          Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ (k ^ 2 / 12) ^ 2 := yle hY (by positivity) hYK

theorem oneSB10 {b₀ e₀ δ k K' f₀ Llo UB KU JB KJ QB KQ : ℝ} (hb₀ : 0 < b₀) (he₀ : 0 < e₀)
    (hδ : 0 < δ) (hk : 0 < k) (hK' : 0 ≤ K') (hf₀ : 0 ≤ f₀) (_hLlo : 0 < Llo) (hUB0 : 0 ≤ UB)
    (hUB : UB ≤ KU * Y) (hJB0 : 0 ≤ JB) (hJB : JB ≤ KJ * Y) (hQB0 : 0 ≤ QB) (hQB : QB ≤ KQ * Y)
    (hδL : 81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo)) ≤ 1 / 4)
    (hYK : (9 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) * C₀ * 2 / (e₀ * δ) +
      41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ)))) +
      81 / 4 * (C₀ * K') * (KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
        (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2))) / (1 / 4) ≤ Y) :
    9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (e₀ * R / 2 * δ) + 41 * ((QB / k) ^ 3 * (K' *
      (C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (m * (e₀ * R / 2) * δ)))) +
      81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo) + (QB / k) ^ 3 *
        (Real.exp 1 * f₀) * (b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m)) ≤
      1 / 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  have hKU := Kpow_nonneg1 hY hUB0 hUB
  have hKQ := Kpow_nonneg (a := 1) hY hQB0 (by rw [pow_one]; exact hQB)
  have hin := H.one_inner hb₀ he₀ hδ hUB0 hUB hJB0 hJB
  have h := H.one_JL hb₀ hUB0 hUB hJB0 hJB
  have hL := H.one_Lhi hb₀ hUB0 hUB
  have ht := H.one_tau hUB0 hUB
  have hRm : 1 / R ≤ Y ^ 4 / m := by
    rw [div_le_div_iff₀ hR hm, one_mul]; exact H.g
  set KJL := KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) with hKJL
  have hKJL0 : 0 ≤ KJL := by positivity
  have b1 : 9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (e₀ * R / 2 * δ) ≤
      9 * KJL * C₀ * 2 / (e₀ * δ) * Y ^ 8 / m := by
    have e : 9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (e₀ * R / 2 * δ) =
        9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) * 2 / (e₀ * δ) * (1 / R) := by field_simp
    rw [e]
    have h9 : 9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) * 2 / (e₀ * δ) ≤
        9 * (KJL * Y ^ 4) * 2 / (e₀ * δ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc 9 * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) * 2 / (e₀ * δ) * (1 / R) ≤
          9 * (KJL * Y ^ 4) * 2 / (e₀ * δ) * (Y ^ 4 / m) :=
          mul_le_mul h9 hRm (by positivity) (by positivity)
      _ = 9 * KJL * 2 / (e₀ * δ) * Y ^ 8 / m := by ring
      _ ≤ 9 * KJL * C₀ * 2 / (e₀ * δ) * Y ^ 8 / m := by
          apply div_le_div_of_nonneg_right _ hm.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
  have hQ3 : (QB / k) ^ 3 ≤ KQ ^ 3 / k ^ 3 * Y ^ 3 := by
    rw [div_pow]
    calc QB ^ 3 / k ^ 3 ≤ (KQ * Y) ^ 3 / k ^ 3 := by gcongr
      _ = KQ ^ 3 / k ^ 3 * Y ^ 3 := by ring
  have hin0 : 0 ≤ C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) / (m * (e₀ * R / 2) * δ) := by
    positivity
  have b2 : 41 * ((QB / k) ^ 3 * (K' * (C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
      (m * (e₀ * R / 2) * δ)))) ≤
      41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * KJL / (e₀ * δ)))) * Y ^ 8 / m := by
    calc 41 * ((QB / k) ^ 3 * (K' * (C₀ / m + R * (JB ^ 2 * (b₀ * C₀ ^ 2 * UB ^ 2)) /
          (m * (e₀ * R / 2) * δ)))) ≤
          41 * (KQ ^ 3 / k ^ 3 * Y ^ 3 * (K' * ((C₀ + 2 * KJL / (e₀ * δ)) * Y ^ 4 / m))) := by
          gcongr
      _ = 41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * KJL / (e₀ * δ)))) * Y ^ 7 / m := by ring
      _ ≤ 41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * KJL / (e₀ * δ)))) * Y ^ 8 / m := by
          gcongr
          · exact H.Y1
          · norm_num
  have hLt : b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m ≤
      (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 3 / m := by
    have h1 : b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) ≤
        b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2 * (C₀ * KU * Y / m) :=
      mul_le_mul hL ht (by positivity) (by positivity)
    have h2 : b₀ * C₀ ^ 2 * UB ^ 2 / m ≤ b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 3 / m := by
      refine div_le_div_of_nonneg_right (hL.trans ?_) hm.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.Y1 (by norm_num)) (by positivity)
    calc b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m ≤
          b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 2 * (C₀ * KU * Y / m) + b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 3 / m :=
          add_le_add h1 h2
      _ = (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 3 / m := by ring
  have b3 : (QB / k) ^ 3 * (Real.exp 1 * f₀) *
      (b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m) ≤
      KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
        (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 8 / m := by
    have hLt0 : 0 ≤ b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m := by
      positivity
    calc (QB / k) ^ 3 * (Real.exp 1 * f₀) *
          (b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m) ≤
          KQ ^ 3 / k ^ 3 * Y ^ 3 * (Real.exp 1 * f₀) *
            ((b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 3 / m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQ3 (by positivity)) hLt hLt0 (by positivity)
      _ = KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
            (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 6 / m := by ring
      _ ≤ KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
            (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 8 / m := by
          gcongr
          · exact H.Y1
          · norm_num
  set Ksum := 9 * KJL * C₀ * 2 / (e₀ * δ) +
      41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * KJL / (e₀ * δ)))) +
      81 / 4 * (C₀ * K') * (KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
        (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2)) with hKsum
  have hsmall : Ksum * Y ^ 8 / m ≤ 1 / 4 :=
    (ysm H.Y1 H.mY (by norm_num) (by positivity)).trans (yle hY (by norm_num) hYK)
  have e : Ksum * Y ^ 8 / m = 9 * KJL * C₀ * 2 / (e₀ * δ) * Y ^ 8 / m +
      41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * KJL / (e₀ * δ)))) * Y ^ 8 / m +
      81 / 4 * (C₀ * K') * (KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
        (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2) * Y ^ 8 / m) := by
    rw [hKsum]; ring
  have b3' := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 81 / 4 * (C₀ * K'))
  have : 81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo) + (QB / k) ^ 3 *
        (Real.exp 1 * f₀) * (b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m)) =
      81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo)) + 81 / 4 * (C₀ * K') * ((QB / k) ^ 3 *
        (Real.exp 1 * f₀) * (b₀ * C₀ ^ 2 * UB ^ 2 * (C₀ * UB / m) + b₀ * C₀ ^ 2 * UB ^ 2 / m)) := by
    ring
  rw [this]
  linarith

theorem oneSB11 {PB KP : ℝ} (hPB : PB ≤ KP * Y ^ 2) (hYK : 2 * KP ≤ Y) : 2 * PB ≤ m ^ 2 := by
  rw [H.m2]
  calc 2 * PB ≤ 2 * KP * Y ^ 2 := by linarith
    _ ≤ Y ^ 8000 := ydom H.Y1 hYK (by norm_num)

end YReg

end WLUpper
