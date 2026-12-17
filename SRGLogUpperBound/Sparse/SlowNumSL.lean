/-
# The slow balanced regime: the numeric conditions of the small/large alternative

Each lemma verifies one of the conditions `SΩ`, `SP`, `S1`–`S19` (no `S8`) of `slBranch` for
`d/n ∈ [1/(C₀mR), C₀/(mR)]`, `κ ∈ [m²/b₀, b₀m²]`, `s_H = d₀m`, `t = e₀R`, from bounds
`PB ≤ K_P Y⁹`, `QB ≤ K_Q Y²⁶`, `U_H ≤ K_U m Y⁴`, `c₂R/(4Y⁸) ≤ s_L ≤ c₂R` and `Y` large.
-/
import SRGLogUpperBound.Sparse.SlowAsymp

open Finset

namespace WLUpper

theorem Kpow_nonneg {K x Y : ℝ} {a : ℕ} (hY : 0 < Y) (hx0 : 0 ≤ x) (hx : x ≤ K * Y ^ a) :
    0 ≤ K := by
  by_contra hc; push Not at hc
  have : K * Y ^ a < 0 := mul_neg_of_neg_of_pos hc (by positivity)
  linarith

theorem kAdj_Y {c P Q f a KP KQ Y : ℝ} (hY : 1 ≤ Y) (hP0 : 0 ≤ P) (hP : P ≤ KP * Y ^ 9)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ KQ * Y ^ 26) : kAdj c P Q f a ≤ kAdj c KP KQ f a * Y ^ 26 := by
  have hY0 : 0 < Y := by linarith
  have hKP := Kpow_nonneg hY0 hP0 hP
  have hKQ := Kpow_nonneg hY0 hQ0 hQ
  unfold kAdj
  set N : ℝ := (⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a)⌉₊ : ℝ) with hN
  set kc := keepC (cseq c 3 / 2) with hkc
  have hkc : 0 ≤ kc := by rw [hkc]; unfold keepC; positivity
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : P ^ 2 ≤ KP ^ 2 * Y ^ 26 := by
    calc P ^ 2 ≤ (KP * Y ^ 9) ^ 2 := pow_le_pow_left₀ hP0 hP 2
      _ = KP ^ 2 * Y ^ 18 := by ring
      _ ≤ KP ^ 2 * Y ^ 26 := by gcongr; first | exact hY | norm_num
  have h2 : Q / kc ≤ KQ / kc * Y ^ 26 := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hkc
  have e : (N ^ 2 * (8 / kc) ^ 2 * KP ^ 2 + 36 * N * (KQ / kc)) * Y ^ 26 =
      N ^ 2 * (8 / kc) ^ 2 * (KP ^ 2 * Y ^ 26) + 36 * N * (KQ / kc * Y ^ 26) := by ring
  rw [e]
  gcongr

theorem slH_Y {C₀ CR c P Q KP KQ Y : ℝ} {J : ℕ} (hY : 1 ≤ Y) (hkH : 0 ≤ kH C₀ CR)
    (hk : 0 < cseq c 3) (hP0 : 0 ≤ P) (hP : P ≤ KP * Y ^ 9) (hQ0 : 0 ≤ Q) (hQ : Q ≤ KQ * Y ^ 26) :
    slH C₀ CR c P Q J ≤ slH C₀ CR c KP KQ J * Y ^ 87 := by
  have hY0 : 0 < Y := by linarith
  have hKP := Kpow_nonneg hY0 hP0 hP
  have hKQ := Kpow_nonneg hY0 hQ0 hQ
  unfold slH
  set k := cseq c 3
  have h1 : 1 + P ≤ (1 + KP) * Y ^ 9 := by
    have : 1 ≤ Y ^ 9 := one_le_pow₀ hY
    nlinarith
  have hP3 : P ^ 3 ≤ KP ^ 3 * Y ^ 78 := by
    calc P ^ 3 ≤ (KP * Y ^ 9) ^ 3 := pow_le_pow_left₀ hP0 hP 3
      _ = KP ^ 3 * Y ^ 27 := by ring
      _ ≤ KP ^ 3 * Y ^ 78 := by gcongr; first | exact hY | norm_num
  have hQ3 : Q ^ 3 ≤ KQ ^ 3 * Y ^ 78 := by
    calc Q ^ 3 ≤ (KQ * Y ^ 26) ^ 3 := pow_le_pow_left₀ hQ0 hQ 3
      _ = KQ ^ 3 * Y ^ 78 := by ring
  have h2 : 4 * J * P ^ 3 / k ^ 6 + 16 * J * Q ^ 3 / k ^ 9 ≤
      (4 * J * KP ^ 3 / k ^ 6 + 16 * J * KQ ^ 3 / k ^ 9) * Y ^ 78 := by
    have e : (4 * J * KP ^ 3 / k ^ 6 + 16 * J * KQ ^ 3 / k ^ 9) * Y ^ 78 =
        4 * J * (KP ^ 3 * Y ^ 78) / k ^ 6 + 16 * J * (KQ ^ 3 * Y ^ 78) / k ^ 9 := by ring
    rw [e]
    gcongr
  have e : kH C₀ CR * (1 + KP) * (4 * J * KP ^ 3 / k ^ 6 + 16 * J * KQ ^ 3 / k ^ 9) * Y ^ 87 =
      kH C₀ CR * ((1 + KP) * Y ^ 9) * ((4 * J * KP ^ 3 / k ^ 6 + 16 * J * KQ ^ 3 / k ^ 9) * Y ^ 78) := by
    ring
  rw [e]
  have h3 : 0 ≤ 4 * J * P ^ 3 / k ^ 6 + 16 * J * Q ^ 3 / k ^ 9 := by positivity
  gcongr

namespace YReg

variable {Y m R C₀ : ℝ} (H : YReg Y m R C₀)
include H

theorem m2 : m ^ 2 = Y ^ 8000 := by rw [H.mY]; ring

theorem Rm : R / m ≤ C₀ := by rw [div_le_iff₀ H.m0]; exact H.R2

/-- `SΩ`. -/
theorem slOmega {e₀ cq PB KP : ℝ} (he₀ : 0 ≤ e₀) (hcq : 0 < cq)
    (he : 48 * e₀ * C₀ ^ 2 ≤ cq ^ 2 / 80) (hPB : PB ≤ KP * Y ^ 9) (hKP : 0 ≤ KP)
    (hYK : 32 * KP / (cq ^ 2 / 80) ≤ Y) :
    48 * (e₀ * R) * R * (C₀ / (m * R)) + 32 * PB / m ^ 2 ≤ cq ^ 2 / 40 := by
  have hm := H.m0; have hR := H.R0; have hC := H.C₀1
  have h1 : 48 * (e₀ * R) * R * (C₀ / (m * R)) ≤ 48 * e₀ * C₀ ^ 2 := by
    have e : 48 * (e₀ * R) * R * (C₀ / (m * R)) = 48 * e₀ * C₀ * (R / m) := by field_simp
    rw [e, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left H.Rm (by positivity)
  have h2 : 32 * PB / m ^ 2 ≤ cq ^ 2 / 80 := by
    have hm2 : m ≤ m ^ 2 := by nlinarith [H.m1]
    have hK0 : 0 ≤ 32 * KP * Y ^ 9 := mul_nonneg (mul_nonneg (by norm_num) hKP) (pow_nonneg H.Y0.le 9)
    calc 32 * PB / m ^ 2 ≤ 32 * KP * Y ^ 9 / m := div_le_div₀ hK0 (by linarith) hm hm2
      _ ≤ 32 * KP / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
      _ ≤ cq ^ 2 / 80 := yle H.Y0 (by positivity) hYK
  linarith

/-- `SP`. -/
theorem slSP {k PB KP : ℝ} {J : ℕ} (hk : 0 < k) (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 9)
    (hYK : 8 * J * KP ^ 3 / k ^ 6 ≤ Y) : 8 * J * PB ^ 3 / k ^ 6 ≤ m ^ 2 := by
  rw [H.m2]
  have h3 : PB ^ 3 ≤ (KP * Y ^ 9) ^ 3 := pow_le_pow_left₀ hPB0 hPB 3
  calc 8 * J * PB ^ 3 / k ^ 6 ≤ 8 * J * (KP * Y ^ 9) ^ 3 / k ^ 6 := by gcongr
    _ = 8 * J * KP ^ 3 / k ^ 6 * Y ^ 27 := by ring
    _ ≤ Y ^ 8000 := ydom H.Y1 hYK (by norm_num)

/-- `S1`. -/
theorem slS1 {UH KU : ℝ} (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4) (hYK : C₀ * KU ≤ Y) :
    C₀ / (m * R) * UH ≤ 1 := by
  have hm := H.m0; have hR := H.R0; have hC := H.C₀1
  have hKU : 0 ≤ KU := by
    by_contra hc; push Not at hc
    have : KU * m * Y ^ 4 < 0 := by
      have := mul_neg_of_neg_of_pos hc hm
      exact mul_neg_of_neg_of_pos this (pow_pos H.Y0 4)
    linarith
  calc C₀ / (m * R) * UH ≤ C₀ / (m * R) * (KU * m * Y ^ 4) :=
        mul_le_mul_of_nonneg_left hUH (by positivity)
    _ = C₀ * KU * Y ^ 4 / R := by field_simp
    _ ≤ C₀ * KU / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ 1 := yle H.Y0 one_pos (by rw [div_one]; exact hYK)

/-- `S2`. -/
theorem slS2 {e₀ d₀ : ℝ} (he₀ : 0 ≤ e₀) (he : e₀ * C₀ < d₀) : e₀ * R < d₀ * m := by
  have hm := H.m0
  calc e₀ * R ≤ e₀ * (C₀ * m) := mul_le_mul_of_nonneg_left H.R2 he₀
    _ = e₀ * C₀ * m := by ring
    _ < d₀ * m := mul_lt_mul_of_pos_right he hm

theorem KU_nonneg {UH KU : ℝ} (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4) : 0 ≤ KU := by
  have hm := H.m0; have hY := H.Y0
  by_contra hc; push Not at hc
  have : KU * m * Y ^ 4 < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hm) (by positivity)
  linarith

/-- Bounds on `Z_h`, `W_h`, `X`. -/
theorem slZW {b₀ UH KU : ℝ} (hb₀ : 0 < b₀) (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4) :
    b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2 ≤ b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 16 ∧
    b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 3 ≤ b₀ * C₀ ^ 2 * KU ^ 3 * m * Y ^ 20 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  have hKU := H.KU_nonneg hUH0 hUH
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR]; exact H.g
  have hg2 : (m / R) ^ 2 ≤ (Y ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hg 2
  have e2 : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2 = b₀ * C₀ ^ 2 * (UH / m) ^ 2 * (m / R) ^ 2 := by
    field_simp
  have e3 : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 3 =
      b₀ * C₀ ^ 2 * (UH / m) ^ 3 * (m / R) ^ 2 * m := by
    field_simp
  have hu : UH / m ≤ KU * Y ^ 4 := by rw [div_le_iff₀ hm]; linarith
  have hu0 : 0 ≤ UH / m := by positivity
  constructor
  · rw [e2]
    calc b₀ * C₀ ^ 2 * (UH / m) ^ 2 * (m / R) ^ 2 ≤ b₀ * C₀ ^ 2 * (KU * Y ^ 4) ^ 2 * (Y ^ 4) ^ 2 := by
          gcongr
      _ = b₀ * C₀ ^ 2 * KU ^ 2 * Y ^ 16 := by ring
  · rw [e3]
    calc b₀ * C₀ ^ 2 * (UH / m) ^ 3 * (m / R) ^ 2 * m ≤
          b₀ * C₀ ^ 2 * (KU * Y ^ 4) ^ 3 * (Y ^ 4) ^ 2 * m := by gcongr
      _ = b₀ * C₀ ^ 2 * KU ^ 3 * m * Y ^ 20 := by ring

/-- Lower bounds on `Z_l`, `W_l` and the other lower quantities. -/
theorem slLow {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) :
    d₀ ^ 2 / (b₀ * C₀ ^ 4) ≤ m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 2 ∧
    d₀ ^ 3 / (b₀ * C₀ ^ 4) * m ≤ m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3 ∧
    d₀ ^ 3 / (b₀ * C₀ ^ 5) * R ≤ m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3 ∧
    d₀ ^ 2 / (b₀ * C₀ ^ 2) * m ^ 2 ≤ m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2 ∧
    d₀ ^ 4 / (b₀ * C₀ ^ 6) ≤ m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 3 * (d₀ * m) ^ 4 := by
  have hm := H.m0; have hR := H.R0; have hC := H.C₀1
  have hC0 : 0 < C₀ := by linarith
  have hRm : R / m ≤ C₀ := H.Rm
  have hmR : 1 / C₀ ≤ m / R := by
    rw [div_le_div_iff₀ hC0 hR]; linarith [H.R2]
  have e1 : m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 2 = d₀ ^ 2 / (b₀ * C₀ ^ 2) * (m / R) ^ 2 := by
    field_simp
  have e2 : m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3 =
      d₀ ^ 3 / (b₀ * C₀ ^ 2) * (m / R) ^ 2 * m := by field_simp
  have e3 : m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2 = d₀ ^ 2 / (b₀ * C₀) * (m / R) * m ^ 2 := by
    field_simp
  have e4 : m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 3 * (d₀ * m) ^ 4 = d₀ ^ 4 / (b₀ * C₀ ^ 3) * (m / R) ^ 3 := by
    field_simp
  have hg2 : (1 / C₀) ^ 2 ≤ (m / R) ^ 2 := pow_le_pow_left₀ (by positivity) hmR 2
  have hg3 : (1 / C₀) ^ 3 ≤ (m / R) ^ 3 := pow_le_pow_left₀ (by positivity) hmR 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc d₀ ^ 2 / (b₀ * C₀ ^ 4) = d₀ ^ 2 / (b₀ * C₀ ^ 2) * (1 / C₀) ^ 2 := by field_simp
      _ ≤ d₀ ^ 2 / (b₀ * C₀ ^ 2) * (m / R) ^ 2 := by gcongr
  · rw [e2]
    calc d₀ ^ 3 / (b₀ * C₀ ^ 4) * m = d₀ ^ 3 / (b₀ * C₀ ^ 2) * (1 / C₀) ^ 2 * m := by field_simp
      _ ≤ d₀ ^ 3 / (b₀ * C₀ ^ 2) * (m / R) ^ 2 * m := by gcongr
  · rw [e2]
    have h1 : R ≤ C₀ * m := H.R2
    calc d₀ ^ 3 / (b₀ * C₀ ^ 5) * R ≤ d₀ ^ 3 / (b₀ * C₀ ^ 5) * (C₀ * m) := by gcongr
      _ = d₀ ^ 3 / (b₀ * C₀ ^ 2) * (1 / C₀) ^ 2 * m := by field_simp
      _ ≤ d₀ ^ 3 / (b₀ * C₀ ^ 2) * (m / R) ^ 2 * m := by gcongr
  · rw [e3]
    calc d₀ ^ 2 / (b₀ * C₀ ^ 2) * m ^ 2 = d₀ ^ 2 / (b₀ * C₀) * (1 / C₀) * m ^ 2 := by field_simp
      _ ≤ d₀ ^ 2 / (b₀ * C₀) * (m / R) * m ^ 2 := by gcongr
  · rw [e4]
    calc d₀ ^ 4 / (b₀ * C₀ ^ 6) = d₀ ^ 4 / (b₀ * C₀ ^ 3) * (1 / C₀) ^ 3 := by field_simp
      _ ≤ d₀ ^ 4 / (b₀ * C₀ ^ 3) * (m / R) ^ 3 := by gcongr

/-- `S3`. -/
theorem slS3 {b₀ d₀ k PB QB KP KQ : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hk : 0 < k)
    (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 9) (hQB0 : 0 ≤ QB) (hQB : QB ≤ KQ * Y ^ 26)
    (hYK : KP ^ 2 * (b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) + 2 * (C₀ * KQ ^ 2 / k ^ 2)) /
      (k ^ 2 / 12) ^ 2 ≤ Y) :
    PB ^ 2 * (1 / (k ^ 2 * (m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2)) +
      2 * (R * ((QB / k) ^ 2 * (C₀ / (m * R))))) ≤ (k ^ 2 / 12) ^ 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  have hm1 := H.m1
  obtain ⟨-, -, -, l4, -⟩ := H.slLow hb₀ hd₀
  have hKP : 0 ≤ KP := Kpow_nonneg hY hPB0 hPB
  have hKQ2 : 0 ≤ KQ ^ 2 := sq_nonneg _
  have b1 : 1 / (k ^ 2 * (m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2)) ≤
      b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) * Y ^ 52 / m := by
    have hq : 0 < d₀ ^ 2 / (b₀ * C₀ ^ 2) * m ^ 2 := by positivity
    calc 1 / (k ^ 2 * (m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2)) ≤
          1 / (k ^ 2 * (d₀ ^ 2 / (b₀ * C₀ ^ 2) * m ^ 2)) := by gcongr
      _ = b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) / m / m := by field_simp
      _ ≤ b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) / m := div_le_self (by positivity) hm1
      _ ≤ b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) * Y ^ 52 / m := by
          gcongr; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ H.Y1)
  have b2 : R * ((QB / k) ^ 2 * (C₀ / (m * R))) ≤ C₀ * KQ ^ 2 / k ^ 2 * Y ^ 52 / m := by
    have e : R * ((QB / k) ^ 2 * (C₀ / (m * R))) = C₀ / k ^ 2 * QB ^ 2 / m := by field_simp
    rw [e]
    have : QB ^ 2 ≤ (KQ * Y ^ 26) ^ 2 := pow_le_pow_left₀ hQB0 hQB 2
    calc C₀ / k ^ 2 * QB ^ 2 / m ≤ C₀ / k ^ 2 * (KQ * Y ^ 26) ^ 2 / m := by gcongr
      _ = C₀ * KQ ^ 2 / k ^ 2 * Y ^ 52 / m := by ring
  have hP2 : PB ^ 2 ≤ (KP * Y ^ 9) ^ 2 := pow_le_pow_left₀ hPB0 hPB 2
  calc PB ^ 2 * (1 / (k ^ 2 * (m ^ 2 / b₀ * (1 / (C₀ * m * R)) * (d₀ * m) ^ 2)) +
        2 * (R * ((QB / k) ^ 2 * (C₀ / (m * R))))) ≤
        (KP * Y ^ 9) ^ 2 * (b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) * Y ^ 52 / m +
          2 * (C₀ * KQ ^ 2 / k ^ 2 * Y ^ 52 / m)) := by gcongr
    _ = KP ^ 2 * (b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) + 2 * (C₀ * KQ ^ 2 / k ^ 2)) * Y ^ 70 / m := by
        ring
    _ ≤ KP ^ 2 * (b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) + 2 * (C₀ * KQ ^ 2 / k ^ 2)) / Y :=
        ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ (k ^ 2 / 12) ^ 2 := yle hY (by positivity) hYK

/-- `S4`. -/
theorem slS4 {b₀ d₀ k QB KQ UH KU Wl Wh : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hk : 0 < k)
    (hQB0 : 0 ≤ QB) (hQB : QB ≤ KQ * Y ^ 26) (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4)
    (hWl : Wl = m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3)
    (hWh : Wh = b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 3)
    (hYK : (4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) + 8 * C₀ * KQ ^ 3 / k ^ 3 +
      162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3) / (1 / 2) ≤ Y) :
    4 / (k ^ 3 * Wl) + 8 * (R * ((QB / k) ^ 3 * (C₀ / (m * R)))) +
      162 * R * (C₀ / (m * R)) * (QB / k) ^ 3 * Wh / m ≤ 1 / 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  obtain ⟨-, l2, -, -, -⟩ := H.slLow hb₀ hd₀
  obtain ⟨-, z2⟩ := H.slZW hb₀ hUH0 hUH
  have hKQ := Kpow_nonneg hY hQB0 hQB
  have hKU := H.KU_nonneg hUH0 hUH
  rw [← hWl] at l2; rw [← hWh] at z2
  have hY98 : 1 ≤ Y ^ 98 := one_le_pow₀ H.Y1
  have hQ3 : QB ^ 3 ≤ (KQ * Y ^ 26) ^ 3 := pow_le_pow_left₀ hQB0 hQB 3
  have b1 : 4 / (k ^ 3 * Wl) ≤ 4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) * Y ^ 98 / m := by
    calc 4 / (k ^ 3 * Wl) ≤ 4 / (k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4) * m)) := by gcongr
      _ = 4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) / m := by field_simp
      _ ≤ 4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) * Y ^ 98 / m := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hY98
  have b2 : R * ((QB / k) ^ 3 * (C₀ / (m * R))) ≤ C₀ * KQ ^ 3 / k ^ 3 * Y ^ 98 / m := by
    have e : R * ((QB / k) ^ 3 * (C₀ / (m * R))) = C₀ / k ^ 3 * QB ^ 3 / m := by field_simp
    rw [e]
    calc C₀ / k ^ 3 * QB ^ 3 / m ≤ C₀ / k ^ 3 * (KQ * Y ^ 26) ^ 3 / m := by gcongr
      _ = C₀ * KQ ^ 3 / k ^ 3 * Y ^ 78 / m := by ring
      _ ≤ C₀ * KQ ^ 3 / k ^ 3 * Y ^ 98 / m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ H.Y1 (by norm_num)) (by positivity)) hm.le
  have b3 : 162 * R * (C₀ / (m * R)) * (QB / k) ^ 3 * Wh / m ≤
      162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3 * Y ^ 98 / m := by
    have e : 162 * R * (C₀ / (m * R)) * (QB / k) ^ 3 * Wh / m =
        162 * C₀ / k ^ 3 * QB ^ 3 * (Wh / m) / m := by field_simp
    rw [e]
    have hW : Wh / m ≤ b₀ * C₀ ^ 2 * KU ^ 3 * Y ^ 20 := by
      rw [div_le_iff₀ hm]; linarith
    have hW0 : 0 ≤ Wh / m := by rw [hWh]; positivity
    calc 162 * C₀ / k ^ 3 * QB ^ 3 * (Wh / m) / m ≤
          162 * C₀ / k ^ 3 * (KQ * Y ^ 26) ^ 3 * (b₀ * C₀ ^ 2 * KU ^ 3 * Y ^ 20) / m := by gcongr
      _ = 162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3 * Y ^ 98 / m := by ring
  calc 4 / (k ^ 3 * Wl) + 8 * (R * ((QB / k) ^ 3 * (C₀ / (m * R)))) +
        162 * R * (C₀ / (m * R)) * (QB / k) ^ 3 * Wh / m ≤
        4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) * Y ^ 98 / m + 8 * (C₀ * KQ ^ 3 / k ^ 3 * Y ^ 98 / m) +
          162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3 * Y ^ 98 / m := by linarith
    _ = (4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) + 8 * C₀ * KQ ^ 3 / k ^ 3 +
          162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3) * Y ^ 98 / m := by ring
    _ ≤ (4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) + 8 * C₀ * KQ ^ 3 / k ^ 3 +
          162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3) / Y :=
        ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ 1 / 2 := yle hY (by norm_num) hYK

/-- `S5`. -/
theorem slS5 {b₀ d₀ k Wl : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hk : 0 < k)
    (hWl : Wl = m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3)
    (hYK : 2 / (k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4))) ≤ Y) : 2 ≤ k ^ 3 * Wl := by
  have hm := H.m0; have hY := H.Y0; have hC := H.C₀1
  obtain ⟨-, l2, -, -, -⟩ := H.slLow hb₀ hd₀
  rw [← hWl] at l2
  have hYm : Y ≤ m := by
    rw [H.mY]; calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4000 := pow_le_pow_right₀ H.Y1 (by norm_num)
  have h1 : 2 ≤ k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4)) * m := by
    rw [div_le_iff₀ (by positivity)] at hYK; nlinarith
  calc (2 : ℝ) ≤ k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4)) * m := h1
    _ = k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4) * m) := by ring
    _ ≤ k ^ 3 * Wl := by gcongr

/-- `S6`. -/
theorem slS6 {b₀ UH KU Wh : ℝ} (hb₀ : 0 < b₀) (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4)
    (hWh : Wh = b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 3)
    (hYK : 81 * b₀ * C₀ ^ 3 * KU ^ 3 ≤ Y) : 81 * (C₀ / (m * R)) * Wh ≤ 1 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  obtain ⟨-, z2⟩ := H.slZW hb₀ hUH0 hUH
  have hKU := H.KU_nonneg hUH0 hUH
  rw [← hWh] at z2
  calc 81 * (C₀ / (m * R)) * Wh ≤ 81 * (C₀ / (m * R)) * (b₀ * C₀ ^ 2 * KU ^ 3 * m * Y ^ 20) := by
        gcongr
    _ = 81 * b₀ * C₀ ^ 3 * KU ^ 3 * Y ^ 20 / R := by field_simp
    _ ≤ 81 * b₀ * C₀ ^ 3 * KU ^ 3 / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ 1 := yle hY one_pos (by rw [div_one]; exact hYK)

/-- `S7`. -/
theorem slS7 {b₀ d₀ k CR Wl : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hk : 0 < k) (hCR0 : 0 ≤ CR)
    (hWl : Wl = m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 3)
    (hCR : 2 * (b₀ * C₀ ^ 5) ≤ CR * k ^ 3 * d₀ ^ 3) : 2 * R ≤ CR * (k ^ 3 * Wl) := by
  have hR := H.R0; have hC := H.C₀1
  obtain ⟨-, -, l3, -, -⟩ := H.slLow hb₀ hd₀
  rw [← hWl] at l3
  have h1 : 2 * R ≤ CR * k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 5) * R) := by
    have e : CR * k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 5) * R) = CR * k ^ 3 * d₀ ^ 3 / (b₀ * C₀ ^ 5) * R := by
      ring
    rw [e]
    have : 2 ≤ CR * k ^ 3 * d₀ ^ 3 / (b₀ * C₀ ^ 5) := by rw [le_div_iff₀ (by positivity)]; exact hCR
    nlinarith
  calc 2 * R ≤ CR * k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 5) * R) := h1
    _ ≤ CR * k ^ 3 * Wl := by gcongr
    _ = CR * (k ^ 3 * Wl) := by ring

/-- `S9`. -/
theorem slS9 {b₀ d₀ k δ Zl : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hk : 0 < k)
    (hZl : Zl = m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 2 * (d₀ * m) ^ 2)
    (hδ : 4 * δ < k ^ 6 * (d₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3) : 4 * δ < k ^ 6 * Zl ^ 3 := by
  have hC := H.C₀1
  obtain ⟨l1, -, -, -, -⟩ := H.slLow hb₀ hd₀
  rw [← hZl] at l1
  have : (d₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 ≤ Zl ^ 3 := pow_le_pow_left₀ (by positivity) l1 3
  calc 4 * δ < k ^ 6 * (d₀ ^ 2 / (b₀ * C₀ ^ 4)) ^ 3 := hδ
    _ ≤ k ^ 6 * Zl ^ 3 := by gcongr

/-- `S10`. -/
theorem slS10 {δ Xv KX : ℝ} (hδ : 0 < δ) (hX : Xv ≤ KX * Y ^ 48) (hYK : KX / δ ≤ Y) :
    Xv ≤ m * δ := by
  rw [H.mY, mul_comm]
  exact hX.trans (ydom' H.Y1 hδ hYK (by norm_num))

/-- `S11`. -/
theorem slS11 {b₀ d₀ f₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : 0 < d₀) (hf₀ : 0 ≤ f₀)
    (hf : b₀ * C₀ ^ 6 < f₀ * d₀ ^ 4) :
    1 < f₀ * (m ^ 2 / b₀ * (1 / (C₀ * m * R)) ^ 3 * (d₀ * m) ^ 4) := by
  have hC := H.C₀1
  obtain ⟨-, -, -, -, l5⟩ := H.slLow hb₀ hd₀
  have h1 : 1 < f₀ * (d₀ ^ 4 / (b₀ * C₀ ^ 6)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; linarith
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left l5 hf₀)

/-- `S12`. -/
theorem slS12 {b₀ e₀ f₀ : ℝ} (hb₀ : 0 < b₀) (_he₀ : 0 ≤ e₀) (hf₀ : 0 ≤ f₀)
    (he : Real.exp 1 * f₀ * (b₀ * C₀ ^ 4 * e₀ ^ 4) < 1) :
    Real.exp 1 * f₀ * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * (e₀ * R) ^ 4) < 1 := by
  have hm := H.m0; have hR := H.R0; have hC := H.C₀1
  have e : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * (e₀ * R) ^ 4 = b₀ * C₀ ^ 3 * e₀ ^ 4 * (R / m) := by
    field_simp
  rw [e]
  have h1 : b₀ * C₀ ^ 3 * e₀ ^ 4 * (R / m) ≤ b₀ * C₀ ^ 4 * e₀ ^ 4 := by
    calc b₀ * C₀ ^ 3 * e₀ ^ 4 * (R / m) ≤ b₀ * C₀ ^ 3 * e₀ ^ 4 * C₀ := by gcongr; exact H.Rm
      _ = b₀ * C₀ ^ 4 * e₀ ^ 4 := by ring
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) he

/-- `R·(C₀/(mR)) + A₂ ≤ (C₀² + K_{A2}) Y⁶⁰/R`. -/
theorem slRA2 {sL c₂ δ UH KU Xv KX A2 : ℝ} (hc₂ : 0 < c₂) (hδ : 0 < δ) (hsL0 : 0 < sL)
    (hsL : c₂ * R / (4 * Y ^ 8) ≤ sL) (hUH0 : 0 ≤ UH) (hUH : UH ≤ KU * m * Y ^ 4) (hX0 : 0 ≤ Xv)
    (hX : Xv ≤ KX * Y ^ 48) (hA2 : A2 = R * UH * (C₀ / (m * R)) * Xv / (m * sL * δ)) :
    R * (C₀ / (m * R)) + A2 ≤ (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ)) * Y ^ 60 / R := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  have hKU := H.KU_nonneg hUH0 hUH
  have hKX := Kpow_nonneg hY hX0 hX
  have hY60 : 1 ≤ Y ^ 60 := one_le_pow₀ H.Y1
  have b1 : R * (C₀ / (m * R)) ≤ C₀ ^ 2 * Y ^ 60 / R := by
    have e : R * (C₀ / (m * R)) = C₀ / m := by field_simp
    rw [e, div_le_div_iff₀ hm hR]
    have h1 : C₀ * R ≤ C₀ * (C₀ * m) := mul_le_mul_of_nonneg_left H.R2 (by linarith)
    have h2 : C₀ * (C₀ * m) ≤ C₀ ^ 2 * Y ^ 60 * m := by
      have e2 : C₀ * (C₀ * m) = C₀ ^ 2 * 1 * m := by ring
      rw [e2]; gcongr
    linarith
  have b2 : A2 ≤ 4 * C₀ * KU * KX / (c₂ * δ) * Y ^ 60 / R := by
    have e : A2 = C₀ * UH * Xv / (m ^ 2 * sL * δ) := by rw [hA2]; field_simp
    rw [e]
    have hd : m ^ 2 * (c₂ * R / (4 * Y ^ 8)) * δ ≤ m ^ 2 * sL * δ := by gcongr
    calc C₀ * UH * Xv / (m ^ 2 * sL * δ) ≤
          C₀ * (KU * m * Y ^ 4) * (KX * Y ^ 48) / (m ^ 2 * (c₂ * R / (4 * Y ^ 8)) * δ) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hd
      _ = 4 * C₀ * KU * KX / (c₂ * δ) * Y ^ 60 / R / m := by field_simp
      _ ≤ 4 * C₀ * KU * KX / (c₂ * δ) * Y ^ 60 / R := div_le_self (by positivity) hm1
  calc R * (C₀ / (m * R)) + A2 ≤ C₀ ^ 2 * Y ^ 60 / R + 4 * C₀ * KU * KX / (c₂ * δ) * Y ^ 60 / R :=
        add_le_add b1 b2
    _ = (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ)) * Y ^ 60 / R := by ring

/-- `S13`. -/
theorem slS13 {b₀ k K₀ K' PB QB KP KQ sL c₂ δ UH KU Xv KX A1 A2 : ℝ} (hb₀ : 0 < b₀) (hk : 0 < k)
    (hK₀ : 0 < K₀) (hK' : 0 ≤ K') (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 9) (hQB0 : 0 ≤ QB)
    (hQB : QB ≤ KQ * Y ^ 26) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hsL0 : 0 < sL)
    (hsL : c₂ * R / (4 * Y ^ 8) ≤ sL) (hUH0 : 0 < UH) (hUH : UH ≤ KU * m * Y ^ 4) (hX0 : 0 < Xv)
    (hX : Xv ≤ KX * Y ^ 48)
    (hA1 : A1 = k ^ 2 * (1 / (C₀ * m * R)) * (m ^ 2 / b₀) * sL ^ 3 * (δ / Xv) / (UH * K₀))
    (hA2 : A2 = R * UH * (C₀ / (m * R)) * Xv / (m * sL * δ))
    (hYK : KP ^ 2 * (64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) +
      2 * (KQ ^ 2 / k ^ 2 * (K' * (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ))))) / (k ^ 2 / 12) ^ 2 ≤ Y) :
    PB ^ 2 * (1 / A1 + 2 * ((QB / k) ^ 2 * (K' * (R * (C₀ / (m * R)) + A2)))) ≤ (k ^ 2 / 12) ^ 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hR1 := H.R1'
  have hKU := H.KU_nonneg hUH0.le hUH
  have hKX := Kpow_nonneg hY hX0.le hX
  have hKP := Kpow_nonneg hY hPB0 hPB
  have hra := H.slRA2 hc₂ hδ hsL0 hsL hUH0.le hUH hX0.le hX hA2
  set KA2 := C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ) with hKA2
  have hKA20 : 0 ≤ KA2 := by positivity
  have b1 : 1 / A1 ≤ 64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) * Y ^ 76 / R := by
    have e : 1 / A1 = C₀ * R * b₀ * Xv * UH * K₀ / (k ^ 2 * m * sL ^ 3 * δ) := by
      rw [hA1]; field_simp
    rw [e]
    have hs3 : (c₂ * R / (4 * Y ^ 8)) ^ 3 ≤ sL ^ 3 := pow_le_pow_left₀ (by positivity) hsL 3
    have hd : k ^ 2 * m * (c₂ * R / (4 * Y ^ 8)) ^ 3 * δ ≤ k ^ 2 * m * sL ^ 3 * δ := by gcongr
    calc C₀ * R * b₀ * Xv * UH * K₀ / (k ^ 2 * m * sL ^ 3 * δ) ≤
          C₀ * R * b₀ * (KX * Y ^ 48) * (KU * m * Y ^ 4) * K₀ /
            (k ^ 2 * m * (c₂ * R / (4 * Y ^ 8)) ^ 3 * δ) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hd
      _ = 64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) * Y ^ 76 / R / R := by
          field_simp; ring
      _ ≤ 64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) * Y ^ 76 / R :=
          div_le_self (by positivity) hR1
  have hQ2 : (QB / k) ^ 2 ≤ KQ ^ 2 / k ^ 2 * Y ^ 52 := by
    rw [div_pow]
    calc QB ^ 2 / k ^ 2 ≤ (KQ * Y ^ 26) ^ 2 / k ^ 2 := by gcongr
      _ = KQ ^ 2 / k ^ 2 * Y ^ 52 := by ring
  have hP2 : PB ^ 2 ≤ KP ^ 2 * Y ^ 18 := by
    calc PB ^ 2 ≤ (KP * Y ^ 9) ^ 2 := pow_le_pow_left₀ hPB0 hPB 2
      _ = KP ^ 2 * Y ^ 18 := by ring
  have hY76 : Y ^ 76 ≤ Y ^ 112 := pow_le_pow_right₀ H.Y1 (by norm_num)
  have hra0 : 0 ≤ R * (C₀ / (m * R)) + A2 := by rw [hA2]; positivity
  have hb1 : 1 / A1 ≤ 64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) * Y ^ 112 / R :=
    b1.trans (by gcongr)
  have hA10 : 0 ≤ 1 / A1 := by rw [hA1]; positivity
  calc PB ^ 2 * (1 / A1 + 2 * ((QB / k) ^ 2 * (K' * (R * (C₀ / (m * R)) + A2)))) ≤
        KP ^ 2 * Y ^ 18 * (64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) * Y ^ 112 / R +
          2 * (KQ ^ 2 / k ^ 2 * Y ^ 52 * (K' * (KA2 * Y ^ 60 / R)))) := by gcongr
    _ = KP ^ 2 * (64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) +
          2 * (KQ ^ 2 / k ^ 2 * (K' * KA2))) * Y ^ 130 / R := by ring
    _ ≤ KP ^ 2 * (64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) +
          2 * (KQ ^ 2 / k ^ 2 * (K' * KA2))) / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ (k ^ 2 / 12) ^ 2 := yle hY (by positivity) hYK

/-- `S14`. -/
theorem slS14 {f₀ k K₀ UH KU : ℝ} (hf₀ : 0 ≤ f₀) (hk : 0 < k) (hK₀ : 0 < K₀) (hUH0 : 0 ≤ UH)
    (hUH : UH ≤ KU * m * Y ^ 4)
    (hYK : 4 * (Real.exp 1 * f₀) * (C₀ * KU) / (k ^ 4 * (1 / K₀)) ≤ Y) :
    4 * (Real.exp 1 * f₀) * (C₀ / (m * R) * UH) ≤ k ^ 4 * (1 / K₀) := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1
  have hKU := H.KU_nonneg hUH0 hUH
  have h1 : C₀ / (m * R) * UH ≤ C₀ * KU * Y ^ 4 / R := by
    calc C₀ / (m * R) * UH ≤ C₀ / (m * R) * (KU * m * Y ^ 4) := by gcongr
      _ = C₀ * KU * Y ^ 4 / R := by field_simp
  calc 4 * (Real.exp 1 * f₀) * (C₀ / (m * R) * UH) ≤
        4 * (Real.exp 1 * f₀) * (C₀ * KU * Y ^ 4 / R) := by gcongr
    _ = 4 * (Real.exp 1 * f₀) * (C₀ * KU) * Y ^ 4 / R := by ring
    _ ≤ 4 * (Real.exp 1 * f₀) * (C₀ * KU) / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ k ^ 4 * (1 / K₀) := yle hY (by positivity) hYK

/-- `S15`. -/
theorem slS15 {b₀ k K₀ K' PB QB KP KQ sL c₂ δ UH KU Xv KX A3 A2 : ℝ} (hb₀ : 0 < b₀) (hk : 0 < k)
    (hK₀ : 0 < K₀) (hK' : 0 ≤ K') (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 9) (hQB0 : 0 ≤ QB)
    (hQB : QB ≤ KQ * Y ^ 26) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hsL0 : 0 < sL)
    (hsL : c₂ * R / (4 * Y ^ 8) ≤ sL) (hUH0 : 0 < UH) (hUH : UH ≤ KU * m * Y ^ 4) (hX0 : 0 < Xv)
    (hX : Xv ≤ KX * Y ^ 48)
    (hA3 : A3 = k ^ 3 * (1 / (C₀ * m * R)) ^ 2 * (m ^ 2 / b₀) * sL ^ 4 * (δ / Xv) / (UH * K₀))
    (hA2 : A2 = R * UH * (C₀ / (m * R)) * Xv / (m * sL * δ))
    (hYK : KP ^ 2 * (512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) +
      8 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ))))) /
        ((k / 2) ^ 2 / 12) ^ 2 ≤ Y) :
    PB ^ 2 * (1 / (A3 / 2) + 8 * ((QB / k) ^ 3 * (K' * (R * (C₀ / (m * R)) + A2)))) ≤
      ((k / 2) ^ 2 / 12) ^ 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hR1 := H.R1'
  have hKU := H.KU_nonneg hUH0.le hUH
  have hKX := Kpow_nonneg hY hX0.le hX
  have hKP := Kpow_nonneg hY hPB0 hPB
  have hKQ := Kpow_nonneg hY hQB0 hQB
  have hra := H.slRA2 hc₂ hδ hsL0 hsL hUH0.le hUH hX0.le hX hA2
  set KA2 := C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ) with hKA2
  have hKA20 : 0 ≤ KA2 := by positivity
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR]; exact H.g
  have b1 : 1 / (A3 / 2) ≤ 512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) * Y ^ 138 / R := by
    have e : 1 / (A3 / 2) = 2 * C₀ ^ 2 * R ^ 2 * b₀ * Xv * UH * K₀ / (k ^ 3 * sL ^ 4 * δ) := by
      rw [hA3]; field_simp
    rw [e]
    have hs4 : (c₂ * R / (4 * Y ^ 8)) ^ 4 ≤ sL ^ 4 := pow_le_pow_left₀ (by positivity) hsL 4
    have hd : k ^ 3 * (c₂ * R / (4 * Y ^ 8)) ^ 4 * δ ≤ k ^ 3 * sL ^ 4 * δ := by gcongr
    calc 2 * C₀ ^ 2 * R ^ 2 * b₀ * Xv * UH * K₀ / (k ^ 3 * sL ^ 4 * δ) ≤
          2 * C₀ ^ 2 * R ^ 2 * b₀ * (KX * Y ^ 48) * (KU * m * Y ^ 4) * K₀ /
            (k ^ 3 * (c₂ * R / (4 * Y ^ 8)) ^ 4 * δ) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hd
      _ = 512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) * Y ^ 84 * (m / R) / R := by
          field_simp; ring
      _ ≤ 512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) * Y ^ 84 * Y ^ 4 / R := by gcongr
      _ ≤ 512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) * Y ^ 138 / R := by
          rw [mul_assoc _ (Y ^ 84), ← pow_add]
          gcongr
          · exact H.Y1
          · norm_num
  have hQ3 : (QB / k) ^ 3 ≤ KQ ^ 3 / k ^ 3 * Y ^ 78 := by
    rw [div_pow]
    calc QB ^ 3 / k ^ 3 ≤ (KQ * Y ^ 26) ^ 3 / k ^ 3 := by gcongr
      _ = KQ ^ 3 / k ^ 3 * Y ^ 78 := by ring
  have hP2 : PB ^ 2 ≤ KP ^ 2 * Y ^ 18 := by
    calc PB ^ 2 ≤ (KP * Y ^ 9) ^ 2 := pow_le_pow_left₀ hPB0 hPB 2
      _ = KP ^ 2 * Y ^ 18 := by ring
  have hra0 : 0 ≤ R * (C₀ / (m * R)) + A2 := by rw [hA2]; positivity
  have hA30 : 0 ≤ 1 / (A3 / 2) := by rw [hA3]; positivity
  calc PB ^ 2 * (1 / (A3 / 2) + 8 * ((QB / k) ^ 3 * (K' * (R * (C₀ / (m * R)) + A2)))) ≤
        KP ^ 2 * Y ^ 18 * (512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) * Y ^ 138 / R +
          8 * (KQ ^ 3 / k ^ 3 * Y ^ 78 * (K' * (KA2 * Y ^ 60 / R)))) := by gcongr
    _ = KP ^ 2 * (512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) +
          8 * (KQ ^ 3 / k ^ 3 * (K' * KA2))) * Y ^ 156 / R := by ring
    _ ≤ KP ^ 2 * (512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) +
          8 * (KQ ^ 3 / k ^ 3 * (K' * KA2))) / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ ((k / 2) ^ 2 / 12) ^ 2 := yle hY (by positivity) hYK

/-- `S16`. -/
theorem slS16 {k K₀ PB KP c₁ cs kc sL c₂ δ UH KU Xv KX A4 : ℝ} (hk : 0 < k) (hK₀ : 0 < K₀)
    (hPB0 : 0 ≤ PB) (hPB : PB ≤ KP * Y ^ 9) (hc₁ : 0 < c₁) (hcs : 0 < cs) (hkc : 0 < kc)
    (hc₂ : 0 < c₂) (hδ : 0 < δ) (hsL0 : 0 < sL) (hsL : c₂ * R / (4 * Y ^ 8) ≤ sL) (hUH0 : 0 ≤ UH)
    (hUH : UH ≤ KU * m * Y ^ 4) (hX0 : 0 ≤ Xv) (hX : Xv ≤ KX * Y ^ 48)
    (hA4 : A4 = UH * Xv / (sL * δ))
    (hYK : 128 * KP ^ 4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) * K₀ * (4 * KU * KX / (c₂ * δ)) /
      (k ^ 6 * kc ^ 2) / (1 / 2) ≤ Y) :
    2 * PB * (2 * ((2 * PB / k ^ 2) ^ 3 * ((4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2)) * K₀ *
      A4))) / kc ^ 2 ≤ 1 / 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  have hKU := H.KU_nonneg hUH0 hUH
  have hKX := Kpow_nonneg hY hX0 hX
  have hKP := Kpow_nonneg hY hPB0 hPB
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR]; exact H.g
  have b1 : A4 ≤ 4 * KU * KX / (c₂ * δ) * Y ^ 64 := by
    rw [hA4]
    have hd : (c₂ * R / (4 * Y ^ 8)) * δ ≤ sL * δ := by gcongr
    calc UH * Xv / (sL * δ) ≤ (KU * m * Y ^ 4) * (KX * Y ^ 48) / ((c₂ * R / (4 * Y ^ 8)) * δ) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hd
      _ = 4 * KU * KX / (c₂ * δ) * Y ^ 60 * (m / R) := by field_simp
      _ ≤ 4 * KU * KX / (c₂ * δ) * Y ^ 60 * Y ^ 4 := by gcongr
      _ = 4 * KU * KX / (c₂ * δ) * Y ^ 64 := by ring
  have b2 : 4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2) ≤ 4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) / m := by
    have e : 4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2) = 4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) / m / m := by
      field_simp
    rw [e]; exact div_le_self (by positivity) hm1
  have hA40 : 0 ≤ A4 := by rw [hA4]; positivity
  calc 2 * PB * (2 * ((2 * PB / k ^ 2) ^ 3 * ((4 / (m ^ 2 * c₁ ^ 2) + 4 / (m ^ 2 * cs ^ 2)) * K₀ *
        A4))) / kc ^ 2 ≤ 2 * (KP * Y ^ 9) * (2 * ((2 * (KP * Y ^ 9) / k ^ 2) ^ 3 *
          (4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) / m * K₀ * (4 * KU * KX / (c₂ * δ) * Y ^ 64)))) / kc ^ 2 := by
        gcongr
    _ = 128 * KP ^ 4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) * K₀ * (4 * KU * KX / (c₂ * δ)) /
          (k ^ 6 * kc ^ 2) * Y ^ 100 / m := by field_simp; ring
    _ ≤ 128 * KP ^ 4 * (1 / c₁ ^ 2 + 1 / cs ^ 2) * K₀ * (4 * KU * KX / (c₂ * δ)) /
          (k ^ 6 * kc ^ 2) / Y := ysm H.Y1 H.mY (by norm_num) (by positivity)
    _ ≤ 1 / 2 := yle hY (by norm_num) hYK

/-- `S17`. -/
theorem slS17 {b₀ k K' f₀ QB KQ UH KU KA KAc : ℝ} (hb₀ : 0 < b₀) (hk : 0 < k) (hK' : 0 ≤ K')
    (hf₀ : 0 ≤ f₀) (hQB0 : 0 ≤ QB) (hQB : QB ≤ KQ * Y ^ 26) (hUH0 : 0 ≤ UH)
    (hUH : UH ≤ KU * m * Y ^ 4) (hKA0 : 0 ≤ KA) (hKA : KA ≤ KAc * Y ^ 26)
    (hYK : KAc * (KQ ^ 3 / k ^ 3) * (K' * (1 + Real.exp 1 * f₀ * (b₀ * C₀ ^ 3 * KU ^ 4))) / 9 ≤ Y) :
    KA * (QB / k) ^ 3 * (K' * (1 + Real.exp 1 * f₀ * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4) / m)) ≤
      9 * m := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  have hKU := H.KU_nonneg hUH0 hUH
  have hKQ := Kpow_nonneg hY hQB0 hQB
  have hKAc := Kpow_nonneg hY hKA0 hKA
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR]; exact H.g
  have hY28 : Y ^ 28 ≤ m := by rw [H.mY]; exact pow_le_pow_right₀ H.Y1 (by norm_num)
  have b1 : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4 / m ≤ b₀ * C₀ ^ 3 * KU ^ 4 := by
    have e : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4 / m =
        b₀ * C₀ ^ 3 * (UH / m) ^ 4 * (m / R) ^ 3 / m := by field_simp
    rw [e]
    have hu : UH / m ≤ KU * Y ^ 4 := by rw [div_le_iff₀ hm]; linarith
    have hu0 : 0 ≤ UH / m := by positivity
    calc b₀ * C₀ ^ 3 * (UH / m) ^ 4 * (m / R) ^ 3 / m ≤
          b₀ * C₀ ^ 3 * (KU * Y ^ 4) ^ 4 * (Y ^ 4) ^ 3 / m := by gcongr
      _ = b₀ * C₀ ^ 3 * KU ^ 4 * (Y ^ 28 / m) := by ring
      _ ≤ b₀ * C₀ ^ 3 * KU ^ 4 * 1 := by
          gcongr; rw [div_le_one hm]; exact hY28
      _ = b₀ * C₀ ^ 3 * KU ^ 4 := by ring
  have hQ3 : (QB / k) ^ 3 ≤ KQ ^ 3 / k ^ 3 * Y ^ 78 := by
    rw [div_pow]
    calc QB ^ 3 / k ^ 3 ≤ (KQ * Y ^ 26) ^ 3 / k ^ 3 := by gcongr
      _ = KQ ^ 3 / k ^ 3 * Y ^ 78 := by ring
  have b2 : 1 + Real.exp 1 * f₀ * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4) / m ≤
      1 + Real.exp 1 * f₀ * (b₀ * C₀ ^ 3 * KU ^ 4) := by
    rw [mul_div_assoc]; gcongr
  have b20 : 0 ≤ 1 + Real.exp 1 * f₀ * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4) / m := by
    positivity
  calc KA * (QB / k) ^ 3 * (K' * (1 + Real.exp 1 * f₀ * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 3 * UH ^ 4) /
        m)) ≤ KAc * Y ^ 26 * (KQ ^ 3 / k ^ 3 * Y ^ 78) *
          (K' * (1 + Real.exp 1 * f₀ * (b₀ * C₀ ^ 3 * KU ^ 4))) := by gcongr
    _ = KAc * (KQ ^ 3 / k ^ 3) * (K' * (1 + Real.exp 1 * f₀ * (b₀ * C₀ ^ 3 * KU ^ 4))) * Y ^ 104 := by
        ring
    _ ≤ 9 * Y ^ 4000 := ydom' H.Y1 (by norm_num) hYK (by norm_num)
    _ = 9 * m := by rw [H.mY]

/-- `S18`. -/
theorem slS18 {K₀ δ SH KS Xv KX : ℝ} (hK₀ : 0 < K₀) (hδ : 0 < δ) (hSH0 : 0 ≤ SH)
    (hSH : SH ≤ KS * Y ^ 87) (hX0 : 0 ≤ Xv) (hX : Xv ≤ KX * Y ^ 48)
    (hm4 : m ^ ((1 : ℝ) / 4) = Y ^ 1000) (hYK : K₀ * KS ^ 2 * KX / δ ≤ Y) :
    K₀ * SH ^ 2 * Xv ≤ δ * m ^ ((1 : ℝ) / 4) := by
  have hY := H.Y0
  have hKS := Kpow_nonneg hY hSH0 hSH
  have hKX := Kpow_nonneg hY hX0 hX
  rw [hm4]
  have hS2 : SH ^ 2 ≤ KS ^ 2 * Y ^ 174 := by
    calc SH ^ 2 ≤ (KS * Y ^ 87) ^ 2 := pow_le_pow_left₀ hSH0 hSH 2
      _ = KS ^ 2 * Y ^ 174 := by ring
  calc K₀ * SH ^ 2 * Xv ≤ K₀ * (KS ^ 2 * Y ^ 174) * (KX * Y ^ 48) := by gcongr
    _ = K₀ * KS ^ 2 * KX * Y ^ 222 := by ring
    _ ≤ δ * Y ^ 1000 := ydom' H.Y1 hδ hYK (by norm_num)

/-- `S19`. -/
theorem slS19 {K₀ δ SH KS : ℝ} (hK₀ : 0 < K₀) (hδ : 0 < δ) (hSH0 : 0 ≤ SH)
    (hSH : SH ≤ KS * Y ^ 87) (hYK : K₀ * KS ^ 2 * C₀ ^ 2 / δ ≤ Y) :
    K₀ * SH ^ 2 * (C₀ / (m * R)) ^ 2 ≤ δ := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0; have hC := H.C₀1; have hm1 := H.m1
  have hR1 := H.R1'
  have hKS := Kpow_nonneg hY hSH0 hSH
  have hS2 : SH ^ 2 ≤ KS ^ 2 * Y ^ 174 := by
    calc SH ^ 2 ≤ (KS * Y ^ 87) ^ 2 := pow_le_pow_left₀ hSH0 hSH 2
      _ = KS ^ 2 * Y ^ 174 := by ring
  have hc : (C₀ / (m * R)) ^ 2 ≤ C₀ ^ 2 / R := by
    rw [div_pow, mul_pow]
    apply div_le_div_of_nonneg_left (by positivity) hR
    have h1 : R ≤ R ^ 2 := by nlinarith
    have h2 : R ^ 2 ≤ m ^ 2 * R ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm1)
    linarith
  calc K₀ * SH ^ 2 * (C₀ / (m * R)) ^ 2 ≤ K₀ * (KS ^ 2 * Y ^ 174) * (C₀ ^ 2 / R) := by gcongr
    _ = K₀ * KS ^ 2 * C₀ ^ 2 * Y ^ 174 / R := by ring
    _ ≤ K₀ * KS ^ 2 * C₀ ^ 2 / Y := ysmR H.Y1 H.R1 (by norm_num) (by positivity)
    _ ≤ δ := yle hY hδ hYK

/-- `hK`. -/
theorem slK {P : ℝ} (hm4 : m ^ ((1 : ℝ) / 4) = Y ^ 1000) (hYK : P ≤ Y) : P ≤ m ^ ((1 : ℝ) / 4) := by
  rw [hm4]; calc P ≤ Y := hYK
    _ = Y ^ 1 := (pow_one Y).symm
    _ ≤ Y ^ 1000 := pow_le_pow_right₀ H.Y1 (by norm_num)

/-- `hlog`. -/
theorem slLog {P : ℝ} {n : ℕ} (hn : 0 ≤ Real.log n) (hlogn : Real.log n ≤ 40000 * Y)
    (hYK : 40000 * P ≤ Y) : P * Real.log n ≤ m := by
  by_cases hP : P ≤ 0
  · have := H.m0
    have : P * Real.log n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP hn
    linarith
  push Not at hP
  rw [H.mY]
  calc P * Real.log n ≤ P * (40000 * Y) := mul_le_mul_of_nonneg_left hlogn hP.le
    _ = 40000 * P * Y ^ 1 := by ring
    _ ≤ Y ^ 4000 := ydom H.Y1 hYK (by norm_num)

end YReg

end WLUpper
