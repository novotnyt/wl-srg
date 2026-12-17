/-
# The slow balanced regime: the number of defining vertices

The visibility bounds of the two cases are at most `A log m + B` for constants `A, B`.
In the small/large case this uses `log(1 + g) ≤ 2 log(γ/40)` and `k₀ log(γ/40) ≤ log m + log(γ/40)`:
the `O(log n / log(2+g))` defining vertices per sample are paid for by the `O(log(2+g))` steps.
-/
import Mathlib

open Real

namespace WLUpper

/-- `log(1 + g) ≤ 2 log γ'` for `γ' ≥ 2` and `γ' ≥ g ≥ 0`. -/
theorem log_one_add_le {g γ' : ℝ} (hg : 0 ≤ g) (hγ : 2 ≤ γ') (hγg : g ≤ γ') :
    Real.log (1 + g) ≤ 2 * Real.log γ' := by
  rw [← Real.log_rpow (by linarith)]
  apply Real.log_le_log (by linarith)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The visibility bound of the small/large case. -/
theorem vis_sl {m R γ k₀ Cj KG d₀ c₂ b₀ C₀ δ N j : ℝ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hb₀ : 1 ≤ b₀) (hC₀ : 1 ≤ C₀) (hCj : 1 ≤ Cj) (hKG : 1 ≤ KG) (hd₀ : 0 < d₀)
    (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1) (hN : 0 ≤ N) (hj : 0 ≤ j) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ KG * (m / R)) (hγ2 : 2 ≤ γ / 40) (hγg : m / R ≤ γ / 40) (hk₀0 : 0 ≤ k₀)
    (hk₀ : k₀ ≤ Real.log m / Real.log (γ / 40) + 1) (hk₀2 : k₀ ≤ 2 * Real.log m + 1) :
    (Real.log (81 ^ 2 * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * (Cj * (γ * (d₀ * m) + R)) ^ 2) ^ 3 / δ) +
        Real.log (Cj * (γ * (d₀ * m) + R) / (c₂ * R / (1 + m / R) ^ 2)) + 3) *
        (3 * (1 + 2 * j * k₀) + N * (1 + 2 * j * k₀)) + 2 * (3 * (1 + 2 * j * k₀) + 1) ≤
      ((3 + N) * (32 + 2 * j * (2 * (Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * (Cj * (KG * d₀ + 1)) ^ 6 / δ) +
          Real.log (Cj * (KG * d₀ + 1) / c₂) + 3) + 64)) + 24 * j) * Real.log m +
        ((3 + N) * ((Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * (Cj * (KG * d₀ + 1)) ^ 6 / δ) +
          Real.log (Cj * (KG * d₀ + 1) / c₂) + 3) + 32 * Real.log KG +
          2 * j * ((Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * (Cj * (KG * d₀ + 1)) ^ 6 / δ) +
            Real.log (Cj * (KG * d₀ + 1) / c₂) + 3) + 32 * Real.log KG)) + 8 + 12 * j) := by
  have hm0 : 0 < m := by linarith
  have hR0 : 0 < R := by linarith
  set g := m / R with hgdef
  have hg0 : 0 ≤ g := by positivity
  set Ku := Cj * (KG * d₀ + 1) with hKu
  have hKu1 : 1 ≤ Ku := by
    have : 1 ≤ KG * d₀ + 1 := by have := mul_pos (by linarith : (0 : ℝ) < KG) hd₀; linarith
    nlinarith
  set UH := Cj * (γ * (d₀ * m) + R) with hUH
  -- `U_H/R ≤ K_u (1+g)²`
  have hUR : UH / R ≤ Ku * (1 + g) ^ 2 := by
    have e : UH / R = Cj * (γ * d₀ * g + 1) := by rw [hUH, hgdef]; field_simp
    rw [e, hKu]
    have h1 : γ * d₀ * g ≤ KG * d₀ * (1 + g) ^ 2 := by
      have : γ * g ≤ KG * (1 + g) ^ 2 := by
        calc γ * g ≤ KG * g * g := by gcongr
          _ ≤ KG * (1 + g) ^ 2 := by nlinarith
      nlinarith
    have h2 : (1 : ℝ) ≤ (1 + g) ^ 2 := by nlinarith
    nlinarith
  have hUR0 : 0 < UH / R := by rw [hUH]; positivity
  -- the logarithms
  set LA := Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ) + Real.log (Ku / c₂) + 3 with hLA
  have hLA0 : 0 ≤ LA := by
    have h1 : 0 ≤ Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ, one_mul]
      have : (1 : ℝ) ≤ 81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 := by
        have : 1 ≤ b₀ ^ 3 := one_le_pow₀ hb₀
        have : 1 ≤ C₀ ^ 6 := one_le_pow₀ hC₀
        have : 1 ≤ Ku ^ 6 := one_le_pow₀ hKu1
        have : (1 : ℝ) ≤ 81 ^ 2 * b₀ ^ 3 := by nlinarith
        have : (1 : ℝ) ≤ 81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 := by nlinarith
        nlinarith
      linarith
    have h2 : 0 ≤ Real.log (Ku / c₂) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hc₂, one_mul]; linarith
    linarith
  have hlg : Real.log (1 + g) ≤ 2 * Real.log (γ / 40) := log_one_add_le hg0 hγ2 hγg
  have hlγ0 : 0 < Real.log (γ / 40) := Real.log_pos (by linarith)
  have hlγ : Real.log (γ / 40) ≤ Real.log KG + Real.log m := by
    rw [← Real.log_mul (by linarith) hm0.ne']
    apply Real.log_le_log (by linarith)
    have hgm : g ≤ m := by rw [hgdef]; exact div_le_self hm0.le hR
    have : γ ≤ KG * m := hγ.trans (by gcongr)
    linarith
  have hlg0 : 0 ≤ Real.log (1 + g) := Real.log_nonneg (by linarith)
  have hlKG : 0 ≤ Real.log KG := Real.log_nonneg hKG
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hL : Real.log (81 ^ 2 * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2) ^ 3 / δ) +
      Real.log (UH / (c₂ * R / (1 + g) ^ 2)) + 3 ≤ LA + 16 * Real.log (1 + g) := by
    have e1 : b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2 = b₀ * C₀ ^ 2 * (UH / R) ^ 2 := by
      field_simp
    have hZ : b₀ * C₀ ^ 2 * (UH / R) ^ 2 ≤ b₀ * C₀ ^ 2 * Ku ^ 2 * (1 + g) ^ 4 := by
      calc b₀ * C₀ ^ 2 * (UH / R) ^ 2 ≤ b₀ * C₀ ^ 2 * (Ku * (1 + g) ^ 2) ^ 2 := by gcongr
        _ = b₀ * C₀ ^ 2 * Ku ^ 2 * (1 + g) ^ 4 := by ring
    have h1 : Real.log (81 ^ 2 * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2) ^ 3 / δ) ≤
        Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ) + 12 * Real.log (1 + g) := by
      rw [e1]
      have h3 : (b₀ * C₀ ^ 2 * (UH / R) ^ 2) ^ 3 ≤ (b₀ * C₀ ^ 2 * Ku ^ 2 * (1 + g) ^ 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hZ 3
      calc Real.log (81 ^ 2 * (b₀ * C₀ ^ 2 * (UH / R) ^ 2) ^ 3 / δ) ≤
            Real.log (81 ^ 2 * (b₀ * C₀ ^ 2 * Ku ^ 2 * (1 + g) ^ 4) ^ 3 / δ) := by
            apply Real.log_le_log (by positivity); gcongr
        _ = Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ * (1 + g) ^ 12) := by
            congr 1; ring
        _ = Real.log (81 ^ 2 * b₀ ^ 3 * C₀ ^ 6 * Ku ^ 6 / δ) + 12 * Real.log (1 + g) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have h2 : Real.log (UH / (c₂ * R / (1 + g) ^ 2)) ≤ Real.log (Ku / c₂) + 4 * Real.log (1 + g) := by
      have e : UH / (c₂ * R / (1 + g) ^ 2) = UH / R * (1 + g) ^ 2 / c₂ := by field_simp
      rw [e]
      calc Real.log (UH / R * (1 + g) ^ 2 / c₂) ≤ Real.log (Ku * (1 + g) ^ 2 * (1 + g) ^ 2 / c₂) := by
            apply Real.log_le_log (by positivity); gcongr
        _ = Real.log (Ku / c₂ * (1 + g) ^ 4) := by congr 1; ring
        _ = Real.log (Ku / c₂) + 4 * Real.log (1 + g) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    linarith
  -- the factors
  have hk₀L : k₀ * Real.log (1 + g) ≤ 4 * Real.log m + 2 * Real.log KG := by
    have h1 : k₀ * Real.log (γ / 40) ≤ Real.log m + Real.log (γ / 40) := by
      have := mul_le_mul_of_nonneg_right hk₀ hlγ0.le
      rw [add_mul, div_mul_cancel₀ _ hlγ0.ne', one_mul] at this
      exact this
    have h2 : k₀ * Real.log (1 + g) ≤ k₀ * (2 * Real.log (γ / 40)) :=
      mul_le_mul_of_nonneg_left hlg hk₀0
    nlinarith
  have hlgm : Real.log (1 + g) ≤ 2 * (Real.log KG + Real.log m) := by linarith
  have hM : 0 ≤ 3 * (1 + 2 * j * k₀) + N * (1 + 2 * j * k₀) := by positivity
  have hstep : (Real.log (81 ^ 2 * (b₀ * m ^ 2 * (C₀ / (m * R)) ^ 2 * UH ^ 2) ^ 3 / δ) +
      Real.log (UH / (c₂ * R / (1 + g) ^ 2)) + 3) * (3 * (1 + 2 * j * k₀) + N * (1 + 2 * j * k₀)) ≤
      (LA + 16 * Real.log (1 + g)) * (3 * (1 + 2 * j * k₀) + N * (1 + 2 * j * k₀)) :=
    mul_le_mul_of_nonneg_right hL hM
  have e2 : (LA + 16 * Real.log (1 + g)) * (3 * (1 + 2 * j * k₀) + N * (1 + 2 * j * k₀)) =
      (3 + N) * (LA + 16 * Real.log (1 + g) + 2 * j * (k₀ * LA + 16 * (k₀ * Real.log (1 + g)))) := by
    ring
  have hkLA : k₀ * LA ≤ (2 * Real.log m + 1) * LA := mul_le_mul_of_nonneg_right hk₀2 hLA0
  have hin : LA + 16 * Real.log (1 + g) + 2 * j * (k₀ * LA + 16 * (k₀ * Real.log (1 + g))) ≤
      (32 + 2 * j * (2 * LA + 64)) * Real.log m + (LA + 32 * Real.log KG +
        2 * j * (LA + 32 * Real.log KG)) := by
    have : 2 * j * (k₀ * LA + 16 * (k₀ * Real.log (1 + g))) ≤
        2 * j * ((2 * Real.log m + 1) * LA + 16 * (4 * Real.log m + 2 * Real.log KG)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith
  have hlast : 2 * (3 * (1 + 2 * j * k₀) + 1) ≤ 24 * j * Real.log m + (8 + 12 * j) := by nlinarith
  have h3N : 0 ≤ 3 + N := by linarith
  have := mul_le_mul_of_nonneg_left hin h3N
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The visibility bound of the one-step case. -/
theorem vis_one {p m R C₀ e₀ M KY cφ k₀ j : ℝ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hC₀ : 1 ≤ C₀)
    (he₀ : 0 < e₀) (_he₀1 : e₀ ≤ 1) (hp : 1 / (C₀ * m * R) ≤ p) (hM : 0 ≤ M) (hKY : 0 ≤ KY)
    (hcφ : 0 < cφ) (_hk₀0 : 0 ≤ k₀) (hk₀ : k₀ ≤ 2 * Real.log m + 1) (hj : 0 ≤ j) :
    (-Real.log (p * (e₀ * R / 2)) + 2) * M +
        2 * ((16 * k₀ * KY / (cφ * e₀) + 1 + 1 + 1) * (1 + 2 * j)) ≤
      (M + 64 * KY * (1 + 2 * j) / (cφ * e₀)) * Real.log m +
        ((Real.log (2 * C₀ / e₀) + 2) * M + 2 * (16 * KY / (cφ * e₀) + 3) * (1 + 2 * j)) := by
  have hm0 : 0 < m := by linarith
  have hR0 : 0 < R := by linarith
  have hC0 : 0 < C₀ := by linarith
  have h1 : -Real.log (p * (e₀ * R / 2)) ≤ Real.log (2 * C₀ / e₀) + Real.log m := by
    have hpos : 0 < e₀ / (2 * C₀ * m) := by positivity
    have hle : e₀ / (2 * C₀ * m) ≤ p * (e₀ * R / 2) := by
      calc e₀ / (2 * C₀ * m) = 1 / (C₀ * m * R) * (e₀ * R / 2) := by field_simp
        _ ≤ p * (e₀ * R / 2) := by gcongr
    have := Real.log_le_log hpos hle
    have e : Real.log (e₀ / (2 * C₀ * m)) = -(Real.log (2 * C₀ / e₀) + Real.log m) := by
      rw [← Real.log_mul (by positivity) hm0.ne', ← Real.log_inv]
      congr 1; field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_right (add_le_add_right h1 2) hM
  have hc : 0 ≤ 16 * KY / (cφ * e₀) := by positivity
  have h3 : 16 * k₀ * KY / (cφ * e₀) ≤ (2 * Real.log m + 1) * (16 * KY / (cφ * e₀)) := by
    rw [show 16 * k₀ * KY / (cφ * e₀) = k₀ * (16 * KY / (cφ * e₀)) by ring]
    exact mul_le_mul_of_nonneg_right hk₀ hc
  have h4 : 0 ≤ 1 + 2 * j := by linarith
  have h5 := mul_le_mul_of_nonneg_right (add_le_add_right h3 (1 + 1 + 1)) h4
  have e : 64 * KY * (1 + 2 * j) / (cφ * e₀) = 4 * (16 * KY / (cφ * e₀)) * (1 + 2 * j) := by ring
  rw [e]
  nlinarith

/-- `log n ≤ ⌊log₂ n⌋ + 1`. -/
theorem log_le_natLog (n : ℕ) (hn : 0 < n) : Real.log n ≤ Nat.log 2 n + 1 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
  have h3 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h5 : (0 : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := Nat.cast_nonneg _
  push_cast at h3 h5
  nlinarith

/-- From `#S ≤ A log m + B` and `m² ≤ b₀ n` to `#S ≤ K(⌊log₂ n⌋ + 1)`. -/
theorem vis_final {s A B m b₀ : ℝ} {n K : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hb₀ : 1 ≤ b₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hmn : m ^ 2 ≤ b₀ * n) (hs : s ≤ A * Real.log m + B)
    (hK : A * Real.log b₀ + A + B ≤ K) : s ≤ (K * (Nat.log 2 n + 1) : ℕ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlm : Real.log m ≤ Real.log b₀ + Real.log n := by
    have h1 : 2 * Real.log m ≤ Real.log b₀ + Real.log n := by
      rw [← Real.log_rpow (by linarith), ← Real.log_mul (by linarith) (by linarith)]
      apply Real.log_le_log (by positivity)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hmn
    have : 0 ≤ Real.log m := Real.log_nonneg hm
    linarith
  have hlb : 0 ≤ Real.log b₀ := Real.log_nonneg hb₀
  have hln := log_le_natLog n hn
  set L : ℝ := Nat.log 2 n + 1 with hL
  have hL0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have h1 : s ≤ A * (Real.log b₀ + L) + B := by
    have := mul_le_mul_of_nonneg_left (hlm.trans (by linarith : Real.log b₀ + Real.log n ≤
      Real.log b₀ + L)) hA
    linarith
  have h2 : A * (Real.log b₀ + L) + B ≤ (A * Real.log b₀ + A + B) * L := by
    have h5 := mul_nonneg (mul_nonneg hA hlb) (by linarith : 0 ≤ L - 1)
    have h6 := mul_nonneg hB (by linarith : 0 ≤ L - 1)
    nlinarith
  have h3 : (A * Real.log b₀ + A + B) * L ≤ K * L := mul_le_mul_of_nonneg_right hK (by linarith)
  push_cast
  rw [← hL]
  linarith

end WLUpper
