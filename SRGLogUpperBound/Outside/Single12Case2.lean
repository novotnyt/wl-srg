import SRGLogUpperBound.Outside.Single12Case

open Finset Function

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Numbers -/

theorem sg_sig2 {n d m R w f κ : ℝ} {N : ℕ} (hn : 0 < n) (hd : 0 < d) (_hm : 0 < m)
    (hf : 0 < f) (hκ0 : 0 ≤ κ) (hκw : κ < w) (hw100 : w ^ 100 = m) (hw1 : 1 ≤ w)
    (hRd : R * d / n ≤ 8 / m) (hR0 : 0 ≤ R) (hX1 : 1 ≤ f * κ)
    (hN : (f * κ) ^ N ≤ f * κ * R) {j : ℕ} (hj : j ≤ 13) :
    d * (f * κ) ^ (N + j) / n ≤ 8 * f ^ 14 / w ^ 86 := by
  have h1 : (f * κ) ^ (N + j) ≤ (f * κ) ^ (N + 13) := pow_le_pow_right₀ hX1 (by omega)
  have h2 : (f * κ) ^ (N + 13) ≤ (f * κ) ^ 14 * R := by
    rw [pow_add]
    calc (f * κ) ^ N * (f * κ) ^ 13 ≤ f * κ * R * (f * κ) ^ 13 :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (f * κ) ^ 14 * R := by ring
  have h3 : (f * κ) ^ 14 ≤ f ^ 14 * w ^ 14 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hκw.le hf.le) 14
  have hw0 : 0 < w := by linarith
  have e1 : d * ((f * κ) ^ 14 * R) / n = (f * κ) ^ 14 * (R * d / n) := by ring
  have h4 : (f * κ) ^ 14 * (R * d / n) ≤ f ^ 14 * w ^ 14 * (8 / m) :=
    mul_le_mul h3 hRd (by positivity) (by positivity)
  have e2 : f ^ 14 * w ^ 14 * (8 / m) = 8 * f ^ 14 / w ^ 86 := by
    rw [← hw100]; field_simp
  calc d * (f * κ) ^ (N + j) / n ≤ d * ((f * κ) ^ 14 * R) / n := by
        gcongr; exact h1.trans h2
    _ = _ := by rw [e1]
    _ ≤ _ := h4
    _ = _ := e2

theorem sg_m12 {n m w : ℝ} (hm : 0 < m) (hw1 : 1 ≤ w) (hw100 : w ^ 100 = m)
    (hnw : n ≤ w ^ 1000) : n * (1 / m) ^ 12 ≤ 1 := by
  have h1 : n ≤ m ^ 12 :=
    calc n ≤ w ^ 1000 := hnw
      _ ≤ w ^ 1200 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 100) ^ 12 := by rw [← pow_mul]
      _ = m ^ 12 := by rw [hw100]
  rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
  exact h1

/-- The first index is `O(log n)`. -/
theorem sg_N_log {x R : ℝ} (hx : 8 ≤ x) {N n : ℕ} (hn : 1 ≤ n) (hR : R ≤ 8 * n)
    (hlt : ∀ i < N, x ^ i < R) : (N : ℝ) ≤ 2 + 2 * Real.log n := by
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hN : N ≤ 2
  · have : (N : ℝ) ≤ 2 := by exact_mod_cast hN
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have h1 := hlt (j + 1) (by omega)
  have h2 : (8 : ℝ) ^ (j + 1) ≤ x ^ (j + 1) := pow_le_pow_left₀ (by norm_num) hx _
  have h3 : (2 : ℝ) ^ j < n := by
    have a1 : (2 : ℝ) ^ j ≤ 8 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_succ] at h2
    linarith
  have h4 : (j : ℝ) * Real.log 2 < Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) h3
  have h5 := Real.log_two_gt_d9
  have h6 : (j : ℝ) < 2 * Real.log n := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  push_cast
  linarith

theorem R_le_8n (hP : SparsePair G n d ℓ μ m R 8) (hn : 0 < n) (hd : 0 < d) :
    R ≤ 8 * n := by
  have h1 := hP.s3_hi
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hR := hP.R_ge
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : R ≤ d * m * R := by
    have : 1 ≤ (d : ℝ) * m := by nlinarith
    nlinarith
  have h3 : (d : ℝ) * m * R = n * ((d : ℝ) / n * m * R) := by field_simp
  have h4 : (n : ℝ) * ((d : ℝ) / n * m * R) ≤ n * 8 := mul_le_mul_of_nonneg_left h1 hnR.le
  linarith

/-! ### Smoothing from a fixed state -/

theorem sg_pt_smooth [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) {hmax : ℕ} {mm : ℝ} {sc : ℕ → ℝ}
    {U W : Finset V} {a : ℝ} (hU : (#U : ℝ) ≤ 4 * a) (hnm : (n : ℝ) * (1 / m) ^ 12 ≤ 1)
    {j : ℕ} (hj : 12 ≤ j) (z : V) :
    incl (sgChain G n d hmax mm sc (FDist.pure (U, W)) j) z ≤
      8 * ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ j * a / n := by
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (sg_chain_incl_smooth h hP hn hd hdn _ j z).trans ?_
  rw [FDist.exp_pure]
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hm1' : 1 / m ≤ (1 : ℝ) := by rw [div_le_one (by linarith)]; exact hm1
  have h1 : (1 / m : ℝ) ^ j ≤ (1 / m) ^ 12 := pow_le_pow_of_le_one hm0 hm1' hj
  have h2 : (1 / m : ℝ) ^ j ≤ 1 / n := by
    rw [le_div_iff₀ hnR]; nlinarith
  have h3 : (1 / n + (1 / m) ^ j) * (#U : ℝ) ≤ 2 / n * (4 * a) := by
    have a0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have a1 : 1 / n + (1 / m : ℝ) ^ j ≤ 2 / n := by
      have : (2 : ℝ) / n = 1 / n + 1 / n := by ring
      linarith
    exact mul_le_mul a1 hU a0 (by positivity)
  have hc : (0 : ℝ) ≤ ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ j := by positivity
  calc ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ j * ((1 / n + (1 / m) ^ j) * (#U : ℝ)) ≤
      ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ j * (2 / n * (4 * a)) := mul_le_mul_of_nonneg_left h3 hc
    _ = _ := by ring

end WLUpper
