import SRGLogUpperBound.Outside.Above12

/-! # Thresholds for the edge-sampling estimates -/

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

theorem m_ge_of_n {T m : ℝ} {n : ℕ} (hT : 0 ≤ T) (hnm : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m)
    (hn : T ^ 10 ≤ n) : T ≤ m := by
  have h1 : (T ^ 10) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have h2 : (T ^ 10) ^ ((1 : ℝ) / 10) = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num
  linarith

theorem n_le_m10 {m : ℝ} {n : ℕ} (hnm : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m) : (n : ℝ) ≤ m ^ 10 := by
  have h2 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 ≤ m ^ 10 := pow_le_pow_left₀ (by positivity) hnm 10
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2

/-- The facts about `s = m^{1/100}`. -/
theorem s_facts {m n : ℕ} {S R : ℝ} (hS : 1 ≤ S) (hnm : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m)
    (hn : S ^ 1000 ≤ n) (hR : (m : ℝ) ^ ((1 : ℝ) / 12) < R) :
    S ≤ (m : ℝ) ^ ((1 : ℝ) / 100) ∧ ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = m ∧
      ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 8 ≤ R ∧ (n : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 1000 := by
  have hS0 : 0 ≤ S := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmS : S ^ 100 ≤ (m : ℝ) :=
    m_ge_of_n (by positivity) hnm (by rw [← pow_mul]; exact hn)
  have hm1 : (1 : ℝ) ≤ m := le_trans (one_le_pow₀ hS) hmS
  have e100 : ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  refine ⟨?_, e100, ?_, ?_⟩
  · have h1 : (S ^ 100) ^ ((1 : ℝ) / 100) ≤ (m : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow (by positivity) hmS (by norm_num)
    have h2 : (S ^ 100) ^ ((1 : ℝ) / 100) = S := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
    linarith
  · have h1 : ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 8 = (m : ℝ) ^ ((8 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
    have h2 : (m : ℝ) ^ ((8 : ℝ) / 100) ≤ (m : ℝ) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    linarith
  · have h1 := n_le_m10 hnm
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 100)) ^ 1000 = (m : ℝ) ^ 10 := by
      rw [show 1000 = 100 * 10 by norm_num, pow_mul, e100]
    linarith

theorem pow_ge_self {s : ℝ} (hs : 1 ≤ s) {j : ℕ} (hj : 1 ≤ j) : s ≤ s ^ j := by
  calc s = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ j := pow_le_pow_right₀ hs hj

/-- **The parameters of the clique lemma.** -/
theorem clique_nums {s μ ℓ m : ℝ} (hs : 64000000 ≤ s) (hμ : 0 ≤ μ) (hsμ : s ^ 20 * μ ≤ ℓ)
    (hℓm : 4096 * m ^ 2 ≤ ℓ) (hms : s ^ 2 ≤ m) :
    64 * μ ≤ (1 / (100 * s ^ 2)) ^ 3 * ℓ ∧ 4 * μ + 8 < (1 / (100 * s ^ 2)) * ℓ ∧
      9 * m ≤ (1 / s) ^ 2 * ℓ ∧ 4 / (1 / (100 * s ^ 2)) * μ ≤ (1 / s) * ℓ / 2 ∧
      μ ≤ (1 / s) * ((1 / (100 * s ^ 2)) * ℓ / 4) ∧ (4 / (1 / (100 * s ^ 2))) ^ 2 * μ ≤ ℓ := by
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs
  have hs0 : 0 < s := by linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hms
  -- `c s^j ≤ s^20` for the relevant `c, j`
  have hs14 : s ≤ s ^ 14 := pow_ge_self hs1 (by norm_num)
  have hs16 : s ≤ s ^ 16 := pow_ge_self hs1 (by norm_num)
  have hs17 : s ≤ s ^ 17 := pow_ge_self hs1 (by norm_num)
  have hs18 : s ≤ s ^ 18 := pow_ge_self hs1 (by norm_num)
  have p6 : 64000000 * s ^ 6 ≤ s ^ 20 := by
    have : s ^ 20 = s ^ 14 * s ^ 6 := by ring
    rw [this]; have : 0 ≤ s ^ 6 := by positivity
    nlinarith
  have p2 : 800 * s ^ 2 ≤ s ^ 20 := by
    have : s ^ 20 = s ^ 18 * s ^ 2 := by ring
    rw [this]; have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  have p3 : 800 * s ^ 3 ≤ s ^ 20 := by
    have : s ^ 20 = s ^ 17 * s ^ 3 := by ring
    rw [this]; have : 0 ≤ s ^ 3 := by positivity
    nlinarith
  have p4 : 160000 * s ^ 4 ≤ s ^ 20 := by
    have : s ^ 20 = s ^ 16 * s ^ 4 := by ring
    rw [this]; have : 0 ≤ s ^ 4 := by positivity
    nlinarith
  have hcμ : ∀ c : ℝ, c ≤ s ^ 20 → c * μ ≤ ℓ := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hμ).trans hsμ
  have hℓs : 1600 * s ^ 2 < ℓ := by
    have h1 : s ^ 4 ≤ m ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hms 2
      rw [← pow_mul] at this; exact this
    have h2 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
    have h3 : 0 < s ^ 2 := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (1 / (100 * s ^ 2)) ^ 3 * ℓ = ℓ / (1000000 * s ^ 6) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have := hcμ (64000000 * s ^ 6) p6
    nlinarith
  · have e : (1 / (100 * s ^ 2)) * ℓ = ℓ / (100 * s ^ 2) := by ring
    rw [e, lt_div_iff₀ (by positivity)]
    have := hcμ (800 * s ^ 2) p2
    nlinarith
  · have e : (1 / s) ^ 2 * ℓ = ℓ / s ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    have : 9 * m * s ^ 2 ≤ 9 * m * m := by gcongr
    nlinarith
  · have e1 : 4 / (1 / (100 * s ^ 2)) * μ = 400 * s ^ 2 * μ := by field_simp; ring
    have e2 : (1 / s) * ℓ / 2 = ℓ / (2 * s) := by ring
    rw [e1, e2, le_div_iff₀ (by positivity)]
    have := hcμ (800 * s ^ 3) p3
    nlinarith
  · have e : (1 / s) * ((1 / (100 * s ^ 2)) * ℓ / 4) = ℓ / (400 * s ^ 3) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have := hcμ (800 * s ^ 3) p3
    have : 0 ≤ 400 * s ^ 3 * μ := by positivity
    nlinarith
  · have e : (4 / (1 / (100 * s ^ 2))) ^ 2 * μ = 160000 * s ^ 4 * μ := by field_simp; ring
    rw [e]
    exact hcμ _ p4

/-- The excess threshold of the clique lemma is at most half of `u = c_T n/d`. -/
theorem clique_X {s m d ℓ us cT : ℝ} (hs1 : 1 ≤ s) (hcT : 0 < cT) (hsc : 4096016 / cT ≤ s)
    (hm : 0 ≤ m) (hℓ : 0 < ℓ) (hdℓ : d ≤ 128 * m * ℓ) (hus : cT * m * s ^ 8 / 8 ≤ us) :
    m + 4 / (1 / (100 * s ^ 2)) * (5 * d / (ℓ * (1 / s) ^ 2)) ≤ us / 2 := by
  have hs0 : 0 < s := by linarith
  have e : 4 / (1 / (100 * s ^ 2)) * (5 * d / (ℓ * (1 / s) ^ 2)) = 2000 * s ^ 4 * (d / ℓ) := by
    field_simp; ring
  rw [e]
  have h1 : d / ℓ ≤ 128 * m := by rw [div_le_iff₀ hℓ]; linarith
  have h2 : 2000 * s ^ 4 * (d / ℓ) ≤ 2000 * s ^ 4 * (128 * m) := by gcongr
  have h3 : 1 ≤ s ^ 4 := one_le_pow₀ hs1
  have h4 : 4096016 ≤ cT * s ^ 4 := by
    have h5 : s ≤ s ^ 4 := pow_ge_self hs1 (by norm_num)
    rw [div_le_iff₀ hcT] at hsc
    nlinarith
  have h6 : 16 * (1 + 256000 * s ^ 4) ≤ cT * s ^ 8 := by
    have : cT * s ^ 8 = (cT * s ^ 4) * s ^ 4 := by ring
    rw [this]; nlinarith
  have h7 : m * (16 * (1 + 256000 * s ^ 4)) ≤ m * (cT * s ^ 8) := mul_le_mul_of_nonneg_left h6 hm
  nlinarith

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m h : ℕ}

/-- `μ s^{20} ≤ λ` when `b_h > b_* ≥ 8`. -/
theorem above_mu_ratio (HA : AboveHyp G n d ℓ μ m h) {bs : ℝ} (hbs8 : 8 ≤ bs)
    (hb : bs < bH n d ℓ μ h) {s : ℝ} (hs : s ^ 100 = m) :
    s ^ 20 * μ ≤ ℓ := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hR1 : 1 ≤ edgeExcess d μ m := HA.pair.R_ge
  have hs3 : (d : ℝ) / n * m * edgeExcess d μ m ≤ 8 := HA.pair.s3_hi
  set x : ℝ := (ℓ : ℝ) / μ with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hμ0]; linarith
  -- `x^h > m`
  have h1 : (m : ℝ) < x ^ h := by
    have h2 : bs < (d : ℝ) / n * x ^ h := hb
    have h3 : 8 < (d : ℝ) / n * x ^ h := by linarith
    have h4 : (d : ℝ) / n * m ≤ 8 := by nlinarith
    have h5 : (0 : ℝ) < d / n := by positivity
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc h5.le
    linarith
  have h6 : x ^ h ≤ x ^ 5 := pow_le_pow_right₀ hx1 HA.h_le
  have h7 : (s ^ 20) ^ 5 < x ^ 5 := by
    rw [← pow_mul]; norm_num; rw [hs]; linarith
  have h8 : s ^ 20 < x := lt_of_pow_lt_pow_left₀ 5 (by linarith) h7
  rw [hx, lt_div_iff₀ hμ0] at h8
  exact h8.le

/-- `(n/d)(μ/λ)^a ≤ 1/b_*` for `a ≥ h`. -/
theorem above_bad (HA : AboveHyp G n d ℓ μ m h) {bs : ℝ} (hbs : 0 < bs)
    (hb : bs < bH n d ℓ μ h) {a : ℕ} (ha : h ≤ a) :
    (n : ℝ) * (μ : ℝ) ^ a / (d * (ℓ : ℝ) ^ a) ≤ 1 / bs := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  set r : ℝ := (μ : ℝ) / ℓ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hℓ0]; linarith
  have e : (n : ℝ) * (μ : ℝ) ^ a / (d * (ℓ : ℝ) ^ a) = (n : ℝ) / d * r ^ a := by
    rw [hr, div_pow]; field_simp
  rw [e]
  have h1 : r ^ a ≤ r ^ h := pow_le_pow_of_le_one hr0 hr1 ha
  have h2 : (n : ℝ) / d * r ^ h = 1 / bH n d ℓ μ h := by
    unfold bH; rw [hr, div_pow, div_pow]; field_simp
  have h3 : 1 / bH n d ℓ μ h ≤ 1 / bs := one_div_le_one_div_of_le hbs hb.le
  have h4 : (n : ℝ) / d * r ^ a ≤ (n : ℝ) / d * r ^ h := by gcongr
  linarith

/-- The small-start bound: `y d^h/(dλ^h) ≤ 512 c_y` for `y = c_y R`. -/
theorem above_small (HA : AboveHyp G n d ℓ μ m h) {cy : ℝ} (hcy : 0 ≤ cy) :
    cy * edgeExcess d μ m * (d : ℝ) ^ h / (d * (ℓ : ℝ) ^ h) ≤ 512 * cy := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set R := edgeExcess d μ m with hRdef
  have hR1 : 1 ≤ R := HA.pair.R_ge
  have hs3 : (d : ℝ) / n * m * R ≤ 8 := HA.pair.s3_hi
  obtain ⟨hx1, -⟩ := above_ratio HA.range HA.pair HA.kappa_gt
  have hβ : 2 < betaH n d ℓ (h - 1) := HA.beta_gt
  unfold betaH at hβ
  have hh : h = (h - 1) + 1 := by have := HA.h_ge; omega
  -- `(d/λ)^{h-1} < d²/(2n)`
  set w : ℝ := (ℓ : ℝ) / d with hw
  have hw0 : 0 < w := by positivity
  have e1 : (d : ℝ) ^ h / (d * (ℓ : ℝ) ^ h) = 1 / (w ^ (h - 1) * ℓ) := by
    rw [hw, div_pow]
    conv_lhs => rw [hh]
    rw [pow_succ, pow_succ]; field_simp
  rw [mul_div_assoc, e1]
  have h1 : 2 * n / (d : ℝ) ^ 2 < w ^ (h - 1) := by
    rw [div_lt_iff₀ (by positivity)]
    have e : w ^ (h - 1) * (d : ℝ) ^ 2 = n * (w ^ (h - 1) * ((d : ℝ) ^ 2 / n)) := by field_simp
    rw [e]; nlinarith
  have h2 : 1 / (w ^ (h - 1) * ℓ) ≤ 1 / (2 * n / (d : ℝ) ^ 2 * ℓ) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  -- `d²/(2nλ) ≤ 64 m d/n ≤ 512/R`
  have h3 : 1 / (2 * n / (d : ℝ) ^ 2 * ℓ) ≤ 512 / R := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (d : ℝ) ≤ 128 * m * ℓ := by
      rw [hw, div_le_div_iff₀ (by positivity) hdR] at hx1
      linarith
    have h5 : (d : ℝ) * m * R ≤ 8 * n := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn] at hs3; linarith
    have h6 : R * d * d ≤ R * d * (128 * m * ℓ) := by gcongr
    have h7 : R * d * (128 * m * ℓ) = 128 * ℓ * (d * m * R) := by ring
    have h8 : 128 * (ℓ : ℝ) * (d * m * R) ≤ 128 * ℓ * (8 * n) := by gcongr
    have e : 512 * (2 * (n : ℝ) / (d : ℝ) ^ 2 * ℓ) = 1024 * n * ℓ / (d : ℝ) ^ 2 := by ring
    rw [e, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  have h7 : 1 / (w ^ (h - 1) * ℓ) ≤ 512 / R := h2.trans h3
  calc cy * R * (1 / (w ^ (h - 1) * ℓ)) ≤ cy * R * (512 / R) := by gcongr
    _ = 512 * cy := by field_simp

/-- The jump bound: `3yd/((u-1)λ) ≤ 6144 c_y/c_T` for `y = c_y R` and `u = c_T n/d ≥ 2`. -/
theorem above_jump (HA : AboveHyp G n d ℓ μ m h) {cy cT : ℝ} (hcy : 0 ≤ cy) (hcT : 0 < cT)
    (hus2 : 2 ≤ cT * n / d) :
    3 * (cy * edgeExcess d μ m) * d / ((cT * n / d - 1) * ℓ) ≤ 6144 * cy / cT := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set R := edgeExcess d μ m with hRdef
  have hR1 : 1 ≤ R := HA.pair.R_ge
  have hs3 : (d : ℝ) / n * m * R ≤ 8 := HA.pair.s3_hi
  obtain ⟨hx1, -⟩ := above_ratio HA.range HA.pair HA.kappa_gt
  have h4 : (d : ℝ) ≤ 128 * m * ℓ := by
    rw [div_le_div_iff₀ (by positivity) hdR] at hx1
    linarith
  set us : ℝ := cT * n / d with hus
  have hus1 : us / 2 ≤ us - 1 := by linarith
  have h5 : cT * m * R / 8 ≤ us := by
    rw [hus, le_div_iff₀ hdR]
    have : (d : ℝ) * m * R ≤ 8 * n := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn] at hs3; linarith
    nlinarith
  have h6 : 0 < us - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) hcT]
  -- `3 c_y R d c_T ≤ 6144 c_y (u - 1) λ`
  have h7 : 3 * (cy * R) * d * cT ≤ 3 * (cy * R) * (128 * m * ℓ) * cT := by gcongr
  have h8 : cT * m * R ≤ 16 * (us - 1) := by linarith
  have h9 : 3 * (cy * R) * (128 * m * ℓ) * cT = 384 * cy * ℓ * (cT * m * R) := by ring
  have h10 : 384 * cy * ℓ * (cT * m * R) ≤ 384 * cy * ℓ * (16 * (us - 1)) := by gcongr
  nlinarith

/-- `2n ≤ λ²` above the balanced range. -/
theorem above_n2 (HA : AboveHyp G n d ℓ μ m h) : 2 * (n : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set R := edgeExcess d μ m with hRdef
  have hR1 : 1 ≤ R := HA.pair.R_ge
  have hs3 : 1 / 8 ≤ (d : ℝ) / n * m * R := HA.pair.s3_lo
  have hl := above_lam HA.range HA.pair HA.kappa_gt
  have hκ := HA.kappa_gt
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκdef
  -- `n ≤ 64 m² R² κ`
  have h1 : (n : ℝ) ≤ 8 * d * m * R := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn] at hs3; linarith
  have h2 : (n : ℝ) ≤ 64 * m ^ 2 * R ^ 2 * κ := by
    rw [hκdef]
    have : (n : ℝ) * n ≤ (8 * d * m * R) ^ 2 := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ hn]; nlinarith
  have h3 : R * κ / 16 ≤ ℓ := hl
  have hκ0 : 0 ≤ κ := by positivity
  have h4 : (R * κ / 16) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : 128 * m ^ 2 * R ^ 2 * κ ≤ (R * κ / 16) ^ 2 := by
    have : (R * κ / 16) ^ 2 = R ^ 2 * κ * (κ / 256) := by ring
    rw [this]
    have : 128 * m ^ 2 ≤ κ / 256 := by nlinarith
    have : 0 ≤ R ^ 2 * κ := by positivity
    nlinarith
  linarith

end Graph

end WLUpper
