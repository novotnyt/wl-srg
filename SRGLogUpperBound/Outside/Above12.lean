import SRGLogUpperBound.Sparse.Regimes
import SRGLogUpperBound.Outside.Inter12

/-! # Choosing the intersection exponent above the balanced range -/

open Finset

namespace WLUpper

/-- `β_h = (λ/d)^h κ`. -/
noncomputable def betaH (n d ℓ h : ℕ) : ℝ := ((ℓ : ℝ) / d) ^ h * ((d : ℝ) ^ 2 / n)

/-- `γ_h = d(d/n)^h`. -/
noncomputable def gammaH (n d h : ℕ) : ℝ := d * ((d : ℝ) / n) ^ h

/-- `b_h = (d/n)(λ/μ)^h`. -/
noncomputable def bH (n d ℓ μ h : ℕ) : ℝ := (d : ℝ) / n * ((ℓ : ℝ) / μ) ^ h

section Facts

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ}

/-- The hypotheses of Section 12.3, with the exponent `h`. -/
structure AboveHyp (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ m h : ℕ) : Prop where
  range : SparseRange G n d ℓ μ m
  pair : SparsePair G n d ℓ μ m (edgeExcess d μ m) 8
  R_gt : (m : ℝ) ^ ((1 : ℝ) / 12) < edgeExcess d μ m
  kappa_gt : 65536 * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n
  h_ge : 3 ≤ h
  h_le : h ≤ 5
  beta_le : betaH n d ℓ h ≤ 2
  beta_gt : 2 < betaH n d ℓ (h - 1)

omit [DecidableEq V] in
/-- `λ ≥ Rκ/16` above the balanced range. -/
theorem above_lam (H : SparseRange G n d ℓ μ m)
    (hP : SparsePair G n d ℓ μ m (edgeExcess d μ m) 8)
    (hκ : 65536 * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n) :
    edgeExcess d μ m * ((d : ℝ) ^ 2 / n) / 16 ≤ ℓ := by
  obtain ⟨hm, hμ, -⟩ := H.basic
  have hR := H.edgeExcess_mul
  set R := edgeExcess d μ m
  set κ : ℝ := (d : ℝ) ^ 2 / n
  have hμlo : κ / 4 ≤ μ := hP.mu_lo
  have hR1 : 1 ≤ R := hP.R_ge
  have hκ0 : 0 ≤ κ := by positivity
  have e : (ℓ : ℝ) * m = R * (((m : ℝ) - 1) * μ) + μ * m - (m : ℝ) ^ 2 := by
    linear_combination -hR
  have h1 : R * ((m : ℝ) * κ / 8) ≤ R * (((m : ℝ) - 1) * μ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    calc (m : ℝ) * κ / 8 = (m / 2) * (κ / 4) := by ring
      _ ≤ ((m : ℝ) - 1) * μ := mul_le_mul this hμlo (by positivity) (by linarith)
  have h2 : 16 * (m : ℝ) ≤ R * κ := by
    have : 16 * (m : ℝ) ≤ κ := by nlinarith
    nlinarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h3 : R * κ / 16 * m ≤ (ℓ : ℝ) * m := by
    rw [e]
    have : 0 ≤ (μ : ℝ) * m := by positivity
    nlinarith
  exact le_of_mul_le_mul_right h3 hm0

omit [DecidableEq V] in
/-- `1/(128m) ≤ λ/d ≤ 16/m` above the balanced range. -/
theorem above_ratio (H : SparseRange G n d ℓ μ m)
    (hP : SparsePair G n d ℓ μ m (edgeExcess d μ m) 8)
    (hκ : 65536 * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n) :
    1 / (128 * (m : ℝ)) ≤ (ℓ : ℝ) / d ∧ (ℓ : ℝ) / d ≤ 16 / m := by
  obtain ⟨hm, hμ, -, -, hn, hd20, -⟩ := H.basic
  have hl := above_lam H hP hκ
  set R := edgeExcess d μ m
  have hdR : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hs3lo : 1 / 8 ≤ (d : ℝ) / n * m * R := hP.s3_lo
  have hs3hi : (d : ℝ) / n * m * R ≤ 8 := hP.s3_hi
  have hlam : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
  have e1 : R * ((d : ℝ) ^ 2 / n) / 16 / d = (d : ℝ) / n * m * R / (16 * m) := by
    field_simp
  have e2 : 2 * R * ((d : ℝ) ^ 2 / n) / d = 2 * ((d : ℝ) / n * m * R) / m := by
    field_simp
  constructor
  · have h1 : R * ((d : ℝ) ^ 2 / n) / 16 / d ≤ (ℓ : ℝ) / d := by gcongr
    rw [e1] at h1
    have h2 : 1 / (128 * (m : ℝ)) ≤ (d : ℝ) / n * m * R / (16 * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · have h1 : (ℓ : ℝ) / d ≤ 2 * R * ((d : ℝ) ^ 2 / n) / d := by gcongr
    rw [e2] at h1
    have h2 : 2 * ((d : ℝ) / n * m * R) / m ≤ 16 / m := by gcongr; linarith
    linarith

omit [DecidableEq V] in
/-- The choice of `h`. -/
theorem exists_h (H : SparseRange G n d ℓ μ m)
    (hP : SparsePair G n d ℓ μ m (edgeExcess d μ m) 8)
    (hκ : 65536 * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n) (hm : 4194304 ≤ (m : ℝ)) :
    ∃ h, 3 ≤ h ∧ h ≤ 5 ∧ betaH n d ℓ h ≤ 2 ∧ 2 < betaH n d ℓ (h - 1) := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, hd14, -⟩ := H.basic
  obtain ⟨hx1, hx2⟩ := above_ratio H hP hκ
  have hm0 : (0 : ℝ) < m := by linarith
  have hdR : (0 : ℝ) < d := by linarith
  set x : ℝ := (ℓ : ℝ) / d with hx
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκdef
  have hκ0 : 0 < κ := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hx1' : x ≤ 1 := hx2.trans (by rw [div_le_one hm0]; linarith)
  have hstep : ∀ h, betaH n d ℓ (h + 1) ≤ betaH n d ℓ h := by
    intro h
    unfold betaH
    rw [← hx, ← hκdef, pow_succ]
    have : 0 ≤ x ^ h * κ := by positivity
    nlinarith
  have hb2 : 2 < betaH n d ℓ 2 := by
    unfold betaH
    rw [← hx, ← hκdef]
    have h1 : (1 / (128 * (m : ℝ))) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx1 2
    have h2 : (1 / (128 * (m : ℝ))) ^ 2 * κ ≤ x ^ 2 * κ := mul_le_mul_of_nonneg_right h1 hκ0.le
    have h3 : 2 < (1 / (128 * (m : ℝ))) ^ 2 * κ := by
      rw [div_pow, one_pow, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hb5 : betaH n d ℓ 5 ≤ 2 := by
    unfold betaH
    rw [← hx, ← hκdef]
    have hκm : κ ≤ 8 * (m : ℝ) ^ 4 := hP.kappa_hi
    have h1 : x ^ 5 ≤ (16 / (m : ℝ)) ^ 5 := pow_le_pow_left₀ hx0.le hx2 5
    have h2 : x ^ 5 * κ ≤ (16 / (m : ℝ)) ^ 5 * (8 * m ^ 4) :=
      mul_le_mul h1 hκm hκ0.le (by positivity)
    have e : (16 / (m : ℝ)) ^ 5 * (8 * m ^ 4) = 8388608 / m := by field_simp; norm_num
    rw [e] at h2
    have : (8388608 : ℝ) / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith
    linarith
  by_cases h3 : betaH n d ℓ 3 ≤ 2
  · exact ⟨3, le_rfl, by norm_num, h3, hb2⟩
  by_cases h4 : betaH n d ℓ 4 ≤ 2
  · exact ⟨4, by norm_num, by norm_num, h4, by push Not at h3; exact h3⟩
  · exact ⟨5, by norm_num, le_rfl, hb5, by push Not at h4; exact h4⟩

/-- The numerical core of the single-intersection case. -/
theorem inter_core {x y r κ d n bs m R : ℝ} {h : ℕ} (hh : 1 ≤ h) (hx : 0 < x) (hy : 0 < y)
    (_hr : 0 < r) (hbs : 0 < bs) (hm : 0 < m) (hn : 0 < n) (hyr : x ≤ y * r)
    (hb : y * r ^ h ≤ bs) (hβ' : 2 < x ^ (h - 1) * κ) (hκ : κ = d * y) (hny : n * y = d)
    (hxm : 1 / (128 * m) ≤ x) (hs3 : y * m * R ≤ 8) :
    R / (512 * bs) ≤ n * y ^ h := by
  have hd : 0 < d := by rw [← hny]; positivity
  -- `x^h y ≤ y^h bs`
  have h1 : x ^ h ≤ y ^ h * r ^ h := by rw [← mul_pow]; exact pow_le_pow_left₀ hx.le hyr h
  have h2 : x ^ h * y ≤ y ^ h * bs := by
    have := mul_le_mul_of_nonneg_left hb (pow_nonneg hy.le h)
    have : x ^ h * y ≤ y ^ h * r ^ h * y := mul_le_mul_of_nonneg_right h1 hy.le
    nlinarith
  -- `x^h d > 2x/y`
  have h3 : 2 * x < x ^ h * κ := by
    have e : x ^ h = x * x ^ (h - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, mul_assoc]
    have := mul_lt_mul_of_pos_left hβ' hx
    linarith
  rw [hκ] at h3
  -- combine
  have h4 : 2 * x / y ≤ n * y ^ h * bs := by
    rw [div_le_iff₀ hy]
    have : x ^ h * (d * y) = d * (x ^ h * y) := by ring
    rw [this] at h3
    have : d * (x ^ h * y) ≤ d * (y ^ h * bs) := mul_le_mul_of_nonneg_left h2 hd.le
    rw [← hny] at this h3
    have e : n * y * (y ^ h * bs) = n * y ^ h * bs * y := by ring
    linarith
  have h5 : R / 512 ≤ 2 * x / y := by
    rw [div_le_div_iff₀ (by norm_num) hy]
    have : R * y * m ≤ 8 := by linarith
    have h6 : 1 ≤ 128 * m * x := by
      rw [div_le_iff₀ (by positivity)] at hxm; linarith
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

omit [DecidableEq V] in
/-- `(nλ/d²)^h ≤ b_* n/d` and `u₀ ≥ R/(512 b_*)` in the single-intersection case. -/
theorem inter_hyps {h : ℕ} (H : AboveHyp G n d ℓ μ m h) {bs : ℝ} (hbs : 0 < bs)
    (hb : bH n d ℓ μ h ≤ bs) :
    ((n : ℝ) * ℓ / (d : ℝ) ^ 2) ^ h ≤ bs * (n / d) ∧
      1 / (512 * bs) * edgeExcess d μ m ≤ n * ((d : ℝ) / n) ^ h := by
  obtain ⟨hm2, hμ, hℓ, -, hn, hd20, -⟩ := H.range.basic
  obtain ⟨hx1, hx2⟩ := above_ratio H.range H.pair H.kappa_gt
  have hdR : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hμκ : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n := H.pair.mu_hi
  set x : ℝ := (ℓ : ℝ) / d with hx
  set y : ℝ := (d : ℝ) / n with hy
  set r : ℝ := (ℓ : ℝ) / μ with hr
  have hy0 : 0 < y := by positivity
  have hr0 : 0 < r := by positivity
  have hx0 : 0 < x := by positivity
  have hyr : x ≤ y * r := by
    rw [hx, hy, hr, div_mul_div_comm, div_le_div_iff₀ hdR (by positivity)]
    rw [le_div_iff₀ hn] at hμκ
    have : (ℓ : ℝ) * (n * μ) ≤ ℓ * (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbR : y * r ^ h ≤ bs := hb
  constructor
  · have e : (n : ℝ) * ℓ / (d : ℝ) ^ 2 = x / y := by rw [hx, hy]; field_simp
    rw [e]
    have h1 : x / y ≤ r := by rw [div_le_iff₀ hy0]; linarith
    have h2 : (x / y) ^ h ≤ r ^ h := pow_le_pow_left₀ (by positivity) h1 h
    have h3 : r ^ h ≤ bs / y := by rw [le_div_iff₀ hy0]; linarith
    have e2 : bs / y = bs * (n / d) := by rw [hy]; field_simp
    linarith
  · have hβ' := H.beta_gt
    unfold betaH at hβ'
    rw [← hx] at hβ'
    have hcore := inter_core (κ := (d : ℝ) ^ 2 / n) (d := d) (n := n) (m := m)
      (R := edgeExcess d μ m) (by have := H.h_ge; omega) hx0 hy0 hr0 hbs hm0 hn hyr hbR hβ'
      (by rw [hy]; field_simp) (by rw [hy]; field_simp) hx1
      (by have := H.pair.s3_hi; rw [← hy] at this; linarith)
    rw [one_div_mul_eq_div]
    exact hcore

end Facts
end WLUpper
