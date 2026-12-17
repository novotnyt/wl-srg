/-
# Auxiliary results for Lemma 9.2

* `scale_schedule` — Lemma 8.6 in multiplicative form: scales `n/d = s₀, s₁, …, s_N = s_*` in the
  window `[Mu, Mu/τ]` with `s_{r+1} = fκ s_r τ^{i_r}`, `f ∈ [f₀, e f₀]`, `i_r ≤ I`.
* `sum_nbhd_nbhd`, `sum_nbhd4` — `∑_{z ∈ N(x)} ∑_{z' ∈ N(z)} φ(z') = d² ∑_{z'} P²(x,z') φ(z')` and
  its two-sided version.
* `eST_eq_sum₂` — `e(A, B)` as a double sum.
-/
import SRGLogUpperBound.Sparse.Recursion

open Finset

namespace WLUpper

/-- **Lemma 8.6**, multiplicative form. -/
theorem scale_schedule {κ τ u M f₀ s₀ sstar : ℝ} {I : ℕ} (r₀ : ℕ) (hκ : 0 < κ) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hu : 0 < u) (hM : 0 < M) (hf₀ : 1 < κ * f₀)
    (hI : Real.exp 1 * (κ * f₀) * τ ^ I < 1)
    (hs₀ : M * u ≤ s₀) (hs₀' : s₀ ≤ M * u / τ) (hss : M * u ≤ sstar) (hss' : sstar ≤ M * u / τ) :
    ∃ (N : ℕ) (f : ℝ) (i : ℕ → ℕ) (sc : ℕ → ℝ), r₀ ≤ N ∧ 1 ≤ N ∧
      (N : ℝ) ≤ Real.log (1 / τ) + 1 + r₀ ∧ f₀ ≤ f ∧ f ≤ Real.exp 1 * f₀ ∧ sc 0 = s₀ ∧
      sc N = sstar ∧ (∀ r, i r ≤ I) ∧ (∀ r, sc (r + 1) = f * κ * sc r * τ ^ i r) ∧
      ∀ r, M * u ≤ sc r ∧ sc r ≤ M * u / τ := by
  have hf₀0 : 0 < f₀ := by
    by_contra h; push Not at h
    have : κ * f₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le h
    linarith
  have hMu : 0 < M * u := mul_pos hM hu
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le hMu hs₀
  have hss0 : 0 < sstar := lt_of_lt_of_le hMu hss
  set β := Real.log (κ * f₀) with hβ
  set ℓ := Real.log (1 / τ) with hℓ
  have hβ0 : 0 < β := Real.log_pos hf₀
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hτ]; linarith)
  have hℓτ : ℓ = - Real.log τ := by rw [hℓ, one_div, Real.log_inv]
  have hβI : β + 1 < I * ℓ := by
    have h1 : Real.log (Real.exp 1 * (κ * f₀) * τ ^ I) < 0 :=
      Real.log_neg (by positivity) hI
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h1
    rw [hℓτ]; linarith
  set a := Real.log (M * u) with ha
  have haℓ : a + ℓ = Real.log (M * u / τ) := by
    rw [ha, hℓ, ← Real.log_mul hMu.ne' (by positivity)]
    congr 1; field_simp
  have hx₀ : a ≤ Real.log s₀ := Real.log_le_log hMu hs₀
  have hx₀' : Real.log s₀ ≤ a + ℓ := by rw [haℓ]; exact Real.log_le_log hs₀0 hs₀'
  have hy : a ≤ Real.log sstar := Real.log_le_log hMu hss
  have hy' : Real.log sstar ≤ a + ℓ := by rw [haℓ]; exact Real.log_le_log hss0 hss'
  obtain ⟨N, φ, i, x, hNr, hN1, hNub, hφ0, hφ1, hx0, hxN, hi, hrec, hwin⟩ :=
    schedule (I := I) r₀ hβ0 hℓ0 hβI hx₀ hx₀' hy hy'
  refine ⟨N, f₀ * Real.exp φ, i, fun r => Real.exp (x r), hNr, hN1, hNub, ?_, ?_, ?_, ?_, hi,
    fun r => ?_, fun r => ⟨?_, ?_⟩⟩
  · exact le_mul_of_one_le_right hf₀0.le (Real.one_le_exp hφ0)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hφ1) hf₀0.le
  · simp only [hx0, Real.exp_log hs₀0]
  · simp only [hxN, Real.exp_log hss0]
  · simp only
    rw [hrec r, Real.exp_sub, Real.exp_add, Real.exp_add, hβ, Real.exp_log (by positivity), hℓτ,
      mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hτ, div_inv_eq_mul]
    ring
  · have := Real.exp_le_exp.2 (hwin r).1
    rwa [ha, Real.exp_log hMu] at this
  · have := Real.exp_le_exp.2 (hwin r).2
    rwa [haℓ, Real.exp_log (by positivity)] at this

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- `∑_{z ∈ N(x)} ∑_{z' ∈ N(z)} φ(z') = d² ∑_{z'} P²(x,z') φ(z')`. -/
theorem sum_nbhd_nbhd (hd : 0 < d) (φ : V → ℝ) (x : V) :
    ∑ z ∈ nbhd G x, ∑ z' ∈ nbhd G z, φ z' = (d : ℝ) ^ 2 * ∑ z', Q2 G d x z' * φ z' := by
  rw [← Pop_Pop]
  simp only [Pop, ← sum_div]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- The two-sided version: `∑∑∑∑ B(z',w') = d⁴ ∑_{z',w'} P²(x,z') B(z',w') P²(y,w')`. -/
theorem sum_nbhd4 (hd : 0 < d) (B : V → V → ℝ) (x y : V) :
    ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, ∑ z' ∈ nbhd G z, ∑ w' ∈ nbhd G w, B z' w' =
      (d : ℝ) ^ 4 * ∑ z', ∑ w', Q2 G d x z' * B z' w' * Q2 G d y w' := by
  have h1 : ∀ z, ∑ w ∈ nbhd G y, ∑ z' ∈ nbhd G z, ∑ w' ∈ nbhd G w, B z' w' =
      ∑ z' ∈ nbhd G z, ∑ w ∈ nbhd G y, ∑ w' ∈ nbhd G w, B z' w' := fun z => sum_comm
  simp_rw [h1]
  have h2 : ∀ z', ∑ w ∈ nbhd G y, ∑ w' ∈ nbhd G w, B z' w' =
      (d : ℝ) ^ 2 * ∑ w', Q2 G d y w' * B z' w' := fun z' => sum_nbhd_nbhd hd (B z') y
  simp_rw [h2]
  rw [sum_nbhd_nbhd hd (fun z' => (d : ℝ) ^ 2 * ∑ w', Q2 G d y w' * B z' w') x]
  rw [show (d : ℝ) ^ 4 = (d : ℝ) ^ 2 * (d : ℝ) ^ 2 by ring, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun w' _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- `e(A, B)` as a double sum. -/
theorem eST_eq_sum₂ (A B : Finset V) :
    (eST G A B : ℝ) = ∑ z ∈ A, ∑ w ∈ B, if G.Adj z w then 1 else 0 := by
  unfold eST
  rw [card_filter, sum_product]
  push_cast
  rfl

end WLUpper
