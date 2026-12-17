/-
# The numeric conditions of the one-step construction

With `λ = κτ²` (`τ = du/n`) and `v* = δ(n/d)²/(dJ²τ²)`: `dv*/n = δ/(J²λ)` and `τv* = uδ/(J²λ)`.
`one_num` derives the numeric hypotheses of `oneFinal` from bounds `λ ∈ [λ_lo, λ_hi]`,
`τ ≤ τ_hi`, `u ≥ u_lo` and a list of explicit smallness conditions.
-/
import SRGLogUpperBound.Sparse.SlowSetup
import SRGLogUpperBound.Sparse.OneStepFinal

open Finset

namespace WLUpper

/-- `dv*/n = δ/(J²κτ²)` and `τv* = uδ/(J²κτ²)`. -/
theorem vs_eqs {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {u δ J vs : ℝ} (hu : 0 < u) (hJ : 0 < J)
    (hvs : vs = δ * ((n : ℝ) / d) ^ 2 / (d * (J * (d * u / n)) ^ 2)) :
    d * vs / n = δ / (J ^ 2 * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 2)) ∧
      d * u / n * vs = u * δ / (J ^ 2 * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  subst hvs
  constructor <;> field_simp

set_option maxHeartbeats 4000000 in
/-- **The numeric conditions of the one-step construction.** -/
theorem one_num {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {m R C₀ u δ P Q J f₀ k K₀ K' c₁ vs Llo Lhi
    τhi ulo : ℝ} (hm1 : 1 ≤ m) (hR1 : 1 ≤ R) (hC₀ : 1 ≤ C₀) (hRm : R ≤ C₀ * m)
    (hdn : (d : ℝ) / n ≤ C₀ / (m * R)) (hnd : m * R / C₀ ≤ (n : ℝ) / d)
    (hu : 0 < u) (hulo : ulo ≤ u) (hulo0 : 0 < ulo)
    (hLlo : Llo ≤ (d : ℝ) ^ 2 / n * (d * u / n) ^ 2) (hLhi : (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 ≤ Lhi)
    (hLlo0 : 0 < Llo) (hτhi : d * u / n ≤ τhi)
    (hP1 : 1 ≤ P) (hQ1 : 1 ≤ Q) (hQJ : Q ≤ J) (hk0 : 0 < k) (_hk1 : k ≤ 1) (hK₀ : 1 ≤ K₀)
    (hK' : 1 ≤ K') (hc₁ : 0 < c₁) (hδ : 0 < δ) (hf₀ : 0 < f₀)
    (hvs : vs = δ * ((n : ℝ) / d) ^ 2 / (d * (J * (d * u / n)) ^ 2))
    -- the smallness conditions
    (S0 : δ ≤ Llo) (S0' : 1 < f₀ * Llo)
    (S1 : J ^ 2 * Lhi ≤ ulo * δ) (S2 : J ^ 2 * Lhi ≤ m * δ)
    (S3 : K₀ * P ^ 6 * (J ^ 2 * Lhi) ≤ δ * m ^ ((1 : ℝ) / 4))
    (S4 : K₀ * P ^ 6 * C₀ ^ 2 ≤ δ * m ^ 2)
    (S5 : f₀ * J ^ 2 * Lhi ^ 2 * τhi ≤ δ) (S5' : Real.exp 1 * f₀ * Lhi * τhi < 1)
    (S6 : J * P * τhi ≤ 1) (S6' : τhi ≤ 1)
    (S7 : 8 * (Real.exp 1 * f₀) * (C₀ / m) ≤ k ^ 3 * (1 / K₀))
    (S8 : (2 * P / k ^ 2) ^ 3 * (4 * K₀ * (J ^ 2 * Lhi) / (c₁ ^ 2 * m * (m * (d * u / n)) * δ)) ≤
      1 / 18)
    (S9 : P ^ 2 * (K₀ * J ^ 2 / (k ^ 2 * ulo * δ) + 2 * ((Q / k) ^ 3 * (K' *
      (C₀ / m + R * (J ^ 2 * Lhi) / (m * ulo * δ))))) ≤ (k ^ 2 / 12) ^ 2)
    (S10 : 9 * (J ^ 2 * Lhi) / (ulo * δ) + 41 * ((Q / k) ^ 3 * (K' *
      (C₀ / m + R * (J ^ 2 * Lhi) / (m * ulo * δ)))) +
      81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo) + (Q / k) ^ 3 * (Real.exp 1 * f₀) *
        (Lhi * τhi + Lhi / m)) ≤ 1 / 2) :
    J * P * (d * u / n) ≤ 1 ∧ d * u / n ≤ 1 ∧ d * vs / n ≤ 1 ∧ 1 ≤ m * (d * vs / n) ∧
    K₀ * (n * (P ^ 3) ^ 2) ≤ d * vs * m ^ ((1 : ℝ) / 4) ∧
    1 * K₀ * (P ^ 3) ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2 ∧
    1 < f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 2 ∧
    Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 3 < 1 ∧
    d * u / n * vs ≤ f₀ * d * (d * u / n) ^ 3 ∧ f₀ * d * (d * u / n) ^ 3 ≤ vs ∧
    1 ≤ d * u / n * vs ∧
    8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ k ^ 3 * (1 / K₀) ∧
    (2 * P / k ^ 2) ^ 3 * (4 * K₀ / (c₁ ^ 2 * m ^ 2 * (d * (d * u / n * vs) / n))) ≤ 1 / 18 ∧
    P ^ 2 * (1 / ((d : ℝ) / n * ((k * (d * u / n)) ^ 2 *
      (1 / K₀ * (d * (d * u / n * vs))))) + 2 * (R * ((Q / k) ^ 3 *
        (K' * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))))) ≤ (k ^ 2 / 12) ^ 2 ∧
    9 / (d * u / n * vs) + 41 * R * ((Q / k) ^ 3 *
      (K' * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))) +
      81 / 4 * (R * K' / m) * ((Q / k) ^ 2 * ((d : ℝ) / n * vs) +
        (Q / k) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 3 +
          (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 / m)) ≤ 1 / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR0 : 0 < R := by linarith
  have hJ1 : 1 ≤ J := hQ1.trans hQJ
  have hJ0 : 0 < J := by linarith
  set τ : ℝ := d * u / n with hτ
  have hτ0 : 0 < τ := by positivity
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hκ0 : 0 < κ := by positivity
  set lam : ℝ := κ * τ ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨e1, e2⟩ := vs_eqs hn hd hu hJ0 hvs
  rw [← hτ, ← hκ, ← hlam] at e1 e2
  have hLhi0 : 0 < Lhi := lt_of_lt_of_le hlam0 hLhi
  have hJ2 : 1 ≤ J ^ 2 := one_le_pow₀ hJ1
  have hJl : J ^ 2 * lam ≤ J ^ 2 * Lhi := by gcongr
  have hJl0 : 0 < J ^ 2 * lam := by positivity
  -- `τv* ≥ ulo δ/(J²Lhi)`
  have hτvs : ulo * δ / (J ^ 2 * Lhi) ≤ τ * vs := by
    rw [e2]
    calc ulo * δ / (J ^ 2 * Lhi) ≤ u * δ / (J ^ 2 * Lhi) := by gcongr
      _ ≤ u * δ / (J ^ 2 * lam) := by gcongr
  have hτvs1 : 1 ≤ τ * vs := by
    refine le_trans ?_ hτvs
    rw [le_div_iff₀ (by positivity)]; linarith
  have hτvs0 : 0 < τ * vs := by linarith
  have hdvs : d * vs / n ≤ δ / (J ^ 2 * Llo) := by
    rw [e1]
    have : J ^ 2 * Llo ≤ J ^ 2 * lam := by gcongr
    gcongr
  have hdvs' : δ / (J ^ 2 * Lhi) ≤ d * vs / n := by rw [e1]; gcongr
  have hvs0 : 0 < vs := by
    have : 0 < d * vs / n := lt_of_lt_of_le (by positivity) hdvs'
    by_contra hc; push Not at hc
    have : d * vs / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hdR.le hc) hnR.le
    linarith
  -- `vs = (n/d) δ/(J²λ)`
  have hvs_nd : vs = (n : ℝ) / d * (δ / (J ^ 2 * lam)) := by
    rw [← e1]; field_simp
  have hdτ : (d : ℝ) * τ ^ 2 = (n : ℝ) / d * lam := by
    rw [hlam, hκ]; field_simp
  have hinv : 1 / (τ * vs) ≤ J ^ 2 * Lhi / (ulo * δ) := by
    calc 1 / (τ * vs) ≤ 1 / (ulo * δ / (J ^ 2 * Lhi)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hτvs
      _ = J ^ 2 * Lhi / (ulo * δ) := by field_simp
  have hRmix : R * ((d : ℝ) / n + 1 / (m * (τ * vs))) ≤
      C₀ / m + R * (J ^ 2 * Lhi) / (m * ulo * δ) := by
    have a1 : R * ((d : ℝ) / n) ≤ C₀ / m := by
      calc R * ((d : ℝ) / n) ≤ R * (C₀ / (m * R)) := mul_le_mul_of_nonneg_left hdn hR0.le
        _ = C₀ / m := by field_simp
    have a2 : R * (1 / (m * (τ * vs))) ≤ R * (J ^ 2 * Lhi) / (m * ulo * δ) := by
      have : 1 / (m * (τ * vs)) = 1 / m * (1 / (τ * vs)) := by field_simp
      rw [this]
      calc R * (1 / m * (1 / (τ * vs))) ≤ R * (1 / m * (J ^ 2 * Lhi / (ulo * δ))) := by
            gcongr
        _ = R * (J ^ 2 * Lhi) / (m * ulo * δ) := by field_simp
    rw [mul_add]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hτvs1, ?_, ?_, ?_, ?_⟩
  · calc J * P * τ ≤ J * P * τhi := by gcongr
      _ ≤ 1 := S6
  · linarith
  · refine hdvs.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  · calc (1 : ℝ) ≤ m * (δ / (J ^ 2 * Lhi)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
      _ ≤ m * (d * vs / n) := by gcongr
  · -- hH3
    have h1 : K₀ * P ^ 6 ≤ δ * m ^ ((1 : ℝ) / 4) / (J ^ 2 * Lhi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : δ * m ^ ((1 : ℝ) / 4) / (J ^ 2 * Lhi) ≤ d * vs / n * m ^ ((1 : ℝ) / 4) := by
      calc δ * m ^ ((1 : ℝ) / 4) / (J ^ 2 * Lhi) = δ / (J ^ 2 * Lhi) * m ^ ((1 : ℝ) / 4) := by
            ring
        _ ≤ d * vs / n * m ^ ((1 : ℝ) / 4) := by gcongr
    have h3 : K₀ * (n * (P ^ 3) ^ 2) = n * (K₀ * P ^ 6) := by ring
    rw [h3]
    calc (n : ℝ) * (K₀ * P ^ 6) ≤ n * (d * vs / n * m ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hnR.le
      _ = d * vs * m ^ ((1 : ℝ) / 4) := by field_simp
  · -- hH4
    have h1 : m / C₀ ≤ (n : ℝ) / d := le_trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith) hnd
    have h2 : (m / C₀) ^ 2 ≤ ((n : ℝ) / d) ^ 2 := by gcongr
    have h3 : K₀ * P ^ 6 ≤ δ * (m / C₀) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    calc 1 * K₀ * (P ^ 3) ^ 2 = K₀ * P ^ 6 := by ring
      _ ≤ δ * (m / C₀) ^ 2 := h3
      _ ≤ δ * ((n : ℝ) / d) ^ 2 := by gcongr
  · -- hβ
    calc (1 : ℝ) < f₀ * Llo := S0'
      _ ≤ f₀ * lam := by gcongr
      _ = f₀ * κ * τ ^ 2 := by rw [hlam]; ring
  · -- hI
    calc Real.exp 1 * f₀ * κ * τ ^ 3 = Real.exp 1 * f₀ * lam * τ := by rw [hlam]; ring
      _ ≤ Real.exp 1 * f₀ * Lhi * τhi := by gcongr
      _ < 1 := S5'
  · -- hst1
    rw [hvs_nd]
    have h1 : δ ≤ f₀ * J ^ 2 * lam ^ 2 := by
      have : Llo ≤ f₀ * lam ^ 2 := by
        have h2 : Llo * 1 ≤ Llo * (f₀ * Llo) := by gcongr
        have h3 : f₀ * Llo ^ 2 ≤ f₀ * lam ^ 2 := by gcongr
        nlinarith
      have : f₀ * lam ^ 2 ≤ f₀ * J ^ 2 * lam ^ 2 := by
        have : 0 ≤ f₀ * lam ^ 2 := by positivity
        nlinarith
      linarith
    calc τ * ((n : ℝ) / d * (δ / (J ^ 2 * lam))) = (n : ℝ) / d * (δ / (J ^ 2 * lam)) * τ := by ring
      _ ≤ (n : ℝ) / d * (f₀ * lam) * τ := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; nlinarith
      _ = f₀ * (d * τ ^ 2) * τ := by rw [hdτ]; ring
      _ = f₀ * d * τ ^ 3 := by ring
  · -- hst2
    rw [hvs_nd]
    have h1 : f₀ * lam * τ ≤ δ / (J ^ 2 * lam) := by
      rw [le_div_iff₀ (by positivity)]
      calc f₀ * lam * τ * (J ^ 2 * lam) = f₀ * J ^ 2 * lam ^ 2 * τ := by ring
        _ ≤ f₀ * J ^ 2 * Lhi ^ 2 * τhi := by gcongr
        _ ≤ δ := S5
    have e3 : f₀ * d * τ ^ 3 = (n : ℝ) / d * (f₀ * lam * τ) := by
      rw [show f₀ * d * τ ^ 3 = f₀ * (d * τ ^ 2) * τ by ring, hdτ]; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · -- N2
    have hdn' : (d : ℝ) / n ≤ C₀ / m :=
      hdn.trans (div_le_div_of_nonneg_left (by positivity) hm0 (by nlinarith))
    calc 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ 8 * (Real.exp 1 * f₀) * (C₀ / m) :=
          mul_le_mul_of_nonneg_left hdn' (by positivity)
      _ ≤ k ^ 3 * (1 / K₀) := S7
  · -- N3
    refine le_trans ?_ S8
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hX : c₁ ^ 2 * m * (m * τ) * δ / (J ^ 2 * Lhi) ≤ c₁ ^ 2 * m ^ 2 * (d * (τ * vs) / n) := by
      have : d * (τ * vs) / n = τ * (d * vs / n) := by ring
      rw [this]
      calc c₁ ^ 2 * m * (m * τ) * δ / (J ^ 2 * Lhi) =
            c₁ ^ 2 * m ^ 2 * (τ * (δ / (J ^ 2 * Lhi))) := by ring
        _ ≤ c₁ ^ 2 * m ^ 2 * (τ * (d * vs / n)) := by gcongr
    have hX0 : 0 < c₁ ^ 2 * m * (m * τ) * δ / (J ^ 2 * Lhi) := by positivity
    calc 4 * K₀ / (c₁ ^ 2 * m ^ 2 * (d * (τ * vs) / n)) ≤
          4 * K₀ / (c₁ ^ 2 * m * (m * τ) * δ / (J ^ 2 * Lhi)) :=
          div_le_div_of_nonneg_left (by positivity) hX0 hX
      _ = 4 * K₀ * (J ^ 2 * Lhi) / (c₁ ^ 2 * m * (m * τ) * δ) := by field_simp
  · -- N4
    refine le_trans ?_ S9
    have hA : (d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs)))) =
        k ^ 2 * u * δ / (K₀ * J ^ 2) := by
      rw [e2]; rw [hlam, hκ]; field_simp
    have h1 : 1 / ((d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))))) ≤
        K₀ * J ^ 2 / (k ^ 2 * ulo * δ) := by
      rw [hA, one_div_div]
      gcongr
    have h2 := hRmix
    have hQk : 0 ≤ (Q / k) ^ 3 := by positivity
    calc P ^ 2 * (1 / ((d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))))) +
          2 * (R * ((Q / k) ^ 3 * (K' * ((d : ℝ) / n + 1 / (m * (τ * vs))))))) =
          P ^ 2 * (1 / ((d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))))) +
          2 * ((Q / k) ^ 3 * (K' * (R * ((d : ℝ) / n + 1 / (m * (τ * vs))))))) := by ring
      _ ≤ P ^ 2 * (K₀ * J ^ 2 / (k ^ 2 * ulo * δ) + 2 * ((Q / k) ^ 3 * (K' *
          (C₀ / m + R * (J ^ 2 * Lhi) / (m * ulo * δ))))) := by gcongr
  · -- N5
    refine le_trans ?_ S10
    have h1 : 9 / (τ * vs) ≤ 9 * (J ^ 2 * Lhi) / (ulo * δ) := by
      calc 9 / (τ * vs) = 9 * (1 / (τ * vs)) := by ring
        _ ≤ 9 * (J ^ 2 * Lhi / (ulo * δ)) := by gcongr
        _ = 9 * (J ^ 2 * Lhi) / (ulo * δ) := by ring
    have h2 := hRmix
    have h3 : R * K' / m ≤ C₀ * K' := by
      rw [div_le_iff₀ hm0]; nlinarith
    have h4 : (Q / k) ^ 2 * ((d : ℝ) / n * vs) ≤ δ / (k ^ 2 * Llo) := by
      have a : (d : ℝ) / n * vs = d * vs / n := by ring
      rw [a]
      calc (Q / k) ^ 2 * (d * vs / n) ≤ (J / k) ^ 2 * (δ / (J ^ 2 * Llo)) := by
            gcongr
      _ = δ / (k ^ 2 * Llo) := by field_simp
    have h5 : κ * τ ^ 3 + κ * τ ^ 2 / m ≤ Lhi * τhi + Lhi / m := by
      have e5 : κ * τ ^ 3 = lam * τ := by rw [hlam]; ring
      have e6 : κ * τ ^ 2 / m = lam / m := by rw [hlam]
      rw [e5, e6]
      exact add_le_add (mul_le_mul hLhi hτhi hτ0.le hLhi0.le)
        (div_le_div_of_nonneg_right hLhi hm0.le)
    have hQk : 0 ≤ (Q / k) ^ 3 := by positivity
    have hpos : 0 ≤ (Q / k) ^ 2 * ((d : ℝ) / n * vs) + (Q / k) ^ 3 * (Real.exp 1 * f₀) *
        (κ * τ ^ 3 + κ * τ ^ 2 / m) := by positivity
    calc 9 / (τ * vs) + 41 * R * ((Q / k) ^ 3 * (K' * ((d : ℝ) / n + 1 / (m * (τ * vs))))) +
          81 / 4 * (R * K' / m) * ((Q / k) ^ 2 * ((d : ℝ) / n * vs) +
            (Q / k) ^ 3 * (Real.exp 1 * f₀) * (κ * τ ^ 3 + κ * τ ^ 2 / m)) =
          9 / (τ * vs) + 41 * ((Q / k) ^ 3 * (K' * (R * ((d : ℝ) / n + 1 / (m * (τ * vs)))))) +
          81 / 4 * (R * K' / m) * ((Q / k) ^ 2 * ((d : ℝ) / n * vs) +
            (Q / k) ^ 3 * (Real.exp 1 * f₀) * (κ * τ ^ 3 + κ * τ ^ 2 / m)) := by ring
      _ ≤ 9 * (J ^ 2 * Lhi) / (ulo * δ) + 41 * ((Q / k) ^ 3 * (K' *
          (C₀ / m + R * (J ^ 2 * Lhi) / (m * ulo * δ)))) +
          81 / 4 * (C₀ * K') * (δ / (k ^ 2 * Llo) + (Q / k) ^ 3 * (Real.exp 1 * f₀) *
            (Lhi * τhi + Lhi / m)) := by
          have hK'0 : 0 ≤ K' := by linarith
          refine add_le_add (add_le_add h1 ?_) ?_
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 hK'0) hQk) (by norm_num)
          · refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) ?_ hpos
              (by positivity)
            exact add_le_add h4 (mul_le_mul_of_nonneg_left h5 (by positivity))

end WLUpper
