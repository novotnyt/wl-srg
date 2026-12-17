/-
# Neumaier's bound on `μ`

**Theorem** (Neumaier 1979, Theorem 3.1). A strongly regular graph with parameters
`(n, k, λ, μ)`, `G ≠ ⊤`, `0 < μ < k`, and smallest eigenvalue `-m` for an integer `m ≥ 2` has
`μ ≤ m³ (2m - 3)`.

Write `r` for the other nontrivial eigenvalue and `μ̄ = n - 2k + λ` for the `μ` of the complement.
The proof combines (Neumaier's equations (4)–(8)):

* `μ μ̄ = m (m - 1) r (r + 1)`, where `μ̄` is a positive integer, and `μ̄ ≥ r - m + 2` (since
  `λ̄ = μ̄ - (r - m + 2) ≥ 0`, `two_mul_add_two_le`);
* the Krein condition `μ (r + 2m - m²) ≤ r (m - 1)(r + m²)` (`krein`);
* the absolute bound `2n ≤ f (f + 3)` (`absolute_bound`).

With `B = m³ (2m - 3)`, Neumaier's four cases are:

1. `r ≤ m - 1`: `μ ≤ μ μ̄ = m (m - 1) r (r + 1) ≤ m² (m - 1)² ≤ B`;
2. `m - 1 ≤ r ≤ m² - 2`: `μ (r - m + 2) ≤ m (m - 1) r (r + 1) ≤ B (r - m + 2)` (the middle term
   is convex in `r`, so the last inequality holds between the two endpoints);
3. `m² - 2 ≤ r ≤ m² (2m - 3)`: by Krein, `μ (r + 2m - m²) ≤ r (m - 1)(r + m²) ≤ B (r + 2m - m²)`
   (again by convexity, with equality at the right endpoint);
4. `r > m² (2m - 3)`: Krein gives `μ < m r`. If moreover `μ > B`, then writing `m = t + 2`,
   `μ = m s`, `s = m² (2m - 3) + a`, `r = s + b` with `t ≥ 0` and `a, b > 0`, the quantity
   `(2n - f (f + 3)) (μ (r + m))² / (k + m)` is a polynomial in `a, b, t` with positive
   coefficients, contradicting the absolute bound. (Neumaier argues with explicit estimates
   instead; the polynomial was found and checked by computer algebra.)
-/
import Neumaier.Krein

open Finset

namespace Neumaier

/-! ### The real-arithmetic core

Throughout, `m = t + 2` with `t ≥ 0`, and `B = m³ (2m - 3)`. -/

/-- Case 1: `r ≤ m - 1`. -/
theorem case_one {t r μ mub : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hμ : 0 < μ) (hr1 : r ≤ t + 1)
    (hmub : μ * mub = (t + 2) * (t + 2 - 1) * r * (r + 1)) (hmub1 : 1 ≤ mub) :
    μ ≤ (t + 2) ^ 3 * (2 * (t + 2) - 3) := by
  have h1 : μ * 1 ≤ μ * mub := mul_le_mul_of_nonneg_left hmub1 hμ.le
  have h2 : r * (r + 1) ≤ (t + 1) * (t + 2) :=
    mul_le_mul hr1 (by linarith) (by linarith) (by linarith)
  have h3 : (t + 2) * (t + 1) * (r * (r + 1)) ≤ (t + 2) * (t + 1) * ((t + 1) * (t + 2)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : (t + 2) * (t + 2 - 1) * r * (r + 1) = (t + 2) * (t + 1) * (r * (r + 1)) := by ring
  have e4 : (t + 2) ^ 3 * (2 * (t + 2) - 3) - (t + 2) * (t + 1) * ((t + 1) * (t + 2)) =
      (t + 2) ^ 2 * (t ^ 2 + 3 * t + 1) := by ring
  have h4 : 0 ≤ (t + 2) ^ 2 * (t ^ 2 + 3 * t + 1) := by positivity
  linarith

/-- Case 2: `m - 1 ≤ r ≤ m² - 2`. -/
theorem case_two {t r μ mub : ℝ} (ht : 0 ≤ t) (hμ : 0 < μ) (hr1 : t + 1 < r)
    (hr2 : r ≤ (t + 2) ^ 2 - 2)
    (hmub : μ * mub = (t + 2) * (t + 2 - 1) * r * (r + 1)) (hmub2 : r - (t + 2) + 2 ≤ mub) :
    μ ≤ (t + 2) ^ 3 * (2 * (t + 2) - 3) := by
  have h1 : μ * (r - (t + 2) + 2) ≤ μ * mub := mul_le_mul_of_nonneg_left hmub2 hμ.le
  -- `B (r - m + 2) - m (m - 1) r (r + 1) ≥ 0`, a concave function of `r` on `[m - 1, m² - 2]`
  have key : (t + 2) ^ 3 * (2 * (t + 2) - 3) * (r - (t + 2) + 2) -
      (t + 2) * (t + 2 - 1) * r * (r + 1) =
      ((t + 2) ^ 2 - 2 - r) * (t + 2) ^ 2 + (r - (t + 1)) * ((t + 1) * (t + 2) * (t ^ 2 + 2 * t + 2)) +
        (t + 2) * (t + 1) * ((r - (t + 1)) * ((t + 2) ^ 2 - 2 - r)) := by ring
  have g1 : 0 ≤ ((t + 2) ^ 2 - 2 - r) * (t + 2) ^ 2 := mul_nonneg (by linarith) (by positivity)
  have g2 : 0 ≤ (r - (t + 1)) * ((t + 1) * (t + 2) * (t ^ 2 + 2 * t + 2)) :=
    mul_nonneg (by linarith) (by positivity)
  have g3 : 0 ≤ (t + 2) * (t + 1) * ((r - (t + 1)) * ((t + 2) ^ 2 - 2 - r)) := by
    have : 0 ≤ (r - (t + 1)) * ((t + 2) ^ 2 - 2 - r) := mul_nonneg (by linarith) (by linarith)
    positivity
  by_contra hcon
  push Not at hcon
  have h6 : 0 < (μ - (t + 2) ^ 3 * (2 * (t + 2) - 3)) * (r - (t + 2) + 2) :=
    mul_pos (by linarith) (by linarith)
  have e6 : (μ - (t + 2) ^ 3 * (2 * (t + 2) - 3)) * (r - (t + 2) + 2) =
      μ * (r - (t + 2) + 2) - (t + 2) ^ 3 * (2 * (t + 2) - 3) * (r - (t + 2) + 2) := by ring
  linarith

/-- Case 3: `m² - 2 ≤ r ≤ m² (2m - 3)`. -/
theorem case_three {t r μ : ℝ} (ht : 0 ≤ t) (hr1 : (t + 2) ^ 2 - 2 < r)
    (hr2 : r ≤ (t + 2) ^ 2 * (2 * (t + 2) - 3))
    (hK : μ * (r + 2 * (t + 2) - (t + 2) ^ 2) ≤ r * (t + 2 - 1) * (r + (t + 2) ^ 2)) :
    μ ≤ (t + 2) ^ 3 * (2 * (t + 2) - 3) := by
  have hpos : 0 < r + 2 * (t + 2) - (t + 2) ^ 2 := by linarith
  -- `B (r + 2m - m²) - r (m - 1)(r + m²) = (m² (2m - 3) - r)((m - 1) r - m² (m - 2))`
  have key : (t + 2) ^ 3 * (2 * (t + 2) - 3) * (r + 2 * (t + 2) - (t + 2) ^ 2) -
      r * (t + 2 - 1) * (r + (t + 2) ^ 2) =
      ((t + 2) ^ 2 * (2 * (t + 2) - 3) - r) * ((t + 1) * r - (t + 2) ^ 2 * t) := by ring
  have hlow : 0 ≤ (t + 1) * r - (t + 2) ^ 2 * t := by
    have e : (t + 1) * ((t + 2) ^ 2 - 2) - (t + 2) ^ 2 * t = t ^ 2 + 2 * t + 2 := by ring
    have : (t + 1) * ((t + 2) ^ 2 - 2) ≤ (t + 1) * r :=
      mul_le_mul_of_nonneg_left hr1.le (by linarith)
    nlinarith
  have hh : 0 ≤ ((t + 2) ^ 2 * (2 * (t + 2) - 3) - r) * ((t + 1) * r - (t + 2) ^ 2 * t) :=
    mul_nonneg (by linarith) hlow
  by_contra hcon
  push Not at hcon
  have h6 : 0 < (μ - (t + 2) ^ 3 * (2 * (t + 2) - 3)) * (r + 2 * (t + 2) - (t + 2) ^ 2) :=
    mul_pos (by linarith) hpos
  have e6 : (μ - (t + 2) ^ 3 * (2 * (t + 2) - 3)) * (r + 2 * (t + 2) - (t + 2) ^ 2) =
      μ * (r + 2 * (t + 2) - (t + 2) ^ 2) -
        (t + 2) ^ 3 * (2 * (t + 2) - 3) * (r + 2 * (t + 2) - (t + 2) ^ 2) := by ring
  linarith

/-- The polynomial of case 4 has positive coefficients. -/
theorem case_four_poly {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    0 < 2 * ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a)) *
          ((t + 2) ^ 2 * (2 * t + 1) + a + b + (t + 2)) ^ 2 *
          ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) +
            ((t + 2) ^ 2 * (2 * t + 1) + a + b) * (t + 2) - ((t + 2) ^ 2 * (2 * t + 1) + a + b)) -
        ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) +
            ((t + 2) ^ 2 * (2 * t + 1) + a + b) * (t + 2)) ^ 2 * (t + 2 - 1) ^ 2 *
          ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) +
            ((t + 2) ^ 2 * (2 * t + 1) + a + b) * (t + 2) + (t + 2)) -
        3 * ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) +
            ((t + 2) ^ 2 * (2 * t + 1) + a + b) * (t + 2)) * (t + 2 - 1) *
          ((t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a)) *
          ((t + 2) ^ 2 * (2 * t + 1) + a + b + (t + 2)) := by
  ring_nf
  positivity

/-- Case 4: `r > m² (2m - 3)` and `μ > B` contradict the Krein condition and the absolute bound. -/
theorem case_four {t r μ n f k : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hr1 : (t + 2) ^ 2 * (2 * (t + 2) - 3) < r) (hk : k - μ = r * (t + 2))
    (hK : μ * (r + 2 * (t + 2) - (t + 2) ^ 2) ≤ r * (t + 2 - 1) * (r + (t + 2) ^ 2))
    (hf : f * (μ * (r + (t + 2))) = k * (t + 2 - 1) * (k + (t + 2))) (hA : 2 * n ≤ f * (f + 3))
    (hnμ : n * μ = (k - r) * (k + (t + 2))) (hcon : (t + 2) ^ 3 * (2 * (t + 2) - 3) < μ) :
    False := by
  -- Krein gives `μ < m r`
  have hμMr : μ < (t + 2) * r := by
    by_contra hc
    push Not at hc
    have hpos : 0 ≤ r + 2 * (t + 2) - (t + 2) ^ 2 := by nlinarith
    have h1 : (t + 2) * r * (r + 2 * (t + 2) - (t + 2) ^ 2) ≤
        μ * (r + 2 * (t + 2) - (t + 2) ^ 2) := mul_le_mul_of_nonneg_right hc hpos
    have e : (t + 2) * r * (r + 2 * (t + 2) - (t + 2) ^ 2) - r * (t + 2 - 1) * (r + (t + 2) ^ 2) =
        r * (r - (t + 2) ^ 2 * (2 * (t + 2) - 3)) := by ring
    have h2 : 0 < r * (r - (t + 2) ^ 2 * (2 * (t + 2) - 3)) := mul_pos hr (by linarith)
    linarith
  -- the absolute bound, multiplied out
  have hfin : (2 * n - f * (f + 3)) * (μ * (r + (t + 2))) ^ 2 =
      (k + (t + 2)) * (2 * μ * (r + (t + 2)) ^ 2 * (k - r) -
        k ^ 2 * (t + 2 - 1) ^ 2 * (k + (t + 2)) - 3 * k * (t + 2 - 1) * μ * (r + (t + 2))) := by
    linear_combination
      (-(r + (t + 2)) * f * μ - 3 * (r + (t + 2)) * μ - k ^ 2 * (t + 2) + k ^ 2 -
        k * (t + 2) ^ 2 + k * (t + 2)) * hf + (2 * (r + (t + 2)) ^ 2 * μ) * hnμ
  have hlhs : (2 * n - f * (f + 3)) * (μ * (r + (t + 2))) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hk' : k = μ + r * (t + 2) := by linarith
  subst hk'
  obtain ⟨s, rfl⟩ : ∃ s, μ = (t + 2) * s := ⟨μ / (t + 2), by field_simp⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ s = (t + 2) ^ 2 * (2 * t + 1) + a := by
    refine ⟨s - (t + 2) ^ 2 * (2 * t + 1), ?_, by ring⟩
    have e : (t + 2) * (s - (t + 2) ^ 2 * (2 * t + 1)) =
        (t + 2) * s - (t + 2) ^ 3 * (2 * (t + 2) - 3) := by ring
    have : 0 < (t + 2) * (s - (t + 2) ^ 2 * (2 * t + 1)) := by rw [e]; linarith
    exact pos_of_mul_pos_right this (by linarith)
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ r = (t + 2) ^ 2 * (2 * t + 1) + a + b := by
    refine ⟨r - ((t + 2) ^ 2 * (2 * t + 1) + a), ?_, by ring⟩
    have e : (t + 2) * (r - ((t + 2) ^ 2 * (2 * t + 1) + a)) =
        (t + 2) * r - (t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) := by ring
    have : 0 < (t + 2) * (r - ((t + 2) ^ 2 * (2 * t + 1) + a)) := by rw [e]; linarith
    exact pos_of_mul_pos_right this (by linarith)
  have hP := case_four_poly ht ha hb
  have hkM : 0 < (t + 2) * ((t + 2) ^ 2 * (2 * t + 1) + a) +
      ((t + 2) ^ 2 * (2 * t + 1) + a + b) * (t + 2) + (t + 2) := by positivity
  have := mul_pos hkM hP
  linarith

/-- The real-arithmetic core of Theorem 3.1. -/
theorem mu_le_of_ineqs {M r μ n f k mub : ℝ} (hM : 2 ≤ M) (hr : 0 < r) (hμ : 0 < μ)
    (hk : k - μ = r * M)
    (hK : μ * (r + 2 * M - M ^ 2) ≤ r * (M - 1) * (r + M ^ 2))
    (hf : f * (μ * (r + M)) = k * (M - 1) * (k + M)) (hA : 2 * n ≤ f * (f + 3))
    (hnμ : n * μ = (k - r) * (k + M))
    (hmub : μ * mub = M * (M - 1) * r * (r + 1)) (hmub1 : 1 ≤ mub) (hmub2 : r - M + 2 ≤ mub) :
    μ ≤ M ^ 3 * (2 * M - 3) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ M = t + 2 := ⟨M - 2, by linarith, by ring⟩
  rcases le_or_gt r (t + 1) with h1 | h1
  · exact case_one ht hr hμ h1 hmub hmub1
  rcases le_or_gt r ((t + 2) ^ 2 - 2) with h2 | h2
  · exact case_two ht hμ h1 h2 hmub hmub2
  rcases le_or_gt r ((t + 2) ^ 2 * (2 * (t + 2) - 3)) with h3 | h3
  · exact case_three ht h2 h3 hK
  by_contra hcon
  push Not at hcon
  exact case_four ht hr h3 hk hK hf hA hnμ hcon

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- Two non-adjacent vertices have `n - 2k + μ - 2 ≥ 0` common non-neighbours. -/
theorem two_mul_add_two_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) : 2 * k + 2 ≤ n + μ := by
  obtain ⟨x, y, hxy, hadj⟩ := SimpleGraph.IsSRGWith.exists_ne_not_adj_of_ne_top hG
  have hU := h.card_neighborFinset_union_of_not_adj hxy hadj
  have hμk := h.mu_le hG
  have hadj' : ¬G.Adj y x := fun h' => hadj h'.symm
  have hx : x ∉ G.neighborFinset x ∪ G.neighborFinset y := by
    simp [SimpleGraph.mem_neighborFinset, hadj']
  have hy : y ∉ insert x (G.neighborFinset x ∪ G.neighborFinset y) := by
    simp [SimpleGraph.mem_neighborFinset, hadj, Ne.symm hxy]
  have := Finset.card_le_univ (insert y (insert x (G.neighborFinset x ∪ G.neighborFinset y)))
  rw [Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem hx, hU, h.card] at this
  omega

/-- **Neumaier's bound** (Neumaier 1979, Theorem 3.1): a strongly regular graph with
`0 < μ < k` and smallest eigenvalue `-m`, `m ≥ 2` an integer, has `μ ≤ m³ (2m - 3)`. -/
theorem mu_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμk : μ < k) {m : ℕ}
    (hm : 2 ≤ m) (hs : srgEigS k ℓ μ = -(m : ℝ)) : μ ≤ m ^ 3 * (2 * m - 3) := by
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < m := by linarith
  have hK := krein h hG hμ hμk hm1 hs
  obtain ⟨f, hf, hA⟩ := absolute_bound h hG hμ hμk hm1 hs
  obtain ⟨hr0, hrm, hk⟩ := params_of_srgEigS hμk.le hs
  have hnμ := h.card_mul_mu hG hμ hrm hk
  have hlam := two_mul_add_two_le h hG
  set r := srgEigR k ℓ μ
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hkμ : (μ : ℝ) < k := by exact_mod_cast hμk
  have hr : 0 < r := by nlinarith
  -- `μ̄ = n - 2k + λ` is a positive integer with `μ μ̄ = m (m - 1) r (r + 1)`
  have hmub : (μ : ℝ) * ((n : ℝ) - 2 * k + ℓ) = m * (m - 1) * r * (r + 1) := by
    linear_combination hnμ - (μ : ℝ) * hrm + ((k : ℝ) + m * r + m - μ - r) * hk
  have hmub1 : (1 : ℝ) ≤ (n : ℝ) - 2 * k + ℓ := by
    have hpos : 0 < (n : ℝ) - 2 * k + ℓ := by
      have h1 : 0 < (m : ℝ) * (m - 1) * r * (r + 1) := by
        have : (0 : ℝ) < m - 1 := by linarith
        positivity
      rw [← hmub] at h1
      exact pos_of_mul_pos_right h1 hμR.le
    have hz : (0 : ℤ) < (n : ℤ) - 2 * k + ℓ := by exact_mod_cast hpos
    have hz1 : (1 : ℤ) ≤ (n : ℤ) - 2 * k + ℓ := hz
    exact_mod_cast hz1
  -- `μ̄ ≥ r - m + 2`, since `λ̄ = μ̄ - (r - m + 2) ≥ 0`
  have hmub2 : r - m + 2 ≤ (n : ℝ) - 2 * k + ℓ := by
    have : (2 * k + 2 : ℝ) ≤ n + μ := by exact_mod_cast hlam
    linarith
  have key := mu_le_of_ineqs hM2 hr hμR hk hK hf hA hnμ hmub hmub1 hmub2
  have e : ((m ^ 3 * (2 * m - 3) : ℕ) : ℝ) = (m : ℝ) ^ 3 * (2 * m - 3) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 3 ≤ 2 * m)]
    push_cast
    ring
  have : (μ : ℝ) ≤ ((m ^ 3 * (2 * m - 3) : ℕ) : ℝ) := by rw [e]; exact key
  exact_mod_cast this

end Neumaier
