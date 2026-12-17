/-
# Lemma 8.6: scheduling sizes

In logarithmic form: a *move* is `β + φ - iℓ` with `φ ∈ [0, 1]` and `i ∈ {0, …, I}`. Starting from
`x₀` in the window `[a, a + ℓ]`, a sequence of `N ≤ ℓ + 1 + r₀` moves (`N ≥ r₀`) that all use the
same `φ` stays in the window and ends exactly at a prescribed `y ∈ [a, a + ℓ]`.

This is the case of Lemma 8.6 used by the growth recursion, where the starting scale `n/d` already
lies in the window `[Mu, Mn/d]`. Each move reduces `x + β + φ` into a half-open window of length
`ℓ` containing `y`; since `N ≥ ℓ`, the total `N(β + φ)` can be adjusted to any residue modulo `ℓ`.
-/
import Mathlib

open Finset

namespace WLUpper

/-- The schedule recursion `x_{r+1} = x_r + β + φ - red(x_r + β + φ) ℓ`. -/
noncomputable def schedSeq (x₀ β φ ℓ : ℝ) (red : ℝ → ℕ) : ℕ → ℝ
  | 0 => x₀
  | r + 1 => schedSeq x₀ β φ ℓ red r + β + φ - red (schedSeq x₀ β φ ℓ red r + β + φ) * ℓ

/-- The number of intersections used by a move. -/
noncomputable def schedRed (a ℓ y : ℝ) (z : ℝ) : ℕ :=
  if y < a + ℓ then ⌊(z - a) / ℓ⌋₊ else ⌈(z - a) / ℓ⌉₊ - 1

/-- The reduction of `z` into the window: `red z ≤ I`, and `z - red z · ℓ` lies in `[a, a + ℓ)`
(if `y < a + ℓ`) or in `(a, a + ℓ]` (if `y = a + ℓ`). -/
theorem schedRed_spec {a ℓ y β : ℝ} {I : ℕ} (hβ : 0 < β) (hℓ : 0 < ℓ) (hI : β + 1 < I * ℓ)
    {z : ℝ} (hz1 : a + β ≤ z) (hz2 : z ≤ a + ℓ + β + 1) :
    schedRed a ℓ y z ≤ I ∧
      (y < a + ℓ → a ≤ z - schedRed a ℓ y z * ℓ ∧ z - schedRed a ℓ y z * ℓ < a + ℓ) ∧
      (¬ y < a + ℓ → a < z - schedRed a ℓ y z * ℓ ∧ z - schedRed a ℓ y z * ℓ ≤ a + ℓ) := by
  have hw0 : 0 < (z - a) / ℓ := div_pos (by linarith) hℓ
  have hwI : (z - a) / ℓ < I + 1 := by
    rw [div_lt_iff₀ hℓ]
    nlinarith
  by_cases hy : y < a + ℓ
  · simp only [schedRed, ite_eq_left hy]
    have h1 := Nat.floor_le hw0.le
    have h2 := Nat.lt_floor_add_one ((z - a) / ℓ)
    refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun h => absurd hy h⟩
    · have : (⌊(z - a) / ℓ⌋₊ : ℝ) < I + 1 := lt_of_le_of_lt h1 hwI
      have : ⌊(z - a) / ℓ⌋₊ < I + 1 := by exact_mod_cast this
      omega
    · rw [le_div_iff₀ hℓ] at h1; linarith
    · rw [div_lt_iff₀ hℓ] at h2
      have : ((⌊(z - a) / ℓ⌋₊ : ℝ) + 1) * ℓ = ⌊(z - a) / ℓ⌋₊ * ℓ + ℓ := by ring
      linarith
  · simp only [schedRed, ite_eq_right hy]
    have hc1 : 1 ≤ ⌈(z - a) / ℓ⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact hw0)
    have hcast : ((⌈(z - a) / ℓ⌉₊ - 1 : ℕ) : ℝ) = (⌈(z - a) / ℓ⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have h1 := Nat.le_ceil ((z - a) / ℓ)
    have h2 := Nat.ceil_lt_add_one hw0.le
    refine ⟨?_, fun h => absurd h hy, fun _ => ⟨?_, ?_⟩⟩
    · have : (⌈(z - a) / ℓ⌉₊ : ℝ) < I + 2 := by linarith
      have : ⌈(z - a) / ℓ⌉₊ < I + 2 := by exact_mod_cast this
      omega
    · rw [hcast]
      have h3 : (z - a) / ℓ * ℓ = z - a := div_mul_cancel₀ _ hℓ.ne'
      have h4 : ((⌈(z - a) / ℓ⌉₊ : ℝ) - 1) * ℓ < z - a := by
        have := mul_lt_mul_of_pos_right (show (⌈(z - a) / ℓ⌉₊ : ℝ) - 1 < (z - a) / ℓ by linarith) hℓ
        linarith
      linarith
    · rw [hcast]
      have h4 : z - a ≤ (⌈(z - a) / ℓ⌉₊ : ℝ) * ℓ := by
        have := mul_le_mul_of_nonneg_right h1 hℓ.le
        rwa [div_mul_cancel₀ _ hℓ.ne'] at this
      have : ((⌈(z - a) / ℓ⌉₊ : ℝ) - 1) * ℓ = ⌈(z - a) / ℓ⌉₊ * ℓ - ℓ := by ring
      linarith

/-- **Lemma 8.6** (scheduling sizes), for a start inside the window. -/
theorem schedule {β ℓ a x₀ y : ℝ} {I : ℕ} (r₀ : ℕ) (hβ : 0 < β) (hℓ : 0 < ℓ)
    (hI : β + 1 < I * ℓ) (hx₀ : a ≤ x₀) (hx₀' : x₀ ≤ a + ℓ) (hy : a ≤ y) (hy' : y ≤ a + ℓ) :
    ∃ (N : ℕ) (φ : ℝ) (i : ℕ → ℕ) (x : ℕ → ℝ), r₀ ≤ N ∧ 1 ≤ N ∧ (N : ℝ) ≤ ℓ + 1 + r₀ ∧
      0 ≤ φ ∧ φ ≤ 1 ∧ x 0 = x₀ ∧ x N = y ∧ (∀ r, i r ≤ I) ∧
      (∀ r, x (r + 1) = x r + β + φ - i r * ℓ) ∧ ∀ r, a ≤ x r ∧ x r ≤ a + ℓ := by
  set N : ℕ := max ⌈ℓ⌉₊ (max r₀ 1) with hN
  have hN1 : 1 ≤ N := le_max_of_le_right (le_max_right _ _)
  have hNr : r₀ ≤ N := le_max_of_le_right (le_max_left _ _)
  have hNℓ : ℓ ≤ N := (Nat.le_ceil ℓ).trans (by exact_mod_cast le_max_left _ _)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNub : (N : ℝ) ≤ ℓ + 1 + r₀ := by
    have h1 := Nat.ceil_lt_add_one hℓ.le
    have h2 : (N : ℝ) = max (⌈ℓ⌉₊ : ℝ) (max (r₀ : ℝ) 1) := by
      rw [hN]; push_cast; rfl
    rw [h2]
    refine max_le (by linarith) (max_le (by linarith) (by linarith [(Nat.cast_nonneg r₀ : (0:ℝ) ≤ r₀)]))
  -- the residue class
  set K : ℤ := ⌈(x₀ + N * β - y) / ℓ⌉ with hK
  have hK1 : x₀ + N * β ≤ y + K * ℓ := by
    have := Int.le_ceil ((x₀ + N * β - y) / ℓ)
    rw [div_le_iff₀ hℓ] at this
    linarith
  have hK2 : y + K * ℓ < x₀ + N * β + ℓ := by
    have := Int.ceil_lt_add_one ((x₀ + N * β - y) / ℓ)
    rw [← hK] at this
    have h3 : (K : ℝ) * ℓ < ((x₀ + N * β - y) / ℓ + 1) * ℓ := mul_lt_mul_of_pos_right this hℓ
    have h4 : ((x₀ + N * β - y) / ℓ + 1) * ℓ = x₀ + N * β - y + ℓ := by
      field_simp
    linarith
  set φ : ℝ := (y + K * ℓ - x₀ - N * β) / N with hφ
  have hφ0 : 0 ≤ φ := div_nonneg (by linarith) hNR.le
  have hφ1 : φ ≤ 1 := by
    rw [div_le_one hNR]; linarith
  have hφN : x₀ + N * (β + φ) = y + K * ℓ := by
    rw [hφ]; field_simp; ring
  set red := schedRed a ℓ y with hred
  set x := schedSeq x₀ β φ ℓ red with hx
  set i : ℕ → ℕ := fun r => red (x r + β + φ) with hi
  have hrec : ∀ r, x (r + 1) = x r + β + φ - i r * ℓ := fun r => rfl
  -- all terms lie in the window, and in the half-open window from step one on
  have hwin : ∀ r, (a ≤ x r ∧ x r ≤ a + ℓ) ∧ (1 ≤ r →
      (y < a + ℓ → a ≤ x r ∧ x r < a + ℓ) ∧ (¬ y < a + ℓ → a < x r ∧ x r ≤ a + ℓ)) ∧
      i r ≤ I := by
    intro r
    induction r with
    | zero =>
      have hs := schedRed_spec (a := a) (y := y) (z := x₀ + β + φ) hβ hℓ hI (by linarith) (by linarith)
      exact ⟨⟨hx₀, hx₀'⟩, fun h => absurd h (by norm_num), hs.1⟩
    | succ r ih =>
      obtain ⟨⟨h1, h2⟩, -, -⟩ := ih
      have hs := schedRed_spec (a := a) (y := y) (z := x r + β + φ) hβ hℓ hI (by linarith) (by linarith)
      have hxr : x (r + 1) = x r + β + φ - red (x r + β + φ) * ℓ := rfl
      have hwin1 : a ≤ x (r + 1) ∧ x (r + 1) ≤ a + ℓ := by
        rw [hxr]
        by_cases hy2 : y < a + ℓ
        · obtain ⟨h3, h4⟩ := hs.2.1 hy2; exact ⟨h3, h4.le⟩
        · obtain ⟨h3, h4⟩ := hs.2.2 hy2; exact ⟨h3.le, h4⟩
      refine ⟨hwin1, fun _ => ⟨fun hy2 => by rw [hxr]; exact hs.2.1 hy2,
        fun hy2 => by rw [hxr]; exact hs.2.2 hy2⟩, ?_⟩
      have hs' := schedRed_spec (a := a) (y := y) (z := x (r + 1) + β + φ) hβ hℓ hI (by linarith [hwin1.1])
        (by linarith [hwin1.2])
      exact hs'.1
  -- the congruence `x r = x₀ + r(β + φ) - (∑ i) ℓ`
  have hcong : ∀ r, x r = x₀ + r * (β + φ) - (∑ q ∈ range r, (i q : ℝ)) * ℓ := by
    intro r
    induction r with
    | zero => simp [x, schedSeq]
    | succ r ih =>
      rw [hrec, ih, sum_range_succ]; push_cast; ring
  -- `x N = y`
  have hxN : x N = y := by
    have h1 : x N - y = (((K - ∑ q ∈ range N, (i q : ℤ) : ℤ)) : ℝ) * ℓ := by
      rw [hcong N]; push_cast; linarith
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = K - ∑ q ∈ range N, (i q : ℤ) := ⟨_, rfl⟩
    rw [← hk] at h1
    have hwN := (hwin N).2.1 hN1
    have hlt : |x N - y| < ℓ := by
      rw [abs_lt]
      by_cases hy2 : y < a + ℓ
      · obtain ⟨h3, h4⟩ := hwN.1 hy2; constructor <;> linarith
      · obtain ⟨h3, h4⟩ := hwN.2 hy2
        push Not at hy2
        constructor <;> linarith
    rw [h1, abs_mul, abs_of_pos hℓ] at hlt
    have hk0 : |(k : ℝ)| < 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hℓ.le
      linarith
    have : k = 0 := by
      rw [← Int.cast_abs] at hk0
      have : |k| < 1 := by exact_mod_cast hk0
      rw [abs_lt] at this
      omega
    rw [this, Int.cast_zero, zero_mul] at h1
    linarith
  exact ⟨N, φ, i, x, hNr, hN1, hNub, hφ0, hφ1, rfl, hxN, fun r => (hwin r).2.2, hrec,
    fun r => (hwin r).1⟩

end WLUpper
