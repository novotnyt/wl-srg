/-
# Iterated individualisation

Most arguments of the paper individualise vertices one at a time and track a potential that
changes by a constant factor per step. This file turns such a step into a bound on the number
of individualised vertices.

* `exists_decay`: if a positive potential `Φ < 2^e` can always be multiplied by `1 - c` by
  individualising one vertex, then `e / c + 1` vertices bring it to `0` (Lemma 3.2 and the
  potential `Φ` of Section 5).
* `exists_growth`: if a potential `0 < Φ < 2^e` can always be multiplied by `1 + c` unless a
  target property `P` holds (or is reached in one step), then `2e / c + 1` vertices reach `P`
  (Lemma 5.2).
-/
import Mathlib

open Finset

namespace WLUpper

theorem one_sub_pow_le_exp {c : ℝ} (hc1 : c ≤ 1) (j : ℕ) :
    (1 - c) ^ j ≤ Real.exp (-(c * j)) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by have := Real.add_one_le_exp (-c); linarith
  calc (1 - c) ^ j ≤ Real.exp (-c) ^ j := pow_le_pow_left₀ (by linarith) h1 j
    _ = Real.exp (-(c * j)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem two_pow_le_exp (e : ℕ) : (2 : ℝ) ^ e ≤ Real.exp e := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc (2 : ℝ) ^ e ≤ Real.exp 1 ^ e := pow_le_pow_left₀ (by norm_num) h e
    _ = Real.exp e := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_le_one_add_pow {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℕ) :
    Real.exp (c / 2 * j) ≤ (1 + c) ^ j := by
  have hlog : c / 2 ≤ Real.log (1 + c) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + c)
    have : c / 2 ≤ 1 - (1 + c)⁻¹ := by
      rw [show 1 - (1 + c)⁻¹ = c / (1 + c) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < 1 + c) j), Real.log_pow]
  exact Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

variable {α : Type*} [DecidableEq α]

theorem card_insert_sdiff_le (S₀ S : Finset α) (z : α) :
    #(insert z S \ S₀) ≤ #(S \ S₀) + 1 :=
  (card_le_card (by intro x; simp only [mem_sdiff, mem_insert]; tauto)).trans
    (card_insert_le z (S \ S₀))

/-- **Decreasing potential.** -/
theorem exists_decay {Φ : Finset α → ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {S₀ : Finset α}
    {e : ℕ} (hM : Φ S₀ < 2 ^ e)
    (hstep : ∀ S, S₀ ⊆ S → 0 < Φ S → ∃ z, (Φ (insert z S) : ℝ) ≤ (1 - c) * Φ S) :
    ∃ S, S₀ ⊆ S ∧ (#(S \ S₀) : ℝ) ≤ e / c + 1 ∧ Φ S = 0 := by
  have key : ∀ j : ℕ, ∃ S, S₀ ⊆ S ∧ #(S \ S₀) ≤ j ∧
      (Φ S = 0 ∨ (Φ S : ℝ) ≤ (1 - c) ^ j * Φ S₀) := by
    intro j
    induction j with
    | zero => exact ⟨S₀, subset_refl _, by simp, Or.inr (by simp)⟩
    | succ j ih =>
      obtain ⟨S, hS, hcard, hΦ⟩ := ih
      by_cases h0 : Φ S = 0
      · exact ⟨S, hS, by omega, Or.inl h0⟩
      obtain ⟨z, hz⟩ := hstep S hS (Nat.pos_of_ne_zero h0)
      refine ⟨insert z S, hS.trans (subset_insert _ _),
        (card_insert_sdiff_le S₀ S z).trans (by omega), Or.inr ?_⟩
      rcases hΦ with h | h
      · exact absurd h h0
      · calc (Φ (insert z S) : ℝ) ≤ (1 - c) * Φ S := hz
          _ ≤ (1 - c) * ((1 - c) ^ j * Φ S₀) := mul_le_mul_of_nonneg_left h (by linarith)
          _ = (1 - c) ^ (j + 1) * Φ S₀ := by ring
  obtain ⟨S, hS, hcard, hΦ⟩ := key ⌈(e : ℝ) / c⌉₊
  refine ⟨S, hS, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ (e : ℝ) / c by positivity)
    have h2 : (#(S \ S₀) : ℝ) ≤ ⌈(e : ℝ) / c⌉₊ := by exact_mod_cast hcard
    linarith
  · rcases hΦ with h | h
    · exact h
    by_contra hne
    have h1 : (1 : ℝ) ≤ Φ S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    have hJ : (e : ℝ) ≤ c * ⌈(e : ℝ) / c⌉₊ := by
      have := Nat.le_ceil ((e : ℝ) / c)
      rw [div_le_iff₀ hc] at this
      linarith
    have h2 := one_sub_pow_le_exp hc1 ⌈(e : ℝ) / c⌉₊
    have h3 : Real.exp (-(c * ⌈(e : ℝ) / c⌉₊)) ≤ Real.exp (-e) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(e : ℝ)) * Real.exp e = 1 := by rw [← Real.exp_add]; simp
    have h5 := two_pow_le_exp e
    have hΦ0 : (Φ S₀ : ℝ) < 2 ^ e := by exact_mod_cast hM
    have hpos : 0 < Real.exp (-(e : ℝ)) := Real.exp_pos _
    have hΦ0' : (0 : ℝ) ≤ Φ S₀ := Nat.cast_nonneg _
    have h6 : (1 - c) ^ ⌈(e : ℝ) / c⌉₊ * (Φ S₀ : ℝ) ≤ Real.exp (-(e : ℝ)) * Φ S₀ :=
      mul_le_mul_of_nonneg_right (h2.trans h3) hΦ0'
    have h7 : Real.exp (-(e : ℝ)) * Φ S₀ < Real.exp (-(e : ℝ)) * Real.exp e :=
      mul_lt_mul_of_pos_left (hΦ0.trans_le h5) hpos
    linarith

/-- **Increasing potential.** -/
theorem exists_growth {Φ : Finset α → ℕ} {P : Finset α → Prop} {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) {S₀ : Finset α} {e : ℕ} (hbound : ∀ S, S₀ ⊆ S → Φ S < 2 ^ e)
    (hpos : 0 < Φ S₀)
    (hstep : ∀ S, S₀ ⊆ S → ¬ P S → ∃ z, P (insert z S) ∨ (1 + c) * (Φ S : ℝ) ≤ Φ (insert z S)) :
    ∃ S, S₀ ⊆ S ∧ (#(S \ S₀) : ℝ) ≤ 2 * e / c + 1 ∧ P S := by
  have key : ∀ j : ℕ, ∃ S, S₀ ⊆ S ∧ #(S \ S₀) ≤ j ∧ (P S ∨ (1 + c) ^ j ≤ (Φ S : ℝ)) := by
    intro j
    induction j with
    | zero => exact ⟨S₀, subset_refl _, by simp, Or.inr (by simp; exact_mod_cast hpos)⟩
    | succ j ih =>
      obtain ⟨S, hS, hcard, hΦ⟩ := ih
      by_cases hP : P S
      · exact ⟨S, hS, by omega, Or.inl hP⟩
      obtain ⟨z, hz⟩ := hstep S hS hP
      refine ⟨insert z S, hS.trans (subset_insert _ _),
        (card_insert_sdiff_le S₀ S z).trans (by omega), ?_⟩
      rcases hz with hz | hz
      · exact Or.inl hz
      rcases hΦ with h | h
      · exact absurd h hP
      · refine Or.inr ?_
        calc (1 + c) ^ (j + 1) = (1 + c) * (1 + c) ^ j := by ring
          _ ≤ (1 + c) * Φ S := mul_le_mul_of_nonneg_left h (by linarith)
          _ ≤ _ := hz
  obtain ⟨S, hS, hcard, hΦ⟩ := key ⌈2 * (e : ℝ) / c⌉₊
  refine ⟨S, hS, ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * (e : ℝ) / c by positivity)
    have h2 : (#(S \ S₀) : ℝ) ≤ ⌈2 * (e : ℝ) / c⌉₊ := by exact_mod_cast hcard
    linarith
  · rcases hΦ with h | h
    · exact h
    exfalso
    have hJ : 2 * (e : ℝ) ≤ c * ⌈2 * (e : ℝ) / c⌉₊ := by
      have := Nat.le_ceil (2 * (e : ℝ) / c)
      rw [div_le_iff₀ hc] at this
      linarith
    have h1 := exp_le_one_add_pow hc hc1 ⌈2 * (e : ℝ) / c⌉₊
    have h2 : Real.exp e ≤ Real.exp (c / 2 * ⌈2 * (e : ℝ) / c⌉₊) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 := two_pow_le_exp e
    have h4 : (Φ S : ℝ) < 2 ^ e := by exact_mod_cast hbound S hS
    linarith

end WLUpper
