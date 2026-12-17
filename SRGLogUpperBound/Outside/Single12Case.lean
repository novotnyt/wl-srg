import SRGLogUpperBound.Outside.Single12Num

open Finset Function

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R : ℝ}

theorem sgGood_single {mm : ℝ} (hmm : 0 ≤ mm) (v : V) : sgGood G 1 mm {v} := by
  refine ⟨by simp, by simp, ?_⟩
  have : eST G {v} {v} = 0 := by
    unfold eST
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p hp
    simp only [mem_product, mem_singleton] at hp
    rw [hp.1, hp.2]
    exact G.irrefl
  rw [this]
  simp only [Nat.cast_zero, mul_one]
  exact hmm

theorem singD_inv [Nonempty V] {hmax : ℕ} {mm : ℝ} (hmm : 0 ≤ mm) (x : ℝ) :
    (singD V).AllSupp (sgInv G hmax mm (fun i => x ^ i) 1 0) := by
  unfold singD
  refine FDist.allSupp_map fun v _ => ⟨Or.inr ?_, vis_singleton
    (mem_singleton_self v), by simp⟩
  simp only [pow_zero]
  exact sgGood_single hmm v

theorem prob_singD_ne [Nonempty V] : (singD V).prob (fun st => st.1.Nonempty) = 1 := by
  classical
  unfold singD
  rw [FDist.prob_map]
  have : (FDist.uniform V).prob (fun v => (({v} : Finset V), ({v} : Finset V)).1.Nonempty) =
      (FDist.uniform V).prob (fun _ => True) :=
    FDist.prob_congr _ fun v => by simp
  rw [this, FDist.prob_true]

/-- The first index `N` with `x^N ≥ R`. -/
theorem sg_scaleN {x R : ℝ} (hx : 1 < x) (hR : 1 ≤ R) :
    ∃ N : ℕ, R ≤ x ^ N ∧ x ^ N ≤ x * R ∧ ∀ i < N, x ^ i < R := by
  classical
  have hex : ∃ N : ℕ, R ≤ x ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hx
    exact ⟨N, hN.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 : x ^ j < R := not_le.1 (Nat.find_min hex (by omega))
    rw [hj, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left h1.le (by linarith)

/-! ### The first phase -/

open Classical in
theorem sg_phase1 [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R 8)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁m : c₁ ≤ sgC1)
    (hκ : (d : ℝ) ^ 2 / n ≤ c₁ * m) (hm : 81 * KP 8 ≤ m) (hm2 : 64 * sgF * KN 8 ≤ m)
    {N : ℕ} (hN : (sgF * ((d : ℝ) ^ 2 / n)) ^ N ≤ sgF * ((d : ℝ) ^ 2 / n) * R) :
    (∀ i ≤ N, (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ i / n ≤ 8 * sgF * c₁) ∧
    (1 / 2) ^ N ≤ (sgChain G n d sgH m (fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) N).prob
      fun st => st.1.Nonempty := by
  obtain ⟨hm1, -, hRd, -, hdn', -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hκ0 := hP.kappa_lo
  have hf := sgF_ge
  have hfκ : 1 ≤ sgF * ((d : ℝ) ^ 2 / n) := by nlinarith
  have hc8 : 8 * sgF * c₁ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hc₁m (by linarith)) sgC1_mul
  have hdsc : ∀ i ≤ N, (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ i / n ≤ 8 * sgF * c₁ := by
    intro i hi
    have h1 : (sgF * ((d : ℝ) ^ 2 / n)) ^ i ≤ (sgF * ((d : ℝ) ^ 2 / n)) ^ N :=
      pow_le_pow_right₀ hfκ hi
    have h2 : (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n) * R) / n ≤ 8 * sgF * c₁ := by
      have e : (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n) * R) / n =
          sgF * ((d : ℝ) ^ 2 / n) * (R * d / n) := by ring
      rw [e]
      have a1 : sgF * ((d : ℝ) ^ 2 / n) * (R * d / n) ≤ sgF * ((d : ℝ) ^ 2 / n) * (8 / m) :=
        mul_le_mul_of_nonneg_left hRd (by positivity)
      have a2 : sgF * ((d : ℝ) ^ 2 / n) * (8 / m) ≤ sgF * (c₁ * m) * (8 / m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by linarith)) (by positivity)
      have a3 : sgF * (c₁ * m) * (8 / m) = 8 * sgF * c₁ := by field_simp
      linarith
    calc (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ i / n ≤
        (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n) * R) / n := by
          gcongr; exact h1.trans hN
      _ ≤ _ := h2
  refine ⟨hdsc, ?_⟩
  have hNd : 8 * sgF * KN 8 * d ≤ n := by
    have a1 : (d : ℝ) ≤ 8 * n / m := by
      rw [div_le_div_iff₀ hnR hm0] at hdn'
      rw [le_div_iff₀ hm0]; linarith
    have hKN : 0 < KN 8 := by rw [KN8_eq]; norm_num
    calc 8 * sgF * KN 8 * d ≤ 8 * sgF * KN 8 * (8 * n / m) :=
          mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = 64 * sgF * KN 8 * n / m := by ring
      _ ≤ n := by
          rw [div_le_iff₀ hm0]
          nlinarith [mul_le_mul_of_nonneg_right hm2 hnR.le]
  have hs := sg_survive h hP hn hd hdn (hmax := sgH)
    (sc := fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) hf hc₁ hNd sgH_ge hκ
    (sg_fail_ok hc₁ hc₁m hm) (singD V) 1 (singD_inv (G := G) (by linarith) _) N
    (fun i _ => by ring) (fun i _ => one_le_pow₀ hfκ)
    (fun i hi => (hdsc i hi).trans hc8)
  rwa [prob_singD_ne, mul_one] at hs

