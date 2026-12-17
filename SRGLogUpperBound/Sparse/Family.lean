/-
# Lemma 7.2: choosing the outcomes and the typical vertices

* `exists_good_tuple` — *choosing the outcomes*: if for every pair `x ≠ y` an outcome fails to be
  good with probability at most `p`, and `n² pʲ < 1`, then some `j` outcomes contain a good one
  for every pair (the expected number of pairs for which all `j` independent samples fail is
  less than `1`).
* `card_bad1_le`, `card_bad2_le` — *typical vertices*: for an admissible outcome `T`, few vertices
  `x` have `|N(x) ∩ T|` outside `[E/2, 2E]` (Chebyshev, using Lemma 2.5(c)) or
  `R e(S_x, S_x) > B t²` (Markov).
-/
import SRGLogUpperBound.Sparse.Admissible

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Choosing the outcomes -/

/-- **Choosing the outcomes.** -/
theorem exists_good_tuple (D : Distr V) (j : ℕ) (Gd : V → V → Finset V → Prop)
    [∀ x y, DecidablePred (Gd x y)] {p : ℝ}
    (hp : ∀ x y, x ≠ y → D.pr (fun T => ¬ Gd x y T) ≤ p) (hp0 : 0 ≤ p)
    (hsmall : (Fintype.card V : ℝ) ^ 2 * p ^ j < 1) :
    ∃ Ts : Fin j → Finset V, (∀ i, 0 < D.w (Ts i)) ∧ ∀ x y, x ≠ y → ∃ i, Gd x y (Ts i) := by
  classical
  set Wt : (Fin j → Finset V) → ℝ := fun Ts => ∏ i, D.w (Ts i)
  have hWt0 : ∀ Ts, 0 ≤ Wt Ts := fun Ts => prod_nonneg fun i _ => D.nonneg _
  have hWt1 : ∑ Ts, Wt Ts = 1 := by
    simp only [Wt]
    rw [← Fintype.prod_sum (fun _ : Fin j => D.w), D.sum_one, prod_const_one]
  set bad : (Fin j → Finset V) → Finset (V × V) := fun Ts =>
    (univ : Finset V).offDiag.filter fun q => ∀ i, ¬ Gd q.1 q.2 (Ts i)
  -- the expected number of pairs for which all samples fail
  have hexp : ∑ Ts, Wt Ts * #(bad Ts) ≤ (Fintype.card V : ℝ) ^ 2 * p ^ j := by
    have e1 : ∀ Ts, Wt Ts * #(bad Ts) =
        ∑ q ∈ (univ : Finset V).offDiag, ∏ i, (if ¬ Gd q.1 q.2 (Ts i) then D.w (Ts i) else 0) := by
      intro Ts
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      by_cases hall : ∀ i, ¬ Gd q.1 q.2 (Ts i)
      · rw [ite_eq_left hall, Nat.cast_one, mul_one]
        exact prod_congr rfl fun i _ => by rw [ite_eq_left (hall i)]
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        rw [ite_eq_right (by push Not; exact ⟨i, hi⟩), Nat.cast_zero, mul_zero]
        exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_right (not_not.2 hi)])).symm
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ q ∈ (univ : Finset V).offDiag,
        ∑ Ts : Fin j → Finset V, ∏ i, (if ¬ Gd q.1 q.2 (Ts i) then D.w (Ts i) else 0) =
          (D.pr fun T => ¬ Gd q.1 q.2 T) ^ j := by
      intro q _
      rw [← Fintype.prod_sum (fun (_ : Fin j) T => if ¬ Gd q.1 q.2 T then D.w T else 0),
        prod_const, card_univ, Fintype.card_fin]
      rfl
    rw [sum_congr rfl e2]
    calc ∑ q ∈ (univ : Finset V).offDiag, (D.pr fun T => ¬ Gd q.1 q.2 T) ^ j
        ≤ ∑ _q ∈ (univ : Finset V).offDiag, p ^ j := by
          refine sum_le_sum fun q hq => ?_
          exact pow_le_pow_left₀ (D.pr_nonneg _) (hp q.1 q.2 (mem_offDiag.1 hq).2.2) j
      _ = #((univ : Finset V).offDiag) * p ^ j := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V : ℝ) ^ 2 * p ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 j)
          have : #((univ : Finset V).offDiag) ≤ Fintype.card V ^ 2 := by
            rw [offDiag_card, card_univ, sq]; omega
          exact_mod_cast this
  -- some tuple of outcomes has no bad pair
  by_contra hne
  push Not at hne
  have hge : ∀ Ts, Wt Ts ≤ Wt Ts * #(bad Ts) := by
    intro Ts
    by_cases hpos : ∀ i, 0 < D.w (Ts i)
    · obtain ⟨x, y, hxy, hgood⟩ := hne Ts hpos
      have : (x, y) ∈ bad Ts :=
        mem_filter.2 ⟨mem_offDiag.2 ⟨mem_univ _, mem_univ _, hxy⟩, hgood⟩
      have h1 : (1 : ℝ) ≤ #(bad Ts) := by exact_mod_cast card_pos.2 ⟨_, this⟩
      nlinarith [hWt0 Ts]
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have : Wt Ts = 0 := prod_eq_zero (mem_univ i) (le_antisymm hi (D.nonneg _))
      rw [this]; simp
  have := sum_le_sum fun Ts (_ : Ts ∈ univ) => hge Ts
  rw [hWt1] at this
  linarith

/-! ### Typical vertices -/

section Typical

variable {n d ℓ μ : ℕ} {m R C₀ δ C : ℝ}

/-- **Chebyshev.** For an admissible outcome `T`, at most `n (4C/t + 8/log n)` vertices `x`
have `|N(x) ∩ T|` outside `[E/2, 2E]`, where `E = d|T|/n` and `t = δn/d`. -/
theorem card_bad1_le (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (hC : 1 ≤ C) (hδ : 0 < δ) {T : Finset V}
    (hT : AdmSet G n d δ C R T) :
    (#(univ.filter fun x => (#(nbhd G x ∩ T) : ℝ) < (d : ℝ) * #T / n / 2 ∨
        2 * ((d : ℝ) * #T / n) < (#(nbhd G x ∩ T) : ℝ)) : ℝ) ≤
      n * (4 * C / (δ * n / d) + 8 / Real.log n) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hTpos : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 hT.ne
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = d * #T / n := ⟨_, rfl⟩
  rw [← hE]
  have hEpos : 0 < E := by rw [hE]; positivity
  set Bd := univ.filter fun x => (#(nbhd G x ∩ T) : ℝ) < E / 2 ∨ 2 * E < #(nbhd G x ∩ T)
    with hBd
  -- `∑_x (|S_x| - E)² ≤ d|T| + λ e(T,T)`
  have hsumN : ∑ x, #(nbhd G x ∩ T) = #T * d := by
    rw [sum_card_inter_comm (G := G) univ T]
    simp only [inter_univ, card_nbhd h, sum_const, smul_eq_mul]
  have hsum1 : ∑ x, (#(nbhd G x ∩ T) : ℝ) = n * E := by
    have : (∑ x, (#(nbhd G x ∩ T) : ℝ)) = ((#T * d : ℕ) : ℝ) := by exact_mod_cast hsumN
    rw [this, hE]; push_cast; field_simp
  have hsq := sum_sq_le h T
  have hsq' : ∑ x, ((#(nbhd G x ∩ T) : ℝ)) ^ 2 ≤ d * #T + μ * #T ^ 2 + ℓ * eST G T T := by
    have : ((∑ x, #(nbhd G x ∩ T) * #(nbhd G x ∩ T) : ℕ) : ℝ) ≤
        ((d * #T + μ * (#T * #T) + ℓ * eST G T T : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at this
    simpa [sq] using this
  have hmuT : (μ : ℝ) * #T ^ 2 ≤ n * E ^ 2 := by
    have hmu := hP.mu_hi
    rw [hE]
    calc (μ : ℝ) * #T ^ 2 ≤ (d : ℝ) ^ 2 / n * #T ^ 2 :=
          mul_le_mul_of_nonneg_right hmu (by positivity)
      _ = n * ((d : ℝ) * #T / n) ^ 2 := by field_simp
  have hvar : ∑ x, ((#(nbhd G x ∩ T) : ℝ) - E) ^ 2 ≤ d * #T + ℓ * eST G T T := by
    have : ∑ x, ((#(nbhd G x ∩ T) : ℝ) - E) ^ 2 =
        ∑ x, ((#(nbhd G x ∩ T) : ℝ)) ^ 2 - 2 * E * ∑ x, (#(nbhd G x ∩ T) : ℝ) +
          Fintype.card V * E ^ 2 := by
      have e : ∀ x, ((#(nbhd G x ∩ T) : ℝ) - E) ^ 2 =
          ((#(nbhd G x ∩ T) : ℝ)) ^ 2 - 2 * E * (#(nbhd G x ∩ T) : ℝ) + E ^ 2 := fun x => by
        ring
      simp_rw [e]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [this, hsum1, h.card]
    nlinarith
  -- vertices outside `[E/2, 2E]` contribute at least `E²/4`
  have hcheb : (#Bd : ℝ) * (E ^ 2 / 4) ≤ d * #T + ℓ * eST G T T := by
    calc (#Bd : ℝ) * (E ^ 2 / 4) = ∑ _x ∈ Bd, E ^ 2 / 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bd, ((#(nbhd G x ∩ T) : ℝ) - E) ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          rcases (mem_filter.1 hx).2 with h1 | h1 <;> nlinarith
      _ ≤ ∑ x, ((#(nbhd G x ∩ T) : ℝ) - E) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := hvar
  -- the two terms
  have ht : δ / C * ((n : ℝ) / d) ≤ E := by
    have := hT.size_lo
    rw [hE]
    calc δ / C * ((n : ℝ) / d) = d / n * (δ / C * ((n : ℝ) / d) ^ 2) := by field_simp
      _ ≤ d / n * #T := mul_le_mul_of_nonneg_left this (by positivity)
      _ = d * #T / n := by ring
  have hdT : (d : ℝ) * #T = n * E := by
    rw [hE, mul_div_assoc', mul_div_cancel_left₀ _ hnR.ne']
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = R * (eST G T T / (#T : ℝ) ^ 2) := ⟨_, rfl⟩
  have hℓe : (ℓ : ℝ) * eST G T T ≤ 2 * ν * (n * E ^ 2) := by
    have hl := hP.lam_le
    have he0 : (0 : ℝ) ≤ eST G T T := Nat.cast_nonneg _
    calc (ℓ : ℝ) * eST G T T ≤ 2 * R * ((d : ℝ) ^ 2 / n) * eST G T T :=
          mul_le_mul_of_nonneg_right hl he0
      _ = 2 * ν * (n * E ^ 2) := by
          have hT0 : (#T : ℝ) ≠ 0 := hTpos.ne'
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          rw [hν, hE, div_pow, mul_pow]
          field_simp
  have hX : (#Bd : ℝ) * E ^ 2 ≤ (4 * n / E + 8 * n * ν) * E ^ 2 := by
    have e : (4 * n / E + 8 * n * ν) * E ^ 2 = 4 * (n * E) + 8 * ν * (n * E ^ 2) := by
      field_simp
    rw [e]
    nlinarith [hcheb, hℓe, hdT]
  have hmain := le_of_mul_le_mul_right hX (by positivity)
  have h1 : 4 * (n : ℝ) / E ≤ n * (4 * C / (δ * n / d)) := by
    have key : (n : ℝ) * (4 * C / (δ * n / d)) = 4 * C * d / δ := by field_simp
    rw [key, div_le_div_iff₀ hEpos hδ]
    have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * C * d)
    have e : 4 * C * d * (δ / C * ((n : ℝ) / d)) = 4 * n * δ := by field_simp
    linarith
  have h2 : 8 * (n : ℝ) * ν ≤ n * (8 / Real.log n) := by
    have := hT.dens2
    rw [← hν] at this
    have : 8 * (n : ℝ) * ν ≤ 8 * n * (1 / Real.log n) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    calc 8 * (n : ℝ) * ν ≤ 8 * n * (1 / Real.log n) := this
      _ = n * (8 / Real.log n) := by ring
  calc (#Bd : ℝ) ≤ 4 * n / E + 8 * n * ν := hmain
    _ ≤ n * (4 * C / (δ * n / d)) + n * (8 / Real.log n) := add_le_add h1 h2
    _ = n * (4 * C / (δ * n / d) + 8 / Real.log n) := by ring

/-- **Markov.** For an admissible outcome `T`, at most `2C³n/B` vertices `x` have
`R e(S_x, S_x) > B t²`. -/
theorem card_bad2_le (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (hC : 1 ≤ C) (hδ : 0 < δ) {T : Finset V}
    (hT : AdmSet G n d δ C R T) {B : ℝ} (hB : 0 < B) :
    (#(univ.filter fun x => B * (δ * n / d) ^ 2 <
        R * eST G (nbhd G x ∩ T) (nbhd G x ∩ T)) : ℝ) ≤ 2 * C ^ 3 * n / B := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hTpos : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 hT.ne
  have hR0 : (0 : ℝ) ≤ R := by linarith [hP.R_ge]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ * n / d := ⟨_, rfl⟩
  rw [← ht]
  have htpos : 0 < t := by rw [ht]; positivity
  set Bd := univ.filter fun x => B * t ^ 2 < R * eST G (nbhd G x ∩ T) (nbhd G x ∩ T)
  have hsum : ∑ x, (eST G (nbhd G x ∩ T) (nbhd G x ∩ T) : ℝ) = ℓ * eST G T T := by
    exact_mod_cast sum_eST_nbhd h T
  have h1 : (#Bd : ℝ) * (B * t ^ 2) ≤ R * (ℓ * eST G T T) := by
    calc (#Bd : ℝ) * (B * t ^ 2) = ∑ _x ∈ Bd, B * t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bd, R * (eST G (nbhd G x ∩ T) (nbhd G x ∩ T) : ℝ) :=
          sum_le_sum fun x hx => (mem_filter.1 hx).2.le
      _ ≤ ∑ x, R * (eST G (nbhd G x ∩ T) (nbhd G x ∩ T) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = R * (ℓ * eST G T T) := by rw [← mul_sum, hsum]
  have h2 : R * (ℓ * eST G T T) ≤ 2 * C ^ 3 * n * t ^ 2 := by
    have hl := hP.lam_le
    have he0 : (0 : ℝ) ≤ eST G T T := Nat.cast_nonneg _
    have hd1 := hT.dens1
    have hsz := hT.size_hi
    calc R * (ℓ * eST G T T) ≤ R * (2 * R * ((d : ℝ) ^ 2 / n) * eST G T T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl he0) hR0
      _ = 2 * ((d : ℝ) ^ 2 / n) * (R ^ 2 * (eST G T T / (#T : ℝ) ^ 2)) * (#T : ℝ) ^ 2 := by
          field_simp
      _ ≤ 2 * ((d : ℝ) ^ 2 / n) * C * (#T : ℝ) ^ 2 := by gcongr
      _ ≤ 2 * ((d : ℝ) ^ 2 / n) * C * (C * δ * ((n : ℝ) / d) ^ 2) ^ 2 := by gcongr
      _ = 2 * C ^ 3 * n * t ^ 2 := by rw [ht]; field_simp
  have h3 : (#Bd : ℝ) * (B * t ^ 2) ≤ 2 * C ^ 3 * n / B * (B * t ^ 2) := by
    have e : 2 * C ^ 3 * n / B * (B * t ^ 2) = 2 * C ^ 3 * n * t ^ 2 := by field_simp
    rw [e]; linarith
  exact le_of_mul_le_mul_right h3 (by positivity)

end Typical

end WLUpper
