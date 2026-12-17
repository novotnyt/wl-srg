/-
# Parameters of strongly regular graphs (Section 2.2)

* counting neighbours and common neighbours (`card_nbhd`, `card_inter_of_adj`, ...);
* the parameter identity (2.1) and its consequence `μ + λ + 1 ≤ d` for `d ≤ (n-1)/2`;
* `n ≤ 1 + d + d²` (diameter two);
* Lemma 2.5(a): if `λ > μ` the eigenvalues are integers (`isSquare_of_mu_lt`); non-integral
  eigenvalues only occur for conference graphs (`conference_of_not_isSquare`);
* **Babai's distinguishing bound**: for a primitive SRG with `d ≤ (n-1)/2`,
  `d - μ ≥ d/3` (`le_three_mul_sub_mu`), and `d - λ ≥ d/9` if `λ ≤ 8μ`
  (`le_nine_mul_sub_lam`). It is the estimate behind the classical result of Babai used in
  Section 5 for `d ≥ 2⁻²⁰ n`.
-/
import SRG.Basic
import SRGLogUpperBound.Refinement

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-! ### Neighbours and common neighbours -/

omit [DecidableEq V] in
theorem card_nbhd (h : G.IsSRGWith n d ℓ μ) (v : V) : #(nbhd G v) = d := by
  rw [← h.regular v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

theorem card_nbhd_inter_nbhd (v w : V) :
    #(nbhd G v ∩ nbhd G w) = Fintype.card (G.commonNeighbors v w) := by
  rw [← Set.toFinset_card]
  congr 1
  ext u
  simp [SimpleGraph.mem_commonNeighbors]

theorem card_inter_of_adj (h : G.IsSRGWith n d ℓ μ) {v w : V} (hvw : G.Adj v w) :
    #(nbhd G v ∩ nbhd G w) = ℓ := by
  rw [card_nbhd_inter_nbhd, h.of_adj v w hvw]

theorem card_inter_of_not_adj (h : G.IsSRGWith n d ℓ μ) {v w : V} (hne : v ≠ w)
    (hvw : ¬ G.Adj v w) : #(nbhd G v ∩ nbhd G w) = μ := by
  rw [card_nbhd_inter_nbhd, h.of_not_adj hne hvw]

/-- Distinct vertices have at most `max λ μ` common neighbours. -/
theorem card_inter_le (h : G.IsSRGWith n d ℓ μ) {v w : V} (hne : v ≠ w) :
    #(nbhd G v ∩ nbhd G w) ≤ max ℓ μ := by
  by_cases hvw : G.Adj v w
  · rw [card_inter_of_adj h hvw]; exact le_max_left _ _
  · rw [card_inter_of_not_adj h hne hvw]; exact le_max_right _ _

/-- Double counting edges between two sets. -/
theorem sum_card_inter_comm (A B : Finset V) :
    ∑ a ∈ A, #(nbhd G a ∩ B) = ∑ b ∈ B, #(nbhd G b ∩ A) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (r := G.Adj)
  convert h using 2 with a _ b _
  · congr 1; ext; simp [bipartiteAbove, and_comm]
  · congr 1; ext; simp [bipartiteBelow, G.adj_comm, and_comm]

/-! ### The parameter identity -/

variable (G) in
omit [DecidableEq V] in
theorem param_identity (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) :
    d * (d - ℓ - 1) = (n - d - 1) * μ :=
  h.param_eq G hn

/-- For `d ≤ (n-1)/2`: `μ + λ + 1 ≤ d`. -/
theorem mu_add_lam_lt (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hn : 2 * d + 1 ≤ n) : μ + ℓ + 1 ≤ d := by
  have hl := h.lam_add_two_le hG hμ
  have hp := param_identity G h (by omega)
  have h1 : d * μ ≤ d * (d - ℓ - 1) := by
    rw [hp]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : μ ≤ d - ℓ - 1 := Nat.le_of_mul_le_mul_left h1 (by omega)
  omega

/-- A primitive SRG has diameter two, so `n ≤ 1 + d + d²`. -/
theorem card_le_diam (h : G.IsSRGWith n d ℓ μ) (hμ : 0 < μ) (hn : 0 < n) :
    n ≤ 1 + d + d * d := by
  obtain ⟨v⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, h.card]; exact hn
  have hcov : (univ : Finset V) ⊆ {v} ∪ nbhd G v ∪ (nbhd G v).biUnion (nbhd G) := by
    intro w _
    by_cases hwv : w = v
    · simp [hwv]
    by_cases hadj : G.Adj v w
    · simp [hadj]
    have hcn : 0 < #(nbhd G v ∩ nbhd G w) := by
      rw [card_inter_of_not_adj h (Ne.symm hwv) hadj]; exact hμ
    obtain ⟨u, hu⟩ := card_pos.1 hcn
    rw [mem_inter, mem_nbhd, mem_nbhd] at hu
    simp only [mem_union, mem_biUnion, mem_nbhd]
    exact Or.inr ⟨u, hu.1, hu.2.symm⟩
  have hc := card_le_card hcov
  rw [card_univ, h.card] at hc
  refine hc.trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_)
    (card_biUnion_le.trans ?_)))
  · rw [card_singleton, card_nbhd h]
  · rw [sum_congr rfl fun u _ => card_nbhd h u, sum_const, card_nbhd h, smul_eq_mul]

/-! ### Eigenvalues -/

/-- **Conference graphs.** If the eigenvalues are not integral, then `λ + 1 = μ` and
`n = 1 + 4(d - μ)`. (`card_eq_of_not_isSquare` gives `n = (2s + 1)²` with
`s = (λ - μ - √D)/2` and `√D` irrational; this forces `λ - μ + 1 = 0`.) -/
theorem conference_of_not_isSquare (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hμd : μ < d) (hsq : ¬ IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((d : ℤ) - μ))) :
    ℓ + 1 = μ ∧ (n : ℝ) = 1 + 4 * ((d : ℝ) - μ) := by
  have hn := h.card_eq_of_not_isSquare hG hμ hμd hsq
  have hirr : Irrational (Real.sqrt (srgDisc d ℓ μ)) := by
    have hD : srgDisc d ℓ μ = (((((ℓ : ℤ) - μ) ^ 2 + 4 * ((d : ℤ) - μ) : ℤ)) : ℝ) := by
      unfold srgDisc
      push_cast
      ring
    rw [hD, irrational_sqrt_intCast_iff]
    refine ⟨hsq, ?_⟩
    have : (μ : ℤ) < d := by exact_mod_cast hμd
    nlinarith [sq_nonneg ((ℓ : ℤ) - μ)]
  have hDsq : Real.sqrt (srgDisc d ℓ μ) ^ 2 = srgDisc d ℓ μ :=
    Real.sq_sqrt (srgDisc_nonneg hμd.le)
  set q := Real.sqrt (srgDisc d ℓ μ)
  set a : ℝ := (ℓ : ℝ) - μ + 1 with ha
  have hna : (n : ℝ) = (a - q) ^ 2 := by
    rw [hn, srgEigS]
    ring
  have ha0 : a = 0 := by
    by_contra ha0
    have hq : q = (a ^ 2 + srgDisc d ℓ μ - n) / (2 * a) := by
      rw [hna]
      field_simp
      nlinarith [hDsq]
    apply hirr
    refine ⟨(((ℓ : ℚ) - μ + 1) ^ 2 + (((ℓ : ℚ) - μ) ^ 2 + 4 * ((d : ℚ) - μ)) - n) /
      (2 * ((ℓ : ℚ) - μ + 1)), ?_⟩
    rw [hq, ha, srgDisc]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have : (ℓ : ℝ) + 1 = μ := by linarith
    exact_mod_cast this
  · rw [hna, ha0, zero_sub, neg_sq, hDsq, srgDisc]
    have : (ℓ : ℝ) - μ = -1 := by linarith
    rw [this]
    ring

/-- **Lemma 2.5(a)** (integrality). If `λ > μ`, the discriminant is a perfect square. -/
theorem isSquare_of_mu_lt (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hlt : μ < ℓ) : IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((d : ℤ) - μ)) := by
  by_contra hsq
  have := (conference_of_not_isSquare h hG hμ hμd hsq).1
  omega

/-- **Babai's distinguishing bound.** A primitive SRG with `d ≤ (n-1)/2` has `d ≤ 3(d - μ)`. -/
theorem le_three_mul_sub_mu (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hn : 2 * d + 1 ≤ n) : d ≤ 3 * (d - μ) := by
  have hpar := mu_add_lam_lt h hG hμ hn
  by_cases hsq : IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((d : ℤ) - μ))
  · obtain ⟨m, hm, hsm⟩ := h.exists_eq_neg_of_isSquare hG hμ hμd hsq
    have hadd := srgEigR_add_srgEigS d ℓ μ
    have hmul := srgEigR_mul_srgEigS (ℓ := ℓ) hμd.le
    rw [hsm] at hadd hmul
    -- `r = λ - μ + m` and `r m = d - μ`
    have hR : (((ℓ : ℤ) - μ + m) * m : ℤ) = (d : ℤ) - μ := by
      have : srgEigR d ℓ μ = (ℓ : ℝ) - μ + m := by linarith
      rw [this] at hmul
      have h2 : (((ℓ : ℤ) - μ + m) * m : ℤ) = ((((d : ℤ) - μ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2
    set R : ℤ := (ℓ : ℤ) - μ + m with hRdef
    have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hμdZ : (μ : ℤ) < d := by exact_mod_cast hμd
    have hdμ : (0 : ℤ) < (d : ℤ) - μ := by omega
    have hR1 : 1 ≤ R := by
      by_contra hR1
      push Not at hR1
      nlinarith
    have hparZ : (μ : ℤ) + ℓ + 1 ≤ d := by exact_mod_cast hpar
    have hgoal : (d : ℤ) ≤ 3 * ((d : ℤ) - μ) := by nlinarith
    have : μ ≤ d := hμd.le
    zify [this]
    exact hgoal
  · obtain ⟨-, hnR⟩ := conference_of_not_isSquare h hG hμ hμd hsq
    have h1 : ((2 * d + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (d : ℝ) ≤ 3 * ((d : ℝ) - μ) := by push_cast at h1; linarith
    have : μ ≤ d := hμd.le
    have h3 : ((d : ℕ) : ℝ) ≤ ((3 * (d - μ) : ℕ) : ℝ) := by push_cast [this]; exact h2
    exact_mod_cast h3

/-- For `λ ≤ 8μ` and `d ≤ (n-1)/2`: `d ≤ 9(d - λ)`. -/
theorem le_nine_mul_sub_lam (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hn : 2 * d + 1 ≤ n) (hℓ : ℓ ≤ 8 * μ) : d ≤ 9 * (d - ℓ) := by
  have := mu_add_lam_lt h hG hμ hn
  omega

/-- In a primitive SRG with `d ≤ (n-1)/2` and `λ ≤ 8μ`, any two distinct vertices are
distinguished by at least `2d/9` vertices. -/
theorem card_symmDiff_ge (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hn : 2 * d + 1 ≤ n) (hℓ : ℓ ≤ 8 * μ) {v w : V} (hne : v ≠ w) :
    2 * d ≤ 9 * #(nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) := by
  have h1 := card_sdiff_add_card_inter (nbhd G v) (nbhd G w)
  have h2 := card_sdiff_add_card_inter (nbhd G w) (nbhd G v)
  rw [inter_comm] at h2
  rw [card_nbhd h] at h1 h2
  rw [card_union_of_disjoint disjoint_sdiff_sdiff]
  have hc : #(nbhd G v ∩ nbhd G w) = ℓ ∨ #(nbhd G v ∩ nbhd G w) = μ := by
    by_cases hvw : G.Adj v w
    · exact Or.inl (card_inter_of_adj h hvw)
    · exact Or.inr (card_inter_of_not_adj h hne hvw)
  have h3 := le_three_mul_sub_mu h hG hμ hμd hn
  have h4 := le_nine_mul_sub_lam h hG hμ hn hℓ
  rcases hc with hc | hc <;> omega

end WLUpper
