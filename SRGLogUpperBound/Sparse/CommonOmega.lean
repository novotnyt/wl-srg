/-
# The common favourable set of the small and large samples (Lemma 10.5, last paragraph)

For a small sample (`|U| < 2u` with `6uR d/n` small), `|N(U)| ≥ (1 - 6uRd/n) d|U|` because
`e(U,U) ≤ |U|²`. Hence `Pr(x ∈ N(U)) ≥ τ/2` outside at most `48uR(d/n) n + 32Pn/m²` vertices
(`small_points`). Removing these from the favourable set of the large sample gives a common
favourable set.
-/
import SRGLogUpperBound.Sparse.SLFinal

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem eST_self_le (U : Finset V) : (eST G U U : ℝ) ≤ (#U : ℝ) ^ 2 := by
  have : eST G U U ≤ #U * #U := by
    unfold eST
    exact (card_filter_le _ _).trans (by rw [card_product])
  rw [sq]; exact_mod_cast this

set_option maxHeartbeats 2000000 in
/-- **Small samples cover**: `Pr(x ∈ N(U)) ≥ τ/2` outside `48uR(d/n)n + 32Pn/m²` vertices. -/
theorem small_points (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (D : FDist (St V)) {u P : ℝ} (hu : 0 < u) (hP0 : 0 ≤ P)
    (hsupp : D.AllSupp fun st => u ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * u)
    (hincl : ∀ z, incl D z ≤ P * u / n) :
    (#(univ.filter fun x => incl (D.map (nbhdPair G)) x < d * u / n / 2) : ℝ) ≤
      48 * u * R * ((d : ℝ) / n) * n + 32 * P * n / m ^ 2 := by
  classical
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  set F := D.map (nbhdPair G) with hF
  set τ : ℝ := d * u / n with hτ
  have hτ0 : 0 < τ := by positivity
  set ε : ℝ := 6 * u * R * ((d : ℝ) / n) with hε
  have hε0 : 0 ≤ ε := by positivity
  set w : V → ℝ := fun z => n * incl D z / u with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => by have := incl_nonneg D z; positivity
  have hwP : ∀ z, w z ≤ P := fun z => by
    simp only [w]; rw [div_le_iff₀ hu]
    have := hincl z
    rw [le_div_iff₀ hnR] at this
    linarith
  have hkey : ∀ x, incl F x ≤ τ * Pop G d w x := by
    intro x
    rw [incl, hF, FDist.prob_map, FDist.prob_eq_exp]
    have h1 : D.exp (fun st => if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) ≤
        ∑ z ∈ nbhd G x, incl D z := by
      simp only [incl, FDist.prob_eq_exp]
      rw [← FDist.exp_sum]
      exact D.exp_mono fun st _ => ind_nbhdSet_le x st.1
    refine h1.trans (le_of_eq ?_)
    simp only [Pop, w, hτ, ← sum_div, ← mul_sum]
    field_simp
  -- `𝔼|U|` and the mean of `w`
  set EU := D.exp fun st => (#st.1 : ℝ) with hEU
  have hEU1 : u ≤ EU := D.const_le_exp fun st hst => (hsupp st hst).1
  have hEU2 : EU ≤ 2 * u := D.exp_le_const fun st hst => (hsupp st hst).2.le
  have hsumw : ∑ z, w z = n * EU / u := by
    simp only [w, ← sum_div, ← mul_sum, sum_incl]
    rfl
  set wbar : ℝ := (∑ z, w z) / n with hwbar
  have hwbar1 : 1 ≤ wbar := by
    rw [hwbar, hsumw, le_div_iff₀ hnR, le_div_iff₀ hu]; nlinarith
  have hsumw2 : ∑ z, w z ≤ 2 * n := by
    rw [hsumw, div_le_iff₀ hu]; nlinarith
  -- (S1′)
  have hS1 : ∑ x, (Pop G d w x - wbar) ^ 2 ≤ 2 * P * n / m ^ 2 := by
    have hf0 : ∑ z, (w z + -wbar) = 0 := by
      rw [sum_add_distrib, sum_const, card_univ, h.card, nsmul_eq_mul]
      simp only [wbar]; field_simp; ring
    have hs1 := hP.s1 (fun z => w z + -wbar) hf0
    have e : ∀ x, ∑ y ∈ nbhd G x, (w y + -wbar) / d = Pop G d w x - wbar := by
      intro x
      have := congrFun (Pop_add_const h hd w (-wbar)) x
      simp only [Pop] at this ⊢
      rw [this]; ring
    simp_rw [e] at hs1
    refine hs1.trans ?_
    have h2 : ∑ z, (w z + -wbar) ^ 2 ≤ ∑ z, w z ^ 2 := by
      have e2 : ∑ z, (w z + -wbar) ^ 2 = ∑ z, w z ^ 2 - n * wbar ^ 2 := by
        have : ∑ z, w z = wbar * n := by simp only [wbar]; field_simp
        simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
          h.card, nsmul_eq_mul, this]
        ring
      rw [e2]; nlinarith
    have h3 : ∑ z, w z ^ 2 ≤ P * (2 * n) := by
      calc ∑ z, w z ^ 2 ≤ ∑ z, P * w z := sum_le_sum fun z _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hwP z) (hw0 z)
        _ = P * ∑ z, w z := by rw [mul_sum]
        _ ≤ P * (2 * n) := by gcongr
    calc 1 / m ^ 2 * ∑ z, (w z + -wbar) ^ 2 ≤ 1 / m ^ 2 * (P * (2 * n)) := by
          gcongr; exact h2.trans h3
      _ = 2 * P * n / m ^ 2 := by ring
  -- the deficit of `N(U)`
  have hNU : ∀ st : St V, 0 < D.w st → (1 - ε) * (d * #st.1) ≤ #(nbhdSet G st.1) := by
    intro st hst
    obtain ⟨h1, h2⟩ := hsupp st hst
    set U := st.1
    have hU0 : (0 : ℝ) < #U := lt_of_lt_of_le hu h1
    have hsq := card_nbhdSet_ge_sq h hP U
    have he := eST_self_le (G := G) U
    have hden : (d : ℝ) * #U + (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 + 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U ≤
        d * #U * (1 + ε) := by
      have h3 : 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (#U : ℝ) ^ 2 := by
        gcongr
      have h4 : (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 * (1 + 2 * R) ≤ d * #U * ε := by
        rw [hε]
        have : (#U : ℝ) * (1 + 2 * R) ≤ 2 * u * (3 * R) := by
          have : (1 : ℝ) + 2 * R ≤ 3 * R := by linarith
          exact mul_le_mul h2.le this (by positivity) (by positivity)
        calc (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 * (1 + 2 * R) =
              d * #U * ((d : ℝ) / n * (#U * (1 + 2 * R))) := by field_simp
          _ ≤ d * #U * ((d : ℝ) / n * (2 * u * (3 * R))) := by gcongr
          _ = d * #U * (6 * u * R * ((d : ℝ) / n)) := by ring
      nlinarith
    have hpos : 0 < (d : ℝ) * #U * (1 + ε) := by positivity
    have h5 : ((d : ℝ) * #U) ^ 2 ≤ #(nbhdSet G U) * (d * #U * (1 + ε)) :=
      hsq.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
    have h6 : (d : ℝ) * #U ≤ #(nbhdSet G U) * (1 + ε) := by
      have : ((d : ℝ) * #U) * ((d : ℝ) * #U) ≤ (#(nbhdSet G U) * (1 + ε)) * ((d : ℝ) * #U) := by
        nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h7 : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hN0 : (0 : ℝ) ≤ #(nbhdSet G U) := Nat.cast_nonneg _
    nlinarith
  have hsumF : (1 - ε) * (d * EU) ≤ ∑ x, incl F x := by
    have h1 : D.exp (fun st => (1 - ε) * (d * (#st.1 : ℝ))) ≤
        D.exp (fun st => (#(nbhdSet G st.1) : ℝ)) := D.exp_mono fun st hst => hNU st hst
    rw [FDist.exp_mul_left, FDist.exp_mul_left] at h1
    rw [sum_incl, hF, FDist.exp_map]
    exact h1
  have hsumP : ∑ x, τ * Pop G d w x = d * EU := by
    rw [← mul_sum, sum_Pop h hd, hsumw, hτ]; field_simp
  -- the two bad sets
  have hdef : ∑ x, (τ * Pop G d w x - incl F x) ≤ ε * (2 * τ * n) := by
    rw [sum_sub_distrib, hsumP]
    have h1 : (d : ℝ) * EU ≤ 2 * τ * n := by
      rw [hτ]
      have : (2 : ℝ) * (d * u / n) * n = 2 * (d * u) := by field_simp
      rw [this]; nlinarith
    have : ε * (d * EU) ≤ ε * (2 * τ * n) := mul_le_mul_of_nonneg_left h1 hε0
    linarith
  set bad1 := univ.filter fun x => τ / 4 ≤ τ * Pop G d w x - incl F x
  set bad2 := univ.filter fun x => Pop G d w x < 3 / 4
  have hb1 : (#bad1 : ℝ) ≤ 8 * ε * n := by
    have hnn : ∀ x, 0 ≤ τ * Pop G d w x - incl F x := fun x => by linarith [hkey x]
    have h1 : (#bad1 : ℝ) * (τ / 4) ≤ ∑ x, (τ * Pop G d w x - incl F x) := by
      calc (#bad1 : ℝ) * (τ / 4) = ∑ _x ∈ bad1, τ / 4 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ bad1, (τ * Pop G d w x - incl F x) := sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x, (τ * Pop G d w x - incl F x) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hnn x
    have h2 := h1.trans hdef
    have : (#bad1 : ℝ) * (τ / 4) ≤ (8 * ε * n) * (τ / 4) := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hb2 : (#bad2 : ℝ) ≤ 32 * P * n / m ^ 2 := by
    have hsub : ∀ x ∈ bad2, 1 / 16 ≤ (Pop G d w x - wbar) ^ 2 := by
      intro x hx
      have := (mem_filter.1 hx).2
      nlinarith
    have h1 : (#bad2 : ℝ) * (1 / 16) ≤ 2 * P * n / m ^ 2 := by
      calc (#bad2 : ℝ) * (1 / 16) = ∑ _x ∈ bad2, (1 / 16 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ bad2, (Pop G d w x - wbar) ^ 2 := sum_le_sum hsub
        _ ≤ ∑ x, (Pop G d w x - wbar) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
        _ ≤ 2 * P * n / m ^ 2 := hS1
    have : 32 * P * n / m ^ 2 = 16 * (2 * P * n / m ^ 2) := by ring
    linarith
  have hsub : univ.filter (fun x => incl F x < τ / 2) ⊆ bad1 ∪ bad2 := by
    intro x hx
    have h1 := (mem_filter.1 hx).2
    by_cases h2 : Pop G d w x < 3 / 4
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)
    · push Not at h2
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      nlinarith
  have hc : (#(univ.filter fun x => incl F x < τ / 2) : ℝ) ≤ #bad1 + #bad2 := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have : 8 * ε * n = 48 * u * R * ((d : ℝ) / n) * n := by rw [hε]; ring
  linarith

end WLUpper
