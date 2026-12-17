/-
# Point ratios of `F = N(U)` for a sample `U` (Lemma 10.5, "inclusion ratios of single vertices")

For a random set `U` with `u ≤ |U| < 2u`, `e(U,U) ≤ C m|U|`, `du/n ≤ 1` and `Pr(z ∈ U) ≤ Pu/n`,
with `τ = du/n`:

* `Pr(x ∈ N(U)) ≤ Pτ` for all `x`;
* `Pr(x ∈ N(U)) ≤ 3τ` outside a set of at most `2Pn/m²` vertices (by (S1′));
* `Pr(x ∈ N(U)) ≥ (c_N/2)τ` on a set `Ω` of at least `c_N² n/20` vertices, `c_N = 1/(3 + 2C₀C)`
  (`sample_points`).
-/
import SRGLogUpperBound.Sparse.SlowAnalysis

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- Cauchy–Schwarz: `(d|U|)² ≤ |N(U)| (d|U| + κ|U|² + 2Rκ e(U,U))`. -/
theorem card_nbhdSet_ge_sq (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (U : Finset V) :
    ((d : ℝ) * #U) ^ 2 ≤ #(nbhdSet G U) *
      (d * #U + (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 + 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U) := by
  set k : V → ℝ := fun x => (#(nbhd G x ∩ U) : ℝ)
  have hsum : ∑ x, k x = d * #U := by
    have := sum_card_nbhd_inter h U
    simp only [k]; exact_mod_cast this
  have hsupp : ∑ x, k x = ∑ x ∈ nbhdSet G U, k x := by
    refine (sum_subset (subset_univ _) fun x _ hx' => ?_).symm
    simp only [k]
    rw [card_eq_zero.2]; · simp
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    exact hx' (mem_nbhdSet.2 ⟨z, (mem_inter.1 hz).2, ((mem_nbhd G).1 (mem_inter.1 hz).1).symm⟩)
  have hcs : (∑ x ∈ nbhdSet G U, k x) ^ 2 ≤ #(nbhdSet G U) * ∑ x, k x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (nbhdSet G U) (fun _ => (1 : ℝ)) k
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
  have hsq := sum_sq_nbhd_le h hP U
  rw [← hsupp, hsum] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [k]; exact hsq

/-- `c_N = 1/(3 + 2C₀C)`. -/
noncomputable def cN (C₀ Cm : ℝ) : ℝ := 1 / (3 + 2 * C₀ * Cm)

/-- `|N(U)| ≥ c_N du` for `u ≤ |U| < 2u`, `e(U,U) ≤ C m|U|` and `du/n ≤ 1`. -/
theorem card_nbhdSet_ge_cN (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) {u Cm : ℝ} (hu : 0 < u) (hCm : 0 ≤ Cm) (hdu : d * u / n ≤ 1)
    (U : Finset V) (hU1 : u ≤ #U) (hU2 : (#U : ℝ) < 2 * u)
    (he : (eST G U U : ℝ) ≤ Cm * m * #U) :
    cN C₀ Cm * (d * u) ≤ #(nbhdSet G U) := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hU0 : (0 : ℝ) < #U := lt_of_lt_of_le hu hU1
  have hcs := card_nbhdSet_ge_sq h hP U
  -- the denominator
  have hden : (d : ℝ) * #U + (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 + 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U ≤
      (3 + 2 * C₀ * Cm) * (d * #U) := by
    have h1 : (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 ≤ 2 * (d * #U) := by
      have : (d : ℝ) * #U / n ≤ 2 := by
        calc (d : ℝ) * #U / n ≤ d * (2 * u) / n := by gcongr
          _ = 2 * (d * u / n) := by ring
          _ ≤ 2 := by linarith
      calc (d : ℝ) ^ 2 / n * (#U : ℝ) ^ 2 = (d * #U) * ((d : ℝ) * #U / n) := by ring
        _ ≤ (d * #U) * 2 := by gcongr
        _ = 2 * (d * #U) := by ring
    have h2 : 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U ≤ 2 * C₀ * Cm * (d * #U) := by
      have hR0 : 0 ≤ 2 * R * ((d : ℝ) ^ 2 / n) := by
        have := hP.R_ge; positivity
      calc 2 * R * ((d : ℝ) ^ 2 / n) * eST G U U ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (Cm * m * #U) :=
            mul_le_mul_of_nonneg_left he hR0
        _ = 2 * Cm * (R * d / n * m) * (d * #U) := by field_simp
        _ ≤ 2 * Cm * (C₀ / m * m) * (d * #U) := by gcongr
        _ = 2 * C₀ * Cm * (d * #U) := by field_simp
    linarith
  have hpos : 0 < (3 + 2 * C₀ * Cm) * (d * #U) := by positivity
  have h3 : ((d : ℝ) * #U) ^ 2 ≤ #(nbhdSet G U) * ((3 + 2 * C₀ * Cm) * (d * #U)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _))
  have h4 : (d : ℝ) * #U / (3 + 2 * C₀ * Cm) ≤ #(nbhdSet G U) := by
    rw [div_le_iff₀ (by positivity)]
    have e : ((d : ℝ) * #U) ^ 2 = (d * #U) * (d * #U) := sq _
    rw [e] at h3
    have : (d : ℝ) * #U * (d * #U) ≤ #(nbhdSet G U) * (3 + 2 * C₀ * Cm) * (d * #U) := by
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  calc cN C₀ Cm * (d * u) = d * u / (3 + 2 * C₀ * Cm) := by unfold cN; ring
    _ ≤ d * #U / (3 + 2 * C₀ * Cm) := by gcongr
    _ ≤ _ := h4

set_option maxHeartbeats 1000000 in
/-- **Point ratios of a sample.** -/
theorem sample_points (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (D : FDist (St V)) {u P Cm : ℝ} (hu : 0 < u) (hCm : 0 ≤ Cm)
    (hdu : d * u / n ≤ 1) (hP0 : 0 ≤ P) (hPm : 2 * P ≤ m ^ 2)
    (hsupp : D.AllSupp fun st => u ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * u ∧
      (eST G st.1 st.1 : ℝ) ≤ Cm * m * #st.1)
    (hincl : ∀ z, incl D z ≤ P * u / n) :
    (∀ x, incl (D.map fun st => (nbhdSet G st.1, st.2)) x ≤ P * (d * u / n)) ∧
    (#(univ.filter fun x => 3 * (d * u / n) < incl (D.map fun st => (nbhdSet G st.1, st.2)) x) :
      ℝ) ≤ 2 * P * n / m ^ 2 ∧
    ∃ Ω : Finset V, cN C₀ Cm ^ 2 * n / 20 ≤ #Ω ∧
      ∀ x ∈ Ω, cN C₀ Cm / 2 * (d * u / n) ≤ incl (D.map fun st => (nbhdSet G st.1, st.2)) x := by
  classical
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  set F := D.map fun st => (nbhdSet G st.1, st.2)
  set τ : ℝ := d * u / n with hτ
  have hτ0 : 0 < τ := by positivity
  set w : V → ℝ := fun z => n * incl D z / u
  have hw0 : ∀ z, 0 ≤ w z := fun z => by have := incl_nonneg D z; positivity
  have hwP : ∀ z, w z ≤ P := fun z => by
    simp only [w]; rw [div_le_iff₀ hu]
    have := hincl z
    rw [le_div_iff₀ hnR] at this
    linarith
  -- `Pr(x ∈ N(U)) ≤ τ (Pw)(x)`
  have hkey : ∀ x, incl F x ≤ τ * Pop G d w x := by
    intro x
    rw [incl, FDist.prob_map, FDist.prob_eq_exp]
    have h1 : D.exp (fun st => if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) ≤
        ∑ z ∈ nbhd G x, incl D z := by
      simp only [incl, FDist.prob_eq_exp]
      rw [← FDist.exp_sum]
      exact D.exp_mono fun st _ => ind_nbhdSet_le x st.1
    refine h1.trans (le_of_eq ?_)
    simp only [Pop, w, hτ, ← sum_div, ← mul_sum]
    field_simp
  refine ⟨fun x => (hkey x).trans ?_, ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Pop_le_sup hwP h hd x) hτ0.le
  -- the mean of `w`
  set wbar : ℝ := (∑ z, w z) / n
  have hsumw : ∑ z, w z = n * (D.exp fun st => (#st.1 : ℝ)) / u := by
    simp only [w, ← sum_div, ← mul_sum, sum_incl]
  have hE2 : D.exp (fun st => (#st.1 : ℝ)) ≤ 2 * u :=
    D.exp_le_const fun st hst => (hsupp st hst).2.1.le
  have hwbar : wbar ≤ 2 := by
    simp only [wbar]; rw [hsumw, div_le_iff₀ hnR, div_le_iff₀ hu]; nlinarith
  have hwbar0 : 0 ≤ wbar := by simp only [wbar]; exact div_nonneg (sum_nonneg fun z _ => hw0 z) hnR.le
  have hsumw2 : ∑ z, w z ≤ 2 * n := by
    have : ∑ z, w z = wbar * n := by simp only [wbar]; field_simp
    rw [this]; nlinarith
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
  refine ⟨?_, ?_⟩
  · -- the exceptional set
    have hsub : ∀ x ∈ univ.filter (fun x => 3 * τ < incl F x), 1 ≤ (Pop G d w x - wbar) ^ 2 := by
      intro x hx
      have h1 : 3 * τ < τ * Pop G d w x := lt_of_lt_of_le (mem_filter.1 hx).2 (hkey x)
      have h2 : 3 < Pop G d w x := by nlinarith
      nlinarith
    calc (#(univ.filter fun x => 3 * τ < incl F x) : ℝ) =
          ∑ _x ∈ univ.filter (fun x => 3 * τ < incl F x), (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x => 3 * τ < incl F x), (Pop G d w x - wbar) ^ 2 :=
          sum_le_sum hsub
      _ ≤ ∑ x, (Pop G d w x - wbar) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
      _ ≤ 2 * P * n / m ^ 2 := hS1
  · -- the favourable set
    set c := cN C₀ Cm
    have hc0 : 0 < c := by simp only [c, cN]; positivity
    have hsumF : c * τ * n ≤ ∑ x, incl F x := by
      rw [sum_incl, FDist.exp_map]
      refine D.const_le_exp fun st hst => ?_
      obtain ⟨h1, h2, h3⟩ := hsupp st hst
      have := card_nbhdSet_ge_cN h hP hn hd hu hCm hdu st.1 h1 h2 h3
      calc c * τ * n = c * (d * u) := by simp only [hτ]; field_simp
        _ ≤ _ := this
    have hsq : ∑ x, incl F x ^ 2 ≤ 5 * n * τ ^ 2 := by
      have h1 : ∀ x, incl F x ^ 2 ≤ τ ^ 2 * Pop G d w x ^ 2 := by
        intro x
        have := pow_le_pow_left₀ (incl_nonneg F x) (hkey x) 2
        rw [mul_pow] at this; exact this
      have hsP : ∑ x, Pop G d w x = n * wbar := by
        rw [sum_Pop h hd]; simp only [wbar]; field_simp
      have h2 : ∑ x, Pop G d w x ^ 2 = ∑ x, (Pop G d w x - wbar) ^ 2 + n * wbar ^ 2 := by
        have e : ∀ x, Pop G d w x ^ 2 = (Pop G d w x - wbar) ^ 2 + 2 * wbar * Pop G d w x -
            wbar ^ 2 := fun x => by ring
        simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsP, sum_const, card_univ,
          h.card, nsmul_eq_mul]
        ring
      have h3 : 2 * P * n / m ^ 2 ≤ n := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc ∑ x, incl F x ^ 2 ≤ ∑ x, τ ^ 2 * Pop G d w x ^ 2 := sum_le_sum fun x _ => h1 x
        _ = τ ^ 2 * ∑ x, Pop G d w x ^ 2 := by rw [mul_sum]
        _ ≤ τ ^ 2 * (n + n * 4) := by
            rw [h2]; gcongr
            · exact hS1.trans h3
            · nlinarith
        _ = 5 * n * τ ^ 2 := by ring
    refine ⟨univ.filter fun x => c / 2 * τ ≤ incl F x, ?_, fun x hx => (mem_filter.1 hx).2⟩
    set Ω := univ.filter fun x => c / 2 * τ ≤ incl F x
    have hΩsum : c * τ * n / 2 ≤ ∑ x ∈ Ω, incl F x := by
      have hsplit := sum_filter_add_sum_filter_not univ (fun x => c / 2 * τ ≤ incl F x)
        (fun x => incl F x)
      have hrest : ∑ x ∈ univ.filter (fun x => ¬ c / 2 * τ ≤ incl F x), incl F x ≤ c / 2 * τ * n := by
        calc ∑ x ∈ univ.filter (fun x => ¬ c / 2 * τ ≤ incl F x), incl F x ≤
              ∑ _x ∈ univ.filter (fun x => ¬ c / 2 * τ ≤ incl F x), c / 2 * τ :=
              sum_le_sum fun x hx => (not_le.1 (mem_filter.1 hx).2).le
          _ ≤ ∑ _x : V, c / 2 * τ :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
          _ = c / 2 * τ * n := by rw [sum_const, card_univ, h.card, nsmul_eq_mul]; ring
      linarith
    have hcs : (∑ x ∈ Ω, incl F x) ^ 2 ≤ #Ω * ∑ x, incl F x ^ 2 := by
      have := sum_mul_sq_le_sq_mul_sq Ω (fun _ => (1 : ℝ)) (fun x => incl F x)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
    have h1 : (c * τ * n / 2) ^ 2 ≤ #Ω * (5 * n * τ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) hΩsum 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)))
    have e : (c * τ * n / 2) ^ 2 = c ^ 2 * n / 20 * (5 * n * τ ^ 2) := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)

end WLUpper
