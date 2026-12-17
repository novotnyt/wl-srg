/-
# Lemma 8.2 (retention) and concentration of `|S ∩ N(U)|`

For a random set `U` and a fixed set `S`, `e(S, U) = ∑_{x ∈ S} |N(x) ∩ U| = ∑_{z ∈ U} |N(z) ∩ S|`.

* `retention` — **Lemma 8.2**: if `Pr(z ∈ U) ≤ p` for all `z`, then
  `𝔼|e(S,U) - |U|(d/n)|S|| ≤ p n √((d/n)|S| + 2R(d/n)² e(S,S))`;
* `exp_rep_eq` — the repeated incidences `∑_{x ∈ S} k_x(k_x - 1)` (`k_x = |N(x) ∩ U|`) have
  expectation `∑_{x ∈ S} ∑_{z ≠ w ∈ N(x)} Pr(z, w ∈ U)`;
* `conc_of_dev` — if `u ≤ |U| < 2u` and both errors are at most `ε τ|S|` in expectation
  (`τ = du/n`), then `τ|S|/2 ≤ |S ∩ N(U)| ≤ 3τ|S|` with probability at least `1 - 2ε`.
-/
import SRGLogUpperBound.Sparse.WeightedProc

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `|T ∩ N(U)| ≤ ∑_{x ∈ T} |N(x) ∩ U|`. -/
theorem card_inter_nbhdSet_le (T U : Finset V) :
    (#(T ∩ nbhdSet G U) : ℝ) ≤ ∑ x ∈ T, (#(nbhd G x ∩ U) : ℝ) := by
  rw [card_inter_eq_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · obtain ⟨u, hu, hux⟩ := mem_nbhdSet.1 hx
    have : 0 < #(nbhd G x ∩ U) := card_pos.2 ⟨u, mem_inter.2 ⟨(mem_nbhd G).2 hux.symm, hu⟩⟩
    exact_mod_cast this
  · exact Nat.cast_nonneg _

/-- The deviation `e(S,U) - |U|(d/n)|S|` as a sum over `U`. -/
theorem sum_dev_eq (S U : Finset V) (c : ℝ) :
    ∑ x ∈ S, (#(nbhd G x ∩ U) : ℝ) - #U * c =
      ∑ z, (if z ∈ U then (1 : ℝ) else 0) * ((#(nbhd G z ∩ S) : ℝ) - c) := by
  have h1 : ∑ x ∈ S, (#(nbhd G x ∩ U) : ℝ) = ∑ z ∈ U, (#(nbhd G z ∩ S) : ℝ) := by
    exact_mod_cast sum_card_inter_comm (G := G) S U
  rw [h1, sum_ind_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]

/-- **Lemma 8.2** (retention). -/
theorem retention [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (D : FDist (St V)) {p : ℝ} (hp : ∀ z, incl D z ≤ p) (S : Finset V) :
    D.exp (fun st => |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * ((d : ℝ) / n * #S)|) ≤
      p * n * Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (d : ℝ) / n * #S
  set dev : V → ℝ := fun z => (#(nbhd G z ∩ S) : ℝ) - c
  have hp0 : 0 ≤ p := (incl_nonneg D (Classical.arbitrary V)).trans (hp _)
  -- termwise bound
  have h1 : D.exp (fun st => |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * c|) ≤
      ∑ z, incl D z * |dev z| := by
    have : ∀ st : St V, |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * c| ≤
        ∑ z, (if z ∈ st.1 then (1 : ℝ) else 0) * |dev z| := by
      intro st
      rw [sum_dev_eq]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
      rw [abs_mul]
      split_ifs <;> simp [dev]
    refine (D.exp_mono fun st _ => this st).trans (le_of_eq ?_)
    rw [FDist.exp_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [FDist.exp_mul_right, incl, FDist.prob_eq_exp]
  have h2 : ∑ z, incl D z * |dev z| ≤ p * ∑ z, |dev z| := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hp z) (abs_nonneg _)
  -- Cauchy–Schwarz and Lemma 8.1
  have hvar := nbhd_var h hP hn S
  set V₀ : ℝ := (d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S
  have hsq : ∑ z, dev z ^ 2 ≤ n * V₀ := by
    rw [FDist.exp_uniform, h.card, div_le_iff₀ hnR] at hvar
    linarith
  have hcs : (∑ z, |dev z|) ^ 2 ≤ n * (∑ z, dev z ^ 2) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun z => |dev z|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, sq_abs] at hcs0
    rw [h.card] at hcs0
    linarith
  have hV₀ : 0 ≤ V₀ := le_trans (FDist.exp_nonneg _ fun _ _ => sq_nonneg _) hvar
  have h3 : ∑ z, |dev z| ≤ n * Real.sqrt V₀ := by
    have hs0 : 0 ≤ ∑ z, |dev z| := sum_nonneg fun z _ => abs_nonneg _
    have h4 : (∑ z, |dev z|) ^ 2 ≤ (n : ℝ) ^ 2 * V₀ := by
      have := mul_le_mul_of_nonneg_left hsq hnR.le
      nlinarith
    calc ∑ z, |dev z| = Real.sqrt ((∑ z, |dev z|) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ Real.sqrt ((n : ℝ) ^ 2 * V₀) := Real.sqrt_le_sqrt h4
      _ = n * Real.sqrt V₀ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
  calc D.exp (fun st => |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * c|) ≤
        p * ∑ z, |dev z| := h1.trans h2
    _ ≤ p * (n * Real.sqrt V₀) := mul_le_mul_of_nonneg_left h3 hp0
    _ = p * n * Real.sqrt V₀ := by ring

/-- `k(k - 1) = ∑_{z ≠ w ∈ N(x)} [z, w ∈ U]` for `k = |N(x) ∩ U|`. -/
theorem rep_eq (x : V) (U : Finset V) :
    (#(nbhd G x ∩ U) : ℝ) * ((#(nbhd G x ∩ U) : ℝ) - 1) =
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G x, (if z = w then 0 else
        if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) := by
  have h1 := card_inter_sq_eq_sum (nbhd G x) U
  have h2 := card_inter_eq_sum (nbhd G x) U
  have e : ∀ z ∈ nbhd G x, ∑ w ∈ nbhd G x, (if z = w then 0 else
      if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) =
      ∑ w ∈ nbhd G x, (if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) - (if z ∈ U then 1 else 0) := by
    intro z hz
    have h3 : ∑ w ∈ nbhd G x, (if z = w then (if z ∈ U then (1 : ℝ) else 0) else 0) =
        if z ∈ U then 1 else 0 := by
      rw [sum_ite_eq, ite_eq_left hz]
    rw [eq_sub_iff_add_eq, ← h3, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hzw : z = w
    · subst hzw; by_cases hU : z ∈ U <;> simp [hU]
    · simp [hzw]
  rw [sum_congr rfl e, sum_sub_distrib, ← h1, ← h2]
  ring

/-- **Repeated incidences.** -/
theorem exp_rep_eq (D : FDist (St V)) (S : Finset V) :
    D.exp (fun st => ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1)) =
      ∑ x ∈ S, ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G x, (if z = w then 0 else incl2 D z w) := by
  simp_rw [rep_eq]
  rw [FDist.exp_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [FDist.exp_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [FDist.exp_sum]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · exact D.exp_const 0
  · rw [incl2, FDist.prob_eq_exp]

theorem rep_nonneg (S U : Finset V) :
    0 ≤ ∑ x ∈ S, (#(nbhd G x ∩ U) : ℝ) * ((#(nbhd G x ∩ U) : ℝ) - 1) := by
  refine sum_nonneg fun x _ => ?_
  rcases Nat.eq_zero_or_pos #(nbhd G x ∩ U) with h0 | h0
  · rw [h0]; simp
  · have : (1 : ℝ) ≤ #(nbhd G x ∩ U) := by exact_mod_cast h0
    nlinarith

/-- **Concentration of `|S ∩ N(U)|`** from the deviation and the repeated incidences. -/
theorem conc_of_dev (D : FDist (St V)) {u ε : ℝ} (S : Finset V)
    (hsupp : D.AllSupp fun st => u ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * u)
    (hS : 0 < (d : ℝ) * u / n * #S)
    (hdev : D.exp (fun st => |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * ((d : ℝ) / n * #S)|) ≤
      ε * ((d : ℝ) * u / n * #S))
    (hrep : D.exp (fun st => ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1)) ≤
      ε * ((d : ℝ) * u / n * #S)) :
    1 - 4 * ε ≤ D.prob (fun st => (d : ℝ) * u / n * #S / 2 ≤ #(S ∩ nbhdSet G st.1) ∧
      (#(S ∩ nbhdSet G st.1) : ℝ) ≤ 3 * ((d : ℝ) * u / n) * #S) := by
  set T : ℝ := (d : ℝ) * u / n * #S with hT
  set g : St V → ℝ := fun st =>
    |∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) - #st.1 * ((d : ℝ) / n * #S)| +
      ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1)
  have hg0 : ∀ st, 0 ≤ g st := fun st => add_nonneg (abs_nonneg _) (rep_nonneg S st.1)
  have hmk := D.markov (f := g) (fun st _ => hg0 st) (c := T / 2) (by linarith)
  have hEg : D.exp g ≤ 2 * ε * T := by
    rw [show D.exp g = _ from D.exp_add _ _]; linarith
  have hbad : D.prob (fun st => T / 2 ≤ g st) ≤ 4 * ε := by
    refine hmk.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hgood : D.prob (fun st => ¬ (T / 2 ≤ g st)) ≤ D.prob (fun st => T / 2 ≤ #(S ∩ nbhdSet G st.1) ∧
      (#(S ∩ nbhdSet G st.1) : ℝ) ≤ 3 * ((d : ℝ) * u / n) * #S) := by
    refine FDist.prob_le_of_allSupp hsupp fun st ⟨hu1, hu2⟩ hlt => ?_
    push Not at hlt
    set X : ℝ := ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ)
    have hdev' : |X - #st.1 * ((d : ℝ) / n * #S)| < T / 2 := by
      have := rep_nonneg (G := G) S st.1
      simp only [g] at hlt
      linarith
    have hrep' : ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1) < T / 2 := by
      have := abs_nonneg (X - #st.1 * ((d : ℝ) / n * #S))
      simp only [g] at hlt
      linarith
    have hc0 : 0 ≤ (d : ℝ) / n * #S := by positivity
    have hm1 : T ≤ #st.1 * ((d : ℝ) / n * #S) := by
      rw [hT, show (d : ℝ) * u / n * #S = u * ((d : ℝ) / n * #S) by ring]
      exact mul_le_mul_of_nonneg_right hu1 hc0
    have hm2 : #st.1 * ((d : ℝ) / n * #S) ≤ 2 * T := by
      rw [hT, show 2 * ((d : ℝ) * u / n * #S) = (2 * u) * ((d : ℝ) / n * #S) by ring]
      exact mul_le_mul_of_nonneg_right hu2.le hc0
    have hX1 := card_inter_nbhdSet_le (G := G) S st.1
    have hX2 := card_sub_le_pairs (G := G) S st.1
    have hsum' : |X - #st.1 * ((d : ℝ) / n * #S)| +
        ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1) < T / 2 := by
      simp only [g] at hlt; exact hlt
    have hna := neg_abs_le (X - #st.1 * ((d : ℝ) / n * #S))
    rw [abs_lt] at hdev'
    constructor
    · linarith
    · have : 3 * ((d : ℝ) * u / n) * #S = 3 * T := by rw [hT]; ring
      rw [this]; linarith
  rw [D.prob_not] at hgood
  linarith

end WLUpper
