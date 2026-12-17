import SRGLogUpperBound.Sparse.EdgeError
/-
# Sampling around an edge: few large common neighbourhoods (Lemma 12.4, averaged)

By the edge representation of the weight, `∑_z e(U(z))·[|U(z)| > u]` over sequences of `H`
draws is the sum over ordered edges `vw` of the number of `H`-tuples of common neighbours of
`v, w` with `|U| > u`. Edges in a large maximal clique (at most `25nλ` of them, `large_cliques`)
contribute at most `λ^H` each; for the others the clique lemma `clique_edge` applies.
-/
import SRGLogUpperBound.Outside.EdgeProc12

open Finset Fintype

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- **Lemma 12.4, averaged over the edges.** -/
theorem edge_big {m : ℕ} (HS : SparseRange G n d ℓ μ m) (hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2)
    {t q us : ℝ} {k H : ℕ} (ht : 0 < t) (hq : 0 < q) (hq1 : 2 * q ≤ 1) (htq : 100 * t ≤ q ^ 2)
    (hk : 1 ≤ k) (hkH : k ≤ H)
    (h1 : 64 * (μ : ℝ) ≤ t ^ 3 * ℓ) (h2 : 4 * (μ : ℝ) + 8 < t * ℓ) (h3 : 9 * (m : ℝ) ≤ q ^ 2 * ℓ)
    (h4 : 4 / t * μ ≤ q * ℓ / 2) (h5 : (μ : ℝ) ≤ q * (t * ℓ / 4)) (h6 : (4 / t) ^ 2 * μ ≤ ℓ)
    (hus : (m : ℝ) + 4 / t * (5 * d / (ℓ * q ^ 2)) < us)
    (hℓ4 : 4 ≤ (ℓ : ℝ)) (hμ5 : 5 * (μ : ℝ) + 10 < 3 * ℓ) (hn2 : 2 * (n : ℝ) ≤ (ℓ : ℝ) ^ 2) :
    ∑ z : Fin H → V, ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) ≤
      (n * d * (2 * epsD H k + n * (2 * q) ^ k / (us - (m + 4 / t * (5 * d / (ℓ * q ^ 2))))) +
        25 * n * ℓ) * (ℓ : ℝ) ^ H := by
  have h := HS.srg
  rw [sum_ew_edge]
  classical
  set c : ℝ := 2 * epsD H k + n * (2 * q) ^ k / (us - (m + 4 / t * (5 * d / (ℓ * q ^ 2))))
    with hc
  have hc0 : 0 ≤ c := by
    have h0 : 0 < us - (m + 4 / t * (5 * d / (ℓ * q ^ 2))) := by linarith
    have := epsD_nonneg H k
    positivity
  set 𝓛 : Finset (Finset V) := univ.filter fun Q => IsMaxCl G Q ∧ 4 * (ℓ : ℝ) ≤ 5 * #Q
  set E := (univ ×ˢ univ).filter fun p : V × V => G.Adj p.1 p.2
  set B := (univ ×ˢ univ).filter fun p : V × V => ∃ Q ∈ 𝓛, p.1 ∈ Q ∧ p.2 ∈ Q
  have hB : (#B : ℝ) ≤ 25 * n * ℓ :=
    large_cliques h 𝓛 (fun Q hQ => (mem_filter.1 hQ).2) hℓ4 hμ5 hn2
  have hE : (#E : ℝ) = n * d := by exact_mod_cast card_adj_pairs h
  -- the bound per edge
  have hpt : ∀ p ∈ E, (#((piFinset fun _ : Fin H => nbhd G p.1 ∩ nbhd G p.2).filter
      fun z => us < (#(interU G z) : ℝ)) : ℝ) ≤ c * (ℓ : ℝ) ^ H +
        (if p ∈ B then (ℓ : ℝ) ^ H else 0) := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (mem_filter.1 hp).2
    by_cases hpB : p ∈ B
    · rw [if_pos hpB]
      have h7 : (#((piFinset fun _ : Fin H => nbhd G p.1 ∩ nbhd G p.2).filter
          fun z => us < (#(interU G z) : ℝ)) : ℝ) ≤ (ℓ : ℝ) ^ H := by
        have := card_filter_le (piFinset fun _ : Fin H => nbhd G p.1 ∩ nbhd G p.2)
          fun z => us < (#(interU G z) : ℝ)
        rw [card_piFinset, prod_const, card_univ, Fintype.card_fin,
          card_inter_of_adj h hadj] at this
        exact_mod_cast this
      have : 0 ≤ c * (ℓ : ℝ) ^ H := by positivity
      linarith
    · rw [if_neg hpB, add_zero]
      refine clique_edge HS hμn hadj (fun Q hQ hv hw => ?_) ht hq hq1 htq hk hkH h1 h2 h3 h4 h5
        h6 hus
      by_contra hcon
      push Not at hcon
      exact hpB (mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩,
        Q, mem_filter.2 ⟨mem_univ _, hQ, hcon⟩, hv, hw⟩)
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hE, ← sum_filter]
  have h8 : ∑ p ∈ E.filter (· ∈ B), (ℓ : ℝ) ^ H ≤ 25 * n * ℓ * (ℓ : ℝ) ^ H := by
    rw [sum_const, nsmul_eq_mul]
    have h9 : #(E.filter (· ∈ B)) ≤ #B := card_le_card fun p hp => (mem_filter.1 hp).2
    have h10 : (#(E.filter (· ∈ B)) : ℝ) ≤ #B := by exact_mod_cast h9
    have : (0 : ℝ) ≤ (ℓ : ℝ) ^ H := by positivity
    nlinarith
  nlinarith

end WLUpper
