/-
# Large cliques (proof of Lemma 12.4, first part)

A maximal clique is *large* if it has at least `4λ/5` vertices. Distinct large maximal cliques
share at most one vertex, and if `λ² ≥ 2n` the Cauchy–Schwarz inequality on vertex–clique
incidences bounds their number by `O(n/λ)`. Hence at most `25nλ` ordered pairs of vertices lie in
a common large clique (`large_cliques`).
-/
import SRGLogUpperBound.Outside.Clique12

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- `∑_x deg(x) = ∑_Q |Q|` for a family of sets. -/
theorem sum_deg (𝓛 : Finset (Finset V)) :
    ∑ x, (#(𝓛.filter (x ∈ ·)) : ℝ) = ∑ Q ∈ 𝓛, (#Q : ℝ) := by
  have e1 : ∀ x, (#(𝓛.filter (x ∈ ·)) : ℝ) = ∑ Q ∈ 𝓛, if x ∈ Q then 1 else 0 := by
    intro x; rw [card_filter]; push_cast; rfl
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

/-- `∑_x deg(x)² = ∑_{Q, Q'} |Q ∩ Q'|` for a family of sets. -/
theorem sum_deg_sq (𝓛 : Finset (Finset V)) :
    ∑ x, (#(𝓛.filter (x ∈ ·)) : ℝ) ^ 2 = ∑ Q ∈ 𝓛, ∑ Q' ∈ 𝓛, (#(Q ∩ Q') : ℝ) := by
  have e1 : ∀ x, (#(𝓛.filter (x ∈ ·)) : ℝ) ^ 2 =
      ∑ Q ∈ 𝓛, ∑ Q' ∈ 𝓛, if x ∈ Q ∩ Q' then 1 else 0 := by
    intro x
    have : (#(𝓛.filter (x ∈ ·)) : ℝ) = ∑ Q ∈ 𝓛, if x ∈ Q then 1 else 0 := by
      rw [card_filter]; push_cast; rfl
    rw [this, sq, sum_mul_sum]
    refine sum_congr rfl fun Q _ => sum_congr rfl fun Q' _ => ?_
    simp only [mem_inter]
    split_ifs <;> simp_all
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q' _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

/-- Two distinct large maximal cliques share at most one vertex. -/
theorem large_inter_le_one (h : G.IsSRGWith n d ℓ μ) {Q Q' : Finset V} (hQ : IsMaxCl G Q)
    (hQ' : IsMaxCl G Q') (hne : Q ≠ Q') (h4 : 4 * (ℓ : ℝ) ≤ 5 * #Q) (h4' : 4 * (ℓ : ℝ) ≤ 5 * #Q')
    (hμ : 5 * (μ : ℝ) + 10 < 3 * ℓ) : #(Q ∩ Q') ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
  rw [mem_inter] at hx hy
  have hU : Q ∪ Q' ⊆ insert x (insert y (nbhd G x ∩ nbhd G y)) :=
    union_subset (cl_subset hQ.1 hx.1 hy.1) (cl_subset hQ'.1 hx.2 hy.2)
  have h1 : #(Q ∪ Q') ≤ ℓ + 2 := by
    refine (card_le_card hU).trans ((card_insert_le _ _).trans ?_)
    have := card_insert_le y (nbhd G x ∩ nbhd G y)
    rw [card_inter_of_adj h (hQ.1 x hx.1 y hy.1 hxy)] at this
    omega
  have h2 := card_union_add_card_inter Q Q'
  have h3 := card_maxcl_inter h hQ hQ' hne
  have h1R : (#(Q ∪ Q') : ℝ) ≤ ℓ + 2 := by exact_mod_cast h1
  have h2R : (#(Q ∪ Q') : ℝ) + #(Q ∩ Q') = #Q + #Q' := by exact_mod_cast h2
  have h3R : (#(Q ∩ Q') : ℝ) ≤ μ := by exact_mod_cast h3
  linarith

/-- **Large cliques.** At most `25nλ` ordered pairs lie in a common large maximal clique. -/
theorem large_cliques (h : G.IsSRGWith n d ℓ μ) (𝓛 : Finset (Finset V))
    (hL : ∀ Q ∈ 𝓛, IsMaxCl G Q ∧ 4 * (ℓ : ℝ) ≤ 5 * #Q) (hℓ : 4 ≤ (ℓ : ℝ))
    (hμ : 5 * (μ : ℝ) + 10 < 3 * ℓ) (hn : 2 * (n : ℝ) ≤ (ℓ : ℝ) ^ 2) :
    (#((univ ×ˢ univ).filter fun p : V × V => ∃ Q ∈ 𝓛, p.1 ∈ Q ∧ p.2 ∈ Q) : ℝ) ≤
      25 * n * ℓ := by
  set a : ℝ := (#𝓛 : ℝ) with ha
  set I : ℝ := ∑ Q ∈ 𝓛, (#Q : ℝ) with hI
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  -- each large clique has at most `λ + 2` vertices
  have hsize : ∀ Q ∈ 𝓛, (#Q : ℝ) ≤ ℓ + 2 := by
    intro Q hQ
    obtain ⟨hmax, h4⟩ := hL Q hQ
    have h1 : 1 < #Q := by
      have : (1 : ℝ) < #Q := by linarith
      exact_mod_cast this
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h1
    exact_mod_cast card_cl_le h hmax.1 hx hy hxy
  have hIa : I ≤ (ℓ + 2) * a := by
    rw [hI, ha]
    calc ∑ Q ∈ 𝓛, (#Q : ℝ) ≤ ∑ Q ∈ 𝓛, ((ℓ : ℝ) + 2) := sum_le_sum hsize
      _ = (ℓ + 2) * #𝓛 := by rw [sum_const, nsmul_eq_mul]; ring
  have haI : 4 * ℓ * a ≤ 5 * I := by
    rw [hI, ha, mul_sum]
    calc 4 * (ℓ : ℝ) * #𝓛 = ∑ Q ∈ 𝓛, 4 * (ℓ : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Q ∈ 𝓛, 5 * (#Q : ℝ) := sum_le_sum fun Q hQ => (hL Q hQ).2
  -- `∑ deg² ≤ I + a²`
  have hdeg2 : ∑ x, (#(𝓛.filter (x ∈ ·)) : ℝ) ^ 2 ≤ I + a ^ 2 := by
    rw [sum_deg_sq]
    have hrow : ∀ Q ∈ 𝓛, ∑ Q' ∈ 𝓛, (#(Q ∩ Q') : ℝ) ≤ #Q + a := by
      intro Q hQ
      have hpt : ∀ Q' ∈ 𝓛, (#(Q ∩ Q') : ℝ) ≤ (if Q' = Q then (#Q : ℝ) else 0) + 1 := by
        intro Q' hQ'
        by_cases e : Q' = Q
        · rw [ite_eq_left e, e, inter_self]; linarith
        · rw [ite_eq_right e, zero_add]
          exact_mod_cast large_inter_le_one h (hL Q hQ).1 (hL Q' hQ').1 (Ne.symm e) (hL Q hQ).2
            (hL Q' hQ').2 hμ
      refine (sum_le_sum hpt).trans ?_
      rw [sum_add_distrib, sum_ite_eq' 𝓛 Q, ite_eq_left hQ, sum_const, nsmul_eq_mul, mul_one]
    calc ∑ Q ∈ 𝓛, ∑ Q' ∈ 𝓛, (#(Q ∩ Q') : ℝ) ≤ ∑ Q ∈ 𝓛, ((#Q : ℝ) + a) := sum_le_sum hrow
      _ = I + a ^ 2 := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← hI, ← ha]; ring
  -- Cauchy–Schwarz on incidences
  have hcs : I ^ 2 ≤ n * (I + a ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
      (f := fun x => (#(𝓛.filter (x ∈ ·)) : ℝ))
    rw [card_univ, h.card, sum_deg] at this
    exact this.trans (mul_le_mul_of_nonneg_left hdeg2 (by positivity))
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hI0 : 0 ≤ I := sum_nonneg fun Q _ => Nat.cast_nonneg _
  -- `7λ²a ≤ 50 n (λ + 2)`
  have hkey : 7 * (ℓ : ℝ) ^ 2 * a ≤ 50 * n * (ℓ + 2) := by
    rcases ha0.lt_or_eq with ha0' | ha0'
    · have h1 : 16 * (ℓ : ℝ) ^ 2 * a ^ 2 ≤ 25 * I ^ 2 := by
        have := mul_le_mul haI haI (by positivity) (by linarith)
        nlinarith
      have h2 : 25 * I ^ 2 ≤ 25 * n * (ℓ + 2) * a + 25 * n * a ^ 2 := by
        have : (n : ℝ) * I ≤ n * ((ℓ + 2) * a) := mul_le_mul_of_nonneg_left hIa (by positivity)
        nlinarith
      have h3 : 25 * (n : ℝ) * a ^ 2 ≤ 25 / 2 * (ℓ : ℝ) ^ 2 * a ^ 2 := by
        have := mul_le_mul_of_nonneg_right hn (sq_nonneg a)
        nlinarith
      have h4 : 7 / 2 * (ℓ : ℝ) ^ 2 * a ^ 2 ≤ 25 * n * (ℓ + 2) * a := by linarith
      have e : 7 / 2 * (ℓ : ℝ) ^ 2 * a ^ 2 = (7 * (ℓ : ℝ) ^ 2 * a) * (a / 2) := by ring
      have e' : 25 * (n : ℝ) * (ℓ + 2) * a = (50 * n * (ℓ + 2)) * (a / 2) := by ring
      rw [e, e'] at h4
      exact le_of_mul_le_mul_right h4 (by positivity)
    · rw [← ha0']; simp only [mul_zero]; positivity
  -- the pairs
  have hsub : (univ ×ˢ univ).filter (fun p : V × V => ∃ Q ∈ 𝓛, p.1 ∈ Q ∧ p.2 ∈ Q) ⊆
      𝓛.biUnion fun Q => Q ×ˢ Q := by
    intro p hp
    obtain ⟨Q, hQ, h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_biUnion.2 ⟨Q, hQ, mem_product.2 ⟨h1, h2⟩⟩
  have hcard : (#((univ ×ˢ univ).filter fun p : V × V => ∃ Q ∈ 𝓛, p.1 ∈ Q ∧ p.2 ∈ Q) : ℝ) ≤
      (ℓ + 2) * I := by
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h1R : (#((univ ×ˢ univ).filter fun p : V × V => ∃ Q ∈ 𝓛, p.1 ∈ Q ∧ p.2 ∈ Q) : ℝ) ≤
        ∑ Q ∈ 𝓛, (#(Q ×ˢ Q) : ℝ) := by exact_mod_cast h1
    refine h1R.trans ?_
    rw [hI, mul_sum]
    refine sum_le_sum fun Q hQ => ?_
    rw [card_product]; push_cast
    exact mul_le_mul_of_nonneg_right (hsize Q hQ) (by positivity)
  refine hcard.trans ?_
  -- `(λ+2)² a ≤ 25 n λ` from `7λ²a ≤ 50n(λ+2)` and `(λ+2)³ ≤ 7λ³/2`
  have hcube : 50 * ((ℓ : ℝ) + 2) ^ 3 ≤ 175 * (ℓ : ℝ) ^ 3 := by
    have h2 : (ℓ : ℝ) + 2 ≤ 3 / 2 * ℓ := by linarith
    have h3 : ((ℓ : ℝ) + 2) ^ 3 ≤ (3 / 2 * ℓ) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    nlinarith
  have h1 : (ℓ + 2) * I ≤ (ℓ + 2) ^ 2 * a := by
    have := mul_le_mul_of_nonneg_left hIa (by positivity : (0 : ℝ) ≤ ℓ + 2)
    nlinarith
  have h2 : ((ℓ : ℝ) + 2) ^ 2 * a * (7 * (ℓ : ℝ) ^ 2) ≤ 25 * n * ℓ * (7 * (ℓ : ℝ) ^ 2) := by
    have e : ((ℓ : ℝ) + 2) ^ 2 * a * (7 * (ℓ : ℝ) ^ 2) = ((ℓ : ℝ) + 2) ^ 2 * (7 * ℓ ^ 2 * a) := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ 2)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul_of_nonneg_left hcube hn0
    nlinarith
  exact h1.trans (le_of_mul_le_mul_right h2 (by positivity))

end WLUpper
