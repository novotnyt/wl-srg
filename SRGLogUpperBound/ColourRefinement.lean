import SRGLogUpperBound.CaseSplit
import SRGLogUpperBound.Sparse.ColourRefinement

/-! # The colour-refinement assertion of Theorem 1.3

The reduction uses ordinary colour refinement throughout. The geometric case
is Proposition 4.8 and applies to both families given by KLMP.
-/

open Finset WLUpper

namespace SRGLogUpperBound

/-- Theorem 1.3 (`thm:base`) of `wl-srg-version5.tex`. All conclusions refer to the same set
and constant. Primitivity means connectivity of both the graph and its complement. -/
def ColourRefinementBound : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → G.Connected → Gᶜ.Connected →
    ¬ IsTriOrLattice G → ¬ IsTriOrLattice Gᶜ →
    ∃ S : Finset V, (S.card : ℝ) ≤ C * Real.logb 2 n ∧ CR.Discrete G (indivCol S) ∧
      (∀ σ : G ≃g G, (∀ v ∈ S, σ v = v) → σ = RelIso.refl _) ∧
      (Nat.card (G ≃g G) : ℝ) ≤ (n : ℝ) ^ (C * Real.logb 2 n)

/-- The part of the non-geometric case with `8μ < λ ≤ 3mμ`. -/
def SparseColourRefinement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d ℓ μ m : ℕ), SparseRange G n d ℓ μ m →
    ∃ S : Finset V, (#S : ℝ) ≤ C * (Real.logb 2 n + 1) ∧ Discrete G S

/-- For sufficiently large graphs it remains to handle large excess outside
the balanced interval, excluding the part that admits rescaling. -/
def OutsideColourRefinement : Prop :=
  ∃ (b ε C : ℝ) (N : ℕ), 1 ≤ b ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ m : ℕ), SparseRange G n d ℓ μ m → N ≤ n →
      (m : ℝ) ^ ((1 : ℝ) / 12) < edgeExcess d μ m →
      (b * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n ∨
        ((d : ℝ) ^ 2 / n < (m : ℝ) ^ 2 / b ∧ (d : ℝ) * μ / n < ε)) →
      ∃ S : Finset V, (#S : ℝ) ≤ C * (Real.logb 2 n + 1) ∧ Discrete G S

theorem sparse_colour_refinement_of_outside (hs : SmallExcessAdm) (hb : BalancedAdm)
    (ho : OutsideColourRefinement) : SparseColourRefinement := by
  obtain ⟨b, ε, C, N, hb₁, hε, hC, ho⟩ := ho
  obtain ⟨A, hA, ha⟩ := discrete_of_covered_pair hs hb (le_max_left 8 ε⁻¹) hb₁
  let M := N + (2048 * 45 ^ 8 + 1) + ⌈ε⁻¹ ^ 5⌉₊
  refine ⟨A + C + M, by positivity, fun V _ _ G _ n d ℓ μ m H => ?_⟩
  have hlog := logb_nonneg_nat n
  by_cases hn : n < M
  · refine ⟨univ, ?_, fun v w h => (crp_indiv (mem_univ v) h).symm⟩
    rw [card_univ, H.srg.card]
    nlinarith [show (n : ℝ) ≤ M by exact_mod_cast hn.le, Nat.cast_nonneg (α := ℝ) M]
  unfold M at hn
  by_cases hout : (m : ℝ) ^ ((1 : ℝ) / 12) < edgeExcess d μ m ∧
      (b * (m : ℝ) ^ 2 < (d : ℝ) ^ 2 / n ∨
        ((d : ℝ) ^ 2 / n < (m : ℝ) ^ 2 / b ∧ (d : ℝ) * μ / n < ε))
  · obtain ⟨S, hS, hd⟩ := ho V G n d ℓ μ m H (by omega) hout.1 hout.2
    exact ⟨S, hS.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (by linarith)), hd⟩
  suffices hh : ∃ u R, SparsePair G n d ℓ μ u R (max 8 ε⁻¹) ∧ CoveredPair n d b u R by
    obtain ⟨u, R, hP, hcov⟩ := hh
    obtain ⟨S, hS, hd⟩ := ha V G n d ℓ μ m u R H hP hcov
    exact ⟨S, hS.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (by linarith)), hd⟩
  have hp := (H.sparsePair (by omega)).mono (by norm_num) (le_max_left 8 ε⁻¹)
  rcases le_or_gt (edgeExcess d μ m) ((m : ℝ) ^ ((1 : ℝ) / 12)) with he | he
  · exact ⟨_, _, hp, Or.inl he⟩
  have hu := le_of_not_gt (fun h => hout ⟨he, Or.inl h⟩)
  rcases le_or_gt ((m : ℝ) ^ 2 / b) ((d : ℝ) ^ 2 / n) with hl | hl
  · exact ⟨_, _, hp, Or.inr ⟨hl, hu⟩⟩
  have hdμ := le_of_not_gt (fun h => hout ⟨he, Or.inr ⟨hl, h⟩⟩)
  have hc : ε⁻¹ ^ 5 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈ε⁻¹ ^ 5⌉₊ ≤ n by omega))
  have hr := H.rescale (hl.trans_le (div_le_self (by positivity) hb₁)) hε hdμ hc
  refine ⟨_, _, hr, Or.inr ?_⟩
  rw [rescaleU_sq (by omega)]
  exact ⟨div_le_self (by positivity) hb₁, le_mul_of_one_le_left (by positivity) hb₁⟩

open WL

/-- A uniform logarithmic upper bound on the size of an individualising set,
allowing the two exceptional families. -/
def HalfBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → G ≠ ⊤ → 0 < μ → μ < d →
    2 * d + 1 ≤ n → (IsTriOrLattice G ∧ Identifies 2 G) ∨
      ∃ S : Finset V, (#S : ℝ) ≤ C * (Real.logb 2 n + 1) ∧ Discrete G S

theorem half_discrete (hp : SparseColourRefinement) : HalfBound := by
  obtain ⟨Cp, hCp, hp⟩ := hp
  let C := (2 : ℝ) ^ 24 + Cp
  refine ⟨C, by unfold C; positivity, fun V _ _ G _ n d ℓ μ h hG hμ hμd hn => ?_⟩
  have hlog := logb_nonneg_nat n
  have hC : (2 : ℝ) ^ 24 ≤ C := by unfold C; linarith
  by_cases hcmp : ℓ ≤ 8 * μ
  · obtain ⟨S, hS, hd⟩ := comparable_discrete h hG hμ hμd hn hcmp
    refine Or.inr ⟨S, hS.trans ?_, hd⟩
    simp only [lg, Nat.cast_add, Nat.cast_one]
    nlinarith [natLog_le_logb n]
  push Not at hcmp
  obtain ⟨m, hm, he⟩ := h.exists_eq_neg_of_isSquare hG hμ hμd
    (isSquare_of_mu_lt h hG hμ hμd (by omega))
  rcases le_or_gt ℓ (3 * m * μ) with hsp | hgeo
  · obtain ⟨S, hS, hd⟩ := hp V G n d ℓ μ m ⟨h, hG, hμ, hμd, hn, hm, he, hcmp, hsp⟩
    exact Or.inr ⟨S, hS.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by linarith)), hd⟩
  rcases Nat.lt_or_ge m 3 with h2 | h3
  · obtain rfl : m = 2 := by omega
    exact Or.inl (geometric_two h hG hμ hμd (by simpa using he) hgeo)
  obtain ⟨S, hS, hd⟩ := geometric_discrete h hG hμ hμd h3 he hgeo
  exact Or.inr ⟨S, hS.trans (mul_le_mul_of_nonneg_right hC (by linarith)), hd⟩

/-- Passing to the complement removes the restriction on the degree. -/
theorem primitive_bound (hhalf : HalfBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → G ≠ ⊤ → 0 < μ → μ < d →
      ((IsTriOrLattice G ∨ IsTriOrLattice Gᶜ) ∧ Identifies 2 G) ∨
        ∃ S : Finset V, (#S : ℝ) ≤ C * Real.logb 2 n ∧ Discrete G S := by
  obtain ⟨C, hc, hC⟩ := hhalf
  refine ⟨2 * C, by positivity, fun V _ _ G _ n d ℓ μ h hG hμ hμd => ?_⟩
  have hlog := one_le_logb_nat (by have := h.add_two_le_card hG; omega : 2 ≤ n)
  have hle : C * (Real.logb 2 n + 1) ≤ 2 * C * Real.logb 2 n := by nlinarith
  by_cases hn : 2 * d + 1 ≤ n
  · rcases hC V G n d ℓ μ h hG hμ hμd hn with hex | ⟨S,hS,hd⟩
    · exact Or.inl ⟨Or.inl hex.1, hex.2⟩
    · exact Or.inr ⟨S,hS.trans hle,hd⟩
  · obtain ⟨hG', hμ', hμd'⟩ := compl_primitive h hG hμ hμd
    rcases hC V Gᶜ n _ _ _ h.compl hG' hμ' hμd' (by omega) with hex |
      ⟨S,hS,hd⟩
    · exact Or.inl ⟨Or.inr hex.1, (hex.2.compl le_rfl).of_iso (complComplIso G)⟩
    · exact Or.inr ⟨S,hS.trans hle,discrete_compl.mp hd⟩

/-- Incorporate the imprimitive graphs and the exceptions. -/
theorem upper_bound (hb : HalfBound) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ : ℕ), G.IsSRGWith n d ℓ μ → 2 ≤ n → (WL.dim G : ℝ) ≤ C * Real.logb 2 n := by
  obtain ⟨C, hc, hC⟩ := primitive_bound hb
  refine ⟨C + 2, fun V _ _ G _ n d ℓ μ h hn => ?_⟩
  have hlog := one_le_logb_nat hn
  have small : ∀ {k : ℕ}, Identifies k G → k ≤ 2 →
      (WL.dim G : ℝ) ≤ (C + 2) * Real.logb 2 n := by
    intro k hi hk
    have hdim : (WL.dim G : ℝ) ≤ 2 := by exact_mod_cast (dim_le hi).trans hk
    nlinarith
  by_cases htriv : G = ⊤ ∨ μ = 0 ∨ μ = d
  · rcases htriv with ht | h0 | hd
    · exact small (h.identifies_two_of_top ht) (by decide)
    · exact small (h.identifies_two_of_mu_eq_zero h0) (by decide)
    · exact small (h.identifies_two_of_mu_eq_k hd) (by decide)
  push Not at htriv
  obtain ⟨hG, hμ, hμd⟩ := htriv
  rcases hC V G n d ℓ μ h hG (Nat.pos_of_ne_zero hμ) (lt_of_le_of_ne (h.mu_le hG) hμd)
      with ⟨-, hi⟩ | ⟨S, hS, hd⟩
  · exact small hi le_rfl
  obtain ⟨s, hs⟩ := exists_enum S
  have hir := irDiscrete_of_crp (G := G) (k := 2) le_rfl s (by rw [hs]; exact hd)
  have hdim : (WL.dim G : ℝ) ≤ (#S : ℝ) + 2 :=
    by exact_mod_cast dim_le (identifies_of_irDiscrete le_rfl s hir)
  linarith

/-- The same discrete colouring supplies a base and the group order estimate. -/
theorem colour_refinement_bound_of_sparse (hp : SparseColourRefinement) : ColourRefinementBound := by
  obtain ⟨C, hc, hC⟩ := primitive_bound (half_discrete hp)
  refine ⟨C, fun V _ _ G _ n d ℓ μ h hconn hconn' hT hT' => ?_⟩
  have hn : 1 ≤ n := h.card ▸ Fintype.card_pos_iff.mpr hconn.nonempty
  suffices hs : ∃ S : Finset V, (S.card : ℝ) ≤ C * Real.logb 2 n ∧ Discrete G S by
    obtain ⟨S, hS, hd⟩ := hs
    have hb : IsBase G S := hd.eq_refl
    exact ⟨S,hS,hd.cr,hb,hb.card_aut_le_rpow h.card hn hS⟩
  rcases lt_or_ge n 2 with hs | hs
  · exact ⟨∅, by simp [mul_nonneg hc (logb_nonneg_nat n)], discrete_empty_of_small h hs⟩
  obtain ⟨hG, hμ, hμd⟩ := primitive_parameters h hs hconn hconn'
  rcases hC V G n d ℓ μ h hG hμ hμd with ⟨(he | he), -⟩ | hdisc
  · exact absurd he hT
  · exact absurd he hT'
  · exact hdisc

end SRGLogUpperBound
