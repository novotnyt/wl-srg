import SRGLogUpperBound.Comparable.Main
import SRGLogUpperBound.Geometric

/-! # Reduction to the sparse case

Connectivity of a graph and its complement gives the strict inequalities on
the parameters. Complementation allows us to work with degree at most half
the order.
-/

open WL Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- The complement of a primitive strongly regular graph is primitive. -/
theorem compl_primitive (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d) :
    Gᶜ ≠ ⊤ ∧ 0 < n - (2 * d - ℓ) ∧ n - (2 * d - ℓ) < n - d - 1 := by
  have hl := h.lam_add_two_le hG hμ
  have hn := h.add_two_le_card hG
  have hp := param_identity G h (by omega)
  have hb : d - ℓ - 1 < n - d - 1 := by
    by_contra hb
    push Not at hb
    have h1 : (n - d - 1) * μ ≤ (d - ℓ - 1) * μ := Nat.mul_le_mul_right _ hb
    have h2 : (d - ℓ - 1) * μ < (d - ℓ - 1) * d := (Nat.mul_lt_mul_left (by omega)).2 hμd
    have h3 : d * (d - ℓ - 1) = (d - ℓ - 1) * d := Nat.mul_comm _ _
    omega
  refine ⟨fun hc => ?_, by omega, by omega⟩
  have hV : 0 < Fintype.card V := by rw [h.card]; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hV
  have hdeg : 0 < G.degree v := by rw [h.regular v]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  rw [SimpleGraph.mem_neighborFinset] at hw
  have hvw : Gᶜ.Adj v w := by rw [hc]; exact hw.ne
  exact ((SimpleGraph.compl_adj G v w).1 hvw).2 hw

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem cliqueUnion_top (hc : G.Connected) (hu : SimpleGraph.IsCliqueUnion G) : G = ⊤ := by
  classical
  refine top_unique fun x y hxy => ?_
  have hr : Relation.ReflTransGen G.Adj x y :=
    (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc x y)
  have he : x = y ∨ G.Adj x y := by
    clear hxy
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ ha ih => exact (SimpleGraph.cliqueSetoid G hu).iseqv.trans ih (Or.inr ha)
  exact he.resolve_left hxy.ne

/-- Conversion from the definition of primitive in the introduction to the
parameter hypotheses in Section 2, for graphs of order at least two. -/
theorem primitive_parameters (h : G.IsSRGWith n d ℓ μ) (hn : 2 ≤ n)
    (hc : G.Connected) (hc' : Gᶜ.Connected) : G ≠ ⊤ ∧ 0 < μ ∧ μ < d := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card]; omega)
  have hG : G ≠ ⊤ := by
    intro he
    rw [he, compl_top] at hc'
    exact SimpleGraph.not_preconnected_bot hc'.preconnected
  have hμ : 0 < μ := Nat.pos_of_ne_zero fun he =>
    hG (cliqueUnion_top hc (h.cliqueUnion_of_mu_eq_zero he))
  refine ⟨hG, hμ, lt_of_le_of_ne (h.mu_le hG) fun he => ?_⟩
  have ht := cliqueUnion_top hc' (h.cliqueUnion_compl_of_mu_eq_k he)
  have hb : G = ⊥ := by simpa using congrArg (fun H : SimpleGraph V => Hᶜ) ht
  rw [hb] at hc
  exact SimpleGraph.not_preconnected_bot hc.preconnected

/-- On a graph with at most one vertex, the empty set suffices. -/
theorem discrete_empty_of_small (h : G.IsSRGWith n d ℓ μ) (hn : n < 2) :
    Discrete G ∅ := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by rw [h.card]; omega)
  exact fun v w _ => Subsingleton.elim v w

end WLUpper
