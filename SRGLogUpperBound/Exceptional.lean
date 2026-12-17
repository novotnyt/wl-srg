import SRG.Trivial
import SRG.EigenvalueTwo
import SRGLogUpperBound.GeometricCase.Blocks

/-! # The exceptions in Theorem 1.3

A triangular graph is the intersection graph of the two-element subsets of a finite set.
A square lattice graph is the rook graph of a square grid.
-/

open WL

namespace WLUpper

/-- `G` is a triangular graph `T(q) = L(K_q)` or a square lattice graph `L(K_{q,q})`. -/
def IsTriOrLattice {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ q : ℕ, Nonempty (G ≃g WL.triGraph (Fin q)) ∨ Nonempty (G ≃g WL.rookGraph (Fin q))

theorem one_le_logb_nat {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)),
    Real.rpow_one]
  exact_mod_cast hn

/-! ### Isomorphisms and complements -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `Gᶜᶜ ≅ G`. -/
def complComplIso (G : SimpleGraph V) : Gᶜᶜ ≃g G where
  toEquiv := Equiv.refl V
  map_rel_iff' := by simp

/-! ### The exceptional graphs -/

/-- The square lattice graph is functorial in bijections. -/
def rookGraphCongr {Q Q' : Type*} (e : Q ≃ Q') : WL.rookGraph Q ≃g WL.rookGraph Q' where
  toEquiv := e.prodCongr e
  map_rel_iff' {x y} := by
    simp only [Equiv.prodCongr_apply, WL.rookGraph_adj, ne_eq, Prod.ext_iff, Prod.map_fst,
      Prod.map_snd, EmbeddingLike.apply_eq_iff_eq]

variable {n d ℓ μ : ℕ}

/-- The two possible families have distinct non-adjacent codegrees. Within
each family the order determines the size of the underlying set. -/
private def Shape (G : SimpleGraph V) (n μ : ℕ) : Prop :=
  (μ = 2 ∧ ∃ q : ℕ, n = q * q ∧ Nonempty (G ≃g WL.rookGraph (Fin q))) ∨
  (μ = 4 ∧ ∃ q : ℕ, 2 < q ∧ n * 2 = q * (q - 1) ∧ Nonempty (G ≃g WL.triGraph (Fin q)))

private theorem shape_of_two (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hμd : μ < d) (he : srgEigS d ℓ μ = -(2 : ℝ))
    (hgeo : 3 * 2 * μ < ℓ) : Shape G n μ := by
  rcases KLMP.klmp V G n d ℓ μ 2 h hG hμ hμd le_rfl (by simpa using he) hgeo with
    ⟨Q, _, _, A, ⟨e⟩⟩ | ⟨P, L, _, _, _, _, D, ⟨e⟩⟩
  · have hμ' := (Geo.net_parameters (m := 2) A e h hG hμd).1
    refine Or.inl ⟨hμ', Fintype.card Q, ?_, ⟨e.trans
      (A.rookIso.symm.trans (rookGraphCongr (Fintype.equivFin Q)))⟩⟩
    rw [← h.card, Fintype.card_congr e.toEquiv, Fintype.card_prod]
  · obtain ⟨hv, hμ', -⟩ := Geo.steiner_parameters le_rfl D e h hG hμd
    refine Or.inr ⟨hμ', Fintype.card P, hv, ?_, ⟨e.trans
      (D.triIso.trans (WL.triGraphCongr (Fintype.equivFin P)))⟩⟩
    rw [← h.card, Fintype.card_congr e.toEquiv, D.card_lines_mul le_rfl]
    simp [SteinerSystem.r]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem Shape.iso {W : Type} {H : SimpleGraph W} (hg : Shape G n μ) (hh : Shape H n μ) :
    Nonempty (G ≃g H) := by
  rcases hg with ⟨h, q, hq, ⟨e⟩⟩ | ⟨h, q, hq, hqn, ⟨e⟩⟩ <;>
    rcases hh with ⟨h', p, hp, ⟨f⟩⟩ | ⟨h', p, hp, hpn, ⟨f⟩⟩
  · obtain rfl : q = p := by nlinarith
    exact ⟨e.trans f.symm⟩
  · omega
  · omega
  · have h1 : q * (q - 1) + q = q * q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : p * (p - 1) + p = p * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    obtain rfl : q = p := by
      rcases lt_trichotomy q p with hlt | he | hgt
      · nlinarith
      · exact he
      · nlinarith
    exact ⟨e.trans f.symm⟩

/-- Proposition 4.2. In the geometric range with least eigenvalue −2,
the graph belongs to one of the exceptional families and 2-WL identifies it. -/
theorem geometric_two (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hμd : μ < d) (he : srgEigS d ℓ μ = -(2 : ℝ))
    (hgeo : 3 * 2 * μ < ℓ) : IsTriOrLattice G ∧ Identifies 2 G := by
  have hs := shape_of_two h hG hμ hμd he hgeo
  constructor
  · rcases hs with ⟨-, q, -, e⟩ | ⟨-, q, -, -, e⟩
    · exact ⟨q, Or.inr e⟩
    · exact ⟨q, Or.inl e⟩
  · intro W _ _ H _ hind
    have hH : H ≠ ⊤ := by
      obtain ⟨a, b, hab, hn⟩ := SimpleGraph.IsSRGWith.exists_ne_not_adj_of_ne_top hG
      obtain ⟨x, y, heq, hadj, -⟩ := exists_pair_of_indist hind.symm a b
      intro ht
      exact hn (hadj.mp (by rw [ht]; exact fun he => hab (heq.mp he)))
    exact hs.iso (shape_of_two (h.of_indist hind) hH hμ hμd he hgeo)

end WLUpper
