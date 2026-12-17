import SRGLogUpperBound.Automorphisms
import SRGLogUpperBound.Params
import SRGLogUpperBound.GeometricCase.Trial
import KLMP.MainTheorem

/-! # The geometric range

KLMP reduces this range to nets and Steiner designs. For `m = 2` these give the
two exceptional families. For `m ≥ 3` we use the same point tests for both families.
-/

open Finset

namespace WLUpper

open WL

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

theorem logb_nonneg_nat (n : ℕ) : 0 ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

theorem natLog_le_logb (n : ℕ) : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'

/-- Colour refinement is invariant under relabelling. -/
theorem Discrete.of_iso {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {S : Finset V} (hd : Discrete G S) (e : G ≃g H) :
    Discrete H (S.image e) := by
  let ψ := Quotient.mk (crp H (S.image e))
  have he : Equit G S (ψ ∘ e) := by
    refine ⟨fun u hu v h => e.injective ((equit_crp H _).indiv (e u)
      (mem_image_of_mem e hu) (e v) h), fun v w hvw => ?_⟩
    have hn : ∀ x, nbhd H (e x) = (nbhd G x).map e.toEquiv.toEmbedding := by
      intro x
      ext y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [mem_nbhd, e.map_adj_iff, mem_map]
      refine ⟨fun h => ⟨y, (mem_nbhd G).2 h, rfl⟩, ?_⟩
      rintro ⟨z, hz, he⟩
      obtain rfl : z = y := e.injective he
      exact (mem_nbhd G).1 hz
    have h := (equit_crp H (S.image e)).nbr (e v) (e w) hvw
    rw [hn, hn, map_val, map_val, Multiset.map_map, Multiset.map_map] at h
    exact h
  intro v w
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨w, rfl⟩ := e.surjective w
  exact fun hvw => congrArg e (hd v w (crp_of_equit he (Quotient.sound hvw)))

/-- Proposition 4.8 of `wl-srg-version5.tex`. The point trial works for nets
and for every block size at least three in the Steiner case. -/
theorem geometric_discrete (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hμd : μ < d) {m : ℕ} (hm : 3 ≤ m)
    (hsm : srgEigS d ℓ μ = -(m : ℝ)) (hgeo : 3 * m * μ < ℓ) :
    ∃ S : Finset V, (#S : ℝ) ≤ 2 ^ 24 * (Real.logb 2 n + 1) ∧ Discrete G S := by
  have move (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (e : G ≃g H) (hW : ∃ S : Finset W, (#S : ℝ) ≤ ProgressHyp.coeff 3 3 *
        (Real.logb 2 (Fintype.card W) + 1) ∧ Discrete H S) :
      ∃ S : Finset V, (#S : ℝ) ≤ 2 ^ 24 * (Real.logb 2 n + 1) ∧ Discrete G S := by
    obtain ⟨S, hS, hd⟩ := hW
    rw [← Fintype.card_congr e.toEquiv, h.card] at hS
    refine ⟨_, ?_, hd.of_iso e.symm⟩
    exact (Nat.cast_le.mpr card_image_le).trans (hS.trans
      (mul_le_mul_of_nonneg_right (by norm_num [ProgressHyp.coeff])
        (by linarith [logb_nonneg_nat n])))
  rcases KLMP.klmp V G n d ℓ μ m h hG hμ hμd (by omega) hsm hgeo with
    ⟨Q, _, _, A, ⟨e⟩⟩ | ⟨P, L, _, _, _, _, D, ⟨e⟩⟩
  · have hq := Geo.net_card_ge hm A e h hG hμd hgeo
    apply move _ _ e
    apply (Geo.netGeom A).discrete (by omega)
    · rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)]
    · simp [mul_comm]
    · rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · simp [Fintype.card_prod]; ring
  · obtain ⟨hv, hr⟩ := Geo.steiner_r_ge hm D e h hG hμd hgeo
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
    have he := D.card_lines_through (by omega) p
    rw [D.card_lines_through_eq_r (by omega)] at he
    apply move _ _ e
    apply (Geo.steinerGeom (by omega) D).discrete hm hr _ _ (D.card_lines_mul (by omega))
    · have hmul : D.r * m = D.r * (m-1) + D.r := by
        exact (congrArg (fun k => D.r * k) (Nat.sub_add_cancel (show 1 ≤ m by omega)).symm).trans (by rw [Nat.mul_add, Nat.mul_one])
      omega
    · omega

end WLUpper
