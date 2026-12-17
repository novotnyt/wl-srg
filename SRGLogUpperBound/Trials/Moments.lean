import SRGLogUpperBound.Trials.Sets
import SRGLogUpperBound.Outside.Grow12Rec

/-! # Normalising each outcome by its own size

A failed trial is represented by the empty set and contributes zero. Normalising
before averaging lets us use the full distribution of sizes without selecting
a dyadic interval. The matrix `Y` counts membership in the neighbourhood and
`M` counts all witnesses, as needed for the pair criterion.
-/

open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {u R : ℝ} (D : FDist (St V))

noncomputable def A (n : ℕ) (D : FDist (St V)) := aV n D Finset.Nonempty
noncomputable def B (n : ℕ) (D : FDist (St V)) (x y : V) :=
  (n : ℝ)^2 * D.exp fun st => sw st.1 x * sw st.1 y

variable (G) in
noncomputable def M (n d : ℕ) (D : FDist (St V)) (x y : V) :=
  D.exp fun st => rho G n d st.1 x * rho G n d st.1 y

variable (G) in
noncomputable def Y (n d : ℕ) (D : FDist (St V)) (x y : V) :=
  ((n : ℝ) / d)^2 * D.exp fun st =>
    (if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1 then (1 : ℝ) else 0) / (#st.1 : ℝ)^2

def MinSize (s : ℝ) (D : FDist (St V)) :=
  D.AllSupp fun st => st.1.Nonempty → s ≤ (#st.1 : ℝ)

theorem A_eq (x : V) : A n D x = n * D.exp (fun st => sw st.1 x) := by
  unfold A aV wexp
  congr 1
  apply D.exp_congr
  intro st _
  by_cases hx : x ∈ st.1
  · simp [sw, hx, show st.1.Nonempty from ⟨x, hx⟩]
  · simp [sw, hx]

theorem B_nn (x y : V) : 0 ≤ B n D x y :=
  mul_nonneg (sq_nonneg _) (D.exp_nonneg fun _ _ => mul_nonneg (sw_nonneg _ _) (sw_nonneg _ _))

theorem B_sum (x : V) : ∑ y, B n D x y = n * A n D x := by
  unfold B
  rw [← mul_sum, ← D.exp_sum, A_eq, ← mul_assoc, ← sq]
  congr 1
  apply D.exp_congr
  intro st _
  rw [← mul_sum]
  rcases st.1.eq_empty_or_nonempty with h | h
  · simp [h, sw]
  · rw [sum_sw _ h, mul_one]

theorem B_diag {s : ℝ} (hs : 0 < s) (hD : MinSize s D) (x : V) :
    B n D x x ≤ n * A n D x / s := by
  rw [B, A_eq, ← mul_assoc, ← sq, mul_div_assoc, div_eq_mul_one_div, ← D.exp_mul_right]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply D.exp_mono
  intro st hst
  refine mul_le_mul_of_nonneg_left ?_ (sw_nonneg _ _)
  unfold sw
  split_ifs with h
  · exact one_div_le_one_div_of_le hs (hD st hst ⟨x,h⟩)
  · positivity

theorem M_eq (hd : 0 < d) (x y : V) :
    M G n d D x y = 1 / (d : ℝ)^2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B n D z w := by
  unfold M B
  simp_rw [← mul_sum]
  rw [exp_rho_mul hd, div_pow]
  ring

theorem Y_nn (x y : V) : 0 ≤ Y G n d D x y :=
  mul_nonneg (sq_nonneg _) (D.exp_nonneg fun _ _ => by split_ifs <;> positivity)

theorem Y_le (hd : 0 < d) (x y : V) : Y G n d D x y ≤ M G n d D x y := by
  unfold Y M
  rw [exp_rho_mul hd]
  simp_rw [← D.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine D.exp_mono fun st _ => ?_
  refine le_trans (div_le_div_of_nonneg_right (ind_nbhdSet₂_le x y st.1) (sq_nonneg _)) ?_
  simp_rw [sum_div]
  refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  unfold sw
  split_ifs <;> simp [sq] <;> tauto

theorem Y_bound (x y : V) : Y G n d D x y ≤ ((n : ℝ)/d)^2 := by
  refine mul_le_of_le_one_right (sq_nonneg _) (D.exp_le_const fun st _ => ?_)
  split_ifs with h
  · have hs : (1 : ℝ) ≤ #st.1 := by
      obtain ⟨w, hw, -⟩ := mem_nbhdSet.mp h.1
      exact_mod_cast card_pos.mpr (show st.1.Nonempty from ⟨w, hw⟩)
    exact div_le_one_of_le₀ (one_le_pow₀ hs) (sq_nonneg _)
  · simp

theorem smooth (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ u R 8) (hn : 0 < n)
    (hd : 0 < d) (hA : ∀ x, A n D x ≤ 2) (x y : V) :
    1 / (d : ℝ)^2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Y G n d D z w ≤ 714 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrow (z : V) : ∑ w, B n D z w ≤ n * (2 : ℝ) := by
    rw [B_sum]
    exact mul_le_mul_of_nonneg_left (hA _) (by positivity)
  have hc := smooth_core h hP hn hd (B n D) (B_nn D) hrow (E := 2)
    (fun w => by
      rw [show (fun z => B n D z w) = B n D w by funext z; simp [B, mul_comm]]
      exact hrow w)
    (fun z w => (single_le_sum (f := B n D z) (fun w _ => B_nn D z w) (mem_univ w)).trans
      (hrow z)) x y
  have hh := sum_le_sum (s := nbhd G x) fun z _ =>
    sum_le_sum (s := nbhd G y) fun w _ => (Y_le (G := G) (n := n) D hd z w).trans_eq (M_eq D hd z w)
  simp_rw [← mul_sum] at hh
  rw [sum_nbhd4 hd] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / (d : ℝ)^2)).trans ?_
  rw [← mul_assoc, ← mul_assoc, show 1 / (d : ℝ)^2 * (1 / (d : ℝ)^2) * d^4 = 1 by field_simp, one_mul]
  linarith

theorem mean (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ u R 8) (hn : 0 < n)
    (hd : 0 < d) (hs : MinSize R D) : eSum G (Y G n d D) / (n * d) ≤ 261 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : eSum G (Y G n d D) = ((n : ℝ) / d)^2 * D.exp (fun st =>
      (eST G (nbhdSet G st.1) (nbhdSet G st.1) : ℝ) / (#st.1 : ℝ)^2) := by
    unfold eSum Y
    simp_rw [← mul_sum, ← D.exp_sum]
    congr 1
    refine D.exp_congr fun st _ => ?_
    simp_rw [← sum_div]
    rw [sum_nbhd_ind]
  rw [he, div_le_iff₀ (by positivity), ← D.exp_mul_left]
  refine D.exp_le_const fun st hst => ?_
  rcases st.1.eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty, Nat.cast_zero, zero_pow (by decide), div_zero, mul_zero]; positivity
  have hc : (0 : ℝ) < #st.1 := by exact_mod_cast h0.card_pos
  have hl : (ℓ : ℝ) ≤ 2 * #st.1 * ((d : ℝ)^2 / n) :=
    hP.lam_le.trans (mul_le_mul_of_nonneg_right (by linarith [hs st hst h0]) (by positivity))
  have hh := eST_nbhdSet_le' h hP hn hd st.1
  have hup : (eST G (nbhdSet G st.1) (nbhdSet G st.1) : ℝ) ≤
      (#st.1 : ℝ)^2 * (261 * d * ((d : ℝ)^2 / n)) := by
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (#st.1 : ℝ) * d by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hup
    (sq_nonneg _)) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

theorem Y_sing [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ u R 8)
    (hd : 0 < d) {x y : V} (hne : x ≠ y) : Y G n d (singD V) x y ≤ 1 + 2 * R := by
  have h' := yV_singD_le h hP hd (fun _ => True) hne
  simpa [Y, yV, wexp, singD, FDist.exp_map] using h'

end WLUpper.Trial
