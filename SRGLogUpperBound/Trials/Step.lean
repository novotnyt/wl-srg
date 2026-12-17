import SRGLogUpperBound.Trials.Moments

/-! # The pair estimate for one growth step

Intersect the neighbourhood of the current set with a union of random
common neighbourhoods. We use the existing size-weighted law and keep its
growth window. The lower endpoint allows a second division by the new size.
-/

open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n d ℓ μ e j : ℕ} {u K R g : ℝ} (D : FDist (St V))

variable (G) in
noncomputable def step (n d e j : ℕ) (K R : ℝ) :=
  kStep G n d e j (fun _ => win (gH n d e j) K R) 0

/-- Fixed data of the random intersection. -/
structure Growth (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ e j : ℕ)
    (u K R g : ℝ) : Prop where
  graph : G.IsSRGWith n d ℓ μ
  pair : SparsePair G n d ℓ μ u R 8
  hn : 0 < n
  hd : 0 < d
  hdn : d ≤ n
  hj : 1 ≤ j
  hq : (j : ℝ) * ((d : ℝ) / n) ^ e ≤ 1
  hβ : ((ℓ : ℝ) / d) ^ e * ((d : ℝ) ^ 2 / n) ≤ 2
  hK : 1 ≤ K
  hg : 2 ≤ g
  he : g = gH n d e j / K
  hk : (1 + cEH 8) / K = 1 / 4

namespace Growth

variable (H : Growth G n d ℓ μ e j u K R g)
include H

omit [DecidableEq V] [Nonempty V] in
theorem gpos : 0 < g := by linarith [H.hg]
omit [DecidableEq V] [Nonempty V] in
theorem Kpos : 0 < K := by linarith [H.hK]
omit [DecidableEq V] [Nonempty V] in
theorem eq : gH n d e j = K * g := by rw [H.he, mul_div_cancel₀ _ H.Kpos.ne']
omit [DecidableEq V] [Nonempty V] in
theorem gamma : 1 ≤ gH n d e j := by rw [H.eq]; nlinarith [H.hK,H.hg]
omit [DecidableEq V] [Nonempty V] in
theorem pos : 0 < gH n d e j := zero_lt_one.trans_le H.gamma

theorem size {st st' : St V} (hs : 0 < (step G n d e j K R st).w st') (h : st'.1.Nonempty) :
    g * #st.1 ≤ #st'.1 ∧ (#st'.1 : ℝ) ≤ K * (K * g * #st.1 + R) := by
  have hw := (kStep_supp hs).resolve_left h.ne_empty
  change win (gH n d e j) K R st.1 st'.1 at hw
  exact ⟨by rw [H.he, div_mul_eq_mul_div]; exact hw.1, by rw [← H.eq]; exact hw.2⟩

omit H in
theorem alive {st st' : St V} (hs : 0 < (step G n d e j K R st).w st') (h : st'.1.Nonempty) :
    st.1.Nonempty := by
  by_contra hn
  exact h.ne_empty (kStep_dead (fun _ => win (gH n d e j) K R) 0
    (not_nonempty_iff_eq_empty.mp hn) st' hs)

theorem point (x : V) :
    A n (D.bind (step G n d e j K R)) x ≤ Pop G d (A n D) x := by
  have hh := aV_le (n := n) H.hd H.pos (hJ_hp H.graph H.hd)
    (kStep_gle H.graph H.hd H.pos (fun _ => win (gH n d e j) K R) 0 D
      (E := Finset.Nonempty) (E' := Finset.Nonempty)
      (fun st hst st' hs h => hst (alive hs h)) (fun _ h => h)) x
  rw [div_one, one_mul] at hh
  exact hh

private theorem local_pair (st : St V) (x y : V) :
    let p := (hZ V e j).prob fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω
    (step G n d e j K R st).exp (fun a => sw a.1 x * sw a.1 y) ≤
      p / (g * gH n d e j) * ((if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1
        then 1 else 0) / (#st.1 : ℝ)^2) := by
  classical
  intro p
  let f (T : Finset V) : ℝ := if x ∈ T ∧ y ∈ T then 1 else 0
  have hg := H.gpos
  have hγ := H.pos
  have hn : 0 ≤ 1 / (g * (#st.1 : ℝ)) := by positivity
  have hh := kStep_le H.graph H.hd H.pos (fun _ => win (gH n d e j) K R) 0 st f
    (fun U => by unfold f; split <;> norm_num) (by simp [f])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh hn).trans ?_)
  · rw [← FDist.exp_mul_left]
    refine FDist.exp_mono _ fun a ha => ?_
    unfold sw f
    by_cases h : x ∈ a.1 ∧ y ∈ a.1
    · simp only [h.1, h.2, and_self, ite_true]
      have h' : a.1.Nonempty := ⟨x, h.1⟩
      have hc : (0 : ℝ) < #st.1 := by exact_mod_cast (alive ha h').card_pos
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (H.size ha h').1) (by positivity)
    · unfold step at ha
      split_ifs <;> simp_all only [zero_div, mul_zero, zero_mul] <;> tauto
  · have he : (hZ V e j).exp (fun ω => f (nbhdSet G st.1 ∩ hJ G ω)) =
        (if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1 then (1:ℝ) else 0) * p := by
      unfold p
      rw [FDist.prob_eq_exp, ← FDist.exp_mul_left]
      exact FDist.exp_congr _ fun ω _ => by
        simp only [f, mem_inter]
        split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto
    rw [he]
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

theorem pair_step {x y : V} (hxy : x ≠ y) :
    B n (D.bind (step G n d e j K R)) x y ≤
      (8 * K + 4 / g * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0)) * Y G n d D x y := by
  let p := (hZ V e j).prob fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω
  let c := 8 * K + 4 / g * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0)
  have hg := H.gpos
  have hγ := H.pos
  have hd : (0 : ℝ) < d := by exact_mod_cast H.hd
  have hp : (d : ℝ)^2 / gH n d e j * p ≤ c * g := by
    refine (hJ_mask H.graph H.hn H.hd H.hdn H.hj H.hq H.pair.mu_hi H.hβ hxy).trans ?_
    change 8 * gH n d e j + _ ≤ _
    rw [H.eq]
    unfold c
    exact le_of_eq (by field_simp)
  have hcoef : (n : ℝ)^2 * (p / (g * gH n d e j)) ≤ c * ((n : ℝ)/d)^2 := by
    calc
      _ = ((n : ℝ)/d)^2 / g * ((d : ℝ)^2 / gH n d e j * p) := by field_simp
      _ ≤ ((n : ℝ)/d)^2 / g * (c * g) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp
  unfold B Y
  rw [FDist.exp_bind]
  have h := D.exp_mono fun st _ => H.local_pair st x y
  rw [FDist.exp_mul_left] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef (D.exp_nonneg fun _ _ => by split_ifs <;> positivity)

/-- The diagonal contribution decays with the minimum size of a surviving set.
This permits ordinary colour refinement with a bounded number of new vertices. -/
theorem recursion {s : ℝ} (hs : 0 < s) (hD : MinSize s (D.bind (step G n d e j K R)))
    (ha : ∀ z, A n D z ≤ 2) (ha' : ∀ z, A n (D.bind (step G n d e j K R)) z ≤ 2)
    {x y : V} (hne : x ≠ y) :
    M G n d (D.bind (step G n d e j K R)) x y ≤
      6 * R / s + 5712 * K + 4/g * Kop G n d (Y G n d D) x y := by
  have hd : (0 : ℝ) < d := by exact_mod_cast H.hd
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hK := H.Kpos
  have hterm (z w : V) : B n (D.bind (step G n d e j K R)) z w ≤
      (if z = w then (n : ℝ) * 2 / s else 0) + 8*K*Y G n d D z w +
      4/g*((n : ℝ)/d)*(if G.Adj z w then Y G n d D z w else 0) := by
    by_cases hz : z = w
    · subst w
      rw [ite_eq_left rfl, ite_eq_right G.irrefl, mul_zero, add_zero]
      exact (B_diag _ hs hD z).trans (le_add_of_le_of_nonneg
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha' z) hn.le) hs.le)
        (mul_nonneg (by positivity) (Y_nn D z z)))
    · rw [ite_eq_right hz, zero_add]
      refine (H.pair_step D hz).trans (le_of_eq ?_)
      split_ifs <;> ring
  have hsum := sum_le_sum fun z (_ : z ∈ nbhd G x) => sum_le_sum fun w (_ : w ∈ nbhd G y) =>
    hterm z w
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hdiag : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then (n : ℝ) * 2/s else 0) =
      #(nbhd G x ∩ nbhd G y) * (n * 2/s) := by
    rw [sum_congr rfl fun z _ => sum_ite_eq (nbhd G y) z (fun _ => (n : ℝ)*2/s)]
    rw [Finset.sum_ite_mem, sum_const, nsmul_eq_mul]
  rw [hdiag] at hsum
  rw [M_eq _ H.hd]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (d : ℝ)^2)).trans ?_
  rw [mul_add, mul_add]
  apply add_le_add
  · apply add_le_add
    · have hcod : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ (d : ℝ)^2/n * (3*R) := by
        refine (codeg_le H.graph H.pair hne).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        split_ifs <;> linarith [H.pair.R_ge]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcod
        (by positivity : 0 ≤ (n : ℝ)*2/s)) (by positivity : 0 ≤ 1 / (d : ℝ)^2)).trans
        (le_of_eq (by field_simp; ring))
    · rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (smooth D H.graph H.pair H.hn H.hd ha x y)
        (by positivity : 0 ≤ 8*K)).trans (le_of_eq (by ring))
  · unfold Kop
    exact le_of_eq (by ring_nf)

end Growth
end WLUpper.Trial
