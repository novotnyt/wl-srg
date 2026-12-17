import SRGLogUpperBound.Trials.Sizes

/-! # Growth by intersections for ordinary colour refinement

We take at most 75 random steps. If this is too few to reach the required
scale, a visible prefix is chosen once and shared across all trials. Its
length is logarithmic, while the number of fresh vertices stays bounded.
-/
open Finset
namespace WLUpper.Trial

noncomputable def growC (K : ℝ) (j : ℕ) :=
  (1 + 2 * (j*5 : ℕ) : ℝ) + cost (1 + 75*(j*5)) (Q K)

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n d ℓ μ e j m : ℕ} {u K R g : ℝ}

theorem Growth.bound (H : Growth G n d ℓ μ e j u K R g)
    (HR : SparseRange G n d ℓ μ m) (he : e ≤ 5) (hg : 8 ≤ g) (hr : 1 < R)
    (hsmall : 96 * (W K * (g*R + 2*R^2)) ≤ u*g)
    (hfinal : 256 * Q K * d * (W K * (g*R + 2*R^2)) ≤ n)
    (hm : (n : ℝ)*(1/u)^12 ≤ 1)
    (hmix : ((6+3*8^2*R^2)/u^2)^61 * (((n:ℝ)/d)^4*(n*d)) ≤ 1) :
    Bound G n (growC K j) := by
  have hg0 := H.gpos
  have hr0 : 0 < R := by linarith
  have hL := L_ge H.hK
  have hL0 : 0 < L K := by linarith
  have hq : 1 ≤ Q K := le_max_left _ _
  have hc : 0 ≤ (1 + 2 * (j*5 : ℕ) : ℝ) := by positivity
  have hje := Nat.mul_le_mul_left j he
  obtain ⟨N,hN,hN',hmin⟩ := sg_scaleN (by linarith : 1 < g) hr.le
  by_cases hi : N ≤ 75
  · have hi0 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hN; linarith)
    have hD : (singD V).AllSupp fun st => (#st.1 : ℝ) ≤ 1 := by
      intro st hst
      obtain ⟨v, -, rfl⟩ := FDist.map_supp hst
      simp
    have hs : g^N * (1 + R/g) ≤ L K * (g*R + 2*R^2) := by
      refine (mul_le_mul_of_nonneg_right hN' (by positivity : 0 ≤ 1+R/g)).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hL)
      rw [mul_add,mul_one,show g*R*(R/g) = R^2 by field_simp]
      linarith [sq_nonneg R]
    obtain ⟨hpre,hend⟩ := H.sizes zero_le_one hD hi hs hsmall hfinal
    have hb := H.finish HR hi (by simp : (#(∅ : Finset V) : ℝ) ≤ 0*(Real.logb 2 n + 1))
      vis_singD prob_singD_ne hpre hend (fun _ _ => H.sing_final hi0 hi hN)
    exact hb.mono (add_le_add hc (cost_mono
      (Nat.add_le_add_left (Nat.mul_le_mul hi hje) _) (by linarith) le_rfl))
  have h96 : 96 * R ≤ u := by
    apply le_of_mul_le_mul_right _ hg0
    rw [mul_assoc, mul_comm R]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hsmall
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (W_ge H.hK))
  obtain ⟨st,hv,hcard,hl,hh⟩ := H.prefix_exists h96 hN
  have hne : st.1.Nonempty := card_pos.mp (by exact_mod_cast hr0.trans_le hl)
  have hc' : (#st.2 : ℝ) ≤ (1 + 2 * (j*5 : ℕ) : ℝ) * (Real.logb 2 n + 1) := by
    have hlog := sg_N_log hg H.hn (R_le_8n H.pair H.hn H.hd) hmin
    have h1 : (#st.2 : ℝ) ≤ 1 + (N : ℝ) * (j*5 : ℕ) := by
      exact_mod_cast hcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hje) _)
    have h2 := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) (j*5))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (show Real.log n ≤ Real.logb 2 n from ?_) le_rfl) hc)
    · linarith only [h1,h2,Real.log_natCast_nonneg n]
    · rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      nlinarith [Real.log_natCast_nonneg n, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let D := FDist.pure st
  have hvis : Visible G st.2 0 D := FDist.allSupp_pure (by simpa)
  have hp : D.prob (fun a => a.1.Nonempty) = 1 := by simp [D,FDist.prob_pure,hne]
  have hD : D.AllSupp fun a => (#a.1 : ℝ) ≤ L K*g*R := FDist.allSupp_pure hh
  have hminD : MinSize R D := FDist.allSupp_pure (fun _ => hl)
  have hsz : g^74 * (L K*g*R + R/g) ≤ L K * (g*R + 2*R^2) := by
    have h1 : g^74*g ≤ R := (hmin 75 (by omega)).le
    have h2 : R/g ≤ L K*g*R := (div_le_self hr0.le (by linarith)).trans
      (le_mul_of_one_le_left hr0.le (one_le_mul_of_one_le_of_one_le hL (by linarith)))
    calc
      _ ≤ g^74*(L K*g*R+L K*g*R) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
      _ = 2*L K*R*(g^74*g) := by ring
      _ ≤ 2*L K*R*R := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ L K*(g*R) by positivity]
  obtain ⟨hpre,hend⟩ := H.sizes (by positivity) hD (by decide : 74 ≤ 75) hsz hsmall hfinal
  have hb := H.finish HR (by decide : 74 ≤ 75) hc' hvis hp hpre hend
    (fun _ _ => H.fixed_final D hm hminD hmix)
  exact hb.mono (add_le_add le_rfl (cost_mono
    (Nat.add_le_add (by decide) (Nat.mul_le_mul (by decide) hje)) (by linarith) le_rfl))

end WLUpper.Trial
