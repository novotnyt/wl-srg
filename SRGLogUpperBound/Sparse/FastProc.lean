/-
# The growth process of Proposition 10.4 (fast growth)

Start with a uniformly random singleton and perform size-weighted steps (`h = 2`, `j = 1`,
`γ = d³/n²`), each conditioned on `γ|U|/K ≤ |U'| ≤ K(γ|U| + R)` (`fastGood`), and stop as soon as
`|U| ≥ R` (`fastK`, `fastProc`). `fastFin` is the last step, which sends stopped trajectories to
the empty set, so that the outcomes of `(fastProc i).bind fastFin` of size at least `R` are exactly
the trajectories stopping at time `i + 1`.

* `fastGood_prob` — each conditioning has probability at least `3/4` (Lemma 10.3 and Markov);
* `fastProc_supp` — invariants: visibility, `|S| ≤ 1 + 2i` defining vertices, and either
  `|U| ≥ R` or `|U| ≥ (γ/K)^i`;
* `fastFin_tele` — `Pr(stop at i + 1) = Pr(active at i) - Pr(active at i + 1)`;
* `fast_pigeonhole` — some stopping time `i + 1 ≤ k₀` and some level `[2ᵏR, 2ᵏ⁺¹R)`, `k < k₁`,
  have probability at least `1/(k₀k₁)`.
-/
import SRGLogUpperBound.Sparse.WeightedProc

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `γ = d p_J = d³/n²`. -/
noncomputable def gam (n d : ℕ) : ℝ := (d : ℝ) ^ 3 / (n : ℝ) ^ 2

/-- The condition on a step of the process. -/
def fastGood (n d : ℕ) (K R : ℝ) (U U' : Finset V) : Prop :=
  gam n d * #U / K ≤ #U' ∧ (#U' : ℝ) ≤ K * (gam n d * #U + R)

/-- The constant in `𝔼|U'| ≤ C_E (γ|U| + R)`. -/
noncomputable def cE (C₀ b₀ : ℝ) : ℝ := 2 + 4 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ + 8 * C₀ ^ 2 * b₀

omit [DecidableEq V] in
/-- `R²κ³/d² ≤ C₀² b₀`. -/
theorem R2kappa3 (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d) {b₀ : ℝ}
    (hκ : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2) :
    R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2 ≤ C₀ ^ 2 * b₀ := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have e : R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2 = (R * d / n) ^ 2 * ((d : ℝ) ^ 2 / n) := by
    field_simp
  rw [e]
  have h1 : (R * d / n) ^ 2 ≤ (C₀ / m) ^ 2 := pow_le_pow_left₀ (by positivity) hRd 2
  have h2 : (C₀ / m) ^ 2 * (b₀ * m ^ 2) = C₀ ^ 2 * b₀ := by field_simp
  calc (R * d / n) ^ 2 * ((d : ℝ) ^ 2 / n) ≤ (C₀ / m) ^ 2 * (b₀ * m ^ 2) :=
        mul_le_mul h1 hκ (by positivity) (by positivity)
    _ = C₀ ^ 2 * b₀ := h2

/-- `e(N(U), N(U)) ≤ |U| dλ + |U|² (3 + 4C₀²) dκ`. -/
theorem eST_nbhdSet_le' (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (U : Finset V) :
    (eST G (nbhdSet G U) (nbhdSet G U) : ℝ) ≤
      #U * (d * ℓ) + (#U : ℝ) ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) := by
  have h1 : (eST G (nbhdSet G U) (nbhdSet G U) : ℝ) ≤
      ∑ x ∈ U, ∑ y ∈ U, (eST G (nbhd G x) (nbhd G y) : ℝ) := by
    exact_mod_cast eST_nbhdSet_le U
  refine h1.trans ?_
  have h2 : ∀ x y, (eST G (nbhd G x) (nbhd G y) : ℝ) ≤
      (if x = y then (d : ℝ) * ℓ else 0) + (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) := by
    intro x y
    have hc : 0 ≤ (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) := by positivity
    by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left rfl, eST_nbhd_self h]; push_cast; linarith
    · rw [ite_eq_right hxy, zero_add]; exact threewalk h hP hn hd hxy
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]
  ring

/-- `1 - |N(U)|/(d|U|) ≤ |U| κ(1 + 2R)/d`. -/
theorem one_sub_wMass_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hd : 0 < d) {U : Finset V} (hU : U.Nonempty) :
    1 - wMass G d U ≤ #U * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) / d := by
  have : Nonempty V := ⟨hU.choose⟩
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  rw [wMass_eq h hd hU]
  have h1 := card_nbhdSet_ge h U
  have h2 : ∀ z w, (#(nbhd G z ∩ nbhd G w) : ℝ) ≤
      (if z = w then (d : ℝ) else 0) + (d : ℝ) ^ 2 / n * (1 + 2 * R) := by
    intro z w
    have hc : 0 ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by positivity
    by_cases hzw : z = w
    · subst hzw; rw [ite_eq_left rfl, inter_self, card_nbhd h]; linarith
    · rw [ite_eq_right hzw, zero_add]
      refine (codeg_le h hP hzw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (if G.Adj z w then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      nlinarith
  have h3 : ∑ z ∈ U, ∑ w ∈ U, (#(nbhd G z ∩ nbhd G w) : ℝ) ≤
      d * #U + (#U : ℝ) ^ 2 * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) := by
    refine (sum_le_sum fun z _ => sum_le_sum fun w _ => h2 z w).trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]
    ring
  set c : ℝ := (d : ℝ) ^ 2 / n * (1 + 2 * R)
  have hk : (d : ℝ) * #U - #(nbhdSet G U) ≤ (#U : ℝ) ^ 2 * c := by linarith
  have e1 : 1 - (#(nbhdSet G U) : ℝ) / (d * #U) = ((d : ℝ) * #U - #(nbhdSet G U)) / (d * #U) := by
    field_simp
  have e2 : (#U : ℝ) * c / d = (#U : ℝ) ^ 2 * c / (d * #U) := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hk (by positivity)

set_option maxHeartbeats 1000000 in
/-- `𝔼|U'| ≤ C_E (γ|U| + R)`. -/
theorem wStep_exp_card_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) {b₀ : ℝ} (hκ : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2) (hγ : 1 ≤ gam n d)
    {st : St V} (hU : st.1.Nonempty) :
    (wStep G d st).exp (fun st' => (#st'.1 : ℝ)) ≤ cE C₀ b₀ * (gam n d * #st.1 + R) := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hU0 : (1 : ℝ) ≤ #st.1 := by exact_mod_cast hU.card_pos
  have hR1 := hP.R_ge
  have hb₀ : 0 ≤ b₀ := by
    have : 0 < (d : ℝ) ^ 2 / n := by positivity
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg m]
  set U := st.1
  set N := nbhdSet G U
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hγκ : gam n d = κ ^ 2 / d := by rw [gam, hκdef]; field_simp
  rw [wStep_exp_card (wMass_le_one h hd hU)]
  have hN : (#N : ℝ) ≤ d * #U := by exact_mod_cast card_nbhdSet_le h U
  have hs := sum_codeg_sq_le h N
  have he := eST_nbhdSet_le' h hP hn hd U
  have hμ : (μ : ℝ) ≤ κ := hP.mu_hi
  have hℓ : (ℓ : ℝ) ≤ 2 * R * κ := hP.lam_le
  have hR3 := R2kappa3 hP hn hd hκ
  rw [← hκdef] at hR3
  set C₃ : ℝ := 3 + 4 * C₀ ^ 2
  have hC₃ : 0 ≤ C₃ := by positivity
  -- the three terms
  have t1 : (d : ℝ) ^ 2 * #N ≤ (d : ℝ) ^ 3 * #U := by nlinarith
  have t2 : (μ : ℝ) ^ 2 * (#N : ℝ) ^ 2 ≤ κ ^ 2 * (d * #U) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hμ 2
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
    exact mul_le_mul (by assumption) (by assumption) (by positivity) (by positivity)
  have t3 : (ℓ : ℝ) ^ 2 * eST G N N ≤ (ℓ : ℝ) ^ 2 * (#U * (d * ℓ) + (#U : ℝ) ^ 2 * (C₃ * d * κ)) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hℓ2 : (ℓ : ℝ) ^ 2 ≤ 4 * R ^ 2 * κ ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ 2; nlinarith
  have hℓ3 : (ℓ : ℝ) ^ 3 ≤ 8 * R ^ 3 * κ ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ 3; nlinarith
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 * #U := by positivity
  rw [div_le_iff₀ hd3]
  have t3' : (ℓ : ℝ) ^ 2 * eST G N N ≤
      (ℓ : ℝ) ^ 3 * d * #U + (ℓ : ℝ) ^ 2 * (#U : ℝ) ^ 2 * (C₃ * d * κ) := by
    refine t3.trans (le_of_eq ?_); ring
  have t2' : (μ : ℝ) ^ 2 * (#N : ℝ) ^ 2 ≤ κ ^ 2 * (d * #U) ^ 2 := t2
  refine hs.trans ?_
  -- divide out
  have e1 : (ℓ : ℝ) ^ 3 * d * #U ≤ 8 * C₀ ^ 2 * b₀ * R * ((d : ℝ) ^ 3 * #U) := by
    have : (ℓ : ℝ) ^ 3 ≤ 8 * R * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
      have e : 8 * R * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 = 8 * R ^ 3 * κ ^ 3 := by
        field_simp
      rw [e]; exact hℓ3
    have h8 : 8 * R * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 ≤
        8 * R * (C₀ ^ 2 * b₀) * (d : ℝ) ^ 2 := by gcongr
    have := this.trans h8
    calc (ℓ : ℝ) ^ 3 * d * #U ≤ 8 * R * (C₀ ^ 2 * b₀) * (d : ℝ) ^ 2 * d * #U := by gcongr
      _ = 8 * C₀ ^ 2 * b₀ * R * ((d : ℝ) ^ 3 * #U) := by ring
  have e2 : (ℓ : ℝ) ^ 2 * (#U : ℝ) ^ 2 * (C₃ * d * κ) ≤
      4 * C₃ * C₀ ^ 2 * b₀ * (#U * ((d : ℝ) ^ 3 * #U)) := by
    have : (ℓ : ℝ) ^ 2 * κ ≤ 4 * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
      have e : 4 * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 = 4 * R ^ 2 * κ ^ 3 := by
        field_simp
      rw [e]
      calc (ℓ : ℝ) ^ 2 * κ ≤ (4 * R ^ 2 * κ ^ 2) * κ := mul_le_mul_of_nonneg_right hℓ2 hκ0
        _ = 4 * R ^ 2 * κ ^ 3 := by ring
    have h4 : 4 * (R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 ≤
        4 * (C₀ ^ 2 * b₀) * (d : ℝ) ^ 2 := by gcongr
    have := this.trans h4
    calc (ℓ : ℝ) ^ 2 * (#U : ℝ) ^ 2 * (C₃ * d * κ) =
          ((ℓ : ℝ) ^ 2 * κ) * (C₃ * d * (#U : ℝ) ^ 2) := by ring
      _ ≤ (4 * (C₀ ^ 2 * b₀) * (d : ℝ) ^ 2) * (C₃ * d * (#U : ℝ) ^ 2) := by gcongr
      _ = 4 * C₃ * C₀ ^ 2 * b₀ * (#U * ((d : ℝ) ^ 3 * #U)) := by ring
  have e3 : κ ^ 2 * (d * #U) ^ 2 = gam n d * #U * ((d : ℝ) ^ 3 * #U) := by
    rw [hγκ]; field_simp
  set X : ℝ := (d : ℝ) ^ 3 * #U with hX
  set g : ℝ := gam n d * #U with hg
  have hX0 : 0 ≤ X := hd3.le
  have hUγ : (#U : ℝ) ≤ g := by
    rw [hg]; exact le_mul_of_one_le_left (by linarith) hγ
  have hγU : 1 ≤ g := hU0.trans hUγ
  have hA : X ≤ g * X := le_mul_of_one_le_left hX0 hγU
  have hB : (#U : ℝ) * X ≤ g * X := mul_le_mul_of_nonneg_right hUγ hX0
  have hc4 : 0 ≤ 4 * C₃ * C₀ ^ 2 * b₀ := by positivity
  have hB' := mul_le_mul_of_nonneg_left hB hc4
  have hgX : 0 ≤ g * X := by positivity
  have hRX : 0 ≤ R * X := by positivity
  have hsum : (d : ℝ) ^ 2 * #N + (μ : ℝ) ^ 2 * (#N : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 * eST G N N ≤
      X + g * X + 8 * C₀ ^ 2 * b₀ * R * X + 4 * C₃ * C₀ ^ 2 * b₀ * (g * X) := by
    rw [e3] at t2'
    linarith only [t1, t2', t3', e1, e2, hB']
  have hfin : cE C₀ b₀ * (g + R) * X = X + g * X + 8 * C₀ ^ 2 * b₀ * R * X +
      4 * C₃ * C₀ ^ 2 * b₀ * (g * X) + ((g * X - X) + 2 * (R * X) +
        4 * C₃ * C₀ ^ 2 * b₀ * (R * X) + 8 * C₀ ^ 2 * b₀ * (g * X)) := by
    unfold cE; ring
  rw [hfin]
  have : 0 ≤ (g * X - X) + 2 * (R * X) + 4 * C₃ * C₀ ^ 2 * b₀ * (R * X) +
      8 * C₀ ^ 2 * b₀ * (g * X) := by
    have h1 : 0 ≤ g * X - X := sub_nonneg.2 hA
    have h2 : 0 ≤ 4 * C₃ * C₀ ^ 2 * b₀ * (R * X) := mul_nonneg hc4 hRX
    have h3 : 0 ≤ 8 * C₀ ^ 2 * b₀ * (g * X) := mul_nonneg (by positivity) hgX
    linarith only [h1, h2, h3, hRX]
  exact hsum.trans (le_add_of_nonneg_right this)

/-! ### One step of the process -/

/-- The standing assumptions on the parameters of the process. -/
structure FastHyp (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ : ℕ) (m R C₀ b₀ K : ℝ) :
    Prop where
  srg : G.IsSRGWith n d ℓ μ
  pair : SparsePair G n d ℓ μ m R C₀
  n_pos : 0 < n
  d_pos : 0 < d
  kappa : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2
  gam_ge : K ≤ gam n d
  K_ge : 8 * (1 + cE C₀ b₀) ≤ K
  R_le : 8 * (R * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) ≤ d

omit [DecidableEq V] in
theorem FastHyp.K_pos {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) : 8 ≤ K := by
  have := H.K_ge
  have : 0 ≤ cE C₀ b₀ := by
    unfold cE
    have hb₀ : 0 ≤ b₀ := by
      have h0 : 0 < (d : ℝ) ^ 2 / n := by
        have := H.n_pos; have := H.d_pos; positivity
      by_contra hc; push Not at hc
      nlinarith [H.kappa, sq_nonneg m]
    positivity
  linarith

open Classical in
/-- **Each conditioning of Proposition 10.4 has probability at least `3/4`.** -/
theorem fastGood_prob {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {st : St V}
    (hU : st.1.Nonempty) (hUR : (#st.1 : ℝ) < R) :
    3 / 4 ≤ (wStep G d st).prob fun st' => fastGood n d K R st.1 st'.1 := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hK8 := H.K_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ : 1 ≤ gam n d := by linarith [H.gam_ge]
  have hU0 : (0 : ℝ) < #st.1 := by exact_mod_cast hU.card_pos
  have hR1 := hP.R_ge
  set D := wStep G d st
  have hs := wMass_le_one h hd hU
  have h0 : D.prob (fun st' => ¬ st'.1.Nonempty) ≤ 1 / 8 := by
    rw [D.prob_not, wStep_prob_ne hs]
    refine (one_sub_wMass_le h hP hd hU).trans ?_
    rw [div_le_iff₀ hdR]
    have hc : 0 ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by positivity
    have := H.R_le
    have : (#st.1 : ℝ) * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) ≤ R * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) :=
      mul_le_mul_of_nonneg_right hUR.le hc
    linarith
  have h1 : D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < gam n d * #st.1 / K) ≤ 1 / K := by
    refine (wStep_prob_small hs hd hU (by positivity)).trans (le_of_eq ?_)
    rw [h.card, gam]; field_simp
  have h2 : D.prob (fun st' => K * (gam n d * #st.1 + R) < #st'.1) ≤ cE C₀ b₀ / K := by
    have hT : 0 < K * (gam n d * #st.1 + R) := by positivity
    refine (D.markov' (fun _ _ => Nat.cast_nonneg _) hT).trans ?_
    rw [div_le_div_iff₀ hT (by linarith)]
    have := wStep_exp_card_le h hP hn hd H.kappa hγ (st := st) hU
    have hK0 : 0 ≤ K := by linarith
    calc D.exp (fun st' => (#st'.1 : ℝ)) * K ≤ cE C₀ b₀ * (gam n d * #st.1 + R) * K :=
          mul_le_mul_of_nonneg_right this hK0
      _ = cE C₀ b₀ * (K * (gam n d * #st.1 + R)) := by ring
  have hbad : D.prob (fun st' => ¬ fastGood n d K R st.1 st'.1) ≤
      D.prob (fun st' => ¬ st'.1.Nonempty) +
        (D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < gam n d * #st.1 / K) +
          D.prob (fun st' => K * (gam n d * #st.1 + R) < #st'.1)) := by
    refine le_trans (D.prob_mono fun st' _ hf => ?_) ((D.prob_or_le _ _).trans
      (add_le_add le_rfl (D.prob_or_le _ _)))
    unfold fastGood at hf
    by_cases hne : st'.1.Nonempty
    · right
      by_cases hlo : gam n d * #st.1 / K ≤ #st'.1
      · right; push Not at hf; exact hf hlo
      · left; push Not at hlo; exact ⟨hne, hlo⟩
    · left; exact hne
  rw [D.prob_not] at hbad
  have hK1 : (1 + cE C₀ b₀) / K ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith [H.K_ge]
  have : 1 / K + cE C₀ b₀ / K = (1 + cE C₀ b₀) / K := by ring
  linarith

/-! ### The process -/

open Classical in
variable (G) in
/-- One step of the process: a conditioned size-weighted step while `|U| < R`. -/
noncomputable def fastK (n d : ℕ) (K R : ℝ) (st : St V) : FDist (St V) :=
  if (#st.1 : ℝ) < R then (wStep G d st).cond (fun st' => fastGood n d K R st.1 st'.1)
  else FDist.pure st

open Classical in
variable (G) in
/-- The last step: as `fastK`, but stopped trajectories are sent to the empty set. -/
noncomputable def fastFin (n d : ℕ) (K R : ℝ) (st : St V) : FDist (St V) :=
  if (#st.1 : ℝ) < R then (wStep G d st).cond (fun st' => fastGood n d K R st.1 st'.1)
  else FDist.pure (∅, st.2)

/-- A uniformly random singleton, with its vertex as defining vertex. -/
noncomputable def singStart [Nonempty V] : FDist (St V) :=
  (FDist.uniform V).map fun z => ({z}, {z})

variable (G) in
/-- The process at time `i`. -/
noncomputable def fastProc [Nonempty V] (n d : ℕ) (K R : ℝ) : ℕ → FDist (St V)
  | 0 => singStart
  | i + 1 => (fastProc n d K R i).bind (fastK G n d K R)

/-- Outcomes of a size-weighted step are visible and have at most two new defining vertices. -/
theorem wStep_supp (st : St V) : (wStep G d st).AllSupp fun st' =>
    (Vis G st.2 st.1 → Vis G st'.2 st'.1) ∧ #st'.2 ≤ #st.2 + 2 := by
  refine FDist.allSupp_map fun o _ => ?_
  cases o with
  | none => exact ⟨fun _ => vis_empty, by simp [wOut]⟩
  | some z =>
    refine ⟨fun hv => ?_, ?_⟩
    · simp only [wOut, Option.elim]
      refine ((hv.mono subset_union_left).nbhdSet).inter ?_
      exact (vis_nbhd (mem_union_right _ (by simp))).inter
        (vis_nbhd (mem_union_right _ (by simp)))
    · simp only [wOut, Option.elim]
      refine (card_union_le _ _).trans (by
        have : #({z.1, z.2} : Finset V) ≤ 2 := card_le_two
        omega)

open Classical in
/-- Outcomes of a conditioned step from an active state. -/
theorem fastK_supp_active {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {st : St V}
    (hU : st.1.Nonempty) (hUR : (#st.1 : ℝ) < R) :
    ((wStep G d st).cond fun st' => fastGood n d K R st.1 st'.1).AllSupp fun st' =>
      fastGood n d K R st.1 st'.1 ∧ (Vis G st.2 st.1 → Vis G st'.2 st'.1) ∧
        #st'.2 ≤ #st.2 + 2 := by
  have hpos : 0 < (wStep G d st).prob fun st' => fastGood n d K R st.1 st'.1 :=
    lt_of_lt_of_le (by norm_num) (fastGood_prob H hU hUR)
  exact (FDist.allSupp_cond hpos).and ((wStep_supp st).cond _)

omit [DecidableEq V] in
/-- A good step from a nonempty set gives a nonempty set. -/
theorem fastGood_ne {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {U U' : Finset V}
    (hU : U.Nonempty) (hg : fastGood n d K R U U') : U'.Nonempty := by
  have hK8 := H.K_pos
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hγ : 0 < gam n d := by linarith [H.gam_ge]
  have : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) hg.1
  exact card_pos.1 (by exact_mod_cast this)

/-- **Invariants of the process.** -/
theorem fastProc_supp [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (i : ℕ) :
    (fastProc G n d K R i).AllSupp fun st => st.1.Nonempty ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ 1 + 2 * i ∧ (R ≤ #st.1 ∨ (gam n d / K) ^ i ≤ #st.1) := by
  have hK8 := H.K_pos
  induction i with
  | zero =>
    refine FDist.allSupp_map fun z _ => ⟨singleton_nonempty z, vis_singleton (mem_singleton_self z),
      by simp, Or.inr (by simp)⟩
  | succ i ih =>
    refine ih.bind fun st ⟨hne, hvis, hcard, hsize⟩ => ?_
    unfold fastK
    split_ifs with hR
    · refine (fastK_supp_active H hne hR).mono fun st' ⟨hg, hv, hc⟩ => ⟨fastGood_ne H hne hg,
        hv hvis, by omega, Or.inr ?_⟩
      rcases hsize with h1 | h1
      · exact absurd h1 (not_le.2 hR)
      · have hγ : 0 ≤ gam n d / K := div_nonneg (by unfold gam; positivity) (by linarith)
        calc (gam n d / K) ^ (i + 1) = gam n d / K * (gam n d / K) ^ i := by ring
          _ ≤ gam n d / K * #st.1 := mul_le_mul_of_nonneg_left h1 hγ
          _ = gam n d * #st.1 / K := by ring
          _ ≤ #st'.1 := hg.1
    · exact FDist.allSupp_pure ⟨hne, hvis, by omega, Or.inl (not_lt.1 hR)⟩

/-- **Outcomes of the last step.** -/
theorem fastFin_supp [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (i : ℕ) :
    ((fastProc G n d K R i).bind (fastFin G n d K R)).AllSupp fun st => Vis G st.2 st.1 ∧
      #st.2 ≤ 1 + 2 * (i + 1) ∧ (#st.1 : ℝ) ≤ K * (gam n d + 1) * R := by
  have hK8 := H.K_pos
  have hR1 := H.pair.R_ge
  refine (fastProc_supp H i).bind fun st ⟨hne, hvis, hcard, hsize⟩ => ?_
  unfold fastFin
  split_ifs with hR
  · refine (fastK_supp_active H hne hR).mono fun st' ⟨hg, hv, hc⟩ => ⟨hv hvis, by omega, ?_⟩
    have hγ : 0 ≤ gam n d := by linarith [H.gam_ge]
    calc (#st'.1 : ℝ) ≤ K * (gam n d * #st.1 + R) := hg.2
      _ ≤ K * (gam n d * R + R) := by gcongr
      _ = K * (gam n d + 1) * R := by ring
  · refine FDist.allSupp_pure ⟨vis_empty, by simp; omega, ?_⟩
    simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by unfold gam; positivity)) (by linarith)

/-- **Telescoping**: `Pr(stop at i + 1) = Pr(active at i) - Pr(active at i + 1)`. -/
theorem fastFin_tele [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (i : ℕ) :
    ((fastProc G n d K R i).bind (fastFin G n d K R)).prob (fun st => R ≤ #st.1) =
      (fastProc G n d K R i).prob (fun st => (#st.1 : ℝ) < R) -
        (fastProc G n d K R (i + 1)).prob (fun st => (#st.1 : ℝ) < R) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos H.pair.R_ge
  set D := fastProc G n d K R i
  rw [show fastProc G n d K R (i + 1) = D.bind (fastK G n d K R) from rfl, FDist.prob_bind,
    FDist.prob_bind, FDist.prob_eq_exp D, ← FDist.exp_sub]
  refine D.exp_congr fun st _ => ?_
  unfold fastFin fastK
  split_ifs with hR
  · rw [FDist.prob_not' _ (fun st' : St V => (#st'.1 : ℝ) < R) (fun st' : St V => R ≤ #st'.1)
      (fun _ => not_lt)]
  · rw [FDist.prob_pure, FDist.prob_pure, ite_eq_right hR]
    simp only [card_empty, Nat.cast_zero, sub_zero]
    rw [ite_eq_right (not_le.2 hR0)]

/-- A number in `[R, 2^{k₁} R)` lies in a dyadic level `[2ᵏR, 2ᵏ⁺¹R)` with `k < k₁`. -/
theorem exists_level {R x : ℝ} (k₁ : ℕ) (h1 : R ≤ x) (h2 : x < 2 ^ k₁ * R) :
    ∃ k < k₁, 2 ^ k * R ≤ x ∧ x < 2 ^ (k + 1) * R := by
  induction k₁ with
  | zero => simp at h2; linarith
  | succ k ih =>
    by_cases h : x < 2 ^ k * R
    · obtain ⟨k', hk', h'⟩ := ih h; exact ⟨k', by omega, h'⟩
    · exact ⟨k, by omega, not_lt.1 h, h2⟩

theorem FDist.prob_eq_one_of_allSupp {α : Type*} [Fintype α] {D : FDist α} {P : α → Prop}
    [DecidablePred P] (h : D.AllSupp P) : D.prob P = 1 := by
  rw [FDist.prob_eq_exp]
  exact (D.exp_congr fun a ha => by rw [ite_eq_left (h a ha)]).trans (D.exp_const 1)

theorem FDist.prob_eq_zero_of_allSupp {α : Type*} [Fintype α] {D : FDist α} {P : α → Prop}
    [DecidablePred P] (h : D.AllSupp fun a => ¬ P a) : D.prob P = 0 := by
  rw [FDist.prob_eq_exp]
  exact (D.exp_congr fun a ha => by rw [ite_eq_right (h a ha)]).trans (D.exp_const 0)

/-- **Choice of the stopping time and the level.** -/
theorem fast_pigeonhole [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K)
    {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hR1 : 1 < R) (hstop : R ≤ (gam n d / K) ^ k₀)
    (hlev : K * (gam n d + 1) < 2 ^ k₁) :
    ∃ i < k₀, ∃ k < k₁, 1 / ((k₀ : ℝ) * k₁) ≤
      ((fastProc G n d K R i).bind (fastFin G n d K R)).prob
        (fun st => 2 ^ k * R ≤ #st.1 ∧ (#st.1 : ℝ) < 2 ^ (k + 1) * R) := by
  have hR0 : 0 < R := by linarith
  set q : ℕ → ℕ → ℝ := fun i k => ((fastProc G n d K R i).bind (fastFin G n d K R)).prob
    (fun st => 2 ^ k * R ≤ #st.1 ∧ (#st.1 : ℝ) < 2 ^ (k + 1) * R) with hq
  -- the stopping probabilities sum to one
  have hsum : ∑ i ∈ range k₀, ((fastProc G n d K R i).bind (fastFin G n d K R)).prob
      (fun st => R ≤ #st.1) = 1 := by
    simp_rw [fastFin_tele H]
    rw [sum_range_sub' (fun i => (fastProc G n d K R i).prob (fun st => (#st.1 : ℝ) < R))]
    have h0 : (fastProc G n d K R 0).prob (fun st => (#st.1 : ℝ) < R) = 1 := by
      refine FDist.prob_eq_one_of_allSupp ?_
      refine FDist.allSupp_map fun z _ => ?_
      simp only [card_singleton, Nat.cast_one]; exact hR1
    have hk : (fastProc G n d K R k₀).prob (fun st => (#st.1 : ℝ) < R) = 0 := by
      refine FDist.prob_eq_zero_of_allSupp ((fastProc_supp H k₀).mono fun st h' => ?_)
      rcases h'.2.2.2 with h1 | h1
      · exact not_lt.2 h1
      · exact not_lt.2 (hstop.trans h1)
    rw [h0, hk, sub_zero]
  -- each stopping probability splits into levels
  have hsplit : ∀ i, ((fastProc G n d K R i).bind (fastFin G n d K R)).prob
      (fun st => R ≤ #st.1) ≤ ∑ k ∈ range k₁, q i k := by
    intro i
    refine le_trans (FDist.prob_le_of_allSupp (fastFin_supp H i) fun st h' hR => ?_)
      (FDist.prob_exists_le _ (range k₁) _)
    have hlt : (#st.1 : ℝ) < 2 ^ k₁ * R := by
      calc (#st.1 : ℝ) ≤ K * (gam n d + 1) * R := h'.2.2
        _ < 2 ^ k₁ * R := mul_lt_mul_of_pos_right hlev hR0
    obtain ⟨k, hk, hk'⟩ := exists_level k₁ hR hlt
    exact ⟨k, mem_range.2 hk, hk'⟩
  have htot : 1 ≤ ∑ i ∈ range k₀, ∑ k ∈ range k₁, q i k := by
    rw [← hsum]; exact sum_le_sum fun i _ => hsplit i
  by_contra hcon
  push Not at hcon
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have hlt : ∑ i ∈ range k₀, ∑ k ∈ range k₁, q i k <
      ∑ i ∈ range k₀, ∑ k ∈ range k₁, 1 / ((k₀ : ℝ) * k₁) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun i hi => ?_
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun k hk =>
      hcon i (mem_range.1 hi) k (mem_range.1 hk)
  have e : ∑ i ∈ range k₀, ∑ k ∈ range k₁, 1 / ((k₀ : ℝ) * k₁) = 1 := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  linarith

end WLUpper
