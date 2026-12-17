/-
# The growth process of Lemma 10.5 (slow growth)

Size-weighted steps with `h = 2` and `j` copies (`J = jJ`, `p_J = 1 - (1 - (d/n)²)ʲ`,
`γ = d p_J`), each conditioned on
`(γ/40)|U| ≤ |U'| ≤ C_j(γ|U| + R)` and `e(U',U') ≤ C_j m|U'|` (`slowGood`).
(The paper conditions on `2|U| ≤ |U'|`; growth by `γ/40` makes the stopping time deterministic.)

* `pJ_ge`, `pJ_le` — `j(d/n)²/2 ≤ p_J ≤ j(d/n)²` for `j(d/n)² ≤ 1`;
* `slow_exp_card_le` — `𝔼|U'| ≤ C_E(γ|U| + R)` with `C_E` independent of `j`;
* `slow_exp_edges_le` — `𝔼[e(U',U')/|U'|] ≤ c_edge m` for `|U| ≤ m`, where
  `c_edge = (2C₀ + 3 + 4C₀²)(10 + 2j)C₀²b₀` (`cEdge`);
* `slowGood_prob` — each conditioning has probability at least `1/2`.
-/
import SRGLogUpperBound.Sparse.WeightedGen

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `p_J = 1 - (1 - (d/n)²)ʲ`. -/
noncomputable def pJ (n d j : ℕ) : ℝ := 1 - (1 - ((d : ℝ) / n) ^ 2) ^ j

/-- `γ = d p_J`. -/
noncomputable def gamJ (n d j : ℕ) : ℝ := d * pJ n d j

theorem pJ_ge {j : ℕ} (hq : (j : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1) (hdn : (d : ℝ) / n ≤ 1)
    (hdn0 : 0 ≤ (d : ℝ) / n) : (j : ℝ) * ((d : ℝ) / n) ^ 2 / 2 ≤ pJ n d j := by
  unfold pJ
  have h1 := one_sub_pow_le (p := ((d : ℝ) / n) ^ 2) (by positivity)
    (by nlinarith) j
  have h2 : ((j : ℝ) * ((d : ℝ) / n) ^ 2) ^ 2 ≤ (j : ℝ) * ((d : ℝ) / n) ^ 2 := by
    have h0 : 0 ≤ (j : ℝ) * ((d : ℝ) / n) ^ 2 := by positivity
    nlinarith
  linarith

theorem pJ_le (j : ℕ) (hdn : (d : ℝ) / n ≤ 1) (hdn0 : 0 ≤ (d : ℝ) / n) :
    pJ n d j ≤ (j : ℝ) * ((d : ℝ) / n) ^ 2 := by
  unfold pJ
  have hq : ((d : ℝ) / n) ^ 2 ≤ 1 := by nlinarith
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((d : ℝ) / n) ^ 2 by nlinarith) j
  rw [← sub_eq_add_neg] at this
  have e : (1 : ℝ) + j * -((d : ℝ) / n) ^ 2 = 1 - j * ((d : ℝ) / n) ^ 2 := by ring
  rw [e] at this
  linarith

theorem pJ_nonneg (j : ℕ) (hdn : (d : ℝ) / n ≤ 1) (hdn0 : 0 ≤ (d : ℝ) / n) : 0 ≤ pJ n d j := by
  unfold pJ
  have h1 : 0 ≤ 1 - ((d : ℝ) / n) ^ 2 := by nlinarith
  have h2 : 1 - ((d : ℝ) / n) ^ 2 ≤ 1 := by nlinarith
  have : (1 - ((d : ℝ) / n) ^ 2) ^ j ≤ 1 := pow_le_one₀ h1 h2
  linarith

variable (G) in
/-- The condition on a step of the slow process. -/
def slowGood (n d j : ℕ) (Cj m R : ℝ) (U U' : Finset V) : Prop :=
  gamJ n d j / 40 * #U ≤ #U' ∧ (#U' : ℝ) ≤ Cj * (gamJ n d j * #U + R) ∧
    (eST G U' U' : ℝ) ≤ Cj * m * #U'

/-- The constant in `𝔼|U'| ≤ C_E (γ|U| + R)`. -/
noncomputable def cEJ (C₀ b₀ : ℝ) : ℝ := 9 + 8 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ + 16 * C₀ ^ 2 * b₀

/-- The constant in the edge bound. -/
noncomputable def cEdge (C₀ b₀ : ℝ) (j : ℕ) : ℝ :=
  (2 * C₀ + (3 + 4 * C₀ ^ 2)) * (10 + 2 * j) * C₀ ^ 2 * b₀

/-- The standing assumptions of the slow process. -/
structure SlowHyp (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ : ℕ) (m R C₀ b₀ : ℝ)
    (j : ℕ) (Cj s : ℝ) : Prop where
  srg : G.IsSRGWith n d ℓ μ
  pair : SparsePair G n d ℓ μ m R C₀
  n_pos : 0 < n
  d_pos : 0 < d
  d_le : d ≤ n
  kappa : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2
  j_pos : 1 ≤ j
  jq : (j : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1
  gam_ge : 80 ≤ gamJ n d j
  Cj_ge : 10 * cEJ C₀ b₀ ≤ Cj
  Cj_ge' : 10 * cEdge C₀ b₀ j ≤ Cj
  s_pos : 1 < s
  s_le : s ≤ m
  s_empty : 10 * (s * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) ≤ d

namespace SlowHyp

variable {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
include H

omit [DecidableEq V] in
theorem dn_le : (d : ℝ) / n ≤ 1 := by
  have := H.d_le; have := H.n_pos
  rw [div_le_one (by exact_mod_cast H.n_pos)]; exact_mod_cast H.d_le

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] H in
theorem dn_nonneg : 0 ≤ (d : ℝ) / n := by positivity

omit [DecidableEq V] in
theorem b₀_pos : 0 < b₀ := by
  have hn := H.n_pos; have hd := H.d_pos
  have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
  by_contra hc; push Not at hc
  nlinarith [H.kappa, sq_nonneg m]

omit [DecidableEq V] in
theorem pJ_pos : 0 < pJ n d j := by
  have h := pJ_ge H.jq H.dn_le SlowHyp.dn_nonneg
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast H.j_pos
  have hd : (0 : ℝ) < (d : ℝ) / n := by
    have := H.n_pos; have := H.d_pos; positivity
  have : 0 < (j : ℝ) * ((d : ℝ) / n) ^ 2 / 2 := by positivity
  linarith

omit [DecidableEq V] in
theorem gam_pos : 0 < gamJ n d j := by linarith [H.gam_ge]

/-- `Pr(x ∈ J) = γ/d`. -/
theorem incl_J [Nonempty V] (x : V) :
    (jZ V j).prob (fun zs => x ∈ jJ G zs) = gamJ n d j / d := by
  rw [jDist_incl H.srg, gamJ]
  have : (d : ℝ) ≠ 0 := by have := H.d_pos; positivity
  rw [mul_div_cancel_left₀ _ this]
  rfl

end SlowHyp

/-! ### The mean size and the edges of one step -/

/-- `Pr(x, y ∈ J) ≤ [x = y] p_J + j(d/n)⁴(1 + 4R²[x ~ y]) + j²(d/n)⁴`. -/
theorem slow_pair_le [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    (x y : V) :
    (jZ V j).prob (fun zs => x ∈ jJ G zs ∧ y ∈ jJ G zs) ≤
      (if x = y then pJ n d j else 0) +
        j * ((d : ℝ) / n) ^ 4 * (1 + 4 * R ^ 2 * (if G.Adj x y then 1 else 0)) +
        (j : ℝ) ^ 2 * ((d : ℝ) / n) ^ 4 := by
  have hn := H.n_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) ≤ if G.Adj x y then 1 else 0 := by split_ifs <;> norm_num
  have h0 : 0 ≤ (j : ℝ) * ((d : ℝ) / n) ^ 4 * (1 + 4 * R ^ 2 * (if G.Adj x y then 1 else 0)) := by
    positivity
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    have e : (jZ V j).prob (fun zs => x ∈ jJ G zs ∧ x ∈ jJ G zs) = pJ n d j := by
      rw [show (jZ V j).prob (fun zs => x ∈ jJ G zs ∧ x ∈ jJ G zs) =
        (jZ V j).prob (fun zs => x ∈ jJ G zs) from FDist.prob_congr _ fun _ => and_self_iff,
        H.incl_J, gamJ]
      have : (d : ℝ) ≠ 0 := by have := H.d_pos; positivity
      field_simp
    rw [e]
    have : (0 : ℝ) ≤ (j : ℝ) ^ 2 * ((d : ℝ) / n) ^ 4 := by positivity
    linarith
  · rw [ite_eq_right hxy, zero_add]
    refine (jDist_incl2_le H.srg j x y).trans ?_
    have hc := codeg_sq_le' H.srg H.pair hxy
    have e : ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ 2 = (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 / n ^ 2 := by
      ring
    have e2 : (((d : ℝ) ^ 2 / n) ^ 2 + 4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 2 *
        (if G.Adj x y then 1 else 0)) / n ^ 2 =
        ((d : ℝ) / n) ^ 4 * (1 + 4 * R ^ 2 * (if G.Adj x y then 1 else 0)) := by
      field_simp
    have h1 : ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ 2 ≤
        ((d : ℝ) / n) ^ 4 * (1 + 4 * R ^ 2 * (if G.Adj x y then 1 else 0)) := by
      rw [e, ← e2]; gcongr
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hj
    linarith

/-- `∑_{x,y ∈ Y} Pr(x, y ∈ J) ≤ |Y| p_J + j(d/n)⁴(|Y|² + 4R² e(Y,Y)) + j²(d/n)⁴|Y|²`. -/
theorem slow_sum_pair_le [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (Y : Finset V) :
    ∑ x ∈ Y, ∑ y ∈ Y, (jZ V j).prob (fun zs => x ∈ jJ G zs ∧ y ∈ jJ G zs) ≤
      #Y * pJ n d j + j * ((d : ℝ) / n) ^ 4 * ((#Y : ℝ) ^ 2 + 4 * R ^ 2 * eST G Y Y) +
        (j : ℝ) ^ 2 * ((d : ℝ) / n) ^ 4 * (#Y : ℝ) ^ 2 := by
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => slow_pair_le H x y).trans (le_of_eq ?_)
  simp only [sum_add_distrib, mul_add, mul_one]
  rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]
  rw [eST_eq_sum]
  simp only [← mul_sum, sum_const, nsmul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **The mean size**: `𝔼|U'| ≤ C_E(γ|U| + R)` for `1 ≤ |U|`. -/
theorem slow_exp_card_le [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {st : St V} (hU : st.1.Nonempty) :
    (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).exp (fun st' => (#st'.1 : ℝ)) ≤
      cEJ C₀ b₀ * (gamJ n d j * #st.1 + R) := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hb₀ := H.b₀_pos
  have hpJ := H.pJ_pos
  have hγ := H.gam_pos
  have hs : wMassG G (jZ V j) (jJ G) (gamJ n d j) st.1 ≤ 1 ∧ 0 ≤ gamJ n d j := by
    refine ⟨?_, hγ.le⟩
    rw [wMassG_eq hd hγ H.incl_J st.1 hU, div_le_one (by
      have := hU.card_pos; positivity)]
    exact_mod_cast card_nbhdSet_le h st.1
  rw [wGen_exp_card hs, exp_card_inter_sq]
  set N := nbhdSet G st.1
  set U := st.1
  have hU1 : (1 : ℝ) ≤ #U := by exact_mod_cast hU.card_pos
  have hX : (#N : ℝ) ≤ d * #U := by exact_mod_cast card_nbhdSet_le h U
  have he := eST_nbhdSet_le' h hP hn hd U
  set q : ℝ := ((d : ℝ) / n) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hq4 : ((d : ℝ) / n) ^ 4 = q * q := by rw [hq]; ring
  have hpJq := pJ_ge H.jq H.dn_le SlowHyp.dn_nonneg
  rw [← hq] at hpJq
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast H.j_pos
  set γ₁ : ℝ := d * q with hγ₁
  have hγγ₁ : (j : ℝ) * γ₁ ≤ 2 * gamJ n d j := by
    rw [gamJ, hγ₁]
    calc (j : ℝ) * (d * q) = 2 * (d * ((j : ℝ) * q / 2)) := by ring
      _ ≤ 2 * (d * pJ n d j) := by gcongr
  have hκ3 := R2kappa3 hP hn hd H.kappa
  have hRqκ : R ^ 2 * (q * ((d : ℝ) ^ 2 / n)) ≤ C₀ ^ 2 * b₀ := by
    have e : q * ((d : ℝ) ^ 2 / n) = ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2 := by
      rw [hq]; field_simp
    rw [e, ← mul_div_assoc]; exact hκ3
  have hsum := slow_sum_pair_le H N
  rw [hq4] at hsum
  have hden : 0 < gamJ n d j * #U := by positivity
  rw [div_le_iff₀ hden]
  set C₃ : ℝ := 3 + 4 * C₀ ^ 2
  have hC₃ : 0 ≤ C₃ := by positivity
  -- the four terms
  have t1 : (#N : ℝ) * pJ n d j ≤ gamJ n d j * #U := by
    rw [gamJ]
    calc (#N : ℝ) * pJ n d j ≤ d * #U * pJ n d j := by gcongr
      _ = d * pJ n d j * #U := by ring
  have hjq : (j : ℝ) * q / 2 ≤ pJ n d j := hpJq
  have t24 : (j : ℝ) * (q * q) * (#N : ℝ) ^ 2 + (j : ℝ) ^ 2 * (q * q) * (#N : ℝ) ^ 2 ≤
      8 * gamJ n d j * #U * (gamJ n d j * #U) := by
    have hN2 : (#N : ℝ) ^ 2 ≤ (d * #U) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    have e1 : ((j : ℝ) + j ^ 2) * (q * q) * (d * #U) ^ 2 =
        (j + 1) * (j * q * d * #U) * (q * d * #U) := by ring
    have h1 : ((j : ℝ) + j ^ 2) * (q * q) * (#N : ℝ) ^ 2 ≤
        ((j : ℝ) + j ^ 2) * (q * q) * (d * #U) ^ 2 := by gcongr
    have h2 : (j : ℝ) * q * d * #U ≤ 2 * gamJ n d j * #U := by
      rw [gamJ]
      calc (j : ℝ) * q * d * #U = 2 * (d * ((j : ℝ) * q / 2)) * #U := by ring
        _ ≤ 2 * (d * pJ n d j) * #U := by gcongr
    have h3 : ((j : ℝ) + 1) * (q * d * #U) ≤ 2 * ((j : ℝ) * q * d * #U) := by
      have : (0 : ℝ) ≤ q * d * #U := by positivity
      nlinarith
    calc (j : ℝ) * (q * q) * (#N : ℝ) ^ 2 + (j : ℝ) ^ 2 * (q * q) * (#N : ℝ) ^ 2 =
          ((j : ℝ) + j ^ 2) * (q * q) * (#N : ℝ) ^ 2 := by ring
      _ ≤ ((j : ℝ) + j ^ 2) * (q * q) * (d * #U) ^ 2 := h1
      _ = (j * q * d * #U) * (((j : ℝ) + 1) * (q * d * #U)) := by ring
      _ ≤ (2 * gamJ n d j * #U) * (2 * ((j : ℝ) * q * d * #U)) := by
          gcongr
      _ ≤ (2 * gamJ n d j * #U) * (2 * (2 * gamJ n d j * #U)) := by gcongr
      _ = 8 * gamJ n d j * #U * (gamJ n d j * #U) := by ring
  have t3 : (j : ℝ) * (q * q) * (4 * R ^ 2 * eST G N N) ≤
      (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U) * (gamJ n d j * #U) := by
    have hγU : (j : ℝ) * q * d * #U ≤ 2 * (gamJ n d j * #U) := by
      rw [gamJ]
      calc (j : ℝ) * q * d * #U = 2 * (d * ((j : ℝ) * q / 2) * #U) := by ring
        _ ≤ 2 * (d * pJ n d j * #U) := by gcongr
    have hℓ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
    have hκ0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 / n := by positivity
    -- `q e(N,N) ≤ d|U| (2R q κ + C₃ |U| q κ)`
    have he' : q * (eST G N N : ℝ) ≤ d * #U * (2 * R * (q * ((d : ℝ) ^ 2 / n)) +
        C₃ * #U * (q * ((d : ℝ) ^ 2 / n))) := by
      calc q * (eST G N N : ℝ) ≤ q * (#U * (d * ℓ) + (#U : ℝ) ^ 2 * (C₃ * d * ((d : ℝ) ^ 2 / n))) := by
            gcongr
        _ ≤ q * (#U * (d * (2 * R * ((d : ℝ) ^ 2 / n))) +
              (#U : ℝ) ^ 2 * (C₃ * d * ((d : ℝ) ^ 2 / n))) := by gcongr
        _ = d * #U * (2 * R * (q * ((d : ℝ) ^ 2 / n)) + C₃ * #U * (q * ((d : ℝ) ^ 2 / n))) := by
            ring
    have hR2 : R ^ 2 * (d * #U * (2 * R * (q * ((d : ℝ) ^ 2 / n)) +
        C₃ * #U * (q * ((d : ℝ) ^ 2 / n)))) ≤
        d * #U * (2 * R * (C₀ ^ 2 * b₀) + C₃ * #U * (C₀ ^ 2 * b₀)) := by
      have e : R ^ 2 * (d * #U * (2 * R * (q * ((d : ℝ) ^ 2 / n)) +
          C₃ * #U * (q * ((d : ℝ) ^ 2 / n)))) =
          d * #U * (2 * R * (R ^ 2 * (q * ((d : ℝ) ^ 2 / n))) +
            C₃ * #U * (R ^ 2 * (q * ((d : ℝ) ^ 2 / n)))) := by ring
      rw [e]; gcongr
    calc (j : ℝ) * (q * q) * (4 * R ^ 2 * eST G N N) =
          4 * ((j : ℝ) * q) * (R ^ 2 * (q * (eST G N N : ℝ))) := by ring
      _ ≤ 4 * ((j : ℝ) * q) * (R ^ 2 * (d * #U * (2 * R * (q * ((d : ℝ) ^ 2 / n)) +
            C₃ * #U * (q * ((d : ℝ) ^ 2 / n))))) := by gcongr
      _ ≤ 4 * ((j : ℝ) * q) * (d * #U * (2 * R * (C₀ ^ 2 * b₀) + C₃ * #U * (C₀ ^ 2 * b₀))) := by
          gcongr
      _ = 4 * ((j : ℝ) * q * d * #U) * (2 * R * (C₀ ^ 2 * b₀) + C₃ * #U * (C₀ ^ 2 * b₀)) := by
          ring
      _ ≤ 4 * (2 * (gamJ n d j * #U)) * (2 * R * (C₀ ^ 2 * b₀) + C₃ * #U * (C₀ ^ 2 * b₀)) := by
          gcongr
      _ = (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U) * (gamJ n d j * #U) := by ring
  -- combine
  have hγU1 : 1 ≤ gamJ n d j * #U := by
    have : (80 : ℝ) * 1 ≤ gamJ n d j * #U := mul_le_mul H.gam_ge hU1 (by norm_num) hγ.le
    linarith
  have hUγ : (#U : ℝ) ≤ gamJ n d j * #U := by
    have : 1 * (#U : ℝ) ≤ gamJ n d j * #U := mul_le_mul_of_nonneg_right (by linarith [H.gam_ge])
      (by positivity)
    linarith
  have hfin : cEJ C₀ b₀ * (gamJ n d j * #U + R) * (gamJ n d j * #U) ≥
      (gamJ n d j * #U) + 8 * gamJ n d j * #U * (gamJ n d j * #U) +
        (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U) * (gamJ n d j * #U) := by
    have hg0 : 0 ≤ gamJ n d j * #U := by positivity
    have e : cEJ C₀ b₀ * (gamJ n d j * #U + R) * (gamJ n d j * #U) =
        (9 * (gamJ n d j * #U) + 8 * C₃ * C₀ ^ 2 * b₀ * (gamJ n d j * #U) +
          16 * C₀ ^ 2 * b₀ * (gamJ n d j * #U) + cEJ C₀ b₀ * R) * (gamJ n d j * #U) := by
      unfold cEJ; ring
    rw [e]
    have a1 : 8 * C₃ * C₀ ^ 2 * b₀ * #U ≤ 8 * C₃ * C₀ ^ 2 * b₀ * (gamJ n d j * #U) := by
      gcongr
    have a2 : 16 * C₀ ^ 2 * b₀ * R ≤ cEJ C₀ b₀ * R := by
      unfold cEJ; gcongr
      have : 0 ≤ 8 * C₃ * C₀ ^ 2 * b₀ := by positivity
      linarith
    have a3 : 0 ≤ 16 * C₀ ^ 2 * b₀ * (gamJ n d j * #U) := by positivity
    have key : 1 + 8 * (gamJ n d j * #U) + (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U) ≤
        9 * (gamJ n d j * #U) + 8 * C₃ * C₀ ^ 2 * b₀ * (gamJ n d j * #U) +
          16 * C₀ ^ 2 * b₀ * (gamJ n d j * #U) + cEJ C₀ b₀ * R := by linarith
    have := mul_le_mul_of_nonneg_right key hg0
    have e2 : (1 + 8 * (gamJ n d j * #U) + (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U)) *
        (gamJ n d j * #U) = (gamJ n d j * #U) + 8 * gamJ n d j * #U * (gamJ n d j * #U) +
          (16 * C₀ ^ 2 * b₀ * R + 8 * C₃ * C₀ ^ 2 * b₀ * #U) * (gamJ n d j * #U) := by ring
    rw [← e2]; exact this
  linarith

set_option maxHeartbeats 1000000 in
/-- **The edges**: `𝔼[e(U',U')/|U'|] ≤ c_{edge} m` for `|U| ≤ m`. -/
theorem slow_exp_edges_le [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {st : St V} (hU : st.1.Nonempty)
    (hUm : (#st.1 : ℝ) ≤ m) :
    (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).exp
        (fun st' => (eST G st'.1 st'.1 : ℝ) / #st'.1) ≤ cEdge C₀ b₀ j * m := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hRm := hP.R_le
  have hb₀ := H.b₀_pos
  have hγ := H.gam_pos
  have hs : wMassG G (jZ V j) (jJ G) (gamJ n d j) st.1 ≤ 1 ∧ 0 ≤ gamJ n d j := by
    refine ⟨?_, hγ.le⟩
    rw [wMassG_eq hd hγ H.incl_J st.1 hU, div_le_one (by
      have := hU.card_pos; positivity)]
    exact_mod_cast card_nbhdSet_le h st.1
  rw [wGen_exp_edges hs, exp_eST_inter]
  set N := nbhdSet G st.1
  set U := st.1
  have hU1 : (1 : ℝ) ≤ #U := by exact_mod_cast hU.card_pos
  set q : ℝ := ((d : ℝ) / n) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hpJq := pJ_ge H.jq H.dn_le SlowHyp.dn_nonneg
  rw [← hq] at hpJq
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast H.j_pos
  -- each edge
  have hedge : ∀ p ∈ (N ×ˢ N).filter (fun p => G.Adj p.1 p.2),
      (jZ V j).prob (fun zs => p.1 ∈ jJ G zs ∧ p.2 ∈ jJ G zs) ≤
        q * q * (j * (1 + 4 * R ^ 2) + (j : ℝ) ^ 2) := by
    intro p hp
    have hadj := (mem_filter.1 hp).2
    refine (slow_pair_le H p.1 p.2).trans (le_of_eq ?_)
    rw [ite_eq_right (G.ne_of_adj hadj), ite_eq_left hadj, show ((d : ℝ) / n) ^ 4 = q * q by rw [hq]; ring]
    ring
  have hC₃0 : (0 : ℝ) ≤ 3 + 4 * C₀ ^ 2 := by positivity
  have hcE : 0 ≤ cEdge C₀ b₀ j * m := by
    unfold cEdge
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (by positivity)) hb₀.le) (by linarith)
  refine div_le_of_le_mul₀ (by positivity) hcE ?_
  refine (sum_le_sum hedge).trans ?_
  rw [sum_const, nsmul_eq_mul, ← eST]
  have he := eST_nbhdSet_le' h hP hn hd U
  set C₃ : ℝ := 3 + 4 * C₀ ^ 2
  have hℓ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
  have hκ3 := R2kappa3 hP hn hd H.kappa
  have hqκ : R ^ 2 * (q * ((d : ℝ) ^ 2 / n)) ≤ C₀ ^ 2 * b₀ := by
    have e : q * ((d : ℝ) ^ 2 / n) = ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2 := by
      rw [hq]; field_simp
    rw [e, ← mul_div_assoc]; exact hκ3
  have hqκ' : q * ((d : ℝ) ^ 2 / n) ≤ C₀ ^ 2 * b₀ / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  -- `e(N,N) ≤ d|U|(2Rκ + C₃|U|κ)`
  have he' : (eST G N N : ℝ) ≤ d * #U * ((2 * R + C₃ * #U) * ((d : ℝ) ^ 2 / n)) := by
    refine he.trans ?_
    have : (#U : ℝ) * (d * ℓ) ≤ #U * (d * (2 * R * ((d : ℝ) ^ 2 / n))) := by gcongr
    have e : d * (#U : ℝ) * ((2 * R + C₃ * #U) * ((d : ℝ) ^ 2 / n)) =
        #U * (d * (2 * R * ((d : ℝ) ^ 2 / n))) + (#U : ℝ) ^ 2 * (C₃ * d * ((d : ℝ) ^ 2 / n)) := by
      ring
    rw [e]; linarith
  have hpJ : (j : ℝ) * q * d / 2 ≤ gamJ n d j := by
    rw [gamJ]
    calc (j : ℝ) * q * d / 2 = d * ((j : ℝ) * q / 2) := by ring
      _ ≤ d * pJ n d j := by gcongr
  have hden : (j : ℝ) * q * d / 2 * #U ≤ gamJ n d j * #U := by gcongr
  calc (eST G N N : ℝ) * (q * q * (j * (1 + 4 * R ^ 2) + (j : ℝ) ^ 2)) ≤
        d * #U * ((2 * R + C₃ * #U) * ((d : ℝ) ^ 2 / n)) *
          (q * q * (j * (1 + 4 * R ^ 2) + (j : ℝ) ^ 2)) := by gcongr
    _ = ((j : ℝ) * q * d / 2 * #U) *
          (2 * (2 * R + C₃ * #U) * (q * ((d : ℝ) ^ 2 / n)) * (1 + 4 * R ^ 2 + j)) := by
        field_simp
    _ ≤ (gamJ n d j * #U) *
          (2 * (2 * R + C₃ * #U) * (C₀ ^ 2 * b₀ / R ^ 2) * (1 + 4 * R ^ 2 + j)) := by
        gcongr
    _ ≤ (gamJ n d j * #U) * (cEdge C₀ b₀ j * m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hR2 : (1 + 4 * R ^ 2 + j) / R ^ 2 ≤ 5 + j := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ R ^ 2 := by nlinarith
          have : (j : ℝ) ≤ j * R ^ 2 := le_mul_of_one_le_right (by linarith) this
          linarith
        have h2R : 2 * R + C₃ * #U ≤ (2 * C₀ + C₃) * m := by
          have : 2 * R ≤ 2 * (C₀ * m) := by linarith
          have : C₃ * #U ≤ C₃ * m := by gcongr
          have e : (2 * C₀ + C₃) * m = 2 * (C₀ * m) + C₃ * m := by ring
          linarith
        calc 2 * (2 * R + C₃ * #U) * (C₀ ^ 2 * b₀ / R ^ 2) * (1 + 4 * R ^ 2 + j) =
              2 * (2 * R + C₃ * #U) * (C₀ ^ 2 * b₀) * ((1 + 4 * R ^ 2 + j) / R ^ 2) := by
              field_simp
          _ ≤ 2 * ((2 * C₀ + C₃) * m) * (C₀ ^ 2 * b₀) * (5 + j) := by gcongr
          _ = cEdge C₀ b₀ j * m := by unfold cEdge; ring
    _ = cEdge C₀ b₀ j * m * (gamJ n d j * #U) := by ring

open Classical in
/-- **Each conditioning of the slow process has probability at least `1/2`.** -/
theorem slowGood_prob [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {st : St V} (hU : st.1.Nonempty)
    (hUs : (#st.1 : ℝ) < s) :
    1 / 2 ≤ (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).prob
      fun st' => slowGood G n d j Cj m R st.1 st'.1 := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hb₀ := H.b₀_pos
  have hγ := H.gam_pos
  have hU0 : (0 : ℝ) < #st.1 := by exact_mod_cast hU.card_pos
  have hs : wMassG G (jZ V j) (jJ G) (gamJ n d j) st.1 ≤ 1 ∧ 0 ≤ gamJ n d j := by
    refine ⟨?_, hγ.le⟩
    rw [wMassG_eq hd hγ H.incl_J st.1 hU, div_le_one (by positivity)]
    exact_mod_cast card_nbhdSet_le h st.1
  set D := wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st
  have hcEJ : 0 < cEJ C₀ b₀ := by unfold cEJ; positivity
  have hcEd : 0 < cEdge C₀ b₀ j := by unfold cEdge; positivity
  have hCj : 0 < Cj := by linarith [H.Cj_ge]
  -- the empty outcome
  have h0 : D.prob (fun st' => ¬ st'.1.Nonempty) ≤ 1 / 10 := by
    rw [D.prob_not, wGen_prob_ne hs, wMassG_eq hd hγ H.incl_J st.1 hU, ← wMass_eq h hd hU]
    refine (one_sub_wMass_le h hP hd hU).trans ?_
    rw [div_le_iff₀ hdR]
    have hc : 0 ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by positivity
    have := H.s_empty
    have : (#st.1 : ℝ) * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) ≤ s * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) :=
      mul_le_mul_of_nonneg_right hUs.le hc
    linarith
  -- the lower tail
  have h1 : D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < gamJ n d j / 40 * #st.1) ≤ 1 / 40 := by
    refine (wGen_prob_small hs (by positivity)).trans (le_of_eq ?_)
    field_simp
  -- the upper tail
  have h2 : D.prob (fun st' => Cj * (gamJ n d j * #st.1 + R) < #st'.1) ≤ 1 / 10 := by
    have hT : 0 < Cj * (gamJ n d j * #st.1 + R) := by positivity
    refine (D.markov' (fun _ _ => Nat.cast_nonneg _) hT).trans ?_
    rw [div_le_iff₀ hT]
    have := slow_exp_card_le H (st := st) hU
    have hC : cEJ C₀ b₀ ≤ Cj / 10 := by linarith [H.Cj_ge]
    calc D.exp (fun st' => (#st'.1 : ℝ)) ≤ cEJ C₀ b₀ * (gamJ n d j * #st.1 + R) := this
      _ ≤ Cj / 10 * (gamJ n d j * #st.1 + R) := by gcongr
      _ = 1 / 10 * (Cj * (gamJ n d j * #st.1 + R)) := by ring
  -- the edges
  have h3 : D.prob (fun st' => Cj * m * #st'.1 < (eST G st'.1 st'.1 : ℝ)) ≤ 1 / 10 := by
    have hT : 0 < Cj * m := by positivity
    have hle : D.prob (fun st' => Cj * m * #st'.1 < (eST G st'.1 st'.1 : ℝ)) ≤
        D.prob (fun st' => Cj * m < (eST G st'.1 st'.1 : ℝ) / #st'.1) := by
      refine D.prob_mono fun st' _ h' => ?_
      rcases Nat.eq_zero_or_pos #st'.1 with h0 | h0
      · rw [card_eq_zero.1 h0] at h'; simp [eST] at h'
      · have : (0 : ℝ) < #st'.1 := by exact_mod_cast h0
        rw [lt_div_iff₀ this]; linarith
    refine hle.trans ((D.markov' (fun _ _ => by positivity) hT).trans ?_)
    rw [div_le_iff₀ hT]
    have := slow_exp_edges_le H (st := st) hU (hUs.le.trans H.s_le)
    have hC : cEdge C₀ b₀ j ≤ Cj / 10 := by linarith [H.Cj_ge']
    calc D.exp (fun st' => (eST G st'.1 st'.1 : ℝ) / #st'.1) ≤ cEdge C₀ b₀ j * m := this
      _ ≤ Cj / 10 * m := by gcongr
      _ = 1 / 10 * (Cj * m) := by ring
  -- combine
  have hbad : D.prob (fun st' => ¬ slowGood G n d j Cj m R st.1 st'.1) ≤
      D.prob (fun st' => ¬ st'.1.Nonempty) +
        (D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < gamJ n d j / 40 * #st.1) +
          (D.prob (fun st' => Cj * (gamJ n d j * #st.1 + R) < #st'.1) +
            D.prob (fun st' => Cj * m * #st'.1 < (eST G st'.1 st'.1 : ℝ)))) := by
    refine le_trans (D.prob_mono fun st' _ hf => ?_) ((D.prob_or_le _ _).trans
      (add_le_add le_rfl ((D.prob_or_le _ _).trans (add_le_add le_rfl (D.prob_or_le _ _)))))
    unfold slowGood at hf
    by_cases hne : st'.1.Nonempty
    · right
      by_cases hlo : gamJ n d j / 40 * #st.1 ≤ #st'.1
      · right
        by_cases hhi : (#st'.1 : ℝ) ≤ Cj * (gamJ n d j * #st.1 + R)
        · right; push Not at hf; exact hf hlo hhi
        · left; exact not_le.1 hhi
      · left; exact ⟨hne, not_le.1 hlo⟩
    · left; exact hne
  rw [D.prob_not] at hbad
  linarith

/-! ### The process -/

section Process

variable [Nonempty V]

open Classical in
variable (G) in
/-- One step of the slow process: a conditioned size-weighted step while `|U| < s`. -/
noncomputable def slowK (n d j : ℕ) (Cj m R s : ℝ) (st : St V) : FDist (St V) :=
  if (#st.1 : ℝ) < s then
    (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).cond
      (fun st' => slowGood G n d j Cj m R st.1 st'.1)
  else FDist.pure st

open Classical in
variable (G) in
/-- The last step: as `slowK`, but stopped trajectories are sent to the empty set. -/
noncomputable def slowFin (n d j : ℕ) (Cj m R s : ℝ) (st : St V) : FDist (St V) :=
  if (#st.1 : ℝ) < s then
    (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).cond
      (fun st' => slowGood G n d j Cj m R st.1 st'.1)
  else FDist.pure (∅, st.2)

variable (G) in
/-- The slow process at time `i`. -/
noncomputable def slowProc (n d j : ℕ) (Cj m R s : ℝ) : ℕ → FDist (St V)
  | 0 => singStart
  | i + 1 => (slowProc n d j Cj m R s i).bind (slowK G n d j Cj m R s)

/-- Outcomes of a general size-weighted step. -/
theorem wGen_supp {j : ℕ} {γ : ℝ} (st : St V) :
    (wGen G (jZ V j) (jJ G) jVs γ st).AllSupp fun st' =>
      (Vis G st.2 st.1 → Vis G st'.2 st'.1) ∧ #st'.2 ≤ #st.2 + 2 * j ∧
        st'.1 ⊆ nbhdSet G st.1 := by
  refine FDist.allSupp_map fun o _ => ?_
  cases o with
  | none => exact ⟨fun _ => vis_empty, by simp, empty_subset _⟩
  | some zs =>
    refine ⟨fun hv => ?_, ?_, inter_subset_left⟩
    · simp only [Option.elim]
      refine ((hv.mono subset_union_left).nbhdSet).inter ?_
      refine Vis.biUnion fun k _ => ?_
      have h1 : (zs k).1 ∈ st.2 ∪ jVs zs :=
        mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, by simp⟩)
      have h2 : (zs k).2 ∈ st.2 ∪ jVs zs :=
        mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, by simp⟩)
      exact (vis_nbhd h1).inter (vis_nbhd h2)
    · simp only [Option.elim]
      exact (card_union_le _ _).trans (by have := card_jVs_le zs; omega)

open Classical in
/-- Outcomes of a conditioned step from an active state. -/
theorem slowK_supp_active {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {st : St V} (hU : st.1.Nonempty) (hUs : (#st.1 : ℝ) < s) :
    ((wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).cond
        fun st' => slowGood G n d j Cj m R st.1 st'.1).AllSupp fun st' =>
      slowGood G n d j Cj m R st.1 st'.1 ∧ (Vis G st.2 st.1 → Vis G st'.2 st'.1) ∧
        #st'.2 ≤ #st.2 + 2 * j := by
  have hpos : 0 < (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).prob
      fun st' => slowGood G n d j Cj m R st.1 st'.1 :=
    lt_of_lt_of_le (by norm_num) (slowGood_prob H hU hUs)
  exact (FDist.allSupp_cond hpos).and (((wGen_supp st).mono fun _ h => ⟨h.1, h.2.1⟩).cond _)

omit [Nonempty V] in
omit [DecidableEq V] in
theorem slowGood_ne {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {U U' : Finset V} (hU : U.Nonempty) (hg : slowGood G n d j Cj m R U U') : U'.Nonempty := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have := H.gam_pos
  have : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) hg.1
  exact card_pos.1 (by exact_mod_cast this)

/-- **Invariants of the slow process.** -/
theorem slowProc_supp {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (i : ℕ) :
    (slowProc G n d j Cj m R s i).AllSupp fun st => st.1.Nonempty ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ 1 + 2 * j * i ∧ (s ≤ #st.1 ∨ (gamJ n d j / 40) ^ i ≤ #st.1) ∧
      (eST G st.1 st.1 : ℝ) ≤ Cj * m * #st.1 := by
  have hγ := H.gam_pos
  have hCj : 0 ≤ Cj := le_trans (by unfold cEJ; have := H.b₀_pos; positivity) H.Cj_ge
  have hm : 0 ≤ m := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).1
  induction i with
  | zero =>
    refine FDist.allSupp_map fun z _ => ⟨singleton_nonempty z,
      vis_singleton (mem_singleton_self z), by simp, Or.inr (by simp), ?_⟩
    have : eST G {z} {z} = 0 := by
      unfold eST
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      simp only [mem_product, mem_singleton] at hp
      rw [hp.1, hp.2]; exact G.irrefl
    rw [this]; simp only [Nat.cast_zero]; positivity
  | succ i ih =>
    refine ih.bind fun st ⟨hne, hvis, hcard, hsize, hedge⟩ => ?_
    unfold slowK
    split_ifs with hs
    · refine (slowK_supp_active H hne hs).mono fun st' ⟨hg, hv, hc⟩ => ⟨slowGood_ne H hne hg,
        hv hvis, ?_, Or.inr ?_, hg.2.2⟩
      · have : 2 * j * i + 2 * j = 2 * j * (i + 1) := by ring
        omega
      rcases hsize with h1 | h1
      · exact absurd h1 (not_le.2 hs)
      · have hq : 0 ≤ gamJ n d j / 40 := by positivity
        calc (gamJ n d j / 40) ^ (i + 1) = gamJ n d j / 40 * (gamJ n d j / 40) ^ i := by ring
          _ ≤ gamJ n d j / 40 * #st.1 := mul_le_mul_of_nonneg_left h1 hq
          _ ≤ #st'.1 := hg.1
    · refine FDist.allSupp_pure ⟨hne, hvis, ?_, Or.inl (not_lt.1 hs), hedge⟩
      have : 2 * j * i ≤ 2 * j * (i + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

/-- **Outcomes of the last step.** -/
theorem slowFin_supp {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (i : ℕ) :
    ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).AllSupp fun st =>
      Vis G st.2 st.1 ∧ #st.2 ≤ 1 + 2 * j * (i + 1) ∧
      (#st.1 : ℝ) ≤ Cj * (gamJ n d j * s + R) ∧ (eST G st.1 st.1 : ℝ) ≤ Cj * m * #st.1 := by
  have hγ := H.gam_pos
  have hCj : 0 ≤ Cj := le_trans (by unfold cEJ; have := H.b₀_pos; positivity) H.Cj_ge
  have hR := H.pair.R_ge
  refine (slowProc_supp H i).bind fun st hst => ?_
  obtain ⟨hne, hvis, hcard, -⟩ := hst
  unfold slowFin
  split_ifs with hs
  · refine (slowK_supp_active H hne hs).mono fun st' h' => ?_
    obtain ⟨hg, hv, hc⟩ := h'
    have e : 2 * j * i + 2 * j = 2 * j * (i + 1) := by ring
    refine ⟨hv hvis, by omega, ?_, hg.2.2⟩
    calc (#st'.1 : ℝ) ≤ Cj * (gamJ n d j * #st.1 + R) := hg.2.1
      _ ≤ Cj * (gamJ n d j * s + R) := by gcongr
  · have : 2 * j * i ≤ 2 * j * (i + 1) := Nat.mul_le_mul_left _ (by omega)
    refine FDist.allSupp_pure ⟨vis_empty, by simp only; omega, ?_, by simp [eST]⟩
    simp only [card_empty, Nat.cast_zero]
    have := H.gam_pos
    exact mul_nonneg hCj (by nlinarith [H.s_pos])

/-- **Telescoping**: `Pr(stop at i + 1) = Pr(active at i) - Pr(active at i + 1)`. -/
theorem slowFin_tele {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (i : ℕ) :
    ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => s ≤ #st.1) =
      (slowProc G n d j Cj m R s i).prob (fun st => (#st.1 : ℝ) < s) -
        (slowProc G n d j Cj m R s (i + 1)).prob (fun st => (#st.1 : ℝ) < s) := by
  have hs0 : 0 < s := by linarith [H.s_pos]
  set D := slowProc G n d j Cj m R s i
  rw [show slowProc G n d j Cj m R s (i + 1) = D.bind (slowK G n d j Cj m R s) from rfl,
    FDist.prob_bind, FDist.prob_bind, FDist.prob_eq_exp D, ← FDist.exp_sub]
  refine D.exp_congr fun st _ => ?_
  unfold slowFin slowK
  split_ifs with hR
  · rw [FDist.prob_not' _ (fun st' : St V => (#st'.1 : ℝ) < s) (fun st' : St V => s ≤ #st'.1)
      (fun _ => not_lt)]
  · rw [FDist.prob_pure, FDist.prob_pure, ite_eq_right hR]
    simp only [card_empty, Nat.cast_zero, sub_zero]
    rw [ite_eq_right (not_le.2 hs0)]

/-- **The stopping time**: all trajectories stop by time `k` if `(γ/40)ᵏ ≥ s`, and the
stopping probabilities sum to one. -/
theorem slow_stop_sum {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {k : ℕ}
    (hk : s ≤ (gamJ n d j / 40) ^ k) :
    ∑ i ∈ range k, ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
      (fun st => s ≤ #st.1) = 1 := by
  simp_rw [slowFin_tele H]
  rw [sum_range_sub' (fun i => (slowProc G n d j Cj m R s i).prob (fun st => (#st.1 : ℝ) < s))]
  have h0 : (slowProc G n d j Cj m R s 0).prob (fun st => (#st.1 : ℝ) < s) = 1 := by
    refine FDist.prob_eq_one_of_allSupp ?_
    refine FDist.allSupp_map fun z _ => ?_
    simp only [card_singleton, Nat.cast_one]; exact H.s_pos
  have hk' : (slowProc G n d j Cj m R s k).prob (fun st => (#st.1 : ℝ) < s) = 0 := by
    refine FDist.prob_eq_zero_of_allSupp ((slowProc_supp H k).mono fun st h' => ?_)
    rcases h'.2.2.2.1 with h1 | h1
    · exact not_lt.2 h1
    · exact not_lt.2 (hk.trans h1)
  rw [h0, hk', sub_zero]

end Process

end WLUpper
