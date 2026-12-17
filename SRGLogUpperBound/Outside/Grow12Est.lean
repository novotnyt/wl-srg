/-
# Growth by intersections: one size-weighted step (Section 12.3)

The step `hStep` is the size-weighted step (Definition 10.2) with `J` the union of `j`
independent `e`-fold neighbourhood intersections (`hJ`) and `γ = d Pr(x ∈ J)` (`gH`). For a
nonempty set `U`:
* `hStep_death` — the step dies with probability at most `|U| κ(1 + 2R)/d`;
* `hStep_exp_card_le` — `𝔼|U'| ≤ C_E(γ|U| + R)` with `C_E = 20 + 16C₀²` (`cEH`), from the mask
  bound `hJ_mask` and `e(N(U), N(U)) ≤ |U|dλ + |U|²(3 + 4C₀²)dκ`;
* `hStep_win` — the outcome lies in the *growth window* `γ|U|/K ≤ |U'| ≤ K(γ|U| + R)`
  (`win`) with probability at least `1 - |U|κ(1 + 2R)/d - (1 + C_E)/K`.
-/
import SRGLogUpperBound.Outside.Grow12Mix

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `γ = d Pr(x ∈ J)`. -/
noncomputable def gH (n d e j : ℕ) : ℝ := d * pH n d e j

/-- `C_E = 20 + 16C₀²`. -/
noncomputable def cEH (C₀ : ℝ) : ℝ := 20 + 16 * C₀ ^ 2

/-- The growth window `γ|U|/K ≤ |U'| ≤ K(γ|U| + R)`. -/
def win (γ K R : ℝ) (U U' : Finset V) : Prop :=
  γ * #U / K ≤ #U' ∧ (#U' : ℝ) ≤ K * (γ * #U + R)

noncomputable instance (γ K R : ℝ) (U U' : Finset V) : Decidable (win γ K R U U') := by
  unfold win; infer_instance

section Step

variable [Nonempty V] {e j : ℕ}

variable (G) in
/-- **The size-weighted step with `J`** (Definition 10.2). -/
noncomputable def hStep (n d e j : ℕ) (st : St V) : FDist (St V) :=
  wGen G (hZ V e j) (hJ G) hVs (gH n d e j) st

theorem hJ_hp (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (x : V) :
    (hZ V e j).prob (fun ω => x ∈ hJ G ω) = gH n d e j / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hJ_incl h, gH]; field_simp

theorem hJ_hs (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hγ : 0 < gH n d e j) (U : Finset V) :
    wMassG G (hZ V e j) (hJ G) (gH n d e j) U ≤ 1 ∧ 0 ≤ gH n d e j := by
  refine ⟨?_, hγ.le⟩
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU; simp [wMassG]
  · rw [wMassG_eq hd hγ (hJ_hp h hd) U hU]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
    rw [div_le_one (by positivity)]
    exact_mod_cast card_nbhdSet_le h U

/-- `1 - |N(U)|/(d|U|) ≤ |U| κ(1 + 2R)/d`. -/
theorem one_sub_nbhd_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hd : 0 < d) {U : Finset V} (hU : U.Nonempty) :
    1 - (#(nbhdSet G U) : ℝ) / (d * #U) ≤ #U * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) / d := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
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

/-- **Death**: `Pr(U' = ∅) ≤ |U| κ(1 + 2R)/d`. -/
theorem hStep_death (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hd : 0 < d) (hγ : 0 < gH n d e j) {st : St V} (hU : st.1.Nonempty) :
    (hStep G n d e j st).prob (fun st' => ¬ st'.1.Nonempty) ≤
      #st.1 * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) / d := by
  rw [FDist.prob_not, hStep, wGen_prob_ne (hJ_hs h hd hγ st.1),
    wMassG_eq hd hγ (hJ_hp h hd) st.1 hU]
  exact one_sub_nbhd_le h hP hd hU

set_option maxHeartbeats 1000000 in
/-- **The mean size**: `𝔼|U'| ≤ C_E(γ|U| + R)` for `γ ≥ 1`. -/
theorem hStep_exp_card_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (hj : 1 ≤ j)
    (hq : (j : ℝ) * ((d : ℝ) / n) ^ e ≤ 1) (hβ : ((ℓ : ℝ) / d) ^ e * ((d : ℝ) ^ 2 / n) ≤ 2)
    (hγ : 1 ≤ gH n d e j) {st : St V} (hU : st.1.Nonempty) :
    (hStep G n d e j st).exp (fun st' => (#st'.1 : ℝ)) ≤ cEH C₀ * (gH n d e j * #st.1 + R) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ0 : 0 < gH n d e j := by linarith
  have hU0 : (1 : ℝ) ≤ #st.1 := by exact_mod_cast hU.card_pos
  have hR1 := hP.R_ge
  set U := st.1
  set N := nbhdSet G U
  set γ := gH n d e j with hγdef
  set Z := hZ V e j
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκdef
  have hκ0 : 0 < κ := by positivity
  set C₃ : ℝ := 3 + 4 * C₀ ^ 2 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  rw [hStep, wGen_exp_card (hJ_hs h hd hγ0 st.1), exp_card_inter_sq]
  -- the pair probabilities
  have hpr : ∀ x y, Z.prob (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) ≤
      (if x = y then γ / d else 0) +
        (γ / (d : ℝ) ^ 2) * (8 * γ + 4 * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_right (G.irrefl), mul_zero, add_zero]
      have e1 : Z.prob (fun ω => x ∈ hJ G ω ∧ x ∈ hJ G ω) = Z.prob (fun ω => x ∈ hJ G ω) :=
        Z.prob_congr fun ω => and_self_iff
      rw [e1, hJ_hp h hd]
      have : 0 ≤ γ / (d : ℝ) ^ 2 * (8 * γ) := by positivity
      linarith
    · rw [ite_eq_right hxy, zero_add]
      have hm := hJ_mask h hn hd hdn hj hq hP.mu_hi hβ hxy
      rw [← gH, ← hγdef] at hm
      have hf : (0 : ℝ) < (d : ℝ) ^ 2 / γ := by positivity
      rw [← le_div_iff₀' hf] at hm
      refine hm.trans (le_of_eq ?_)
      field_simp
  have hsum := sum_le_sum fun x (_ : x ∈ N) => sum_le_sum fun y (_ : y ∈ N) => hpr x y
  simp only [sum_add_distrib] at hsum
  have hdiag : ∑ x ∈ N, ∑ y ∈ N, (if x = y then γ / d else 0) = #N * (γ / d) := by
    rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]
  have hoff : ∑ x ∈ N, ∑ y ∈ N, (γ / (d : ℝ) ^ 2) *
      (8 * γ + 4 * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0)) =
      (γ / (d : ℝ) ^ 2) * (8 * γ * (#N : ℝ) ^ 2 + 4 * ((n : ℝ) / d) * eST G N N) := by
    rw [eST_eq_sum N]
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [hdiag, hoff] at hsum
  have hN : (#N : ℝ) ≤ d * #U := by exact_mod_cast card_nbhdSet_le h U
  have he := eST_nbhdSet_le' h hP hn hd U
  rw [← hκdef, ← hC₃] at he
  have hℓ : (ℓ : ℝ) ≤ 2 * R * κ := hP.lam_le
  -- bound the numerator by `γ|U| (1 + 8γ|U| + 8R + 4C₃|U|)`
  have t1 : (#N : ℝ) * (γ / d) ≤ γ * #U := by
    calc (#N : ℝ) * (γ / d) ≤ (d * #U) * (γ / d) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = γ * #U := by field_simp
  have t2 : (γ / (d : ℝ) ^ 2) * (8 * γ * (#N : ℝ) ^ 2) ≤ γ * #U * (8 * γ * #U) := by
    have : (#N : ℝ) ^ 2 ≤ (d * #U) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
    calc (γ / (d : ℝ) ^ 2) * (8 * γ * (#N : ℝ) ^ 2) ≤ (γ / (d : ℝ) ^ 2) * (8 * γ * (d * #U) ^ 2) := by
          gcongr
      _ = γ * #U * (8 * γ * #U) := by field_simp
  have t3 : (γ / (d : ℝ) ^ 2) * (4 * ((n : ℝ) / d) * eST G N N) ≤
      γ * #U * (8 * R + 4 * C₃ * #U) := by
    have h1 : (γ / (d : ℝ) ^ 2) * (4 * ((n : ℝ) / d) * eST G N N) ≤
        (γ / (d : ℝ) ^ 2) * (4 * ((n : ℝ) / d) * (#U * (d * ℓ) + (#U : ℝ) ^ 2 * (C₃ * d * κ))) := by
      gcongr
    refine h1.trans ?_
    have e1 : (γ / (d : ℝ) ^ 2) * (4 * ((n : ℝ) / d) * (#U * (d * ℓ) + (#U : ℝ) ^ 2 * (C₃ * d * κ)))
        = γ * #U * (4 * (n * ℓ / (d : ℝ) ^ 2) + 4 * C₃ * #U) := by
      rw [hκdef]; field_simp
    rw [e1]
    have h2 : (n : ℝ) * ℓ / (d : ℝ) ^ 2 ≤ 2 * R := by
      rw [div_le_iff₀ (by positivity)]
      have : (n : ℝ) * (2 * R * κ) = 2 * R * (d : ℝ) ^ 2 := by rw [hκdef]; field_simp
      have := mul_le_mul_of_nonneg_left hℓ hnR.le
      linarith
    have : 0 ≤ γ * #U := by positivity
    refine mul_le_mul_of_nonneg_left ?_ this
    linarith
  have hnum : ∑ x ∈ N, ∑ y ∈ N, Z.prob (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) ≤
      γ * #U * (1 + 8 * γ * #U + 8 * R + 4 * C₃ * #U) := by
    refine hsum.trans ?_
    calc #N * (γ / d) + (γ / (d : ℝ) ^ 2) *
          (8 * γ * (#N : ℝ) ^ 2 + 4 * ((n : ℝ) / d) * eST G N N) =
          #N * (γ / d) + (γ / (d : ℝ) ^ 2) * (8 * γ * (#N : ℝ) ^ 2) +
            (γ / (d : ℝ) ^ 2) * (4 * ((n : ℝ) / d) * eST G N N) := by ring
      _ ≤ γ * #U + γ * #U * (8 * γ * #U) + γ * #U * (8 * R + 4 * C₃ * #U) :=
          add_le_add (add_le_add t1 t2) t3
      _ = γ * #U * (1 + 8 * γ * #U + 8 * R + 4 * C₃ * #U) := by ring
  have hpos : (0 : ℝ) < γ * #U := by positivity
  rw [div_le_iff₀ hpos]
  refine hnum.trans ?_
  -- `1 + 8γ|U| + 8R + 4C₃|U| ≤ C_E(γ|U| + R)`
  have h4 : 1 + 8 * γ * #U + 8 * R + 4 * C₃ * #U ≤ cEH C₀ * (γ * #U + R) := by
    have hU1 : (#U : ℝ) ≤ γ * #U := le_mul_of_one_le_left (by linarith) hγ
    have h5 : 4 * C₃ * #U ≤ 4 * C₃ * (γ * #U) := mul_le_mul_of_nonneg_left hU1 (by positivity)
    have e : cEH C₀ = 8 + 4 * C₃ := by unfold cEH; rw [hC₃]; ring
    rw [e]
    have h6 : 12 * R ≤ 4 * C₃ * R := by
      have : (12 : ℝ) ≤ 4 * C₃ := by rw [hC₃]; nlinarith [sq_nonneg C₀]
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have e2 : (8 + 4 * C₃) * (γ * #U + R) =
        8 * γ * #U + 4 * C₃ * (γ * #U) + 8 * R + 4 * C₃ * R := by ring
    rw [e2]
    linarith
  calc γ * #U * (1 + 8 * γ * #U + 8 * R + 4 * C₃ * #U) ≤ γ * #U * (cEH C₀ * (γ * #U + R)) :=
        mul_le_mul_of_nonneg_left h4 hpos.le
    _ = cEH C₀ * (γ * #U + R) * (γ * #U) := by ring

/-- **The growth window** has probability at least `1 - |U|κ(1 + 2R)/d - (1 + C_E)/K`. -/
theorem hStep_win (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (hj : 1 ≤ j)
    (hq : (j : ℝ) * ((d : ℝ) / n) ^ e ≤ 1) (hβ : ((ℓ : ℝ) / d) ^ e * ((d : ℝ) ^ 2 / n) ≤ 2)
    (hγ : 1 ≤ gH n d e j) {K : ℝ} (hK : 0 < K) {st : St V} (hU : st.1.Nonempty) :
    1 - #st.1 * ((d : ℝ) ^ 2 / n * (1 + 2 * R)) / d - (1 + cEH C₀) / K ≤
      (hStep G n d e j st).prob (fun st' => win (gH n d e j) K R st.1 st'.1) := by
  have hγ0 : 0 < gH n d e j := by linarith
  have hU0 : (1 : ℝ) ≤ #st.1 := by exact_mod_cast hU.card_pos
  have hR1 := hP.R_ge
  set γ := gH n d e j
  set D := hStep G n d e j st
  have hcover : ∀ st' : St V, ¬ win γ K R st.1 st'.1 →
      (¬ st'.1.Nonempty ∨ (st'.1.Nonempty ∧ (#st'.1 : ℝ) < γ * #st.1 / K)) ∨
        K * (γ * #st.1 + R) < #st'.1 := by
    intro st' hw
    unfold win at hw
    by_cases hne : st'.1.Nonempty
    · by_cases h1 : γ * #st.1 / K ≤ #st'.1
      · right; push Not at hw; exact hw h1
      · left; right; exact ⟨hne, by push Not at h1; exact h1⟩
    · left; left; exact hne
  have hnot : D.prob (fun st' => ¬ win γ K R st.1 st'.1) ≤
      D.prob (fun st' => ¬ st'.1.Nonempty) +
        D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < γ * #st.1 / K) +
        D.prob (fun st' => K * (γ * #st.1 + R) < #st'.1) := by
    refine (D.prob_mono fun st' _ h' => hcover st' h').trans ?_
    refine (D.prob_or_le _ _).trans ?_
    have := D.prob_or_le (fun st' => ¬ st'.1.Nonempty)
      (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < γ * #st.1 / K)
    linarith
  have hd1 := hStep_death h hP hd hγ0 hU
  have hd2 : D.prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < γ * #st.1 / K) ≤ 1 / K := by
    have := wGen_prob_small (vs := hVs) (hJ_hs h hd hγ0 st.1) (t := γ * #st.1 / K)
      (by positivity)
    refine this.trans (le_of_eq ?_)
    have hg : gH n d e j = γ := rfl
    rw [hg]
    field_simp
  have hd3 : D.prob (fun st' => K * (γ * #st.1 + R) < #st'.1) ≤ cEH C₀ / K := by
    have hpos : 0 < K * (γ * #st.1 + R) := by positivity
    refine (D.markov' (f := fun st' => (#st'.1 : ℝ)) (fun _ _ => Nat.cast_nonneg _) hpos).trans ?_
    have hE := hStep_exp_card_le h hP hn hd hdn hj hq hβ hγ hU
    rw [div_le_div_iff₀ hpos hK]
    have : 0 < γ * #st.1 + R := by positivity
    calc D.exp (fun st' => (#st'.1 : ℝ)) * K ≤ cEH C₀ * (γ * #st.1 + R) * K :=
          mul_le_mul_of_nonneg_right hE hK.le
      _ = cEH C₀ * (K * (γ * #st.1 + R)) := by ring
  have hw := D.prob_not (fun st' => win γ K R st.1 st'.1)
  have e : (1 + cEH C₀) / K = 1 / K + cEH C₀ / K := by ring
  linarith

end Step

end WLUpper
