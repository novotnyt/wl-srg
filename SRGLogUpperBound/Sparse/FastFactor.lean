/-
# The factor of Proposition 10.4: the bounds `(10.4)`

Fix a stopping time `i + 1` and a level `[u, 2u)` (`u ≥ R`). Along trajectories that stop at
time `i + 1` with final size in `[u, 2u)`, the sizes at times `l ≤ i` satisfy
`|U_l| < R` and `|U_l| ≤ b_l = 2u(K/γ)^{i+1-l}`, since every step multiplies the size by at least
`γ/K` (`evB`). The events `evB l` decrease along the process (`fast_stepOK`), so Lemma 10.3 applies:
`a_l ≤ 2^l`, `Y_l ≤ Λ^{l+1} R` and, at the end, `Y ≤ Λ^{i+2} u`. Conditioning on the final event
(probability `α`) and removing the denominator `|U| < 2u` gives `(10.4)`:

* `Pr(z ∈ U) ≤ 2^{i+2} u/(nα)`,
* `Pr(x, y ∈ N(U)) ≤ 2Λ^{i+2} τ²/α` (`τ = du/n`),
* the repeated incidences of `S` are at most `ε_rep τ|S|` in expectation,
  `ε_rep = (4Λ^{i+1}/α)(b₀C₀²/R + 8b₀C₀⁵R/m)`.
-/
import SRGLogUpperBound.Sparse.FastProc
import SRGLogUpperBound.Sparse.Retention

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The size bounds at time `l` of a trajectory stopping at time `i + 1` in `[u, 2u)`. -/
def evB (n d : ℕ) (K R u : ℝ) (i l : ℕ) (U : Finset V) : Prop :=
  U.Nonempty ∧ (#U : ℝ) < R ∧ (#U : ℝ) ≤ 2 * u * (K / gam n d) ^ (i + 1 - l)

/-- The final level. -/
def levB (u : ℝ) (U : Finset V) : Prop := u ≤ #U ∧ (#U : ℝ) < 2 * u

/-- The constant `Λ` of the bounds on `Y`. -/
noncomputable def lamF (C₀ b₀ K : ℝ) : ℝ :=
  6 + 8 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * K ^ 3 + 8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2)

theorem nbhdSet_empty : nbhdSet G (∅ : Finset V) = ∅ := by
  ext v; simp [mem_nbhdSet]

theorem wStep_supp_sub (st : St V) :
    (wStep G d st).AllSupp fun st' => st'.1 ⊆ nbhdSet G st.1 := by
  refine FDist.allSupp_map fun o _ => ?_
  cases o with
  | none => exact empty_subset _
  | some z => exact inter_subset_left

omit [DecidableEq V] in
theorem FastHyp.gam_pos {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) : 0 < gam n d := by
  linarith [H.gam_ge, H.K_pos]

omit [DecidableEq V] in
/-- `γ/K · b_l = b_{l+1}`. -/
theorem gam_mul_b {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (u : ℝ) {i l : ℕ} (hl : l ≤ i) :
    gam n d * (2 * u * (K / gam n d) ^ (i + 1 - l)) / K = 2 * u * (K / gam n d) ^ (i - l) := by
  have hγ := H.gam_pos
  have hK : 0 < K := by linarith [H.K_pos]
  rw [show i + 1 - l = (i - l) + 1 by omega, pow_succ]
  field_simp

open Classical in
/-- From a state outside `evB l`, a step of the process cannot reach `evB (l+1)`, nor the
final level. -/
theorem fast_mono_core {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {st : St V} {b b' : ℝ}
    (hbb : gam n d * b / K = b') (hst : ¬ (st.1.Nonempty ∧ (#st.1 : ℝ) < R ∧ (#st.1 : ℝ) ≤ b))
    (hR : (#st.1 : ℝ) < R) :
    ((wStep G d st).cond fun st' => fastGood n d K R st.1 st'.1).AllSupp fun st' =>
      ¬ (st'.1.Nonempty ∧ (#st'.1 : ℝ) ≤ b') := by
  by_cases hne : st.1.Nonempty
  · refine (fastK_supp_active H hne hR).mono fun st' h' hev => ?_
    have hg := h'.1
    have hle := hev.2
    have hb : b < #st.1 := by
      by_contra hc; push Not at hc; exact hst ⟨hne, hR, hc⟩
    have hK : 0 < K := by linarith [H.K_pos]
    have : b' < gam n d * #st.1 / K := by
      rw [← hbb]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb H.gam_pos) hK
    linarith [hg.1]
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ((wStep_supp_sub st).cond _).mono fun st' hsub hev => ?_
    have hne' := hev.1
    rw [hne, nbhdSet_empty, subset_empty] at hsub
    rw [hsub] at hne'
    exact not_nonempty_empty hne'

open Classical in
/-- **The steps `l < i` satisfy the hypotheses of Lemma 10.3.** -/
theorem fast_stepOK [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (u : ℝ)
    {i l : ℕ} (hl : l < i) :
    WStepOK G d (fastProc G n d K R l) (fastK G n d K R) (evB n d K R u i l)
      (evB n d K R u i (l + 1)) (1 / 2) where
  pos := by norm_num
  mono st hst := by
    unfold fastK
    split_ifs with hR
    · refine (fast_mono_core H (gam_mul_b H u (le_of_lt hl)) hst hR).mono fun st' h' hev => ?_
      refine h' ⟨hev.1, ?_⟩
      have := hev.2.2
      rwa [show i + 1 - (l + 1) = i - l by omega] at this
    · refine FDist.allSupp_pure fun hev => hR hev.2.1
  ne st _ hst := hst.1
  step st _ hst := by
    refine ⟨fun U' => fastGood n d K R st.1 U', wMass_le_one H.srg H.d_pos hst.1, ?_, ?_⟩
    · unfold fastK; rw [ite_eq_left hst.2.1]
    · exact le_trans (by norm_num) (fastGood_prob H hst.1 hst.2.1)

open Classical in
/-- **The last step satisfies the hypotheses of Lemma 10.3.** -/
theorem fast_stepOK_fin [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ}
    (hu : 0 < u) (i : ℕ) :
    WStepOK G d (fastProc G n d K R i) (fastFin G n d K R) (evB n d K R u i i) (levB u)
      (1 / 2) where
  pos := by norm_num
  mono st hst := by
    unfold fastFin
    split_ifs with hR
    · have hbb := gam_mul_b H u (le_refl i)
      rw [Nat.sub_self, pow_zero, mul_one] at hbb
      refine (fast_mono_core H hbb hst hR).mono fun st' h' hev => h' ⟨?_, hev.2.le⟩
      have : (0 : ℝ) < #st'.1 := lt_of_lt_of_le hu hev.1
      exact card_pos.1 (by exact_mod_cast this)
    · refine FDist.allSupp_pure fun hev => ?_
      have := hev.1
      simp only [card_empty, Nat.cast_zero] at this
      linarith
  ne st _ hst := hst.1
  step st _ hst := by
    refine ⟨fun U' => fastGood n d K R st.1 U', wMass_le_one H.srg H.d_pos hst.1, ?_, ?_⟩
    · unfold fastFin; rw [ite_eq_left hst.2.1]
    · exact le_trans (by norm_num) (fastGood_prob H hst.1 hst.2.1)

/-! ### The start -/

theorem wexp_singStart_le [Nonempty V] (E : Finset V → Prop) {f : Finset V → ℝ}
    (hf : ∀ U, 0 ≤ f U) : wexp singStart E f ≤ (∑ z, f {z}) / Fintype.card V := by
  classical
  unfold wexp singStart
  rw [FDist.exp_map, FDist.exp_uniform]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (Nat.cast_nonneg _)
  simp only [card_singleton, Nat.cast_one, div_one]
  split_ifs
  · exact le_rfl
  · exact hf _

theorem aV_singStart [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (E : Finset V → Prop) (z : V) :
    aV n singStart E z ≤ 1 := by
  have hn : (0 : ℝ) < n := by
    rw [← h.card]; exact_mod_cast Fintype.card_pos
  unfold aV
  have := wexp_singStart_le E (f := fun U => if z ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
  rw [h.card] at this
  have e : ∑ z' : V, (if z ∈ ({z'} : Finset V) then (1 : ℝ) else 0) = 1 := by
    simp [mem_singleton]
  rw [e] at this
  calc (n : ℝ) * wexp singStart E (fun U => if z ∈ U then 1 else 0) ≤ n * (1 / n) :=
        mul_le_mul_of_nonneg_left this hn.le
    _ = 1 := by field_simp

theorem yV_singStart [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hd : 0 < d) (E : Finset V → Prop) {x y : V} (hxy : x ≠ y) :
    yV G n d singStart E x y ≤ 1 + 2 * R := by
  have hn : (0 : ℝ) < n := by
    rw [← h.card]; exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold yV
  have := wexp_singStart_le E
    (f := fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
  rw [h.card] at this
  have e : ∑ z' : V, (if x ∈ nbhdSet G {z'} ∧ y ∈ nbhdSet G {z'} then (1 : ℝ) else 0) =
      #(nbhd G x ∩ nbhd G y) := by
    rw [sum_boole]
    congr 2
    ext z'
    simp only [mem_filter, mem_univ, true_and, ← nbhd_eq_nbhdSet, mem_inter, mem_nbhd,
      G.adj_comm]
  rw [e] at this
  have hc := codeg_le h hP hxy
  have hc' : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := hP.R_ge
    split_ifs <;> linarith
  calc ((n : ℝ) / d) ^ 2 * wexp singStart E
        (fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) ≤
        ((n : ℝ) / d) ^ 2 * (#(nbhd G x ∩ nbhd G y) / n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ ((n : ℝ) / d) ^ 2 * ((d : ℝ) ^ 2 / n * (1 + 2 * R) / n) := by gcongr
    _ = 1 + 2 * R := by field_simp

/-! ### The bounds along a trajectory -/

theorem kappa_sq_div_d (hd : 0 < d) : ((d : ℝ) ^ 2 / n) ^ 2 / d = gam n d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold gam; field_simp

/-- **`a_l ≤ 2^l`.** -/
theorem fast_aV [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) (u : ℝ) (i : ℕ) :
    ∀ l ≤ i, ∀ z, aV n (fastProc G n d K R l) (evB n d K R u i l) z ≤ 2 ^ l := by
  intro l
  induction l with
  | zero =>
    intro _ z
    rw [show fastProc G n d K R 0 = singStart from rfl, pow_zero]
    exact aV_singStart H.srg _ z
  | succ l ih =>
    intro hl z
    have h1 := aV_step H.srg H.d_pos (fast_stepOK H u (show l < i by omega)) z
    have h2 := Pop_le_sup (G := G) (d := d) (ih (by omega)) H.srg H.d_pos z
    show aV n ((fastProc G n d K R l).bind (fastK G n d K R)) _ z ≤ _
    calc _ ≤ 1 / (1 / 2) * Pop G d (aV n (fastProc G n d K R l) (evB n d K R u i l)) z := h1
      _ ≤ 1 / (1 / 2) * 2 ^ l := by gcongr
      _ = 2 ^ (l + 1) := by ring

theorem fast_aV_fin [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ}
    (hu : 0 < u) (i : ℕ) (z : V) :
    aV n ((fastProc G n d K R i).bind (fastFin G n d K R)) (levB u) z ≤ 2 ^ (i + 1) := by
  have h1 := aV_step H.srg H.d_pos (fast_stepOK_fin H hu i) z
  have h2 := Pop_le_sup (G := G) (d := d) (fast_aV H u i i le_rfl) H.srg H.d_pos z
  calc _ ≤ 1 / (1 / 2) * Pop G d (aV n (fastProc G n d K R i) (evB n d K R u i i)) z := h1
    _ ≤ 1 / (1 / 2) * 2 ^ i := by gcongr
    _ = 2 ^ (i + 1) := by ring

omit [DecidableEq V] in
theorem lamF_ge {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) : 6 ≤ lamF C₀ b₀ K := by
  have hK := H.K_pos
  have hC₀ : 0 ≤ C₀ := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).2.1
  have hb₀ : 0 ≤ b₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by
      have := H.n_pos; have := H.d_pos; positivity
    by_contra hc; push Not at hc
    nlinarith [H.kappa, sq_nonneg m]
  unfold lamF
  have : 0 ≤ 8 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * K ^ 3 := by positivity
  have : 0 ≤ 8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) := by positivity
  linarith

omit [DecidableEq V] in
/-- `γ b_l ≤ 4K³R` for `l < i`. -/
theorem gam_b_le {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ} (hu0 : 0 ≤ u)
    (huK : u ≤ K * (gam n d + 1) * R) {i l : ℕ} (hl : l < i) :
    gam n d * (2 * u * (K / gam n d) ^ (i + 1 - l)) ≤ 4 * K ^ 3 * R := by
  have hγ := H.gam_pos
  have hK := H.K_pos
  have hγ1 : 1 ≤ gam n d := by linarith [H.gam_ge]
  have hR1 := H.pair.R_ge
  have hq0 : 0 ≤ K / gam n d := by positivity
  have hq1 : K / gam n d ≤ 1 := (div_le_one hγ).2 H.gam_ge
  have hpow : (K / gam n d) ^ (i + 1 - l) ≤ (K / gam n d) ^ 2 :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  calc gam n d * (2 * u * (K / gam n d) ^ (i + 1 - l)) ≤
        gam n d * (2 * u * (K / gam n d) ^ 2) := by gcongr
    _ = 2 * u * K ^ 2 / gam n d := by field_simp
    _ ≤ 2 * (K * (gam n d + 1) * R) * K ^ 2 / gam n d := by gcongr
    _ = 2 * K ^ 3 * R * ((gam n d + 1) / gam n d) := by ring
    _ ≤ 2 * K ^ 3 * R * 2 := by
        gcongr
        rw [div_le_iff₀ hγ]; linarith
    _ = 4 * K ^ 3 * R := by ring

/-- **`Y_l ≤ Λ^{l+1} R`.** -/
theorem fast_yV [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ}
    (hRu : R ≤ u) (huK : u ≤ K * (gam n d + 1) * R) (i : ℕ) :
    ∀ l ≤ i, ∀ x y, x ≠ y →
      yV G n d (fastProc G n d K R l) (evB n d K R u i l) x y ≤ lamF C₀ b₀ K ^ (l + 1) * R := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hR1 := hP.R_ge
  have hΛ := lamF_ge H
  have hK := H.K_pos
  have hC₀ : 0 ≤ C₀ := le_trans zero_le_one (hP.facts hn hd).2.1
  have hb₀ : 0 ≤ b₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
    by_contra hc; push Not at hc
    nlinarith [H.kappa, sq_nonneg m]
  intro l
  induction l with
  | zero =>
    intro _ x y hxy
    rw [show fastProc G n d K R 0 = singStart from rfl]
    refine (yV_singStart h hP hd _ hxy).trans ?_
    simp only [zero_add, pow_one]
    nlinarith
  | succ l ih =>
    intro hl x y hxy
    have hli : l < i := by omega
    have hu0 : 0 ≤ u := by linarith
    set b : ℝ := 2 * u * (K / gam n d) ^ (i + 1 - l)
    have hb0 : 0 ≤ b := by
      have := H.gam_pos; positivity
    have hY := yV_step h hP hn hd (fast_stepOK H u hli) (A := 2 ^ l) (A' := 2 ^ (l + 1)) (b := b)
      (ŷ := lamF C₀ b₀ K ^ (l + 1) * R) (fun st _ hst => ⟨hst.1, hst.2.2⟩) hb0
      (fast_aV H u i l (by omega)) (fast_aV H u i (l + 1) hl) (by positivity) (ih (by omega)) hxy
    rw [kappa_sq_div_d hd] at hY
    have hγb := gam_b_le H hu0 huK hli
    have hR3 := R2kappa3 hP hn hd H.kappa
    set cs : ℝ := 2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)
    have hcs : 0 ≤ cs := by positivity
    have t2 : 1 / (1 / 2 : ℝ) * gam n d * (cs * (b * 2 ^ l)) ≤ 8 * cs * K ^ 3 * R * 2 ^ l := by
      have : gam n d * (cs * (b * 2 ^ l)) = cs * 2 ^ l * (gam n d * b) := by ring
      calc 1 / (1 / 2 : ℝ) * gam n d * (cs * (b * 2 ^ l)) = 2 * (cs * 2 ^ l * (gam n d * b)) := by
            rw [mul_assoc, this]; norm_num
        _ ≤ 2 * (cs * 2 ^ l * (4 * K ^ 3 * R)) := by gcongr
        _ = 8 * cs * K ^ 3 * R * 2 ^ l := by ring
    have t3 : 1 / (1 / 2 : ℝ) * (4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) *
        (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R) ≤
        8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R) := by
      have e : 1 / (1 / 2 : ℝ) * (4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) =
          8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) := by ring
      rw [e]
      have : 0 ≤ (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R) := by positivity
      calc 8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) * (3 + 4 * C₀ ^ 2) *
            (lamF C₀ b₀ K ^ (l + 1) * R) =
            8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) *
              ((3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R)) := by ring
        _ ≤ 8 * (C₀ ^ 2 * b₀) * ((3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R)) := by gcongr
        _ = _ := by ring
    have t1 : (1 + 2 * R) * 2 ^ (l + 1) ≤ 6 * R * 2 ^ l := by
      have : (0 : ℝ) ≤ 2 ^ l := by positivity
      rw [pow_succ]; nlinarith
    have h2l : (2 : ℝ) ^ l ≤ lamF C₀ b₀ K ^ (l + 1) := by
      calc (2 : ℝ) ^ l ≤ lamF C₀ b₀ K ^ l := pow_le_pow_left₀ (by norm_num) (by linarith) l
        _ ≤ lamF C₀ b₀ K ^ (l + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hfin : 6 * R * 2 ^ l + 8 * cs * K ^ 3 * R * 2 ^ l +
        8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (l + 1) * R) ≤
        lamF C₀ b₀ K ^ (l + 1 + 1) * R := by
      have e : lamF C₀ b₀ K ^ (l + 1 + 1) * R = (6 + 8 * cs * K ^ 3 +
          8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2)) * (lamF C₀ b₀ K ^ (l + 1) * R) := by
        rw [pow_succ]; unfold lamF; ring
      rw [e]
      have hc : 0 ≤ 6 + 8 * cs * K ^ 3 := by positivity
      have : (6 + 8 * cs * K ^ 3) * (R * 2 ^ l) ≤ (6 + 8 * cs * K ^ 3) *
          (R * lamF C₀ b₀ K ^ (l + 1)) := by gcongr
      nlinarith
    show yV G n d ((fastProc G n d K R l).bind (fastK G n d K R)) _ x y ≤ _
    linarith

/-- **`Y ≤ Λ^{i+2} u` at the end.** -/
theorem fast_yV_fin [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ}
    (hRu : R ≤ u) (huK : u ≤ K * (gam n d + 1) * R) (i : ℕ) {x y : V} (hxy : x ≠ y) :
    yV G n d ((fastProc G n d K R i).bind (fastFin G n d K R)) (levB u) x y ≤
      lamF C₀ b₀ K ^ (i + 2) * u := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hR1 := hP.R_ge
  have hΛ := lamF_ge H
  have hK := H.K_pos
  have hu0 : 0 < u := by linarith
  have hC₀ : 0 ≤ C₀ := le_trans zero_le_one (hP.facts hn hd).2.1
  have hb₀ : 0 ≤ b₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
    by_contra hc; push Not at hc
    nlinarith [H.kappa, sq_nonneg m]
  set b : ℝ := 2 * u * (K / gam n d) ^ (i + 1 - i)
  have hγ := H.gam_pos
  have hb0 : 0 ≤ b := by positivity
  have hY := yV_step h hP hn hd (fast_stepOK_fin H hu0 i) (A := 2 ^ i) (A' := 2 ^ (i + 1)) (b := b)
    (ŷ := lamF C₀ b₀ K ^ (i + 1) * R) (fun st _ hst => ⟨hst.1, hst.2.2⟩) hb0
    (fast_aV H u i i le_rfl) (fast_aV_fin H hu0 i) (by positivity) (fast_yV H hRu huK i i le_rfl)
    hxy
  rw [kappa_sq_div_d hd] at hY
  have hγb : gam n d * b = 2 * u * K := by
    simp only [b, Nat.add_sub_cancel_left, pow_one]; field_simp
  have hR3 := R2kappa3 hP hn hd H.kappa
  set cs : ℝ := 2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)
  have hcs : 0 ≤ cs := by positivity
  have t2 : 1 / (1 / 2 : ℝ) * gam n d * (cs * (b * 2 ^ i)) = 4 * cs * K * u * 2 ^ i := by
    have : gam n d * (cs * (b * 2 ^ i)) = cs * 2 ^ i * (gam n d * b) := by ring
    rw [mul_assoc, this, hγb]; ring
  have t3 : 1 / (1 / 2 : ℝ) * (4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) *
      (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (i + 1) * R) ≤
      8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (i + 1) * u) := by
    have e : 1 / (1 / 2 : ℝ) * (4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) =
        8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) := by ring
    rw [e]
    calc 8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) * (3 + 4 * C₀ ^ 2) *
          (lamF C₀ b₀ K ^ (i + 1) * R) =
          8 * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) *
            ((3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (i + 1) * R)) := by ring
      _ ≤ 8 * (C₀ ^ 2 * b₀) * ((3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (i + 1) * u)) := by gcongr
      _ = _ := by ring
  have t1 : (1 + 2 * R) * 2 ^ (i + 1) ≤ 6 * u * 2 ^ i := by
    have : (0 : ℝ) ≤ 2 ^ i := by positivity
    rw [pow_succ]; nlinarith
  have h2i : (2 : ℝ) ^ i ≤ lamF C₀ b₀ K ^ (i + 1) := by
    calc (2 : ℝ) ^ i ≤ lamF C₀ b₀ K ^ i := pow_le_pow_left₀ (by norm_num) (by linarith) i
      _ ≤ lamF C₀ b₀ K ^ (i + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hK3 : 4 * cs * K ≤ 8 * cs * K ^ 3 := by
    have : K ≤ K ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hfin : 6 * u * 2 ^ i + 4 * cs * K * u * 2 ^ i +
      8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) * (lamF C₀ b₀ K ^ (i + 1) * u) ≤
      lamF C₀ b₀ K ^ (i + 2) * u := by
    have e : lamF C₀ b₀ K ^ (i + 2) * u = (6 + 8 * cs * K ^ 3 +
        8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2)) * (lamF C₀ b₀ K ^ (i + 1) * u) := by
      rw [pow_succ]; unfold lamF; ring
    rw [e]
    have h1 : (6 + 4 * cs * K) * (u * 2 ^ i) ≤ (6 + 8 * cs * K ^ 3) *
        (u * lamF C₀ b₀ K ^ (i + 1)) := by
      have : (0 : ℝ) ≤ u * 2 ^ i := by positivity
      calc (6 + 4 * cs * K) * (u * 2 ^ i) ≤ (6 + 8 * cs * K ^ 3) * (u * 2 ^ i) := by gcongr
        _ ≤ (6 + 8 * cs * K ^ 3) * (u * lamF C₀ b₀ K ^ (i + 1)) := by gcongr
    nlinarith
  linarith

/-! ### The factor -/

open Classical in
omit [DecidableEq V] in
/-- Conditioning on the final level and removing the denominator `|U| < 2u`. -/
theorem cond_exp_le_wexp (D : FDist (St V)) {u : ℝ} (hu : 0 < u)
    (hα : 0 < D.prob fun st => levB u st.1) (f : Finset V → ℝ) (hf : ∀ U, 0 ≤ f U) :
    (D.cond fun st => levB u st.1).exp (fun st => f st.1) ≤
      2 * u * wexp D (levB u) f / D.prob (fun st => levB u st.1) := by
  have h1 : (D.cond fun st => levB u st.1).exp (fun st => f st.1) =
      (D.cond fun st => levB u st.1).exp (fun st => if levB u st.1 then f st.1 else 0) :=
    FDist.exp_congr _ fun st hst => by rw [ite_eq_left (FDist.cond_supp hα hst)]
  rw [h1]
  refine (FDist.exp_cond_le D _ (fun st => by split_ifs <;> [exact hf _; exact le_rfl]) hα
    le_rfl).trans (div_le_div_of_nonneg_right ?_ hα.le)
  unfold wexp
  rw [← FDist.exp_mul_left]
  refine D.exp_mono fun st _ => ?_
  split_ifs with hL
  · have h0 : (0 : ℝ) < #st.1 := lt_of_lt_of_le hu hL.1
    rw [← mul_div_assoc, le_div_iff₀ h0]
    have := hf st.1
    nlinarith [hL.2]
  · simp

omit [DecidableEq V] in
/-- `R κ²/n + 4R³κ²λ/(nd) ≤ b₀C₀²/R + 8b₀C₀⁵R/m`. -/
theorem rep_const (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d) {b₀ : ℝ}
    (hκ : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2) :
    R * ((d : ℝ) ^ 2 / n) ^ 2 / n + 4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * ℓ / (n * d) ≤
      b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hR0 : 0 < R := by linarith
  have hm0 : 0 < m := by linarith
  have hb₀ : 0 ≤ b₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg m]
  have hR3 := R2kappa3 hP hn hd hκ
  -- first term
  have h1 : R * ((d : ℝ) ^ 2 / n) ^ 2 / n ≤ b₀ * C₀ ^ 2 / R := by
    have e : R * ((d : ℝ) ^ 2 / n) ^ 2 / n = (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) / R := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hR0.le
  -- second term
  have hnd : (n : ℝ) / d ≤ C₀ * m * R := by
    have := hP.s3_lo
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < C₀)] at this
    rw [div_le_iff₀ hdR]
    have e : (d : ℝ) / n * m * R * C₀ = C₀ * m * R * d / n := by ring
    rw [e, le_div_iff₀ hnR] at this
    linarith
  have hdle : (d : ℝ) ≤ b₀ * C₀ * m ^ 3 * R := by
    have e : (d : ℝ) = (d : ℝ) ^ 2 / n * ((n : ℝ) / d) := by field_simp
    rw [e]
    calc (d : ℝ) ^ 2 / n * ((n : ℝ) / d) ≤ b₀ * m ^ 2 * (C₀ * m * R) :=
          mul_le_mul hκ hnd (by positivity) (by positivity)
      _ = b₀ * C₀ * m ^ 3 * R := by ring
  have hℓ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
  have h2 : 4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * ℓ / (n * d) ≤ 8 * b₀ * C₀ ^ 5 * R / m := by
    have e1 : 4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * ℓ / (n * d) ≤
        8 * (R * d / n) ^ 4 * d := by
      have : 4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * ℓ / (n * d) ≤
          4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * (2 * R * ((d : ℝ) ^ 2 / n)) / (n * d) := by
        gcongr
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    have e2 : (R * d / n) ^ 4 ≤ (C₀ / m) ^ 4 := pow_le_pow_left₀ (by positivity) hRd 4
    calc 4 * R ^ 3 * ((d : ℝ) ^ 2 / n) ^ 2 * ℓ / (n * d) ≤ 8 * (R * d / n) ^ 4 * d := e1
      _ ≤ 8 * (C₀ / m) ^ 4 * (b₀ * C₀ * m ^ 3 * R) := by gcongr
      _ = 8 * b₀ * C₀ ^ 5 * R / m := by field_simp
  linarith

open Classical in
/-- **The repeated incidences of the conditioned sample.** -/
theorem fast_rep_le [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {u : ℝ}
    (hRu : R ≤ u) (huK : u ≤ K * (gam n d + 1) * R) (i : ℕ)
    (hα : 0 < ((fastProc G n d K R i).bind (fastFin G n d K R)).prob fun st => levB u st.1)
    (S : Finset V) :
    (((fastProc G n d K R i).bind (fastFin G n d K R)).cond fun st => levB u st.1).exp
        (fun st => ∑ x ∈ S, (#(nbhd G x ∩ st.1) : ℝ) * ((#(nbhd G x ∩ st.1) : ℝ) - 1)) ≤
      4 * lamF C₀ b₀ K ^ (i + 1) / ((fastProc G n d K R i).bind (fastFin G n d K R)).prob
        (fun st => levB u st.1) * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) *
        ((d : ℝ) * u / n * #S) := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hu0 : 0 < u := by linarith
  have hΛ := lamF_ge H
  set D := (fastProc G n d K R i).bind (fastFin G n d K R)
  set α := D.prob fun st => levB u st.1
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Λ := lamF C₀ b₀ K
  set c : ℝ := 4 * u * Λ ^ (i + 1) * R / ((n : ℝ) ^ 2 * α * d)
  have hc0 : 0 ≤ c := by positivity
  -- pairs
  have hpair : ∀ z w, z ≠ w → incl2 (D.cond fun st => levB u st.1) z w ≤
      c * (#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 := by
    intro z w hzw
    have h1 := cond_exp_le_wexp D hu0 hα (fun U => if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    have h2 := bV_step hn hd (fast_stepOK_fin H hu0 i) z w
    have h3 := fast_yV H hRu huK i i le_rfl z w hzw
    rw [incl2, FDist.prob_eq_exp]
    refine h1.trans ?_
    have hb : wexp D (levB u) (fun U => if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) =
        bV n D (levB u) z w / (n : ℝ) ^ 2 := by
      unfold bV; field_simp
    rw [hb]
    have h4 : bV n D (levB u) z w ≤ 2 * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) *
        (Λ ^ (i + 1) * R) := by
      calc bV n D (levB u) z w ≤ 1 / (1 / 2) * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) *
            yV G n d (fastProc G n d K R i) (evB n d K R u i i) z w := h2
        _ = 2 * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) *
            yV G n d (fastProc G n d K R i) (evB n d K R u i i) z w := by norm_num
        _ ≤ 2 * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) * (Λ ^ (i + 1) * R) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 2 * u * (bV n D (levB u) z w / (n : ℝ) ^ 2) / α ≤
          2 * u * (2 * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) * (Λ ^ (i + 1) * R) /
            (n : ℝ) ^ 2) / α := by gcongr
      _ = c * (#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 := by
          simp only [c]; field_simp; ring
  -- the codegree sum in a neighbourhood
  have hcod : ∀ x, ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G x,
      (if z = w then 0 else incl2 (D.cond fun st => levB u st.1) z w) ≤
      c * ((d : ℝ) ^ 2 * κ ^ 2 + 4 * R ^ 2 * κ ^ 2 * (d * ℓ)) := by
    intro x
    have hterm : ∀ z w, (if z = w then 0 else incl2 (D.cond fun st => levB u st.1) z w) ≤
        c * (κ ^ 2 + 4 * R ^ 2 * κ ^ 2 * (if G.Adj z w then 1 else 0)) := by
      intro z w
      by_cases hzw : z = w
      · rw [ite_eq_left hzw]
        have : (0 : ℝ) ≤ if G.Adj z w then 1 else 0 := by split_ifs <;> norm_num
        positivity
      · rw [ite_eq_right hzw]
        refine (hpair z w hzw).trans (mul_le_mul_of_nonneg_left ?_ hc0)
        exact codeg_sq_le' h hP hzw
    refine (sum_le_sum fun z _ => sum_le_sum fun w _ => hterm z w).trans (le_of_eq ?_)
    simp only [mul_add, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul]
    have he : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G x, c * (4 * R ^ 2 * κ ^ 2 *
        (if G.Adj z w then (1 : ℝ) else 0)) = c * (4 * R ^ 2 * κ ^ 2) * (d * ℓ) := by
      have := eST_nbhd_self h x
      have e2 : (eST G (nbhd G x) (nbhd G x) : ℝ) = d * ℓ := by exact_mod_cast this
      rw [← e2, eST_eq_sum₂]
      simp only [mul_sum]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    rw [he]; ring
  rw [exp_rep_eq]
  have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  refine (sum_le_sum fun x _ => hcod x).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hrc := rep_const hP hn hd H.kappa
  rw [← hκ] at hrc
  have hα0 : 0 < α := hα
  have e : #S * (c * ((d : ℝ) ^ 2 * κ ^ 2 + 4 * R ^ 2 * κ ^ 2 * (d * ℓ))) =
      4 * Λ ^ (i + 1) / α * (R * κ ^ 2 / n + 4 * R ^ 3 * κ ^ 2 * ℓ / (n * d)) *
        ((d : ℝ) * u / n * #S) := by
    simp only [c]; field_simp
  rw [e]
  have h4 : 0 ≤ 4 * Λ ^ (i + 1) / α := by positivity
  have h5 : 0 ≤ (d : ℝ) * u / n * #S := by positivity
  calc 4 * Λ ^ (i + 1) / α * (R * κ ^ 2 / n + 4 * R ^ 3 * κ ^ 2 * ℓ / (n * d)) *
        ((d : ℝ) * u / n * #S) ≤ 4 * Λ ^ (i + 1) / α *
          (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) * ((d : ℝ) * u / n * #S) := by gcongr

theorem wexp_one_eq (D : FDist (St V)) (E : Finset V → Prop) (hn : 0 < n) (z : V) :
    wexp D E (fun U => if z ∈ U then 1 else 0) = aV n D E z / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold aV; field_simp

theorem wexp_two_eq (D : FDist (St V)) (E : Finset V → Prop) (hn : 0 < n) (hd : 0 < d)
    (x y : V) :
    wexp D E (fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) =
      ((d : ℝ) / n) ^ 2 * yV G n d D E x y := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold yV; field_simp

open Classical in
/-- **The factor of Proposition 10.4**: a random set `F = N(U)` with `u ≤ |U| < 2u`, `u ∈ [R,
K(γ+1)R]`, at reference density `τ = du/n`, with `(10.4)` and the concentration (F2). -/
theorem fast_factor [Nonempty V] {b₀ K : ℝ} (H : FastHyp G n d ℓ μ m R C₀ b₀ K) {k₀ k₁ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hR1 : 1 < R) (hstop : R ≤ (gam n d / K) ^ k₀)
    (hlev : K * (gam n d + 1) < 2 ^ k₁) :
    ∃ (F : FDist (St V)) (u : ℝ), R ≤ u ∧ u ≤ K * (gam n d + 1) * R ∧
      F.AllSupp (fun f => Vis G f.2 f.1 ∧ #f.2 ≤ 1 + 2 * k₀) ∧
      (∀ x, incl F x ≤ 2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) * ((d : ℝ) * u / n)) ∧
      (∀ x y, x ≠ y → incl2 F x y ≤
        2 * lamF C₀ b₀ K ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) * ((d : ℝ) * u / n) ^ 2) ∧
      ∀ (S : Finset V) (ε : ℝ), S.Nonempty →
        2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) *
          Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) ≤
          ε * ((d : ℝ) / n * #S) →
        4 * lamF C₀ b₀ K ^ k₀ * ((k₀ : ℝ) * k₁) * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) ≤
          ε →
        1 - 4 * ε ≤ F.prob fun f => (d : ℝ) * u / n * #S / 2 ≤ #(S ∩ f.1) ∧
          (#(S ∩ f.1) : ℝ) ≤ 3 * ((d : ℝ) * u / n) * #S := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : 0 < R := by linarith
  have hΛ := lamF_ge H
  obtain ⟨i, hi, k, hk, hpk⟩ := fast_pigeonhole H hk₀ hk₁ hR1 hstop hlev
  set u : ℝ := 2 ^ k * R with hu
  set D := (fastProc G n d K R i).bind (fastFin G n d K R)
  have hlevel : (D.prob fun st => 2 ^ k * R ≤ #st.1 ∧ (#st.1 : ℝ) < 2 ^ (k + 1) * R) =
      D.prob fun st => levB u st.1 := by
    refine D.prob_congr fun st => ?_
    simp only [levB, hu, pow_succ]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hlevel] at hpk
  set α := D.prob fun st => levB u st.1 with hαdef
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have hα : 0 < α := lt_of_lt_of_le (by positivity) hpk
  have hαinv : 1 / α ≤ (k₀ : ℝ) * k₁ := by
    rw [div_le_iff₀ hα]
    rw [div_le_iff₀ (by positivity)] at hpk
    linarith
  have hRu : R ≤ u := le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))
  have hu0 : 0 < u := by linarith
  have huK : u ≤ K * (gam n d + 1) * R := by
    obtain ⟨st, hst, hL⟩ : ∃ st, 0 < D.w st ∧ levB u st.1 := by
      by_contra hc
      push Not at hc
      have : α = 0 := FDist.prob_eq_zero_of_allSupp fun st hst => hc st hst
      linarith
    exact hL.1.trans (fastFin_supp H i st hst).2.2
  set F₀ := D.cond fun st => levB u st.1
  have hF₀supp : F₀.AllSupp fun st => levB u st.1 := FDist.allSupp_cond hα
  -- inclusion of single vertices in `U`
  have hinclU : ∀ z, incl F₀ z ≤ 2 ^ (i + 2) * u / (n * α) := by
    intro z
    have h1 := cond_exp_le_wexp D hu0 hα (fun U => if z ∈ U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_one_eq D _ hn] at h1
    rw [incl, FDist.prob_eq_exp]
    refine h1.trans ?_
    have := fast_aV_fin H hu0 i z
    calc 2 * u * (aV n D (levB u) z / n) / α ≤ 2 * u * (2 ^ (i + 1) / n) / α := by gcongr
      _ = 2 ^ (i + 2) * u / (n * α) := by field_simp; ring
  refine ⟨F₀.map fun st => (nbhdSet G st.1, st.2), u, hRu, huK, ?_, fun x => ?_,
    fun x y hxy => ?_, fun S ε hS hdev hrep => ?_⟩
  · -- visibility
    refine FDist.allSupp_map fun st hst => ?_
    obtain ⟨hv, hc, -⟩ := fastFin_supp H i st (FDist.cond_supp' hst)
    refine ⟨hv.nbhdSet, ?_⟩
    dsimp only
    omega
  · -- (F1), single vertices
    rw [incl, FDist.prob_map, FDist.prob_eq_exp]
    have h1 : F₀.exp (fun st => if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) ≤
        ∑ z ∈ nbhd G x, incl F₀ z := by
      simp only [incl, FDist.prob_eq_exp]
      rw [← FDist.exp_sum]
      exact F₀.exp_mono fun st _ => ind_nbhdSet_le x st.1
    refine h1.trans ?_
    refine (sum_le_sum fun z _ => hinclU z).trans ?_
    rw [sum_const, card_nbhd h, nsmul_eq_mul]
    have h2 : (2 : ℝ) ^ (i + 2) ≤ 2 ^ (k₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (d : ℝ) * (2 ^ (i + 2) * u / (n * α)) = 2 ^ (i + 2) * (1 / α) * ((d : ℝ) * u / n) := by
          field_simp
      _ ≤ 2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) * ((d : ℝ) * u / n) := by gcongr
  · -- (F1), pairs
    rw [incl2, FDist.prob_map, FDist.prob_eq_exp]
    have h1 := cond_exp_le_wexp D hu0 hα
      (fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_two_eq D _ hn hd] at h1
    refine h1.trans ?_
    have h2 := fast_yV_fin H hRu huK i hxy
    have h3 : lamF C₀ b₀ K ^ (i + 2) ≤ lamF C₀ b₀ K ^ (k₀ + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc 2 * u * (((d : ℝ) / n) ^ 2 * yV G n d D (levB u) x y) / α ≤
          2 * u * (((d : ℝ) / n) ^ 2 * (lamF C₀ b₀ K ^ (i + 2) * u)) / α := by gcongr
      _ = 2 * lamF C₀ b₀ K ^ (i + 2) * (1 / α) * ((d : ℝ) * u / n) ^ 2 := by field_simp
      _ ≤ 2 * lamF C₀ b₀ K ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) * ((d : ℝ) * u / n) ^ 2 := by gcongr
  · -- (F2)
    rw [FDist.prob_map]
    have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
    have hτS : 0 < (d : ℝ) * u / n * #S := by positivity
    refine conc_of_dev F₀ S hF₀supp hτS ?_ ?_
    · have h1 := retention h hP hn F₀ hinclU S
      refine h1.trans ?_
      have h2 : (2 : ℝ) ^ (i + 2) ≤ 2 ^ (k₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hsq := Real.sqrt_nonneg ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S)
      calc 2 ^ (i + 2) * u / (n * α) * n *
            Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) =
            u * (2 ^ (i + 2) * (1 / α) *
              Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S)) := by
            field_simp
        _ ≤ u * (2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) *
              Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S)) := by gcongr
        _ ≤ u * (ε * ((d : ℝ) / n * #S)) := mul_le_mul_of_nonneg_left hdev hu0.le
        _ = ε * ((d : ℝ) * u / n * #S) := by ring
    · refine (fast_rep_le H hRu huK i hα S).trans ?_
      have h3 : lamF C₀ b₀ K ^ (i + 1) ≤ lamF C₀ b₀ K ^ k₀ :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hb₀ : 0 ≤ b₀ := by
        have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
        by_contra hc; push Not at hc
        nlinarith [H.kappa, sq_nonneg m]
      have hm0 : 0 < m := lt_of_lt_of_le one_pos (hP.facts hn hd).1
      have hq : 0 ≤ b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m := by
        have : 0 ≤ C₀ := le_trans zero_le_one (hP.facts hn hd).2.1
        positivity
      calc 4 * lamF C₀ b₀ K ^ (i + 1) / α * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) *
            ((d : ℝ) * u / n * #S) =
            4 * lamF C₀ b₀ K ^ (i + 1) * (1 / α) * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) *
              ((d : ℝ) * u / n * #S) := by ring
        _ ≤ 4 * lamF C₀ b₀ K ^ k₀ * ((k₀ : ℝ) * k₁) *
              (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m) * ((d : ℝ) * u / n * #S) := by gcongr
        _ ≤ ε * ((d : ℝ) * u / n * #S) := mul_le_mul_of_nonneg_right hrep hτS.le

end WLUpper
