/-
# Lemma 10.5: bounds along the slow process

With `E = {U nonempty, |U| < s}` (still active) at every time, the steps of the slow process
satisfy the hypotheses of Lemma 10.3 (`slow_stepOK`, `slow_stepOK_fin`). Then

* `slow_aV` — `a_l ≤ A₀/2` at every time (`A₀ = 2 · 8 · 2¹²`), by the smoothing `(8.3)`;
* `slow_q` — `(d²/γ) Pr(z, w ∈ J) ≤ 8γ + 8γ₁R²[z ~ w]` (`γ₁ = d³/n²`);
* `slow_yV` — `Y_l ≤ (l+1) Λˡ B`, `B = (1 + 2R)A₀ + 16(2 + C)γ s A₀`, `Λ = 1 + 16C₃C₀²b₀`.
-/
import SRGLogUpperBound.Sparse.SlowProc
import SRGLogUpperBound.Sparse.FastFactor

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- Still active. -/
def actE (s : ℝ) (U : Finset V) : Prop := U.Nonempty ∧ (#U : ℝ) < s

section Analysis

variable [Nonempty V]

open Classical in
theorem slow_mono_core {b₀ Cj s : ℝ} {j : ℕ} (_H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {st : St V} (hst : ¬ actE s st.1) (hs : (#st.1 : ℝ) < s) :
    ((wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).cond
        fun st' => slowGood G n d j Cj m R st.1 st'.1).AllSupp fun st' => st'.1 = ∅ := by
  have hne : ¬ st.1.Nonempty := fun h => hst ⟨h, hs⟩
  rw [not_nonempty_iff_eq_empty] at hne
  refine ((wGen_supp st).cond _).mono fun st' h' => ?_
  have := h'.2.2
  rw [hne, nbhdSet_empty, subset_empty] at this
  exact this

open Classical in
/-- **The steps of the slow process satisfy the hypotheses of Lemma 10.3.** -/
theorem slow_stepOK {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (l : ℕ) :
    GStepOK G (jZ V j) (jJ G) jVs (gamJ n d j) (slowProc G n d j Cj m R s l)
      (slowK G n d j Cj m R s) (actE s) (actE s) (1 / 2) where
  pos := by norm_num
  mono st hst := by
    unfold slowK
    split_ifs with hs
    · exact (slow_mono_core H hst hs).mono fun st' h' hE => by
        rw [h'] at hE; exact not_nonempty_empty hE.1
    · exact FDist.allSupp_pure fun hE => hs hE.2
  ne st _ hst := hst.1
  step st _ hst := by
    have hγ := H.gam_pos
    refine ⟨fun U' => slowGood G n d j Cj m R st.1 U', ⟨?_, hγ.le⟩, ?_, ?_⟩
    · rw [wMassG_eq H.d_pos hγ H.incl_J st.1 hst.1, div_le_one (by
        have := hst.1.card_pos; have := H.d_pos; positivity)]
      exact_mod_cast card_nbhdSet_le H.srg st.1
    · unfold slowK; rw [ite_eq_left hst.2]
    · exact slowGood_prob H hst.1 hst.2

open Classical in
theorem slow_stepOK_fin {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {u : ℝ} (hu : 0 < u) (i : ℕ) :
    GStepOK G (jZ V j) (jJ G) jVs (gamJ n d j) (slowProc G n d j Cj m R s i)
      (slowFin G n d j Cj m R s) (actE s) (levB u) (1 / 2) where
  pos := by norm_num
  mono st hst := by
    unfold slowFin
    split_ifs with hs
    · exact (slow_mono_core H hst hs).mono fun st' h' hL => by
        rw [h'] at hL; have := hL.1; simp at this; linarith
    · exact FDist.allSupp_pure fun hL => by have := hL.1; simp at this; linarith
  ne st _ hst := hst.1
  step st _ hst := by
    have hγ := H.gam_pos
    refine ⟨fun U' => slowGood G n d j Cj m R st.1 U', ⟨?_, hγ.le⟩, ?_, ?_⟩
    · rw [wMassG_eq H.d_pos hγ H.incl_J st.1 hst.1, div_le_one (by
        have := hst.1.card_pos; have := H.d_pos; positivity)]
      exact_mod_cast card_nbhdSet_le H.srg st.1
    · unfold slowFin; rw [ite_eq_left hst.2]
    · exact slowGood_prob H hst.1 hst.2

omit [Nonempty V] in
/-- `∑_x a(x) ≤ n`. -/
theorem sum_aV_le (D : FDist (St V)) (E : Finset V → Prop) :
    ∑ x, aV n D E x ≤ n := by
  classical
  unfold aV
  rw [← mul_sum, ← wexp_sum]
  have : wexp D E (fun U => ∑ x, if x ∈ U then (1 : ℝ) else 0) ≤ 1 := by
    unfold wexp
    refine D.exp_le_const fun st _ => ?_
    beta_reduce
    split_ifs
    · rw [sum_boole]; simp only [filter_mem_eq_inter, univ_inter]
      rcases Nat.eq_zero_or_pos #st.1 with h0 | h0
      · rw [h0]; simp
      · rw [div_self (by exact_mod_cast h0.ne')]
    · norm_num
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- `A₀ = 2 · 8 · 2¹²`. -/
def slowA₀ : ℝ := 2 * (8 * 2 ^ 12)

/-- **`a_l ≤ A₀/2`** at every time. -/
theorem slow_aV {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (l : ℕ)
    (x : V) : aV n (slowProc G n d j Cj m R s l) (actE s) x ≤ slowA₀ / 2 := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hγ := H.gam_pos
  have hinc := H.incl_J
  set g : ℕ → V → ℝ := fun r => aV n (slowProc G n d j Cj m R s r) (actE s)
  have hstep : ∀ r x, g (r + 1) x ≤ 2 * Pop G d (g r) x := by
    intro r x
    have := aV_gstep (n := n) hd hγ hinc (slow_stepOK H r) x
    simp only [g]
    calc aV n (slowProc G n d j Cj m R s (r + 1)) (actE s) x ≤
          1 / (1 / 2) * Pop G d (aV n (slowProc G n d j Cj m R s r) (actE s)) x := this
      _ = 2 * Pop G d (aV n (slowProc G n d j Cj m R s r) (actE s)) x := by norm_num
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have := aV_singStart h (actE s) x
    unfold slowA₀
    exact this.trans (by norm_num)
  · have hg1 : ∀ x, g 1 x ≤ 2 := by
      intro x
      have h0 : ∀ y, g 0 y ≤ 1 := fun y => aV_singStart h (actE s) y
      refine (hstep 0 x).trans ?_
      have := Pop_le_sup (G := G) (d := d) h0 h hd x
      linarith
    have := smoothing h hn hd hP g (hc := 2) (by norm_num) l
      (fun r x => aV_nonneg _ _ x) hg1 (fun r _ _ x => hstep r x)
      (fun r _ _ => (sum_aV_le _ _).trans (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith))
      l hl le_rfl x
    unfold slowA₀
    linarith

/-- The final weights: `a ≤ A₀`. -/
theorem slow_aV_fin {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (i : ℕ) (x : V) :
    aV n ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)) (levB u) x ≤
      slowA₀ := by
  have := aV_gstep (n := n) H.d_pos H.gam_pos H.incl_J (slow_stepOK_fin H hu i) x
  have h2 := Pop_le_sup (G := G) (d := d) (slow_aV H i) H.srg H.d_pos x
  calc _ ≤ 1 / (1 / 2) * Pop G d (aV n (slowProc G n d j Cj m R s i) (actE s)) x := this
    _ ≤ 1 / (1 / 2) * (slowA₀ / 2) := by gcongr
    _ = slowA₀ := by ring

/-- `(d²/γ) Pr(z, w ∈ J) ≤ 8γ + 8γ₁R²[z ~ w]` for `z ≠ w`, `γ₁ = d(d/n)²`. -/
theorem slow_q {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {z w : V}
    (hzw : z ≠ w) :
    (d : ℝ) ^ 2 / gamJ n d j * (jZ V j).prob (fun zs => z ∈ jJ G zs ∧ w ∈ jJ G zs) ≤
      8 * gamJ n d j + 8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2) * (if G.Adj z w then 1 else 0) := by
  have hd := H.d_pos; have hn := H.n_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ := H.gam_pos
  have hpJ := H.pJ_pos
  set q : ℝ := ((d : ℝ) / n) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hpJq := pJ_ge H.jq H.dn_le SlowHyp.dn_nonneg
  rw [← hq] at hpJq
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast H.j_pos
  have hpair := slow_pair_le H z w
  rw [ite_eq_right hzw, zero_add, show ((d : ℝ) / n) ^ 4 = q * q by rw [hq]; ring] at hpair
  have hA : (0 : ℝ) ≤ if G.Adj z w then 1 else 0 := by split_ifs <;> norm_num
  have hgam : gamJ n d j = d * pJ n d j := rfl
  -- `d²/γ ≤ 2d/(jq)`
  have h1 : (d : ℝ) ^ 2 / gamJ n d j ≤ 2 * d / (j * q) := by
    rw [hgam, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (d : ℝ) ^ 2 * (j * q) ≤ 2 * d * (d * pJ n d j) := by nlinarith
    linarith
  have hjq : (j : ℝ) * q * d ≤ 2 * gamJ n d j := by
    rw [hgam]; nlinarith
  have hq1 : q * d ≤ 2 * gamJ n d j := by
    have : q * d ≤ (j : ℝ) * q * d := by
      have : 0 ≤ q * d := by positivity
      nlinarith
    linarith
  calc (d : ℝ) ^ 2 / gamJ n d j * (jZ V j).prob (fun zs => z ∈ jJ G zs ∧ w ∈ jJ G zs) ≤
        2 * d / (j * q) * (j * (q * q) * (1 + 4 * R ^ 2 * (if G.Adj z w then 1 else 0)) +
          (j : ℝ) ^ 2 * (q * q)) :=
        mul_le_mul h1 hpair (FDist.prob_nonneg _ _) (by positivity)
    _ = 2 * (q * d) + 2 * ((j : ℝ) * q * d) +
          8 * (d * q * R ^ 2) * (if G.Adj z w then 1 else 0) := by
        field_simp; ring
    _ ≤ 2 * (2 * gamJ n d j) + 2 * (2 * gamJ n d j) +
          8 * (d * q * R ^ 2) * (if G.Adj z w then 1 else 0) := by gcongr
    _ = 8 * gamJ n d j + 8 * (d * q * R ^ 2) * (if G.Adj z w then 1 else 0) := by ring

/-- The constant `B` of the bounds on `Y`. -/
noncomputable def slowB (R C₀ γ s : ℝ) : ℝ :=
  (1 + 2 * R) * slowA₀ + 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * γ * s * slowA₀

/-- The growth factor `Λ` of the bounds on `Y`. -/
noncomputable def slowΛ (C₀ b₀ : ℝ) : ℝ := 1 + 16 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀

set_option maxHeartbeats 1000000 in
/-- **One step of the `Y` recursion** in the slow process. -/
theorem slow_y_step {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {D : FDist (St V)} {K : St V → FDist (St V)} {E' : Finset V → Prop}
    (hK : GStepOK G (jZ V j) (jJ G) jVs (gamJ n d j) D K (actE s) E' (1 / 2)) {A A' ŷ : ℝ}
    (hA : ∀ z, aV n D (actE s) z ≤ A) (hA' : ∀ z, aV n (D.bind K) E' z ≤ A')
    (hAA : A ≤ slowA₀) (hAA' : A' ≤ slowA₀) (hŷ : 0 ≤ ŷ)
    (hy : ∀ z w, z ≠ w → yV G n d D (actE s) z w ≤ ŷ) {x y : V} (hxy : x ≠ y) :
    yV G n d (D.bind K) E' x y ≤ slowB R C₀ (gamJ n d j) s + (slowΛ C₀ b₀ - 1) * ŷ := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ := H.gam_pos
  have hR1 := hP.R_ge
  have hb₀ := H.b₀_pos
  have hs0 : 0 ≤ s := by linarith [H.s_pos]
  have hA0 : 0 ≤ A := (aV_nonneg (n := n) D (actE s) x).trans (hA x)
  have hY := yV_gstep h hP hn hd hγ hK (A := A) (A' := A') (b := s) (ŷ := ŷ)
    (c₁ := 8 * gamJ n d j) (c₂ := 8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2))
    (fun st _ hst => ⟨hst.1, hst.2.le⟩) hs0 hA hA' hŷ hy (by linarith) (by positivity)
    (fun z w hzw => slow_q H hzw) hxy
  have hκ3 := R2kappa3 hP hn hd H.kappa
  have hc2 : 8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2) * ((3 + 4 * C₀ ^ 2) * ((d : ℝ) ^ 2 / n) / d) ≤
      8 * (3 + 4 * C₀ ^ 2) * (C₀ ^ 2 * b₀) := by
    have e : 8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2) * ((3 + 4 * C₀ ^ 2) * ((d : ℝ) ^ 2 / n) / d) =
        8 * (3 + 4 * C₀ ^ 2) * (R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) := by
      field_simp
    rw [e]; gcongr
  set C₃ : ℝ := 3 + 4 * C₀ ^ 2
  set Cs : ℝ := 2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)
  have hC₀0 : 0 ≤ C₀ := le_trans zero_le_one (hP.facts hn hd).2.1
  have hCs : 0 ≤ Cs := by positivity
  have t1 : (1 + 2 * R) * A' ≤ (1 + 2 * R) * slowA₀ := by gcongr
  have t2 : 1 / (1 / 2 : ℝ) * (8 * gamJ n d j) * (Cs * (s * A)) ≤
      16 * Cs * gamJ n d j * s * slowA₀ := by
    have : s * A ≤ s * slowA₀ := by gcongr
    calc 1 / (1 / 2 : ℝ) * (8 * gamJ n d j) * (Cs * (s * A)) =
          16 * gamJ n d j * Cs * (s * A) := by ring
      _ ≤ 16 * gamJ n d j * Cs * (s * slowA₀) := by gcongr
      _ = 16 * Cs * gamJ n d j * s * slowA₀ := by ring
  have t3 : 1 / (1 / 2 : ℝ) * (8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2)) *
      (C₃ * ((d : ℝ) ^ 2 / n) / d) * ŷ ≤ (slowΛ C₀ b₀ - 1) * ŷ := by
    have e : 1 / (1 / 2 : ℝ) * (8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2)) *
        (C₃ * ((d : ℝ) ^ 2 / n) / d) * ŷ =
        2 * (8 * (d * ((d : ℝ) / n) ^ 2 * R ^ 2) * (C₃ * ((d : ℝ) ^ 2 / n) / d)) * ŷ := by ring
    rw [e]
    have : slowΛ C₀ b₀ - 1 = 2 * (8 * C₃ * (C₀ ^ 2 * b₀)) := by unfold slowΛ; ring
    rw [this]
    gcongr
  unfold slowB
  linarith

/-- **`Y_l ≤ (l+1) Λˡ B`** along the slow process. -/
theorem slow_yV {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (l : ℕ) :
    ∀ x y, x ≠ y → yV G n d (slowProc G n d j Cj m R s l) (actE s) x y ≤
      (l + 1) * slowΛ C₀ b₀ ^ l * slowB R C₀ (gamJ n d j) s := by
  have h := H.srg; have hP := H.pair; have hd := H.d_pos
  have hR1 := hP.R_ge
  have hγ := H.gam_pos
  have hs0 : 0 ≤ s := by linarith [H.s_pos]
  have hΛ : 1 ≤ slowΛ C₀ b₀ := by
    unfold slowΛ
    have : 0 ≤ 16 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) H.b₀_pos.le
    linarith
  have hA₀ : (1 : ℝ) ≤ slowA₀ := by unfold slowA₀; norm_num
  have hB : 1 + 2 * R ≤ slowB R C₀ (gamJ n d j) s := by
    unfold slowB
    have : 0 ≤ 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * gamJ n d j * s * slowA₀ := by
      have : 0 ≤ C₀ := le_trans zero_le_one (hP.facts H.n_pos hd).2.1
      positivity
    nlinarith
  have hB0 : 0 ≤ slowB R C₀ (gamJ n d j) s := by linarith
  induction l with
  | zero =>
    intro x y hxy
    rw [show slowProc G n d j Cj m R s 0 = singStart from rfl]
    refine (yV_singStart h hP hd _ hxy).trans ?_
    norm_num; linarith
  | succ l ih =>
    intro x y hxy
    have hy := slow_y_step H (slow_stepOK H l) (A := slowA₀ / 2) (A' := slowA₀ / 2)
      (slow_aV H l) (slow_aV H (l + 1)) (by linarith) (by linarith) (by positivity) ih hxy
    show yV G n d ((slowProc G n d j Cj m R s l).bind (slowK G n d j Cj m R s)) _ x y ≤ _
    refine hy.trans ?_
    have hpow : (1 : ℝ) ≤ slowΛ C₀ b₀ ^ (l + 1) := one_le_pow₀ hΛ
    have e : ((l + 1 : ℕ) + 1 : ℝ) * slowΛ C₀ b₀ ^ (l + 1) * slowB R C₀ (gamJ n d j) s =
        slowΛ C₀ b₀ ^ (l + 1) * slowB R C₀ (gamJ n d j) s +
          slowΛ C₀ b₀ * ((l + 1) * slowΛ C₀ b₀ ^ l * slowB R C₀ (gamJ n d j) s) := by
      push_cast; ring
    rw [e]
    have h1 : slowB R C₀ (gamJ n d j) s ≤ slowΛ C₀ b₀ ^ (l + 1) * slowB R C₀ (gamJ n d j) s :=
      le_mul_of_one_le_left hB0 hpow
    have h2 : (slowΛ C₀ b₀ - 1) * ((l + 1) * slowΛ C₀ b₀ ^ l * slowB R C₀ (gamJ n d j) s) ≤
        slowΛ C₀ b₀ * ((l + 1) * slowΛ C₀ b₀ ^ l * slowB R C₀ (gamJ n d j) s) := by
      have : 0 ≤ (l + 1 : ℝ) * slowΛ C₀ b₀ ^ l * slowB R C₀ (gamJ n d j) s := by positivity
      nlinarith
    linarith

/-- **The final `Y`**: `Y ≤ (i+2) Λ^{i+1} B` on the final level. -/
theorem slow_yV_fin {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (i : ℕ) {x y : V} (hxy : x ≠ y) :
    yV G n d ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)) (levB u) x y ≤
      (i + 2) * slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s := by
  have hR1 := H.pair.R_ge
  have hΛ : 1 ≤ slowΛ C₀ b₀ := by
    unfold slowΛ
    have : 0 ≤ 16 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) H.b₀_pos.le
    linarith
  have hA₀ : (1 : ℝ) ≤ slowA₀ := by unfold slowA₀; norm_num
  have hB0 : 0 ≤ slowB R C₀ (gamJ n d j) s := by
    unfold slowB
    have : 0 ≤ C₀ := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).2.1
    have := H.gam_pos
    have : 0 ≤ s := by linarith [H.s_pos]
    positivity
  have hy := slow_y_step H (slow_stepOK_fin H hu i) (A := slowA₀ / 2) (A' := slowA₀)
    (slow_aV H i) (slow_aV_fin H hu i) (by linarith) le_rfl (by positivity) (slow_yV H i) hxy
  refine hy.trans ?_
  have hpow : (1 : ℝ) ≤ slowΛ C₀ b₀ ^ (i + 1) := one_le_pow₀ hΛ
  have e : ((i : ℝ) + 2) * slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s =
      slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s +
        slowΛ C₀ b₀ * ((i + 1) * slowΛ C₀ b₀ ^ i * slowB R C₀ (gamJ n d j) s) := by ring
  rw [e]
  have h1 : slowB R C₀ (gamJ n d j) s ≤ slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s :=
    le_mul_of_one_le_left hB0 hpow
  have h2 : (slowΛ C₀ b₀ - 1) * ((i + 1) * slowΛ C₀ b₀ ^ i * slowB R C₀ (gamJ n d j) s) ≤
      slowΛ C₀ b₀ * ((i + 1) * slowΛ C₀ b₀ ^ i * slowB R C₀ (gamJ n d j) s) := by
    have : 0 ≤ ((i : ℝ) + 1) * slowΛ C₀ b₀ ^ i * slowB R C₀ (gamJ n d j) s := by positivity
    nlinarith
  linarith

open Classical in
/-- **`(10.7)`**: the sample conditioned on stopping at time `i + 1` with size in `[u, 2u)`
(probability `α`) has `Pr(z ∈ U) ≤ 2uA₀/(nα)` and
`Pr(x, y ∈ N(U)) ≤ 2u(d/n)² (i+2)Λ^{i+1}B/α`. -/
theorem slow_sample {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (i : ℕ)
    (hα : 0 < ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
      fun st => levB u st.1) :
    (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).cond
        fun st => levB u st.1).AllSupp (fun st => levB u st.1 ∧ Vis G st.2 st.1 ∧
          #st.2 ≤ 1 + 2 * j * (i + 1) ∧ (eST G st.1 st.1 : ℝ) ≤ Cj * m * #st.1) ∧
    (∀ z, incl (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).cond
        fun st => levB u st.1) z ≤
      2 * u * slowA₀ / (n * ((slowProc G n d j Cj m R s i).bind
        (slowFin G n d j Cj m R s)).prob fun st => levB u st.1)) ∧
    (∀ x y, x ≠ y → (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).cond
        fun st => levB u st.1).prob (fun st => x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1) ≤
      2 * u * ((d : ℝ) / n) ^ 2 * ((i + 2) * slowΛ C₀ b₀ ^ (i + 1) *
        slowB R C₀ (gamJ n d j) s) /
        ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
          fun st => levB u st.1) := by
  have hn := H.n_pos; have hd := H.d_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set D := (slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)
  set α := D.prob fun st => levB u st.1
  refine ⟨fun st hst => ?_, fun z => ?_, fun x y hxy => ?_⟩
  · have h1 := FDist.cond_supp hα hst
    obtain ⟨hv, hc, -, he⟩ := slowFin_supp H i st (FDist.cond_supp' hst)
    exact ⟨h1, hv, hc, he⟩
  · have h1 := cond_exp_le_wexp D hu hα (fun U => if z ∈ U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_one_eq D _ hn] at h1
    rw [incl, FDist.prob_eq_exp]
    refine h1.trans ?_
    have := slow_aV_fin H hu i z
    calc 2 * u * (aV n D (levB u) z / n) / α ≤ 2 * u * (slowA₀ / n) / α := by gcongr
      _ = 2 * u * slowA₀ / (n * α) := by field_simp
  · have h1 := cond_exp_le_wexp D hu hα
      (fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_two_eq D _ hn hd] at h1
    rw [FDist.prob_eq_exp]
    refine h1.trans ?_
    have := slow_yV_fin H hu i hxy
    calc 2 * u * (((d : ℝ) / n) ^ 2 * yV G n d D (levB u) x y) / α ≤
          2 * u * (((d : ℝ) / n) ^ 2 * ((i + 2) * slowΛ C₀ b₀ ^ (i + 1) *
            slowB R C₀ (gamJ n d j) s)) / α := by gcongr
      _ = _ := by ring

end Analysis

end WLUpper
