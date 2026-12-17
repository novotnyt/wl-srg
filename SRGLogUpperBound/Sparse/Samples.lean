/-
# Lemma 10.5: the samples

`SampleOK` collects what the constructions of Sections 10.4–10.5 use about a sample `U`:
`u ≤ |U| < 2u`, `e(U,U) ≤ C m|U|`, visibility with at most `b` defining vertices,
`Pr(z ∈ U) ≤ P_t u/n` and `Pr(x, y ∈ N(U)) ≤ P_p (du/n)²` for `x ≠ y`.

* `slow_sampleOK` — the slow process conditioned on a stopping time and a level is a sample;
* `slow_pigeonhole` (large sample) — threshold `s`, some time and level have probability
  `≥ 1/(k₀k₁)`;
* `slow_pigeonhole_small` (small sample) — if the overshoot over `t` is at most `1/2`, some time
  and a level below `t` have probability `≥ 1/(2k₀k₁)`;
* `oneD`, `oneD_phi`, `one_pigeonhole`, `one_sampleOK` — the one-step sample: one size-weighted
  step from a uniformly random vertex, conditioned on at most `2C_j m` edges per vertex; it has
  more than `t/2` vertices with probability at least `φ̄`, some level `u = 2ᵏt/2` has
  probability at least `φ̄t/(8u)`, and conditioned on a level it is a sample.
-/
import SRGLogUpperBound.Sparse.Overshoot

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- A sample in the sense of Lemma 10.5. -/
structure SampleOK (G : SimpleGraph V) [DecidableRel G.Adj] (n d : ℕ) (m : ℝ)
    (D : FDist (St V)) (u Pt Pp Cm : ℝ) (b : ℕ) : Prop where
  supp : D.AllSupp fun st => u ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * u ∧
    (eST G st.1 st.1 : ℝ) ≤ Cm * m * #st.1 ∧ Vis G st.2 st.1 ∧ #st.2 ≤ b
  incl : ∀ z, incl D z ≤ Pt * u / n
  pair : ∀ x y, x ≠ y → D.prob (fun st => x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1) ≤
    Pp * ((d : ℝ) * u / n) ^ 2

/-- A finite pigeonhole: if `c ≤ ∑_{i<a} ∑_{k<b} q i k`, some term is at least `c/(ab)`. -/
theorem exists_pair_ge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℕ → ℕ → ℝ) {c : ℝ}
    (hc : c ≤ ∑ i ∈ range a, ∑ k ∈ range b, q i k) :
    ∃ i < a, ∃ k < b, c / ((a : ℝ) * b) ≤ q i k := by
  by_contra hcon
  push Not at hcon
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hlt : ∑ i ∈ range a, ∑ k ∈ range b, q i k <
      ∑ i ∈ range a, ∑ k ∈ range b, c / ((a : ℝ) * b) := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun i hi => ?_
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun k hk =>
      hcon i (mem_range.1 hi) k (mem_range.1 hk)
  have e : ∑ i ∈ range a, ∑ k ∈ range b, c / ((a : ℝ) * b) = c := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  linarith

section Slow

variable [Nonempty V]

open Classical in
/-- **The slow process at a stopping time and a level is a sample.** -/
theorem slow_sampleOK {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (i : ℕ)
    (hα : 0 < ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
      fun st => levB u st.1) :
    SampleOK G n d m (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).cond
        fun st => levB u st.1) u
      (2 * slowA₀ / ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        fun st => levB u st.1)
      (2 * ((i + 2) * slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s) /
        (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
          (fun st => levB u st.1) * u))
      Cj (1 + 2 * j * (i + 1)) := by
  have hn := H.n_pos; have hd := H.d_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hsupp, hincl, hpair⟩ := slow_sample H hu i hα
  refine ⟨fun st hst => ?_, fun z => (hincl z).trans (le_of_eq ?_), fun x y hxy =>
    (hpair x y hxy).trans (le_of_eq ?_)⟩
  · obtain ⟨⟨h1, h2⟩, hv, hc, he⟩ := hsupp st hst
    exact ⟨h1, h2, he, hv, hc⟩
  · field_simp
  · field_simp

open Classical in
/-- The stopping probabilities split into dyadic levels `[2ᵏs, 2ᵏ⁺¹s)`. -/
theorem slow_split {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {k₁ : ℕ}
    (hlev : Cj * (gamJ n d j * s + R) < 2 ^ k₁ * s) (i : ℕ) (P : Finset V → Prop)
    [DecidablePred P] :
    ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => s ≤ #st.1 ∧ P st.1) ≤
      ∑ k ∈ range k₁, ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB (2 ^ k * s) st.1 ∧ P st.1) := by
  have hs0 : 0 < s := by linarith [H.s_pos]
  refine le_trans (FDist.prob_le_of_allSupp (slowFin_supp H i) fun st h' hR => ?_)
    (FDist.prob_exists_le _ (range k₁) _)
  have hlt : (#st.1 : ℝ) < 2 ^ k₁ * s := lt_of_le_of_lt h'.2.2.1 hlev
  obtain ⟨k, hk, hk'⟩ := exists_level k₁ hR.1 hlt
  refine ⟨k, mem_range.2 hk, ⟨hk'.1, ?_⟩, hR.2⟩
  calc (#st.1 : ℝ) < 2 ^ (k + 1) * s := hk'.2
    _ = 2 * (2 ^ k * s) := by ring

open Classical in
/-- **The large sample**: a stopping time and a level of probability at least `1/(k₀k₁)`. -/
theorem slow_pigeonhole {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hstop : s ≤ (gamJ n d j / 40) ^ k₀)
    (hlev : Cj * (gamJ n d j * s + R) < 2 ^ k₁ * s) :
    ∃ i < k₀, ∃ k < k₁, 1 / ((k₀ : ℝ) * k₁) ≤
      ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB (2 ^ k * s) st.1) := by
  have hsum := slow_stop_sum H hstop
  have htot : 1 ≤ ∑ i ∈ range k₀, ∑ k ∈ range k₁,
      ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB (2 ^ k * s) st.1 ∧ True) := by
    rw [← hsum]
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (slow_split H hlev i fun _ => True)
    exact FDist.prob_congr _ fun st => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  obtain ⟨i, hi, k, hk, h⟩ := exists_pair_ge hk₀ hk₁ _ htot
  refine ⟨i, hi, k, hk, h.trans (le_of_eq (FDist.prob_congr _ fun st => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩))⟩

open Classical in
/-- **The small sample**: if the overshoot over `t` is at most `1/2`, a stopping time and a level
below `t` have probability at least `1/(2k₀k₁)`. -/
theorem slow_pigeonhole_small {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {k₀ k₁ : ℕ} (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hstop : s ≤ (gamJ n d j / 40) ^ k₀)
    (hlev : Cj * (gamJ n d j * s + R) < 2 ^ k₁ * s) {t : ℝ} (ht : 0 < t)
    (hover : 2 * k₀ * slowA₀ * ((∑ z, phiO G n d j Cj m t z) / n) +
      8 * cO C₀ b₀ * gamJ n d j * s / t ≤ 1 / 2) :
    ∃ i < k₀, ∃ k < k₁, 1 / (2 * ((k₀ : ℝ) * k₁)) ≤
      ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB (2 ^ k * s) st.1 ∧ (#st.1 : ℝ) ≤ t) := by
  have hsum := slow_stop_sum H hstop
  have hov := slow_overshoot H ht k₀
  set D : ℕ → FDist (St V) := fun i =>
    (slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)
  have hsplit : ∀ i, (D i).prob (fun st => s ≤ #st.1) ≤
      (D i).prob (fun st => s ≤ #st.1 ∧ (#st.1 : ℝ) ≤ t) + (D i).prob (fun st => t < #st.1) := by
    intro i
    refine le_trans ((D i).prob_mono fun st _ h => ?_) ((D i).prob_or_le _ _)
    by_cases h' : (#st.1 : ℝ) ≤ t
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (not_le.1 h')
  have htot : 1 / 2 ≤ ∑ i ∈ range k₀, ∑ k ∈ range k₁, (D i).prob
      (fun st => levB (2 ^ k * s) st.1 ∧ (#st.1 : ℝ) ≤ t) := by
    have h1 : ∑ i ∈ range k₀, (D i).prob (fun st => s ≤ #st.1) ≤
        ∑ i ∈ range k₀, (D i).prob (fun st => s ≤ #st.1 ∧ (#st.1 : ℝ) ≤ t) +
          ∑ i ∈ range k₀, (D i).prob (fun st => t < #st.1) := by
      rw [← sum_add_distrib]; exact sum_le_sum fun i _ => hsplit i
    have h2 : ∑ i ∈ range k₀, (D i).prob (fun st => s ≤ #st.1 ∧ (#st.1 : ℝ) ≤ t) ≤
        ∑ i ∈ range k₀, ∑ k ∈ range k₁, (D i).prob
          (fun st => levB (2 ^ k * s) st.1 ∧ (#st.1 : ℝ) ≤ t) :=
      sum_le_sum fun i _ => slow_split H hlev i fun U => (#U : ℝ) ≤ t
    have h3 : ∑ i ∈ range k₀, (D i).prob (fun st => s ≤ #st.1) = 1 := hsum
    have h4 : ∑ i ∈ range k₀, (D i).prob (fun st => t < #st.1) ≤ 1 / 2 := hov.trans hover
    linarith
  obtain ⟨i, hi, k, hk, h⟩ := exists_pair_ge hk₀ hk₁ _ htot
  exact ⟨i, hi, k, hk, le_trans (le_of_eq (by ring)) h⟩

end Slow

/-! ### The one-step sample -/

/-- `Pr(Q ∧ P) ≤ Pr(Q | P)`. -/
theorem FDist.prob_and_le_cond {α : Type*} [Fintype α] (D : FDist α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    D.prob (fun a => Q a ∧ P a) ≤ (D.cond P).prob Q := by
  by_cases h : 0 < D.prob P
  · have hP1 := D.prob_le_one P
    simp only [FDist.prob]
    refine sum_le_sum fun a _ => ?_
    rw [FDist.cond_w_of_pos D P h a]
    by_cases hQ : Q a <;> by_cases hP : P a <;> simp only [hQ, hP, and_self, and_true,
      and_false, ite_true, ite_false, le_refl]
    exact le_div_self (D.nonneg a) h hP1
  · have h0 : D.prob P = 0 := le_antisymm (not_lt.1 h) (D.prob_nonneg P)
    have : D.prob (fun a => Q a ∧ P a) ≤ D.prob P := D.prob_mono fun a _ h => h.2
    rw [h0] at this
    exact this.trans (FDist.prob_nonneg _ _)

/-- Probabilities of events about the new set do not depend on the old defining vertices. -/
theorem wGen_prob_fst {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Z : FDist Ω)
    (J vs : Ω → Finset V) (γ : ℝ) (U A B : Finset V) (P : Finset V → Prop) [DecidablePred P] :
    (wGen G Z J vs γ (U, A)).prob (fun st => P st.1) =
      (wGen G Z J vs γ (U, B)).prob (fun st => P st.1) := by
  unfold wGen
  rw [FDist.prob_map, FDist.prob_map]
  refine FDist.prob_congr _ fun o => ?_
  cases o <;> rfl

variable (G) in
/-- The edge condition of the one-step sample: at most `2C_j m` ordered edges per vertex. -/
def edgeOK (Cj m : ℝ) (U : Finset V) : Prop := (eST G U U : ℝ) ≤ 2 * (Cj * m) * #U

section OneStep

variable [Nonempty V]

open Classical in
variable (G) in
/-- One size-weighted step, conditioned on the edge condition (from states below `s`). -/
noncomputable def oneK (n d j : ℕ) (Cj m s : ℝ) (st : St V) : FDist (St V) :=
  if (#st.1 : ℝ) < s then
    (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).cond fun st' => edgeOK G Cj m st'.1
  else FDist.pure (∅, st.2)

variable (G) in
/-- The one-step sample before the choice of the level. -/
noncomputable def oneD (n d j : ℕ) (Cj m s : ℝ) : FDist (St V) :=
  singStart.bind (oneK G n d j Cj m s)

open Classical in
/-- The edge condition has probability at least `1/2`. -/
theorem edgeOK_prob {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {st : St V} (hU : st.1.Nonempty) (hUs : (#st.1 : ℝ) < s) :
    1 / 2 ≤ (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st).prob
      fun st' => edgeOK G Cj m st'.1 := by
  have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, -⟩ := H.pair.facts hn hd
  have hb₀ := H.b₀_pos
  set D := wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st
  have hcEd : 0 < cEdge C₀ b₀ j := by unfold cEdge; positivity
  have hCj : 0 < Cj := by linarith [H.Cj_ge']
  have hT : 0 < 2 * (Cj * m) := by positivity
  have hle : D.prob (fun st' => ¬ edgeOK G Cj m st'.1) ≤
      D.prob (fun st' => 2 * (Cj * m) < (eST G st'.1 st'.1 : ℝ) / #st'.1) := by
    refine D.prob_mono fun st' _ h' => ?_
    unfold edgeOK at h'
    push Not at h'
    rcases Nat.eq_zero_or_pos #st'.1 with h0 | h0
    · rw [card_eq_zero.1 h0] at h'; simp [eST] at h'
    · have : (0 : ℝ) < #st'.1 := by exact_mod_cast h0
      rw [lt_div_iff₀ this]; linarith
  have h3 : D.prob (fun st' => ¬ edgeOK G Cj m st'.1) ≤ 1 / 2 := by
    refine hle.trans ((D.markov' (fun _ _ => by positivity) hT).trans ?_)
    rw [div_le_iff₀ hT]
    have := slow_exp_edges_le H (st := st) hU (hUs.le.trans H.s_le)
    have hC : cEdge C₀ b₀ j ≤ Cj / 10 := by linarith [H.Cj_ge']
    calc D.exp (fun st' => (eST G st'.1 st'.1 : ℝ) / #st'.1) ≤ cEdge C₀ b₀ j * m := this
      _ ≤ Cj / 10 * m := by gcongr
      _ ≤ 1 / 2 * (2 * (Cj * m)) := by nlinarith
  rw [D.prob_not] at h3
  linarith

open Classical in
/-- **The one-step sample satisfies the hypotheses of Lemma 10.3.** -/
theorem one_stepOK {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {u : ℝ} (hu : 0 < u) :
    GStepOK G (jZ V j) (jJ G) jVs (gamJ n d j) (slowProc G n d j Cj m R s 0)
      (oneK G n d j Cj m s) (actE s) (levB u) (1 / 2) where
  pos := by norm_num
  mono st hst := by
    unfold oneK
    split_ifs with hs
    · have hne : ¬ st.1.Nonempty := fun h => hst ⟨h, hs⟩
      rw [not_nonempty_iff_eq_empty] at hne
      refine ((wGen_supp st).cond _).mono fun st' h' hL => ?_
      have := h'.2.2
      rw [hne, nbhdSet_empty, subset_empty] at this
      rw [this] at hL; have := hL.1; simp at this; linarith
    · exact FDist.allSupp_pure fun hL => by have := hL.1; simp at this; linarith
  ne st _ hst := hst.1
  step st _ hst := by
    have hγ := H.gam_pos
    refine ⟨fun U' => edgeOK G Cj m U', ⟨?_, hγ.le⟩, ?_, ?_⟩
    · rw [wMassG_eq H.d_pos hγ H.incl_J st.1 hst.1, div_le_one (by
        have := hst.1.card_pos; have := H.d_pos; positivity)]
      exact_mod_cast card_nbhdSet_le H.srg st.1
    · unfold oneK; rw [ite_eq_left hst.2]
    · exact edgeOK_prob H hst.1 hst.2

/-- `a ≤ 2` for the one-step sample. -/
theorem one_aV {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (x : V) : aV n (oneD G n d j Cj m s) (levB u) x ≤ 2 := by
  have := aV_gstep (n := n) H.d_pos H.gam_pos H.incl_J (one_stepOK H hu) x
  have h2 := Pop_le_sup (G := G) (d := d) (c := 1)
    (fun y => aV_singStart H.srg (actE s) y) H.srg H.d_pos x
  calc _ ≤ 1 / (1 / 2) * Pop G d (aV n (slowProc G n d j Cj m R s 0) (actE s)) x := this
    _ ≤ 1 / (1 / 2) * 1 := by gcongr; exact h2
    _ = 2 := by norm_num

/-- `Y ≤ B + (Λ - 1)(1 + 2R)` for the one-step sample. -/
theorem one_yV {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) {x y : V} (hxy : x ≠ y) :
    yV G n d (oneD G n d j Cj m s) (levB u) x y ≤
      slowB R C₀ (gamJ n d j) s + (slowΛ C₀ b₀ - 1) * (1 + 2 * R) := by
  have hR := H.pair.R_ge
  exact slow_y_step H (one_stepOK H hu) (A := 1) (A' := 2)
    (fun z => aV_singStart H.srg (actE s) z) (fun z => one_aV H hu z) (by unfold slowA₀; norm_num)
    (by unfold slowA₀; norm_num) (by linarith)
    (fun z w hzw => yV_singStart H.srg H.pair H.d_pos (actE s) hzw) hxy

open Classical in
/-- Outcomes of the one-step sample. -/
theorem oneD_supp {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) :
    (oneD G n d j Cj m s).AllSupp fun st => Vis G st.2 st.1 ∧ #st.2 ≤ 1 + 2 * j ∧
      edgeOK G Cj m st.1 := by
  have hs1 := H.s_pos
  refine FDist.AllSupp.bind (P := fun st : St V => ∃ z : V, st = ({z}, {z}))
    (FDist.allSupp_map fun z _ => ⟨z, rfl⟩) fun st ⟨z, hz⟩ => ?_
  subst hz
  have hlt : ((#({z} : Finset V) : ℕ) : ℝ) < s := by simp only [card_singleton]; norm_num; linarith
  have hpos : 0 < (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, {z})).prob
      fun st' => edgeOK G Cj m st'.1 :=
    lt_of_lt_of_le (by norm_num) (edgeOK_prob H (st := ({z}, {z})) (singleton_nonempty z) hlt)
  unfold oneK
  rw [ite_eq_left hlt]
  refine ((wGen_supp ({z}, {z})).cond _).and (FDist.allSupp_cond hpos) |>.mono fun st' h' => ?_
  obtain ⟨⟨hv, hc, -⟩, he⟩ := h'
  exact ⟨hv (vis_singleton (mem_singleton_self z)), by simpa using hc, he⟩

open Classical in
/-- **`Pr(t/2 < |U|) ≥ φ̄`** for the one-step sample. -/
theorem oneD_phi {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (t : ℝ) :
    (∑ z, phiO G n d j Cj m t z) / n ≤ (oneD G n d j Cj m s).prob (fun st => t / 2 < #st.1) := by
  have hs1 := H.s_pos
  unfold oneD singStart
  rw [FDist.prob_bind, FDist.exp_map, FDist.exp_uniform, H.srg.card]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (Nat.cast_nonneg _)
  have hlt : ((#({z} : Finset V) : ℕ) : ℝ) < s := by simp only [card_singleton]; norm_num; linarith
  simp only [oneK, ite_eq_left hlt]
  have key := wGen_prob_fst (G := G) (jZ V j) (jJ G) jVs (gamJ n d j) {z} ∅ {z}
    (fun U => t / 2 < (#U : ℝ) ∧ edgeOK G Cj m U)
  calc phiO G n d j Cj m t z = (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, ∅)).prob
        (fun st' => (fun U => t / 2 < (#U : ℝ) ∧ edgeOK G Cj m U) st'.1) :=
        FDist.prob_congr _ fun _ => Iff.rfl
    _ = (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, {z})).prob
        (fun st' => (fun U => t / 2 < (#U : ℝ) ∧ edgeOK G Cj m U) st'.1) := key
    _ ≤ _ := le_trans (le_of_eq (FDist.prob_congr _ fun _ => Iff.rfl))
        (FDist.prob_and_le_cond _ _ _)

/-- **The mean size of the one-step sample**: `𝔼|U| ≤ 2C_E(γ + R)`. -/
theorem oneD_exp_card {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) :
    (oneD G n d j Cj m s).exp (fun st => (#st.1 : ℝ)) ≤
      2 * (cEJ C₀ b₀ * (gamJ n d j + R)) := by
  classical
  have hs1 := H.s_pos
  unfold oneD singStart
  rw [FDist.exp_bind, FDist.exp_map]
  refine FDist.exp_le_const _ fun z _ => ?_
  have hlt : ((#({z} : Finset V) : ℕ) : ℝ) < s := by simp only [card_singleton]; norm_num; linarith
  simp only [oneK, ite_eq_left hlt]
  refine (FDist.exp_cond_le _ _ (fun _ => Nat.cast_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2)
    (edgeOK_prob H (st := ({z}, {z})) (singleton_nonempty z) hlt)).trans ?_
  have := slow_exp_card_le H (st := ({z}, {z})) (singleton_nonempty z)
  simp only [card_singleton, Nat.cast_one, mul_one] at this
  linarith

open Classical in
/-- **The level of the one-step sample**: some dyadic level `u = 2ᵏ t/2` has probability at least
`φ̄ 2⁻ᵏ/4 = φ̄ t/(8u)`. -/
theorem one_pigeonhole {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {t M : ℝ} (_ht : 0 < t) {k₁ : ℕ} (hk₁ : 1 ≤ k₁)
    (hφ : 0 < (∑ z, phiO G n d j Cj m t z) / n)
    (hM : 4 * (cEJ C₀ b₀ * (gamJ n d j + R)) ≤ (∑ z, phiO G n d j Cj m t z) / n * M)
    (hMk : M ≤ 2 ^ k₁ * (t / 2)) :
    ∃ k < k₁, (∑ z, phiO G n d j Cj m t z) / n / 4 / 2 ^ k ≤
      (oneD G n d j Cj m s).prob (fun st => levB (2 ^ k * (t / 2)) st.1) := by
  have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, -⟩ := H.pair.facts hn hd
  have hb₀ := H.b₀_pos
  have hγ := H.gam_pos
  have hR := H.pair.R_ge
  set φ := (∑ z, phiO G n d j Cj m t z) / n
  set D := oneD G n d j Cj m s
  have hcEJ : 0 < cEJ C₀ b₀ := by unfold cEJ; positivity
  have hM0 : 0 < M := by
    by_contra hc; push Not at hc
    have : φ * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hφ.le hc
    have : 0 < 4 * (cEJ C₀ b₀ * (gamJ n d j + R)) := by positivity
    linarith
  -- the window `t/2 < |U| < M`
  have h1 := oneD_phi H (s := s) t
  have h2 : D.prob (fun st => M ≤ #st.1) ≤ φ / 2 := by
    refine (D.markov (fun _ _ => Nat.cast_nonneg _) hM0).trans ?_
    rw [div_le_iff₀ hM0]
    have := oneD_exp_card H (s := s) (m := m)
    linarith
  have h3 : φ / 2 ≤ D.prob (fun st => t / 2 < #st.1 ∧ (#st.1 : ℝ) < M) := by
    have : D.prob (fun st => t / 2 < #st.1) ≤
        D.prob (fun st => t / 2 < #st.1 ∧ (#st.1 : ℝ) < M) + D.prob (fun st => M ≤ #st.1) := by
      refine le_trans (D.prob_mono fun st _ h => ?_) (D.prob_or_le _ _)
      by_cases h' : (#st.1 : ℝ) < M
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (not_lt.1 h')
    linarith
  -- the levels
  have h4 : D.prob (fun st => t / 2 < #st.1 ∧ (#st.1 : ℝ) < M) ≤
      ∑ k ∈ range k₁, D.prob (fun st => levB (2 ^ k * (t / 2)) st.1) := by
    refine le_trans (D.prob_mono fun st _ h => ?_) (FDist.prob_exists_le _ (range k₁) _)
    obtain ⟨k, hk, hk'⟩ := exists_level k₁ h.1.le (lt_of_lt_of_le h.2 hMk)
    refine ⟨k, mem_range.2 hk, hk'.1, ?_⟩
    calc (#st.1 : ℝ) < 2 ^ (k + 1) * (t / 2) := hk'.2
      _ = 2 * (2 ^ k * (t / 2)) := by ring
  -- weighted pigeonhole
  by_contra hcon
  push Not at hcon
  have hlt : ∑ k ∈ range k₁, D.prob (fun st => levB (2 ^ k * (t / 2)) st.1) <
      ∑ k ∈ range k₁, φ / 4 * (1 / 2) ^ k := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun k hk => ?_
    have := hcon k (mem_range.1 hk)
    rw [one_div_pow, ← div_eq_mul_one_div]
    exact this
  have hgeo : ∑ k ∈ range k₁, φ / 4 * (1 / 2 : ℝ) ^ k ≤ φ / 4 * 2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le k₁) (by positivity)
  linarith

open Classical in
/-- **The one-step sample at a level is a sample.** -/
theorem one_sampleOK {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {u : ℝ}
    (hu : 0 < u) (hα : 0 < (oneD G n d j Cj m s).prob fun st => levB u st.1) :
    SampleOK G n d m ((oneD G n d j Cj m s).cond fun st => levB u st.1) u
      (4 / (oneD G n d j Cj m s).prob fun st => levB u st.1)
      (2 * (slowB R C₀ (gamJ n d j) s + (slowΛ C₀ b₀ - 1) * (1 + 2 * R)) /
        ((oneD G n d j Cj m s).prob (fun st => levB u st.1) * u))
      (2 * Cj) (1 + 2 * j) := by
  have hn := H.n_pos; have hd := H.d_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set D := oneD G n d j Cj m s
  set α := D.prob fun st => levB u st.1
  refine ⟨fun st hst => ?_, fun z => ?_, fun x y hxy => ?_⟩
  · have h1 := FDist.cond_supp hα hst
    obtain ⟨hv, hc, he⟩ := oneD_supp H st (FDist.cond_supp' hst)
    refine ⟨h1.1, h1.2, ?_, hv, hc⟩
    unfold edgeOK at he; linarith
  · have h1 := cond_exp_le_wexp D hu hα (fun U => if z ∈ U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_one_eq D _ hn] at h1
    rw [incl, FDist.prob_eq_exp]
    refine h1.trans ?_
    have := one_aV H hu z (s := s) (m := m) (Cj := Cj)
    calc 2 * u * (aV n D (levB u) z / n) / α ≤ 2 * u * (2 / n) / α := by gcongr
      _ = 4 / α * u / n := by field_simp; ring
  · have h1 := cond_exp_le_wexp D hu hα
      (fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0)
      (fun U => by split_ifs <;> norm_num)
    rw [wexp_two_eq D _ hn hd] at h1
    rw [FDist.prob_eq_exp]
    refine h1.trans ?_
    have := one_yV H hu hxy (s := s) (m := m) (Cj := Cj)
    calc 2 * u * (((d : ℝ) / n) ^ 2 * yV G n d D (levB u) x y) / α ≤
          2 * u * (((d : ℝ) / n) ^ 2 * (slowB R C₀ (gamJ n d j) s +
            (slowΛ C₀ b₀ - 1) * (1 + 2 * R))) / α := by gcongr
      _ = _ := by field_simp

end OneStep

end WLUpper
