/-
# Lemma 10.5: the overshoot of one step

For a nonempty `U` and the outcome `Y = N(U) ∩ J` of `J`, put `X_z = |N(z) ∩ J|` (`z ∈ U`).
If some `X_z ≥ ∑ X/2`, then `|Y| ≤ 2X_z` and `N(z) ∩ J` is itself a large outcome of a step from
`{z}`; otherwise `|Y| ≤ (2/t)∑_{z ≠ w} X_z X_w` when `|Y| > t` (`overshoot_pt`). Hence a
conditioned step of the slow process from `U` overshoots `t` with probability at most
`(4/|U|)∑_{z ∈ U} φ(z) + 4C_o γ|U|/t` (`slow_overshoot_step`), where `φ(z)` is the probability
that a step from `{z}` gives more than `t/2` vertices with at most `2C_j m` edges per vertex.
Summed over the process (`slow_potential`, `slow_overshoot`): at most `2kA₀φ̄ + 8C_oγs/t`.
-/
import SRGLogUpperBound.Sparse.SampleProps

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The real-number core: if `t < y ≤ ∑ X` and no `X_z ≥ ∑X/2`, then `y ≤ (2/t)∑_{z≠w} X_zX_w`. -/
theorem overshoot_core {ι : Type*} [DecidableEq ι] (U : Finset ι) (X : ι → ℝ) (hX0 : ∀ z, 0 ≤ X z)
    {t y : ℝ} (ht : 0 < t) (hty : t < y) (hyZ : y ≤ ∑ z ∈ U, X z)
    (hsmall : ∀ z ∈ U, X z < (∑ z ∈ U, X z) / 2) :
    y ≤ 2 / t * ∑ z ∈ U, ∑ w ∈ U, (if z = w then 0 else X z * X w) := by
  obtain ⟨Zt, hZt⟩ : ∃ Zt, Zt = ∑ z ∈ U, X z := ⟨_, rfl⟩
  rw [← hZt] at hyZ hsmall
  have hsq : Zt ^ 2 = ∑ z ∈ U, X z ^ 2 + ∑ z ∈ U, ∑ w ∈ U,
      (if z = w then 0 else X z * X w) := by
    rw [hZt, sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    have h3 : ∑ w ∈ U, (if z = w then X z ^ 2 else 0) = X z ^ 2 := by rw [sum_ite_eq, ite_eq_left hz]
    rw [← h3, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hzw : z = w
    · subst hzw; simp [sq]
    · simp [hzw]
  have hdiag : ∑ z ∈ U, X z ^ 2 ≤ Zt / 2 * Zt := by
    calc ∑ z ∈ U, X z ^ 2 ≤ ∑ z ∈ U, Zt / 2 * X z := sum_le_sum fun z hz => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hsmall z hz).le (hX0 z)
      _ = Zt / 2 * Zt := by rw [← mul_sum, hZt]
  have hZ : t < Zt := lt_of_lt_of_le hty hyZ
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  nlinarith

/-- **The pointwise overshoot bound.** -/
theorem overshoot_pt (U J : Finset V) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) :
    (if t < #(nbhdSet G U ∩ J) ∧ (eST G (nbhdSet G U ∩ J) (nbhdSet G U ∩ J) : ℝ) ≤
        M * #(nbhdSet G U ∩ J) then (#(nbhdSet G U ∩ J) : ℝ) else 0) ≤
      2 * ∑ z ∈ U, (if t / 2 < #(nbhd G z ∩ J) ∧ (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤
          2 * M * #(nbhd G z ∩ J) then (#(nbhd G z ∩ J) : ℝ) else 0) +
        2 / t * ∑ z ∈ U, ∑ w ∈ U, (if z = w then 0 else
          (#(nbhd G z ∩ J) : ℝ) * #(nbhd G w ∩ J)) := by
  have hg0 : 0 ≤ ∑ z ∈ U, (if t / 2 < #(nbhd G z ∩ J) ∧ (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤
      2 * M * #(nbhd G z ∩ J) then (#(nbhd G z ∩ J) : ℝ) else 0) :=
    sum_nonneg fun z _ => by split_ifs <;> positivity
  have hp0 : 0 ≤ ∑ z ∈ U, ∑ w ∈ U, (if z = w then 0 else
      (#(nbhd G z ∩ J) : ℝ) * #(nbhd G w ∩ J)) :=
    sum_nonneg fun z _ => sum_nonneg fun w _ => by split_ifs <;> positivity
  have hp1 : 0 ≤ 2 / t * ∑ z ∈ U, ∑ w ∈ U, (if z = w then 0 else
      (#(nbhd G z ∩ J) : ℝ) * #(nbhd G w ∩ J)) := mul_nonneg (by positivity) hp0
  by_cases hY : t < #(nbhdSet G U ∩ J) ∧ (eST G (nbhdSet G U ∩ J) (nbhdSet G U ∩ J) : ℝ) ≤
      M * #(nbhdSet G U ∩ J)
  swap
  · rw [ite_eq_right hY]; linarith
  rw [ite_eq_left hY]
  obtain ⟨hYt, hYe⟩ := hY
  have hYZ : (#(nbhdSet G U ∩ J) : ℝ) ≤ ∑ z ∈ U, (#(nbhd G z ∩ J) : ℝ) := by
    have h1 : nbhdSet G U ∩ J ⊆ U.biUnion fun z => nbhd G z ∩ J := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      obtain ⟨z, hz, hzx⟩ := mem_nbhdSet.1 hx1
      exact mem_biUnion.2 ⟨z, hz, mem_inter.2 ⟨(mem_nbhd G).2 hzx, hx2⟩⟩
    have := (card_le_card h1).trans card_biUnion_le
    exact_mod_cast this
  by_cases hbig : ∃ z ∈ U, (∑ z ∈ U, (#(nbhd G z ∩ J) : ℝ)) / 2 ≤ #(nbhd G z ∩ J)
  · obtain ⟨z, hz, hzX⟩ := hbig
    have hsub : nbhd G z ∩ J ⊆ nbhdSet G U ∩ J := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      exact mem_inter.2 ⟨mem_nbhdSet.2 ⟨z, hz, (mem_nbhd G).1 hx1⟩, hx2⟩
    have h1 : (#(nbhdSet G U ∩ J) : ℝ) ≤ 2 * #(nbhd G z ∩ J) := by linarith
    have hcond : t / 2 < #(nbhd G z ∩ J) ∧ (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤
        2 * M * #(nbhd G z ∩ J) := by
      refine ⟨by linarith, ?_⟩
      have he : (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤
          eST G (nbhdSet G U ∩ J) (nbhdSet G U ∩ J) := by
        exact_mod_cast eST_mono hsub hsub
      calc (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤
            eST G (nbhdSet G U ∩ J) (nbhdSet G U ∩ J) := he
        _ ≤ M * #(nbhdSet G U ∩ J) := hYe
        _ ≤ M * (2 * #(nbhd G z ∩ J)) := by gcongr
        _ = 2 * M * #(nbhd G z ∩ J) := by ring
    have h2 : (#(nbhd G z ∩ J) : ℝ) ≤ ∑ z ∈ U, (if t / 2 < #(nbhd G z ∩ J) ∧
        (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤ 2 * M * #(nbhd G z ∩ J) then
          (#(nbhd G z ∩ J) : ℝ) else 0) := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun z => if t / 2 < #(nbhd G z ∩ J) ∧
        (eST G (nbhd G z ∩ J) (nbhd G z ∩ J) : ℝ) ≤ 2 * M * #(nbhd G z ∩ J) then
          (#(nbhd G z ∩ J) : ℝ) else 0) (fun w _ => by split_ifs <;> positivity) hz)
      simp only [ite_eq_left hcond]
    linarith
  · push Not at hbig
    have := overshoot_core U (fun z => (#(nbhd G z ∩ J) : ℝ)) (fun _ => Nat.cast_nonneg _) ht hYt
      hYZ hbig
    linarith

/-- The constant `C_o` of `𝔼 X_z X_w ≤ C_o γ²`. -/
noncomputable def cO (C₀ b₀ : ℝ) : ℝ := 9 + C₀ + (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀

theorem FDist.prob_cond_le_and {α : Type*} [Fintype α] (D : FDist α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] {α₀ : ℝ} (h0 : 0 < α₀) (hα : α₀ ≤ D.prob P) :
    (D.cond P).prob Q ≤ D.prob (fun a => Q a ∧ P a) / α₀ := by
  have hp : 0 < D.prob P := h0.trans_le hα
  have e : (D.cond P).prob Q = (D.cond P).prob (fun a => Q a ∧ P a) := by
    rw [FDist.prob_eq_exp, FDist.prob_eq_exp]
    refine FDist.exp_congr _ fun a ha => ?_
    have := FDist.cond_supp hp ha
    by_cases hq : Q a
    · rw [ite_eq_left hq, ite_eq_left ⟨hq, this⟩]
    · rw [ite_eq_right hq, ite_eq_right fun h => hq h.1]
  rw [e]
  exact FDist.prob_cond_le D P _ h0 hα

set_option maxHeartbeats 1000000 in
/-- **The cross moment**: `𝔼 X_z X_w ≤ C_o γ²` for `z ≠ w`. -/
theorem slow_cross_le [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {z w : V} (hzw : z ≠ w) :
    (jZ V j).exp (fun zs => (#(nbhd G z ∩ jJ G zs) : ℝ) * #(nbhd G w ∩ jJ G zs)) ≤
      cO C₀ b₀ * gamJ n d j ^ 2 := by
  have h := H.srg; have hP := H.pair; have hn := H.n_pos; have hd := H.d_pos
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hb₀ := H.b₀_pos
  have hγ := H.gam_pos
  have hγ80 := H.gam_ge
  -- as a double sum
  have e1 : ∀ zs : Fin j → V × V, (#(nbhd G z ∩ jJ G zs) : ℝ) * #(nbhd G w ∩ jJ G zs) =
      ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G w,
        (if x ∈ jJ G zs ∧ y ∈ jJ G zs then (1 : ℝ) else 0) := by
    intro zs
    rw [card_inter_eq_sum, card_inter_eq_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ jJ G zs <;> by_cases hy : y ∈ jJ G zs <;> simp [hx, hy]
  simp_rw [e1]
  rw [FDist.exp_sum]
  simp_rw [FDist.exp_sum, ← FDist.prob_eq_exp]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => slow_pair_le H x y).trans ?_
  set q : ℝ := ((d : ℝ) / n) ^ 2 with hq
  rw [show ((d : ℝ) / n) ^ 4 = q * q by rw [hq]; ring]
  simp only [sum_add_distrib]
  -- the three sums
  have s1 : ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G w, (if x = y then pJ n d j else 0) =
      #(nbhd G z ∩ nbhd G w) * pJ n d j := by
    rw [sum_congr rfl fun x _ => sum_ite_eq (nbhd G w) x (fun _ => pJ n d j), sum_ite_mem,
      sum_const, nsmul_eq_mul]
  have s2 : ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G w,
      (j : ℝ) * (q * q) * (1 + 4 * R ^ 2 * (if G.Adj x y then 1 else 0)) =
      (j : ℝ) * (q * q) * ((d : ℝ) ^ 2 + 4 * R ^ 2 * eST G (nbhd G z) (nbhd G w)) := by
    rw [eST_eq_sum₂]
    simp only [mul_add, mul_one, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul, ← mul_sum]
    ring
  have s3 : ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G w, (j : ℝ) ^ 2 * (q * q) =
      (j : ℝ) ^ 2 * (q * q) * (d : ℝ) ^ 2 := by
    simp only [sum_const, card_nbhd h, nsmul_eq_mul]; ring
  rw [s1, s2, s3]
  -- the bounds
  have hpJq := pJ_ge H.jq H.dn_le SlowHyp.dn_nonneg
  rw [← hq] at hpJq
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast H.j_pos
  have hjqd : (j : ℝ) * q * d ≤ 2 * gamJ n d j := by
    rw [gamJ]; nlinarith
  have hcod := codeg_le h hP hzw
  have hcod' : (#(nbhd G z ∩ nbhd G w) : ℝ) ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by
    refine hcod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    split_ifs <;> linarith
  have hthree := threewalk h hP hn hd hzw
  have hκ3 := R2kappa3 hP hn hd H.kappa
  have hqκ : R ^ 2 * (q * ((d : ℝ) ^ 2 / n)) ≤ C₀ ^ 2 * b₀ := by
    have e : q * ((d : ℝ) ^ 2 / n) = ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2 := by
      rw [hq]; field_simp
    rw [e, ← mul_div_assoc]; exact hκ3
  have hγγ : gamJ n d j ≤ gamJ n d j ^ 2 / 80 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  -- (a)
  have ta : (#(nbhd G z ∩ nbhd G w) : ℝ) * pJ n d j ≤ C₀ * gamJ n d j ^ 2 := by
    have hpJ0 := pJ_nonneg (n := n) (d := d) j H.dn_le SlowHyp.dn_nonneg
    have h3 : (1 + 2 * R) * ((d : ℝ) / n) ≤ 3 * C₀ := by
      have h4 : R * ((d : ℝ) / n) ≤ C₀ := by
        have : R * d / n ≤ C₀ / m := hRd
        rw [mul_div_assoc] at this
        exact this.trans (div_le_self (by linarith) hm1)
      have h5 : (d : ℝ) / n ≤ R * ((d : ℝ) / n) := le_mul_of_one_le_left SlowHyp.dn_nonneg hR1
      nlinarith
    calc (#(nbhd G z ∩ nbhd G w) : ℝ) * pJ n d j ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) * pJ n d j := by
          gcongr
      _ = (1 + 2 * R) * ((d : ℝ) / n) * gamJ n d j := by rw [gamJ]; field_simp
      _ ≤ 3 * C₀ * gamJ n d j := by gcongr
      _ ≤ 3 * C₀ * (gamJ n d j ^ 2 / 80) := by gcongr
      _ ≤ C₀ * gamJ n d j ^ 2 := by
          have : 0 ≤ C₀ * gamJ n d j ^ 2 := by positivity
          nlinarith
  -- (b)
  have tb : (j : ℝ) * (q * q) * (d : ℝ) ^ 2 + (j : ℝ) ^ 2 * (q * q) * (d : ℝ) ^ 2 ≤
      8 * gamJ n d j ^ 2 := by
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h2 : ((j : ℝ) * q * d) ^ 2 ≤ (2 * gamJ n d j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjqd 2
    have h0 : 0 ≤ (q * q) * (d : ℝ) ^ 2 := by positivity
    calc (j : ℝ) * (q * q) * (d : ℝ) ^ 2 + (j : ℝ) ^ 2 * (q * q) * (d : ℝ) ^ 2 ≤
          (j : ℝ) ^ 2 * (q * q) * (d : ℝ) ^ 2 + (j : ℝ) ^ 2 * (q * q) * (d : ℝ) ^ 2 := by
          gcongr
      _ = 2 * ((j : ℝ) * q * d) ^ 2 := by ring
      _ ≤ 2 * (2 * gamJ n d j) ^ 2 := by gcongr
      _ = 8 * gamJ n d j ^ 2 := by ring
  -- (c)
  have tc : (j : ℝ) * (q * q) * (4 * R ^ 2 * eST G (nbhd G z) (nbhd G w)) ≤
      (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ * gamJ n d j ^ 2 := by
    calc (j : ℝ) * (q * q) * (4 * R ^ 2 * eST G (nbhd G z) (nbhd G w)) ≤
          (j : ℝ) * (q * q) * (4 * R ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n))) := by
          gcongr
      _ = 4 * (3 + 4 * C₀ ^ 2) * (R ^ 2 * (q * ((d : ℝ) ^ 2 / n))) * ((j : ℝ) * q * d) := by ring
      _ ≤ 4 * (3 + 4 * C₀ ^ 2) * (C₀ ^ 2 * b₀) * (2 * gamJ n d j) := by gcongr
      _ = 8 * ((3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀) * gamJ n d j := by ring
      _ ≤ 8 * ((3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀) * (gamJ n d j ^ 2 / 80) := by gcongr
      _ ≤ (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ * gamJ n d j ^ 2 := by
          have : 0 ≤ (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ * gamJ n d j ^ 2 := by positivity
          nlinarith
  unfold cO
  nlinarith [ta, tb, tc]

variable (G) in
/-- `φ(z)`: a step from `{z}` gives more than `t/2` vertices with at most `2C_j m` edges per
vertex. -/
noncomputable def phiO [Nonempty V] (n d j : ℕ) (Cj m t : ℝ) (z : V) : ℝ :=
  (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, ∅)).prob
    (fun st' => t / 2 < #st'.1 ∧ (eST G st'.1 st'.1 : ℝ) ≤ 2 * (Cj * m) * #st'.1)

theorem wMassG_le_one [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {U : Finset V} (hU : U.Nonempty) :
    wMassG G (jZ V j) (jJ G) (gamJ n d j) U ≤ 1 ∧ 0 ≤ gamJ n d j := by
  refine ⟨?_, H.gam_pos.le⟩
  rw [wMassG_eq H.d_pos H.gam_pos H.incl_J U hU, div_le_one (by
    have := hU.card_pos; have := H.d_pos; positivity)]
  exact_mod_cast card_nbhdSet_le H.srg U

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The overshoot of one conditioned step.** -/
theorem slow_overshoot_step [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {t : ℝ} (ht : 0 < t) {st : St V}
    (hU : st.1.Nonempty) (hUs : (#st.1 : ℝ) < s) :
    (slowK G n d j Cj m R s st).prob (fun st' => t < #st'.1) ≤
      4 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z + 4 * cO C₀ b₀ * gamJ n d j * #st.1 / t := by
  have hγ := H.gam_pos
  have hU0 : (0 : ℝ) < #st.1 := by exact_mod_cast hU.card_pos
  have hCj : 0 ≤ Cj := le_trans (by unfold cEJ; have := H.b₀_pos; positivity) H.Cj_ge
  have hm : 0 ≤ m := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).1
  have hM : 0 ≤ Cj * m := mul_nonneg hCj hm
  have hcO : 0 ≤ cO C₀ b₀ := by
    unfold cO; have := H.b₀_pos
    have : 0 ≤ C₀ := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).2.1
    positivity
  unfold slowK
  rw [ite_eq_left hUs]
  set W := wGen G (jZ V j) (jJ G) jVs (gamJ n d j) st
  refine (FDist.prob_cond_le_and W _ _ (by norm_num) (slowGood_prob H hU hUs)).trans ?_
  -- drop to the edge condition
  have h1 : W.prob (fun st' => t < #st'.1 ∧ slowGood G n d j Cj m R st.1 st'.1) ≤
      W.prob (fun st' => t < #st'.1 ∧ (eST G st'.1 st'.1 : ℝ) ≤ Cj * m * #st'.1) :=
    W.prob_mono fun st' _ h' => ⟨h'.1, h'.2.2.2⟩
  -- the tilt
  set f : Finset V → ℝ := fun Y => if t < #Y ∧ (eST G Y Y : ℝ) ≤ Cj * m * #Y then (#Y : ℝ) else 0
  have hf0 : f ∅ = 0 := by simp only [f, card_empty, Nat.cast_zero]; rw [ite_eq_right]; intro h; linarith [h.1]
  have hs := wMassG_le_one H hU
  have e1 : W.prob (fun st' => t < #st'.1 ∧ (eST G st'.1 st'.1 : ℝ) ≤ Cj * m * #st'.1) =
      (jZ V j).exp (fun zs => f (nbhdSet G st.1 ∩ jJ G zs)) / (gamJ n d j * #st.1) := by
    rw [← wGen_tilt hs f hf0, FDist.prob_eq_exp]
    refine W.exp_congr fun st' _ => ?_
    simp only [f]
    split_ifs with hc
    · exact (div_self (ne_of_gt (lt_trans ht hc.1))).symm
    · simp
  -- the singleton steps
  have hphi : ∀ z, (jZ V j).exp (fun zs => if t / 2 < #(nbhd G z ∩ jJ G zs) ∧
      (eST G (nbhd G z ∩ jJ G zs) (nbhd G z ∩ jJ G zs) : ℝ) ≤ 2 * (Cj * m) *
        #(nbhd G z ∩ jJ G zs) then (#(nbhd G z ∩ jJ G zs) : ℝ) else 0) =
      gamJ n d j * phiO G n d j Cj m t z := by
    intro z
    have hz : ({z} : Finset V).Nonempty := singleton_nonempty z
    have hs1 := wMassG_le_one H hz
    set g : Finset V → ℝ := fun Y => if t / 2 < #Y ∧ (eST G Y Y : ℝ) ≤ 2 * (Cj * m) * #Y then
      (#Y : ℝ) else 0
    have hg0 : g ∅ = 0 := by
      simp only [g, card_empty, Nat.cast_zero]; rw [ite_eq_right]; intro h; linarith [h.1]
    have := wGen_tilt (vs := jVs) (st := (({z} : Finset V), (∅ : Finset V))) hs1 g hg0
    unfold phiO
    rw [FDist.prob_eq_exp]
    have e2 : (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, ∅)).exp
        (fun st' => if t / 2 < #st'.1 ∧ (eST G st'.1 st'.1 : ℝ) ≤ 2 * (Cj * m) * #st'.1 then
          (1 : ℝ) else 0) =
        (wGen G (jZ V j) (jJ G) jVs (gamJ n d j) ({z}, ∅)).exp (fun st' => g st'.1 / #st'.1) := by
      refine FDist.exp_congr _ fun st' _ => ?_
      simp only [g]
      split_ifs with hc
      · exact (div_self (ne_of_gt (lt_trans (by positivity) hc.1))).symm
      · simp
    rw [e2, this, ← nbhd_eq_nbhdSet]
    simp only [card_singleton, Nat.cast_one, mul_one]
    rw [mul_div_cancel₀ _ hγ.ne']
  -- assemble
  have hpt := fun zs : Fin j → V × V => overshoot_pt (G := G) st.1 (jJ G zs) ht hM
  have h2 : (jZ V j).exp (fun zs => f (nbhdSet G st.1 ∩ jJ G zs)) ≤
      2 * ∑ z ∈ st.1, gamJ n d j * phiO G n d j Cj m t z +
        2 / t * ∑ z ∈ st.1, ∑ w ∈ st.1, (if z = w then 0 else cO C₀ b₀ * gamJ n d j ^ 2) := by
    refine ((jZ V j).exp_mono fun zs _ => hpt zs).trans ?_
    rw [FDist.exp_add, FDist.exp_mul_left, FDist.exp_mul_left, FDist.exp_sum, FDist.exp_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_of_eq (sum_congr rfl fun z _ => hphi z))
      (by norm_num)) (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity))
    rw [FDist.exp_sum]
    refine sum_le_sum fun w _ => ?_
    by_cases hzw : z = w
    · simp only [ite_eq_left hzw]; exact le_of_eq (FDist.exp_const _ 0)
    · simp only [ite_eq_right hzw]; exact slow_cross_le H hzw
  have h3 : ∑ z ∈ st.1, ∑ w ∈ st.1, (if z = w then 0 else cO C₀ b₀ * gamJ n d j ^ 2) ≤
      (#st.1 : ℝ) ^ 2 * (cO C₀ b₀ * gamJ n d j ^ 2) := by
    calc ∑ z ∈ st.1, ∑ w ∈ st.1, (if z = w then 0 else cO C₀ b₀ * gamJ n d j ^ 2) ≤
          ∑ _z ∈ st.1, ∑ _w ∈ st.1, cO C₀ b₀ * gamJ n d j ^ 2 :=
          sum_le_sum fun z _ => sum_le_sum fun w _ => by
            split_ifs
            · exact mul_nonneg hcO (sq_nonneg _)
            · exact le_rfl
      _ = (#st.1 : ℝ) ^ 2 * (cO C₀ b₀ * gamJ n d j ^ 2) := by
          simp only [sum_const, nsmul_eq_mul]; ring
  rw [e1] at h1
  have hden : 0 < gamJ n d j * #st.1 := by positivity
  have h4 : (jZ V j).exp (fun zs => f (nbhdSet G st.1 ∩ jJ G zs)) / (gamJ n d j * #st.1) ≤
      2 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z + 2 * cO C₀ b₀ * gamJ n d j * #st.1 / t := by
    rw [div_le_iff₀ hden]
    refine h2.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / t)
    rw [← mul_sum]
    have e : (2 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z +
        2 * cO C₀ b₀ * gamJ n d j * #st.1 / t) * (gamJ n d j * #st.1) =
        2 * (gamJ n d j * ∑ z ∈ st.1, phiO G n d j Cj m t z) +
          2 / t * ((#st.1 : ℝ) ^ 2 * (cO C₀ b₀ * gamJ n d j ^ 2)) := by
      field_simp
    rw [e]; linarith
  calc W.prob (fun st' => t < #st'.1 ∧ slowGood G n d j Cj m R st.1 st'.1) / (1 / 2) ≤
        ((jZ V j).exp (fun zs => f (nbhdSet G st.1 ∩ jJ G zs)) / (gamJ n d j * #st.1)) / (1 / 2) := by
        gcongr
    _ ≤ (2 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z +
          2 * cO C₀ b₀ * gamJ n d j * #st.1 / t) / (1 / 2) := by gcongr
    _ = 4 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z +
          4 * cO C₀ b₀ * gamJ n d j * #st.1 / t := by ring

/-- **The potential**: `∑_{i<k} 𝔼[|U_i|; |U_i| < s] ≤ 2s`, since active sets at least double. -/
theorem slow_potential [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (k : ℕ) :
    ∑ i ∈ range k, (slowProc G n d j Cj m R s i).exp
      (fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 0) ≤ 2 * s := by
  have hs0 : 0 < s := by linarith [H.s_pos]
  set g : St V → ℝ := fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 2 * s
  have hg0 : ∀ st, 0 ≤ g st := fun st => by simp only [g]; split_ifs <;> positivity
  have hg2 : ∀ st, g st ≤ 2 * s := fun st => by simp only [g]; split_ifs with h <;> linarith
  have hstep : ∀ i, (slowProc G n d j Cj m R s i).exp g +
      (slowProc G n d j Cj m R s i).exp (fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 0) ≤
      (slowProc G n d j Cj m R s (i + 1)).exp g := by
    intro i
    rw [← FDist.exp_add, show slowProc G n d j Cj m R s (i + 1) =
      (slowProc G n d j Cj m R s i).bind (slowK G n d j Cj m R s) from rfl, FDist.exp_bind]
    refine FDist.exp_mono _ fun st hst => ?_
    obtain ⟨hne, -⟩ := slowProc_supp H i st hst
    unfold slowK
    split_ifs with hs
    · refine FDist.const_le_exp _ fun st' hst' => ?_
      obtain ⟨hgood, -⟩ := slowK_supp_active H hne hs st' hst'
      have h1 : 2 * (#st.1 : ℝ) ≤ #st'.1 := by
        have : (2 : ℝ) ≤ gamJ n d j / 40 := by linarith [H.gam_ge]
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (#st.1))
        linarith [hgood.1]
      simp only [g, ite_eq_left hs]
      split_ifs <;> linarith
    · rw [FDist.exp_pure]; simp only [g, ite_eq_right hs]; linarith
  have htel : ∀ k, (slowProc G n d j Cj m R s 0).exp g +
      ∑ i ∈ range k, (slowProc G n d j Cj m R s i).exp
        (fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 0) ≤
      (slowProc G n d j Cj m R s k).exp g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; linarith [hstep k]
  have h1 := htel k
  have h2 : (slowProc G n d j Cj m R s k).exp g ≤ 2 * s := FDist.exp_le_const _ fun st _ => hg2 st
  have h3 : 0 ≤ (slowProc G n d j Cj m R s 0).exp g := FDist.exp_nonneg _ fun st _ => hg0 st
  linarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The overshoot of the whole process**:
`∑_{i<k} Pr(stop at i+1 with size > t) ≤ 2k A₀ φ̄ + 8C_oγs/t`. -/
theorem slow_overshoot [Nonempty V] {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∑ i ∈ range k, ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => t < #st.1) ≤
      2 * k * slowA₀ * ((∑ z, phiO G n d j Cj m t z) / n) +
        8 * cO C₀ b₀ * gamJ n d j * s / t := by
  have hn := H.n_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ := H.gam_pos
  have hcO : 0 ≤ cO C₀ b₀ := by
    unfold cO; have := H.b₀_pos
    have : 0 ≤ C₀ := le_trans zero_le_one (H.pair.facts H.n_pos H.d_pos).2.1
    positivity
  have hφ0 : ∀ z, 0 ≤ phiO G n d j Cj m t z := fun z => FDist.prob_nonneg _ _
  -- each time
  have hstep : ∀ i, ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
      (fun st => t < #st.1) ≤
      4 * ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i) (actE s)
        (fun U => if z ∈ U then 1 else 0) +
      4 * cO C₀ b₀ * gamJ n d j / t * (slowProc G n d j Cj m R s i).exp
        (fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 0) := by
    intro i
    rw [FDist.prob_bind]
    have e : 4 * ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i) (actE s)
        (fun U => if z ∈ U then 1 else 0) =
        (slowProc G n d j Cj m R s i).exp (fun st => if actE s st.1 then
          4 / #st.1 * ∑ z ∈ st.1, phiO G n d j Cj m t z else 0) := by
      simp only [wexp]
      rw [mul_sum]
      simp_rw [← FDist.exp_mul_left]
      rw [← FDist.exp_sum]
      refine FDist.exp_congr _ fun st _ => ?_
      by_cases hE : actE s st.1
      · simp only [ite_eq_left hE]
        rw [show ∑ z ∈ st.1, phiO G n d j Cj m t z =
          ∑ z, (if z ∈ st.1 then phiO G n d j Cj m t z else 0) by rw [sum_ite_mem, univ_inter],
          mul_sum]
        refine sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ st.1
        · simp only [ite_eq_left hz]; ring
        · simp only [ite_eq_right hz]; ring
      · simp [ite_eq_right hE]
    rw [e, ← FDist.exp_mul_left, ← FDist.exp_add]
    refine FDist.exp_mono _ fun st hst => ?_
    obtain ⟨hne, -⟩ := slowProc_supp H i st hst
    by_cases hs : (#st.1 : ℝ) < s
    · have h1 := slow_overshoot_step H ht hne hs
      unfold slowK at h1
      rw [ite_eq_left hs] at h1
      unfold slowFin
      rw [ite_eq_left hs, ite_eq_left (show actE s st.1 from ⟨hne, hs⟩), ite_eq_left hs]
      exact h1.trans (le_of_eq (by ring))
    · unfold slowFin
      rw [ite_eq_right hs, FDist.prob_pure, ite_eq_right (by simp; linarith),
        ite_eq_right (show ¬ actE s st.1 from fun h => hs h.2), ite_eq_right hs]
      simp
  -- sum over time
  have hsum := sum_le_sum fun i (_ : i ∈ range k) => hstep i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  refine hsum.trans ?_
  have hpot := slow_potential H k
  have ha : ∀ i, ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i) (actE s)
      (fun U => if z ∈ U then 1 else 0) ≤ slowA₀ / 2 * ((∑ z, phiO G n d j Cj m t z) / n) := by
    intro i
    have : ∀ z, wexp (slowProc G n d j Cj m R s i) (actE s) (fun U => if z ∈ U then 1 else 0) ≤
        slowA₀ / 2 / n := by
      intro z
      have h1 := slow_aV H i z
      rw [aV] at h1
      rw [le_div_iff₀ hnR]; linarith
    calc ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i) (actE s)
          (fun U => if z ∈ U then 1 else 0) ≤ ∑ z, phiO G n d j Cj m t z * (slowA₀ / 2 / n) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (this z) (hφ0 z)
      _ = slowA₀ / 2 * ((∑ z, phiO G n d j Cj m t z) / n) := by rw [← sum_mul]; ring
  have h1 : ∑ i ∈ range k, ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i)
      (actE s) (fun U => if z ∈ U then 1 else 0) ≤
      k * (slowA₀ / 2 * ((∑ z, phiO G n d j Cj m t z) / n)) := by
    refine (sum_le_sum fun i _ => ha i).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hc : 0 ≤ 4 * cO C₀ b₀ * gamJ n d j / t := by positivity
  calc 4 * ∑ i ∈ range k, ∑ z, phiO G n d j Cj m t z * wexp (slowProc G n d j Cj m R s i)
        (actE s) (fun U => if z ∈ U then 1 else 0) +
        4 * cO C₀ b₀ * gamJ n d j / t * ∑ i ∈ range k, (slowProc G n d j Cj m R s i).exp
          (fun st => if (#st.1 : ℝ) < s then (#st.1 : ℝ) else 0) ≤
        4 * (k * (slowA₀ / 2 * ((∑ z, phiO G n d j Cj m t z) / n))) +
          4 * cO C₀ b₀ * gamJ n d j / t * (2 * s) := by gcongr
    _ = 2 * k * slowA₀ * ((∑ z, phiO G n d j Cj m t z) / n) +
          8 * cO C₀ b₀ * gamJ n d j * s / t := by ring

end WLUpper
