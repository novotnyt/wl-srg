import SRGLogUpperBound.Trials.Counts

/-! # Growth from a singleton with ordinary colour refinement

The first phase can be fixed once. Thirteen further trials suffice for the
point and pair estimates when the growth ratio is small.
-/

open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ} {R : ℝ}

noncomputable def singleC := 3 * (sgH : ℝ) + cost (1 + 100 * sgH) sgQ

theorem single_one [Nonempty V] (H : SparseRange G n d ℓ μ m)
    (hP : SparsePair G n d ℓ μ m R 8) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁m : c₁ ≤ sgC1)
    (hκ : (d : ℝ)^2 / n ≤ c₁ * m) (hm : 81 * KP 8 ≤ (m : ℝ)) (hm2 : 64 * sgF * KN 8 ≤ (m : ℝ))
    {w : ℝ} (hw : w = (m : ℝ)^((1 : ℝ)/100)) (hw100 : w ^ 100 = (m : ℝ))
    (hκw : w ≤ (d : ℝ)^2 / n)
    (hsmall : 1024 * sgQ * (8 * sgF * c₁) ≤ 1) : Bound G n singleC := by
  have h := H.srg
  obtain ⟨hm1, -, hRd, -, hdn', -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hRm := hP.R_le
  have hκ0 := hP.kappa_lo
  have hf := sgF_ge
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.rpow_nonneg (by linarith) _
  have hfκ : 1 < sgF * ((d : ℝ) ^ 2 / n) := by nlinarith
  obtain ⟨N, hNR, hNx, hNlt⟩ := sg_scaleN hfκ hR1
  -- `N ≤ 100`
  have hN100 : N ≤ 100 := by
    by_contra hlt
    have h1 := hNlt 100 (by omega)
    have a1 : w ^ 100 ≤ ((d : ℝ) ^ 2 / n) ^ 100 := pow_le_pow_left₀ hw0 hκw 100
    have a2 : (sgF * ((d : ℝ) ^ 2 / n)) ^ 100 = sgF ^ 100 * ((d : ℝ) ^ 2 / n) ^ 100 := mul_pow _ _ _
    have a3 : (8 : ℝ) ≤ sgF ^ 100 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    have a4 : 8 * ((d : ℝ) ^ 2 / n) ^ 100 ≤ sgF ^ 100 * ((d : ℝ) ^ 2 / n) ^ 100 :=
      mul_le_mul_of_nonneg_right a3 (by positivity)
    rw [hw100] at a1
    linarith
  obtain ⟨hdsc, hsurv⟩ := sg_phase1 h hP hn hd hdn hc₁ hc₁m hκ hm hm2 hNx
  have hc8 : 8 * sgF * c₁ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hc₁m (by linarith)) sgC1_mul
  have hinv := sg_chain_inv (G := G) (n := n) (d := d) (hmax := sgH) (mm := m)
    (sc := fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) 1
    (singD_inv (G := G) (by linarith) _) N
  -- pair bounds
  have hpair : ∀ x y, x ≠ y → pairCount G (sgChain G n d sgH (m : ℝ)
      (fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) N) x y ≤
        (2 * sgGs sgR (sgCw 8) N) * ((d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ N / n) ^ 2 := by
    intro x y hxy
    refine (sg_pairs_unif h hP hn hd hdn m sgF_pos hfκ.le N x y hxy).trans ?_
    have hA := adjI_nonneg (G := G) x y
    have hA1 : adjI G x y ≤ 1 := by unfold adjI; split_ifs <;> norm_num
    have hX : 0 < (sgF * ((d : ℝ) ^ 2 / n)) ^ N := by positivity
    have h1 : R * adjI G x y / (sgF * ((d : ℝ) ^ 2 / n)) ^ N ≤ 1 := by
      rw [div_le_one hX]; nlinarith
    have hG0 := sgGs_nonneg (r := sgR) (Cw := sgCw 8) sgR_pos.le (by linarith [sgCw_ge 8]) N
    have e : ((sgH : ℝ) / sgF) = sgR := rfl
    rw [e]
    have hσ : 0 ≤ ((d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ N / n) ^ 2 := sq_nonneg _
    calc sgGs sgR (sgCw 8) N * ((d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ N / n) ^ 2 *
          (1 + R * adjI G x y / (sgF * ((d : ℝ) ^ 2 / n)) ^ N) ≤
        sgGs sgR (sgCw 8) N * ((d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ N / n) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hG0 hσ)
      _ = _ := by ring

  have hsz := mul_le_mul_of_nonneg_left (hdsc N le_rfl) (show 0 ≤ 1024 * sgQ by
    have := sgQ_ge; positivity)
  have hc : (#(∅ : Finset V) : ℝ) ≤ 0 * (Real.logb 2 n + 1) := by simp
  refine Bound.mono (of_counts H (by positivity) (by positivity) sgQ_ge (sgQ_ge1 hN100) hc
    (vis_chain vis_singD n d sgH m _ N) (fun st hst => (hinv st hst).1)
    hsurv (hsz.trans hsmall) hpair) ?_
  unfold singleC
  exact add_le_add (by positivity) (cost_mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN100) _) (by linarith [sgQ_ge]) le_rfl)

set_option maxHeartbeats 1000000 in
theorem single_two [Nonempty V] (H : SparseRange G n d ℓ μ m)
    (hP : SparsePair G n d ℓ μ m R 8) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁m : c₁ ≤ sgC1)
    (hκ : (d : ℝ)^2 / n ≤ c₁ * m) (hm : 81 * KP 8 ≤ (m : ℝ)) (hm2 : 64 * sgF * KN 8 ≤ (m : ℝ))
    {w : ℝ} (hw100 : w ^ 100 = (m : ℝ)) (hw1 : 1 ≤ w)
    (hκw : (d : ℝ)^2 / n < w) (hwbig : 8 * sgF ^ 14 / c₁ ≤ w) (hnw : (n : ℝ) ≤ w ^ 1000)
    (hsmall : 1024 * sgQ * (8 * sgF * c₁) ≤ 1) : Bound G n singleC := by
  have h := H.srg
  obtain ⟨hm1, -, hRd, -, hdn', -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by linarith
  have hR1 := hP.R_ge
  have hκ0 := hP.kappa_lo
  have hf := sgF_ge
  have hf0 := sgF_pos
  have hfκ : 1 < sgF * ((d : ℝ) ^ 2 / n) := by nlinarith
  have hX8 : 8 ≤ sgF * ((d : ℝ) ^ 2 / n) := by nlinarith
  obtain ⟨N, hNR, hNx, hNlt⟩ := sg_scaleN hfκ hR1
  obtain ⟨hdsc, hsurv⟩ := sg_phase1 h hP hn hd hdn hc₁.le hc₁m hκ hm hm2 hNx
  have hc8 : 8 * sgF * c₁ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hc₁m (by linarith)) sgC1_mul
  have hc1 : c₁ ≤ 1 := hc₁m.trans sgC1_le_one
  -- numbers for the second phase
  have hw0 : 0 < w := by linarith
  have h8w : 8 * sgF ^ 14 ≤ w := by
    refine le_trans ?_ hwbig
    rw [le_div_iff₀ hc₁]
    have : (0 : ℝ) ≤ 8 * sgF ^ 14 := by positivity
    nlinarith
  have hw86 : w ≤ w ^ 86 := le_self_pow₀ hw1 (by norm_num)
  have hw36 : w ≤ w ^ 36 := le_self_pow₀ hw1 (by norm_num)
  have hsig : ∀ j ≤ 13, (d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j) / n ≤
      8 * sgF ^ 14 / w ^ 86 := fun j hj =>
    sg_sig2 hnR hdR hm0 hf0 (by positivity) hκw hw100 hw1 hRd (by linarith) hfκ.le hNx hj
  have hsig1 : 8 * sgF ^ 14 / w ^ 86 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  -- a surviving state
  obtain ⟨st, hst, hge⟩ := FDist.exists_supp_ge (sgChain G n d sgH (m : ℝ)
    (fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) N)
    (fun st => if st.1.Nonempty then (1 : ℝ) else 0)
  have hne : st.1.Nonempty := by
    by_contra hc
    rw [ite_eq_right hc, ← FDist.prob_eq_exp] at hge
    have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    linarith
  have hinv1 := sg_chain_inv (G := G) (n := n) (d := d) (hmax := sgH) (mm := m)
    (sc := fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) 1
    (singD_inv (G := G) (by linarith) _) N st hst
  have hgood : sgGood G ((sgF * ((d : ℝ) ^ 2 / n)) ^ N) m st.1 := by
    rcases hinv1.1 with h0 | hg
    · exact absurd (h0 ▸ hne) Finset.not_nonempty_empty
    · exact hg
  -- the second phase
  have hD0 : sgStart (fun _ : V => st.1) (fun _ : V => st.2) = FDist.pure (st.1, st.2) :=
    FDist.map_const (st.1, st.2)
  have h0' : (sgStart (fun _ : V => st.1) (fun _ : V => st.2)).AllSupp
      (sgInv G sgH m (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j)) #st.2 0) := by
    rw [hD0]
    refine FDist.allSupp_pure ⟨Or.inr ?_, hinv1.2.1, by simp⟩
    simp only [add_zero]
    exact hgood
  have hinv2 := sg_chain_inv (G := G) (n := n) (d := d) (hmax := sgH) (mm := m)
    (sc := fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j)) _ _ h0'
  have hNd : 8 * sgF * KN 8 * d ≤ n := by
    have a1 : (d : ℝ) ≤ 8 * n / m := by
      rw [div_le_div_iff₀ hnR hm0] at hdn'
      rw [le_div_iff₀ hm0]; linarith
    have hKN : 0 < KN 8 := by rw [KN8_eq]; norm_num
    calc 8 * sgF * KN 8 * d ≤ 8 * sgF * KN 8 * (8 * n / m) :=
          mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = 64 * sgF * KN 8 * n / m := by ring
      _ ≤ n := by
          rw [div_le_iff₀ hm0]
          nlinarith [mul_le_mul_of_nonneg_right hm2 hnR.le]
  have hsurv2 := sg_survive h hP hn hd hdn (hmax := sgH)
    (sc := fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j)) hf hc₁.le hNd sgH_ge hκ
    (sg_fail_ok hc₁.le hc₁m hm) _ _ h0' 13 (fun i _ => by ring) (fun i _ => one_le_pow₀ hfκ.le)
    (fun i hi => (hsig i hi).trans hsig1)
  have hp1 : (sgStart (fun _ : V => st.1) (fun _ : V => st.2)).prob
      (fun st => st.1.Nonempty) = 1 := by
    rw [hD0, FDist.prob_pure, ite_eq_left hne]
  rw [hp1, mul_one] at hsurv2
  -- point bounds after twelve and thirteen steps
  have hnm : (n : ℝ) * (1 / m) ^ 12 ≤ 1 := sg_m12 hm0 hw1 hw100 hnw
  have hpt : ∀ j, 12 ≤ j → ∀ z, incl (sgChain G n d sgH (m : ℝ)
      (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j))
      (sgStart (fun _ : V => st.1) (fun _ : V => st.2)) j) z ≤
        8 * sgR ^ j * (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j) / n := by
    intro j hj z
    rw [hD0]
    refine (sg_pt_smooth h hP hn hd hdn (hmax := sgH) (W := st.2) hgood.2.1 hnm hj z).trans
      (le_of_eq ?_)
    unfold sgR
    rw [pow_add, div_pow, mul_pow, mul_pow]
    field_simp
    ring
  -- pair bounds of `N(U_13)`
  have hpair : ∀ x y, x ≠ y → pairCount G (sgChain G n d sgH (m : ℝ)
      (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j))
      (sgStart (fun _ : V => st.1) (fun _ : V => st.2)) 13) x y ≤
        sgQ2 * ((d : ℝ) * (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 13) / n) ^ 2 := by
    intro x y hxy
    have hUsz : (sgChain G n d sgH m (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j))
        (sgStart (fun _ : V => st.1) (fun _ : V => st.2)) 12).AllSupp
          fun st => (#st.1 : ℝ) ≤ 4 * (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 12) := by
      intro st' hst'
      rcases (hinv2 12 st' hst').1 with h0 | hg
      · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
      · exact hg.2.1
    have hXR : R ≤ (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 12) :=
      hNR.trans (pow_le_pow_right₀ hfκ.le (by omega))
    have h1 := pair_counts h hP hn hd
      (sgChain G n d sgH m (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j))
        (sgStart (fun _ : V => st.1) (fun _ : V => st.2)) 12)
      (sgChain G n d sgH m (fun j => (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + j))
        (sgStart (fun _ : V => st.1) (fun _ : V => st.2)) 13)
      (s := (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 12)) (πU := 8 * sgR ^ 12)
      (t := (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 13)) (πV := 8 * sgR ^ 13)
      (c := 2 * ((sgH : ℝ) * ((d : ℝ) / n)) ^ 2) (by positivity) (by positivity)
      (by have := sgR_pos; positivity) hUsz (hpt 12 le_rfl) (hpt 13 (by norm_num))
      (fun z w hzw => by
        rw [sgChain_succ]
        exact sg_incl2 h hP m _ _ hzw) hxy
    refine h1.trans ?_
    have h2 := sg_pairs_num (n := (n : ℝ)) (d := (d : ℝ)) (R := R) (hm := (sgH : ℝ))
      (f := sgF) (κ := (d : ℝ) ^ 2 / n) (s' := (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 12))
      (t := (sgF * ((d : ℝ) ^ 2 / n)) ^ (N + 13)) (πU := 8 * sgR ^ 12) (πV := 8 * sgR ^ 13)
      (K₃ := 3 + 12 * 8 + 4 * 8 ^ 2) (K₄ := 3 + 4 * 8 ^ 2) hnR hdR rfl hf0 hR1 hXR
      (by ring) (hXR.trans (pow_le_pow_right₀ hfκ.le (by omega)))
      (by have := sgR_pos; positivity) (by have := sgR_pos; positivity) (by norm_num)
      (by norm_num)
    refine h2.trans (le_of_eq ?_)
    unfold sgQ2 sgK3 sgK4 sgR
    ring
  -- the size of `S₀`
  have hNlog := sg_N_log hX8 hn (R_le_8n hP hn hd) hNlt
  have hS₀ : (#st.2 : ℝ) ≤ 3 * sgH * (Real.log n + 1) := by
    have a1 : (#st.2 : ℝ) ≤ 1 + N * sgH := by exact_mod_cast hinv1.2.2
    have a2 : (1 : ℝ) ≤ sgH := by exact_mod_cast sgH_pos
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have a3 : (N : ℝ) * sgH ≤ (2 + 2 * Real.log n) * sgH :=
      mul_le_mul_of_nonneg_right hNlog (by linarith)
    have a4 : 0 ≤ (sgH : ℝ) * Real.log n := mul_nonneg (by linarith) hlog0
    linarith only [a1, a2, a3, a4]
  have hc : (#st.2 : ℝ) ≤ 3 * sgH * (Real.logb 2 n + 1) := by
    refine hS₀.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    nlinarith [Real.log_natCast_nonneg n, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hv : Visible G st.2 0 (sgStart (fun _ : V => st.1) (fun _ => st.2)) := by
    rw [hD0]
    apply FDist.allSupp_pure
    have hst' := vis_chain (G := G) vis_singD n d sgH (m : ℝ)
      (fun i => (sgF * ((d : ℝ) ^ 2 / n)) ^ i) N st hst
    simpa using hst'.1
  have hQ := sgQ_ge
  have ht : 8 * sgF ^ 14 / w ^ 86 ≤ 8 * sgF * c₁ := by
    have h1 : 8 * sgF ^ 14 / w ^ 86 ≤ c₁ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hc₁] at hwbig
      nlinarith [mul_le_mul_of_nonneg_right hw86 hc₁.le]
    nlinarith
  have hsz := (mul_le_mul_of_nonneg_left ((hsig 13 le_rfl).trans ht)
    (show 0 ≤ 1024 * sgQ by positivity)).trans hsmall
  refine Bound.mono (of_counts H (by positivity) (by positivity) sgQ_ge sgQ_ge2 hc
    (vis_chain hv n d sgH m _ 13) (fun a ha => (hinv2 13 a ha).1)
    hsurv2 hsz hpair) ?_
  exact add_le_add le_rfl (cost_mono (by omega) (by linarith) le_rfl)

theorem singleton {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁m : c₁ ≤ sgC1)
    (hsmall : 1024 * sgQ * (8 * sgF * c₁) ≤ 1) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ m : ℕ), SparseRange G n d ℓ μ m → SparsePair G n d ℓ μ m (edgeExcess d μ m) 8 →
      (m : ℝ)^((1:ℝ)/12) < edgeExcess d μ m → (d : ℝ)^2 / n ≤ c₁ * m →
      N ≤ n → Bound G n singleC := by
  have hKP := KP8_pos
  have hf := sgF_pos
  have hKN : KN 8 = 36 := KN8_eq
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = 8 * sgF ^ 14 / c₁ + 81 * KP 8 + 64 * sgF * KN 8 + 1 :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ 8 * sgF ^ 14 / c₁ := by positivity
  have hS1 : (1 : ℝ) ≤ S := by rw [hSdef, hKN]; nlinarith
  have hSa : 8 * sgF ^ 14 / c₁ ≤ S := by rw [hSdef, hKN]; nlinarith
  have hSb : 81 * KP 8 ≤ S := by rw [hSdef, hKN]; nlinarith
  have hSc : 64 * sgF * KN 8 ≤ S := by rw [hSdef, hKN]; nlinarith
  refine ⟨⌈S ^ 1000⌉₊, fun V _ _ G _ n d ℓ μ m HR hP hRm hκ hN => ?_⟩
  have hsrg := HR.srg
  obtain ⟨hm2, -, -, -, hn0, hd20, -⟩ := HR.basic
  have hnN : 0 < n := by exact_mod_cast hn0
  have hdN : 0 < d := by
    have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  have hdn : d ≤ n := by have := HR.half; omega
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hsrg.card]; exact hnN)
  have hn : S ^ 1000 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  obtain ⟨hSw, hw100, -, hnw⟩ := s_facts hS1 hP.m_ge hn hRm
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (m : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  rw [← hw] at hSw hw100 hnw
  have hw1 : 1 ≤ w := hS1.trans hSw
  have hwm : w ≤ m := by rw [← hw100]; exact le_self_pow₀ hw1 (by norm_num)
  have hm : 81 * KP 8 ≤ (m : ℝ) := hSb.trans (hSw.trans hwm)
  have hm' : 64 * sgF * KN 8 ≤ (m : ℝ) := hSc.trans (hSw.trans hwm)

  rcases lt_or_ge ((d : ℝ)^2 / n) w with hκw | hκw
  · exact single_two HR hP hnN hdN hdn hc₁ hc₁m hκ hm hm' hw100 hw1 hκw (hSa.trans hSw)
      hnw hsmall
  · exact single_one HR hP hnN hdN hdn hc₁.le hc₁m hκ hm hm' hw hw100 hκw hsmall

theorem below :
    ∃ (ε C : ℝ) (N : ℕ), 0 < ε ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ m : ℕ),
      SparseRange G n d ℓ μ m → SparsePair G n d ℓ μ m (edgeExcess d μ m) 8 →
      (m : ℝ)^((1:ℝ)/12) < edgeExcess d μ m → (d : ℝ) * μ / n < ε →
      N ≤ n → Bound G n C := by
  have hf := sgF_pos
  have hq := sgQ_ge
  let c := min sgC1 (1 / (1024 * sgQ * (8 * sgF)))
  have hc : 0 < c := lt_min sgC1_pos (by positivity)
  have hs : 1024 * sgQ * (8 * sgF * c) ≤ 1 := by
    rw [← mul_assoc, mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨N, hN⟩ := singleton hc (min_le_left _ _) hs
  refine ⟨1 / (256 * bcn c), max singleC (cost 2 (bcn c)), N, by unfold bcn; positivity,
    fun V _ _ G _ n d ℓ μ m H hP hR he hn => ?_⟩
  rcases le_total ((d : ℝ)^2 / n) (c * m) with hκ | hκ
  · exact (hN V G n d ℓ μ m H hP hR hκ hn).mono (le_max_left _ _)
  · exact (common H hP hc hκ he).mono (le_max_right _ _)

end WLUpper.Trial
