/-
# The small/large alternative of Lemma 10.5 (Section 10.5)

`slBranch_fin`: a small sample `U_L` (level `u_L ∈ [s_L, t_L]`) and a large sample `U_H` (level
`u_H ∈ [s_H, U_H]`) with common bounds `P ≤ PB`, pair ratios `≤ QB` and at most `b_B` defining
vertices give, through `sample_points`, `small_points` (the common set `Ω`) and `slFinal`, the
admissible distribution. The numeric conditions are stated for the deterministic bounds
(`SΩ`, `SP`, `S1`–`S19` without `S8`, see `sl_num`). `slBranch` obtains the two samples from
the slow processes with thresholds `s_H` and `s_L` (`slow_pigeonhole`, `slow_pigeonhole_small`)
and applies `slBranch_fin`.
-/
import SRGLogUpperBound.Sparse.SLNum
import SRGLogUpperBound.Sparse.CommonOmega
import SRGLogUpperBound.Sparse.OneBranch

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- Monotonicity of the factor conditions. -/
theorem FactorOK.mono' {D : FDist (St V)} {u : ℝ} {Ω Ω' : Finset V} {c c' P P' Q Q' : ℝ}
    {b b' : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hΩ : Ω' ⊆ Ω) (_hc' : 0 ≤ c') (hcc : c' ≤ c)
    (hPP : P ≤ P') (hQQ : Q ≤ Q') (hbb : b ≤ b') : FactorOK G n d D u Ω' c' P' Q' b' := by
  have hu := hF.u_pos
  have hτ : 0 ≤ (d : ℝ) * u / n := by positivity
  exact
    { u_pos := hu
      lt := hF.lt
      vis := fun st hst => ⟨(hF.vis st hst).1, (hF.vis st hst).2.trans hbb⟩
      inclU := fun z => (hF.inclU z).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPP hu.le) (Nat.cast_nonneg _))
      lo := fun x hx => (mul_le_mul_of_nonneg_right hcc hτ).trans (hF.lo x (hΩ hx))
      hi := fun x => (hF.hi x).trans (mul_le_mul_of_nonneg_right hPP hτ)
      edge := fun x y hxy => (hF.edge x y hxy).trans (mul_le_mul_of_nonneg_right hQQ (sq_nonneg _)) }

section Branch

variable [Nonempty V]

set_option maxHeartbeats 8000000 in
/-- The small/large alternative from the two samples. -/
theorem slBranch_fin (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hn2 : 2 ≤ n) {Cj : ℝ} (DL DH : FDist (St V)) {uL uH PL PH QL QH : ℝ}
    {bL bH : ℕ} (hSL : SampleOK G n d m DL uL PL QL Cj bL)
    (hSH : SampleOK G n d m DH uH PH QH Cj bH) (hCj : 0 ≤ Cj)
    {pl ph κl κh sH UH sL tL δ PB QB f₀ CR : ℝ} {bB J : ℕ}
    (hpl : 0 < pl) (hplo : pl ≤ (d : ℝ) / n) (hphi : (d : ℝ) / n ≤ ph)
    (hκl : 0 < κl) (hκlo : κl ≤ (d : ℝ) ^ 2 / n) (hκhi : (d : ℝ) ^ 2 / n ≤ κh)
    (hsH : 0 < sH) (huH1 : sH ≤ uH) (huH2 : uH ≤ UH) (hsL : 0 < sL) (huL1 : sL ≤ uL)
    (huL2 : uL ≤ tL) (hδ : 0 < δ) (hm4 : 4 ≤ m)
    (hPL : PL ≤ PB) (hPH : PH ≤ PB) (hPL0 : 0 ≤ PL) (hPH0 : 0 ≤ PH) (hP1 : 1 ≤ PB)
    (hQL : QL ≤ QB) (hQH : QH ≤ QB) (hQ1 : 1 ≤ QB) (hbL : bL ≤ bB) (hbH : bH ≤ bB)
    {cq c : ℝ} (hcq : cq = cN C₀ Cj) (hc : c = finA (cq ^ 2 / 40) C₀)
    (hJ1 : 1 ≤ J) (hJ : 162 < cseq c 3 ^ 3 * 2 ^ J) (hf₀ : 324 ≤ f₀) (hCR : 0 ≤ CR)
    {Zl Zh Wl Wh X A1 A2 A3 A4 : ℝ}
    (hZl : Zl = κl * pl ^ 2 * sH ^ 2) (hZh : Zh = κh * ph ^ 2 * UH ^ 2)
    (hWl : Wl = κl * pl ^ 2 * sH ^ 3) (hWh : Wh = κh * ph ^ 2 * UH ^ 3)
    (hX : X = 81 ^ 2 * Zh ^ 3)
    (hA1 : A1 = cseq c 3 ^ 2 * pl * κl * sL ^ 3 * (δ / X) / (UH * (20 + 2 * C₀)))
    (hA2 : A2 = R * UH * ph * X / (m * sL * δ))
    (hA3 : A3 = cseq c 3 ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / X) / (UH * (20 + 2 * C₀)))
    (hA4 : A4 = UH * X / (sL * δ))
    (SΩ : 48 * tL * R * ph + 32 * PB / m ^ 2 ≤ cq ^ 2 / 40) (SP : 8 * J * PB ^ 3 / cseq c 3 ^ 6 ≤ m ^ 2)
    (S1 : ph * UH ≤ 1) (S2 : tL < sH)
    (S3 : PB ^ 2 * (1 / (cseq c 3 ^ 2 * (κl * pl * sH ^ 2)) +
      2 * (R * ((QB / cseq c 3) ^ 2 * ph))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (S4 : 4 / (cseq c 3 ^ 3 * Wl) + 8 * (R * ((QB / cseq c 3) ^ 3 * ph)) +
      162 * R * ph * (QB / cseq c 3) ^ 3 * Wh / m ≤ 1 / 2)
    (S5 : 2 ≤ cseq c 3 ^ 3 * Wl) (S6 : 81 * ph * Wh ≤ 1) (S7 : 2 * R ≤ CR * (cseq c 3 ^ 3 * Wl))
    (S9 : 4 * δ < cseq c 3 ^ 6 * Zl ^ 3) (S10 : X ≤ m * δ)
    (S11 : 1 < f₀ * (κl * pl ^ 3 * sH ^ 4)) (S12 : Real.exp 1 * f₀ * (κh * ph ^ 3 * tL ^ 4) < 1)
    (S13 : PB ^ 2 * (1 / A1 + 2 * ((QB / cseq c 3) ^ 2 * (nuK C₀ * (R * ph + A2)))) ≤
      (cseq c 3 ^ 2 / 12) ^ 2)
    (S14 : 4 * (Real.exp 1 * f₀) * (ph * UH) ≤ cseq c 3 ^ 4 * (1 / (20 + 2 * C₀)))
    (S15 : PB ^ 2 * (1 / (A3 / 2) + 8 * ((QB / cseq c 3) ^ 3 * (nuK C₀ * (R * ph + A2)))) ≤
      ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    (S16 : 2 * PB * (2 * ((2 * PB / cseq c 3 ^ 2) ^ 3 *
      ((4 / (m ^ 2 * (cq ^ 2 / 40) ^ 2) + 4 / (m ^ 2 * slc C₀ ^ 2)) * (20 + 2 * C₀) * A4))) /
        keepC (cseq c 3 / 2) ^ 2 ≤ 1 / 2)
    (S17 : kAdj c PB QB (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) * (QB / cseq c 3) ^ 3 *
      (nuK C₀ * (1 + Real.exp 1 * f₀ * (κh * ph ^ 3 * UH ^ 4) / m)) ≤ 9 * m)
    (S18 : (20 + 2 * C₀) * slH C₀ CR c PB QB J ^ 2 * X ≤ δ * m ^ ((1 : ℝ) / 4))
    (S19 : (20 + 2 * C₀) * slH C₀ CR c PB QB J ^ 2 * ph ^ 2 ≤ δ)
    (hK : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ * Real.log n ≤ m) :
    ∃ Dd : Distr V, AdmDistr G n d δ
      (prodC 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀) (1 / 4) m R Dd ∧
      ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (Real.log (X / δ) + Real.log (UH / sL) + 3) *
          (3 * bB + ⌈4 * (Real.exp 1 * f₀) /
            (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * bB) +
          2 * (3 * bB + 1) ∧ Vis G S' T := by
  classical
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  have hR0 : 0 ≤ R := by linarith
  have huH : 0 < uH := lt_of_lt_of_le hsH huH1
  have huL : 0 < uL := lt_of_lt_of_le hsL huL1
  have hC₀0 : (0 : ℝ) ≤ C₀ := by linarith
  have hK₀ : (0 : ℝ) < 20 + 2 * C₀ := by linarith
  -- the constants
  have hcq0 : 0 < cq := by rw [hcq]; exact cN_pos hC₀0 hCj
  have hcq1 : cq ≤ 1 := by rw [hcq]; exact cN_le_one hC₀0 hCj
  set c₁ : ℝ := cq ^ 2 / 40 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 := by
    have : cq ^ 2 ≤ 1 := pow_le_one₀ hcq0.le hcq1
    rw [hc₁]; linarith
  have hc0 : 0 < c := by rw [hc]; exact finA_pos hc₁0 hC₀0
  have hcc₁ : c ≤ c₁ := by rw [hc]; exact finA_le hc₁0.le hc₁1 hC₀0
  have hc1 : c ≤ 1 := hcc₁.trans hc₁1
  have hccq : c ≤ cq / 2 := by
    have : cq ^ 2 ≤ cq := by nlinarith
    rw [hc₁] at hcc₁; linarith
  have hchalf : c ≤ 1 / 2 := by linarith
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc0 3
  -- the large sample
  have S1' := S1
  have hτH1 : d * uH / n ≤ 1 := by
    calc (d : ℝ) * uH / n = (d : ℝ) / n * uH := by ring
      _ ≤ ph * UH := mul_le_mul hphi huH2 huH.le ((hpl.trans_le hplo).le.trans hphi)
      _ ≤ 1 := S1
  have hτL1 : d * uL / n ≤ 1 := by
    refine le_trans ?_ hτH1
    have : uL ≤ uH := huL2.trans ((lt_of_lt_of_le S2 huH1).le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hdR.le) hnR.le
  have hPm : ∀ P', P' ≤ PB → 2 * P' ≤ m ^ 2 := by
    intro P' hP'
    have hk1 : k ≤ 1 := (cseq_le hc0 hc1 3).trans hc1
    have h6 : k ^ 6 ≤ 1 := pow_le_one₀ hk0.le hk1
    have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have h3 : PB ≤ PB ^ 3 := by nlinarith
    have : 8 * J * PB ^ 3 / k ^ 6 ≥ 8 * PB := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      have : 8 * PB * k ^ 6 ≤ 8 * PB := by nlinarith
      nlinarith
    linarith
  have hsuppH : DH.AllSupp fun st => uH ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * uH ∧
      (eST G st.1 st.1 : ℝ) ≤ Cj * m * #st.1 := fun st hst =>
    ⟨(hSH.supp st hst).1, (hSH.supp st hst).2.1, (hSH.supp st hst).2.2.1⟩
  obtain ⟨-, spH2, Ω₁, hΩ₁1, hΩ₁2⟩ := sample_points h hP hn hd DH huH hCj hτH1 hPH0
    (hPm PH hPH) hsuppH hSH.incl
  rw [← hcq] at hΩ₁1 hΩ₁2
  -- the small sample covers
  have hbad := small_points h hP hn hd DL huL hPL0
    (fun st hst => ⟨(hSL.supp st hst).1, (hSL.supp st hst).2.1⟩) hSL.incl
  set Bad := univ.filter fun x => incl (DL.map (nbhdPair G)) x < d * uL / n / 2 with hBad
  set Ω := Ω₁ \ Bad with hΩ
  have hΩsz : c₁ * n ≤ #Ω := by
    have h1 : (#Ω₁ : ℝ) - #Bad ≤ #Ω := by
      have : #Ω₁ ≤ #Ω + #Bad := by
        rw [hΩ]
        calc #Ω₁ ≤ #(Ω₁ \ Bad ∪ Bad) := card_le_card (by
              intro x hx; by_cases hb : x ∈ Bad
              · exact mem_union_right _ hb
              · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hb⟩))
          _ ≤ #(Ω₁ \ Bad) + #Bad := card_union_le _ _
      have : (#Ω₁ : ℝ) ≤ #Ω + #Bad := by exact_mod_cast this
      linarith
    have h2 : (#Bad : ℝ) ≤ (cq ^ 2 / 40) * n := by
      refine hbad.trans ?_
      have hp0 : 0 ≤ (d : ℝ) / n := by positivity
      have e1 : 48 * uL * R * ((d : ℝ) / n) * n + 32 * PL * n / m ^ 2 =
          (48 * uL * R * ((d : ℝ) / n) + 32 * PL / m ^ 2) * n := by ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ SΩ) hnR.le
      refine add_le_add ?_ (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huL2 (by norm_num))
        hR0) hphi hp0 (mul_nonneg (mul_nonneg (by norm_num) (huL.le.trans huL2)) hR0)
    rw [hc₁]
    have : cq ^ 2 / 20 * n - cq ^ 2 / 40 * n = cq ^ 2 / 40 * n := by ring
    linarith
  -- the factors
  have hFH : FactorOK G n d DH uH Ω c PB QB bB := by
    refine (hSH.factorOK h hP hn hd huH hCj hτH1 hPH0 (hPm PH hPH)
      (Ω := Ω₁) (c := cq / 2) hΩ₁2).mono' sdiff_subset hc0.le hccq hPH hQH hbH
  have hFL : FactorOK G n d DL uL Ω c PB QB bB := by
    refine (hSL.factorOK h hP hn hd huL hCj hτL1 hPL0 (hPm PL hPL)
      (Ω := Ω) (c := 1 / 2) fun x hx => ?_).mono' subset_rfl hc0.le hchalf hPL hQL hbL
    have : x ∉ Bad := (mem_sdiff.1 hx).2
    rw [hBad, mem_filter] at this
    push Not at this
    have := this (mem_univ _)
    linarith
  have hpairH : ∀ x y, x ≠ y → incl2 (DH.map (nbhdPair G)) x y ≤ QB * (d * uH / n) ^ 2 := by
    intro x y hxy
    have := hSH.pair x y hxy
    unfold incl2; rw [FDist.prob_map]
    exact this.trans (mul_le_mul_of_nonneg_right hQH (sq_nonneg _))
  have hExcH : (#(excSet (DH.map (nbhdPair G)) (d * uH / n)) : ℝ) ≤ 2 * PB * n / m ^ 2 :=
    spH2.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  -- the numeric conditions
  set vsLo : ℝ := δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (81 * (d * (d * uH / n) ^ 3)) ^ 2) with hvsLo
  set vsHi : ℝ := δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (k ^ 3 * (d * (d * uH / n) ^ 3) / 2) ^ 2)
    with hvsHi
  have hKA : 0 ≤ kAdj c PB QB (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) := by
    unfold kAdj
    have : 0 ≤ QB / keepC (cseq c 3 / 2) := div_nonneg (by linarith) (by unfold keepC; positivity)
    positivity
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
    n19⟩ := sl_num hn hd (uH := uH) (uL := uL) (δ := δ) (k := k) (m := m) (R := R)
    (K₀ := 20 + 2 * C₀) (K' := nuK C₀) (P := PB) (Q := QB) (f₀ := f₀) (CR := CR)
    (c₁ := c₁) (cs := slc C₀) (kc := keepC (k / 2))
    (KA := kAdj c PB QB (Real.exp 1 * f₀) (1 / (20 + 2 * C₀))) (SH := slH C₀ CR c PB QB J)
    (vsLo := vsLo) (vsHi := vsHi)
    hpl hplo hphi hκl hκlo hκhi hsH huH1 huH2 hsL huL1 huL2 hδ hk0 hm0 hR0 hK₀
    (by unfold nuK; positivity) (by linarith) (by linarith) (by linarith) hCR hKA rfl rfl
    hZl hZh hWl hWh hX hA1 hA2 hA3 hA4 S1 S2 S3 S4 S5 S6 S7 S9 S10 S11 S12 S13 S14 S15 S16 S17
    S18 S19
  obtain ⟨Dd, hDd, hvis⟩ := slFinal h hP hn hd hn2 DL DH (Ω := Ω) (c := c) (c₁ := c₁)
    (P := PB) (Q := QB) (δ := δ) (b := bB) (J := J) hFL hFH hpairH hExcH hc0 hc1
    (by rw [hc]) hcc₁ hc₁0 hc₁1 hΩsz hP1 (le_trans ((cseq_le hc0 hc1 3).trans hc1) hQ1)
    hτH1 n2 hδ hm4 (XY := d * (k * (d * uH / n)) ^ 2)
    (YY := R * ((QB / k) ^ 2 * ((d : ℝ) / n))) (by positivity) (by positivity) le_rfl le_rfl
    n3 n4 hJ1 hJ n5 n6 (CR := CR) hCR n7 SP rfl rfl n8 hf₀ n9 n10 n11 n12 n13 n14 n15 n16 n17
    n18 n19 hK hlog
  refine ⟨Dd, hDd, fun T hT => ?_⟩
  obtain ⟨S', hS', hvS⟩ := hvis T hT
  refine ⟨S', hS'.trans ?_, hvS⟩
  obtain ⟨t1, -⟩ := sl_targets hn hd (uL := uL) (m := m) (R := R) (K₀ := 20 + 2 * C₀) hpl hplo
    hphi hκl hκlo hκhi hsH huH1 huH2 hsL huL1 hδ hk0 hm0 hR0 hK₀ hvsLo hvsHi
  rw [← hZh, ← hX] at t1
  have hX0 : 0 < X := by
    have hph : 0 < ph := lt_of_lt_of_le (by positivity) hphi
    have hκh : 0 < κh := lt_of_lt_of_le hκl (hκlo.trans hκhi)
    have hUH : 0 < UH := lt_of_lt_of_le huH huH2
    rw [hX, hZh]; positivity
  have hvsLo0 : 0 < vsLo := by rw [hvsLo]; positivity
  have h1 : Real.log (n / (d * vsLo)) ≤ Real.log (X / δ) := by
    refine Real.log_le_log (by positivity) ?_
    have e : (n : ℝ) / (d * vsLo) = 1 / (d * vsLo / n) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) hδ, one_mul]
    rw [div_le_iff₀ hX0] at t1; linarith
  have h2 : Real.log ((d * uH / n) / (d * uL / n)) ≤ Real.log (UH / sL) := by
    refine Real.log_le_log (by positivity) ?_
    have e : (d * uH / n) / (d * uL / n) = uH / uL := by field_simp
    rw [e]
    exact div_le_div₀ (huH.le.trans huH2) huH2 hsL huL1
  have hB0 : (0 : ℝ) ≤ 3 * bB + ⌈4 * (Real.exp 1 * f₀) /
      (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * bB := by positivity
  have := mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add h1 h2) 3) hB0
  linarith

theorem slowΛ_ge_one {C₀ b₀ : ℝ} (hb₀ : 0 ≤ b₀) : 1 ≤ slowΛ C₀ b₀ := by
  unfold slowΛ
  have : 0 ≤ 16 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) hb₀
  linarith

theorem slowB_nonneg {R C₀ γ s : ℝ} (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    0 ≤ slowB R C₀ γ s := by
  unfold slowB slowA₀
  have h1 : 0 ≤ 2 + (3 + 12 * C₀ + 4 * C₀ ^ 2) := by
    have : 0 ≤ 4 * C₀ ^ 2 := by positivity
    linarith
  have h2 : 0 ≤ 1 + 2 * R := by linarith
  have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) h1) hγ) hs)
    (by norm_num : (0 : ℝ) ≤ 2 * (8 * 2 ^ 12))
  have := mul_nonneg h2 (by norm_num : (0 : ℝ) ≤ 2 * (8 * 2 ^ 12))
  linarith

open Classical in
/-- The bounds of a slow sample at a stopping time `i < k₀` and a level of probability `≥ α₀`. -/
theorem slow_sample_bounds {b₀ Cj s : ℝ} {j : ℕ} (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s)
    {u α₀ : ℝ} (_hu : 0 < u) (hus : s ≤ u) {i k₀ : ℕ} (hi : i < k₀) (hα₀ : 0 < α₀)
    (hα : α₀ ≤ ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
      fun st => levB u st.1) :
    2 * slowA₀ / ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB u st.1) ≤ 2 * slowA₀ / α₀ ∧
    0 ≤ 2 * slowA₀ / ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
        (fun st => levB u st.1) ∧
    2 * ((i + 2) * slowΛ C₀ b₀ ^ (i + 1) * slowB R C₀ (gamJ n d j) s) /
        (((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
          (fun st => levB u st.1) * u) ≤
      2 * ((k₀ + 1) * slowΛ C₀ b₀ ^ k₀ * slowB R C₀ (gamJ n d j) s) / (α₀ * s) ∧
    (1 + 2 * j * (i + 1) : ℕ) ≤ 1 + 2 * j * k₀ ∧
    u ≤ Cj * (gamJ n d j * s + R) := by
  set α := ((slowProc G n d j Cj m R s i).bind (slowFin G n d j Cj m R s)).prob
    fun st => levB u st.1 with hαdef
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα
  have hs0 : 0 < s := by linarith [H.s_pos]
  have hR := H.pair.R_ge
  have hγ := H.gam_pos
  have hb₀ := H.b₀_pos
  have hΛ := slowΛ_ge_one (C₀ := C₀) hb₀.le
  have hC₀ : (0 : ℝ) ≤ C₀ := by linarith [(H.pair.facts H.n_pos H.d_pos).2.1]
  have hB := slowB_nonneg (R := R) (C₀ := C₀) hC₀ (by linarith) hγ.le hs0.le
  refine ⟨div_le_div_of_nonneg_left (by unfold slowA₀; norm_num) hα₀ hα,
    div_nonneg (by unfold slowA₀; norm_num) hα0.le, ?_, ?_, ?_⟩
  · have hik : (i : ℝ) + 2 ≤ k₀ + 1 := by
      have : i + 1 ≤ k₀ := hi
      have : ((i + 1 : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast this
      push_cast at this; linarith
    have hΛk : slowΛ C₀ b₀ ^ (i + 1) ≤ slowΛ C₀ b₀ ^ k₀ := pow_le_pow_right₀ hΛ hi
    refine div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (by linarith) _)) hB)) ?_ (by positivity) (mul_le_mul hα hus hs0.le hα0.le)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul hik hΛk (by positivity) (by positivity)) hB) (by norm_num)
  · have : i + 1 ≤ k₀ := hi
    have := Nat.mul_le_mul_left (2 * j) this
    omega
  · obtain ⟨st, hst, hlev⟩ := FDist.exists_of_prob_pos _ hα0
    exact hlev.1.trans (slowFin_supp H i st hst).2.2.1

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The small/large alternative.** -/
theorem slBranch (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hn2 : 2 ≤ n) {b₀ Cj sH sL t : ℝ} {j k₀ k₁H k₁L : ℕ}
    (HH : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj sH) (HL : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj sL)
    (hk₀ : 1 ≤ k₀) (hk₁H : 1 ≤ k₁H) (hk₁L : 1 ≤ k₁L)
    (hstopH : sH ≤ (gamJ n d j / 40) ^ k₀) (hstopL : sL ≤ (gamJ n d j / 40) ^ k₀)
    (hlevH : Cj * (gamJ n d j * sH + R) < 2 ^ k₁H * sH)
    (hlevL : Cj * (gamJ n d j * sL + R) < 2 ^ k₁L * sL) (ht : 0 < t)
    (hover : 2 * k₀ * slowA₀ * ((∑ z, phiO G n d j Cj m t z) / n) +
      8 * cO C₀ b₀ * gamJ n d j * sL / t ≤ 1 / 2)
    {pl ph κl κh UH δ PB QB f₀ CR : ℝ} {J : ℕ}
    (hUH : UH = Cj * (gamJ n d j * sH + R))
    (hpl : 0 < pl) (hplo : pl ≤ (d : ℝ) / n) (hphi : (d : ℝ) / n ≤ ph)
    (hκl : 0 < κl) (hκlo : κl ≤ (d : ℝ) ^ 2 / n) (hκhi : (d : ℝ) ^ 2 / n ≤ κh)
    (hδ : 0 < δ) (hm4 : 4 ≤ m)
    (hPBH : 2 * slowA₀ / (1 / ((k₀ : ℝ) * k₁H)) ≤ PB)
    (hPBL : 2 * slowA₀ / (1 / (2 * ((k₀ : ℝ) * k₁L))) ≤ PB) (hP1 : 1 ≤ PB)
    (hQBH : 2 * ((k₀ + 1) * slowΛ C₀ b₀ ^ k₀ * slowB R C₀ (gamJ n d j) sH) /
      (1 / ((k₀ : ℝ) * k₁H) * sH) ≤ QB)
    (hQBL : 2 * ((k₀ + 1) * slowΛ C₀ b₀ ^ k₀ * slowB R C₀ (gamJ n d j) sL) /
      (1 / (2 * ((k₀ : ℝ) * k₁L)) * sL) ≤ QB) (hQ1 : 1 ≤ QB)
    {cq c : ℝ} (hcq : cq = cN C₀ Cj) (hc : c = finA (cq ^ 2 / 40) C₀)
    (hJ1 : 1 ≤ J) (hJ : 162 < cseq c 3 ^ 3 * 2 ^ J) (hf₀ : 324 ≤ f₀) (hCR : 0 ≤ CR)
    {Zl Zh Wl Wh X A1 A2 A3 A4 : ℝ}
    (hZl : Zl = κl * pl ^ 2 * sH ^ 2) (hZh : Zh = κh * ph ^ 2 * UH ^ 2)
    (hWl : Wl = κl * pl ^ 2 * sH ^ 3) (hWh : Wh = κh * ph ^ 2 * UH ^ 3)
    (hX : X = 81 ^ 2 * Zh ^ 3)
    (hA1 : A1 = cseq c 3 ^ 2 * pl * κl * sL ^ 3 * (δ / X) / (UH * (20 + 2 * C₀)))
    (hA2 : A2 = R * UH * ph * X / (m * sL * δ))
    (hA3 : A3 = cseq c 3 ^ 3 * pl ^ 2 * κl * sL ^ 4 * (δ / X) / (UH * (20 + 2 * C₀)))
    (hA4 : A4 = UH * X / (sL * δ))
    (SΩ : 48 * t * R * ph + 32 * PB / m ^ 2 ≤ cq ^ 2 / 40) (SP : 8 * J * PB ^ 3 / cseq c 3 ^ 6 ≤ m ^ 2)
    (S1 : ph * UH ≤ 1) (S2 : t < sH)
    (S3 : PB ^ 2 * (1 / (cseq c 3 ^ 2 * (κl * pl * sH ^ 2)) +
      2 * (R * ((QB / cseq c 3) ^ 2 * ph))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (S4 : 4 / (cseq c 3 ^ 3 * Wl) + 8 * (R * ((QB / cseq c 3) ^ 3 * ph)) +
      162 * R * ph * (QB / cseq c 3) ^ 3 * Wh / m ≤ 1 / 2)
    (S5 : 2 ≤ cseq c 3 ^ 3 * Wl) (S6 : 81 * ph * Wh ≤ 1) (S7 : 2 * R ≤ CR * (cseq c 3 ^ 3 * Wl))
    (S9 : 4 * δ < cseq c 3 ^ 6 * Zl ^ 3) (S10 : X ≤ m * δ)
    (S11 : 1 < f₀ * (κl * pl ^ 3 * sH ^ 4)) (S12 : Real.exp 1 * f₀ * (κh * ph ^ 3 * t ^ 4) < 1)
    (S13 : PB ^ 2 * (1 / A1 + 2 * ((QB / cseq c 3) ^ 2 * (nuK C₀ * (R * ph + A2)))) ≤
      (cseq c 3 ^ 2 / 12) ^ 2)
    (S14 : 4 * (Real.exp 1 * f₀) * (ph * UH) ≤ cseq c 3 ^ 4 * (1 / (20 + 2 * C₀)))
    (S15 : PB ^ 2 * (1 / (A3 / 2) + 8 * ((QB / cseq c 3) ^ 3 * (nuK C₀ * (R * ph + A2)))) ≤
      ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    (S16 : 2 * PB * (2 * ((2 * PB / cseq c 3 ^ 2) ^ 3 *
      ((4 / (m ^ 2 * (cq ^ 2 / 40) ^ 2) + 4 / (m ^ 2 * slc C₀ ^ 2)) * (20 + 2 * C₀) * A4))) /
        keepC (cseq c 3 / 2) ^ 2 ≤ 1 / 2)
    (S17 : kAdj c PB QB (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) * (QB / cseq c 3) ^ 3 *
      (nuK C₀ * (1 + Real.exp 1 * f₀ * (κh * ph ^ 3 * UH ^ 4) / m)) ≤ 9 * m)
    (S18 : (20 + 2 * C₀) * slH C₀ CR c PB QB J ^ 2 * X ≤ δ * m ^ ((1 : ℝ) / 4))
    (S19 : (20 + 2 * C₀) * slH C₀ CR c PB QB J ^ 2 * ph ^ 2 ≤ δ)
    (hK : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ * Real.log n ≤ m) :
    ∃ Dd : Distr V, AdmDistr G n d δ
      (prodC 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀) (1 / 4) m R Dd ∧
      ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (Real.log (X / δ) + Real.log (UH / sL) + 3) *
          (3 * ((1 + 2 * j * k₀ : ℕ) : ℝ) + ⌈4 * (Real.exp 1 * f₀) /
            (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ *
              ((1 + 2 * j * k₀ : ℕ) : ℝ)) +
          2 * (3 * ((1 + 2 * j * k₀ : ℕ) : ℝ) + 1) ∧ Vis G S' T := by
  have hb₀ := HH.b₀_pos
  have hCj : 0 ≤ Cj := le_trans (by unfold cEJ; positivity) HH.Cj_ge
  have hsH0 : 0 < sH := by linarith [HH.s_pos]
  have hsL0 : 0 < sL := by linarith [HL.s_pos]
  have hk₀R : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hk₁HR : (0 : ℝ) < k₁H := by exact_mod_cast hk₁H
  have hk₁LR : (0 : ℝ) < k₁L := by exact_mod_cast hk₁L
  -- the large sample
  obtain ⟨iH, hiH, kH, -, hαH⟩ := slow_pigeonhole HH hk₀ hk₁H hstopH hlevH
  set uH : ℝ := 2 ^ kH * sH with huHdef
  have huH0 : 0 < uH := by positivity
  have hsuH : sH ≤ uH := le_mul_of_one_le_left hsH0.le (one_le_pow₀ (by norm_num))
  obtain ⟨bH1, bH2, bH3, bH4, bH5⟩ := slow_sample_bounds HH huH0 hsuH hiH (by positivity) hαH
  have hSH := slow_sampleOK HH huH0 iH (lt_of_lt_of_le (by positivity) hαH)
  -- the small sample
  obtain ⟨iL, hiL, kL, -, hαL'⟩ := slow_pigeonhole_small HL hk₀ hk₁L hstopL hlevL ht hover
  set uL : ℝ := 2 ^ kL * sL with huLdef
  have huL0 : 0 < uL := by positivity
  have hsuL : sL ≤ uL := le_mul_of_one_le_left hsL0.le (one_le_pow₀ (by norm_num))
  have hαL : 1 / (2 * ((k₀ : ℝ) * k₁L)) ≤
      ((slowProc G n d j Cj m R sL iL).bind (slowFin G n d j Cj m R sL)).prob
        (fun st => levB uL st.1) :=
    hαL'.trans (FDist.prob_mono _ fun st _ h => h.1)
  have huLt : uL ≤ t := by
    obtain ⟨st, -, hlev, hle⟩ := FDist.exists_of_prob_pos _ (lt_of_lt_of_le (by positivity) hαL')
    exact hlev.1.trans hle
  obtain ⟨bL1, bL2, bL3, bL4, -⟩ := slow_sample_bounds HL huL0 hsuL hiL (by positivity) hαL
  have hSL := slow_sampleOK HL huL0 iL (lt_of_lt_of_le (by positivity) hαL)
  exact slBranch_fin h hP hn hd hn2 _ _ hSL hSH hCj hpl hplo hphi hκl hκlo hκhi hsH0 hsuH
    (bH5.trans_eq hUH.symm) hsL0 hsuL huLt hδ hm4 (bL1.trans hPBL) (bH1.trans hPBH) bL2 bH2 hP1
    (bL3.trans hQBL) (bH3.trans hQBH) hQ1 bL4 bH4 hcq hc hJ1 hJ hf₀ hCR hZl hZh hWl hWh hX hA1
    hA2 hA3 hA4 SΩ SP S1 S2 S3 S4 S5 S6 S7 S9 S10 S11 S12 S13 S14 S15 S16 S17 S18 S19 hK hlog

end Branch

end WLUpper
