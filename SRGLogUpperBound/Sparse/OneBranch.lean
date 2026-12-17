/-
# The one-step alternative of Lemma 10.5 (Section 10.5)

If `φ̄ ≥ c₁/k₀`, the one-step sample at a weighted dyadic level `u ∈ [t/2, UB·R]` (`t = e₀R`) is a
factor with `P ≤ PB = 32k₀UB/(c₁e₀)` and pair ratio `≤ Q = P_p + 1 ≤ QB`; `oneFinal` with
`J = ⌈Q⌉` copies gives the admissible distribution. The numeric conditions are stated for the
deterministic bounds (`SB0`–`SB11`).
-/
import SRGLogUpperBound.Sparse.OneNum
import SRGLogUpperBound.Sparse.SLStep

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

theorem cN_pos {C₀ Cm : ℝ} (hC₀ : 0 ≤ C₀) (hCm : 0 ≤ Cm) : 0 < cN C₀ Cm := by
  unfold cN; positivity

theorem cN_le_one {C₀ Cm : ℝ} (hC₀ : 0 ≤ C₀) (hCm : 0 ≤ Cm) : cN C₀ Cm ≤ 1 := by
  unfold cN; rw [div_le_one (by positivity)]
  have : 0 ≤ 2 * C₀ * Cm := by positivity
  linarith

theorem finA_le {x C₀ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hC₀ : 0 ≤ C₀) : finA x C₀ ≤ x := by
  unfold finA
  rw [div_le_iff₀ (by positivity)]
  have h1 : x ^ 2 ≤ x := by nlinarith
  have h2 : x ≤ x * (64 * (20 + 2 * C₀)) := by nlinarith
  linarith

theorem finA_pos {x C₀ : ℝ} (hx : 0 < x) (hC₀ : 0 ≤ C₀) : 0 < finA x C₀ := by
  unfold finA; positivity

section Branch

variable [Nonempty V]

set_option maxHeartbeats 8000000 in
/-- The one-step alternative from the sample. -/
theorem oneBranch_fin (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (hn2 : 2 ≤ n) {Cj b₀ : ℝ} {j : ℕ} (D : FDist (St V))
    {u P Pp Q : ℝ} {J : ℕ} (hS : SampleOK G n d m D u P Pp (2 * Cj) (1 + 2 * j)) (hu0 : 0 < u)
    (hCj : 0 < Cj) (hκhi : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2) (hκlo : m ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n)
    (hb₀ : 0 < b₀)
    {e₀ UB δ c cq Llo Lhi τhi ulo PB QB JB f₀ : ℝ}
    (he₀ : 0 < e₀) (hδ : 0 < δ) (hm4 : 4 ≤ m) (hUB0 : 0 < UB)
    (hulo' : ulo ≤ u) (huUB : u ≤ UB * R) (hP1 : 1 ≤ P) (hPPB : P ≤ PB) (hPp0 : 0 ≤ Pp)
    (hQ : Q = Pp + 1) (hQQB : Q ≤ QB) (hJ : J = ⌈Q⌉₊) (hJJB : (J : ℝ) ≤ JB)
    (hcq : cq = cN C₀ (2 * Cj)) (hc : c = min (cq / 2) (finA (cq ^ 2 / 20) C₀))
    (hLlo : Llo = e₀ ^ 2 / (4 * b₀ * C₀ ^ 2)) (hLhi : Lhi = b₀ * C₀ ^ 2 * UB ^ 2)
    (hτhi : τhi = C₀ * UB / m) (hulo : ulo = e₀ * R / 2) (hf₀ : 432 ≤ f₀)
    (SB0 : δ ≤ Llo) (SB0' : 1 < f₀ * Llo)
    (SB1 : JB ^ 2 * Lhi ≤ ulo * δ) (SB2 : JB ^ 2 * Lhi ≤ m * δ)
    (SB3 : (20 + 2 * C₀) * PB ^ 6 * (JB ^ 2 * Lhi) ≤ δ * m ^ ((1 : ℝ) / 4))
    (SB4 : (20 + 2 * C₀) * PB ^ 6 * C₀ ^ 2 ≤ δ * m ^ 2)
    (SB5 : f₀ * JB ^ 2 * Lhi ^ 2 * τhi ≤ δ) (SB5' : Real.exp 1 * f₀ * Lhi * τhi < 1)
    (SB6 : JB * PB * τhi ≤ 1) (SB6' : τhi ≤ 1)
    (SB7 : 8 * (Real.exp 1 * f₀) * (C₀ / m) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (SB8 : (2 * PB / cseq c 3 ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (JB ^ 2 * Lhi) /
      ((cq ^ 2 / 20) ^ 2 * m * (e₀ / (2 * C₀)) * δ)) ≤ 1 / 18)
    (SB9 : PB ^ 2 * ((20 + 2 * C₀) * JB ^ 2 / (cseq c 3 ^ 2 * ulo * δ) +
      2 * ((QB / cseq c 3) ^ 3 * (nuK C₀ * (C₀ / m + R * (JB ^ 2 * Lhi) / (m * ulo * δ))))) ≤
        (cseq c 3 ^ 2 / 12) ^ 2)
    (SB10 : 9 * (JB ^ 2 * Lhi) / (ulo * δ) + 41 * ((QB / cseq c 3) ^ 3 * (nuK C₀ *
      (C₀ / m + R * (JB ^ 2 * Lhi) / (m * ulo * δ)))) +
      81 / 4 * (C₀ * nuK C₀) * (δ / (cseq c 3 ^ 2 * Llo) + (QB / cseq c 3) ^ 3 *
        (Real.exp 1 * f₀) * (Lhi * τhi + Lhi / m)) ≤ 1 / 2)
    (SB11 : 2 * PB ≤ m ^ 2)
    (hK : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ * Real.log n ≤ m) :
    ∃ Dd : Distr V, AdmDistr G n d δ (prodC 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀)
      (1 / 4) m R Dd ∧ ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (-Real.log ((d : ℝ) / n * ulo) + 2) *
          (3 * (1 + 2 * j) + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊) +
          2 * ((JB + 1) * (1 + 2 * j)) ∧ Vis G S' T := by
  classical
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  have hR0 : 0 < R := by linarith
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith
  have hQJ : Q ≤ J := by rw [hJ]; exact Nat.le_ceil Q
  -- `τ`
  set τ : ℝ := d * u / n with hτ
  have hdnR : (d : ℝ) / n ≤ C₀ / (m * R) := by
    have := hP.s3_hi
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnd : m * R / C₀ ≤ (n : ℝ) / d := by
    have h' := hdnR
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h'
    linarith
  have hτhi' : τ ≤ τhi := by
    rw [hτ, hτhi]
    calc (d : ℝ) * u / n = (d : ℝ) / n * u := by ring
      _ ≤ C₀ / (m * R) * (UB * R) := by gcongr
      _ = C₀ * UB / m := by field_simp
  have hτ1 : τ ≤ 1 := hτhi'.trans SB6'
  have hτlo : (d : ℝ) / n * ulo ≤ τ := by
    rw [hτ]; rw [show (d : ℝ) * u / n = (d : ℝ) / n * u by ring]; gcongr
  have hdn_lo : 1 / (C₀ * m * R) ≤ (d : ℝ) / n := by
    have := hP.s3_lo
    have hC₀0 : 0 < C₀ := by linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC₀0] at this
    linarith
  have hLlo' : Llo ≤ (d : ℝ) ^ 2 / n * τ ^ 2 := by
    rw [hLlo]
    have h1 : (d : ℝ) / n * ulo ≤ τ := hτlo
    have h2 : e₀ / (2 * C₀ * m) ≤ (d : ℝ) / n * ulo := by
      calc e₀ / (2 * C₀ * m) = 1 / (C₀ * m * R) * ulo := by rw [hulo]; field_simp
        _ ≤ (d : ℝ) / n * ulo := by
            have : 0 ≤ ulo := by rw [hulo]; positivity
            gcongr
    have h3 : (e₀ / (2 * C₀ * m)) ^ 2 ≤ τ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
    calc e₀ ^ 2 / (4 * b₀ * C₀ ^ 2) = m ^ 2 / b₀ * (e₀ / (2 * C₀ * m)) ^ 2 := by
          field_simp; ring
      _ ≤ (d : ℝ) ^ 2 / n * τ ^ 2 := by gcongr
  have hLhi' : (d : ℝ) ^ 2 / n * τ ^ 2 ≤ Lhi := by
    rw [hLhi]
    have h1 : τ ≤ C₀ * UB / m := by rw [← hτhi]; exact hτhi'
    have h2 : τ ^ 2 ≤ (C₀ * UB / m) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc (d : ℝ) ^ 2 / n * τ ^ 2 ≤ b₀ * m ^ 2 * (C₀ * UB / m) ^ 2 := by gcongr
      _ = b₀ * C₀ ^ 2 * UB ^ 2 := by field_simp
  -- the sample as a factor
  have hPm : 2 * P ≤ m ^ 2 := le_trans (by linarith) SB11
  have hsupp : D.AllSupp fun st => u ≤ #st.1 ∧
      (#st.1 : ℝ) < 2 * u ∧ (eST G st.1 st.1 : ℝ) ≤ 2 * Cj * m * #st.1 := fun st hst =>
    ⟨(hS.supp st hst).1, (hS.supp st hst).2.1, (hS.supp st hst).2.2.1⟩
  obtain ⟨sp1, sp2, Ω₁, hΩ₁1, hΩ₁2⟩ := sample_points h hP hn hd D
    hu0 (by linarith) hτ1 (by linarith) hPm hsupp hS.incl
  rw [← hcq] at hΩ₁1 hΩ₁2
  have hC₀0 : (0 : ℝ) ≤ C₀ := by linarith
  have hcq0 : 0 < cq := by rw [hcq]; exact cN_pos hC₀0 (by linarith)
  have hcq1 : cq ≤ 1 := by rw [hcq]; exact cN_le_one hC₀0 (by linarith)
  have hc₁0 : 0 < cq ^ 2 / 20 := by positivity
  have hc₁1 : cq ^ 2 / 20 ≤ 1 := by
    have : cq ^ 2 ≤ 1 := pow_le_one₀ hcq0.le hcq1
    linarith
  have hfinA : finA (cq ^ 2 / 20) C₀ ≤ cq ^ 2 / 20 := finA_le hc₁0.le hc₁1 hC₀0
  have hc0 : 0 < c := by
    rw [hc]; exact lt_min (by positivity) (finA_pos hc₁0 hC₀0)
  have hccq : c ≤ cq / 2 := by rw [hc]; exact min_le_left _ _
  have hcA : c ≤ finA (cq ^ 2 / 20) C₀ := by rw [hc]; exact min_le_right _ _
  have hcc₁ : c ≤ cq ^ 2 / 20 := hcA.trans hfinA
  have hc1 : c ≤ 1 := by linarith
  have hF := (hS.factorOK h hP hn hd hu0 (by linarith) hτ1 (by linarith) hPm hΩ₁2).mono_c
    hc0.le hccq
  have hpair : ∀ x y, x ≠ y → incl2 ((D).map (nbhdPair G)) x y ≤
      Q * τ ^ 2 := by
    intro x y hxy
    have := hS.pair x y hxy
    unfold incl2; rw [FDist.prob_map]
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hQ]; linarith only) (sq_nonneg _)
  have hF' : FactorOK G n d D u Ω₁ c P Q (1 + 2 * j) :=
    { hF with edge := fun x y hxy => hpair x y (G.ne_of_adj hxy) }
  -- the numeric conditions
  have hk0 : 0 < cseq c 3 := cseq_pos hc0 3
  have hk1 : cseq c 3 ≤ 1 := (cseq_le hc0 hc1 3).trans hc1
  have hK₀ : (1 : ℝ) ≤ 20 + 2 * C₀ := by linarith
  have hK' : (1 : ℝ) ≤ nuK C₀ := by
    unfold nuK
    have : (1 : ℝ) ≤ (20 + 2 * C₀) ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
    nlinarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJ2 : (J : ℝ) ^ 2 ≤ JB ^ 2 := pow_le_pow_left₀ hJ0 hJJB 2
  have hP6 : P ^ 6 ≤ PB ^ 6 := pow_le_pow_left₀ (by linarith) hPPB 6
  have hτhi0 : 0 ≤ τhi := by rw [hτhi]; positivity
  have hJB0 : 0 ≤ JB := le_trans (Nat.cast_nonneg _) hJJB
  have hPB0 : 0 ≤ PB := by linarith
  have hQB0 : 0 ≤ QB := by linarith
  have hLhi0 : 0 ≤ Lhi := le_trans (by positivity) hLhi'
  have hulo0 : 0 < ulo := by rw [hulo]; positivity
  have hmτ : e₀ / (2 * C₀) ≤ m * τ := by
    calc e₀ / (2 * C₀) = m * (1 / (C₀ * m * R) * ulo) := by rw [hulo]; field_simp
      _ ≤ m * ((d : ℝ) / n * ulo) := by gcongr
      _ ≤ m * τ := by gcongr
  have hQk3 : 0 ≤ Q / cseq c 3 := by positivity
  have hQ3 : (Q / cseq c 3) ^ 3 ≤ (QB / cseq c 3) ^ 3 := by gcongr
  set vs : ℝ := δ * ((n : ℝ) / d) ^ 2 / (d * (J * τ) ^ 2) with hvs
  have hnum := one_num hn hd (C₀ := C₀) (R := R) (u := u) (δ := δ) (P := P) (Q := Q) (J := J)
    (f₀ := f₀) (k := cseq c 3) (K₀ := 20 + 2 * C₀) (K' := nuK C₀) (c₁ := cq ^ 2 / 20) (vs := vs)
    (Llo := Llo) (Lhi := Lhi) (τhi := τhi) (ulo := ulo) hm1 hR1 hC₀ hP.R_le hdnR hnd hu0 hulo'
    hulo0 hLlo' hLhi' (by rw [hLlo]; positivity) hτhi' hP1 hQ1 hQJ hk0 hk1 hK₀ hK' hc₁0 hδ
    (by linarith) hvs SB0 SB0'
    (le_trans (by gcongr) SB1) (le_trans (by gcongr) SB2)
    (le_trans (by gcongr) SB3) (le_trans (by gcongr) SB4)
    (le_trans (by gcongr) SB5) SB5' (le_trans (by gcongr) SB6) SB6' SB7
    (le_trans (by gcongr) SB8) (le_trans (by gcongr) SB9) (le_trans (by gcongr) SB10)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hnum
  obtain ⟨Dd, hDd, hvis⟩ := oneFinal h hP hn hd hdn hn2 D
    (Ω := Ω₁) (c₁ := cq ^ 2 / 20) (δ := δ) (vs := vs) (J := J) hF' hpair sp2 hc0 hc1 hcA hcc₁
    hc₁0 hc₁1 (by linarith) hP1 (le_trans ((cseq_le hc0 hc1 2).trans hc1) hQ1) hQJ n1 n2 hδ hm4
    hvs n3 n4 n5 n6 hK hlog hf₀ n7 n8 n9 n10 n11 n12 n13 n14 n15
  refine ⟨Dd, hDd, fun T hT => ?_⟩
  obtain ⟨S', hS', hvS⟩ := hvis T hT
  refine ⟨S', hS'.trans ?_, hvS⟩
  have hlogτ : -Real.log τ ≤ -Real.log ((d : ℝ) / n * ulo) := by
    have : Real.log ((d : ℝ) / n * ulo) ≤ Real.log τ := Real.log_le_log (by positivity) hτlo
    linarith
  have hB0 : (0 : ℝ) ≤ 3 * (1 + 2 * j) + ⌈2 * (Real.exp 1 * f₀) /
      (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ := by positivity
  have h1 : -Real.log τ + 2 ≤ -Real.log ((d : ℝ) / n * ulo) + 2 := by linarith
  have h2 : (J : ℝ) * (1 + 2 * j) ≤ (JB + 1) * (1 + 2 * j) :=
    mul_le_mul_of_nonneg_right (by linarith only [hJJB]) (by positivity)
  have e1 := mul_le_mul_of_nonneg_right h1 hB0
  push_cast
  linarith only [e1, h2]


set_option maxHeartbeats 8000000 in
/-- **The one-step alternative.** -/
theorem oneBranch (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (hn2 : 2 ≤ n) {b₀ Cj s : ℝ} {j : ℕ}
    (H : SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s) (hκlo : m ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n)
    {e₀ c₁ k₀ UB KY δ c cq Llo Lhi τhi ulo PB QB JB f₀ : ℝ}
    (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hc₁ : 0 < c₁) (hk₀ : 1 ≤ k₀) (hδ : 0 < δ) (hm4 : 4 ≤ m)
    (hφ : c₁ / k₀ ≤ (∑ z, phiO G n d j Cj m (e₀ * R) z) / n)
    (hUB : 8 * (cEJ C₀ b₀ * (gamJ n d j + R)) * k₀ / c₁ ≤ UB * R)
    (hKY : slowB R C₀ (gamJ n d j) s + (slowΛ C₀ b₀ - 1) * (1 + 2 * R) ≤ KY * R)
    (hcq : cq = cN C₀ (2 * Cj)) (hc : c = min (cq / 2) (finA (cq ^ 2 / 20) C₀))
    (hLlo : Llo = e₀ ^ 2 / (4 * b₀ * C₀ ^ 2)) (hLhi : Lhi = b₀ * C₀ ^ 2 * UB ^ 2)
    (hτhi : τhi = C₀ * UB / m) (hulo : ulo = e₀ * R / 2)
    (hPB : PB = 32 * k₀ * UB / (c₁ * e₀)) (hQB : QB = 16 * k₀ * KY / (c₁ * e₀) + 1)
    (hJB : JB = QB + 1) (hf₀ : 432 ≤ f₀)
    (SB0 : δ ≤ Llo) (SB0' : 1 < f₀ * Llo)
    (SB1 : JB ^ 2 * Lhi ≤ ulo * δ) (SB2 : JB ^ 2 * Lhi ≤ m * δ)
    (SB3 : (20 + 2 * C₀) * PB ^ 6 * (JB ^ 2 * Lhi) ≤ δ * m ^ ((1 : ℝ) / 4))
    (SB4 : (20 + 2 * C₀) * PB ^ 6 * C₀ ^ 2 ≤ δ * m ^ 2)
    (SB5 : f₀ * JB ^ 2 * Lhi ^ 2 * τhi ≤ δ) (SB5' : Real.exp 1 * f₀ * Lhi * τhi < 1)
    (SB6 : JB * PB * τhi ≤ 1) (SB6' : τhi ≤ 1)
    (SB7 : 8 * (Real.exp 1 * f₀) * (C₀ / m) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (SB8 : (2 * PB / cseq c 3 ^ 2) ^ 3 * (4 * (20 + 2 * C₀) * (JB ^ 2 * Lhi) /
      ((cq ^ 2 / 20) ^ 2 * m * (e₀ / (2 * C₀)) * δ)) ≤ 1 / 18)
    (SB9 : PB ^ 2 * ((20 + 2 * C₀) * JB ^ 2 / (cseq c 3 ^ 2 * ulo * δ) +
      2 * ((QB / cseq c 3) ^ 3 * (nuK C₀ * (C₀ / m + R * (JB ^ 2 * Lhi) / (m * ulo * δ))))) ≤
        (cseq c 3 ^ 2 / 12) ^ 2)
    (SB10 : 9 * (JB ^ 2 * Lhi) / (ulo * δ) + 41 * ((QB / cseq c 3) ^ 3 * (nuK C₀ *
      (C₀ / m + R * (JB ^ 2 * Lhi) / (m * ulo * δ)))) +
      81 / 4 * (C₀ * nuK C₀) * (δ / (cseq c 3 ^ 2 * Llo) + (QB / cseq c 3) ^ 3 *
        (Real.exp 1 * f₀) * (Lhi * τhi + Lhi / m)) ≤ 1 / 2)
    (SB11 : 2 * PB ≤ m ^ 2)
    (hK : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ * Real.log n ≤ m) :
    ∃ Dd : Distr V, AdmDistr G n d δ (prodC 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀)
      (1 / 4) m R Dd ∧ ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (-Real.log ((d : ℝ) / n * ulo) + 2) *
          (3 * (1 + 2 * j) + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊) +
          2 * ((JB + 1) * (1 + 2 * j)) ∧ Vis G S' T := by
  classical
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  have hR0 : 0 < R := by linarith
  have hb₀ := H.b₀_pos
  have hγ := H.gam_pos
  have hcEJ : 1 ≤ cEJ C₀ b₀ := by
    have h1 : 0 ≤ 8 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) hb₀.le
    have h2 : 0 ≤ 16 * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) hb₀.le
    unfold cEJ; linarith
  set γ := gamJ n d j with hγdef
  set φ := (∑ z, phiO G n d j Cj m (e₀ * R) z) / n with hφdef
  have hk₀0 : 0 < k₀ := by linarith
  have hφ0 : 0 < φ := lt_of_lt_of_le (by positivity) hφ
  have hφ1 : φ ≤ 1 := by
    rw [hφdef, div_le_one hnR]
    calc ∑ z, phiO G n d j Cj m (e₀ * R) z ≤ ∑ _z : V, (1 : ℝ) :=
          sum_le_sum fun z _ => FDist.prob_le_one _ _
      _ = n := by rw [sum_const, card_univ, h.card]; simp
  set t : ℝ := e₀ * R with ht
  have ht0 : 0 < t := by positivity
  set M : ℝ := 4 * (cEJ C₀ b₀ * (γ + R)) / φ with hMdef
  have hM : 4 * (cEJ C₀ b₀ * (γ + R)) ≤ φ * M := by
    rw [hMdef, mul_div_assoc', le_div_iff₀ hφ0]; linarith
  have hMlo : t / 2 ≤ M := by
    rw [hMdef, le_div_iff₀ hφ0]
    have : t / 2 * φ ≤ t / 2 := by nlinarith
    have : t / 2 ≤ 4 * (cEJ C₀ b₀ * (γ + R)) := by
      rw [ht]; nlinarith
    linarith
  have hMhi : M ≤ UB * R / 2 := by
    rw [hMdef, div_le_iff₀ hφ0]
    have h1 : 4 * (cEJ C₀ b₀ * (γ + R)) ≤ UB * R * c₁ / (2 * k₀) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hc₁] at hUB
      linarith
    have h2 : UB * R * c₁ / (2 * k₀) ≤ UB * R / 2 * φ := by
      have hUB0 : 0 ≤ UB * R := by
        have : 0 ≤ 8 * (cEJ C₀ b₀ * (γ + R)) * k₀ / c₁ := by positivity
        linarith
      calc UB * R * c₁ / (2 * k₀) = UB * R / 2 * (c₁ / k₀) := by field_simp
        _ ≤ UB * R / 2 * φ := by gcongr
    linarith
  -- the number of levels
  have hex : ∃ k : ℕ, M ≤ 2 ^ k * (t / 2) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / (t / 2)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, by rw [div_lt_iff₀ (by positivity)] at hk; linarith⟩
  set k₁' := Nat.find hex with hk₁'
  set k₁ := max 1 k₁' with hk₁
  have hMk : M ≤ 2 ^ k₁ * (t / 2) := by
    have := Nat.find_spec hex
    calc M ≤ 2 ^ k₁' * (t / 2) := this
      _ ≤ 2 ^ k₁ * (t / 2) := by
          gcongr
          · norm_num
          · exact le_max_right _ _
  have hlev : ∀ k < k₁, 2 ^ k * (t / 2) ≤ M := by
    intro k hk
    by_cases hk0 : k₁' = 0
    · have : k = 0 := by simp [hk₁, hk0] at hk; omega
      subst this; simp; linarith
    · have hk' : k < k₁' := by
        have : k₁ = k₁' := by rw [hk₁]; exact max_eq_right (by omega)
        omega
      have := Nat.find_min hex hk'
      push Not at this
      exact this.le
  obtain ⟨k, hk, hkα⟩ := one_pigeonhole H ht0 (le_max_left _ _) hφ0 hM hMk
  set u : ℝ := 2 ^ k * (t / 2) with hu
  have hu0 : 0 < u := by positivity
  have hulo' : ulo ≤ u := by
    rw [hulo, hu]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [ht]; nlinarith
  have huM : u ≤ M := hlev k hk
  have hUBR : 0 ≤ UB * R := by
    have : 0 ≤ 8 * (cEJ C₀ b₀ * (γ + R)) * k₀ / c₁ := by positivity
    linarith
  have huUB : u ≤ UB * R := by linarith
  set D₀ := oneD G n d j Cj m s with hD₀
  set α := D₀.prob (fun st => levB u st.1) with hα
  have hα_lo : φ * t / (8 * u) ≤ α := by
    have e : φ / 4 / 2 ^ k = φ * t / (8 * u) := by rw [hu]; field_simp; ring
    rw [← e]; exact hkα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hα1 : α ≤ 1 := FDist.prob_le_one _ _
  have hS := one_sampleOK H hu0 hα0
  rw [← hα] at hS
  set Yb := slowB R C₀ γ s + (slowΛ C₀ b₀ - 1) * (1 + 2 * R) with hYb
  set P := 4 / α with hPdef
  set Pp := 2 * Yb / (α * u) with hPp
  have hUB0 : 0 < UB := by
    have : 0 < 8 * (cEJ C₀ b₀ * (γ + R)) * k₀ / c₁ := by positivity
    have : 0 < UB * R := by linarith
    exact pos_of_mul_pos_left this hR0.le
  -- the bounds
  have hαlo2 : c₁ * e₀ / (8 * k₀ * UB) ≤ α := by
    refine le_trans ?_ hα_lo
    calc c₁ * e₀ / (8 * k₀ * UB) = c₁ / k₀ * t / (8 * (UB * R)) := by rw [ht]; field_simp
      _ ≤ φ * t / (8 * (UB * R)) := by gcongr
      _ ≤ φ * t / (8 * u) := by gcongr
  have hPPB : P ≤ PB := by
    rw [hPdef, hPB, div_le_iff₀ hα0]
    calc (4 : ℝ) = 32 * k₀ * UB / (c₁ * e₀) * (c₁ * e₀ / (8 * k₀ * UB)) := by field_simp; ring
      _ ≤ 32 * k₀ * UB / (c₁ * e₀) * α := by gcongr
  have hP1 : 1 ≤ P := by rw [hPdef, le_div_iff₀ hα0]; linarith
  have hαu : c₁ * t / (8 * k₀) ≤ α * u := by
    have h1 : φ * t / 8 ≤ α * u := by
      have h2 := mul_le_mul_of_nonneg_right hα_lo hu0.le
      have e : φ * t / (8 * u) * u = φ * t / 8 := by field_simp
      rw [e] at h2; exact h2
    calc c₁ * t / (8 * k₀) = c₁ / k₀ * t / 8 := by field_simp
      _ ≤ φ * t / 8 := by gcongr
      _ ≤ α * u := h1
  have hYb0 : 0 ≤ Yb := by
    rw [hYb]; unfold slowB
    have hΛ : 1 ≤ slowΛ C₀ b₀ := by
      unfold slowΛ
      have : 0 ≤ 16 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := mul_nonneg (by positivity) hb₀.le
      linarith
    have : 0 ≤ s := by linarith [H.s_pos]
    have : 0 ≤ (slowΛ C₀ b₀ - 1) * (1 + 2 * R) := mul_nonneg (by linarith) (by linarith)
    unfold slowA₀
    positivity
  have hPpB : Pp ≤ QB - 1 := by
    rw [hPp, hQB]
    calc 2 * Yb / (α * u) ≤ 2 * (KY * R) / (c₁ * t / (8 * k₀)) :=
          div_le_div₀ (by nlinarith) (by linarith) (by positivity) hαu
      _ = 16 * k₀ * KY / (c₁ * e₀) := by rw [ht]; field_simp; ring
      _ = 16 * k₀ * KY / (c₁ * e₀) + 1 - 1 := by ring
  set Q := Pp + 1 with hQdef
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  have hQ1 : 1 ≤ Q := by linarith
  have hQQB : Q ≤ QB := by linarith
  set J := ⌈Q⌉₊ with hJdef
  have hQJ : Q ≤ J := Nat.le_ceil Q
  have hJQ : (J : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hJJB : (J : ℝ) ≤ JB := by rw [hJB]; linarith
  exact oneBranch_fin h hP hn hd hdn hn2 (D₀.cond fun st => levB u st.1) hS hu0
    (by have := H.Cj_ge; have : 0 < cEJ C₀ b₀ := by linarith
        linarith) H.kappa hκlo hb₀ he₀ hδ hm4 hUB0 hulo' huUB hP1 hPPB hPp0 rfl hQQB rfl hJJB hcq hc
    hLlo hLhi hτhi hulo hf₀ SB0 SB0' SB1 SB2 SB3 SB4 SB5 SB5' SB6 SB6' SB7 SB8 SB9 SB10 SB11 hK hlog

end Branch

end WLUpper
