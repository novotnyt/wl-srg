/-
# The small/large construction: the admissible distribution (Section 10.5)

`slFinal` combines the final factor `F* = N(Y)` (`yFactor`, `fStar`) with the chain
(`slChain`) at the scale `v* = δ(n/d)²/(dσ²)`, `σ = dv/n`, and Lemma 10.9 (`finish`). The chain
avoids `B = B_Ω ∪ B_{Ω'}` (`Ω` for the factors, `Ω'` for `F*`). Since the level `v` of `Y` is only
known to lie in `[k³w/2, 81w]`, `w = dτ_H³`, the numeric conditions are stated at the ends of
the corresponding range `[v*_lo, v*_hi]` of targets.
-/
import SRGLogUpperBound.Sparse.SLChain

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

section Final

variable [Nonempty V]

omit [Nonempty V] in
/-- The bounds on the random set `Y` used for `F*`. -/
theorem yRatios (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (F DY : FDist (St V)) {τ P Q α k v w : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hk : 0 < k) (hw : w = d * τ ^ 3) (hv : k ^ 3 * w / 2 ≤ v) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hFhi : ∀ x, incl F x ≤ P * τ) (hFpair : ∀ x y, x ≠ y → incl2 F x y ≤ Q * τ ^ 2)
    (hY1 : ∀ x, incl DY x ≤ incl F x ^ 3 * ((d : ℝ) / n) / α)
    (hY2 : ∀ x y, incl2 DY x y ≤ incl2 F x y ^ 3 * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) / α) :
    (∀ z, incl DY z ≤ 2 * P ^ 3 / (k ^ 3 * α) * (v / n)) ∧
    (∀ z, z ∉ excSet F τ → incl DY z ≤ 54 / (k ^ 3 * α) * (v / n)) ∧
    (∀ z w', z ≠ w' → incl2 DY z w' ≤
      8 * Q ^ 3 / (k ^ 6 * α) * (1 + R * adjI G z w') * (v / n) ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwv : w ≤ 2 * v / k ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  refine ⟨fun z => ?_, fun z hz => ?_, fun z w' hzw => ?_⟩
  · refine (hY1 z).trans ?_
    have h1 : incl F z ^ 3 ≤ (P * τ) ^ 3 := pow_le_pow_left₀ (incl_nonneg _ _) (hFhi z) 3
    calc incl F z ^ 3 * ((d : ℝ) / n) / α ≤ (P * τ) ^ 3 * ((d : ℝ) / n) / α := by gcongr
      _ = P ^ 3 * (w / n) / α := by rw [hw]; ring
      _ ≤ P ^ 3 * (2 * v / k ^ 3 / n) / α := by gcongr
      _ = 2 * P ^ 3 / (k ^ 3 * α) * (v / n) := by field_simp
  · refine (hY1 z).trans ?_
    have h3 : incl F z ≤ 3 * τ := by
      by_contra hc; push Not at hc
      exact hz (mem_filter.2 ⟨mem_univ _, hc⟩)
    have h1 : incl F z ^ 3 ≤ (3 * τ) ^ 3 := pow_le_pow_left₀ (incl_nonneg _ _) h3 3
    calc incl F z ^ 3 * ((d : ℝ) / n) / α ≤ (3 * τ) ^ 3 * ((d : ℝ) / n) / α := by gcongr
      _ = 27 * (w / n) / α := by rw [hw]; ring
      _ ≤ 27 * (2 * v / k ^ 3 / n) / α := by gcongr
      _ = 54 / (k ^ 3 * α) * (v / n) := by field_simp; ring
  · refine (hY2 z w').trans ?_
    have h1 : incl2 F z w' ^ 3 ≤ (Q * τ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (incl2_nonneg _ _ _) (hFpair z w' hzw) 3
    have hc := codeg_le h hP hzw
    have hA : 0 ≤ adjI G z w' := by unfold adjI; split_ifs <;> norm_num
    have hR1 := hP.R_ge
    have hc' : (#(nbhd G z ∩ nbhd G w') : ℝ) / n ≤
        ((d : ℝ) / n) ^ 2 * (2 * (1 + R * adjI G z w')) := by
      rw [div_le_iff₀ hnR]
      refine hc.trans (le_of_eq_of_le (by rfl) ?_)
      have e : ((d : ℝ) / n) ^ 2 * (2 * (1 + R * adjI G z w')) * n =
          (d : ℝ) ^ 2 / n * (2 * (1 + R * adjI G z w')) := by field_simp
      rw [e]
      gcongr
      unfold adjI; split_ifs <;> nlinarith
    calc incl2 F z w' ^ 3 * ((#(nbhd G z ∩ nbhd G w') : ℝ) / n) / α ≤
          (Q * τ ^ 2) ^ 3 * (((d : ℝ) / n) ^ 2 * (2 * (1 + R * adjI G z w'))) / α := by
          gcongr
      _ = 2 * Q ^ 3 * (w / n) ^ 2 * (1 + R * adjI G z w') / α := by rw [hw]; ring
      _ ≤ 2 * Q ^ 3 * (2 * v / k ^ 3 / n) ^ 2 * (1 + R * adjI G z w') / α := by gcongr
      _ = 8 * Q ^ 3 / (k ^ 6 * α) * (1 + R * adjI G z w') * (v / n) ^ 2 := by
          field_simp; ring

/-- The constant `H` of Lemma 10.9 for the small/large construction. -/
noncomputable def slH (C₀ CR c P Q : ℝ) (J : ℕ) : ℝ :=
  kH C₀ CR * (1 + P) * (4 * J * P ^ 3 / cseq c 3 ^ 6 + 16 * J * Q ^ 3 / cseq c 3 ^ 9)

/-- The constant `C₁` of Lemma 10.9 for the small/large construction. -/
noncomputable def slC₁ (CR c : ℝ) (J : ℕ) : ℝ := 4 + (1 + 2 * CR) * (108 * J / cseq c 3 ^ 6)

/-- The constant `c₁` of Lemma 10.9 for the small/large construction. -/
noncomputable def slc (C₀ : ℝ) : ℝ := cN C₀ 1 ^ 2 / 20

theorem slH_ge_one {C₀ CR c P Q : ℝ} {J : ℕ} (hC₀ : 0 ≤ C₀) (hCR : 0 ≤ CR) (hk0 : 0 < cseq c 3)
    (hk1 : cseq c 3 ≤ 1) (hP1 : 1 ≤ P) (hQ0 : 0 ≤ Q) (hJ1 : 1 ≤ J) : 1 ≤ slH C₀ CR c P Q J := by
  unfold slH kH
  have hkW : 0 ≤ kW C₀ := by unfold kW; positivity
  have hkE : 0 ≤ kE C₀ := by unfold kE; positivity
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hk6 : cseq c 3 ^ 6 ≤ 1 := pow_le_one₀ hk0.le hk1
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h1 : 1 ≤ 4 * J * P ^ 3 / cseq c 3 ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    calc 1 * cseq c 3 ^ 6 ≤ 1 := by linarith
      _ ≤ 4 * 1 * 1 := by norm_num
      _ ≤ 4 * J * P ^ 3 := by gcongr
  have h2 : 0 ≤ 16 * J * Q ^ 3 / cseq c 3 ^ 9 := by positivity
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ (4 + 4 * CR + kW C₀ + kE C₀) * (1 + P) *
        (4 * J * P ^ 3 / cseq c 3 ^ 6 + 16 * J * Q ^ 3 / cseq c 3 ^ 9) := by
        gcongr
        · linarith
        · linarith
        · linarith

theorem slH_ge {C₀ CR c P Q Hpt Hpr : ℝ} {J : ℕ} (hC₀ : 0 ≤ C₀) (hCR : 0 ≤ CR) (hP0 : 0 ≤ P)
    (h1 : Hpt ≤ 4 * J * P ^ 3 / cseq c 3 ^ 6) (h2 : Hpr ≤ 16 * J * Q ^ 3 / cseq c 3 ^ 9) :
    kH C₀ CR * (1 + P) * (Hpt + Hpr) ≤ slH C₀ CR c P Q J := by
  unfold slH
  have : 0 ≤ kH C₀ CR * (1 + P) := by
    unfold kH
    have hkW : 0 ≤ kW C₀ := by unfold kW; positivity
    have hkE : 0 ≤ kE C₀ := by unfold kE; positivity
    positivity
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) this

theorem slC₁_ge_one {CR c : ℝ} {J : ℕ} (hCR : 0 ≤ CR) : 1 ≤ slC₁ CR c J := by
  unfold slC₁
  have : 0 ≤ 108 * (J : ℝ) / cseq c 3 ^ 6 := by positivity
  have : 0 ≤ (1 + 2 * CR) * (108 * (J : ℝ) / cseq c 3 ^ 6) := by positivity
  linarith

set_option maxHeartbeats 8000000 in
/-- **The small/large construction** (Section 10.5). -/
theorem slFinal (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hn2 : 2 ≤ n) (DL DH : FDist (St V)) {uL uH : ℝ} {Ω : Finset V}
    {c c₁ P Q δ : ℝ} {b J : ℕ}
    (hFL : FactorOK G n d DL uL Ω c P Q b) (hFH : FactorOK G n d DH uH Ω c P Q b)
    (hpairH : ∀ x y, x ≠ y → incl2 (DH.map (nbhdPair G)) x y ≤ Q * (d * uH / n) ^ 2)
    (hExcH : (#(excSet (DH.map (nbhdPair G)) (d * uH / n)) : ℝ) ≤ 2 * P * n / m ^ 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcA : c ≤ finA c₁ C₀) (hcc : c ≤ c₁) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hP1 : 1 ≤ P) (hQk : cseq c 3 ≤ Q)
    (hτH1 : d * uH / n ≤ 1) (hLH : d * uL / n < d * uH / n) (hδ : 0 < δ) (hm4 : 4 ≤ m)
    -- the random set `Y`
    {XY YY : ℝ} (hXY0 : 0 < XY) (hYY0 : 0 ≤ YY)
    (hXYq : XY ≤ d * (cseq c 3 * (d * uH / n)) ^ 2)
    (hYYq : R * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n)) ≤ YY)
    (hoverY : P ^ 2 * (1 / XY + 2 * YY) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (hlastY : 4 / (d * (cseq c 3 * (d * uH / n)) ^ 3) +
      8 * (R * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n))) +
      6 * R * ((d : ℝ) / n) * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n)) *
        ((3 * (d * uH / n)) ^ 3 * n) / m ≤ 1 / 2)
    (hJ1 : 1 ≤ J) (hJ : 162 < cseq c 3 ^ 3 * 2 ^ J)
    -- the final factor
    (hw1 : 1 ≤ cseq c 3 ^ 3 * (d * (d * uH / n) ^ 3) / 2)
    (hdw : d * (81 * (d * (d * uH / n) ^ 3)) / n ≤ 1)
    {CR : ℝ} (hCR0 : 0 ≤ CR) (hRw : R ≤ CR * (cseq c 3 ^ 3 * (d * (d * uH / n) ^ 3) / 2))
    (hPm : 8 * J * P ^ 3 / cseq c 3 ^ 6 ≤ m ^ 2)
    -- the targets
    {vsLo vsHi : ℝ}
    (hvsLo : vsLo = δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * (81 * (d * (d * uH / n) ^ 3)) ^ 2))
    (hvsHi : vsHi = δ * (n : ℝ) ^ 4 /
      ((d : ℝ) ^ 5 * (cseq c 3 ^ 3 * (d * (d * uH / n) ^ 3) / 2) ^ 2))
    (hvsn : vsHi < n / d)
    -- the chain
    {f₀ : ℝ} (hf₀ : 324 ≤ f₀)
    (hβ : 1 < f₀ * d * (d * uH / n) ^ 4) (hI : Real.exp 1 * f₀ * d * (d * uL / n) ^ 4 < 1)
    (W1 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * uL / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) +
        2 * (R * ((Q / cseq c 3) ^ 2 * (nuK C₀ * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n))))))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (W2 : 4 * (Real.exp 1 * f₀) * (d * uH / n) ≤ cseq c 3 ^ 4 * (1 / (20 + 2 * C₀)))
    (W3 : P ^ 2 * (1 / ((d : ℝ) / n * (cseq c 3 ^ 3 * (d * uL / n) ^ 3 *
      (1 / (20 + 2 * C₀) * (d * (vsLo * ((d * uL / n) / (d * uH / n)))))) / 2) +
        2 * (4 * (R * ((Q / cseq c 3) ^ 3 * (nuK C₀ * ((d : ℝ) / n +
          1 / (m * (vsLo * ((d * uL / n) / (d * uH / n)))))))))) ≤
        ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    (W4 : 2 * P * (2 * ((2 * P / cseq c 3 ^ 2) ^ 3 *
      ((4 * n / (m ^ 2 * c₁ ^ 2) + 4 * n / (m ^ 2 * slc C₀ ^ 2)) * (20 + 2 * C₀) /
        (d * (vsLo * ((d * uL / n) / (d * uH / n))))))) / keepC (cseq c 3 / 2) ^ 2 ≤ 1 / 2)
    (W5 : kAdj c P Q (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) * (Q / cseq c 3) ^ 3 *
      (nuK C₀ * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) ≤ 9 * m)
    -- Lemma 10.9
    (hdv : d * vsHi / n ≤ 1) (hmdv : 1 ≤ m * (d * vsLo / n))
    (hH3 : (20 + 2 * C₀) * (n * slH C₀ CR c P Q J ^ 2) ≤ d * vsLo * m ^ ((1 : ℝ) / 4))
    (hH4 : 1 * (20 + 2 * C₀) * slH C₀ CR c P Q J ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2)
    (hK : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀ * Real.log n ≤ m) :
    ∃ Dd : Distr V, AdmDistr G n d δ
      (prodC 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ CR c J)) (finC 1 C₀) C₀) (1 / 4) m R Dd ∧
      ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (Real.log (n / (d * vsLo)) + Real.log ((d * uH / n) / (d * uL / n)) + 3) *
          (3 * b + ⌈4 * (Real.exp 1 * f₀) /
            (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b) +
          2 * (3 * b + 1) ∧ Vis G S' T := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have huH := hFH.u_pos
  have huL := hFL.u_pos
  set τH : ℝ := d * uH / n with hτH
  set τL : ℝ := d * uL / n with hτL
  have hτH0 : 0 < τH := by positivity
  have hτL0 : 0 < τL := by positivity
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  have hk1 : k ≤ 1 := (cseq_le hc hc1 3).trans hc1
  set w : ℝ := d * τH ^ 3 with hw
  have hw0 : 0 < w := by positivity
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hQ0 : 0 < Q := lt_of_lt_of_le hk0 hQk
  -- the random set `Y`
  obtain ⟨DY, v, α, hv1, hv2, hα, hα1, hsuppY, hY1, hY2⟩ := yFactor h hP hn hd hFH hc hc1
    (by linarith) hQk (le_trans (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg _)) hΩ) hτH1
    hXY0 hYY0 hXYq hYYq hoverY hlastY hJ1 hJ
  have hv1k : k ^ 3 * w / 2 ≤ v := hv1
  have hv2k : v ≤ 81 * w := hv2
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv1k
  set FH := DH.map (nbhdPair G) with hFHdef
  obtain ⟨r1, r2, r3⟩ := yRatios h hP hn hd FH DY hτH0 hα0 hk0 hw hv1 (by linarith) hQ0.le
    hFH.hi hpairH hY1 hY2
  set Hpt : ℝ := 2 * P ^ 3 / (k ^ 3 * α) with hHpt
  set Hpr : ℝ := 8 * Q ^ 3 / (k ^ 6 * α) with hHpr
  set h₀ : ℝ := 54 / (k ^ 3 * α) with hh₀
  have hinvα : 1 / α ≤ 2 * J / k ^ 3 := by
    rw [div_le_div_iff₀ hα0 (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hα
    linarith
  have hHpt_le : Hpt ≤ 4 * J * P ^ 3 / k ^ 6 := by
    calc Hpt = 2 * P ^ 3 / k ^ 3 * (1 / α) := by rw [hHpt]; field_simp
      _ ≤ 2 * P ^ 3 / k ^ 3 * (2 * J / k ^ 3) := by gcongr
      _ = 4 * J * P ^ 3 / k ^ 6 := by field_simp; ring
  have hHpr_le : Hpr ≤ 16 * J * Q ^ 3 / k ^ 9 := by
    calc Hpr = 8 * Q ^ 3 / k ^ 6 * (1 / α) := by rw [hHpr]; field_simp
      _ ≤ 8 * Q ^ 3 / k ^ 6 * (2 * J / k ^ 3) := by gcongr
      _ = 16 * J * Q ^ 3 / k ^ 9 := by field_simp; ring
  have hh₀_le : h₀ ≤ 108 * J / k ^ 6 := by
    calc h₀ = 54 / k ^ 3 * (1 / α) := by rw [hh₀]; field_simp
      _ ≤ 54 / k ^ 3 * (2 * J / k ^ 3) := by gcongr
      _ = 108 * J / k ^ 6 := by field_simp; ring
  have hHpt1 : 1 ≤ Hpt := by
    rw [hHpt, le_div_iff₀ (by positivity)]
    have : k ^ 3 ≤ 1 := pow_le_one₀ hk0.le hk1
    have : P ^ 3 ≥ 1 := one_le_pow₀ hP1
    nlinarith
  have hw1k : 1 ≤ k ^ 3 * w / 2 := hw1
  have hdwk : d * (81 * w) / n ≤ 1 := hdw
  have hRwk : R ≤ CR * (k ^ 3 * w / 2) := hRw
  have hv1' : 1 ≤ v := hw1k.trans hv1k
  have hdv' : d * v / n ≤ 1 := le_trans (by gcongr) hdwk
  have hHpr0 : 0 ≤ Hpr := by
    rw [hHpr]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hQ0.le 3))
      (mul_nonneg (pow_nonneg hk0.le 6) hα0.le)
  set E := excSet FH τH with hE
  have hexc : ∑ z, max 0 (n * incl DY z / v - h₀) ≤ #E * Hpt := by
    have h1 : ∀ z, max 0 (n * incl DY z / v - h₀) ≤ if z ∈ E then Hpt else 0 := by
      intro z
      by_cases hz : z ∈ E
      · rw [ite_eq_left hz]
        refine max_le (by linarith) ?_
        have := r1 z
        have h2 : n * incl DY z / v ≤ Hpt := by
          rw [div_le_iff₀ hv0]
          calc (n : ℝ) * incl DY z ≤ n * (Hpt * (v / n)) := by gcongr
            _ = Hpt * v := by field_simp
        have : 0 ≤ h₀ := by positivity
        linarith
      · rw [ite_eq_right hz]
        refine max_le le_rfl ?_
        have := r2 z hz
        have h2 : n * incl DY z / v ≤ h₀ := by
          rw [div_le_iff₀ hv0]
          calc (n : ℝ) * incl DY z ≤ n * (h₀ * (v / n)) := by gcongr
            _ = h₀ * v := by field_simp
        linarith
    calc ∑ z, max 0 (n * incl DY z / v - h₀) ≤ ∑ z, (if z ∈ E then Hpt else 0) :=
          sum_le_sum fun z _ => h1 z
      _ = #E * Hpt := sum_ind_const E Hpt
  -- the final factor
  obtain ⟨Ω', ξ, hΩ'1, hΩ'2, hFhi, hξ0, hξH, hξ1, hξ2, hFpair, hFvis⟩ := fStar h hP hn hd DY
    (v := v) (Hpt := Hpt) (H := Hpt + Hpr) (h₀ := h₀) (CR := CR) (Pe := P) (ex := #E * Hpt)
    (b := 3 * b + 1) hv1' hdv' hHpt1 (le_add_of_nonneg_right hHpr0)
    (by positivity) (hRwk.trans (mul_le_mul_of_nonneg_left hv1k hCR0)) (by linarith)
    (by
      calc 2 * Hpt ≤ 2 * (4 * J * P ^ 3 / k ^ 6) := by linarith
        _ = 8 * J * P ^ 3 / k ^ 6 := by ring
        _ ≤ m ^ 2 := hPm)
    hsuppY r1 hexc (by
      have : 0 ≤ Hpt := by linarith
      calc (#E : ℝ) * Hpt ≤ 2 * P * n / m ^ 2 * Hpt := by gcongr
        _ = _ := by ring)
    (fun z w' hzw => (r3 z w' hzw).trans (by
      have : 0 ≤ Hpt := by linarith
      have hA : 0 ≤ 1 + R * adjI G z w' := by
        have := hP.R_ge
        unfold adjI; split_ifs <;> nlinarith
      gcongr
      linarith))
  -- the target
  set σ : ℝ := d * v / n with hσ
  have hσ0 : 0 < σ := by positivity
  set vs : ℝ := δ * ((n : ℝ) / d) ^ 2 / (d * σ ^ 2) with hvsdef
  have hvs_eq : vs = δ * (n : ℝ) ^ 4 / ((d : ℝ) ^ 5 * v ^ 2) := by
    rw [hvsdef, hσ]; field_simp
  have hvs0 : 0 < vs := by positivity
  have hvsLo0 : 0 < vsLo := by rw [hvsLo]; positivity
  have hvsLo' : vsLo ≤ vs := by
    rw [hvs_eq, hvsLo]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hvsHi' : vs ≤ vsHi := by
    rw [hvs_eq, hvsHi]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  -- the bad set
  set cf := slc C₀ with hcf
  have hcN0 : 0 < cN C₀ 1 := by unfold cN; positivity
  have hcN1 : cN C₀ 1 ≤ 1 := by
    unfold cN; rw [div_le_one (by positivity)]; nlinarith
  have hcf0 : 0 < cf := by rw [hcf, slc]; positivity
  have hcf1 : cf ≤ 1 := by rw [hcf, slc]; nlinarith
  set B := badSet G n d Ω ∪ badSet G n d Ω' with hB
  set Bsz : ℝ := 4 * n / (m ^ 2 * c₁ ^ 2) + 4 * n / (m ^ 2 * cf ^ 2) with hBsz
  have hbad : ∀ (Ω₀ : Finset V) (c₀ : ℝ), 0 < c₀ → c₀ * n ≤ #Ω₀ →
      (#(badSet G n d Ω₀) : ℝ) ≤ 4 * n / (m ^ 2 * c₀ ^ 2) := by
    intro Ω₀ c₀ hc₀ hΩ₀
    have hne : Ω₀.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < #Ω₀ := lt_of_lt_of_le (by positivity) hΩ₀
      exact_mod_cast this
    refine (card_badSet_le h hP hn hd hne).trans ?_
    have h2 : (c₀ * n) ^ 2 ≤ (#Ω₀ : ℝ) ^ 2 := by gcongr
    calc 4 * (n : ℝ) ^ 3 / (m ^ 2 * (#Ω₀ : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 3 / (m ^ 2 * (c₀ * n) ^ 2) := by
          gcongr
      _ = 4 * n / (m ^ 2 * c₀ ^ 2) := by field_simp
  have hBsz' : (#B : ℝ) ≤ Bsz := by
    have h1 : (#B : ℝ) ≤ #(badSet G n d Ω) + #(badSet G n d Ω') := by
      exact_mod_cast card_union_le _ _
    have h2 := hbad Ω c₁ hc₁ hΩ
    have h3 := hbad Ω' cf hcf0 hΩ'1
    linarith
  have hBsz0 : 0 < Bsz := by
    rw [hBsz]
    have hm2 : 0 < m ^ 2 := pow_pos hm0 2
    exact add_pos (div_pos (by positivity) (mul_pos hm2 (pow_pos hc₁ 2)))
      (div_pos (by positivity) (mul_pos hm2 (pow_pos hcf0 2)))
  -- the chain
  obtain ⟨W, A, hW, hV, hA⟩ := slChain h hP hn hd DL DH hFL hFH hc hc1 hcA hcc hc₁ hc₁1 hΩ hP1
    hQk hτH1 hLH hvs0 (lt_of_le_of_lt hvsHi' hvsn) (B := B) (Bsz := Bsz) subset_union_left hBsz'
    hBsz0 (vl := vsLo * (τL / τH)) (mul_pos hvsLo0 (div_pos hτL0 hτH0)) (by gcongr) hf₀ hβ hI W1 W2 W3 W4 W5
  obtain ⟨hv1W, hv2W, heW, hBW⟩ := hW
  -- Lemma 10.9
  have hslH1 : 1 ≤ slH C₀ CR c P Q J := slH_ge_one (by linarith) hCR0 hk0 hk1 hP1 hQ0.le hJ1
  have hHH : kH C₀ CR * (1 + P) * (Hpt + Hpr) ≤ slH C₀ CR c P Q J :=
    slH_ge (by linarith) hCR0 (by linarith) hHpt_le hHpr_le
  have hC₁ : 1 ≤ slC₁ CR c J := slC₁_ge_one hCR0
  have hdvσ : d * vs * σ ^ 2 = δ * ((n : ℝ) / d) ^ 2 := by rw [hvsdef]; field_simp
  obtain ⟨Dd, hDd, hvis⟩ := finish h hP hn hd hn2 (DY.map (nbhdPair G)) (Ω := Ω') (c₁ := cf)
    (H := slH C₀ CR c P Q J) (C₁ := slC₁ CR c J) (σ := σ) (δ := δ) (v := vs) (c₅ := 1) hcf0 hcf1 hΩ'1
    hslH1 hC₁ hσ0 hδ le_rfl hΩ'2 (fun x => (hFhi x).trans (by gcongr)) ξ hξ0
    (fun x y => (hξH x y).trans hHH) (hξ1.trans (by gcongr)) (hξ2.trans (by gcongr))
    (fun x y hxy => (hFpair x y hxy).trans (by
      have : 4 + h₀ * (1 + 2 * CR) ≤ slC₁ CR c J := by
        unfold slC₁
        have := mul_le_mul_of_nonneg_left hh₀_le (by linarith : (0 : ℝ) ≤ 1 + 2 * CR)
        linarith
      gcongr))
    hvs0 (by rw [hdvσ, one_mul]) (by rw [hdvσ, one_mul])
    (le_trans (by gcongr) hdv) (le_trans hmdv (by gcongr))
    (le_trans hH3 (by gcongr)) hH4 W hv1W hv2W heW
    (le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left subset_union_right)) hBW)
    hK hlog hV hFvis
  refine ⟨Dd, hDd, fun T hT => ?_⟩
  obtain ⟨S', hS', hvS⟩ := hvis T hT
  refine ⟨S', ?_, hvS⟩
  have h1 : (#S' : ℝ) ≤ #A + 2 * (3 * b + 1) := by exact_mod_cast hS'
  have h2 : Real.log (n / (d * vs)) ≤ Real.log (n / (d * vsLo)) := by
    apply Real.log_le_log (by positivity)
    have : 0 < (d : ℝ) * vsLo := mul_pos hdR hvsLo0
    gcongr
  have hBs : (0 : ℝ) ≤ 3 * b + ⌈4 * (Real.exp 1 * f₀) /
      (keepC (k / 2) * k ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b := by positivity
  have h3 : (#A : ℝ) ≤ (Real.log (n / (d * vsLo)) + Real.log (τH / τL) + 3) *
      (3 * b + ⌈4 * (Real.exp 1 * f₀) / (keepC (k / 2) * k ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b) :=
    hA.trans (by gcongr)
  linarith

end Final

end WLUpper
