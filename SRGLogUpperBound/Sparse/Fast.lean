/-
# Proposition 10.4 (fast growth)

In the balanced range `m²/b₀ ≤ κ ≤ b₀m²` with `m^{1/12} < R ≤ m^{1-ε}`, the factor of
`fast_factor` (`F = N(U)` for a sample `U` of the size-weighted growth process, `u ∈ [R, K(γ+1)R]`)
satisfies (F1)–(F4) of Lemma 9.2 with `I = 25`, `H = E = X = O(log n)` and `ρ = min(ε,1)/400`.
Lemma 9.2 gives a distribution with inclusion ratios `polylog(n) ≤ m^{3/4}`, which is
`δ`-admissible with constants `(C, 1/4)` (`fastBalancedAdm`).

`balancedAdm_of_slow`: Proposition 10.1 from this and the slow-growth case `SlowBalancedAdm ε`
(`R > m^{1-ε}`, proved for `ε = 1/1000` in `SlowMain.lean`).
-/
import SRGLogUpperBound.Sparse.FastFactor
import SRGLogUpperBound.Sparse.SmallExcess

open Finset

namespace WLUpper

/-- **Proposition 10.4** (fast growth), in the form used for Proposition 10.1. -/
def FastBalancedAdm (ε : ℝ) : Prop :=
  ∀ C₀ b₀ : ℝ, 8 ≤ C₀ → 1 ≤ b₀ → ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ K : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ m : ℕ) (m' R' : ℝ), SparseRange G n d ℓ μ m → SparsePair G n d ℓ μ m' R' C₀ →
      m' ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n → (d : ℝ) ^ 2 / n ≤ b₀ * m' ^ 2 →
      m' ^ ((1 : ℝ) / 12) < R' → R' ≤ m' ^ (1 - ε) → N₀ ≤ n →
      ∃ D : Distr V, AdmDistr G n d δ C (1 / 4) m' R' D ∧
        ∀ T, 0 < D.w T → ∃ S : Finset V, #S ≤ K * (Nat.log 2 n + 1) ∧ Vis G S T

/-- `⌊log₂ n⌋ + 1 ≤ (3/c) nᶜ` for `0 < c ≤ 1`. -/
theorem lg_le_rpow {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n + 1 : ℝ) ≤ 3 / c * (n : ℝ) ^ c := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have : ((2 : ℕ) : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h3 : Real.log n ≤ (n : ℝ) ^ c / c := Real.log_le_rpow_div (by positivity) hc
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow hnR hc.le
  have h5 : (Nat.log 2 n : ℝ) ≤ 2 * ((n : ℝ) ^ c / c) := by
    have : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (n : ℝ) ^ c / c := by
      have h0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
      nlinarith
    linarith
  have h6 : (n : ℝ) ^ c ≤ (n : ℝ) ^ c / c := by
    rw [le_div_iff₀ hc]; nlinarith
  calc (Nat.log 2 n + 1 : ℝ) ≤ 2 * ((n : ℝ) ^ c / c) + (n : ℝ) ^ c / c := by linarith
    _ = 3 / c * (n : ℝ) ^ c := by ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### The parameters in the fast regime -/

omit [DecidableEq V] in
/-- `γ ≥ m^ε/(b₀C₀)`, `γ ≤ b₀C₀m/R`, `γ ≤ n`, `R m^ε ≤ m`. -/
theorem fast_param (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    {b₀ ε : ℝ} (hε : 0 < ε) (hκlo : m ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n)
    (hκhi : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2) (hRε : R ≤ m ^ (1 - ε)) :
    m ^ ε / (b₀ * C₀) ≤ gam n d ∧ gam n d ≤ b₀ * C₀ * m / R ∧ gam n d ≤ n ∧ R * m ^ ε ≤ m ∧
      R ≤ m := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hm0 : 0 < m := by linarith
  have hb₀ : 0 < b₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg m]
  have hRmε : R * m ^ ε ≤ m := by
    have : m ^ (1 - ε) * m ^ ε = m := by rw [← Real.rpow_add hm0]; simp
    calc R * m ^ ε ≤ m ^ (1 - ε) * m ^ ε :=
          mul_le_mul_of_nonneg_right hRε (Real.rpow_nonneg hm0.le _)
      _ = m := this
  have hmε1 : 1 ≤ m ^ ε := Real.one_le_rpow hm1 hε.le
  have hRm : R ≤ m := by
    have := mul_le_mul_of_nonneg_left hmε1 (by linarith : (0 : ℝ) ≤ R)
    linarith
  have hdnlo : 1 / (C₀ * m * R) ≤ (d : ℝ) / n := by
    have := hP.s3_lo
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < C₀)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hdnhi : (d : ℝ) / n ≤ C₀ / (m * R) := by
    have := hP.s3_hi
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hgam : gam n d = (d : ℝ) ^ 2 / n * ((d : ℝ) / n) := by
    unfold gam; field_simp
  refine ⟨?_, ?_, ?_, hRmε, hRm⟩
  · rw [hgam]
    have e1 : m ^ 2 / b₀ * (1 / (C₀ * m * R)) = m / (b₀ * C₀ * R) := by field_simp
    calc m ^ ε / (b₀ * C₀) ≤ m / (b₀ * C₀ * R) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have e : m ^ ε * (b₀ * C₀ * R) = b₀ * C₀ * (R * m ^ ε) := by ring
          rw [e, mul_comm m]
          exact mul_le_mul_of_nonneg_left hRmε (by positivity)
      _ = m ^ 2 / b₀ * (1 / (C₀ * m * R)) := e1.symm
      _ ≤ (d : ℝ) ^ 2 / n * ((d : ℝ) / n) := mul_le_mul hκlo hdnlo (by positivity) (by positivity)
  · rw [hgam]
    calc (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ≤ b₀ * m ^ 2 * (C₀ / (m * R)) :=
          mul_le_mul hκhi hdnhi (by positivity) (by positivity)
      _ = b₀ * C₀ * m / R := by field_simp
  · unfold gam
    rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    have : (d : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hdR.le this 3
    nlinarith

omit [DecidableEq V] in
/-- The hypotheses of the process, and the stopping time. -/
theorem fast_hyp_of (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {b₀ K ε : ℝ} (hε : 0 < ε) (hκhi : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2)
    (hK : K = 8 * (1 + cE C₀ b₀)) (hγ : m ^ ε / (b₀ * C₀) ≤ gam n d) (hRm : R * m ^ ε ≤ m)
    (h1 : b₀ * C₀ * K ≤ m ^ (ε / 2)) (h2 : 24 * C₀ ≤ m ^ ε) :
    FastHyp G n d ℓ μ m R C₀ b₀ K ∧ m ^ (ε / 2) ≤ gam n d / K := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hm0 : 0 < m := by linarith
  have hcE : 0 ≤ cE C₀ b₀ := by
    unfold cE
    have hb₀ : 0 ≤ b₀ := by
      have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
      by_contra hc; push Not at hc
      nlinarith [sq_nonneg m]
    positivity
  have hK8 : 8 ≤ K := by rw [hK]; linarith
  have hb₀1 : 0 < b₀ * C₀ := by
    have h0 : 0 < (d : ℝ) ^ 2 / n := by positivity
    have : 0 < b₀ := by
      by_contra hc; push Not at hc
      nlinarith [sq_nonneg m]
    positivity
  have hmε2 : 0 ≤ m ^ (ε / 2) := Real.rpow_nonneg hm0.le _
  have hmεsq : m ^ ε = m ^ (ε / 2) * m ^ (ε / 2) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have hγK : K * m ^ (ε / 2) ≤ gam n d := by
    refine le_trans ?_ hγ
    rw [le_div_iff₀ hb₀1, hmεsq]
    nlinarith
  have hmε2' : 1 ≤ m ^ (ε / 2) := Real.one_le_rpow hm1 (by linarith)
  have hKγ : K ≤ gam n d := by nlinarith
  have hRle : 8 * (R * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) ≤ d := by
    have e : 8 * (R * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) =
        8 * (1 + 2 * R) * (R * ((d : ℝ) / n)) * d := by field_simp
    rw [e]
    have hRdn : R * ((d : ℝ) / n) ≤ C₀ / m := by rw [← mul_div_assoc]; exact hRd
    have hRC : 24 * R * (R * ((d : ℝ) / n)) ≤ 1 := by
      calc 24 * R * (R * ((d : ℝ) / n)) ≤ 24 * R * (C₀ / m) := by gcongr
        _ = 24 * C₀ * (R / m) := by ring
        _ ≤ m ^ ε * (R / m) := by gcongr
        _ = R * m ^ ε / m := by ring
        _ ≤ m / m := by gcongr
        _ = 1 := div_self hm0.ne'
    have h0 : 0 ≤ R * ((d : ℝ) / n) := by positivity
    have h8 : 8 * (1 + 2 * R) ≤ 24 * R := by linarith
    calc 8 * (1 + 2 * R) * (R * ((d : ℝ) / n)) * d ≤ 24 * R * (R * ((d : ℝ) / n)) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 h0) hdR.le
      _ ≤ 1 * d := by gcongr
      _ = d := one_mul _
  refine ⟨⟨h, hP, hn, hd, hκhi, hKγ, by rw [hK], hRle⟩, ?_⟩
  rw [le_div_iff₀ (by linarith)]; linarith

/-- The number of levels. -/
theorem fast_lev {K : ℝ} (hK : 0 < K) (hγ : gam n d ≤ n) (hn : 0 < n) :
    K * (gam n d + 1) < 2 ^ (Nat.log 2 n + ⌈4 * K⌉₊) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (n : ℝ) < 2 * 2 ^ Nat.log 2 n := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast this
    rw [pow_succ] at this; linarith
  have hc1 : 4 * K < 2 ^ ⌈4 * K⌉₊ := by
    have h1' : 4 * K ≤ ⌈4 * K⌉₊ := Nat.le_ceil _
    have h2' : ((⌈4 * K⌉₊ : ℕ) : ℝ) < 2 ^ ⌈4 * K⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  rw [pow_add]
  have hp : (0 : ℝ) < 2 ^ Nat.log 2 n := by positivity
  calc K * (gam n d + 1) ≤ K * (n + 1) := by gcongr
    _ ≤ K * (2 * n) := by gcongr; linarith
    _ < K * (2 * (2 * 2 ^ Nat.log 2 n)) := by gcongr
    _ = 2 ^ Nat.log 2 n * (4 * K) := by ring
    _ < 2 ^ Nat.log 2 n * 2 ^ ⌈4 * K⌉₊ := by gcongr

/-! ### (F2)–(F4) -/

/-- **(F2)** from the concentration of `fast_factor`. -/
theorem fast_F2_of (hn : 0 < n) (hd : 0 < d) (hR1 : 1 ≤ R) {F : FDist (St V)} {u X ρ A B : ℝ}
    (_hρ : 0 < ρ)
    (hF2 : ∀ (S : Finset V) (ε : ℝ), S.Nonempty →
        A * Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) ≤
          ε * ((d : ℝ) / n * #S) →
        B ≤ ε → 1 - 4 * ε ≤ F.prob fun f => (d : ℝ) * u / n * #S / 2 ≤ #(S ∩ f.1) ∧
          (#(S ∩ f.1) : ℝ) ≤ 3 * ((d : ℝ) * u / n) * #S)
    (hA : A ≤ X) (hA0 : 0 ≤ A) (hB : B ≤ 1 / 10000)
    (hX : X ^ 2 * (3 * (n : ℝ) ^ (-(ρ / 2))) ≤ (1 / 10000) ^ 2)
    (hnd : (n : ℝ) ^ ρ ≤ (n : ℝ) / d) :
    ∀ S : Finset V, ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S →
      R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) →
      1 - 1 / (100 * ((25 : ℕ) : ℝ)) ≤ F.prob fun f => (d : ℝ) * u / n * #S / 2 ≤ #(S ∩ f.1) ∧
        (#(S ∩ f.1) : ℝ) ≤ 3 * ((d : ℝ) * u / n) * #S := by
  intro S hS1 hS2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set a : ℝ := (d : ℝ) / n * #S with ha
  have hρ2 : (n : ℝ) ^ (ρ / 2) ≤ a := by
    refine le_trans ?_ hS1
    have := Real.rpow_le_rpow (Real.rpow_nonneg hnR.le _) hnd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hnR.le, show ρ * (1 / 2) = ρ / 2 by ring] at this
  have hna : 0 < (n : ℝ) ^ (ρ / 2) := Real.rpow_pos_of_pos hnR _
  have ha0 : 0 < a := lt_of_lt_of_le hna hρ2
  have hS0 : (0 : ℝ) < #S := by
    by_contra hc; push Not at hc
    have : a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hSne : S.Nonempty := card_pos.1 (by exact_mod_cast hS0)
  have hνS := nu_nonneg (G := G) S
  have hneg : (n : ℝ) ^ (-ρ / 2) = (n : ℝ) ^ (-(ρ / 2)) := by ring_nf
  have hq : X ^ 2 * (1 / a + 2 * R * nu G S) ≤ (1 / 10000) ^ 2 := by
    have e1 : 1 / a ≤ (n : ℝ) ^ (-(ρ / 2)) := by
      rw [Real.rpow_neg hnR.le, ← one_div]
      exact one_div_le_one_div_of_le hna hρ2
    have e2 : 2 * R * nu G S ≤ 2 * (n : ℝ) ^ (-(ρ / 2)) := by
      have : R * nu G S ≤ R ^ 2 * nu G S := by
        apply mul_le_mul_of_nonneg_right _ hνS; nlinarith
      rw [← hneg]; linarith
    have hX2 : 0 ≤ X ^ 2 := sq_nonneg _
    calc X ^ 2 * (1 / a + 2 * R * nu G S) ≤ X ^ 2 * (3 * (n : ℝ) ^ (-(ρ / 2))) := by
          gcongr; linarith
      _ ≤ (1 / 10000) ^ 2 := hX
  have hdev : A * Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) ≤
      1 / 10000 * ((d : ℝ) / n * #S) := by
    rw [← ha]
    have eV : a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S = a ^ 2 * (1 / a + 2 * R * nu G S) := by
      rw [ha]; unfold nu; field_simp
    rw [eV]
    have hX0 : 0 ≤ X := hA0.trans hA
    have hsq : X * Real.sqrt (a ^ 2 * (1 / a + 2 * R * nu G S)) ≤ 1 / 10000 * a := by
      rw [← Real.sqrt_sq hX0, ← Real.sqrt_mul (sq_nonneg _),
        show 1 / 10000 * a = Real.sqrt ((1 / 10000 * a) ^ 2) from
          (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have e : X ^ 2 * (a ^ 2 * (1 / a + 2 * R * nu G S)) =
          a ^ 2 * (X ^ 2 * (1 / a + 2 * R * nu G S)) := by ring
      rw [e]
      calc a ^ 2 * (X ^ 2 * (1 / a + 2 * R * nu G S)) ≤ a ^ 2 * (1 / 10000) ^ 2 :=
            mul_le_mul_of_nonneg_left hq (sq_nonneg a)
        _ = (1 / 10000 * a) ^ 2 := by ring
    exact le_trans (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)) hsq
  have := hF2 S (1 / 10000) hSne hdev hB
  refine le_trans (le_of_eq ?_) this
  norm_num

/-- **(F3)**, as an inequality of real numbers. -/
theorem fast_F3_of {N R m C₀ u X ρ c₀ e dn : ℝ} (hN : 1 ≤ N) (hR1 : 1 ≤ R) (hm : 0 < m)
    (hC₀ : 1 ≤ C₀) (hRu : R ≤ u) (hdn : 0 ≤ dn) (hRdn : R * dn ≤ C₀ / m)
    (hRm : R / m ≤ N ^ (-e)) (hX0 : 0 ≤ X) (hX : X ^ 25 ≤ N ^ (25 * c₀))
    (h5 : (10000 : ℝ) ^ 25 * (C₀ + 1) ≤ N ^ ρ) (hexp : 25 * c₀ - e + ρ ≤ -ρ) :
    R ^ 2 * (400 * ((25 : ℕ) : ℝ) * X) ^ 25 * (dn + 1 / (m * u)) ≤ N ^ (-ρ) := by
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < u := by linarith
  have hpow : ∀ a b : ℝ, N ^ (a + b) = N ^ a * N ^ b := fun a b => Real.rpow_add hN0 a b
  have e1 : R ^ 2 * (dn + 1 / (m * u)) ≤ (C₀ + 1) * (R / m) := by
    have a1 : R ^ 2 * dn ≤ C₀ * (R / m) := by
      calc R ^ 2 * dn = R * (R * dn) := by ring
        _ ≤ R * (C₀ / m) := by gcongr
        _ = C₀ * (R / m) := by ring
    have a2 : R ^ 2 * (1 / (m * u)) ≤ R / m := by
      rw [show R ^ 2 * (1 / (m * u)) = R / m * (R / u) by field_simp]
      have : R / u ≤ 1 := (div_le_one hu0).2 hRu
      have : 0 ≤ R / m := by positivity
      nlinarith
    rw [mul_add]; linarith
  have e2 : (400 * ((25 : ℕ) : ℝ) * X) ^ 25 ≤ 10000 ^ 25 * N ^ (25 * c₀) := by
    rw [show (400 * ((25 : ℕ) : ℝ) * X) ^ 25 = (10000 : ℝ) ^ 25 * X ^ 25 by push_cast; ring]
    gcongr
  have e3 : N ^ (25 * c₀) * N ^ (-e) * N ^ ρ ≤ N ^ (-ρ) := by
    rw [← hpow, ← hpow]
    exact Real.rpow_le_rpow_of_exponent_le hN hexp
  have hc : 0 ≤ (C₀ + 1) * (R / m) := by positivity
  have hP : 0 ≤ (400 * ((25 : ℕ) : ℝ) * X) ^ 25 := by positivity
  calc R ^ 2 * (400 * ((25 : ℕ) : ℝ) * X) ^ 25 * (dn + 1 / (m * u)) =
        (400 * ((25 : ℕ) : ℝ) * X) ^ 25 * (R ^ 2 * (dn + 1 / (m * u))) := by ring
    _ ≤ (10000 ^ 25 * N ^ (25 * c₀)) * ((C₀ + 1) * N ^ (-e)) := by
        exact mul_le_mul e2 (e1.trans (mul_le_mul_of_nonneg_left hRm (by linarith)))
          (by positivity) (by positivity)
    _ = (10000 ^ 25 * (C₀ + 1)) * (N ^ (25 * c₀) * N ^ (-e)) := by ring
    _ ≤ N ^ ρ * (N ^ (25 * c₀) * N ^ (-e)) := by gcongr
    _ = N ^ (25 * c₀) * N ^ (-e) * N ^ ρ := by ring
    _ ≤ N ^ (-ρ) := e3

/-- `τ = du/n ≤ KC₀(b₀C₀ + 1)/R`. -/
theorem fast_tau {d n u K γ b₀ C₀ m R : ℝ} (hd : 0 ≤ d) (hn : 0 < n) (hK : 0 ≤ K) (hR : 0 < R)
    (hm : 0 < m) (hb : 0 ≤ b₀ * C₀) (_hγ0 : 0 ≤ γ) (huK : u ≤ K * (γ + 1) * R)
    (hγ : γ ≤ b₀ * C₀ * m / R) (hRd : R * (d / n) ≤ C₀ / m) (hRm : R ≤ m) :
    d * u / n ≤ K * C₀ * (b₀ * C₀ + 1) / R := by
  have hdn : 0 ≤ d / n := by positivity
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ R * (d / n) := by positivity
    have : 0 ≤ C₀ / m := le_trans this hRd
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hm)
  calc d * u / n = u * (d / n) := by ring
    _ ≤ K * (γ + 1) * R * (d / n) := by gcongr
    _ = K * (γ + 1) * (R * (d / n)) := by ring
    _ ≤ K * (b₀ * C₀ * m / R + 1) * (C₀ / m) := by gcongr
    _ = K * C₀ * (b₀ * C₀ / R + 1 / m) := by field_simp
    _ ≤ K * C₀ * (b₀ * C₀ / R + 1 / R) := by gcongr
    _ = K * C₀ * (b₀ * C₀ + 1) / R := by ring

/-- **(F4)**. -/
theorem fast_F4_of {N τ A R m b₀ κ ρ : ℝ} (hN : 1 ≤ N) (hτ0 : 0 ≤ τ) (hA0 : 0 ≤ A) (hR : 0 < R)
    (hm : 0 < m) (hτ : τ ≤ A / R) (hRN : N ^ (1 / 120 : ℝ) ≤ R) (hA : A ≤ N ^ (1 / 200 : ℝ))
    (hρ : ρ ≤ 1 / 400) (hκ : κ ≤ b₀ * m ^ 2) (hmR : m ^ ((1 : ℝ) / 12) < R)
    (hmN : N ^ (1 / 10 : ℝ) ≤ m) (hbA : b₀ * A ^ 25 ≤ N ^ (1 / 240 : ℝ)) (hb₀ : 0 ≤ b₀) :
    τ ≤ N ^ (-ρ) ∧ κ * τ ^ 25 ≤ N ^ (-ρ) := by
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a b : ℝ, N ^ (a + b) = N ^ a * N ^ b := fun a b => Real.rpow_add hN0 a b
  have hnpos : ∀ a : ℝ, 0 < N ^ a := fun a => Real.rpow_pos_of_pos hN0 a
  constructor
  · refine hτ.trans ?_
    rw [div_le_iff₀ hR]
    calc A ≤ N ^ (1 / 200 : ℝ) := hA
      _ = N ^ (-ρ) * N ^ (1 / 200 + ρ) := by rw [← hpow]; ring_nf
      _ ≤ N ^ (-ρ) * N ^ (1 / 120 : ℝ) := by
          gcongr
          linarith
      _ ≤ N ^ (-ρ) * R := by gcongr
  · have hτ25 : τ ^ 25 ≤ (A / R) ^ 25 := pow_le_pow_left₀ hτ0 hτ 25
    have hR25 : m ^ ((25 : ℝ) / 12) ≤ R ^ 25 := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) hmR.le 25
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hm.le, show (1 : ℝ) / 12 * ((25 : ℕ) : ℝ) =
        25 / 12 by norm_num] at this
    have hm12 : m ^ (2 : ℝ) / m ^ ((25 : ℝ) / 12) = m ^ (-(1 : ℝ) / 12) := by
      rw [← Real.rpow_sub hm]; norm_num
    have hm12' : m ^ (-(1 : ℝ) / 12) ≤ N ^ (-(1 / 120 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos (hnpos _) hmN (by norm_num : -(1 : ℝ) / 12 ≤ 0)
      rwa [← Real.rpow_mul hN0.le, show (1 / 10 : ℝ) * (-(1 : ℝ) / 12) = -(1 / 120) by norm_num]
        at this
    calc κ * τ ^ 25 ≤ b₀ * m ^ 2 * (A / R) ^ 25 := by
          refine mul_le_mul hκ hτ25 (by positivity) (by positivity)
      _ = b₀ * A ^ 25 * (m ^ (2 : ℝ) / R ^ 25) := by
          rw [Real.rpow_two]; field_simp
      _ ≤ b₀ * A ^ 25 * (m ^ (2 : ℝ) / m ^ ((25 : ℝ) / 12)) := by
          gcongr
      _ = b₀ * A ^ 25 * m ^ (-(1 : ℝ) / 12) := by rw [hm12]
      _ ≤ b₀ * A ^ 25 * N ^ (-(1 / 120 : ℝ)) := by gcongr
      _ ≤ N ^ (1 / 240 : ℝ) * N ^ (-(1 / 120 : ℝ)) := by gcongr
      _ = N ^ (-(1 / 240 : ℝ)) := by rw [← hpow]; norm_num
      _ ≤ N ^ (-ρ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-! ### The admissible distribution -/

/-- The output of Lemma 9.2 with `I = 25`, `H = E = X` is admissible with constants
`(C, 1/4)` once `2C¹³X^k ≤ m^{3/4}` for `k ≤ 349`. -/
theorem fast_adm_of (hn2 : 2 ≤ n) (hd : 0 < d) {δ C Kr X u ρ : ℝ} (hC1 : 1 ≤ C) (hδ : 0 < δ)
    (hR1 : 1 ≤ R) (hRu : R ≤ u) (hρ : 0 < ρ) (h9 : 2 * C / ρ ≤ (n : ℝ) ^ (ρ / 2))
    (hX1 : 1 ≤ X) (hpoly : ∀ k : ℕ, k ≤ 349 → 2 * C ^ 13 * X ^ k ≤ m ^ (1 - 1 / 4 : ℝ))
    {D : FDist (St V)}
    (hDsupp : D.AllSupp fun st => Vis G st.2 st.1 ∧ (#st.2 : ℝ) ≤ Kr * (Nat.log 2 n + 1) ∧
      δ / C * ((n : ℝ) / d) ^ 2 ≤ #st.1 ∧ (#st.1 : ℝ) ≤ C * δ * ((n : ℝ) / d) ^ 2 ∧
      R ^ 2 * nu G st.1 ≤ C * (n : ℝ) ^ (-ρ))
    (hDincl : ∀ x, incl D x ≤ C * (C * X ^ 25) ^ 12 * X ^ 25 * (δ / ((d : ℝ) ^ 2 / n)))
    (hDincl2 : ∀ x y, G.Adj x y → incl2 D x y ≤ C * (C * X ^ 25) ^ 12 * X ^ (2 * 25 - 1) *
      (1 + R / u) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2) :
    ∃ D' : Distr V, AdmDistr G n d δ C (1 / 4) m R D' ∧
      ∀ T, 0 < D'.w T → ∃ S : Finset V, #S ≤ ⌈Kr⌉₊ * (Nat.log 2 n + 1) ∧ Vis G S T := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : ∀ a b : ℝ, (n : ℝ) ^ (a + b) = (n : ℝ) ^ a * (n : ℝ) ^ b :=
    fun a b => Real.rpow_add hnR a b
  have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hκ0 : 0 ≤ δ / ((d : ℝ) ^ 2 / n) := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hu0 : 0 < u := by linarith
  refine ⟨FDist.toDistr (D.map Prod.fst), ⟨fun T hT => ?_, fun x => ?_, fun x y hxy => ?_⟩,
    fun T hT => ?_⟩
  · -- (A1), (A2)
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨-, -, hlo, hhi, hν⟩ := hDsupp st hst
    have hT0 : 0 < (#st.1 : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hνdef : (eST G st.1 st.1 : ℝ) / (#st.1 : ℝ) ^ 2 = nu G st.1 := rfl
    have hn30 : (n : ℝ) ^ (-ρ) ≤ 1 := by
      rw [Real.rpow_neg hnR.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 hρ.le)
    refine ⟨card_pos.1 (by exact_mod_cast hT0), hlo, hhi, ?_, ?_⟩
    · rw [hνdef]
      have := mul_le_mul_of_nonneg_left hn30 hC0
      linarith
    · rw [hνdef, le_div_iff₀ hlog0]
      have hν0 := nu_nonneg (G := G) st.1
      have hRν : R * nu G st.1 ≤ R ^ 2 * nu G st.1 := by
        apply mul_le_mul_of_nonneg_right _ hν0; nlinarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (ρ / 2) / (ρ / 2) :=
        Real.log_le_rpow_div hnR.le (by positivity)
      have e : (n : ℝ) ^ (-ρ) * (n : ℝ) ^ (ρ / 2) = (n : ℝ) ^ (-(ρ / 2)) := by
        rw [← hpow]; ring_nf
      have hnρ : 0 < (n : ℝ) ^ (ρ / 2) := Real.rpow_pos_of_pos hnR _
      calc R * nu G st.1 * Real.log n ≤ C * (n : ℝ) ^ (-ρ) * ((n : ℝ) ^ (ρ / 2) / (ρ / 2)) :=
            mul_le_mul (hRν.trans hν) hlog hlog0.le (by positivity)
        _ = 2 * C / ρ * ((n : ℝ) ^ (-ρ) * (n : ℝ) ^ (ρ / 2)) := by field_simp
        _ = 2 * C / ρ * (n : ℝ) ^ (-(ρ / 2)) := by rw [e]
        _ ≤ (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-(ρ / 2)) := by gcongr
        _ = 1 := by rw [← hpow]; simp
  · -- (A3), vertices
    rw [toDistr_pr, FDist.prob_map]
    refine (hDincl x).trans ?_
    have e : C * (C * X ^ 25) ^ 12 * X ^ 25 = C ^ 13 * X ^ 325 := by ring
    rw [e]
    have := hpoly 325 (by norm_num)
    have hX0 : 0 ≤ C ^ 13 * X ^ 325 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hκ0
  · -- (A3), edges
    rw [toDistr_pr, FDist.prob_map]
    refine (hDincl2 x y hxy).trans ?_
    have hRu' : 1 + R / u ≤ 2 := by
      have : R / u ≤ 1 := (div_le_one hu0).2 hRu
      linarith
    have e : C * (C * X ^ 25) ^ 12 * X ^ (2 * 25 - 1) = C ^ 13 * X ^ 349 := by
      norm_num; ring
    rw [e]
    have := hpoly 349 le_rfl
    have hX0 : 0 ≤ C ^ 13 * X ^ 349 := by positivity
    have hκ2 : 0 ≤ (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := sq_nonneg _
    calc C ^ 13 * X ^ 349 * (1 + R / u) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 ≤
          C ^ 13 * X ^ 349 * 2 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by gcongr
      _ = 2 * C ^ 13 * X ^ 349 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
      _ ≤ m ^ (1 - 1 / 4 : ℝ) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by gcongr
  · -- visibility
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨hvis, hcard, -⟩ := hDsupp st hst
    refine ⟨st.2, ?_, hvis⟩
    have h1' : (#st.2 : ℝ) ≤ ⌈Kr⌉₊ * (Nat.log 2 n + 1) :=
      hcard.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil Kr) (by positivity))
    exact_mod_cast h1'

/-! ### Proposition 10.4 -/

set_option maxHeartbeats 8000000 in
open Classical in
/-- **Proposition 10.4** (fast growth). -/
theorem fastBalancedAdm {ε : ℝ} (hε : 0 < ε) : FastBalancedAdm ε := by
  intro C₀ b₀ hC₀8 hb₀
  have hC₀ : 1 ≤ C₀ := by linarith
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := hε' ▸ lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := hε' ▸ min_le_right _ _
  have hε'ε : ε' ≤ ε := hε' ▸ min_le_left _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ε' / 400 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 400 := by rw [hρ]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * (1 + cE C₀ b₀) := ⟨_, rfl⟩
  have hcE : 0 ≤ cE C₀ b₀ := by unfold cE; positivity
  have hK8 : 8 ≤ K := by rw [hK]; linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = lamF C₀ b₀ K := ⟨_, rfl⟩
  have hΛ6 : 6 ≤ Λ := by
    rw [hΛ]; unfold lamF
    have : 0 ≤ 8 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * K ^ 3 := by positivity
    have : 0 ≤ 8 * C₀ ^ 2 * b₀ * (3 + 4 * C₀ ^ 2) := by positivity
    linarith
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈2 / ε'⌉₊ := ⟨_, rfl⟩
  have hk₀ε : 2 / ε' ≤ k₀ := hk₀ ▸ Nat.le_ceil _
  have hk₀1 : 1 ≤ k₀ := by
    have : (1 : ℝ) ≤ k₀ := le_trans (by rw [le_div_iff₀ hε'0]; linarith) hk₀ε
    exact_mod_cast this
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, c₁ = ⌈4 * K⌉₊ := ⟨_, rfl⟩
  obtain ⟨Xc, hXcdef⟩ : ∃ Xc : ℝ, Xc = 2 ^ (k₀ + 1) * Λ ^ (k₀ + 1) * k₀ * (1 + c₁) := ⟨_, rfl⟩
  have hXc : 1 ≤ Xc := by
    rw [hXcdef]
    have h1 : (1 : ℝ) ≤ 2 ^ (k₀ + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Λ ^ (k₀ + 1) := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀1
    have h4 : (1 : ℝ) ≤ 1 + c₁ := by have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _; linarith
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity)) h3 zero_le_one
      (by positivity)) h4 zero_le_one (by positivity)
    simpa using this
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = ρ / 1000 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨C, Kr, hC1, hKr, hrec⟩ := recursion 25 (by norm_num) hρ0 hC₀ (1 + 2 * k₀)
  refine ⟨C, hC1, fun δ hδ hδ1 => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hrec δ hδ hδ1
  obtain ⟨T0, hT0⟩ : ∃ T, T = ⌈(6 * Xc / c₀) ^ (1 / (c₀ / 2))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T, T = ⌈(b₀ * C₀ * K) ^ (1 / (ε' / 20))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = ⌈(24 * C₀) ^ (1 / (ε' / 10))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = ⌈((3 : ℝ) * 10 ^ 8) ^ (1 / (ρ / 4))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ T, T = ⌈(10 ^ 4 * (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5)) ^ (1 / ρ)⌉₊ :=
    ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ T, T = ⌈((10000 : ℝ) ^ 25 * (C₀ + 1)) ^ (1 / ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ T, T = ⌈(K * C₀ * (b₀ * C₀ + 1)) ^ (1 / (1 / 200 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ T, T = ⌈(b₀ * (K * C₀ * (b₀ * C₀ + 1)) ^ 25) ^ (1 / (1 / 240 : ℝ))⌉₊ :=
    ⟨_, rfl⟩
  obtain ⟨T8, hT8⟩ : ∃ T, T = ⌈(2 * C ^ 13) ^ (1 / (1 / 40 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T9, hT9⟩ : ∃ T, T = ⌈(2 * C / ρ) ^ (1 / (ρ / 2))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T10, hT10⟩ : ∃ T, T = ⌈C₀ ^ (1 / (1 / 20 : ℝ))⌉₊ := ⟨_, rfl⟩
  refine ⟨N₁ + T0 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 + T9 + T10 + 2, ⌈Kr⌉₊, ?_⟩
  intro V _ _ G _ n d ℓ μ m m' R H hP hκlo hκhi hR hRε hN₀
  /- ### Basic facts -/
  have hn : 0 < n := by have := H.half; omega
  have : Nonempty V := by rw [← Fintype.card_pos_iff, H.srg.card]; exact hn
  have hd : 0 < d := by have := H.mu_pos; have := H.mu_lt; omega
  have hdn : d ≤ n := by have := H.half; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hm1, -, hRd, hR2, hdn', hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hR1 := hP.R_ge
  have hm0 : 0 < m' := by linarith
  have hnpos : ∀ a : ℝ, 0 < (n : ℝ) ^ a := fun a => Real.rpow_pos_of_pos hnR a
  have hpow : ∀ a b : ℝ, (n : ℝ) ^ (a + b) = (n : ℝ) ^ a * (n : ℝ) ^ b :=
    fun a b => Real.rpow_add hnR a b
  have h0 : 6 * Xc / c₀ ≤ (n : ℝ) ^ (c₀ / 2) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h1 : b₀ * C₀ * K ≤ (n : ℝ) ^ (ε' / 20) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h2 : 24 * C₀ ≤ (n : ℝ) ^ (ε' / 10) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h3 : (3 : ℝ) * 10 ^ 8 ≤ (n : ℝ) ^ (ρ / 4) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h4 : 10 ^ 4 * (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) ≤ (n : ℝ) ^ ρ :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h5 : (10000 : ℝ) ^ 25 * (C₀ + 1) ≤ (n : ℝ) ^ ρ :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h6 : K * C₀ * (b₀ * C₀ + 1) ≤ (n : ℝ) ^ (1 / 200 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h7 : b₀ * (K * C₀ * (b₀ * C₀ + 1)) ^ 25 ≤ (n : ℝ) ^ (1 / 240 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h8 : 2 * C ^ 13 ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h9 : 2 * C / ρ ≤ (n : ℝ) ^ (ρ / 2) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have h10 : C₀ ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by positivity) (by omega)
  have hm10 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ m' := hP.m_ge
  /- ### The regime -/
  obtain ⟨hγlo, hγhi', hγn, hRmε, hRm⟩ := fast_param hP hn hd hdn hε hκlo hκhi hRε
  have hmε : (n : ℝ) ^ (ε' / 10) ≤ m' ^ ε := by
    have e1 : (n : ℝ) ^ (ε' / 10) ≤ (n : ℝ) ^ (ε / 10) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have e2 : (n : ℝ) ^ (ε / 10) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ ε := by
      rw [← Real.rpow_mul hnR.le]; ring_nf
    rw [e2] at e1
    exact e1.trans (Real.rpow_le_rpow (hnpos _).le hm10 hε.le)
  have hmε2 : (n : ℝ) ^ (ε' / 20) ≤ m' ^ (ε / 2) := by
    have e1 : (n : ℝ) ^ (ε' / 20) ≤ (n : ℝ) ^ (ε / 20) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have e2 : (n : ℝ) ^ (ε / 20) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hnR.le]; ring_nf
    rw [e2] at e1
    exact e1.trans (Real.rpow_le_rpow (hnpos _).le hm10 (by linarith))
  obtain ⟨FH, hγK⟩ := fast_hyp_of H.srg hP hn hd hε hκhi hK hγlo hRmε (h1.trans hmε2)
    (h2.trans hmε)
  have hR1' : 1 < R := by
    have : (1 : ℝ) ≤ m' ^ ((1 : ℝ) / 12) := Real.one_le_rpow hm1 (by norm_num)
    linarith
  have hstop : R ≤ (gam n d / K) ^ k₀ := by
    have e1 : (m' ^ (ε / 2)) ^ k₀ = m' ^ (ε / 2 * k₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    have hk : 1 ≤ ε / 2 * k₀ := by
      have : 2 / ε' ≤ k₀ := hk₀ε
      rw [div_le_iff₀ hε'0] at this
      have hk0' : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
      have : ε' * k₀ ≤ ε * k₀ := mul_le_mul_of_nonneg_right hε'ε hk0'
      linarith
    calc R ≤ m' := hRm
      _ = m' ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ m' ^ (ε / 2 * k₀) := Real.rpow_le_rpow_of_exponent_le hm1 hk
      _ = (m' ^ (ε / 2)) ^ k₀ := e1.symm
      _ ≤ (gam n d / K) ^ k₀ := pow_le_pow_left₀ (Real.rpow_nonneg hm0.le _) hγK k₀
  have hlev := fast_lev (show 0 < K by linarith) hγn hn
  rw [← hc₁] at hlev
  have hk₁1 : 1 ≤ Nat.log 2 n + c₁ := by
    have : 1 ≤ c₁ := by
      rw [hc₁]; exact Nat.one_le_iff_ne_zero.2 (by
        intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    omega
  obtain ⟨F, u, hRu, huK, hFvis, hF1, hF1', hF2⟩ := fast_factor FH hk₀1 hk₁1 hR1' hstop hlev
  rw [← hΛ] at hF1' hF2
  /- ### The ratio bound `X = O(log n)` -/
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = Xc * (Nat.log 2 n + 1) := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ Nat.log 2 n + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _; linarith
  have hX1 : 1 ≤ X := by rw [hXdef]; exact one_le_mul_of_one_le_of_one_le hXc hL1
  set k₁ := Nat.log 2 n + c₁ with hk₁
  have hk₁L : (k₀ : ℝ) * k₁ ≤ k₀ * ((1 + c₁) * (Nat.log 2 n + 1)) := by
    have : (k₁ : ℝ) ≤ (1 + c₁) * (Nat.log 2 n + 1) := by
      rw [hk₁]; push_cast
      have : (0 : ℝ) ≤ (c₁ : ℝ) * Nat.log 2 n := by positivity
      rw [show (1 + (c₁ : ℝ)) * (Nat.log 2 n + 1) = Nat.log 2 n + c₁ + (1 + c₁ * Nat.log 2 n) by
        ring]
      linarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hkk0 : (0 : ℝ) ≤ (k₀ : ℝ) * k₁ := by positivity
  have hXa : 2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) ≤ X := by
    rw [hXdef, hXcdef]
    have h2Λ : (1 : ℝ) ≤ Λ ^ (k₀ + 1) := one_le_pow₀ (by linarith)
    have hp : (0 : ℝ) ≤ 2 ^ (k₀ + 1) * (k₀ * ((1 + c₁) * (Nat.log 2 n + 1))) := by positivity
    calc 2 ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) ≤ 2 ^ (k₀ + 1) * (k₀ * ((1 + c₁) * (Nat.log 2 n + 1))) := by
          gcongr
      _ ≤ 2 ^ (k₀ + 1) * (k₀ * ((1 + c₁) * (Nat.log 2 n + 1))) * Λ ^ (k₀ + 1) :=
          le_mul_of_one_le_right hp h2Λ
      _ = 2 ^ (k₀ + 1) * Λ ^ (k₀ + 1) * (k₀ * ((1 + c₁) * (Nat.log 2 n + 1))) := by ring
      _ = 2 ^ (k₀ + 1) * Λ ^ (k₀ + 1) * k₀ * (1 + c₁) * (Nat.log 2 n + 1) := by ring
  have hXb : 2 * Λ ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) ≤ X := by
    rw [hXdef, hXcdef]
    have h22 : (2 : ℝ) ≤ 2 ^ (k₀ + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k₀ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * Λ ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) ≤
          2 ^ (k₀ + 1) * Λ ^ (k₀ + 1) * (k₀ * ((1 + c₁) * (Nat.log 2 n + 1))) := by
          gcongr
      _ = 2 ^ (k₀ + 1) * Λ ^ (k₀ + 1) * k₀ * (1 + c₁) * (Nat.log 2 n + 1) := by ring
  have hXr : 4 * Λ ^ k₀ * ((k₀ : ℝ) * k₁) ≤ X := by
    refine le_trans ?_ hXb
    have : (0 : ℝ) ≤ Λ ^ k₀ * ((k₀ : ℝ) * k₁) := by positivity
    calc 4 * Λ ^ k₀ * ((k₀ : ℝ) * k₁) = 4 * (Λ ^ k₀ * ((k₀ : ℝ) * k₁)) := by ring
      _ ≤ (2 * Λ) * (Λ ^ k₀ * ((k₀ : ℝ) * k₁)) := mul_le_mul_of_nonneg_right (by linarith) this
      _ = 2 * Λ ^ (k₀ + 1) * ((k₀ : ℝ) * k₁) := by ring
  have hXn : X ≤ (n : ℝ) ^ c₀ := by
    have hlg := lg_le_rpow (c := c₀ / 2) (by positivity)
      (by rw [hc₀, hρ]; linarith) (n := n) hn
    rw [hXdef]
    calc Xc * (Nat.log 2 n + 1) ≤ Xc * (3 / (c₀ / 2) * (n : ℝ) ^ (c₀ / 2)) := by gcongr
      _ = 6 * Xc / c₀ * (n : ℝ) ^ (c₀ / 2) := by field_simp; ring
      _ ≤ (n : ℝ) ^ (c₀ / 2) * (n : ℝ) ^ (c₀ / 2) := by gcongr
      _ = (n : ℝ) ^ c₀ := by rw [← hpow]; ring_nf
  have hXpow : ∀ k : ℕ, X ^ k ≤ (n : ℝ) ^ (k * c₀) := by
    intro k
    calc X ^ k ≤ ((n : ℝ) ^ c₀) ^ k := pow_le_pow_left₀ (by linarith) hXn k
      _ = (n : ℝ) ^ (k * c₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; ring_nf
  /- ### (F1)–(F4) -/
  have hu0 : 0 < u := by linarith
  have hτ : 0 < (d : ℝ) * u / n := by positivity
  have hτnd : (d : ℝ) * u / n * n / d = u := by field_simp
  have hu1 : 1 ≤ (d : ℝ) * u / n * n / d := by rw [hτnd]; linarith
  have hF1x : ∀ x, incl F x ≤ X * ((d : ℝ) * u / n) := fun x =>
    (hF1 x).trans (mul_le_mul_of_nonneg_right hXa hτ.le)
  have hF1'x : ∀ x y, x ≠ y → incl2 F x y ≤ X * ((d : ℝ) * u / n) ^ 2 := fun x y hxy =>
    (hF1' x y hxy).trans (mul_le_mul_of_nonneg_right hXb (by positivity))
  have hR120 : (n : ℝ) ^ (1 / 120 : ℝ) ≤ R := by
    have e : (n : ℝ) ^ (1 / 120 : ℝ) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_mul hnR.le]; norm_num
    rw [e]
    exact (Real.rpow_le_rpow (hnpos _).le hm10 (by norm_num)).trans hR.le
  have hRm' : R / m' ≤ (n : ℝ) ^ (-(ε' / 10)) := by
    rw [Real.rpow_neg hnR.le, div_le_iff₀ hm0, ← div_eq_inv_mul, le_div_iff₀ (hnpos _)]
    calc R * (n : ℝ) ^ (ε' / 10) ≤ R * m' ^ ε := by gcongr
      _ ≤ m' := hRmε
  have hnd : (n : ℝ) ^ ρ ≤ (n : ℝ) / d := by
    have h1' : m' / C₀ ≤ (n : ℝ) / d := by
      rw [div_le_div_iff₀ (by linarith) hdR]
      have := hdn'
      rw [div_le_div_iff₀ hnR hm0] at this
      linarith
    have h2' : (n : ℝ) ^ (1 / 20 : ℝ) ≤ m' / C₀ := by
      rw [le_div_iff₀ (by linarith)]
      calc (n : ℝ) ^ (1 / 20 : ℝ) * C₀ ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
            gcongr
        _ = (n : ℝ) ^ (1 / 10 : ℝ) := by rw [← hpow]; norm_num
        _ ≤ m' := hm10
    have h3' : (n : ℝ) ^ ρ ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith
  -- (F2)
  have hB : 4 * Λ ^ k₀ * ((k₀ : ℝ) * k₁) * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m') ≤
      1 / 10000 := by
    have e1 : 1 / R ≤ (n : ℝ) ^ (-(3 * ρ)) := by
      rw [Real.rpow_neg hnR.le, ← one_div]
      refine one_div_le_one_div_of_le (hnpos _) (le_trans ?_ hR120)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have e2 : R / m' ≤ (n : ℝ) ^ (-(3 * ρ)) :=
      hRm'.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hρ]; linarith))
    have e3 : b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m' ≤
        (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) * (n : ℝ) ^ (-(3 * ρ)) := by
      have a1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ b₀ * C₀ ^ 2)
      have a2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 8 * b₀ * C₀ ^ 5)
      have ea : b₀ * C₀ ^ 2 / R = b₀ * C₀ ^ 2 * (1 / R) := by ring
      have eb : 8 * b₀ * C₀ ^ 5 * R / m' = 8 * b₀ * C₀ ^ 5 * (R / m') := by ring
      rw [ea, eb, add_mul]
      exact add_le_add a1 a2
    have e4 : (n : ℝ) ^ c₀ * (n : ℝ) ^ (-(3 * ρ)) ≤ (n : ℝ) ^ (-ρ) := by
      rw [← hpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hc₀]; linarith)
    have e5 : (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) * (n : ℝ) ^ (-ρ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_le_iff₀ (hnpos _)]
      linarith
    have hq0 : 0 ≤ b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m' := by positivity
    calc 4 * Λ ^ k₀ * ((k₀ : ℝ) * k₁) * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m') ≤
          X * (b₀ * C₀ ^ 2 / R + 8 * b₀ * C₀ ^ 5 * R / m') :=
          mul_le_mul_of_nonneg_right hXr hq0
      _ ≤ (n : ℝ) ^ c₀ * ((b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) * (n : ℝ) ^ (-(3 * ρ))) :=
          mul_le_mul hXn e3 hq0 (hnpos _).le
      _ = (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) * ((n : ℝ) ^ c₀ * (n : ℝ) ^ (-(3 * ρ))) := by ring
      _ ≤ (b₀ * C₀ ^ 2 + 8 * b₀ * C₀ ^ 5) * (n : ℝ) ^ (-ρ) := by gcongr
      _ ≤ 1 / 10000 := e5
  have hXq : X ^ 2 * (3 * (n : ℝ) ^ (-(ρ / 2))) ≤ (1 / 10000) ^ 2 := by
    have e3 : X ^ 2 ≤ (n : ℝ) ^ (2 * c₀) := by
      have := hXpow 2; push_cast at this; exact this
    have e4 : (n : ℝ) ^ (2 * c₀) * (n : ℝ) ^ (-(ρ / 2)) ≤ (n : ℝ) ^ (-(ρ / 4)) := by
      rw [← hpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hc₀]; linarith)
    have e5 : 3 * (n : ℝ) ^ (-(ρ / 4)) ≤ (1 / 10000) ^ 2 := by
      rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_le_iff₀ (hnpos _)]
      linarith
    calc X ^ 2 * (3 * (n : ℝ) ^ (-(ρ / 2))) ≤ (n : ℝ) ^ (2 * c₀) * (3 * (n : ℝ) ^ (-(ρ / 2))) := by
          gcongr
      _ = 3 * ((n : ℝ) ^ (2 * c₀) * (n : ℝ) ^ (-(ρ / 2))) := by ring
      _ ≤ 3 * (n : ℝ) ^ (-(ρ / 4)) := by gcongr
      _ ≤ (1 / 10000) ^ 2 := e5
  have hF2x := fast_F2_of (G := G) (u := u) hn hd hR1 hρ0 hF2 hXa (by positivity) hB hXq hnd
  -- (F3)
  have hF3 : R ^ 2 * (400 * ((25 : ℕ) : ℝ) * X) ^ 25 *
      ((d : ℝ) / n + 1 / (m' * ((d : ℝ) * u / n * n / d))) ≤ (n : ℝ) ^ (-ρ) := by
    rw [hτnd]
    have hRdn : R * ((d : ℝ) / n) ≤ C₀ / m' := by rw [← mul_div_assoc]; exact hRd
    exact fast_F3_of hn1 hR1 hm0 hC₀ hRu (by positivity) hRdn hRm' (by linarith) (hXpow 25)
      h5 (by rw [hc₀, hρ]; linarith)
  -- (F4)
  have hτR : (d : ℝ) * u / n ≤ K * C₀ * (b₀ * C₀ + 1) / R := by
    have hRdn : R * ((d : ℝ) / n) ≤ C₀ / m' := by rw [← mul_div_assoc]; exact hRd
    exact fast_tau hdR.le hnR (by linarith) (by linarith) hm0 (by positivity)
      (by unfold gam; positivity) huK hγhi' hRdn hRm
  obtain ⟨hF4a, hF4b⟩ := fast_F4_of hn1 hτ.le (by positivity) (by linarith) hm0 hτR hR120 h6 hρ1
    hκhi hR hm10 h7 (by linarith)
  /- ### Lemma 9.2 -/
  obtain ⟨D, hDsupp, hDincl, hDincl2⟩ := hN₁ V G n d ℓ μ m' R H.srg hP hd hdn (by omega)
    F ((d : ℝ) * u / n) X X hτ hu1 hX1 le_rfl hFvis hF1x hF1'x hF2x hF3 hF4a hF4b
  rw [hτnd] at hDincl2
  /- ### Admissibility -/
  have hm34 : (n : ℝ) ^ (3 / 40 : ℝ) ≤ m' ^ (1 - 1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (hnpos _).le hm10 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [← Real.rpow_mul hnR.le, show (1 / 10 : ℝ) * (3 / 4) = 3 / 40 by norm_num,
      show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num] at this
  have hpoly : ∀ k : ℕ, k ≤ 349 → 2 * C ^ 13 * X ^ k ≤ m' ^ (1 - 1 / 4 : ℝ) := by
    intro k hk
    have e1 : X ^ k ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
      refine (hXpow k).trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      have hk' : (k : ℝ) ≤ 349 := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hc4 : c₀ ≤ 1 / 400000 := by rw [hc₀, hρ]; linarith
      have := mul_le_mul hk' hc4 hc₀0.le (by norm_num)
      linarith
    have hXk : 0 ≤ X ^ k := pow_nonneg (by linarith) k
    calc 2 * C ^ 13 * X ^ k ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) :=
          mul_le_mul h8 e1 hXk (hnpos _).le
      _ = (n : ℝ) ^ (1 / 20 : ℝ) := by rw [← hpow]; norm_num
      _ ≤ (n : ℝ) ^ (3 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ m' ^ (1 - 1 / 4 : ℝ) := hm34
  exact fast_adm_of (by omega) hd hC1 hδ hR1 hRu hρ0 h9 hX1 hpoly hDsupp hDincl hDincl2

/-! ### Proposition 10.1 from fast and slow growth -/

/-- **Proposition 10.1** for slow growth, `R > m^{1-ε}` (Sections 10.3–10.5). -/
def SlowBalancedAdm (ε : ℝ) : Prop :=
  ∀ C₀ b₀ : ℝ, 8 ≤ C₀ → 1 ≤ b₀ → ∃ C : ℝ, 1 ≤ C ∧ ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ N₀ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n d ℓ μ m : ℕ) (m' R' : ℝ), SparseRange G n d ℓ μ m →
      SparsePair G n d ℓ μ m' R' C₀ → m' ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n →
      (d : ℝ) ^ 2 / n ≤ b₀ * m' ^ 2 → m' ^ ((1 : ℝ) / 12) < R' → m' ^ (1 - ε) < R' → N₀ ≤ n →
      ∃ D : Distr V, AdmDistr G n d δ C (1 / 4) m' R' D ∧
        ∀ T, 0 < D.w T → ∃ S : Finset V, #S ≤ K * (Nat.log 2 n + 1) ∧ Vis G S T

/-- **Proposition 10.1** from Proposition 10.4 (fast growth) and the slow-growth case. -/
theorem balancedAdm_of_slow {ε : ℝ} (hε : 0 < ε) (hS : SlowBalancedAdm ε) : BalancedAdm := by
  intro C₀ b₀ hC₀ hb₀
  obtain ⟨C₁, hC₁, hF⟩ := fastBalancedAdm hε C₀ b₀ hC₀ hb₀
  obtain ⟨C₂, hC₂, δ₁, hδ₁, hS'⟩ := hS C₀ b₀ hC₀ hb₀
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, min δ₁ 1, lt_min hδ₁ one_pos, fun δ hδ hδ' => ?_⟩
  obtain ⟨N₁, K₁, h1⟩ := hF δ hδ (hδ'.trans (min_le_right _ _))
  obtain ⟨N₂, K₂, h2⟩ := hS' δ hδ (hδ'.trans (min_le_left _ _))
  refine ⟨N₁ + N₂, K₁ + K₂, ?_⟩
  intro V _ _ G _ n d ℓ μ m m' R' H hP hκlo hκhi hR hN
  have hn : 0 < n := by have := H.half; omega
  have hd : 0 < d := by have := H.mu_pos; have := H.mu_lt; omega
  have hm1 : 1 ≤ m' := (hP.facts hn hd).1
  have hlog : (0 : ℕ) ≤ Nat.log 2 n + 1 := Nat.zero_le _
  by_cases hfast : R' ≤ m' ^ (1 - ε)
  · obtain ⟨D, hD, hvis⟩ := h1 V G n d ℓ μ m m' R' H hP hκlo hκhi hR hfast (by omega)
    refine ⟨D, hD.mono hδ.le (by linarith) (le_max_left _ _) le_rfl hm1, fun T hT => ?_⟩
    obtain ⟨S, hS, hv⟩ := hvis T hT
    exact ⟨S, hS.trans (Nat.mul_le_mul_right _ (by omega)), hv⟩
  · obtain ⟨D, hD, hvis⟩ := h2 V G n d ℓ μ m m' R' H hP hκlo hκhi hR (not_le.1 hfast)
      (by omega)
    refine ⟨D, hD.mono hδ.le (by linarith) (le_max_right _ _) le_rfl hm1, fun T hT => ?_⟩
    obtain ⟨S, hS, hv⟩ := hvis T hT
    exact ⟨S, hS.trans (Nat.mul_le_mul_right _ (by omega)), hv⟩

end WLUpper
