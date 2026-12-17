/-
# The growth recursion (Construction 9.1): steps, invariants and smoothing

* `growStep_core` — one step of the recursion from a distribution of starting sets `S₀` (with
  `ds/K₁ ≤ |S₀| ≤ 4ds` and `ν(S₀) ≤ K'ν₀`): `i` conditioned intersections with samples from the
  factor, then a conditioned union of random neighbourhoods. The numeric side conditions
  (`k2`–`k8`) hold for large `n` and are verified in `RecursionMain.lean`.
* `growDist` — the process `V₀ = V(G), V₁, V₂, …` of Construction 9.1.
* `growDist_spec` — the invariants `s_r ≤ |V_r| ≤ 4s_r`, `e(V_r, V_r) ≤ m s_r`, visibility,
  the number of defining vertices, and the one-step bounds on inclusion probabilities
  (Lemma 8.5, first two bounds).
* `smoothing` — `(8.3)`: if `g_{r+1} ≤ h P g_r` and the means of `g_r` are at most `4`, then
  `g_r ≤ 8h¹²` for all `r ≥ 1`.
-/
import SRGLogUpperBound.Sparse.GrowStep

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

omit [DecidableEq V] in
theorem eST_univ (h : G.IsSRGWith n d ℓ μ) : eST G univ univ = n * d := by
  unfold eST
  rw [card_filter, sum_product]
  have : ∀ x : V, (∑ y : V, if G.Adj x y then 1 else 0) = d := by
    intro x; rw [← card_filter]; exact card_nbhd h x
  simp only [this, sum_const, card_univ, h.card, smul_eq_mul]

omit [DecidableEq V] in
theorem nu_univ (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) : nu G (univ : Finset V) = (d : ℝ) / n := by
  unfold nu
  rw [eST_univ h, card_univ, h.card]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp

section Step

variable [Nonempty V]

variable (G) in
/-- One step of the recursion from a distribution of starting sets. -/
noncomputable def growStepDist (n d : ℕ) (F : FDist (St V)) (τ L mm t : ℝ) (i : ℕ)
    (D₀ : FDist (St V)) : FDist (St V) :=
  (interSeq F (goodF G τ L) D₀ i).bind (unionK G (hOfU n d t) (goodU G t mm))

open Classical in
/-- **One step of the growth recursion.** -/
theorem growStep_core (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (F : FDist (St V)) {τ H E ρ : ℝ} {I b : ℕ}
    (hI : 1 ≤ I) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hH : 1 ≤ H) (hHE : H ≤ E)
    (hF1 : ∀ x, incl F x ≤ H * τ) (hF1' : ∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2)
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b)
    (hF2 : ∀ S : Finset V, ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S →
      R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) →
      1 - 1 / (100 * I) ≤ F.prob fun f => τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S)
    (D₀ : FDist (St V)) {s t K₁ K' ν₀ : ℝ} {i hmax c : ℕ} (hi : i ≤ I)
    (hK₁ : 0 < K₁) (hK' : 0 ≤ K') (hν₀ : 0 ≤ ν₀) (hs : 0 < s)
    (hD₀ : D₀.AllSupp fun st => d * s / K₁ ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * d * s ∧
      nu G st.1 ≤ K' * ν₀ ∧ Vis G st.2 st.1 ∧ #st.2 ≤ c)
    (k2 : 0 < i → ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * ((τ / 2) ^ (i - 1) * (d * s / K₁)))
    (k3 : R ^ 2 * ((400 * I * E) ^ I * (K' * ν₀)) ≤ (n : ℝ) ^ (-ρ / 2))
    (k4 : 1 ≤ t) (k5 : (d : ℝ) / n * ((3 * τ) ^ i * (4 * d * s)) ≤ t / 4)
    (k6 : 8 * t ≤ (τ / 2) ^ i * (d * s / K₁))
    (k7 : 2 * n * t / (d * ((τ / 2) ^ i * (d * s / K₁))) ≤ hmax)
    (k8 : 9 / t + 41 * (R * ((400 * I * E) ^ I * (K' * ν₀))) +
      81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * t / m ≤ 1 / 2) :
    (growStepDist G n d F τ (400 * I * E) m t i D₀).AllSupp (fun st => t ≤ #st.1 ∧
      (#st.1 : ℝ) ≤ 4 * t ∧ (eST G st.1 st.1 : ℝ) ≤ m * t ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ c + I * b + hmax) ∧
    (∀ x, incl (growStepDist G n d F τ (400 * I * E) m t i D₀) x ≤
      2 * (hmax * ((d : ℝ) / n)) * ((2 * H * τ) ^ i * incl D₀ x)) ∧
    (∀ x y, x ≠ y → incl2 (growStepDist G n d F τ (400 * I * E) m t i D₀) x y ≤
      4 * (hmax * ((d : ℝ) / n)) ^ 2 * (1 + R * (if G.Adj x y then 1 else 0)) *
        ((2 * E * τ ^ 2) ^ i * incl2 D₀ x y)) := by
  have hIR : (1 : ℝ) ≤ I := by exact_mod_cast hI
  have hE : 1 ≤ E := hH.trans hHE
  set L : ℝ := 400 * I * E with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hA0 : 0 ≤ d * s / K₁ := by positivity
  have hνB : 0 ≤ K' * ν₀ := mul_nonneg hK' hν₀
  -- the intersections
  have hgood : ∀ S : Finset V, 0 < i → (τ / 2) ^ (i - 1) * (d * s / K₁) ≤ #S →
      nu G S ≤ L ^ (i - 1) * (K' * ν₀) → 1 / 2 ≤ F.prob fun f => goodF G τ L S (S ∩ f.1) := by
    intro S hi0 hS hν
    have h1 : ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S :=
      (k2 hi0).trans (mul_le_mul_of_nonneg_left hS (by positivity))
    have h2 : R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) := by
      refine le_trans ?_ k3
      refine mul_le_mul_of_nonneg_left (hν.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hνB
    have := prob_goodF (G := G) F hI (by positivity) (by linarith) hF1' S (hF2 S h1 h2)
    have h3 : 2 / (100 * (I : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨hIS, hinclS, hincl2S⟩ := interSeq_spec F hτ hτ1 hL1 hF1 hF1' hFvis D₀ hA0 hνB c hD₀ i
    hgood
  -- the union step
  have hgoodU : ∀ S : Finset V, ((τ / 2) ^ i * (d * s / K₁) ≤ #S ∧
      (#S : ℝ) ≤ (3 * τ) ^ i * (4 * d * s) ∧ nu G S ≤ L ^ i * (K' * ν₀)) →
      1 / 2 ≤ ((FDist.uniform V).pi (hOfU n d t S)).prob
        (fun ys => goodU G t m S (S ∩ unionNbhd G ys)) ∧ hOfU n d t S ≤ hmax := by
    intro S ⟨hS1, hS2, hS3⟩
    have hS0 : (0 : ℝ) < #S := lt_of_lt_of_le (by linarith) (k6.trans hS1)
    refine ⟨?_, ?_⟩
    · have hle1 : (d : ℝ) / n * #S ≤ t / 4 :=
        (mul_le_mul_of_nonneg_left hS2 (by positivity)).trans k5
      have := prob_goodU h hP hn hd hdn k4 S hle1 (k6.trans hS1)
      refine le_trans ?_ this
      have hν : R * nu G S ≤ R * (L ^ I * (K' * ν₀)) := by
        refine mul_le_mul_of_nonneg_left (hS3.trans ?_) (by linarith)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hi) hνB
      have hm0 : 0 < m := by
        have := (hP.facts hn hd).1; linarith
      have h1 : 41 * R * nu G S ≤ 41 * (R * (L ^ I * (K' * ν₀))) := by linarith
      have h2 : 81 / 4 * R * nu G S * t / m ≤ 81 / 4 * (R * (L ^ I * (K' * ν₀))) * t / m := by
        have : 81 / 4 * R * nu G S * t = 81 / 4 * (R * nu G S) * t := by ring
        rw [this]
        gcongr
      linarith
    · unfold hOfU
      refine Nat.ceil_le.2 (le_trans ?_ k7)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hS1 hdR.le
  have hIS' : (interSeq F (goodF G τ L) D₀ i).AllSupp fun st =>
      ((τ / 2) ^ i * (d * s / K₁) ≤ #st.1 ∧ (#st.1 : ℝ) ≤ (3 * τ) ^ i * (4 * d * s) ∧
        nu G st.1 ≤ L ^ i * (K' * ν₀)) ∧ Vis G st.2 st.1 ∧ #st.2 ≤ c + i * b :=
    hIS.mono fun st h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨hU, hinclU, hincl2U⟩ := unionStep_spec h hP hdn (interSeq F (goodF G τ L) D₀ i) t
    (hmax := hmax) hIS' hgoodU
  refine ⟨hU.mono fun st hst => ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, ?_⟩, fun x => ?_,
    fun x y hxy => ?_⟩
  · have := hst.2.2.2.2
    have : i * b ≤ I * b := Nat.mul_le_mul_right _ hi
    omega
  · refine (hinclU x).trans ?_
    exact mul_le_mul_of_nonneg_left (hinclS x) (by positivity)
  · refine (hincl2U x y hxy).trans ?_
    refine mul_le_mul_of_nonneg_left (hincl2S x y hxy) ?_
    have : 0 ≤ R := by linarith
    positivity

/-! ### The process -/

variable (G) in
/-- **Construction 9.1**: `V₀ = V(G)`, and `V_{r+1}` is obtained from `S₀ = N(V_r)` (or
`S₀ = V(G)` for `r = 0`) by `i r` intersections and a union step at scale `sc (r + 1)`. -/
noncomputable def growDist (n d : ℕ) (F : FDist (St V)) (τ L mm : ℝ) (sc : ℕ → ℝ) (i : ℕ → ℕ) :
    ℕ → FDist (St V)
  | 0 => FDist.pure (univ, ∅)
  | r + 1 => growStepDist G n d F τ L mm (sc (r + 1)) (i r)
      (if r = 0 then FDist.pure (univ, ∅) else (growDist n d F τ L mm sc i r).bind (nbhdK G))

/-- The starting distribution of step `r`. -/
noncomputable def startDist (G : SimpleGraph V) [DecidableRel G.Adj] (D : FDist (St V)) (r : ℕ) :
    FDist (St V) :=
  if r = 0 then FDist.pure (univ, ∅) else D.bind (nbhdK G)

theorem growDist_succ (F : FDist (St V)) (τ L mm : ℝ) (sc : ℕ → ℝ) (i : ℕ → ℕ) (r : ℕ) :
    growDist G n d F τ L mm sc i (r + 1) = growStepDist G n d F τ L mm (sc (r + 1)) (i r)
      (startDist G (growDist G n d F τ L mm sc i r) r) := rfl

end Step

/-! ### Smoothing -/

omit [DecidableEq V] in
/-- `(8.3)`: smoothing over twelve steps. -/
theorem smoothing (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (g : ℕ → V → ℝ) {hc : ℝ} (hc1 : 1 ≤ hc) (N : ℕ)
    (hg0 : ∀ r x, 0 ≤ g r x) (hg1 : ∀ x, g 1 x ≤ hc)
    (hrec : ∀ r, 1 ≤ r → r < N → ∀ x, g (r + 1) x ≤ hc * Pop G d (g r) x)
    (hsum : ∀ r, 1 ≤ r → r ≤ N → ∑ x, g r x ≤ 4 * n) :
    ∀ r, 1 ≤ r → r ≤ N → ∀ x, g r x ≤ 8 * hc ^ 12 := by
  have hc0 : 0 ≤ hc := by linarith
  -- the crude bound `g_r ≤ hc^r`
  have hcrude : ∀ r, 1 ≤ r → r ≤ N → ∀ x, g r x ≤ hc ^ r := by
    intro r hr1 hrN
    induction r with
    | zero => omega
    | succ r ih =>
      intro x
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simpa using hg1 x
      · refine (hrec r h0 (by omega) x).trans ?_
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (Pop_le_sup (ih h0 (by omega)) h hd x) hc0
  -- iterating the recursion
  have hiter : ∀ r₀, 1 ≤ r₀ → ∀ k, r₀ + k ≤ N → ∀ x,
      g (r₀ + k) x ≤ hc ^ k * (Pop G d)^[k] (g r₀) x := by
    intro r₀ hr₀ k
    induction k with
    | zero => intro _ x; simp
    | succ k ih =>
      intro hk x
      have h1 := hrec (r₀ + k) (by omega) (by omega) x
      refine h1.trans ?_
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have h2 : ∀ y, g (r₀ + k) y ≤ hc ^ k * (Pop G d)^[k] (g r₀) y := ih (by omega)
      refine (Pop_mono h2 x).trans (le_of_eq ?_)
      exact Pop_smul _ _ x
  -- `m¹² ≥ n`
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm10 : (n : ℝ) ≤ m ^ 10 := by
    have h1 := hP.m_ge
    have h2 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ m ^ 10 :=
      pow_le_pow_left₀ (by positivity) h1 10
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hnR.le, show (1 : ℝ) / 10 * (10 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h2
  have hm12 : (n : ℝ) ≤ m ^ 12 := hm10.trans (pow_le_pow_right₀ hm1 (by norm_num))
  intro r hr1 hrN x
  by_cases hr : r ≤ 12
  · exact (hcrude r hr1 hrN x).trans ((pow_le_pow_right₀ hc1 hr).trans (by
      have : 0 ≤ hc ^ 12 := by positivity
      linarith))
  · push Not at hr
    have h1 := hiter (r - 12) (by omega) 12 (by omega) x
    rw [show r - 12 + 12 = r by omega] at h1
    refine h1.trans ?_
    have h2 := Pop_iterate_le h hn hd hP (g (r - 12)) (hg0 _) 12 x
    have h3 := hsum (r - 12) (by omega) (by omega)
    have h4 : (1 / n + (1 / m) ^ 12) * ∑ y, g (r - 12) y ≤ 8 := by
      have hs0 : 0 ≤ ∑ y, g (r - 12) y := sum_nonneg fun y _ => hg0 _ y
      have h5 : (1 / m) ^ 12 ≤ 1 / n := by
        rw [one_div_pow, one_div_le_one_div (by positivity) hnR]; exact hm12
      calc (1 / n + (1 / m) ^ 12) * ∑ y, g (r - 12) y ≤ (2 / n) * (4 * n) := by
            refine mul_le_mul (by linarith [show (1 : ℝ) / n + 1 / n = 2 / n by ring]) h3 hs0
              (by positivity)
        _ = 8 := by field_simp; ring
    calc hc ^ 12 * (Pop G d)^[12] (g (r - 12)) x ≤ hc ^ 12 * 8 :=
          mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
      _ = 8 * hc ^ 12 := by ring

/-! ### Invariants along the process -/

/-- The numeric conditions `k2`–`k8` of `growStep_core` for one step from scale `s` to `t`
with `i` intersections. -/
def StepOK (n d : ℕ) (m R τ E ρ K₁ K' ν₀ : ℝ) (I hmax : ℕ) (s t : ℝ) (i : ℕ) : Prop :=
  (0 < i → ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * ((τ / 2) ^ (i - 1) * (d * s / K₁))) ∧
  R ^ 2 * ((400 * I * E) ^ I * (K' * ν₀)) ≤ (n : ℝ) ^ (-ρ / 2) ∧ 1 ≤ t ∧
  (d : ℝ) / n * ((3 * τ) ^ i * (4 * d * s)) ≤ t / 4 ∧ 8 * t ≤ (τ / 2) ^ i * (d * s / K₁) ∧
  2 * n * t / (d * ((τ / 2) ^ i * (d * s / K₁))) ≤ hmax ∧
  9 / t + 41 * (R * ((400 * I * E) ^ I * (K' * ν₀))) +
    81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * t / m ≤ 1 / 2

/-- The starting sets `S₀ = N(V_r)` of a step (Lemma 8.1 with `C₁ = 4`). -/
theorem nbhd_start (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {M u s : ℝ} (hM : 1 ≤ M) (hu : 1 ≤ u) (hs1 : M * u ≤ s) (hs2 : s ≤ M * n / d)
    (D : FDist (St V)) {c : ℕ}
    (hD : D.AllSupp fun st => s ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * s ∧ (eST G st.1 st.1 : ℝ) ≤ m * s ∧
      Vis G st.2 st.1 ∧ #st.2 ≤ c) :
    (D.bind (nbhdK G)).AllSupp fun st => d * s / (4 + 16 * M + 2 * C₀) ≤ #st.1 ∧
      (#st.1 : ℝ) ≤ 4 * d * s ∧
      nu G st.1 ≤ (4 + 16 * M + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) *
        ((d : ℝ) / n + 1 / (m * u)) ∧ Vis G st.2 st.1 ∧ #st.2 ≤ c := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  refine hD.bind fun st hst => allSupp_nbhdK st ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hst
  have hfix := nbhd_fixed h hP hn hd (C₁ := 4) (M := M) hs0 st.1 h1 h2 h3 (by
    rw [div_le_iff₀ hnR]
    calc (d : ℝ) * s ≤ d * (M * n / d) := mul_le_mul_of_nonneg_left hs2 hdR.le
      _ = M * n := by field_simp)
  obtain ⟨g1, g2, g3⟩ := hfix
  have eK : (4 : ℝ) + 16 * M + 2 * C₀ = 4 + 4 ^ 2 * M + 2 * C₀ := by norm_num
  refine ⟨by rw [eK]; exact g1, by linarith, ?_, h4.nbhdSet, h5⟩
  refine g3.trans ?_
  rw [eK]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmu : 1 / (m * s) ≤ 1 / (m * u) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_trans (by nlinarith) hs1) (by linarith))
  linarith

section Process

variable [Nonempty V]

open Classical in
/-- **The process of Construction 9.1**: invariants of `V_r` for `1 ≤ r ≤ N`, and the bounds on
inclusion probabilities in each step (the first two bounds of Lemma 8.5). -/
theorem growDist_spec (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (F : FDist (St V)) {τ H E ρ : ℝ} {I b : ℕ}
    (hI : 1 ≤ I) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hH : 1 ≤ H) (hHE : H ≤ E)
    (hF1 : ∀ x, incl F x ≤ H * τ) (hF1' : ∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2)
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b)
    (hF2 : ∀ S : Finset V, ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S →
      R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) →
      1 - 1 / (100 * I) ≤ F.prob fun f => τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S)
    {M u : ℝ} {hmax : ℕ} (hM : 1 ≤ M) (hu : 1 ≤ u) (sc : ℕ → ℝ) (i : ℕ → ℕ) (N : ℕ)
    (hsc0 : sc 0 = n / d) (hsc : ∀ r, M * u ≤ sc r ∧ sc r ≤ M * n / d) (hi : ∀ r, i r ≤ I)
    (hok : ∀ r < N, StepOK n d m R τ E ρ (4 + 16 * M + 2 * C₀)
      ((4 + 16 * M + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)))
      ((d : ℝ) / n + 1 / (m * u)) I hmax (sc r) (sc (r + 1)) (i r)) :
    (∀ r, 1 ≤ r → r ≤ N → (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
      sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
      Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax))) ∧
    (∀ r < N, ∀ x, incl (growDist G n d F τ (400 * I * E) m sc i (r + 1)) x ≤
      2 * (hmax * ((d : ℝ) / n)) * ((2 * H * τ) ^ i r *
        (if r = 0 then 1 else ∑ z ∈ nbhd G x, incl (growDist G n d F τ (400 * I * E) m sc i r) z))) ∧
    (∀ r < N, 1 ≤ r → ∀ x y, x ≠ y → incl2 (growDist G n d F τ (400 * I * E) m sc i (r + 1)) x y ≤
      4 * (hmax * ((d : ℝ) / n)) ^ 2 * (1 + R * (if G.Adj x y then 1 else 0)) *
        ((2 * E * τ ^ 2) ^ i r *
          incl2 ((growDist G n d F τ (400 * I * E) m sc i r).bind (nbhdK G)) x y)) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set K₁ : ℝ := 4 + 16 * M + 2 * C₀ with hK₁
  set K' : ℝ := K₁ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) with hK'
  set ν₀ : ℝ := (d : ℝ) / n + 1 / (m * u) with hν₀
  have hK₁0 : 1 ≤ K₁ := by rw [hK₁]; nlinarith
  have hK'1 : 1 ≤ K' := by
    rw [hK']
    have : 1 ≤ K₁ ^ 2 := one_le_pow₀ hK₁0
    have : 1 ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
    nlinarith
  have hν₀0 : 0 ≤ ν₀ := by rw [hν₀]; positivity
  have hsc_pos : ∀ r, 0 < sc r := fun r => lt_of_lt_of_le (by positivity) (hsc r).1
  -- the starting distribution of each step
  have hstart : ∀ r, r ≤ N → (r = 0 ∨ (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
      sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
      Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax))) →
      (startDist G (growDist G n d F τ (400 * I * E) m sc i r) r).AllSupp (fun st =>
        d * sc r / K₁ ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * d * sc r ∧ nu G st.1 ≤ K' * ν₀ ∧
        Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax)) := by
    intro r _ hr
    unfold startDist
    split_ifs with hr0
    · subst hr0
      refine FDist.allSupp_pure ⟨?_, ?_, ?_, vis_univ, by simp⟩
      · rw [hsc0, card_univ, h.card, mul_div_cancel₀ _ hdR.ne', div_le_iff₀ (by linarith)]
        nlinarith
      · rw [hsc0, card_univ, h.card, mul_assoc, mul_div_cancel₀ _ hdR.ne']; linarith
      · rw [nu_univ h hn]
        have h0 : 0 ≤ 1 / (m * u) := by positivity
        have h1 : (d : ℝ) / n ≤ ν₀ := by rw [hν₀]; linarith
        have h2 : ν₀ ≤ K' * ν₀ := le_mul_of_one_le_left hν₀0 hK'1
        linarith
    · rcases hr with h0 | hr
      · exact absurd h0 hr0
      refine hr.bind fun st hst => allSupp_nbhdK st ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := hst
      have hfix := nbhd_fixed h hP hn hd (C₁ := 4) (M := M) (hsc_pos r) st.1 h1 h2 h3 (by
        have := (hsc r).2
        rw [div_le_iff₀ hnR]
        have e : M * n / d * d = M * n := by field_simp
        calc (d : ℝ) * sc r ≤ d * (M * n / d) := mul_le_mul_of_nonneg_left this hdR.le
          _ = M * n := by field_simp)
      obtain ⟨g1, g2, g3⟩ := hfix
      have eK : K₁ = 4 + 4 ^ 2 * M + 2 * C₀ := by rw [hK₁]; norm_num
      refine ⟨by rw [eK]; exact g1, by linarith, ?_, h4.nbhdSet, h5⟩
      refine g3.trans ?_
      have hK'eq : (4 + 4 ^ 2 * M + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) = K' := by
        rw [hK', hK₁]; ring
      rw [hK'eq]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [hν₀]
      have hmu : 1 / (m * sc r) ≤ 1 / (m * u) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_trans (by nlinarith) (hsc r).1) (by linarith))
      linarith
  -- the step lemma for step `r`
  have hstep := fun (r : ℕ) (hr : r < N) (hinv : r = 0 ∨
      (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
        sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
        Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax))) =>
    growStep_core h hP hn hd hdn F hI hτ hτ1 hH hHE hF1 hF1' hFvis hF2
      (startDist G (growDist G n d F τ (400 * I * E) m sc i r) r) (hi r) (by linarith)
      (by linarith) hν₀0 (hsc_pos r) (hstart r hr.le hinv) (hok r hr).1 (hok r hr).2.1
      (hok r hr).2.2.1 (hok r hr).2.2.2.1 (hok r hr).2.2.2.2.1 (hok r hr).2.2.2.2.2.1
      (hok r hr).2.2.2.2.2.2
  -- the invariants
  have hinv : ∀ r, 1 ≤ r → r ≤ N → (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
      sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
      Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax)) := by
    intro r hr1 hrN
    induction r with
    | zero => omega
    | succ r ih =>
      have hprev : r = 0 ∨ (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
          sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
          Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax)) := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (ih h0 (by omega))
      obtain ⟨hA, -, -⟩ := hstep r (by omega) hprev
      rw [growDist_succ]
      refine hA.mono fun st hst => ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, ?_⟩
      have := hst.2.2.2.2
      have e : (r + 1) * (I * b + hmax) = r * (I * b + hmax) + I * b + hmax := by ring
      omega
  refine ⟨hinv, fun r hr x => ?_, fun r hr hr1 x y hxy => ?_⟩
  · have hprev : r = 0 ∨ (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
        sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
        Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax)) := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hinv r h0 hr.le)
    obtain ⟨-, hB, -⟩ := hstep r hr hprev
    rw [growDist_succ]
    have hHτ : 0 ≤ 2 * H * τ := mul_nonneg (by linarith) hτ.le
    refine (hB x).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (pow_nonneg hHτ _)) (by positivity))
    unfold startDist
    split_ifs with hr0
    · rw [incl, FDist.prob_pure]; simp
    · exact incl_bind_nbhdK _ x
  · have hprev : r = 0 ∨ (growDist G n d F τ (400 * I * E) m sc i r).AllSupp (fun st =>
        sc r ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * sc r ∧ (eST G st.1 st.1 : ℝ) ≤ m * sc r ∧
        Vis G st.2 st.1 ∧ #st.2 ≤ r * (I * b + hmax)) := Or.inr (hinv r hr1 hr.le)
    obtain ⟨-, -, hC⟩ := hstep r hr hprev
    rw [growDist_succ]
    have hEτ : 0 ≤ 2 * E * τ ^ 2 := mul_nonneg (by linarith) (by positivity)
    refine (hC x y hxy).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (pow_nonneg hEτ _)) ?_)
    · unfold startDist
      rw [ite_eq_right (by omega)]
    · have : 0 ≤ R := le_trans zero_le_one hP.R_ge
      positivity

end Process

end WLUpper
