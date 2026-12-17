import Mathlib

/-!
# Strongly regular graphs: parameters and eigenvalues

For a strongly regular graph with parameters `(n, k, λ, μ)` (Mathlib's `SimpleGraph.IsSRGWith`;
we write `ℓ` for `λ`), the eigenvalues other than `k` are the roots
`r ≥ 0 > s` of `x² - (λ - μ) x - (k - μ) = 0`:

  `r, s = ((λ - μ) ± √((λ - μ)² + 4 (k - μ))) / 2`.

We define these numbers from the parameters (`srgEigR`, `srgEigS`) and prove the facts from
Section 3 of the earlier paper:

* `srgEigS_mem_spectrum`: `s` is an eigenvalue of the adjacency matrix (so `s ≥ -M` if all
  eigenvalues are at least `-M`);
* `card_eq_of_not_isSquare`: if `r, s ∉ ℤ` (i.e. the discriminant is not a square), then
  `n = (2s + 1)²`; the proof shows that `G` is a conference graph with `n = 4t + 1` and
  `s = -(1 + √n)/2` (this is the fact from [BvM, §1.1.4] used in Lemma 3.1);
* `exists_eq_neg_of_isSquare`: otherwise `s = -m` for an integer `m ≥ 2`;
* the identities `r + s = λ - μ`, `rs = μ - k` (equation (3.1), whose sign is misprinted in the
  paper) and `(n - k - 1) μ = k (k - λ - 1)` (equation (3.2)).

An SRG is *nontrivial* if it is connected and neither a disjoint union of equal cliques nor the
complement of one. For `G ≠ ⊤` this means exactly `0 < μ < k`.
-/

open Matrix

/-- The discriminant `(λ - μ)² + 4(k - μ)`. -/
noncomputable def srgDisc (k ℓ μ : ℕ) : ℝ := ((ℓ : ℝ) - μ) ^ 2 + 4 * ((k : ℝ) - μ)

/-- The nonnegative restricted eigenvalue `r` of an SRG with parameters `(n, k, λ, μ)`. -/
noncomputable def srgEigR (k ℓ μ : ℕ) : ℝ := ((ℓ : ℝ) - μ + Real.sqrt (srgDisc k ℓ μ)) / 2

/-- The smallest eigenvalue `s` of an SRG with parameters `(n, k, λ, μ)`. -/
noncomputable def srgEigS (k ℓ μ : ℕ) : ℝ := ((ℓ : ℝ) - μ - Real.sqrt (srgDisc k ℓ μ)) / 2

/-! ### The numbers `r` and `s` -/

lemma srgDisc_sub_sq_nonneg {k ℓ μ : ℕ} (hμk : μ ≤ k) :
    0 ≤ srgDisc k ℓ μ - ((ℓ : ℝ) - μ) ^ 2 := by
  have : (μ : ℝ) ≤ k := by exact_mod_cast hμk
  unfold srgDisc
  linarith

lemma srgDisc_nonneg {k ℓ μ : ℕ} (hμk : μ ≤ k) : 0 ≤ srgDisc k ℓ μ := by
  have := srgDisc_sub_sq_nonneg (ℓ := ℓ) hμk
  nlinarith [sq_nonneg ((ℓ : ℝ) - μ)]

lemma abs_le_sqrt_srgDisc {k ℓ μ : ℕ} (hμk : μ ≤ k) :
    |(ℓ : ℝ) - μ| ≤ Real.sqrt (srgDisc k ℓ μ) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [srgDisc_sub_sq_nonneg (ℓ := ℓ) hμk])

/-- `r ≥ 0`. -/
theorem srgEigR_nonneg {k ℓ μ : ℕ} (hμk : μ ≤ k) : 0 ≤ srgEigR k ℓ μ := by
  unfold srgEigR
  have := abs_le_sqrt_srgDisc (ℓ := ℓ) hμk
  have := neg_abs_le ((ℓ : ℝ) - μ)
  apply div_nonneg _ (by norm_num)
  linarith

/-- `r + s = λ - μ` (Vieta; equation (3.1) is the product `rs`). -/
theorem srgEigR_add_srgEigS (k ℓ μ : ℕ) : srgEigR k ℓ μ + srgEigS k ℓ μ = (ℓ : ℝ) - μ := by
  unfold srgEigR srgEigS
  ring

/-- Equation (3.1): `rs = μ - k` (the paper misprints the sign). -/
theorem srgEigR_mul_srgEigS {k ℓ μ : ℕ} (hμk : μ ≤ k) :
    srgEigR k ℓ μ * srgEigS k ℓ μ = (μ : ℝ) - k := by
  have h := Real.sq_sqrt (srgDisc_nonneg (ℓ := ℓ) hμk)
  unfold srgEigR srgEigS
  unfold srgDisc at h ⊢
  linear_combination (-1 / 4 : ℝ) * h

/-- The nontrivial eigenvalues: `srgEigS k λ μ = -m` gives `r = srgEigR k λ μ ≥ 0` with
`r - m = λ - μ` and `k - μ = r m`. -/
theorem params_of_srgEigS {k ℓ μ : ℕ} (hμk : μ ≤ k) {m : ℝ} (hs : srgEigS k ℓ μ = -m) :
    0 ≤ srgEigR k ℓ μ ∧ srgEigR k ℓ μ - m = ℓ - μ ∧ (k : ℝ) - μ = srgEigR k ℓ μ * m := by
  have h1 := srgEigR_add_srgEigS k ℓ μ
  have h2 := srgEigR_mul_srgEigS (ℓ := ℓ) hμk
  rw [hs] at h1 h2
  exact ⟨srgEigR_nonneg hμk, by linarith, by linarith⟩

namespace SimpleGraph.IsSRGWith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- A non-complete graph has two distinct non-adjacent vertices. -/
lemma exists_ne_not_adj_of_ne_top (hG : G ≠ ⊤) : ∃ v w, v ≠ w ∧ ¬ G.Adj v w := by
  by_contra hc
  push Not at hc
  apply hG
  ext v w
  simp only [top_adj]
  exact ⟨fun h => h.ne, hc v w⟩

/-- If `G` is not complete, then `μ ≤ k`. -/
theorem mu_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) : μ ≤ k := by
  obtain ⟨v, w, hvw, hadj⟩ := exists_ne_not_adj_of_ne_top hG
  rw [← h.of_not_adj hvw hadj, ← h.regular v]
  exact G.card_commonNeighbors_le_degree_left v w

/-- If `G` is not complete, then `k + 2 ≤ n`. -/
lemma add_two_le_card (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) : k + 2 ≤ n := by
  obtain ⟨v, w, hvw, hadj⟩ := exists_ne_not_adj_of_ne_top hG
  have hv : v ∉ insert w (G.neighborFinset v) := by simp [hvw]
  have hw : w ∉ G.neighborFinset v := by simpa using hadj
  have := Finset.card_le_univ (insert v (insert w (G.neighborFinset v)))
  rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hw,
    card_neighborFinset_eq_degree, h.regular v, h.card] at this
  omega

/-- For a nontrivial SRG, `λ + 2 ≤ k`. -/
lemma lam_add_two_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) : ℓ + 2 ≤ k := by
  have hn := h.add_two_le_card hG
  have hp := param_eq G h (by omega)
  by_contra hc
  have h0 : k - ℓ - 1 = 0 := by omega
  rw [h0, mul_zero] at hp
  have : 0 < (n - k - 1) * μ := Nat.mul_pos (by omega) hμ
  omega

/-- Equation (3.2) over `ℝ`: `k (k - λ - 1) = (n - k - 1) μ`. -/
lemma param_eq_real (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) :
    (k : ℝ) * (k - ℓ - 1) = (n - k - 1) * μ := by
  have hn := h.add_two_le_card hG
  have hl := h.lam_add_two_le hG hμ
  have hp := param_eq G h (by omega)
  have e1 : ((k - ℓ - 1 : ℕ) : ℝ) = k - ℓ - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (show k - ℓ - 1 + ℓ + 1 = k by omega)
    push_cast at this
    linarith
  have e2 : ((n - k - 1 : ℕ) : ℝ) = n - k - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) (show n - k - 1 + k + 1 = n by omega)
    push_cast at this
    linarith
  rw [← e1, ← e2]
  exact_mod_cast hp

/-- `n μ = (k - r)(k + m)` whenever `r - m = λ - μ` and `k - μ = r m`, e.g. for the nontrivial
eigenvalues `r` and `-m` (`params_of_srgEigS`). -/
lemma card_mul_mu (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {r m : ℝ}
    (hrm : r - m = ℓ - μ) (hk : (k : ℝ) - μ = r * m) :
    (n : ℝ) * μ = ((k : ℝ) - r) * (k + m) := by
  have := h.param_eq_real hG hμ
  linear_combination -this + (k : ℝ) * hrm - hk

/-- Equation (3.2) gives `n ≤ k² + k + 1` when `μ ≥ 1`. -/
theorem card_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) : n ≤ k ^ 2 + k + 1 := by
  have hn := h.add_two_le_card hG
  have hp := param_eq G h (by omega)
  have h1 : n - k - 1 ≤ k ^ 2 :=
    calc n - k - 1 ≤ (n - k - 1) * μ := Nat.le_mul_of_pos_right _ hμ
      _ = k * (k - ℓ - 1) := hp.symm
      _ ≤ k * k := Nat.mul_le_mul_left _ (by omega)
      _ = k ^ 2 := (sq k).symm
  omega

/-- The matrix identity `A² = (k - μ) I + (λ - μ) A + μ J`. -/
lemma adjMatrix_sq_eq (h : G.IsSRGWith n k ℓ μ) :
    G.adjMatrix ℝ ^ 2 = ((k : ℝ) - μ) • (1 : Matrix V V ℝ) + ((ℓ : ℝ) - μ) • G.adjMatrix ℝ +
      (μ : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  rw [h.matrix_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, adjMatrix_apply, compl_adj, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases ha : G.Adj i j
    · simp [hij, ha]
    · simp [hij, ha]

/-- The identity `A² x = (k - μ) x + (λ - μ) A x + μ (∑ x) 𝟙`. -/
lemma adjMatrix_mulVec_mulVec (h : G.IsSRGWith n k ℓ μ) (x : V → ℝ) :
    G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ((k : ℝ) - μ) • x + ((ℓ : ℝ) - μ) • (G.adjMatrix ℝ *ᵥ x) +
        fun _ => (μ : ℝ) * ∑ i, x i := by
  rw [mulVec_mulVec, ← sq, h.adjMatrix_sq_eq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, one_mulVec]
  ext i
  simp [mulVec, dotProduct, Finset.mul_sum]

omit [DecidableEq V] in
/-- The column sums of `A` are `k`. -/
lemma sum_adjMatrix_mulVec (h : G.IsSRGWith n k ℓ μ) (x : V → ℝ) :
    ∑ i, (G.adjMatrix ℝ *ᵥ x) i = k * ∑ i, x i := by
  have h1 : (1 : V → ℝ) ᵥ* G.adjMatrix ℝ = fun _ => (k : ℝ) := by
    ext j
    simp [adjMatrix_vecMul_apply, h.regular j]
  calc ∑ i, (G.adjMatrix ℝ *ᵥ x) i = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
        simp [dotProduct]
    _ = ((1 : V → ℝ) ᵥ* G.adjMatrix ℝ) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = k * ∑ i, x i := by rw [h1]; simp [dotProduct, Finset.mul_sum]

/-- `s` is an eigenvalue of the adjacency matrix, provided `G` is neither complete nor empty. -/
theorem srgEigS_mem_spectrum (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hk : 0 < k) :
    srgEigS k ℓ μ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have hμk := h.mu_le hG
  obtain ⟨v, -, -, -⟩ := exists_ne_not_adj_of_ne_top hG
  obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [h.regular v]; exact hk)
  set A := G.adjMatrix ℝ with hAdef
  set r := srgEigR k ℓ μ with hr
  set s := srgEigS k ℓ μ with hs
  set e : V → ℝ := Pi.single v 1 - Pi.single u 1 with he
  have hesum : ∑ i, e i = 0 := by simp [he]
  set z : V → ℝ := A *ᵥ e - r • e with hz
  have hz0 : z ≠ 0 := by
    intro hz0
    have := congrFun hz0 v
    have hr0 := srgEigR_nonneg (ℓ := ℓ) hμk
    simp [hz, he, hAdef, mulVec_sub, hu.ne, hu] at this
    linarith
  have hAz : A *ᵥ z = s • z := by
    have h2 := h.adjMatrix_mulVec_mulVec e
    rw [hesum] at h2
    have hadd := srgEigR_add_srgEigS k ℓ μ
    have hmul := srgEigR_mul_srgEigS (ℓ := ℓ) hμk
    rw [hz, mulVec_sub, mulVec_smul, h2]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
    linear_combination (e i) * hmul - (A *ᵥ e) i * hadd
  have hMz : (algebraMap ℝ (Matrix V V ℝ) s - A) *ᵥ z = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hAz, sub_self]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz0, hMz⟩

/-- Every eigenvalue of `A` is `k`, `r` or `s`. -/
lemma eigenvalue_cases (h : G.IsSRGWith n k ℓ μ) (hμk : μ ≤ k) {x : V → ℝ} (hx : x ≠ 0) {θ : ℝ}
    (hAx : G.adjMatrix ℝ *ᵥ x = θ • x) :
    θ = k ∨ θ = srgEigR k ℓ μ ∨ θ = srgEigS k ℓ μ := by
  by_cases hθ : θ = k
  · exact Or.inl hθ
  right
  have hsum := h.sum_adjMatrix_mulVec x
  rw [hAx] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hx0 : ∑ i, x i = 0 := by
    have : (θ - k) * ∑ i, x i = 0 := by linear_combination hsum
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h') hθ
    · exact h'
  have h2 := h.adjMatrix_mulVec_mulVec x
  rw [hAx, mulVec_smul, hAx, hx0] at h2
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (funext hc)
  have h3 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at h3
  have hadd := srgEigR_add_srgEigS k ℓ μ
  have hmul := srgEigR_mul_srgEigS (ℓ := ℓ) hμk
  have hq : (θ - srgEigR k ℓ μ) * (θ - srgEigS k ℓ μ) = 0 := by
    apply mul_left_cancel₀ hi
    linear_combination h3 + (x i) * hmul - (x i * θ) * hadd
  rcases mul_eq_zero.mp hq with h' | h'
  · exact Or.inl (sub_eq_zero.mp h')
  · exact Or.inr (sub_eq_zero.mp h')

/-- The eigenvalues of `A` sum to `tr A = 0`. -/
lemma sum_eigenvalues (hA : (G.adjMatrix ℝ).IsHermitian) : ∑ j, hA.eigenvalues j = 0 := by
  have := hA.trace_eq_sum_eigenvalues
  rw [trace_adjMatrix] at this
  simpa using this.symm

/-- The squares of the eigenvalues of `A` sum to `tr A² = nk`. -/
lemma sum_eigenvalues_sq (h : G.IsSRGWith n k ℓ μ) (hA : (G.adjMatrix ℝ).IsHermitian) :
    ∑ j, hA.eigenvalues j ^ 2 = n * k := by
  have h1 : (G.adjMatrix ℝ ^ 2).trace = ∑ j, hA.eigenvalues j ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    simp
  have h2 : (G.adjMatrix ℝ ^ 2).trace = n * k := by
    rw [sq, trace]
    simp only [diag_apply, adjMatrix_mul_self_apply_self, h.regular _, Finset.sum_const,
      Finset.card_univ, h.card, nsmul_eq_mul]
  rw [← h1, h2]

/-- **Conference graphs** ([BvM, §1.1.4]). If the eigenvalues `r, s` are not integers (equivalently,
the discriminant is not a perfect square), then `n = (2s + 1)²`. (The proof shows
`(n, k, λ, μ) = (4t + 1, 2t, t - 1, t)`.) -/
theorem card_eq_of_not_isSquare (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμk : μ < k)
    (hsq : ¬ IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ))) :
    (n : ℝ) = (2 * srgEigS k ℓ μ + 1) ^ 2 := by
  have hl2 := h.lam_add_two_le hG hμ
  have hn2 := h.add_two_le_card hG
  have hpar := h.param_eq_real hG hμ
  have hirr : Irrational (Real.sqrt (srgDisc k ℓ μ)) := by
    have hD : srgDisc k ℓ μ = (((((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) : ℤ)) : ℝ) := by
      unfold srgDisc
      push_cast
      ring
    rw [hD, irrational_sqrt_intCast_iff]
    refine ⟨hsq, ?_⟩
    have : (μ : ℤ) < k := by exact_mod_cast hμk
    nlinarith [sq_nonneg ((ℓ : ℤ) - μ)]
  have hadd := srgEigR_add_srgEigS k ℓ μ
  have hmul := srgEigR_mul_srgEigS (ℓ := ℓ) hμk.le
  set q := Real.sqrt (srgDisc k ℓ μ) with hq
  have hrq : srgEigR k ℓ μ = ((ℓ : ℝ) - μ + q) / 2 := rfl
  have hsq' : srgEigS k ℓ μ = ((ℓ : ℝ) - μ - q) / 2 := rfl
  set r := srgEigR k ℓ μ with hr
  set s := srgEigS k ℓ μ with hs
  -- `k`, `r`, `s` are pairwise distinct since `q` is irrational
  have hkr : (k : ℝ) ≠ r := by
    intro hkr
    apply hirr
    refine ⟨2 * k - ((ℓ : ℚ) - μ), ?_⟩
    push_cast
    linarith
  have hks : (k : ℝ) ≠ s := by
    intro hks
    apply hirr
    refine ⟨((ℓ : ℚ) - μ) - 2 * k, ?_⟩
    push_cast
    linarith
  have hrs : r ≠ s := by
    intro hrs
    apply hirr
    refine ⟨0, ?_⟩
    push_cast
    linarith
  have hA := G.isHermitian_adjMatrix ℝ
  have hcases : ∀ j, hA.eigenvalues j = k ∨ hA.eigenvalues j = r ∨ hA.eigenvalues j = s :=
    fun j => h.eigenvalue_cases hμk.le
      ((WithLp.ofLp_eq_zero 2).ne.2 <| hA.eigenvectorBasis.orthonormal.ne_zero j)
      (hA.mulVec_eigenvectorBasis j)
  have hsum1 := sum_eigenvalues hA
  have hsum2 := h.sum_eigenvalues_sq hA
  set θ := hA.eigenvalues with hθ
  set a := (Finset.univ.filter (fun j => θ j = k)).card with ha
  set f := (Finset.univ.filter (fun j => θ j = r)).card with hf
  set g := (Finset.univ.filter (fun j => θ j = s)).card with hg
  have key : ∀ φ : ℝ → ℝ, ∑ j, φ (θ j) = φ k * a + φ r * f + φ s * g := by
    intro φ
    have : ∀ j, φ (θ j) = φ k * (if θ j = k then 1 else 0) + φ r * (if θ j = r then 1 else 0) +
        φ s * (if θ j = s then 1 else 0) := by
      intro j
      rcases hcases j with hj | hj | hj <;>
        simp [hj, hkr, hks, hrs, hkr.symm, hks.symm, hrs.symm]
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    rfl
  have hE0 : (n : ℝ) = a + f + g := by
    have := key (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul, mul_one, one_mul] at this
    exact this
  have hE1 : (a : ℝ) * k + f * r + g * s = 0 := by
    have := key id
    simp only [id] at this
    rw [hsum1] at this
    linarith
  have hE2 : (a : ℝ) * k ^ 2 + f * r ^ 2 + g * s ^ 2 = n * k := by
    have := key (fun x => x ^ 2)
    rw [hsum2] at this
    linarith
  -- irrationality of `q` forces `f = g`
  have hfg : (f : ℝ) = g := by
    by_contra hne
    have hne' : (f : ℝ) - g ≠ 0 := sub_ne_zero.mpr hne
    apply hirr
    refine ⟨-(2 * a * k + (f + g) * ((ℓ : ℚ) - μ)) / ((f : ℚ) - g), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    rw [hrq, hsq'] at hE1
    linear_combination -2 * hE1
  have e1 : (a : ℝ) * k + f * ((ℓ : ℝ) - μ) = 0 := by
    rw [← hfg] at hE1
    linear_combination hE1 - (f : ℝ) * hadd
  have hrs2 : r ^ 2 + s ^ 2 = ((ℓ : ℝ) - μ) ^ 2 + 2 * ((k : ℝ) - μ) := by
    linear_combination (r + s + ((ℓ : ℝ) - μ)) * hadd - 2 * hmul
  have e2 : (a : ℝ) * k ^ 2 + f * (((ℓ : ℝ) - μ) ^ 2 + 2 * ((k : ℝ) - μ)) = (a + 2 * f) * k := by
    rw [← hfg] at hE2 hE0
    rw [hE0] at hE2
    linear_combination hE2 - (f : ℝ) * hrs2
  have hfin : (f : ℝ) * (((ℓ : ℝ) - μ) ^ 2 - ((ℓ : ℝ) - μ) * ((k : ℝ) - 1) - 2 * μ) = 0 := by
    linear_combination e2 - ((k : ℝ) - 1) * e1
  have hf0 : (f : ℝ) ≠ 0 := by
    intro hf0
    rw [hf0] at e1 hfg
    have hk0 : (k : ℝ) ≠ 0 := by
      have : 0 < k := by omega
      positivity
    have ha0 : (a : ℝ) = 0 := by
      have : (a : ℝ) * k = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' hk0
    have : (n : ℝ) = 0 := by rw [hE0, ha0, hf0, ← hfg]; ring
    have : n = 0 := by exact_mod_cast this
    omega
  have hR : ((μ : ℝ) - ℓ) ^ 2 + ((μ : ℝ) - ℓ) * ((k : ℝ) - 1) - 2 * μ = 0 := by
    rcases mul_eq_zero.mp hfin with h' | h'
    · exact absurd h' hf0
    · linear_combination h'
  have hZ : ((μ : ℤ) - ℓ) ^ 2 + ((μ : ℤ) - ℓ) * ((k : ℤ) - 1) - 2 * μ = 0 := by
    exact_mod_cast hR
  have hl2Z : (ℓ : ℤ) + 2 ≤ k := by exact_mod_cast hl2
  have hμZ : (0 : ℤ) < μ := by exact_mod_cast hμ
  have hμkZ : (μ : ℤ) < k := by exact_mod_cast hμk
  have hℓ0 : (0 : ℤ) ≤ ℓ := by positivity
  have hd1 : (μ : ℤ) - ℓ = 1 := by
    rcases lt_trichotomy ((μ : ℤ) - ℓ) 1 with hlt | heq | hgt
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -((μ : ℤ) - ℓ) by omega)
        (show (0 : ℤ) ≤ ((μ : ℤ) - ℓ) + k - 1 by omega)]
    · exact heq
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ ((μ : ℤ) - ℓ) - 2 by omega)
        (show (0 : ℤ) ≤ ((μ : ℤ) - ℓ) + k - 1 by omega)]
  have hkZ : (k : ℤ) = 2 * μ := by
    rw [hd1] at hZ
    linarith
  have hℓR : (ℓ : ℝ) = μ - 1 := by
    have : (ℓ : ℤ) = μ - 1 := by linarith
    exact_mod_cast this
  have hkR : (k : ℝ) = 2 * μ := by exact_mod_cast hkZ
  have hμR : (μ : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) = 4 * μ + 1 := by
    rw [hkR, hℓR] at hpar
    apply mul_right_cancel₀ hμR
    linear_combination -hpar
  have hDn : srgDisc k ℓ μ = n := by
    unfold srgDisc
    rw [hkR, hℓR, hnR]
    ring
  have hqn : q ^ 2 = n := by
    rw [hq, hDn]
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  rw [hsq', hℓR]
  linear_combination -hqn

/-- If the discriminant is a perfect square, the smallest eigenvalue is `s = -m` for an integer
`m ≥ 2` (for nontrivial SRGs). -/
theorem exists_eq_neg_of_isSquare (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hμk : μ < k) (hsq : IsSquare (((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ))) :
    ∃ m : ℕ, 2 ≤ m ∧ srgEigS k ℓ μ = -m := by
  have hl2 := h.lam_add_two_le hG hμ
  obtain ⟨t, ht⟩ := hsq
  set u : ℤ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have hu2 : ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = u ^ 2 := by rw [ht, hu, sq_abs, sq]
  have hsqrt : Real.sqrt (srgDisc k ℓ μ) = u := by
    have hD : srgDisc k ℓ μ = (u : ℝ) ^ 2 := by
      have := congrArg (Int.cast (R := ℝ)) hu2
      push_cast at this
      unfold srgDisc
      exact this
    rw [hD, Real.sqrt_sq (by exact_mod_cast hu0)]
  have heven : Even (u - ((ℓ : ℤ) - μ)) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h1 : Odd (u + ((ℓ : ℤ) - μ)) := by
      have : u + ((ℓ : ℤ) - μ) = (u - ((ℓ : ℤ) - μ)) + 2 * ((ℓ : ℤ) - μ) := by ring
      rw [this]
      exact hodd.add_even (even_two_mul _)
    have h2 := hodd.mul h1
    have h3 : (u - ((ℓ : ℤ) - μ)) * (u + ((ℓ : ℤ) - μ)) = 2 * (2 * ((k : ℤ) - μ)) := by
      linear_combination -hu2
    rw [h3] at h2
    exact (Int.not_even_iff_odd.mpr h2) (even_two_mul _)
  obtain ⟨m, hm⟩ := heven
  have hmm : m * (m + ((ℓ : ℤ) - μ)) = (k : ℤ) - μ := by
    have : u = ((ℓ : ℤ) - μ) + 2 * m := by linarith
    rw [this] at hu2
    have h4 : 4 * (m * (m + ((ℓ : ℤ) - μ))) = 4 * ((k : ℤ) - μ) := by linear_combination -hu2
    exact mul_left_cancel₀ (by norm_num) h4
  have hμkZ : (μ : ℤ) < k := by exact_mod_cast hμk
  have hl2Z : (ℓ : ℤ) + 2 ≤ k := by exact_mod_cast hl2
  have hm1 : 1 ≤ m := by
    by_contra hc
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ -m by omega)
      (show (0 : ℤ) ≤ m + ((ℓ : ℤ) - μ) by omega)]
  have hm2 : 2 ≤ m := by
    by_contra hc
    have h1 : m = 1 := by omega
    rw [h1] at hmm
    linarith
  have hs : srgEigS k ℓ μ = -(m : ℝ) := by
    unfold srgEigS
    rw [hsqrt]
    have : (u : ℝ) = ((ℓ : ℝ) - μ) + 2 * m := by
      have : u = ((ℓ : ℤ) - μ) + 2 * m := by linarith
      exact_mod_cast this
    rw [this]
    ring
  lift m to ℕ using (by omega)
  refine ⟨m, by exact_mod_cast hm2, ?_⟩
  rw [hs]
  push_cast
  ring

end SimpleGraph.IsSRGWith
