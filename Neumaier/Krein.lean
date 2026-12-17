/-
# The Krein condition and the absolute bound

Let `G` be a strongly regular graph with parameters `(n, k, λ, μ)`, `G ≠ ⊤`, `0 < μ < k`, and
smallest eigenvalue `s = -m` with `m > 1`; let `r = srgEigR k λ μ` be the other nontrivial
eigenvalue. With `c = (k + m)/n` and `N = r + m`, the matrix

  `E = (A + m I - c J) / N`

is the orthogonal projection onto the `r`-eigenspace: `A M = r M` and `J M = 0` for
`M = A + m I - c J`, so `M² = N M` (`matM_mul_matM`).

* `krein` (Neumaier's inequality (7)): `μ (r + 2m - m²) ≤ r (m - 1)(r + m²)`. This is
  `∑ E(x, y)³ ≥ 0` (`sum_cube_nonneg`), evaluated with the three values of the entries of `E`.
* `absolute_bound` (Neumaier's inequality (8)): the multiplicity `f = k (m - 1)(k + m)/(μ (r + m))`
  of `r` satisfies `2n ≤ f (f + 3)`. Here `f = tr E = rank E`, the entrywise square `F = E ∘ E` has
  rank at most `C(f + 1, 2)` (`rank_sq_le`), and `F` is injective on the kernel of `E`: for
  `E w = 0`, `N² wᵀ F w = m (m - 1) |w|² + c (1 - c) (∑ w)²` with `0 ≤ c ≤ 1`.
-/
import SRG.Basic
import Neumaier.Idempotent

open Matrix Finset

namespace Neumaier

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-! ### Parameters -/

/-! ### The all-ones matrix -/

local notation "𝐉" => (Matrix.of fun (_ : V) (_ : V) => (1 : ℝ))

omit [DecidableEq V] in
theorem adj_mul_ones (h : G.IsSRGWith n k ℓ μ) : G.adjMatrix ℝ * 𝐉 = (k : ℝ) • 𝐉 := by
  ext x y
  rw [SimpleGraph.adjMatrix_mul_apply]
  simp [h.regular x]

omit [DecidableEq V] in
theorem ones_mul_adj (h : G.IsSRGWith n k ℓ μ) : 𝐉 * G.adjMatrix ℝ = (k : ℝ) • 𝐉 := by
  ext x y
  rw [SimpleGraph.mul_adjMatrix_apply]
  simp [h.regular y]

omit [DecidableEq V] in
theorem ones_mul_ones (h : G.IsSRGWith n k ℓ μ) : 𝐉 * 𝐉 = (n : ℝ) • 𝐉 := by
  ext x y
  simp [Matrix.mul_apply, h.card]

omit [DecidableEq V] in
/-- `∑ₓ ∑ᵧ (α A(x, y) + β I(x, y) + γ) = n (α k + β + γ n)`. -/
theorem sum_sum_comb [DecidableEq V] (h : G.IsSRGWith n k ℓ μ) (α β γ : ℝ) :
    ∑ x, ∑ y, (α * (if G.Adj x y then 1 else 0) + β * (if x = y then 1 else 0) + γ) =
      n * (α * k + β + γ * n) := by
  have hA : ∀ x, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) = k := by
    intro x
    rw [Finset.sum_boole, ← h.regular x, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hA]
  simp [h.card]
  ring

omit [DecidableEq V] in
/-- `wᵀ (a A + b I + d J) w = a wᵀ A w + b |w|² + d (∑ w)²`. -/
theorem dot_comb [DecidableEq V] (a b d : ℝ) (w : V → ℝ) :
    w ⬝ᵥ ((a • G.adjMatrix ℝ + b • 1 + d • 𝐉) *ᵥ w) =
      a * (w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w)) + b * (w ⬝ᵥ w) + d * (∑ i, w i) ^ 2 := by
  have hJ : 𝐉 *ᵥ w = fun _ => ∑ i, w i := by
    ext
    simp [mulVec, dotProduct]
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hJ,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp [dotProduct, sq, Finset.sum_mul]

/-! ### The matrix `M = A + m I - c J` -/

variable (G) in
/-- `M = A + m I - c J`. -/
noncomputable def matM (m c : ℝ) : Matrix V V ℝ := G.adjMatrix ℝ + m • 1 - c • 𝐉

omit [Fintype V] in
theorem matM_apply (m c : ℝ) (x y : V) :
    matM G m c x y = (if G.Adj x y then 1 else 0) + m * (if x = y then 1 else 0) - c := by
  simp [matM, SimpleGraph.adjMatrix_apply, Matrix.one_apply]

omit [Fintype V] in
theorem matM_transpose (m c : ℝ) : (matM G m c)ᵀ = matM G m c := by
  have hJ : (𝐉)ᵀ = 𝐉 := by
    ext
    simp
  rw [matM, transpose_sub, transpose_add, transpose_smul, transpose_smul, transpose_one,
    SimpleGraph.transpose_adjMatrix, hJ]

/-- `A M = r M`. -/
theorem adj_mul_matM (h : G.IsSRGWith n k ℓ μ) {r m c : ℝ} (hrm : r - m = ℓ - μ)
    (hk : (k : ℝ) - μ = r * m) (hμc : (μ : ℝ) = c * (k - r)) :
    G.adjMatrix ℝ * matM G m c = r • matM G m c := by
  rw [matM, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one, adj_mul_ones h, ← sq,
    h.adjMatrix_sq_eq, smul_smul]
  linear_combination (norm := module) hk • (1 : Matrix V V ℝ) - hrm • G.adjMatrix ℝ + hμc • 𝐉

/-- `J M = 0`. -/
theorem ones_mul_matM (h : G.IsSRGWith n k ℓ μ) {m c : ℝ} (hc : (k : ℝ) + m = c * n) :
    𝐉 * matM G m c = 0 := by
  rw [matM, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ones_mul_adj h,
    ones_mul_ones h, smul_smul]
  linear_combination (norm := module) hc • 𝐉

/-- `M² = (r + m) M`. -/
theorem matM_mul_matM (h : G.IsSRGWith n k ℓ μ) {r m c : ℝ} (hrm : r - m = ℓ - μ)
    (hk : (k : ℝ) - μ = r * m) (hμc : (μ : ℝ) = c * (k - r)) (hc : (k : ℝ) + m = c * n) :
    matM G m c * matM G m c = (r + m) • matM G m c := by
  nth_rewrite 1 [matM]
  rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, adj_mul_matM h hrm hk hμc,
    ones_mul_matM h hc]
  module

/-! ### The Krein condition and the absolute bound -/

section

variable (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμk : μ < k) {m : ℝ} (hm : 1 < m)
  (hs : srgEigS k ℓ μ = -m)
include h hG hμ hμk hm hs

/-- The common setup: `E = (r + m)⁻¹ M` is a symmetric idempotent with the stated entries, and
the scalar facts used below. -/
theorem setup :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ (k : ℝ) + m = c * n ∧ c * (k - srgEigR k ℓ μ) = μ ∧
      0 < srgEigR k ℓ μ ∧ 0 < (k : ℝ) - srgEigR k ℓ μ ∧ (0 : ℝ) < n ∧
      (n : ℝ) * μ = ((k : ℝ) - srgEigR k ℓ μ) * (k + m) ∧ (k : ℝ) - μ = srgEigR k ℓ μ * m ∧
      ((srgEigR k ℓ μ + m)⁻¹ • matM G m c) * ((srgEigR k ℓ μ + m)⁻¹ • matM G m c) =
        (srgEigR k ℓ μ + m)⁻¹ • matM G m c ∧
      ((srgEigR k ℓ μ + m)⁻¹ • matM G m c)ᵀ = (srgEigR k ℓ μ + m)⁻¹ • matM G m c := by
  obtain ⟨hr0, hrm, hk⟩ := params_of_srgEigS hμk.le hs
  set r := srgEigR k ℓ μ
  have hnμ := h.card_mul_mu hG hμ hrm hk
  have hn : (0 : ℝ) < n := by
    have := h.add_two_le_card hG
    exact_mod_cast (by omega : 0 < n)
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hkμ : (μ : ℝ) < k := by exact_mod_cast hμk
  have hr : 0 < r := by nlinarith
  have hkr : 0 < (k : ℝ) - r := by nlinarith
  set c := ((k : ℝ) + m) / n with hcdef
  have hc : (k : ℝ) + m = c * n := by rw [hcdef]; field_simp
  have hcu : c * (k - r) = μ := by
    rw [hcdef, div_mul_eq_mul_div, div_eq_iff hn.ne']
    linarith
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    have e : ((n : ℝ) - k - m) * μ = (k + m) * (r * (m - 1)) := by
      linear_combination hnμ + ((k : ℝ) + m) * hk
    have h1 : 0 ≤ ((n : ℝ) - k - m) * μ := by
      rw [e]
      have : 0 ≤ r * (m - 1) := mul_nonneg hr0 (by linarith)
      positivity
    have h2 : (k : ℝ) + m ≤ n := by
      have := nonneg_of_mul_nonneg_left h1 hμR
      linarith
    rw [hcdef, div_le_one hn]
    exact h2
  have hN : r + m ≠ 0 := by linarith
  have hMM := matM_mul_matM h hrm hk hcu.symm hc
  refine ⟨c, hc0, hc1, hc, hcu, hr, hkr, hn, hnμ, hk, ?_, ?_⟩
  · rw [smul_mul_smul_comm, hMM, smul_smul]
    congr 1
    field_simp
  · rw [transpose_smul, matM_transpose]

/-- **Krein condition** (Neumaier's inequality (7)): `μ (r + 2m - m²) ≤ r (m - 1)(r + m²)`. -/
theorem krein :
    (μ : ℝ) * (srgEigR k ℓ μ + 2 * m - m ^ 2) ≤
      srgEigR k ℓ μ * (m - 1) * (srgEigR k ℓ μ + m ^ 2) := by
  obtain ⟨c, -, -, hc, hcu, hr, hkr, hn, hnμ, hk, hEE, hEt⟩ := setup h hG hμ hμk hm hs
  set r := srgEigR k ℓ μ
  set N := r + m
  have hN : 0 < N := by positivity
  set E := N⁻¹ • matM G m c
  have hcube : ∀ x y, E x y ^ 3 =
      N⁻¹ ^ 3 * ((1 - c) ^ 3 + c ^ 3) * (if G.Adj x y then 1 else 0) +
        N⁻¹ ^ 3 * ((m - c) ^ 3 + c ^ 3) * (if x = y then 1 else 0) + (-(N⁻¹ ^ 3 * c ^ 3)) := by
    intro x y
    simp only [E, Matrix.smul_apply, matM_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [SimpleGraph.irrefl, ite_false, ite_true]
      ring
    · by_cases ha : G.Adj x y
      · simp only [ha, hxy, ite_true, ite_false]
        ring
      · simp only [ha, hxy, ite_false]
        ring
  have h3 := sum_cube_nonneg E hEt hEE
  simp_rw [hcube] at h3
  rw [sum_sum_comb h] at h3
  have hS3 : 0 ≤ (k : ℝ) * ((1 - c) ^ 3 + c ^ 3) + (m - c) ^ 3 + c ^ 3 - n * c ^ 3 := by
    have h4 : 0 ≤ N⁻¹ ^ 3 * ((k : ℝ) * ((1 - c) ^ 3 + c ^ 3) + (m - c) ^ 3 + c ^ 3 - n * c ^ 3) := by
      have e : (n : ℝ) * (N⁻¹ ^ 3 * ((1 - c) ^ 3 + c ^ 3) * k + N⁻¹ ^ 3 * ((m - c) ^ 3 + c ^ 3) +
          -(N⁻¹ ^ 3 * c ^ 3) * n) =
          n * (N⁻¹ ^ 3 * ((k : ℝ) * ((1 - c) ^ 3 + c ^ 3) + (m - c) ^ 3 + c ^ 3 - n * c ^ 3)) := by
        ring
      rw [e] at h3
      exact nonneg_of_mul_nonneg_right (by linarith) hn
    exact nonneg_of_mul_nonneg_right h4 (by positivity)
  -- the identity `S₃ (k - r)³ = -(m - 1) k (k - r) K`
  have hid : ((k : ℝ) * ((1 - c) ^ 3 + c ^ 3) + (m - c) ^ 3 + c ^ 3 - n * c ^ 3) * ((k : ℝ) - r) ^ 3 =
      -((m - 1) * k * ((k : ℝ) - r) *
        ((μ : ℝ) * (r + 2 * m - m ^ 2) - r * (m - 1) * (r + m ^ 2))) := by
    linear_combination
      (-c^2*k^2*n + 2*c^2*k*n*r - c^2*n*r^2 + 3*c*k^3 + 3*c*k^2*m - 6*c*k^2*r - 6*c*k*m*r -
        c*k*μ*n + 3*c*k*r^2 + 3*c*m*r^2 + c*μ*n*r - 3*k^3 - 3*k^2*m^2 + 3*k^2*μ + 6*k^2*r +
        6*k*m^2*r + 3*k*m*μ - 3*k*μ*r - 3*k*r^2 - 3*m^2*r^2 - 3*m*μ*r - μ^2*n) * hcu +
      (-μ^2) * hnμ +
      (-(-k + r)*(k^2 + k*m^3 + k*m*r - 2*k*μ - 2*k*r - m^2*r - 2*m*μ)) * hk
  have hP : 0 < (m - 1) * k * ((k : ℝ) - r) := by
    have : (0 : ℝ) < k := by exact_mod_cast (hμ.trans hμk)
    have : 0 < m - 1 := by linarith
    positivity
  by_contra hcon
  push Not at hcon
  have h5 : 0 < (m - 1) * k * ((k : ℝ) - r) *
      ((μ : ℝ) * (r + 2 * m - m ^ 2) - r * (m - 1) * (r + m ^ 2)) := mul_pos hP (by linarith)
  have h6 : 0 ≤ ((k : ℝ) * ((1 - c) ^ 3 + c ^ 3) + (m - c) ^ 3 + c ^ 3 - n * c ^ 3) *
      ((k : ℝ) - r) ^ 3 := mul_nonneg hS3 (by positivity)
  linarith

/-- **Absolute bound** (Neumaier's inequality (8)): the multiplicity
`f = k (m - 1)(k + m) / (μ (r + m))` of the eigenvalue `r` satisfies `2n ≤ f (f + 3)`. -/
theorem absolute_bound :
    ∃ f : ℝ, f * (μ * (srgEigR k ℓ μ + m)) = k * (m - 1) * (k + m) ∧ 2 * (n : ℝ) ≤ f * (f + 3) := by
  obtain ⟨c, hc0, hc1, hc, hcu, hr, hkr, hn, hnμ, hk, hEE, hEt⟩ := setup h hG hμ hμk hm hs
  set r := srgEigR k ℓ μ
  set N := r + m
  have hN : 0 < N := by positivity
  set E := N⁻¹ • matM G m c
  set F : Matrix V V ℝ := Matrix.of fun x y => E x y ^ 2
  have hEc : E = N⁻¹ • G.adjMatrix ℝ + (N⁻¹ * m) • 1 + (-(N⁻¹ * c)) • 𝐉 := by
    simp only [E, matM]
    module
  have hF : F = (N⁻¹ ^ 2 * ((1 - c) ^ 2 - c ^ 2)) • G.adjMatrix ℝ +
      (N⁻¹ ^ 2 * ((m - c) ^ 2 - c ^ 2)) • 1 + (N⁻¹ ^ 2 * c ^ 2) • 𝐉 := by
    ext x y
    simp only [F, E, Matrix.of_apply, Matrix.smul_apply, matM_apply, smul_eq_mul, Matrix.add_apply,
      SimpleGraph.adjMatrix_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [SimpleGraph.irrefl, ite_false, ite_true]
      ring
    · by_cases ha : G.Adj x y
      · simp only [ha, hxy, ite_true, ite_false]
        ring
      · simp only [ha, hxy, ite_false]
        ring
  -- `F` is injective on the kernel of `E`
  have hinj : ∀ w, E *ᵥ w = 0 → F *ᵥ w = 0 → w = 0 := by
    intro w h1 h2
    have e1 : w ⬝ᵥ (E *ᵥ w) = 0 := by rw [h1, dotProduct_zero]
    have e2 : w ⬝ᵥ (F *ᵥ w) = 0 := by rw [h2, dotProduct_zero]
    rw [hEc, dot_comb] at e1
    rw [hF, dot_comb] at e2
    have key : N⁻¹ ^ 2 * (m * (m - 1) * (w ⬝ᵥ w) + c * (1 - c) * (∑ i, w i) ^ 2) = 0 := by
      linear_combination e2 - (N⁻¹ * (1 - 2 * c)) * e1
    have hq : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hNi : 0 < N⁻¹ ^ 2 := by positivity
    have hmm : 0 < m * (m - 1) := mul_pos (by linarith) (by linarith)
    have hcc : 0 ≤ c * (1 - c) * (∑ i, w i) ^ 2 :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) (sq_nonneg _)
    have h0 : m * (m - 1) * (w ⬝ᵥ w) + c * (1 - c) * (∑ i, w i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h hNi.ne'
      · exact h
    have hww : w ⬝ᵥ w = 0 := by
      have : m * (m - 1) * (w ⬝ᵥ w) = 0 := by
        have : 0 ≤ m * (m - 1) * (w ⬝ᵥ w) := mul_nonneg hmm.le hq
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hmm.ne'
      · exact h
    exact dotProduct_self_eq_zero.mp hww
  -- the rank bounds
  have hcard := card_le_rank_add_rank E F hinj
  have hrkF := rank_sq_le E
  have htr : E.trace = E.rank := trace_eq_rank E hEE
  set f := E.rank
  have htr' : E.trace = n * (N⁻¹ * (m - c)) := by
    simp only [Matrix.trace, Matrix.diag, E, Matrix.smul_apply, matM_apply, smul_eq_mul,
      SimpleGraph.irrefl, ite_false, ite_true, Finset.sum_const, Finset.card_univ, h.card,
      nsmul_eq_mul]
    ring
  have hfN : (f : ℝ) * N = n * (m - c) := by
    rw [← htr, htr']
    field_simp
  refine ⟨f, ?_, ?_⟩
  · linear_combination (μ : ℝ) * hfN + (μ : ℝ) * hc + m * hnμ + ((k : ℝ) + m) * hk
  · have h2 : 2 * (f + 1).choose 2 = (f + 1) * f := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (f + 1)).two_dvd
    have h3 : 2 * n ≤ (f + 1) * f + 2 * f := by
      rw [← h.card]
      linarith
    have h4 : (2 * n : ℝ) ≤ (f + 1) * f + 2 * f := by exact_mod_cast h3
    linarith

end

end Neumaier
