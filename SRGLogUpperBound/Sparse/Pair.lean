/-
# The sparse range, Lemma 6.1 and Lemma 6.3

`SparseRange G n d ℓ μ m`: `G` is a primitive SRG with `d ≤ (n-1)/2`, least eigenvalue `-m` and
`8μ < λ ≤ 3mμ`. The edge excess is `R = (d - μ)/((m - 1)μ)` (`edgeExcess`).

* `norm_adj_sq_le` — the spectral bound behind (S1): for `f ⊥ 𝟙`, `‖Af‖² ≤ θ² ‖f‖²`, where
  `θ ≥ m` and `-m` are the restricted eigenvalues. It follows from the identity
  `‖Af‖² = θm‖f‖² + (θ - m)⟨Af, f⟩` and the Cauchy–Schwarz inequality, without diagonalising.
* `SparseRange.sparsePair` — **Lemma 6.1**: for `n > 2048·45⁸`, `(m, R)` is a sparse pair with
  constant `8`. The bound `κ ≤ 8m⁴` uses Neumaier's theorem (`Neumaier.neumaierMuBound`).
* `SparseRange.rescale` — **Lemma 6.3**: if `κ < m²` and `dμ/n ≥ ε₀ > 0`, then for `n ≥ ε₀⁻⁵`
  the pair `(u, v) = (√κ, n/(du))` (`rescaleU`, `rescaleV`) is a sparse pair with constant
  `max 8 ε₀⁻¹`.
-/
import SRGLogUpperBound.Sparse.Endgame
import SRGLogUpperBound.Params
import Neumaier.MainTheorem

open Finset Matrix

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-! ### The spectral bound -/

omit [DecidableEq V] in
theorem adj_mulVec_eq (f : V → ℝ) (x : V) : (G.adjMatrix ℝ *ᵥ f) x = ∑ y ∈ nbhd G x, f y := by
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  congr 1
  ext; simp

omit [DecidableEq V] in
theorem dot_adj_symm (f g : V → ℝ) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) = (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ g := by
  rw [dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix]

/-- **The spectral bound.** If `θ ≥ m ≥ 0`, `θm = d - μ` and `θ - m = λ - μ`, then
`‖Af‖² ≤ θ² ‖f‖²` for every `f` with `∑ f = 0`. -/
theorem norm_adj_sq_le (h : G.IsSRGWith n d ℓ μ) {θ m : ℝ} (hθm : m ≤ θ) (hm0 : 0 ≤ m)
    (hprod : θ * m = (d : ℝ) - μ) (hdiff : θ - m = (ℓ : ℝ) - μ) (f : V → ℝ)
    (hf : ∑ x, f x = 0) :
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ θ ^ 2 * (f ⬝ᵥ f) := by
  set Af := G.adjMatrix ℝ *ᵥ f
  set a := f ⬝ᵥ Af
  set b := Af ⬝ᵥ Af
  set c := f ⬝ᵥ f
  have hb : b = θ * m * c + (θ - m) * a := by
    have h1 : b = f ⬝ᵥ (G.adjMatrix ℝ *ᵥ Af) := (dot_adj_symm f Af).symm
    have h2 := h.adjMatrix_mulVec_mulVec f
    rw [hf, mul_zero] at h2
    rw [h1, h2, hprod, hdiff]
    have : (fun _ : V => (0 : ℝ)) = 0 := rfl
    rw [this, add_zero, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  have hcs : a ^ 2 ≤ c * b := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ f Af
    simp only [a, b, c, dotProduct]
    simpa [sq] using this
  have hc : 0 ≤ c := by
    simp only [c, dotProduct]; exact sum_nonneg fun x _ => mul_self_nonneg _
  have ha : a ≤ θ * c := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < a + m * c := by nlinarith
    have h2 : 0 < a - θ * c := by linarith
    have h3 : (a - θ * c) * (a + m * c) = a ^ 2 - (θ - m) * a * c - θ * m * c ^ 2 := by ring
    have h4 : 0 < (a - θ * c) * (a + m * c) := mul_pos h2 h1
    rw [h3] at h4
    have : a ^ 2 - (θ - m) * a * c - θ * m * c ^ 2 ≤ c * (b - (θ - m) * a - θ * m * c) := by
      nlinarith
    rw [hb] at this
    nlinarith
  rw [hb]
  have : (θ - m) * a ≤ (θ - m) * (θ * c) := mul_le_mul_of_nonneg_left ha (by linarith)
  nlinarith

/-! ### The sparse range -/

variable (G) in
/-- The sparse range (Section 6). -/
structure SparseRange (n d ℓ μ m : ℕ) : Prop where
  srg : G.IsSRGWith n d ℓ μ
  ne_top : G ≠ ⊤
  mu_pos : 0 < μ
  mu_lt : μ < d
  half : 2 * d + 1 ≤ n
  two_le : 2 ≤ m
  eig : srgEigS d ℓ μ = -(m : ℝ)
  lam_gt : 8 * μ < ℓ
  lam_le : ℓ ≤ 3 * m * μ

/-- The edge excess `R = (d - μ)/((m - 1)μ)`. -/
noncomputable def edgeExcess (d μ m : ℕ) : ℝ := ((d : ℝ) - μ) / (((m : ℝ) - 1) * μ)

namespace SparseRange

variable {m : ℕ} (H : SparseRange G n d ℓ μ m)
include H

omit [DecidableEq V] in
/-- `θ = λ - μ + m` and `θ m = d - μ`. -/
theorem theta_mul : ((ℓ : ℝ) - μ + m) * m = (d : ℝ) - μ := by
  have hadd := srgEigR_add_srgEigS d ℓ μ
  have hmul := srgEigR_mul_srgEigS (ℓ := ℓ) H.mu_lt.le
  rw [H.eig] at hadd hmul
  have : srgEigR d ℓ μ = (ℓ : ℝ) - μ + m := by linarith
  rw [this] at hmul
  linarith

/-- **(S1)**: `‖Pf‖ ≤ ‖f‖/m` for `f ⊥ 𝟙`, where `P = A/d`. -/
theorem s1 (f : V → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, (∑ y ∈ nbhd G x, f y / d) ^ 2 ≤ (1 / (m : ℝ) ^ 2) * ∑ x, f x ^ 2 := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast H.two_le
  have hdR : (0 : ℝ) < d := by have := H.mu_pos; have := H.mu_lt; exact_mod_cast (by omega : 0 < d)
  have hμℓ : (μ : ℝ) ≤ ℓ := by exact_mod_cast (by have := H.lam_gt; omega : μ ≤ ℓ)
  set θ : ℝ := ℓ - μ + m
  have hθm : (m : ℝ) ≤ θ := by simp only [θ]; linarith
  have hprod : θ * m = (d : ℝ) - μ := H.theta_mul
  have key := norm_adj_sq_le H.srg hθm (by linarith) hprod (by simp only [θ]; ring) f hf
  -- `θ ≤ d/m`
  have hθd : θ * m ≤ d := by
    have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
    linarith
  have hlhs : ∑ x, (∑ y ∈ nbhd G x, f y / d) ^ 2 =
      ((G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) / (d : ℝ) ^ 2 := by
    simp only [dotProduct, adj_mulVec_eq, sum_div]
    exact sum_congr rfl fun x _ => by rw [← sum_div]; ring
  have hrhs : ∑ x, f x ^ 2 = f ⬝ᵥ f := by simp [dotProduct, sq]
  rw [hlhs, hrhs, div_le_iff₀ (by positivity)]
  have hc : 0 ≤ f ⬝ᵥ f := by simp only [dotProduct]; exact sum_nonneg fun x _ => mul_self_nonneg _
  have h1 : θ ^ 2 * (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have hθ0 : 0 ≤ θ * m := by nlinarith
    have := mul_self_le_mul_self hθ0 hθd
    nlinarith
  have h2 : θ ^ 2 ≤ (d : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact h1
  calc (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤ θ ^ 2 * (f ⬝ᵥ f) := key
    _ ≤ (d : ℝ) ^ 2 / (m : ℝ) ^ 2 * (f ⬝ᵥ f) := mul_le_mul_of_nonneg_right h2 hc
    _ = 1 / (m : ℝ) ^ 2 * (f ⬝ᵥ f) * (d : ℝ) ^ 2 := by field_simp

/-! ### Lemma 6.1 -/

theorem n_mul_mu : (n : ℝ) * μ = (d : ℝ) ^ 2 - d * ((ℓ : ℝ) - μ) - ((d : ℝ) - μ) := by
  have hp := param_identity G H.srg (by have := H.half; omega)
  have hl := mu_add_lam_lt H.srg H.ne_top H.mu_pos H.half
  obtain ⟨a, ha⟩ : ∃ a, d = a + ℓ + 1 := ⟨d - ℓ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, n = b + d + 1 := ⟨n - d - 1, by have := H.half; omega⟩
  have h1 : d - ℓ - 1 = a := by omega
  have h2 : n - d - 1 = b := by omega
  rw [h1, h2] at hp
  have hpR : (d : ℝ) * a = b * μ := by exact_mod_cast hp
  have haR : (d : ℝ) = a + ℓ + 1 := by exact_mod_cast ha
  have hbR : (n : ℝ) = b + d + 1 := by exact_mod_cast hb
  rw [hbR]
  linear_combination (-1 : ℝ) * hpR - (d : ℝ) * haR

omit [DecidableEq V] in
/-- The elementary estimates of Lemma 6.1, with `θ = λ - μ + m`. -/
theorem basic :
    (2 : ℝ) ≤ m ∧ (1 : ℝ) ≤ μ ∧ 8 * (μ : ℝ) + 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ 3 * m * μ ∧
      (0 : ℝ) < n ∧ 20 ≤ (d : ℝ) ∧ 14 * (μ : ℝ) < d ∧
      2 * ((ℓ : ℝ) - μ + m) ≤ d ∧ 7 * (μ : ℝ) + m < (ℓ : ℝ) - μ + m := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast H.two_le
  have hμ : (1 : ℝ) ≤ μ := by exact_mod_cast H.mu_pos
  have hℓ : 8 * (μ : ℝ) + 1 ≤ ℓ := by exact_mod_cast (H.lam_gt : 8 * μ + 1 ≤ ℓ)
  have hℓ3 : (ℓ : ℝ) ≤ 3 * m * μ := by exact_mod_cast H.lam_le
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := H.half; omega : 0 < n)
  have hth := H.theta_mul
  have hθ : 0 ≤ (ℓ : ℝ) - μ + m := by linarith
  have h2θ : 2 * ((ℓ : ℝ) - μ + m) ≤ ((ℓ : ℝ) - μ + m) * m := by nlinarith
  refine ⟨hm, hμ, hℓ, hℓ3, hn, ?_, ?_, by linarith, by linarith⟩
  · nlinarith
  · nlinarith

theorem mu_le_kappa : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n := by
  obtain ⟨hm, hμ, hℓ, -, hn, -, -, -, -⟩ := H.basic
  have h := H.n_mul_mu
  have hd : (μ : ℝ) ≤ d := by exact_mod_cast H.mu_lt.le
  rw [le_div_iff₀ hn]
  have : 0 ≤ (d : ℝ) * ((ℓ : ℝ) - μ) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem kappa_le_four_mu : (d : ℝ) ^ 2 / n ≤ 4 * μ := by
  obtain ⟨hm, hμ, hℓ, -, hn, hd20, hd14, h2θ, -⟩ := H.basic
  have h := H.n_mul_mu
  rw [div_le_iff₀ hn]
  have h1 : (d : ℝ) * ((ℓ : ℝ) - μ) ≤ d * (d / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 4 * (d : ℝ) ≤ d * d := by nlinarith
  nlinarith

theorem half_le_kappa : 1 / 2 ≤ (d : ℝ) ^ 2 / n := by
  obtain ⟨-, -, -, -, hn, hd20, -, -, -⟩ := H.basic
  have h := card_le_diam H.srg H.mu_pos (by have := H.half; omega)
  have hR : (n : ℝ) ≤ 1 + d + d * d := by exact_mod_cast h
  rw [le_div_iff₀ hn]
  nlinarith

omit [DecidableEq V] in
/-- `R · (m - 1)μ = θ m`. -/
theorem edgeExcess_mul : edgeExcess d μ m * (((m : ℝ) - 1) * μ) = ((ℓ : ℝ) - μ + m) * m := by
  obtain ⟨hm, hμ, -⟩ := H.basic
  rw [H.theta_mul, edgeExcess, div_mul_cancel₀]
  exact mul_ne_zero (by linarith) (by linarith)

omit [DecidableEq V] in
/-- `θ < Rμ` and `7 < R ≤ 8m`. -/
theorem edgeExcess_bounds :
    (ℓ : ℝ) - μ + m < edgeExcess d μ m * μ ∧ 7 < edgeExcess d μ m ∧
      edgeExcess d μ m ≤ 8 * m := by
  obtain ⟨hm, hμ, hℓ, hℓ3, -, -, -, -, h7⟩ := H.basic
  have hR := H.edgeExcess_mul
  obtain ⟨R, hRdef⟩ : ∃ R, R = edgeExcess d μ m := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = (ℓ : ℝ) - μ + m := ⟨_, rfl⟩
  rw [← hθdef] at hR h7 ⊢
  have h1 : (R * μ - θ) * ((m : ℝ) - 1) = θ := by linear_combination hR
  have hθ : 0 < θ := by linarith
  have h2 : θ < R * μ := by
    by_contra hc
    push Not at hc
    have : (R * μ - θ) * ((m : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨h2, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : R * μ ≤ 7 * μ := mul_le_mul_of_nonneg_right hc (by linarith)
    linarith
  · have hθ4 : θ ≤ 4 * m * μ := by
      have : (m : ℝ) ≤ m * μ := by nlinarith
      linarith
    have h3 : R * ((m : ℝ) - 1) * μ ≤ 4 * (m : ℝ) ^ 2 * μ := by
      have : θ * m ≤ 4 * m * μ * m := mul_le_mul_of_nonneg_right hθ4 (by linarith)
      nlinarith
    have h4 : R * ((m : ℝ) - 1) ≤ 4 * (m : ℝ) ^ 2 := le_of_mul_le_mul_right h3 (by linarith)
    have h5 : R * ((m : ℝ) - 1) ≤ 8 * m * ((m : ℝ) - 1) := by nlinarith
    exact le_of_mul_le_mul_right h5 (by linarith)

/-- **(S3)**: `1/2 ≤ (d/n) m R ≤ 8`. -/
theorem s3 : 1 / 2 ≤ (d : ℝ) / n * m * edgeExcess d μ m ∧
    (d : ℝ) / n * m * edgeExcess d μ m ≤ 8 := by
  obtain ⟨hm, hμ, -, -, hn, hd20, hd14, -, -⟩ := H.basic
  have hκ1 := H.mu_le_kappa
  have hκ4 := H.kappa_le_four_mu
  rw [le_div_iff₀ hn] at hκ1
  rw [div_le_iff₀ hn] at hκ4
  have hx : (d : ℝ) / n * m * edgeExcess d μ m =
      d * m * ((d : ℝ) - μ) / (n * (((m : ℝ) - 1) * μ)) := by
    rw [edgeExcess]; field_simp
  have hpos : 0 < (n : ℝ) * (((m : ℝ) - 1) * μ) := by
    apply mul_pos hn; apply mul_pos <;> linarith
  rw [hx, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · -- `n(m-1)μ ≤ d²m ≤ 2 d m (d - μ)`
    have h1 : (n : ℝ) * (((m : ℝ) - 1) * μ) ≤ (μ * n) * m := by nlinarith
    have h2 : (μ : ℝ) * n * m ≤ (d : ℝ) ^ 2 * m := mul_le_mul_of_nonneg_right hκ1 (by linarith)
    have h3 : (d : ℝ) ^ 2 * m ≤ 2 * (d * m * ((d : ℝ) - μ)) := by nlinarith
    linarith
  · have h1 : (d : ℝ) * m * ((d : ℝ) - μ) ≤ (d : ℝ) ^ 2 * m := by nlinarith
    have h2 : (d : ℝ) ^ 2 * m ≤ 4 * μ * n * m := mul_le_mul_of_nonneg_right hκ4 (by linarith)
    have h3 : 4 * (μ : ℝ) * n * m ≤ 8 * (n * (((m : ℝ) - 1) * μ)) := by nlinarith
    linarith

/-- **Lemma 6.1.** For `n > 2048 · 45⁸`, `(m, R)` is a sparse pair with constant `8`. -/
theorem sparsePair (hnbig : 2048 * 45 ^ 8 < n) :
    SparsePair G n d ℓ μ m (edgeExcess d μ m) 8 := by
  obtain ⟨hm, hμ, hℓ, -, hn, hd20, -, -, -⟩ := H.basic
  obtain ⟨hθR, hR7, hR8⟩ := H.edgeExcess_bounds
  obtain ⟨hs3lo, hs3hi⟩ := H.s3
  have hκ1 := H.mu_le_kappa
  have hκ4 := H.kappa_le_four_mu
  -- Neumaier: `μ ≤ 2m⁴`
  have hneu : (μ : ℝ) ≤ 2 * (m : ℝ) ^ 4 := by
    have h := Neumaier.neumaierMuBound V G n d ℓ μ m H.srg H.ne_top H.mu_pos H.mu_lt H.two_le H.eig
    have h' : μ ≤ 2 * m ^ 4 := by
      calc μ ≤ m ^ 3 * (2 * m - 3) := h
        _ ≤ m ^ 3 * (2 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * m ^ 4 := by ring
    exact_mod_cast h'
  have hκhi : (d : ℝ) ^ 2 / n ≤ 8 * (m : ℝ) ^ 4 := by linarith
  refine ⟨H.s1, by linarith, hκ1, ?_, by linarith, hs3hi, ?_, by linarith, hR8, H.half_le_kappa,
    hκhi⟩
  · -- `λ < μ + θ ≤ (1 + R)κ ≤ 2Rκ`
    have h1 : (ℓ : ℝ) ≤ μ + edgeExcess d μ m * μ := by linarith
    have h2 : edgeExcess d μ m * μ ≤ edgeExcess d μ m * ((d : ℝ) ^ 2 / n) :=
      mul_le_mul_of_nonneg_left hκ1 (by linarith)
    have h3 : (μ : ℝ) ≤ edgeExcess d μ m * ((d : ℝ) ^ 2 / n) := by nlinarith
    linarith
  · -- `n ≤ 2048 m⁸`, hence `m ≥ 46` and `n ≤ m¹⁰`
    have hd : (0 : ℝ) < d := by linarith
    have hκhi' : (d : ℝ) ^ 2 ≤ 8 * (m : ℝ) ^ 4 * n := by rwa [div_le_iff₀ hn] at hκhi
    have hnd : (n : ℝ) ≤ 16 * (m : ℝ) ^ 2 * d := by
      have h1 : 1 / 2 ≤ (d : ℝ) / n * m * (8 * m) :=
        hs3lo.trans (mul_le_mul_of_nonneg_left hR8 (by positivity))
      have h2 : (d : ℝ) / n * m * (8 * m) = 8 * (m : ℝ) ^ 2 * d / n := by ring
      rw [h2, le_div_iff₀ hn] at h1
      linarith
    have hn8 : (n : ℝ) ≤ 2048 * (m : ℝ) ^ 8 := by
      have h1 : (n : ℝ) * n ≤ (16 * (m : ℝ) ^ 2 * d) * (16 * (m : ℝ) ^ 2 * d) :=
        mul_self_le_mul_self hn.le hnd
      have h2 : (n : ℝ) * n ≤ 2048 * (m : ℝ) ^ 8 * n := by nlinarith
      exact le_of_mul_le_mul_right h2 hn
    have hm46 : (46 : ℝ) ≤ m := by
      have h1 : ((2048 * 45 ^ 8 : ℕ) : ℝ) < n := by exact_mod_cast hnbig
      push_cast at h1
      have h2 : (45 : ℝ) ^ 8 < (m : ℝ) ^ 8 := by linarith
      have h3 : (45 : ℝ) < m := lt_of_pow_lt_pow_left₀ 8 (by positivity) h2
      have h4 : 45 < m := by exact_mod_cast h3
      exact_mod_cast (by omega : 46 ≤ m)
    have hn10 : (n : ℝ) ≤ (m : ℝ) ^ 10 := by
      have : (2048 : ℝ) * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith [show (m : ℝ) ^ 2 * (m : ℝ) ^ 8 = (m : ℝ) ^ 10 by ring]
    calc (n : ℝ) ^ ((1 : ℝ) / 10) ≤ ((m : ℝ) ^ 10) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow hn.le hn10 (by norm_num)
      _ = m := by
          rw [show (1 : ℝ) / 10 = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

/-! ### Lemma 6.3: rescaling -/

omit [DecidableEq V] in
/-- `θ < √n` when `κ < m²`: both restricted eigenvalues are below `d/m < d/√κ = √n`. -/
theorem theta_lt_sqrt (hκ : (d : ℝ) ^ 2 / n < (m : ℝ) ^ 2) :
    (ℓ : ℝ) - μ + m < Real.sqrt n := by
  obtain ⟨hm, hμ, -, -, hn, hd20, -, -, h7⟩ := H.basic
  have hth := H.theta_mul
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hn
  have hs2 : s ^ 2 = n := hs ▸ Real.sq_sqrt hn.le
  -- `d/s < m`
  have hds : (d : ℝ) / s < m := by
    have h1 : ((d : ℝ) / s) ^ 2 < (m : ℝ) ^ 2 := by rw [div_pow, hs2]; exact hκ
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
  rw [div_lt_iff₀ hs0] at hds
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (ℓ : ℝ) - μ + m := ⟨_, rfl⟩
  rw [← hθ] at hth h7 ⊢
  have hθ0 : 0 < θ := by linarith
  -- `θ d < θ m s ≤ d s`
  have h1 : θ * d < θ * (m * s) := mul_lt_mul_of_pos_left hds hθ0
  have h2 : θ * (m * s) ≤ d * s := by
    rw [← mul_assoc, hth]; exact mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have h3 : θ * d < s * d := by linarith
  exact lt_of_mul_lt_mul_right h3 (by linarith)

end SparseRange

/-- The rescaled parameters of Lemma 6.3: `u = √κ = d/√n` and `v = n/(du)`. -/
noncomputable def rescaleU (n d : ℕ) : ℝ := (d : ℝ) / Real.sqrt n

noncomputable def rescaleV (n d : ℕ) : ℝ := (n : ℝ) / (d * rescaleU n d)

theorem rescaleU_sq (_hn : 0 < n) : rescaleU n d ^ 2 = (d : ℝ) ^ 2 / n := by
  rw [rescaleU, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

namespace SparseRange

variable {m : ℕ} (H : SparseRange G n d ℓ μ m)
include H

/-- **Lemma 6.3.** If `κ < m²` and `dμ/n ≥ ε₀ > 0`, then for `n ≥ ε₀⁻⁵` the pair
`(u, v) = (√κ, n/(du))` is a sparse pair with constant `max 8 ε₀⁻¹`, and `κ = u²`. -/
theorem rescale (hκ : (d : ℝ) ^ 2 / n < (m : ℝ) ^ 2) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hdμ : ε₀ ≤ (d : ℝ) * μ / n) (hnbig : ε₀⁻¹ ^ 5 ≤ n) :
    SparsePair G n d ℓ μ (rescaleU n d) (rescaleV n d) (max 8 ε₀⁻¹) := by
  obtain ⟨hm, hμ, hℓ, -, hn, hd20, -, -, h7⟩ := H.basic
  have hθs := H.theta_lt_sqrt hκ
  have hκ1 := H.mu_le_kappa
  have hκ4 := H.kappa_le_four_mu
  have hκ2 := H.half_le_kappa
  have hu2 := rescaleU_sq (d := d) (by exact_mod_cast hn : 0 < n)
  obtain ⟨u, hu⟩ : ∃ u, u = rescaleU n d := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = rescaleV n d := ⟨_, rfl⟩
  rw [← hu] at hu2 ⊢
  rw [← hv]
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hκdef] at hκ hκ1 hκ4 hκ2 hu2
  have hd : (0 : ℝ) < d := by linarith
  have hu0 : 0 < u := by rw [hu, rescaleU]; exact div_pos hd (Real.sqrt_pos.2 hn)
  have hum : u < m := lt_of_pow_lt_pow_left₀ 2 (by linarith) (hu2 ▸ hκ)
  -- `(d/n) u v = 1` and `v κ = √n`
  have huv : (d : ℝ) / n * u * v = 1 := by
    rw [hv, rescaleV, ← hu]; field_simp
  have hvκ : v * κ = Real.sqrt n := by
    have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
    rw [hv, rescaleV, ← hu, hκdef, hu, rescaleU]
    field_simp
  -- `κ < √n`
  have hκs : κ < Real.sqrt n := by linarith
  have hv1 : 1 ≤ v := by
    by_contra hc
    push Not at hc
    have : v * κ < 1 * κ := mul_lt_mul_of_pos_right hc (by linarith)
    linarith
  -- `v ≤ u/ε₀`
  have hvε : v * ε₀ ≤ u := by
    have h1 : ε₀ ≤ (d : ℝ) * κ / n := by
      refine hdμ.trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hκ1 hn.le) hd.le
    have h2 : (d : ℝ) * κ / n = (d : ℝ) / n * u ^ 2 := by rw [hu2]; ring
    calc v * ε₀ ≤ v * ((d : ℝ) / n * u ^ 2) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = u * ((d : ℝ) / n * u * v) := by ring
      _ = u := by rw [huv, mul_one]
  have hC8 : (8 : ℝ) ≤ max 8 ε₀⁻¹ := le_max_left _ _
  have hCε : ε₀⁻¹ ≤ max 8 ε₀⁻¹ := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hv1, ?_, ?_, ?_⟩
  all_goals try rw [← hκdef]
  · -- (S1′) from (S1), as `u < m`
    intro f hf
    refine (H.s1 f hf).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => sq_nonneg _))
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu0.le hum.le 2)
  · linarith
  · exact hκ1
  · -- `λ < μ + θ ≤ κ + √n ≤ 2vκ`
    rw [mul_assoc, hvκ]; linarith
  · rw [huv]; rw [div_le_iff₀ (by linarith)]; linarith
  · rw [huv]; linarith
  · -- `n = u⁴v² ≤ u⁶/ε₀²`, so `n ≤ u¹⁰` for `n ≥ ε₀⁻⁵`
    have hduv : (d : ℝ) * (u * v) = n := by
      have := huv
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_one_iff_eq hn.ne'] at this
      linarith
    have hn4 : (n : ℝ) = u ^ 4 * v ^ 2 := by
      have e1 : (d : ℝ) ^ 2 * (u ^ 4 * v ^ 2) = (d : ℝ) ^ 2 * n := by
        calc (d : ℝ) ^ 2 * (u ^ 4 * v ^ 2) = u ^ 2 * ((d : ℝ) * (u * v)) ^ 2 := by ring
          _ = (d : ℝ) ^ 2 / n * (n : ℝ) ^ 2 := by rw [hduv, hu2, hκdef]
          _ = (d : ℝ) ^ 2 * n := by field_simp
      exact (mul_left_cancel₀ (by positivity) e1).symm
    have h6 : ε₀ ^ 2 * n ≤ u ^ 6 := by
      rw [hn4]
      have : (v * ε₀) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hvε 2
      nlinarith [pow_pos hu0 4]
    have h30 : (ε₀ ^ 2 * n) ^ 5 ≤ (u ^ 10) ^ 3 := by
      rw [← pow_mul, show 10 * 3 = 6 * 5 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h6 5
    have hε10 : 1 ≤ ε₀ ^ 10 * (n : ℝ) ^ 2 := by
      have h1 : (ε₀⁻¹ ^ 5) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hnbig 2
      have h2 : ε₀ ^ 10 * (ε₀⁻¹ ^ 5) ^ 2 = 1 := by
        rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
      calc (1 : ℝ) = ε₀ ^ 10 * (ε₀⁻¹ ^ 5) ^ 2 := h2.symm
        _ ≤ ε₀ ^ 10 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hn3 : (n : ℝ) ^ 3 ≤ (u ^ 10) ^ 3 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 3 * (ε₀ ^ 10 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hε10 (by positivity)
        _ = (ε₀ ^ 2 * n) ^ 5 := by ring
        _ ≤ (u ^ 10) ^ 3 := h30
    have hn10 : (n : ℝ) ≤ u ^ 10 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hn3
    calc (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (u ^ 10) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow hn.le hn10 (by norm_num)
      _ = u := by
          rw [show (1 : ℝ) / 10 = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast hu0.le (by norm_num)
  · -- `v ≤ u/ε₀ ≤ C₀ u`
    have h1 : v ≤ ε₀⁻¹ * u := by
      rw [inv_mul_eq_div, le_div_iff₀ hε]; exact hvε
    exact h1.trans (mul_le_mul_of_nonneg_right hCε hu0.le)
  · exact hκ2
  · -- `κ = u² ≤ 8u⁴` as `u² ≥ 1/2`
    rw [← hu2]
    have : u ^ 2 ≤ 8 * u ^ 4 := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hC8 (by positivity))

end SparseRange

end WLUpper
