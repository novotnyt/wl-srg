import SRGLogUpperBound.Sparse.Pair

open Finset

namespace WLUpper

/-! ### Monotonicity in the constants -/

section Mono

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

omit [DecidableEq V] in
theorem SparsePair.mono {m R C₀ C₀' : ℝ} (hP : SparsePair G n d ℓ μ m R C₀) (h0 : 0 < C₀)
    (hC : C₀ ≤ C₀') : SparsePair G n d ℓ μ m R C₀' := by
  have hm : 0 ≤ m := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hP.m_ge
  refine ⟨hP.s1, hP.mu_lo, hP.mu_hi, hP.lam_le, ?_, hP.s3_hi.trans hC, hP.m_ge, hP.R_ge,
    hP.R_le.trans (mul_le_mul_of_nonneg_right hC hm), hP.kappa_lo, ?_⟩
  · exact (one_div_le_one_div_of_le h0 hC).trans hP.s3_lo
  · exact hP.kappa_hi.trans (mul_le_mul_of_nonneg_right hC (by positivity))

omit [DecidableEq V] in
theorem SparsePair.one_le_m {m R C₀ : ℝ} (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) :
    1 ≤ m :=
  (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)).trans hP.m_ge

theorem AdmDistr.mono {δ C C' c c' m R : ℝ} {D : Distr V} (hD : AdmDistr G n d δ C c m R D)
    (hδ : 0 ≤ δ) (hC0 : 0 < C) (hC : C ≤ C') (hc : c' ≤ c) (hm : 1 ≤ m) :
    AdmDistr G n d δ C' c' m R D := by
  have hκ : 0 ≤ δ / ((d : ℝ) ^ 2 / n) := by positivity
  have hpow : m ^ (1 - c) ≤ m ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  refine ⟨fun T hT => ?_, fun x => (hD.vert x).trans ?_, fun x y hxy => (hD.edge x y hxy).trans ?_⟩
  · obtain ⟨hne, hlo, hhi, h1, h2⟩ := hD.out T hT
    refine ⟨hne, le_trans ?_ hlo, hhi.trans ?_, h1.trans hC, h2⟩
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hδ hC0 hC) (by positivity)
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
  · exact mul_le_mul_of_nonneg_right hpow hκ
  · exact mul_le_mul_of_nonneg_right hpow (by positivity)

end Mono

/-! ### The three constructions -/

/-- **Proposition 9.3** (small edge excess, Section 9). The constant `C` may depend on the
sparse-pair constant `C₀`. -/
def SmallExcessAdm : Prop :=
  ∀ C₀ : ℝ, 8 ≤ C₀ → ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ K : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ m : ℕ) (m' R' : ℝ), SparseRange G n d ℓ μ m → SparsePair G n d ℓ μ m' R' C₀ →
      R' ≤ m' ^ ((1 : ℝ) / 12) → N₀ ≤ n →
      ∃ D : Distr V, AdmDistr G n d δ C (1 / 12) m' R' D ∧
        ∀ T, 0 < D.w T → ∃ S : Finset V, #S ≤ K * (Nat.log 2 n + 1) ∧ Vis G S T

/-- **Proposition 10.1** (the balanced range `(10.1)`, Section 10). The constants may depend on
the sparse-pair constant `C₀` and on `b₀`. -/
def BalancedAdm : Prop :=
  ∀ C₀ b₀ : ℝ, 8 ≤ C₀ → 1 ≤ b₀ → ∃ C : ℝ, 1 ≤ C ∧ ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ N₀ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n d ℓ μ m : ℕ) (m' R' : ℝ), SparseRange G n d ℓ μ m →
      SparsePair G n d ℓ μ m' R' C₀ → m' ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n →
      (d : ℝ) ^ 2 / n ≤ b₀ * m' ^ 2 → m' ^ ((1 : ℝ) / 12) < R' → N₀ ≤ n →
      ∃ D : Distr V, AdmDistr G n d δ C (1 / 4) m' R' D ∧
        ∀ T, 0 < D.w T → ∃ S : Finset V, #S ≤ K * (Nat.log 2 n + 1) ∧ Vis G S T

end WLUpper
