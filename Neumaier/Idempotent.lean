/-
# Symmetric idempotent matrices

Let `E` be a real symmetric idempotent matrix (`Eᵀ = E`, `E * E = E`), i.e. an orthogonal
projection.

* `sum_cube_nonneg`: `∑ₓ ∑ᵧ E(x, y)³ ≥ 0`. Since `E(x, y) = ∑ₐ E(a, x) E(a, y)`,
  `∑ₓ ∑ᵧ E(x, y)³ = ∑_{a, b, c} (∑ₓ E(a, x) E(b, x) E(c, x))²`. This is the Krein condition
  `q¹₁₁ ≥ 0` behind Neumaier's inequality (7).
* `trace_eq_rank`: `tr E = rank E`.
* `rank_sq_le`: the entrywise square `E ∘ E` has rank at most `C(rank E + 1, 2)`: every column of
  `E ∘ E` is the entrywise square of a vector in the range of `E`, hence a linear combination of the
  products `bᵢ bⱼ` (`i ≤ j`) of a basis `b` of the range.
* `card_le_rank_add_rank`: if `F w ≠ 0` for every nonzero `w` with `E w = 0`, then
  `|V| ≤ rank E + rank F` (rank–nullity).

Together, the last three give the absolute bound (Neumaier's inequality (8)).
-/
import Mathlib

open Matrix Finset Module

namespace Neumaier

variable {V : Type*} [Fintype V]

/-- A symmetric idempotent matrix satisfies `E(x, y) = ∑ₐ E(a, x) E(a, y)`. -/
theorem entry_eq_sum (E : Matrix V V ℝ) (hs : Eᵀ = E) (hi : E * E = E) (x y : V) :
    E x y = ∑ a, E a x * E a y := by
  have := congrFun (congrFun hi x) y
  rw [Matrix.mul_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← transpose_apply E a x, hs]

/-- **Krein condition**: a real symmetric idempotent matrix has `∑ₓ ∑ᵧ E(x, y)³ ≥ 0`. -/
theorem sum_cube_nonneg (E : Matrix V V ℝ) (hs : Eᵀ = E) (hi : E * E = E) :
    0 ≤ ∑ x, ∑ y, E x y ^ 3 := by
  set T : V × V × V → ℝ := fun t => ∑ x, E t.1 x * E t.2.1 x * E t.2.2 x
  have h1 : ∀ t : V × V × V, T t ^ 2 =
      ∑ x, ∑ y, (E t.1 x * E t.1 y) * (E t.2.1 x * E t.2.1 y) * (E t.2.2 x * E t.2.2 y) := by
    intro t
    simp only [T, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have key : ∑ t, T t ^ 2 = ∑ x, ∑ y, E x y ^ 3 := by
    simp_rw [h1]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [entry_eq_sum E hs hi x y, pow_three]
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [← key]
  exact Finset.sum_nonneg fun t _ => sq_nonneg _

/-- **Trace equals rank** for an idempotent matrix. -/
theorem trace_eq_rank [DecidableEq V] (E : Matrix V V ℝ) (hi : E * E = E) : E.trace = E.rank := by
  have hidem : IsIdempotentElem (Matrix.toLin' E) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hi]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace,
    Matrix.rank, Matrix.toLin'_apply']

/-- The entrywise square of a vector in the range of `E` lies in the span of the products
`bᵢ bⱼ` of a basis of the range. -/
theorem rank_sq_le [DecidableEq V] (E : Matrix V V ℝ) :
    (Matrix.of fun x y => E x y ^ 2).rank ≤ (E.rank + 1).choose 2 := by
  set W := LinearMap.range E.mulVecLin
  set b := Module.finBasis ℝ W
  set g : Sym2 (Fin (finrank ℝ W)) → V → ℝ :=
    Sym2.lift ⟨fun i j => (b i : V → ℝ) * (b j : V → ℝ), fun i j => mul_comm _ _⟩
  have hsq : ∀ w ∈ W, w * w ∈ Submodule.span ℝ (Set.range g) := by
    intro w hw
    have hrep : w = ∑ i, (b.repr ⟨w, hw⟩ i) • (b i : V → ℝ) := by
      have := b.sum_repr ⟨w, hw⟩
      rw [Subtype.ext_iff, Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hrep, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s(i, j), ?_⟩)
    simp [g]
  have hle : LinearMap.range (Matrix.of fun x y => E x y ^ 2).mulVecLin ≤
      Submodule.span ℝ (Set.range g) := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have hy : (fun x => E x y) ∈ W := by
      refine ⟨Pi.single y 1, ?_⟩
      ext x
      simp [Matrix.mulVec_single]
    have heq : (Matrix.of fun x y => E x y ^ 2).col y = (fun x => E x y) * (fun x => E x y) := by
      ext x
      simp [Matrix.col, sq]
    rw [SetLike.mem_coe, heq]
    exact hsq _ hy
  calc (Matrix.of fun x y => E x y ^ 2).rank
      ≤ finrank ℝ (Submodule.span ℝ (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Sym2 (Fin (finrank ℝ W))) := finrank_range_le_card g
    _ = (E.rank + 1).choose 2 := by rw [Sym2.card, Fintype.card_fin]; rfl

/-- **Rank–nullity**: if `F` is injective on the kernel of `E`, then `|V| ≤ rank E + rank F`. -/
theorem card_le_rank_add_rank (E F : Matrix V V ℝ)
    (hinj : ∀ w, E *ᵥ w = 0 → F *ᵥ w = 0 → w = 0) :
    Fintype.card V ≤ E.rank + F.rank := by
  set K := LinearMap.ker E.mulVecLin
  have hK : finrank ℝ K ≤ F.rank := by
    set φ := F.mulVecLin.domRestrict K
    have hφ : LinearMap.ker φ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have h1 : E *ᵥ (w : V → ℝ) = 0 := w.2
      have h2 : F *ᵥ (w : V → ℝ) = 0 := by simpa [φ] using hw
      exact Subtype.ext (hinj _ h1 h2)
    have h1 := φ.finrank_range_add_finrank_ker
    rw [hφ, finrank_bot, add_zero] at h1
    rw [← h1]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  have h2 : finrank ℝ (LinearMap.range E.mulVecLin) + finrank ℝ K = Fintype.card V := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℝ)]
    exact E.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.rank]
  omega

end Neumaier
