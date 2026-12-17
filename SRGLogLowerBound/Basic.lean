/-
Copyright (c) 2026. All rights reserved.

# Basic linear algebra over `𝔽₂` used in the lower-bound construction

This file fixes notation (`𝔽₂ = ZMod 2`, vectors `Fin r → 𝔽₂`, square matrices) and proves the
small facts about characteristic two, dot products, orthogonal complements and dimensions of
sums of subspaces that the rest of the development relies on.
-/
import Mathlib

open Matrix Module

namespace WLLower

/-- The field with two elements. -/
abbrev K := ZMod 2

/-- Column vectors of length `r` over `𝔽₂`. -/
abbrev Vec (r : ℕ) := Fin r → K

/-- Square `r × r` matrices over `𝔽₂`. -/
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) K

/-! ### Characteristic two -/

section CharTwo

variable {M : Type*} [AddCommGroup M] [Module K M]

theorem two_eq_zero : (2 : K) = 0 := rfl

theorem add_self_eq_zero' (v : M) : v + v = 0 := by
  rw [← two_smul K v, two_eq_zero, zero_smul]

theorem neg_eq_self' (v : M) : -v = v :=
  neg_eq_of_add_eq_zero_right (add_self_eq_zero' v)

theorem sub_eq_add' (v w : M) : v - w = v + w := by
  rw [sub_eq_add_neg, neg_eq_self']

theorem K_cases (x : K) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem K_mul_self (x : K) : x * x = x := by
  rcases K_cases x with rfl | rfl <;> rfl

theorem K_eq_one_of_ne_zero {x : K} (h : x ≠ 0) : x = 1 := by
  rcases K_cases x with rfl | rfl
  · exact absurd rfl h
  · rfl

end CharTwo

/-! ### Dot products -/

variable {r : ℕ}

/-- The dot product as a bilinear map. -/
def dotL (r : ℕ) : Vec r →ₗ[K] Vec r →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => x ⬝ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

@[simp] theorem dotL_apply (x y : Vec r) : dotL r x y = x ⬝ᵥ y := rfl

/-- For a symmetric matrix the bilinear form `(x, y) ↦ xᵀ L y` is symmetric. -/
theorem dot_mulVec_symm {L : Mat r} (hL : Lᵀ = L) (x y : Vec r) :
    x ⬝ᵥ (L *ᵥ y) = y ⬝ᵥ (L *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hL, dotProduct_comm]

theorem vecMulVec_mulVec' (v w x : Vec r) : vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem trace_mul_vecMulVec (F : Mat r) (v w : Vec r) :
    trace (F * vecMulVec v w) = w ⬝ᵥ (F *ᵥ v) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem transpose_vecMulVec' (v w : Vec r) : (vecMulVec v w)ᵀ = vecMulVec w v := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem single_dot (j : Fin r) (x : Vec r) : (Pi.single j 1 : Vec r) ⬝ᵥ x = x j := by
  simp [dotProduct, Pi.single_apply]

/-! ### Orthogonal complements -/

/-- The orthogonal complement of a subspace with respect to the standard dot product. -/
def perp (P : Submodule K (Vec r)) : Submodule K (Vec r) where
  carrier := {x | ∀ y ∈ P, x ⬝ᵥ y = 0}
  add_mem' {x x'} hx hx' y hy := by rw [add_dotProduct, hx y hy, hx' y hy, add_zero]
  zero_mem' y _ := zero_dotProduct y
  smul_mem' c x hx y hy := by rw [smul_dotProduct, hx y hy, smul_zero]

theorem mem_perp {P : Submodule K (Vec r)} {x : Vec r} : x ∈ perp P ↔ ∀ y ∈ P, x ⬝ᵥ y = 0 :=
  Iff.rfl

/-- Every linear functional on `𝔽₂ʳ` is a dot product. -/
theorem exists_dot_eq (ψ : Vec r →ₗ[K] K) : ∃ x : Vec r, ∀ y, x ⬝ᵥ y = ψ y := by
  refine ⟨fun j => ψ (Pi.single j 1), fun y => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ y, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 2
  ext i
  simp [Pi.single_apply, eq_comm]

/-- The restriction map `x ↦ (y ↦ x ⬝ y)` to the dual of a subspace. -/
def toDualSub (P : Submodule K (Vec r)) : Vec r →ₗ[K] Module.Dual K P where
  toFun x := (dotL r x).comp P.subtype
  map_add' x x' := by ext y; simp
  map_smul' c x := by ext y; simp

theorem toDualSub_surjective (P : Submodule K (Vec r)) :
    Function.Surjective (toDualSub P) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  obtain ⟨x, hx⟩ := exists_dot_eq ψ
  refine ⟨x, ?_⟩
  ext y
  simp only [toDualSub, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    Submodule.coe_subtype, dotL_apply]
  rw [hx]
  exact LinearMap.congr_fun hψ y

theorem ker_toDualSub (P : Submodule K (Vec r)) :
    LinearMap.ker (toDualSub P) = perp P := by
  ext x
  simp only [LinearMap.mem_ker, mem_perp]
  constructor
  · intro h y hy
    have := LinearMap.congr_fun h ⟨y, hy⟩
    simpa [toDualSub] using this
  · intro h
    ext ⟨y, hy⟩
    simpa [toDualSub] using h y hy

/-- `dim P + dim P^⊥ = r`. -/
theorem finrank_add_finrank_perp (P : Submodule K (Vec r)) :
    finrank K P + finrank K (perp P) = r := by
  have h := LinearMap.finrank_range_add_finrank_ker (toDualSub P)
  rw [LinearMap.range_eq_top.mpr (toDualSub_surjective P), finrank_top,
    Subspace.dual_finrank_eq, ker_toDualSub, Module.finrank_fin_fun] at h
  exact h

/-- Vectors orthogonal to a spanning family are orthogonal to the span. -/
theorem mem_perp_span {ι : Type*} {u : ι → Vec r} {x : Vec r} (h : ∀ i, x ⬝ᵥ u i = 0) :
    x ∈ perp (Submodule.span K (Set.range u)) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => exact dotProduct_zero x
  | add y y' _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
  | smul c y _ h1 => rw [dotProduct_smul, h1, smul_zero]

/-! ### Dimensions of sums of subspaces -/

section Dim

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_sup_le' (p q : Submodule K V) :
    finrank K ↥(p ⊔ q) ≤ finrank K p + finrank K q := by
  have := Submodule.finrank_sup_add_finrank_inf_eq p q
  omega

theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι) (p : ι → Submodule K V) :
    finrank K ↥(s.sup p) ≤ ∑ i ∈ s, finrank K (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (finrank_sup_le' _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_le {ι : Type*} [Fintype ι] (p : ι → Submodule K V) :
    finrank K ↥(⨆ i, p i) ≤ ∑ i, finrank K (p i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact finrank_finset_sup_le _ _

omit [FiniteDimensional K V] in
theorem finrank_span_range_le {ι : Type*} [Fintype ι] (u : ι → V) :
    finrank K ↥(Submodule.span K (Set.range u)) ≤ Fintype.card ι :=
  finrank_range_le_card u

end Dim

/-- Number of vectors in a subspace of `𝔽₂ʳ`. -/
theorem card_submodule (P : Submodule K (Vec r)) [Fintype P] :
    Fintype.card P = 2 ^ finrank K P := by
  rw [Module.card_eq_pow_finrank (K := K) (V := P), ZMod.card]

end WLLower
