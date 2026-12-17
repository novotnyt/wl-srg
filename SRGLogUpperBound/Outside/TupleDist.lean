import SRGLogUpperBound.Sparse.Kernel

open Finset Function

namespace WLUpper

/-! ### Weighted distributions -/

namespace FDist

variable {α : Type*} [Fintype α]

/-- The distribution with probabilities proportional to `w`. -/
noncomputable def wDist (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a, w a) : FDist α where
  w a := w a / ∑ b, w b
  nonneg a := div_nonneg (hw a) hpos.le
  sum_one := by rw [← sum_div, div_self hpos.ne']

theorem exp_wDist (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a, w a) (f : α → ℝ) :
    (wDist w hw hpos).exp f = (∑ a, w a * f a) / ∑ a, w a := by
  unfold exp wDist
  rw [sum_div]
  exact sum_congr rfl fun a _ => by ring

theorem wDist_supp {w : α → ℝ} {hw : ∀ a, 0 ≤ w a} {hpos : 0 < ∑ a, w a} {a : α}
    (h : 0 < (wDist w hw hpos).w a) : 0 < w a := by
  have h' : 0 < w a / ∑ b, w b := h
  rcases (hw a).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_div] at h'; exact absurd h' (lt_irrefl _)

end FDist

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
/-! ### Tests from weighted tuples -/

/-- The random set: `z` with probability proportional to `w z`, outcome `F z` with defining
vertices `{z_i}`. -/
noncomputable def tupleTest {a : ℕ} (w : (Fin a → V) → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hpos : 0 < ∑ z, w z) (F : (Fin a → V) → Finset V) : FDist (St V) :=
  (FDist.wDist w hw hpos).map fun z => (F z, univ.image z)


theorem tupleTest_supp {a : ℕ} {w : (Fin a → V) → ℝ} {hw : ∀ z, 0 ≤ w z}
    {hpos : 0 < ∑ z, w z} {F : (Fin a → V) → Finset V} {f : St V}
    (hf : 0 < (tupleTest w hw hpos F).w f) : ∃ z, 0 < w z ∧ f = (F z, univ.image z) := by
  unfold tupleTest at hf
  obtain ⟨z, hz, rfl⟩ := FDist.map_supp hf
  exact ⟨z, FDist.wDist_supp hz, rfl⟩

end WLUpper
