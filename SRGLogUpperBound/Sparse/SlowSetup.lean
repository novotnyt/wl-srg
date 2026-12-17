/-
# The slow balanced regime: basic estimates

In the balanced range `m²/b₀ ≤ κ ≤ b₀m²` with `R > m^{1-ε}` (`g = m/R < m^ε`):
`d/n ∈ [1/(C₀mR), C₀/(mR)]`, `n/d ∈ [mR/C₀, C₀mR]`, `d ≥ m³R/(b₀C₀)`,
`d³/n² = κ d/n ∈ [g/(b₀C₀), b₀C₀g]`, `1/C₀ ≤ g ≤ m^ε`, and for the `j`-copy steps
`γ ∈ [j d³/n²/2, j d³/n²]`.
-/
import SRGLogUpperBound.Sparse.Samples

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The standing assumptions of the slow balanced regime. -/
structure SlowReg (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ : ℕ) (m R C₀ b₀ ε : ℝ) :
    Prop where
  srg : G.IsSRGWith n d ℓ μ
  pair : SparsePair G n d ℓ μ m R C₀
  n_pos : 0 < n
  d_pos : 0 < d
  d_le : d ≤ n
  kap_lo : m ^ 2 / b₀ ≤ (d : ℝ) ^ 2 / n
  kap_hi : (d : ℝ) ^ 2 / n ≤ b₀ * m ^ 2
  slow : m ^ (1 - ε) < R
  b₀_ge : 1 ≤ b₀
  ε_pos : 0 < ε

namespace SlowReg

variable {b₀ ε : ℝ} (H : SlowReg G n d ℓ μ m R C₀ b₀ ε)
include H

omit [DecidableEq V] in
theorem nR : (0 : ℝ) < n := by exact_mod_cast H.n_pos
omit [DecidableEq V] in
theorem dR : (0 : ℝ) < d := by exact_mod_cast H.d_pos
omit [DecidableEq V] in
theorem m1 : 1 ≤ m := (H.pair.facts H.n_pos H.d_pos).1
omit [DecidableEq V] in
theorem m0 : 0 < m := lt_of_lt_of_le one_pos H.m1
omit [DecidableEq V] in
theorem C₀1 : 1 ≤ C₀ := (H.pair.facts H.n_pos H.d_pos).2.1
omit [DecidableEq V] in
theorem R1 : 1 ≤ R := H.pair.R_ge
omit [DecidableEq V] in
theorem R0 : 0 < R := lt_of_lt_of_le one_pos H.R1
omit [DecidableEq V] in
theorem b₀0 : 0 < b₀ := lt_of_lt_of_le one_pos H.b₀_ge
omit [DecidableEq V] in
theorem R_le : R ≤ C₀ * m := H.pair.R_le

omit [DecidableEq V] in
theorem dn_lo : 1 / (C₀ * m * R) ≤ (d : ℝ) / n := by
  have h := H.pair.s3_lo
  have hC := H.C₀1; have hm := H.m0; have hR := H.R0
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

omit [DecidableEq V] in
theorem dn_hi : (d : ℝ) / n ≤ C₀ / (m * R) := by
  have h := H.pair.s3_hi
  have hm := H.m0; have hR := H.R0
  rw [le_div_iff₀ (by positivity)]; linarith

omit [DecidableEq V] in
/-- `κ d/n ≥ g/(b₀C₀)`. -/
theorem kdn_lo : m / R / (b₀ * C₀) ≤ (d : ℝ) ^ 2 / n * ((d : ℝ) / n) := by
  have hk := H.kap_lo
  have hdn := H.dn_lo
  have hm := H.m0; have hR := H.R0; have hC := H.C₀1; have hb := H.b₀0
  calc m / R / (b₀ * C₀) = m ^ 2 / b₀ * (1 / (C₀ * m * R)) := by field_simp
    _ ≤ (d : ℝ) ^ 2 / n * ((d : ℝ) / n) := by gcongr

omit [DecidableEq V] in
/-- `κ d/n ≤ b₀C₀g`. -/
theorem kdn_hi : (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ≤ b₀ * C₀ * (m / R) := by
  have hk := H.kap_hi
  have hdn := H.dn_hi
  have hm := H.m0; have hR := H.R0
  have hn := H.nR; have hd := H.dR
  calc (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ≤ b₀ * m ^ 2 * (C₀ / (m * R)) :=
        mul_le_mul hk hdn (by positivity) (le_trans (by positivity) hk)
    _ = b₀ * C₀ * (m / R) := by field_simp

omit [DecidableEq V] in
theorem g_ge : 1 / C₀ ≤ m / R := by
  have := H.R_le; have hm := H.m0; have hR := H.R0; have hC := H.C₀1
  rw [div_le_div_iff₀ (by positivity) hR]; linarith

omit [DecidableEq V] in
theorem g_le : m / R ≤ m ^ ε := by
  have hs := H.slow; have hm := H.m0; have hR := H.R0
  rw [div_le_iff₀ hR]
  have : m = m ^ ε * m ^ (1 - ε) := by rw [← Real.rpow_add hm]; simp
  calc m = m ^ ε * m ^ (1 - ε) := this
    _ ≤ m ^ ε * R := by gcongr

omit [DecidableEq V] in
theorem g0 : 0 < m / R := div_pos H.m0 H.R0

omit [DecidableEq V] in
/-- The bounds on `γ = d p_J`. -/
theorem gam_bounds {j : ℕ} (hjq : (j : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1) :
    (j : ℝ) * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n)) / 2 ≤ gamJ n d j ∧
      gamJ n d j ≤ j * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n)) := by
  have hdn1 : (d : ℝ) / n ≤ 1 := by
    rw [div_le_one H.nR]; exact_mod_cast H.d_le
  have hdn0 : 0 ≤ (d : ℝ) / n := by have := H.nR; have := H.dR; positivity
  have h1 := pJ_ge hjq hdn1 hdn0
  have h2 := pJ_le (n := n) (d := d) j hdn1 hdn0
  have hd := H.dR
  have e : (d : ℝ) ^ 2 / n * ((d : ℝ) / n) = d * ((d : ℝ) / n) ^ 2 := by
    have := H.nR; field_simp
  rw [e]
  unfold gamJ
  constructor
  · calc (j : ℝ) * (d * ((d : ℝ) / n) ^ 2) / 2 = d * ((j : ℝ) * ((d : ℝ) / n) ^ 2 / 2) := by ring
      _ ≤ d * pJ n d j := by gcongr
  · calc (d : ℝ) * pJ n d j ≤ d * (j * ((d : ℝ) / n) ^ 2) := by gcongr
      _ = j * (d * ((d : ℝ) / n) ^ 2) := by ring

end SlowReg

end WLUpper
