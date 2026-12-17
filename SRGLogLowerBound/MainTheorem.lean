import SRGLogLowerBound.Assembly

/-! # The logarithmic lower bound (Theorem 1.2) -/

open WLLower

namespace SRGLogLowerBound

/-- The group and graph statements of Theorem 1.2 (`thm:lower`) in `wl-srg-version5.tex`, including the real lower bound
for both graphs. Here `qOf k = 2 ^ (4624 * (k + 1) + 17)`. -/
theorem latin_square_lower_bound (k : ℕ) :
    ∃ (Γ₀ Γ₁ : Type) (_ : Group Γ₀) (_ : Group Γ₁) (_ : Fintype Γ₀) (_ : Fintype Γ₁)
      (_ : DecidableEq Γ₀) (_ : DecidableEq Γ₁),
      Fintype.card Γ₀ = qOf k ∧ Fintype.card Γ₁ = qOf k ∧
      Group.nilpotencyClass Γ₀ = 2 ∧ Group.nilpotencyClass Γ₁ = 2 ∧
      (LS Γ₀).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      (LS Γ₁).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      IsEmpty (LS Γ₀ ≃g LS Γ₁) ∧ WL.Indist k (LS Γ₀) (LS Γ₁) ∧
      (Real.logb 2 ((qOf k ^ 2 : ℕ) : ℝ) - 34) / 9248 ≤ (WL.dim (LS Γ₀) : ℝ) ∧
      (Real.logb 2 ((qOf k ^ 2 : ℕ) : ℝ) - 34) / 9248 ≤ (WL.dim (LS Γ₁) : ℝ) := by
  obtain ⟨Γ₀, Γ₁, _, _, _, _, _, _, hc₀, hc₁, hn₀, hn₁, hs₀, hs₁, hi, hw, hd₀, hd₁⟩ :=
    latin_witnesses k
  have he : (Real.logb 2 ((qOf k ^ 2 : ℕ) : ℝ) - 34) / 9248 = ((k + 1 : ℕ) : ℝ) := by
    rw [log_order]
    push_cast
    ring
  exact ⟨Γ₀, Γ₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hc₀, hc₁, hn₀, hn₁, hs₀, hs₁, hi, hw,
    he.le.trans (Nat.cast_le.mpr hd₀), he.le.trans (Nat.cast_le.mpr hd₁)⟩

/-- Theorem 1.2 (`thm:lower`) of `wl-srg-version5.tex`. For every `k` there are two non-isomorphic strongly regular graphs with
parameters `(q², 3(q-1), q, 6)`, where `q = 2^{4624(k+1)+17}`, that `k`-WL does not distinguish.
They have `n = q² = 2^{9248(k+1)+34}` vertices, and both have Weisfeiler–Leman dimension at least
`k + 1 = (log₂ n - 34)/9248`. -/
theorem exists_srg_wl_dim_ge_log (k : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      G.IsSRGWith ((2 ^ (4624 * (k + 1) + 17)) ^ 2) (3 * (2 ^ (4624 * (k + 1) + 17) - 1))
        (2 ^ (4624 * (k + 1) + 17)) 6 ∧
      H.IsSRGWith ((2 ^ (4624 * (k + 1) + 17)) ^ 2) (3 * (2 ^ (4624 * (k + 1) + 17) - 1))
        (2 ^ (4624 * (k + 1) + 17)) 6 ∧
      IsEmpty (G ≃g H) ∧ WL.Indist k G H ∧
      Fintype.card V = 2 ^ (9248 * (k + 1) + 34) ∧
      (Nat.log 2 (Fintype.card V) - 34) / 9248 = k + 1 ∧
      k + 1 ≤ WL.dim G ∧ k + 1 ≤ WL.dim H :=
  WLLower.lower_bound k

/-- Consequence of Theorem 1.2 in `wl-srg-version5.tex`. For infinitely many orders there are two non-isomorphic SRGs with the same parameters
that no `k`-WL test at the indicated logarithmic dimension distinguishes. -/
theorem infinitely_many_orders :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
      ∃ (k d ℓ μ : ℕ) (V W : Type) (_ : Fintype V) (_ : DecidableEq V)
        (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph V) (H : SimpleGraph W)
        (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        G.IsSRGWith n d ℓ μ ∧ H.IsSRGWith n d ℓ μ ∧ IsEmpty (G ≃g H) ∧
        WL.Indist k G H ∧ Real.logb 2 n / 18530 ≤ (k : ℝ) ∧
        k + 1 ≤ WL.dim G ∧ k + 1 ≤ WL.dim H} := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  let k := b + 1
  obtain ⟨Γ₀, Γ₁, _, _, _, _, _, _, -, -, -, -, hs₀, hs₁, hi, hw, hd₀, hd₁⟩ :=
    latin_witnesses k
  have hbig : b + 1 < qOf k ^ 2 := by
    rw [qOf_sq]
    exact lt_of_le_of_lt (by omega : b + 1 ≤ 9248 * (k + 1) + 34) Nat.lt_two_pow_self
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlog : Real.logb 2 ((qOf k ^ 2 : ℕ) : ℝ) / 18530 ≤ k := by
    rw [log_order]
    linarith
  have hle : qOf k ^ 2 ≤ b := hb (show _ from
    ⟨by omega, k, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      LS Γ₀, LS Γ₁, inferInstance, inferInstance, hs₀, hs₁, hi, hw, hlog, hd₀, hd₁⟩)
  omega

end SRGLogLowerBound
