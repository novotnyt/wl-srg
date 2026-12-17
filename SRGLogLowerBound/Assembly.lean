/-
# Theorem 1.2: the `Ω(log n)` lower bound

For every `k` let `r = 272(k+1)` and `q = 2^{17(r+1)} = 2^{4624(k+1)+17}`. Taking sixteen
symmetric dimension expanders `L₁,…,L₁₆` over `𝔽₂^{r×r}`, the groups `Γ₀, Γ₁` have order `q` and
nilpotency class two and are not isomorphic, their Latin square graphs are strongly regular with
parameters `(q², 3(q-1), q, 6)`, and Duplicator wins the bijective `(k+1)`-pebble game on them, so
`k`-WL does not distinguish them.

`k`-WL is `WL.col` from `WL.Basic` (the definition shared with the upper bounds), and
"`k`-WL does not distinguish" is `WL.Indist k`. The direction of Theorem 2.3 that turns a winning
strategy into `WL.Indist` is proved in `WL.PebbleGame`.

Fact (L2), `LS Γ ≅ LS Γ'` implies `Γ ≅ Γ'` for `|Γ| ≥ 5`, which the paper cites from
[BCPS22, Prop. 2.4, Thm. 2.5], is proved in `SRGLogLowerBound.LatinSquareIso`. The final theorem
`lower_bound` has no hypotheses.
-/
import SRGLogLowerBound.Game
import SRGLogLowerBound.NonIso
import SRGLogLowerBound.Expander
import SRGLogLowerBound.LatinSquareIso

open Matrix Module

namespace WLLower

/-- The order `q = 2^{4624(k+1)+17}` of the groups. -/
def qOf (k : ℕ) : ℕ := 2 ^ (4624 * (k + 1) + 17)

/-- **Theorem 1.2 (group form, unconditional).** For every `k` there are non-isomorphic groups
`Γ₀, Γ₁` of order `q = 2^{4624(k+1)+17}` and nilpotency class two whose Latin square graphs are
strongly regular with parameters `(q², 3(q-1), q, 6)` and are not distinguished by `j`-WL for any
`j ≤ k`. -/
theorem lower_bound_groups (k : ℕ) :
    ∃ (Γ₀ Γ₁ : Type) (_ : Group Γ₀) (_ : Group Γ₁) (_ : Fintype Γ₀) (_ : Fintype Γ₁)
      (_ : DecidableEq Γ₀) (_ : DecidableEq Γ₁),
      Fintype.card Γ₀ = qOf k ∧ Fintype.card Γ₁ = qOf k ∧
      Group.nilpotencyClass Γ₀ = 2 ∧ Group.nilpotencyClass Γ₁ = 2 ∧
      IsEmpty (Γ₀ ≃* Γ₁) ∧
      (LS Γ₀).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      (LS Γ₁).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      ∀ j ≤ k, WL.Indist j (LS Γ₀) (LS Γ₁) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 272 * (k + 1) := ⟨_, rfl⟩
  have hr2 : 2 ≤ r := by omega
  have : NeZero r := ⟨by omega⟩
  obtain ⟨L, hL, hexp⟩ := exists_expanding hr2
  have hcard : ∀ ε, Fintype.card (Γ L ε) = qOf k := by
    intro ε
    rw [card_Γ_eq L ε rfl, qOf, hr, show 17 * (272 * (k + 1) + 1) = 4624 * (k + 1) + 17 by ring]
  refine ⟨Γ L 0, Γ L 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcard 0, hcard 1, nilpotencyClass_Γ L 0,
    nilpotencyClass_Γ L 1, Γ_not_iso (by norm_num) L hL, ?_, ?_, fun j hj => ?_⟩
  · have := LS_isSRG (Γ := Γ L 0); rwa [hcard 0] at this
  · have := LS_isSRG (Γ := Γ L 1); rwa [hcard 1] at this
  · exact WL.indist_of_duplicatorWins (duplicator_wins hL hexp hr2 j (by rw [hr]; omega))

theorem qOf_ge_five (k : ℕ) : 5 ≤ qOf k := by
  unfold qOf
  calc 5 ≤ 2 ^ 17 := by norm_num
    _ ≤ 2 ^ (4624 * (k + 1) + 17) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem qOf_sq (k : ℕ) : qOf k ^ 2 = 2 ^ (9248 * (k + 1) + 34) := by
  rw [qOf, ← pow_mul, show (4624 * (k + 1) + 17) * 2 = 9248 * (k + 1) + 34 by ring]

/-- The order is an exact power of two, so the real logarithm involves no rounding. -/
theorem log_order (k : ℕ) :
    Real.logb 2 ((qOf k ^ 2 : ℕ) : ℝ) = 9248 * ((k : ℝ) + 1) + 34 := by
  rw [qOf_sq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- All conclusions refer to the same two Latin square graphs. -/
theorem latin_witnesses (k : ℕ) :
    ∃ (Γ₀ Γ₁ : Type) (_ : Group Γ₀) (_ : Group Γ₁) (_ : Fintype Γ₀) (_ : Fintype Γ₁)
      (_ : DecidableEq Γ₀) (_ : DecidableEq Γ₁),
      Fintype.card Γ₀ = qOf k ∧ Fintype.card Γ₁ = qOf k ∧
      Group.nilpotencyClass Γ₀ = 2 ∧ Group.nilpotencyClass Γ₁ = 2 ∧
      (LS Γ₀).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      (LS Γ₁).IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      IsEmpty (LS Γ₀ ≃g LS Γ₁) ∧ WL.Indist k (LS Γ₀) (LS Γ₁) ∧
      k + 1 ≤ WL.dim (LS Γ₀) ∧ k + 1 ≤ WL.dim (LS Γ₁) := by
  obtain ⟨Γ₀, Γ₁, _, _, _, _, _, _, hc₀, hc₁, hnil₀, hnil₁, hiso, hsrg₀, hsrg₁, hind⟩ :=
    lower_bound_groups k
  have hiso' : IsEmpty (LS Γ₀ ≃g LS Γ₁) :=
    ⟨fun e => (nonempty_mulEquiv_of_LS_iso (by rw [hc₀]; exact qOf_ge_five k) e).elim hiso.false⟩
  exact ⟨Γ₀, Γ₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hc₀, hc₁, hnil₀, hnil₁, hsrg₀, hsrg₁, hiso', hind k le_rfl,
    WL.le_dim_of_indist hiso' hind, WL.le_dim_of_indist ⟨fun e => hiso'.false e.symm⟩
      fun j hj => (hind j hj).symm⟩

/-- **Theorem 1.2.** For every `k` there are two non-isomorphic strongly regular
graphs with parameters `(q², 3(q-1), q, 6)`, `q = 2^{4624(k+1)+17}`, that `k`-WL does not
distinguish. Their order is `n = q² = 2^{9248(k+1)+34}`, and both have Weisfeiler–Leman dimension
at least `k + 1 = (log₂ n - 34)/9248`. -/
theorem lower_bound (k : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      G.IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      H.IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      IsEmpty (G ≃g H) ∧ WL.Indist k G H ∧
      Fintype.card V = 2 ^ (9248 * (k + 1) + 34) ∧
      (Nat.log 2 (Fintype.card V) - 34) / 9248 = k + 1 ∧
      k + 1 ≤ WL.dim G ∧ k + 1 ≤ WL.dim H := by
  obtain ⟨Γ₀, Γ₁, _, _, _, _, _, _, -, -, -, -, hsrg₀, hsrg₁, hiso, hind, hd₀, hd₁⟩ :=
    latin_witnesses k
  have hn : Fintype.card (Γ₀ × Γ₀) = 2 ^ (9248 * (k + 1) + 34) := by
    rw [hsrg₀.card, qOf_sq]
  refine ⟨Γ₀ × Γ₀, Γ₁ × Γ₁, inferInstance, inferInstance, inferInstance, inferInstance, LS Γ₀,
    LS Γ₁, inferInstance, inferInstance, hsrg₀, hsrg₁, hiso, hind, hn, ?_, hd₀, hd₁⟩
  rw [hn, Nat.log_pow (by norm_num)]
  omega

end WLLower
