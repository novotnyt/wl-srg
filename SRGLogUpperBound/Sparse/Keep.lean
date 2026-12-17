/-
# Lemma 10.6 (keep)

For a fixed set `S` and a random set `F` with `Pr(x ∈ F) ≥ c₁τ` on `Ω`, if `|S ∩ Ω| ≥ c₁|S|`,
the overshoot `𝔼(|S ∩ F| - 2τ|S|)₊` is small, and `𝔼 e(S ∩ F, S ∩ F) ≤ Qτ² e(S,S)`, then with
probability at least `c₂ = c₁⁶/96`:
`c₂τ|S| ≤ |S ∩ F| ≤ 3τ|S|`, `|S ∩ F ∩ Ω| ≥ c₂|S ∩ F|` and `ν(S ∩ F) ≤ (Q/c₂) ν(S)` (`keep`).

`keep_overshoot` derives the overshoot bound for `F = N(U)` from Lemma 8.2, and `keep_edges` the
edge bound from pair bounds on edges.
-/
import SRGLogUpperBound.Sparse.Finish

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The constant `c₂ = c₁⁶/96` of Lemma 10.6. -/
noncomputable def keepC (c₁ : ℝ) : ℝ := c₁ ^ 6 / 96

/-- **Reverse Markov**: if `0 ≤ Y ≤ M`, then `𝔼Y ≤ t + M Pr(Y ≥ t)`. -/
theorem FDist.exp_le_of_bdd {α : Type*} [Fintype α] (D : FDist α) {Y : α → ℝ} {t M : ℝ}
    (hY : ∀ a, 0 < D.w a → Y a ≤ M) (ht : 0 ≤ t) (_hM : 0 ≤ M) :
    D.exp Y ≤ t + M * D.prob fun a => t ≤ Y a := by
  classical
  rw [FDist.prob_eq_exp, ← D.exp_mul_left, ← D.exp_const t, ← D.exp_add, D.exp_const t]
  refine D.exp_mono fun a ha => ?_
  split_ifs with h
  · have := hY a ha; linarith
  · push Not at h; linarith

/-- **Markov** with a possibly vanishing threshold. -/
theorem FDist.prob_gt_le {α : Type*} [Fintype α] (D : FDist α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hE : D.exp f ≤ K / M) :
    D.prob (fun a => K < f a) ≤ 1 / M := by
  classical
  rcases hK.lt_or_eq with hK' | hK'
  · refine (D.markov' (fun a _ => hf a) hK').trans ?_
    rw [div_le_div_iff₀ hK' hM]
    calc D.exp f * M ≤ K / M * M := by gcongr
      _ = 1 * K := by field_simp
  · subst hK'
    have hsum : ∑ a, D.w a * f a = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun a _ => mul_nonneg (D.nonneg a) (hf a))
      rw [zero_div] at hE; exact hE
    have hterm := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (D.nonneg a) (hf a)).1 hsum
    have h0 : D.prob (fun a => 0 < f a) = 0 := by
      unfold FDist.prob
      refine sum_eq_zero fun a _ => ?_
      split_ifs with hfa
      · rcases mul_eq_zero.1 (hterm a (mem_univ a)) with h | h
        · exact h
        · linarith
      · rfl
    rw [h0]; positivity

open Classical in
/-- **Lemma 10.6** (keep). -/
theorem keep (F : FDist (St V)) {τ c₁ Q : ℝ} (S Ω : Finset V) (hτ : 0 < τ) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (hSΩ : c₁ * #S ≤ #(S ∩ Ω)) (hS : 0 < #S)
    (hK1 : ∀ x ∈ Ω, c₁ * τ ≤ incl F x)
    (hK2 : F.exp (fun f => max 0 ((#(S ∩ f.1) : ℝ) - 2 * τ * #S)) ≤ c₁ ^ 2 / 12 * (τ * #S))
    (hQ : 0 ≤ Q) (hK3 : F.exp (fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) ≤ Q * τ ^ 2 * eST G S S) :
    keepC c₁ ≤ F.prob (fun f => keepC c₁ * τ * #S ≤ #(S ∩ f.1) ∧
      (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S ∧ keepC c₁ * #(S ∩ f.1) ≤ #(S ∩ f.1 ∩ Ω) ∧
      nu G (S ∩ f.1) ≤ Q / keepC c₁ * nu G S) := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = τ * #S := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  rw [← hT] at hK2
  set X : St V → ℝ := fun f => (#(S ∩ f.1 ∩ Ω) : ℝ)
  set Z : St V → ℝ := fun f => (#(S ∩ f.1) : ℝ)
  have hXZ : ∀ f, X f ≤ Z f := fun f => by
    simp only [X, Z]; exact_mod_cast card_le_card inter_subset_left
  -- the mean of `X`
  have hEX : c₁ ^ 2 * T ≤ F.exp X := by
    have e : F.exp X = ∑ x ∈ S ∩ Ω, incl F x := by
      show F.exp X = ∑ x ∈ S ∩ Ω, F.prob (fun st => x ∈ st.1)
      rw [← exp_card_inter F (fun f => f.1) (S ∩ Ω)]
      exact F.exp_congr fun f _ => by
        simp only [X]; congr 2; ext x; simp only [mem_inter]; tauto
    rw [e]
    calc c₁ ^ 2 * T = c₁ * #S * (c₁ * τ) := by rw [hT]; ring
      _ ≤ #(S ∩ Ω) * (c₁ * τ) := by gcongr
      _ = ∑ _x ∈ S ∩ Ω, c₁ * τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S ∩ Ω, incl F x := sum_le_sum fun x hx => hK1 x (mem_inter.1 hx).2
  -- truncation
  set Y : St V → ℝ := fun f => if Z f ≤ 3 * T then X f else 0
  have hXY : ∀ f, X f ≤ Y f + 3 * max 0 (Z f - 2 * T) := by
    intro f
    simp only [Y]
    split_ifs with hz
    · have : 0 ≤ 3 * max 0 (Z f - 2 * T) := by positivity
      linarith
    · push Not at hz
      have h1 := hXZ f
      have h2 : Z f - 2 * T ≤ max 0 (Z f - 2 * T) := le_max_right _ _
      linarith
  have hK2' : F.exp (fun f => max 0 (Z f - 2 * T)) ≤ c₁ ^ 2 / 12 * T := by
    have e : (fun f : St V => max 0 (Z f - 2 * T)) =
        fun f => max 0 ((#(S ∩ f.1) : ℝ) - 2 * τ * #S) := by
      ext f; simp only [Z, hT]; ring_nf
    rw [e]; exact hK2
  have hEY : 3 / 4 * c₁ ^ 2 * T ≤ F.exp Y := by
    have h1 := F.exp_mono fun f _ => hXY f
    rw [F.exp_add, F.exp_mul_left] at h1
    have : 3 * F.exp (fun f => max 0 (Z f - 2 * T)) ≤ 3 * (c₁ ^ 2 / 12 * T) := by
      gcongr
    linarith
  have hYb : ∀ f, 0 < F.w f → Y f ≤ 3 * T := by
    intro f _
    simp only [Y]
    split_ifs with hz
    · exact (hXZ f).trans hz
    · positivity
  have hrev := F.exp_le_of_bdd hYb (t := c₁ ^ 2 * T / 2) (by positivity) (by positivity)
  have hPY : c₁ ^ 2 / 12 ≤ F.prob fun f => c₁ ^ 2 * T / 2 ≤ Y f := by
    have : c₁ ^ 2 * T / 4 ≤ 3 * T * F.prob (fun f => c₁ ^ 2 * T / 2 ≤ Y f) := by linarith
    rw [show c₁ ^ 2 / 12 = (c₁ ^ 2 * T / 4) / (3 * T) by field_simp; ring, div_le_iff₀ (by positivity)]
    linarith
  -- edges
  set Mq : ℝ := 24 / c₁ ^ 2
  have hMq : 0 < Mq := by positivity
  have he0 : 0 ≤ Mq * (Q * τ ^ 2 * eST G S S) := by positivity
  have hPe : F.prob (fun f => Mq * (Q * τ ^ 2 * eST G S S) < (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) ≤
      c₁ ^ 2 / 24 := by
    have := F.prob_gt_le (f := fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) (fun f => Nat.cast_nonneg _)
      he0 hMq (by rw [mul_div_cancel_left₀ _ hMq.ne']; exact hK3)
    simpa [Mq] using this
  -- the good event
  have hgood : c₁ ^ 2 / 12 ≤ F.prob (fun f => c₁ ^ 2 * T / 2 ≤ Y f ∧
      (eST G (S ∩ f.1) (S ∩ f.1) : ℝ) ≤ Mq * (Q * τ ^ 2 * eST G S S)) +
      F.prob (fun f => Mq * (Q * τ ^ 2 * eST G S S) < (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) := by
    refine hPY.trans (le_trans (F.prob_mono fun f _ hf => ?_) (F.prob_or_le _ _))
    by_cases he : (eST G (S ∩ f.1) (S ∩ f.1) : ℝ) ≤ Mq * (Q * τ ^ 2 * eST G S S)
    · exact Or.inl ⟨hf, he⟩
    · exact Or.inr (not_le.1 he)
  have hc2 : 0 ≤ c₁ ^ 2 := sq_nonneg _
  have hkc : keepC c₁ ≤ c₁ ^ 2 / 24 := by
    unfold keepC
    have : c₁ ^ 6 ≤ c₁ ^ 2 := pow_le_pow_of_le_one hc₁.le hc₁1 (by norm_num)
    linarith
  refine le_trans (by linarith) (F.prob_mono fun f _ hf => ?_)
  obtain ⟨hY, he⟩ := hf
  have hYpos : 0 < Y f := lt_of_lt_of_le (by positivity) hY
  have hZ : Z f ≤ 3 * T := by
    by_contra hc
    simp only [Y, ite_eq_right hc] at hYpos
    exact lt_irrefl 0 hYpos
  have hYX : Y f = X f := by simp only [Y, ite_eq_left hZ]
  rw [hYX] at hY
  have hZ1 : c₁ ^ 2 * T / 2 ≤ Z f := hY.trans (hXZ f)
  have hc6 : keepC c₁ ≤ c₁ ^ 2 / 2 := by
    unfold keepC
    have : c₁ ^ 6 ≤ c₁ ^ 2 := pow_le_pow_of_le_one hc₁.le hc₁1 (by norm_num)
    linarith
  have hZ' : (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S := by
    have := hZ; simp only [Z] at this; rw [hT] at this; linarith
  refine ⟨?_, hZ', ?_, ?_⟩
  · calc keepC c₁ * τ * #S = keepC c₁ * T := by rw [hT]; ring
      _ ≤ c₁ ^ 2 / 2 * T := by gcongr
      _ = c₁ ^ 2 * T / 2 := by ring
      _ ≤ Z f := hZ1
  · have h1 : keepC c₁ * Z f ≤ keepC c₁ * (3 * T) := by gcongr; unfold keepC; positivity
    calc keepC c₁ * #(S ∩ f.1) = keepC c₁ * Z f := rfl
      _ ≤ keepC c₁ * (3 * T) := h1
      _ ≤ c₁ ^ 2 * T / 2 := by
          unfold keepC
          have : c₁ ^ 6 ≤ c₁ ^ 2 := pow_le_pow_of_le_one hc₁.le hc₁1 (by norm_num)
          nlinarith
      _ ≤ X f := hY
  · -- density
    have hZ0 : 0 < Z f := lt_of_lt_of_le (by positivity) hZ1
    unfold nu
    rw [div_le_iff₀ (by simp only [Z] at hZ0; positivity)]
    have hZ2 : (c₁ ^ 2 * T / 2) ^ 2 ≤ Z f ^ 2 := pow_le_pow_left₀ (by positivity) hZ1 2
    have hkey : Mq * (Q * τ ^ 2 * eST G S S) =
        Q / keepC c₁ * ((eST G S S : ℝ) / (#S : ℝ) ^ 2) * (c₁ ^ 2 * T / 2) ^ 2 := by
      have hc0 : c₁ ≠ 0 := hc₁.ne'
      have hS' : (#S : ℝ) ≠ 0 := hS0.ne'
      rw [hT]; unfold keepC
      rw [show Mq = 24 / c₁ ^ 2 from rfl]
      field_simp
      ring
    have hc0 : 0 ≤ Q / keepC c₁ * ((eST G S S : ℝ) / (#S : ℝ) ^ 2) := by
      unfold keepC; positivity
    calc (eST G (S ∩ f.1) (S ∩ f.1) : ℝ) ≤ Mq * (Q * τ ^ 2 * eST G S S) := he
      _ = Q / keepC c₁ * ((eST G S S : ℝ) / (#S : ℝ) ^ 2) * (c₁ ^ 2 * T / 2) ^ 2 := hkey
      _ ≤ Q / keepC c₁ * ((eST G S S : ℝ) / (#S : ℝ) ^ 2) * Z f ^ 2 := by gcongr
      _ = Q / keepC c₁ * ((eST G S S : ℝ) / (#S : ℝ) ^ 2) * (#(S ∩ f.1) : ℝ) ^ 2 := rfl

/-- The overshoot of `F = N(U)` for `|U| < 2u`, from Lemma 8.2. -/
theorem keep_overshoot [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (D : FDist (St V)) {u p : ℝ} (hD : D.AllSupp fun st => (#st.1 : ℝ) < 2 * u)
    (hp : ∀ z, incl D z ≤ p) (S : Finset V) :
    (D.map fun st => (nbhdSet G st.1, st.2)).exp
        (fun f => max 0 ((#(S ∩ f.1) : ℝ) - 2 * ((d : ℝ) * u / n) * #S)) ≤
      p * n * Real.sqrt ((d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) := by
  rw [FDist.exp_map]
  refine le_trans (D.exp_mono fun st hst => ?_) (retention h hP hn D hp S)
  have h1 := card_inter_nbhdSet_le (G := G) S st.1
  have h2 : (#st.1 : ℝ) * ((d : ℝ) / n * #S) ≤ 2 * ((d : ℝ) * u / n) * #S := by
    have hc : 0 ≤ (d : ℝ) / n * #S := by positivity
    calc (#st.1 : ℝ) * ((d : ℝ) / n * #S) ≤ 2 * u * ((d : ℝ) / n * #S) :=
          mul_le_mul_of_nonneg_right (hD st hst).le hc
      _ = 2 * ((d : ℝ) * u / n) * #S := by ring
  refine max_le (abs_nonneg _) ?_
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- The edges of `S ∩ F` from pair bounds on edges. -/
theorem keep_edges (F : FDist (St V)) {Q : ℝ} (hQ : ∀ x y, G.Adj x y → incl2 F x y ≤ Q)
    (S : Finset V) :
    F.exp (fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) ≤ Q * eST G S S := by
  rw [exp_eST_inter F (fun f => f.1) S]
  have : ∀ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2),
      F.prob (fun ω => p.1 ∈ ω.1 ∧ p.2 ∈ ω.1) ≤ Q := fun p hp => hQ p.1 p.2 (mem_filter.1 hp).2
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, eST, mul_comm]

end WLUpper
