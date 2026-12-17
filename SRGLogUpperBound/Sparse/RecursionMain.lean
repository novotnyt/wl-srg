/-
# Lemma 9.2 (the growth recursion)

`stepOK_of_large` verifies the numeric conditions of one step from a few facts that hold for
large `n`; `recursion` is Lemma 9.2: for every factor satisfying (F1)–(F4) there is a distribution
whose outcomes have size `Θ(δ(n/d)²)`, edge density `R²ν(T) ≤ Cn^{-ρ}`, `O(log n)` defining
vertices, and inclusion probabilities as in Lemma 9.2(b).
-/
import SRGLogUpperBound.Sparse.RecursionCore

open Finset

namespace WLUpper

/-- **One step**, numeric conditions for large `n`. Here `M = 36`, `f₀ = 16·3^I`. -/
theorem stepOK_of_large {n d : ℕ} {m R τ E ρ C₀ K₁ K' ν₀ u s t f X : ℝ} {I hmax i : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hm : 0 < m) (hR : 1 ≤ R) (_hC₀ : 1 ≤ C₀) (hτ : 0 < τ)
    (hu : u = τ * n / d) (hu1 : 1 ≤ u) (hK₁ : 1 ≤ K₁) (hK' : 0 ≤ K') (hE : 1 ≤ E)
    (hnmR : (n : ℝ) / (d * m) ≤ C₀ * R)
    (hhmax : 2 ^ (I + 1) * K₁ * (3 * (16 * 3 ^ I)) ≤ hmax) (hi : i ≤ I)
    (hf : 16 * 3 ^ I ≤ f) (hf' : f ≤ 3 * (16 * 3 ^ I)) (hs : 36 * u ≤ s) (ht : 36 * u ≤ t)
    (ht' : t ≤ 36 * n / d) (hrel : t = f * ((d : ℝ) ^ 2 / n) * s * τ ^ i)
    (hX : X = R ^ 2 * (400 * I * E) ^ I * ν₀) (hν₀ : 0 ≤ ν₀)
    (hL1 : 2 ^ (I - 1) * (3 * (16 * 3 ^ I)) * K₁ / 36 ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 2))
    (hL2 : 8 * 2 ^ I * (3 * (16 * 3 ^ I)) * K₁ ≤ (n : ℝ) / d)
    (hX3 : K' * X ≤ (n : ℝ) ^ (-ρ / 2)) (hX8 : (41 + 729 * C₀) * (K' * X) ≤ 1 / 4) :
    StepOK n d m R τ E ρ K₁ K' ν₀ I hmax s t i := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  have hκ : (0 : ℝ) < (d : ℝ) ^ 2 / n := by positivity
  have hτi : 0 < τ ^ i := pow_pos hτ i
  have h3I : (0 : ℝ) < 3 ^ I := by positivity
  set f₀ : ℝ := 16 * 3 ^ I with hf₀
  have hf₀0 : 0 < f₀ := by positivity
  -- `τ^i κ s = t/f` and `u/τ = n/d`
  have hκs : τ ^ i * ((d : ℝ) ^ 2 / n) * s = t / f := by rw [hrel]; field_simp
  have huτ : u / τ = n / d := by rw [hu]; field_simp
  refine ⟨fun hi0 => ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · -- `k2`
    set w := ((n : ℝ) / d) ^ ((1 : ℝ) / 2) with hw
    have hw2 : w * w = (n : ℝ) / d := by
      rw [hw, ← Real.rpow_add (by positivity)]; norm_num
    have hw0 : 0 ≤ w := by positivity
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have e : (d : ℝ) / n * ((τ / 2) ^ k * (d * s / K₁)) = 2 / 2 ^ (k + 1) * (t / f) / (τ * K₁) := by
      rw [← hκs, div_pow, pow_succ, pow_succ]
      field_simp
    rw [e]
    -- `t/(fτ) ≥ 36 (n/d)/(3f₀)`
    have h1 : 36 * ((n : ℝ) / d) / (3 * f₀) ≤ t / f / τ := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have h36 : 36 * u = 36 * ((n : ℝ) / d) * τ := by rw [hu]; ring
      calc 36 * ((n : ℝ) / d) / (3 * f₀) * (f * τ) ≤ 36 * ((n : ℝ) / d) / (3 * f₀) * (3 * f₀ * τ) := by
            gcongr
        _ = 36 * ((n : ℝ) / d) * τ := by field_simp
        _ = 36 * u := h36.symm
        _ ≤ t := ht
    have h2 : (2 : ℝ) / 2 ^ I ≤ 2 / 2 ^ (k + 1) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hi)
    have h3 : 2 / 2 ^ I * (36 * ((n : ℝ) / d) / (3 * f₀)) / K₁ ≤
        2 / 2 ^ (k + 1) * (t / f) / (τ * K₁) := by
      have e3 : 2 / 2 ^ (k + 1) * (t / f) / (τ * K₁) = 2 / 2 ^ (k + 1) * (t / f / τ) / K₁ := by
        field_simp
      rw [e3]
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    refine le_trans ?_ h3
    -- `w ≤ c₂ w²` from `w ≥ 1/c₂`
    have hI1 : (2 : ℝ) ^ (I - 1) * 2 = 2 ^ I := by
      rw [← pow_succ]; congr 1; omega
    have e2 : 2 / 2 ^ I * (36 * ((n : ℝ) / d) / (3 * f₀)) / K₁ =
        w * w / (2 ^ (I - 1) * (3 * f₀) * K₁ / 36) := by
      rw [hw2, ← hI1]; field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hL1 hw0
  · -- `k3`
    have : R ^ 2 * ((400 * I * E) ^ I * (K' * ν₀)) = K' * X := by rw [hX]; ring
    rw [this]; exact hX3
  · -- `k5`
    have e : (d : ℝ) / n * ((3 * τ) ^ i * (4 * d * s)) = 4 * 3 ^ i * (t / f) := by
      rw [← hκs, mul_pow]; ring
    rw [e]
    have h1 : (4 : ℝ) * 3 ^ i ≤ 4 * 3 ^ I := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi; linarith
    have h2 : 4 * 3 ^ i * (t / f) ≤ 4 * 3 ^ I * (t / f₀) := by
      have ht0 : 0 ≤ t := by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (by linarith : (0:ℝ) ≤ u)]
      exact mul_le_mul h1 (div_le_div_of_nonneg_left ht0 hf₀0 hf) (by positivity) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hf₀]; field_simp; ring
  · -- `k6`
    have e : (τ / 2) ^ i * (d * s / K₁) = t * ((n : ℝ) / d) / (2 ^ i * f * K₁) := by
      have : (τ / 2) ^ i * (d * s / K₁) = (τ ^ i * ((d : ℝ) ^ 2 / n) * s) * ((n : ℝ) / d) /
          (2 ^ i * K₁) := by rw [div_pow]; field_simp
      rw [this, hκs]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have ht0 : 0 ≤ t := by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (by linarith : (0:ℝ) ≤ u)]
    have h1 : (2 : ℝ) ^ i * f * K₁ ≤ 2 ^ I * (3 * f₀) * K₁ := by
      gcongr
      · norm_num
    calc 8 * t * (2 ^ i * f * K₁) ≤ 8 * t * (2 ^ I * (3 * f₀) * K₁) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t * (8 * 2 ^ I * (3 * f₀) * K₁) := by ring
      _ ≤ t * ((n : ℝ) / d) := mul_le_mul_of_nonneg_left hL2 ht0
  · -- `k7`
    have ht0' : t ≠ 0 := by
      have : 0 < t := lt_of_lt_of_le (by positivity) ht
      exact this.ne'
    have e : 2 * n * t / (d * ((τ / 2) ^ i * (d * s / K₁))) = 2 * 2 ^ i * K₁ * f := by
      have : (d : ℝ) * ((τ / 2) ^ i * (d * s / K₁)) = (τ ^ i * ((d : ℝ) ^ 2 / n) * s) * n / (2 ^ i * K₁) := by
        rw [div_pow]; field_simp
      rw [this, hκs]; field_simp
    rw [e]
    refine le_trans ?_ hhmax
    have h1 : (2 : ℝ) ^ i ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) hi
    calc 2 * 2 ^ i * K₁ * f ≤ 2 * 2 ^ I * K₁ * (3 * f₀) := by gcongr
      _ = 2 ^ (I + 1) * K₁ * (3 * f₀) := by ring
  · -- `k8`
    have hX0 : 0 ≤ K' * X := by rw [hX]; positivity
    have h9 : 9 / t ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 36) (by linarith : (0:ℝ) ≤ u)])]
      nlinarith
    have hRX : R * ((400 * I * E) ^ I * (K' * ν₀)) ≤ K' * X := by
      rw [hX]
      have : R * ((400 * I * E) ^ I * (K' * ν₀)) ≤ R ^ 2 * ((400 * I * E) ^ I * (K' * ν₀)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      linarith [show R ^ 2 * ((400 * I * E) ^ I * (K' * ν₀)) = K' * (R ^ 2 * (400 * I * E) ^ I * ν₀)
        by ring]
    have htm : t / m ≤ 36 * C₀ * R := by
      rw [div_le_iff₀ hm]
      have : (36 : ℝ) * n / d = 36 * ((n : ℝ) / (d * m)) * m := by field_simp
      calc t ≤ 36 * n / d := ht'
        _ = 36 * ((n : ℝ) / (d * m)) * m := this
        _ ≤ 36 * (C₀ * R) * m := by gcongr
        _ = 36 * C₀ * R * m := by ring
    have h81 : 81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * t / m ≤ 729 * C₀ * (K' * X) := by
      have e : 81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * t / m =
          81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * (t / m) := by ring
      rw [e]
      have hRX' : R * (R * ((400 * I * E) ^ I * (K' * ν₀))) = K' * X := by rw [hX]; ring
      calc 81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * (t / m) ≤
          81 / 4 * (R * ((400 * I * E) ^ I * (K' * ν₀))) * (36 * C₀ * R) :=
            mul_le_mul_of_nonneg_left htm (by positivity)
        _ = 729 * C₀ * (R * (R * ((400 * I * E) ^ I * (K' * ν₀)))) := by ring
        _ = 729 * C₀ * (K' * X) := by rw [hRX']
    have h41 : 41 * (R * ((400 * I * E) ^ I * (K' * ν₀))) ≤ 41 * (K' * X) := by linarith
    linarith

/-- `A ≤ x^ρ` once `x ≥ A^{1/ρ}`. -/
theorem le_rpow_of_rpow_inv_le {A ρ x : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hx : A ^ (1 / ρ) ≤ x) :
    A ≤ x ^ ρ := by
  have h1 : (A ^ (1 / ρ)) ^ ρ ≤ x ^ ρ :=
    Real.rpow_le_rpow (Real.rpow_nonneg hA _) hx hρ.le
  rwa [← Real.rpow_mul hA, one_div_mul_cancel hρ.ne', Real.rpow_one] at h1

/-- `√(c²) = c` in `rpow` form. -/
theorem sq_rpow_half {c : ℝ} (hc : 0 ≤ c) : (c ^ 2) ^ ((1 : ℝ) / 2) = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- `log n ≤ ⌊log₂ n⌋ + 1`. -/
theorem log_le_lg (n : ℕ) (hn : 0 < n) : Real.log n ≤ Nat.log 2 n + 1 := by
  have h1 : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast h1)
  have h3 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h4 : (0 : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := Nat.cast_nonneg _
  push_cast at h2 h4
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Lemma 9.2** (the growth recursion). -/
theorem recursion (I : ℕ) (hI : 2 ≤ I) {ρ : ℝ} (hρ : 0 < ρ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (b : ℕ) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (n d ℓ μ : ℕ) (m R : ℝ), G.IsSRGWith n d ℓ μ → SparsePair G n d ℓ μ m R C₀ → 0 < d →
      d ≤ n → N₀ ≤ n → ∀ (F : FDist (St V)) (τ H E : ℝ), 0 < τ → 1 ≤ τ * n / d → 1 ≤ H →
      H ≤ E → F.AllSupp (fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b) →
      (∀ x, incl F x ≤ H * τ) → (∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2) →
      (∀ S : Finset V, ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S →
        R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) →
        1 - 1 / (100 * I) ≤ F.prob fun f => τ * #S / 2 ≤ #(S ∩ f.1) ∧
          (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S) →
      R ^ 2 * (400 * I * E) ^ I * ((d : ℝ) / n + 1 / (m * (τ * n / d))) ≤ (n : ℝ) ^ (-ρ) →
      τ ≤ (n : ℝ) ^ (-ρ) → (d : ℝ) ^ 2 / n * τ ^ I ≤ (n : ℝ) ^ (-ρ) →
      ∃ D : FDist (St V), D.AllSupp (fun st => Vis G st.2 st.1 ∧
          (#st.2 : ℝ) ≤ K * (Nat.log 2 n + 1) ∧
          δ / C * ((n : ℝ) / d) ^ 2 ≤ #st.1 ∧ (#st.1 : ℝ) ≤ C * δ * ((n : ℝ) / d) ^ 2 ∧
          R ^ 2 * nu G st.1 ≤ C * (n : ℝ) ^ (-ρ)) ∧
        (∀ x, incl D x ≤ C * (C * H ^ I) ^ 12 * H ^ I * (δ / ((d : ℝ) ^ 2 / n))) ∧
        (∀ x y, G.Adj x y → incl2 D x y ≤ C * (C * H ^ I) ^ 12 * E ^ (2 * I - 1) *
          (1 + R / (τ * n / d)) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2) := by
  have hI1 : 1 ≤ I := by omega
  -- the constants
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ℝ, f₀ = 16 * 3 ^ I := ⟨_, rfl⟩
  have hf₀0 : 0 < f₀ := by rw [hf₀]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 4 + 16 * 36 + 2 * C₀ := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; linarith
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = K₁ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  obtain ⟨hmax, hhmax⟩ : ∃ hmax : ℕ, hmax = ⌈2 ^ (I + 1) * K₁ * (3 * f₀)⌉₊ := ⟨_, rfl⟩
  have hhmax' : 2 ^ (I + 1) * K₁ * (3 * f₀) ≤ hmax := hhmax ▸ Nat.le_ceil _
  have hmaxf : f₀ ≤ hmax := by
    refine le_trans ?_ hhmax'
    have : (1 : ℝ) ≤ 2 ^ (I + 1) * K₁ * 3 := by
      have : (1 : ℝ) ≤ 2 ^ (I + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  obtain ⟨ch, hch⟩ : ∃ ch : ℝ, ch = 2 * hmax * 2 ^ I / f₀ := ⟨_, rfl⟩
  have hch0 : 0 ≤ ch := by rw [hch]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = 2 + 4 * (hmax / f₀) ^ 2 *
      (2 + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2) + (3 + 4 * C₀ ^ 2)) := ⟨_, rfl⟩
  have hCfin0 : 0 ≤ Cfin := by rw [hCfin]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 2 ^ I * K₁ + 4 * 3 ^ I + K' + 8 * 2 ^ I + ch +
      8 * 2 ^ (2 * I) * Cfin := ⟨_, rfl⟩
  have hCge : 1 ≤ C ∧ 2 ^ I * K₁ ≤ C ∧ 4 * 3 ^ I ≤ C ∧ K' ≤ C ∧ 8 * 2 ^ I ≤ C ∧ ch ≤ C ∧
      8 * 2 ^ (2 * I) * Cfin ≤ C := by
    have h1 : (0 : ℝ) ≤ 2 ^ I * K₁ := by positivity
    have h2 : (0 : ℝ) ≤ 4 * 3 ^ I := by positivity
    have h3 : (0 : ℝ) ≤ 8 * 2 ^ I := by positivity
    have h4 : (0 : ℝ) ≤ 8 * 2 ^ (2 * I) * Cfin := by positivity
    rw [hC]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 17 * (I * b + hmax) + I * b := ⟨_, rfl⟩
  refine ⟨C, K, hCge.1, by rw [hK]; positivity, fun δ hδ hδ1 => ?_⟩
  -- the threshold
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 36 + 3 * f₀ + 72 / δ + K' ^ 2 + 4 * (41 + 729 * C₀) * K' :=
    ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 ^ (I - 1) * (3 * f₀) * K₁ / 36 := ⟨_, rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ, cf = 2 ^ (I - 1) * K₁ / δ := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hcf0 : 0 ≤ cf := by rw [hcf]; positivity
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = c₂ ^ 2 + 8 * 2 ^ I * (3 * f₀) * K₁ + cf ^ 2 := ⟨_, rfl⟩
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  refine ⟨⌈A₁ ^ (1 / ρ)⌉₊ + ⌈(C₀ * A₂) ^ (10 : ℝ)⌉₊ + 1, ?_⟩
  intro V _ _ _ G _ n d ℓ μ m R h hP hd hdn hN₀ F τ H E hτ hu hH hHE hFvis hF1 hF1' hF2 hF3 hF4a
    hF4b
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hm1, -, hRd, hR2, hdn', hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hR1 := hP.R_ge
  have hE1 : 1 ≤ E := hH.trans hHE
  -- `n^ρ ≥ A₁` and `n/d ≥ A₂`
  have hnρ : A₁ ≤ (n : ℝ) ^ ρ := le_rpow_of_rpow_inv_le hA₁0 hρ (by
    have := Nat.le_ceil (A₁ ^ (1 / ρ))
    have h2 : (⌈A₁ ^ (1 / ρ)⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈A₁ ^ (1 / ρ)⌉₊ ≤ n)
    linarith)
  have hn10 : C₀ * A₂ ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := le_rpow_of_rpow_inv_le (by positivity)
    (by norm_num) (by
    have := Nat.le_ceil ((C₀ * A₂) ^ (10 : ℝ))
    have h2 : (⌈(C₀ * A₂) ^ (10 : ℝ)⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (by omega : ⌈(C₀ * A₂) ^ (10 : ℝ)⌉₊ ≤ n)
    rw [show (1 : ℝ) / (1 / 10) = 10 by norm_num]; linarith)
  have hnd : A₂ ≤ (n : ℝ) / d := by
    have h1 : (d : ℝ) / n * m ≤ C₀ := by
      have := hP.s3_hi
      have : (d : ℝ) / n * m ≤ (d : ℝ) / n * m * R := le_mul_of_one_le_right (by positivity) hR1
      linarith
    have h2 : m ≤ C₀ * ((n : ℝ) / d) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR] at h1
      rw [mul_div_assoc', le_div_iff₀ hdR]; linarith
    have h3 : C₀ * A₂ ≤ C₀ * ((n : ℝ) / d) := hn10.trans (hP.m_ge.trans h2)
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hmid : 0 ≤ 8 * 2 ^ I * (3 * f₀) * K₁ := by positivity
  have hw2 : c₂ ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 2) := by
    rw [← sq_rpow_half hc₂0]
    exact Real.rpow_le_rpow (sq_nonneg _) (le_trans (by rw [hA₂]; nlinarith [sq_nonneg cf]) hnd)
      (by norm_num)
  have hwf : cf ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 2) := by
    rw [← sq_rpow_half hcf0]
    exact Real.rpow_le_rpow (sq_nonneg _) (le_trans (by rw [hA₂]; nlinarith [sq_nonneg c₂]) hnd)
      (by norm_num)
  have hnd8 : 8 * 2 ^ I * (3 * f₀) * K₁ ≤ (n : ℝ) / d := by
    refine le_trans ?_ hnd; rw [hA₂]; nlinarith [sq_nonneg c₂, sq_nonneg cf]
  -- smallness of `n^{-ρ}`
  have hnρ' : (n : ℝ) ^ (-ρ) ≤ 1 / A₁ := by
    rw [Real.rpow_neg hnR.le, ← one_div]
    exact one_div_le_one_div_of_le (by rw [hA₁]; positivity) hnρ
  have hle : ∀ X, 0 < X → X ≤ A₁ → (n : ℝ) ^ (-ρ) ≤ 1 / X := fun X hX hXA =>
    hnρ'.trans (one_div_le_one_div_of_le hX hXA)
  have hpos1 : (0 : ℝ) ≤ 3 * f₀ := by positivity
  have hpos2 : (0 : ℝ) ≤ 72 / δ := by positivity
  have hpos3 : (0 : ℝ) ≤ K' ^ 2 := by positivity
  have hpos4 : (0 : ℝ) ≤ 4 * (41 + 729 * C₀) * K' := by positivity
  have hA36 : 36 ≤ A₁ := by rw [hA₁]; linarith
  have hA3f : 3 * f₀ ≤ A₁ := by rw [hA₁]; linarith
  have hA72 : 72 / δ ≤ A₁ := by rw [hA₁]; linarith
  have hAK : K' ^ 2 ≤ A₁ := by rw [hA₁]; linarith
  have hA41 : 4 * (41 + 729 * C₀) * K' ≤ A₁ := by rw [hA₁]; linarith
  have hτ36 : τ ≤ 1 / 36 := hF4a.trans (hle 36 (by norm_num) hA36)
  have hτ1 : τ < 1 := by linarith
  have hκ0 : 0 < (d : ℝ) ^ 2 / n := by positivity
  have hκ2 : 1 / 2 ≤ (d : ℝ) ^ 2 / n := hP.kappa_lo
  have hκτ : (d : ℝ) ^ 2 / n * τ ^ I ≤ 1 / (3 * f₀) := hF4b.trans (hle _ (by positivity) hA3f)
  have hκτδ : (d : ℝ) ^ 2 / n * τ ^ I ≤ δ / 72 := by
    have := hF4b.trans (hle _ (by positivity) hA72)
    rwa [one_div_div] at this
  -- `X = R²L^I ν₀ ≤ n^{-ρ}`
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = τ * n / d := ⟨_, rfl⟩
  rw [← hu'] at hu hF3
  have hu0 : 0 < u := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = R ^ 2 * (400 * I * E) ^ I * ((d : ℝ) / n + 1 / (m * u)) :=
    ⟨_, rfl⟩
  have hXn : X ≤ (n : ℝ) ^ (-ρ) := hX ▸ hF3
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX3 : K' * X ≤ (n : ℝ) ^ (-ρ / 2) := by
    have hsplit : (n : ℝ) ^ (-ρ) = (n : ℝ) ^ (-ρ / 2) * (n : ℝ) ^ (-ρ / 2) := by
      rw [← Real.rpow_add hnR]; ring_nf
    have hhalf : K' ≤ (n : ℝ) ^ (ρ / 2) := by
      by_contra hc; push Not at hc
      have h1 : ((n : ℝ) ^ (ρ / 2)) ^ 2 < K' ^ 2 :=
        pow_lt_pow_left₀ hc (by positivity) (by norm_num)
      have h2 : ((n : ℝ) ^ (ρ / 2)) ^ 2 = (n : ℝ) ^ ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; ring_nf
      linarith
    have hK'n : K' * (n : ℝ) ^ (-ρ / 2) ≤ 1 := by
      rw [show -ρ / 2 = -(ρ / 2) by ring, Real.rpow_neg hnR.le, ← div_eq_mul_inv,
        div_le_one (by positivity)]
      exact hhalf
    calc K' * X ≤ K' * (n : ℝ) ^ (-ρ) := mul_le_mul_of_nonneg_left hXn hK'0
      _ = (K' * (n : ℝ) ^ (-ρ / 2)) * (n : ℝ) ^ (-ρ / 2) := by rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-ρ / 2) := mul_le_mul_of_nonneg_right hK'n (by positivity)
      _ = (n : ℝ) ^ (-ρ / 2) := one_mul _
  have hX8 : (41 + 729 * C₀) * (K' * X) ≤ 1 / 4 := by
    have h1 : (41 + 729 * C₀) * (K' * X) ≤ (41 + 729 * C₀) * K' * (1 / A₁) := by
      have : K' * X ≤ K' * (1 / A₁) := mul_le_mul_of_nonneg_left (hXn.trans hnρ') hK'0
      nlinarith
    refine h1.trans ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  /- ### The number of final intersections and the target scale -/
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hκ] at hκ0 hκ2 hκτ hκτδ
  have hex : ∃ j : ℕ, 36 < δ / (κ * τ ^ (j + 1)) := by
    refine ⟨I - 1, ?_⟩
    rw [show I - 1 + 1 = I by omega, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨js, hjs⟩ : ∃ js, js = Nat.find hex := ⟨_, rfl⟩
  have hjs1 : 36 < δ / (κ * τ ^ (js + 1)) := hjs ▸ Nat.find_spec hex
  have hjsI : js + 1 ≤ I := by
    have : js ≤ I - 1 := hjs ▸ Nat.find_min' hex (by
      rw [show I - 1 + 1 = I by omega, lt_div_iff₀ (by positivity)]; linarith)
    omega
  have hjsmin : 0 < js → δ / (κ * τ ^ js) ≤ 36 := by
    intro h0
    have := Nat.find_min hex (show js - 1 < Nat.find hex by omega)
    push Not at this
    rwa [show js - 1 + 1 = js by omega] at this
  obtain ⟨ss, hss⟩ : ∃ ss : ℝ, ss = δ / (κ * τ ^ js) * (n / d) := ⟨_, rfl⟩
  have hss1 : 36 * u ≤ ss := by
    have e : ss = δ / (κ * τ ^ (js + 1)) * u := by
      rw [hss, hu']; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hjs1.le hu0.le
  have huτ : 36 * u / τ = 36 * ((n : ℝ) / d) := by rw [hu']; field_simp
  have hss2 : ss ≤ 36 * u / τ := by
    rw [huτ, hss]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases Nat.eq_zero_or_pos js with h0 | h0
    · rw [h0, pow_zero, mul_one, div_le_iff₀ hκ0]; nlinarith
    · exact hjsmin h0
  have hZ : τ ^ js * d * ss / n = δ / κ := by
    rw [hss, hκ]; field_simp
  /- ### The schedule -/
  have hf16 : (16 : ℝ) ≤ f₀ := by
    rw [hf₀]
    have h3 : (1 : ℝ) ≤ 3 ^ I := one_le_pow₀ (by norm_num)
    linarith
  have hf₀κ : 1 < κ * f₀ := by
    have := mul_le_mul hκ2 hf16 (by norm_num) hκ0.le
    linarith
  have heI : Real.exp 1 * (κ * f₀) * τ ^ I < 1 := by
    have h1 : κ * f₀ * τ ^ I ≤ 1 / 3 := by
      have h2 : κ * τ ^ I * f₀ ≤ 1 / (3 * f₀) * f₀ := mul_le_mul_of_nonneg_right hκτ hf₀0.le
      have e : 1 / (3 * f₀) * f₀ = 1 / 3 := by field_simp
      calc κ * f₀ * τ ^ I = κ * τ ^ I * f₀ := by ring
        _ ≤ 1 / (3 * f₀) * f₀ := h2
        _ = 1 / 3 := e
    have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    calc Real.exp 1 * (κ * f₀) * τ ^ I = Real.exp 1 * (κ * f₀ * τ ^ I) := by ring
      _ ≤ Real.exp 1 * (1 / 3) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ < 3 * (1 / 3) := mul_lt_mul_of_pos_right he (by norm_num)
      _ = 1 := by norm_num
  have hs₀ : 36 * u ≤ (n : ℝ) / d := by
    rw [hu']
    have : 36 * (τ * n / d) = 36 * τ * ((n : ℝ) / d) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hs₀' : (n : ℝ) / d ≤ 36 * u / τ := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
    rw [huτ]; linarith
  obtain ⟨N, f, i, sc, hN15, hN1, hNub, hff₀, hfe, hsc0, hscN, hi, hrel, hwin⟩ :=
    scale_schedule (I := I) 15 hκ0 hτ hτ1 hu0 (by norm_num) hf₀κ heI hs₀ hs₀' hss1 hss2
  have hf3 : f ≤ 3 * f₀ := hfe.trans (mul_le_mul_of_nonneg_right
    (by have := Real.exp_one_lt_d9; linarith) hf₀0.le)
  have hsc : ∀ r, 36 * u ≤ sc r ∧ sc r ≤ 36 * n / d := fun r =>
    ⟨(hwin r).1, by have := (hwin r).2; rw [huτ] at this; rwa [mul_div_assoc]⟩
  /- ### The core -/
  have hnmR : (n : ℝ) / (d * m) ≤ C₀ * R := by
    have h1 := hP.s3_lo
    have hC₀0 : 0 < C₀ := by linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC₀0] at h1
    have e : (d : ℝ) / n * m * R * C₀ = C₀ * R * (d * m) / n := by ring
    rw [e, le_div_iff₀ hnR] at h1
    linarith
  have hok : ∀ r < N, StepOK n d m R τ E ρ (4 + 16 * 36 + 2 * C₀)
      ((4 + 16 * 36 + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)))
      ((d : ℝ) / n + 1 / (m * u)) I hmax (sc r) (sc (r + 1)) (i r) := by
    intro r _
    rw [← hK₁, ← hK']
    refine stepOK_of_large (f := f) (s := sc r) (t := sc (r + 1)) hn hd hm0 hR1 hC₀ hτ hu' hu
      hK₁1 hK'0 hE1 hnmR
      (by rw [← hf₀]; exact hhmax') (hi r) (by rw [← hf₀]; exact hff₀) (by rw [← hf₀]; exact hf3)
      (hsc r).1 (hsc (r + 1)).1 (hsc (r + 1)).2 (by rw [hrel r, hκ]) hX (by positivity) ?_ ?_ hX3 hX8
    · rw [← hf₀, ← hc₂]; exact hw2
    · rw [← hf₀]; exact hnd8
  have hfk2 : 0 < js → ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤
      (d : ℝ) / n * ((τ / 2) ^ (js - 1) * (d * sc N / (4 + 16 * 36 + 2 * C₀))) := by
    intro hj0
    rw [← hK₁, hscN]
    set w := ((n : ℝ) / d) ^ ((1 : ℝ) / 2) with hw
    have hw2' : w * w = (n : ℝ) / d := by
      rw [hw, ← Real.rpow_add (by positivity)]; norm_num
    have hw0 : 0 ≤ w := by positivity
    obtain ⟨k, hk⟩ : ∃ k, js = k + 1 := ⟨js - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    -- `(d/n)(τ/2)^k d ss/K₁ = δ (n/d)/(τ 2^k K₁) ≥ (n/d)/cf`
    have e : (d : ℝ) / n * ((τ / 2) ^ k * (d * ss / K₁)) = δ * ((n : ℝ) / d) / (τ * 2 ^ k * K₁) := by
      have := hZ
      rw [hk, pow_succ] at this
      have hss' : ss = δ / κ * n / (τ ^ k * τ * d) := by rw [← this]; field_simp
      rw [div_pow, hss', hκ]; field_simp
    rw [e]
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ (I - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : δ * ((n : ℝ) / d) / (2 ^ (I - 1) * K₁) ≤ δ * ((n : ℝ) / d) / (τ * 2 ^ k * K₁) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h3 : τ * 2 ^ k ≤ 1 * 2 ^ (I - 1) := mul_le_mul (by linarith) h2k (by positivity)
        (by norm_num)
      rw [one_mul] at h3
      exact mul_le_mul_of_nonneg_right h3 (by linarith)
    refine le_trans ?_ h1
    have hcf0' : 0 < cf := by rw [hcf]; positivity
    have e2 : δ * ((n : ℝ) / d) / (2 ^ (I - 1) * K₁) = w * w / cf := by
      rw [hw2', hcf]; field_simp
    rw [e2, le_div_iff₀ hcf0']
    exact mul_le_mul_of_nonneg_left hwf hw0
  -- apply the core
  have hZ' : τ ^ js * d * sc N / n = δ / κ := by rw [hscN]; exact hZ
  have hsc' : ∀ r, 36 * u ≤ sc r ∧ sc r ≤ 36 * n / d := hsc
  have hrel' : ∀ r, sc (r + 1) = f * ((d : ℝ) ^ 2 / n) * sc r * τ ^ i r := by
    intro r; rw [hrel r, hκ]
  obtain ⟨D, hDsupp, hDincl, hDincl2⟩ := recursion_core h hP hn hd hdn F (ρ := ρ) hI1 hτ
    (by linarith) hH hHE hF1 hF1' hFvis hF2 (M := 36) (u := u) (f := f) (f₀ := f₀) (hmax := hmax)
    (N := N) (j := js) (by norm_num) hu hf₀0 hff₀ hmaxf sc i (by omega) hsc0 hsc' hi hrel' hok hjsI
    hfk2 hZ'
  /- ### Converting the constants -/
  have hlg1 : (1 : ℝ) ≤ Nat.log 2 n + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    linarith
  have hNlog : (N : ℝ) ≤ 17 * (Nat.log 2 n + 1) := by
    have h1 : Real.log (1 / τ) ≤ Real.log n := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hτ]
      have h2 : (1 : ℝ) ≤ τ * n / d := hu' ▸ hu
      have h3 : τ * n / d ≤ τ * n := div_le_self (by positivity) (by exact_mod_cast hd)
      linarith
    have h2 := log_le_lg n hn
    push_cast at hNub
    have : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    linarith
  have hδκ : δ / κ * n = δ * ((n : ℝ) / d) ^ 2 := by rw [hκ]; field_simp
  have hδκ0 : 0 ≤ δ * ((n : ℝ) / d) ^ 2 := by positivity
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩ := hCge
  refine ⟨D, hDsupp.mono fun st hst => ?_, fun x => ?_, fun x y hxy => ?_⟩
  · obtain ⟨hvis, hcard, hlo, hhi, hnu⟩ := hst
    refine ⟨hvis, ?_, ?_, ?_, ?_⟩
    · have h1 : (#st.2 : ℝ) ≤ N * (I * b + hmax) + I * b := by exact_mod_cast hcard
      have h2 : (N : ℝ) * (I * b + hmax) ≤ 17 * (Nat.log 2 n + 1) * (I * b + hmax) :=
        mul_le_mul_of_nonneg_right hNlog (by positivity)
      have h3 : (I * b : ℝ) ≤ I * b * (Nat.log 2 n + 1) := le_mul_of_one_le_right (by positivity) hlg1
      have e : (17 * ((I : ℝ) * b + hmax) + I * b) * (Nat.log 2 n + 1) =
          17 * (Nat.log 2 n + 1) * (I * b + hmax) + I * b * (Nat.log 2 n + 1) := by ring
      rw [hK, e]; linarith
    · rw [← hK₁, hδκ] at hlo
      refine le_trans ?_ hlo
      have e : δ / C * ((n : ℝ) / d) ^ 2 = δ * ((n : ℝ) / d) ^ 2 / C := by ring
      rw [e]
      exact div_le_div_of_nonneg_left hδκ0 (by positivity) hC2
    · rw [mul_assoc, hδκ] at hhi
      refine hhi.trans ?_
      have := mul_le_mul_of_nonneg_right hC3 hδκ0
      linarith
    · rw [← hK₁, ← hK'] at hnu
      have h1 : R ^ 2 * nu G st.1 ≤ K' * X := by
        rw [hX]
        calc R ^ 2 * nu G st.1 ≤ R ^ 2 * ((400 * I * E) ^ I * (K' * ((d : ℝ) / n + 1 / (m * u)))) :=
              mul_le_mul_of_nonneg_left hnu (sq_nonneg R)
          _ = K' * (R ^ 2 * (400 * I * E) ^ I * ((d : ℝ) / n + 1 / (m * u))) := by ring
      have h2 : K' * X ≤ C * (n : ℝ) ^ (-ρ) :=
        mul_le_mul hC4 hXn hX0 (by linarith)
      linarith
  · have h1 := hDincl x
    rw [← hκ]
    have e : (2 * H) ^ I * (8 * (2 * hmax * (2 * H) ^ I / f₀) ^ 12) * (δ / κ) =
        (8 * 2 ^ I) * (ch * H ^ I) ^ 12 * H ^ I * (δ / κ) := by
      rw [hch, mul_pow]; field_simp
    rw [e] at h1
    refine h1.trans ?_
    have hHI : 0 ≤ H ^ I := by positivity
    have hZ0 : 0 ≤ δ / κ := by positivity
    have h2 : (ch * H ^ I) ^ 12 ≤ (C * H ^ I) ^ 12 :=
      pow_le_pow_left₀ (mul_nonneg hch0 hHI) (mul_le_mul_of_nonneg_right hC6 hHI) 12
    have h3 : 0 ≤ (ch * H ^ I) ^ 12 := by positivity
    have key : 8 * 2 ^ I * (ch * H ^ I) ^ 12 * H ^ I * (δ / κ) ≤
        C * (C * H ^ I) ^ 12 * H ^ I * (δ / κ) := by gcongr
    exact key
  · have h1 := hDincl2 x y hxy
    have e : (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2) + (3 + 4 * C₀ ^ 2))) *
        (2 * E) ^ (2 * I - 1) * (8 * (2 * hmax * (2 * H) ^ I / f₀) ^ 12) * (1 + R / u) *
          (δ / κ) ^ 2 = (8 * 2 ^ (2 * I - 1) * Cfin) * (ch * H ^ I) ^ 12 * E ^ (2 * I - 1) *
            (1 + R / u) * (δ / κ) ^ 2 := by
      rw [hch, hCfin, mul_pow, mul_pow]; field_simp
    rw [e] at h1
    refine h1.trans ?_
    have hHI : 0 ≤ H ^ I := by positivity
    have h2 : (ch * H ^ I) ^ 12 ≤ (C * H ^ I) ^ 12 :=
      pow_le_pow_left₀ (mul_nonneg hch0 hHI) (mul_le_mul_of_nonneg_right hC6 hHI) 12
    have h3 : 8 * 2 ^ (2 * I - 1) * Cfin ≤ C := by
      refine le_trans ?_ hC7
      have h4 : (2 : ℝ) ^ (2 * I - 1) ≤ 2 ^ (2 * I) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 8))
        hCfin0
      linarith
    have hRu : 0 ≤ R / u := div_nonneg (by linarith) hu0.le
    have hu1 : 0 ≤ 1 + R / u := by linarith
    have hE0 : 0 ≤ E ^ (2 * I - 1) := by positivity
    rw [← hu', ← hκ]
    have key : 8 * 2 ^ (2 * I - 1) * Cfin * (ch * H ^ I) ^ 12 * E ^ (2 * I - 1) * (1 + R / u) *
        (δ / κ) ^ 2 ≤ C * (C * H ^ I) ^ 12 * E ^ (2 * I - 1) * (1 + R / u) * (δ / κ) ^ 2 := by
      gcongr
    exact key

end WLUpper
