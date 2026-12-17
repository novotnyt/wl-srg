/-
# The set `V` for the small and large samples: the chain

Moves `β + φ - iℓ` (`φ ∈ [0,1]`, `i ≤ I`) in logarithmic scale. `approach` brings a start above
the window `[a, a + ℓ]` into the window by moves that stay in `[a, x₀]`; then the schedule of
Lemma 8.6 (`schedule`) reaches the target inside the window. Both are stated for an abstract
reachability predicate.
-/
import SRGLogUpperBound.Sparse.SLStep

open Finset

namespace WLUpper

/-- **Approach from above** (first part of Lemma 8.6): from `x > a + ℓ` the moves with `φ = 0`
reach the window `[a, a + ℓ]` in at most `⌈x - a - ℓ⌉ + 1` moves, staying in `[a, x]`. -/
theorem approach {β ℓ a : ℝ} {I : ℕ} (hβ : 0 < β) (hℓ : 0 < ℓ) (hI : β + 1 < I * ℓ)
    (Reach : ℝ → ℕ → Prop)
    (hmove : ∀ x k (i : ℕ), Reach x k → i ≤ I → a ≤ x + β - i * ℓ → x + β - i * ℓ ≤ x →
      Reach (x + β - i * ℓ) (k + 1)) :
    ∀ (N : ℕ) x k, a + ℓ < x → x - (a + ℓ) ≤ N → Reach x k →
      ∃ x' k', a ≤ x' ∧ x' ≤ a + ℓ ∧ x' ≤ x ∧ Reach x' k' ∧ k' ≤ k + N + 1 := by
  intro N
  induction N with
  | zero =>
    intro x k hx hN _
    push_cast at hN; linarith
  | succ N ih =>
    intro x k hx hN hR
    by_cases hbig : a + ℓ < x + β - I * ℓ
    · -- stay above the window
      have hdec : x + β - I * ℓ ≤ x - 1 := by linarith
      have hR' := hmove x k I hR le_rfl (by linarith) (by linarith)
      obtain ⟨x', k', h1, h2, h3, h4, h5⟩ := ih _ _ hbig (by push_cast at hN ⊢; linarith) hR'
      exact ⟨x', k', h1, h2, by linarith, h4, by omega⟩
    · -- land in the window
      push Not at hbig
      have hex : ∃ i : ℕ, x + β - i * ℓ ≤ a + ℓ := ⟨I, hbig⟩
      classical
      set i := Nat.find hex with hi
      have hi1 : x + β - i * ℓ ≤ a + ℓ := Nat.find_spec hex
      have hiI : i ≤ I := Nat.find_min' hex hbig
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0] at hi1; push_cast at hi1; linarith
        · exact h0
      have hprev : a + ℓ < x + β - (i - 1 : ℕ) * ℓ := by
        have := Nat.find_min hex (show i - 1 < i by omega)
        push Not at this; exact this
      have hcast : ((i - 1 : ℕ) : ℝ) = i - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast] at hprev
      have hlo : a ≤ x + β - i * ℓ := by nlinarith
      refine ⟨x + β - i * ℓ, k + 1, hlo, hi1, by linarith,
        hmove x k i hR hiI hlo (by linarith), by omega⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `∏_{l<4} τ_l = τ_Lⁱ τ_H^{4-i}` for `i` small factors first. -/
theorem prod_four {τL τH : ℝ} {i : ℕ} (hi : i ≤ 4) :
    ∏ l ∈ range 4, (if l < i then τL else τH) = τL ^ i * τH ^ (4 - i) := by
  rw [prod_ite, prod_const, prod_const]
  have h1 : (range 4).filter (fun l => l < i) = range i := by
    ext l; simp only [mem_filter, mem_range]; omega
  have h2 : #((range 4).filter (fun l => ¬ l < i)) = 4 - i := by
    have := card_filter_add_card_filter_not (s := range 4) (fun l => l < i)
    rw [h1, card_range, card_range] at this
    omega
  rw [h1, card_range, h2]

theorem kAdj_mono {c P Q f f' a₀ a₀' : ℝ} (hc : 0 < c) (_hP : 0 ≤ P) (hQ : 0 ≤ Q) (hf0 : 0 ≤ f)
    (hf : f ≤ f') (ha : a₀' ≤ a₀) (ha' : 0 < a₀') :
    kAdj c P Q f a₀ ≤ kAdj c P Q f' a₀' := by
  have hk0 : 0 < cseq c 3 := cseq_pos hc 3
  have hk' : 0 < keepC (cseq c 3 / 2) := keepC_pos (by linarith)
  have hceil : ⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀)⌉₊ ≤
      ⌈4 * f' / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀')⌉₊ := by
    refine Nat.ceil_mono ?_
    calc 4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀) ≤
          4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀') := by gcongr
      _ ≤ 4 * f' / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀') := by gcongr
  unfold kAdj
  have : (⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀)⌉₊ : ℝ) ≤
      ⌈4 * f' / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀')⌉₊ := by exact_mod_cast hceil
  gcongr

section Chain

variable [Nonempty V]

/-- The factors of a step with `i` small factors first. -/
noncomputable def slDs (DL DH : FDist (St V)) (i : ℕ) (l : ℕ) : FDist (St V) :=
  if l < i then DL else DH

/-- The levels of a step with `i` small factors first. -/
noncomputable def slUs (uL uH : ℝ) (i : ℕ) (l : ℕ) : ℝ := if l < i then uL else uH

set_option maxHeartbeats 4000000 in
/-- **The core of a move** of the small/large chain, from `S₀` with
`a₀s₀ ≥ dv_lo/K₀`, `a₀ ≥ 1/K₀`, `ν(S₀) ≤ ν₀ ≤ K'(d/n + 1/(mv_lo))`,
`η₀ ≤ 4K₀/(c₁²m²(dv_lo/n))` and `ν₀t ≤ K'(1 + f₁dτ_H⁴/m)`. -/
theorem slMoveCore (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (DL DH : FDist (St V)) {uL uH : ℝ} {Ω : Finset V} {c P Q vlo : ℝ} {b : ℕ}
    (hFL : FactorOK G n d DL uL Ω c P Q b) (hFH : FactorOK G n d DH uH Ω c P Q b)
    (hc : 0 < c) (hc1 : c ≤ 1) (hP1 : 1 ≤ P) (hQk : cseq c 3 ≤ Q)
    (hτH1 : d * uH / n ≤ 1) (hLH : d * uL / n ≤ d * uH / n) (hvlo : 0 < vlo)
    (W1 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * uL / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * vlo)))) + 2 * (R * ((Q / cseq c 3) ^ 2 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo)))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    {f₀ : ℝ} (hf₀ : 324 ≤ f₀)
    (W2 : 4 * (Real.exp 1 * f₀) * (d * uH / n) ≤ cseq c 3 ^ 4 * (1 / (20 + 2 * C₀)))
    (W3 : P ^ 2 * (1 / ((d : ℝ) / n * (cseq c 3 ^ 3 * (d * uL / n) ^ 3 *
      (1 / (20 + 2 * C₀) * (d * vlo))) / 2) + 2 * (4 * (R * ((Q / cseq c 3) ^ 3 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo))))))) ≤ ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    {ηm : ℝ} (W4 : 2 * P * (2 * ((2 * P / cseq c 3 ^ 2) ^ 3 * ηm)) / keepC (cseq c 3 / 2) ^ 2 ≤
        1 / 2)
    (W5 : kAdj c P Q (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) * (Q / cseq c 3) ^ 3 *
      (nuK C₀ * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) ≤ 9 * m)
    {i : ℕ} (hi : i ≤ 4) {f s₀ t : ℝ} (hf : f₀ ≤ f) (hf' : f ≤ Real.exp 1 * f₀)
    (ht : t = f * s₀ * ((d * uL / n) ^ i * (d * uH / n) ^ (4 - i))) (S₀ A₀ : Finset V) {B : Finset V} {a₀ ν₀ η₀ c' : ℝ}
    (ha₀ : 1 / (20 + 2 * C₀) ≤ a₀) (hs₀ : 0 < s₀) (hη₀ : 0 < η₀)
    (hS₀lo : a₀ * s₀ ≤ #S₀) (hS₀hi : (#S₀ : ℝ) ≤ 4 * s₀) (hcc' : c ≤ c')
    (hS₀Ω : c' * #S₀ ≤ #(S₀ ∩ Ω)) (hS₀B : (#(S₀ ∩ B) : ℝ) ≤ η₀ * #S₀)
    (hS₀ν : nu G S₀ ≤ ν₀) (hA₀ : Vis G A₀ S₀)
    (has : 1 / (20 + 2 * C₀) * (d * vlo) ≤ a₀ * s₀)
    (hν₀ : ν₀ ≤ nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo)))
    (hη₀' : η₀ ≤ ηm)
    (hνt : ν₀ * t ≤ nuK C₀ * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) :
    ∃ W' A : Finset V, GoodV G m B t W' ∧ Vis G A W' ∧
      #A ≤ #A₀ + (3 * b + ⌈4 * (Real.exp 1 * f₀) /
        (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  set K₀ : ℝ := 20 + 2 * C₀ with hK₀
  have hK₀0 : 0 < K₀ := by rw [hK₀]; linarith
  have huL := hFL.u_pos
  have huH := hFH.u_pos
  set τL : ℝ := d * uL / n with hτL
  set τH : ℝ := d * uH / n with hτH
  have hτL0 : 0 < τL := by positivity
  have hτH0 : 0 < τH := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le hk0 hQk
  have hν0 : 0 ≤ ν₀ := le_trans (nu_nonneg _) hS₀ν
  -- the factors
  set Ds := slDs DL DH i with hDs
  set us := slUs uL uH i with hus
  have hF : ∀ l, FactorOK G n d (Ds l) (us l) Ω c P Q b := fun l => by
    simp only [hDs, hus, slDs, slUs]; split_ifs
    · exact hFL
    · exact hFH
  have hτl : ∀ l, d * us l / n = if l < i then τL else τH := fun l => by
    simp only [hus, slUs]; split_ifs <;> rfl
  have hτlo : ∀ l, τL ≤ d * us l / n := fun l => by rw [hτl]; split_ifs <;> linarith
  have hτ1 : ∀ l, d * us l / n ≤ 1 := fun l => by rw [hτl]; split_ifs <;> linarith
  have hprod : ∏ l ∈ range 4, (d * us l / n) = τL ^ i * τH ^ (4 - i) := by
    simp_rw [hτl]; exact prod_four hi
  have hus3 : d * us 3 / n ≤ τH := by rw [hτl]; split_ifs <;> linarith
  have hus30 : 0 ≤ d * us 3 / n := by rw [hτl]; split_ifs <;> positivity
  have hvm : 0 ≤ 1 / (m * vlo) := div_nonneg zero_le_one (mul_nonneg hm0.le hvlo.le)
  have hKν : 0 ≤ nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo)) := by
    unfold nuK; positivity
  have hf0 : 0 < f := by linarith
  -- the worst-case quantities
  set X : ℝ := (d : ℝ) / n * ((k * τL) ^ 2 * (1 / K₀ * (d * vlo))) with hX
  set Y : ℝ := R * ((Q / k) ^ 2 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo)))) with hY
  set X' : ℝ := (d : ℝ) / n * (k ^ 3 * τL ^ 3 * (1 / K₀ * (d * vlo))) / 2 with hX'
  set Y' : ℝ := 4 * (R * ((Q / k) ^ 3 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * vlo))))) with hY'
  have hX0 : 0 < X := by
    rw [hX]
    exact mul_pos (by positivity) (mul_pos (pow_pos (mul_pos hk0 hτL0) 2)
      (mul_pos (by positivity) (mul_pos hdR hvlo)))
  have hX'0 : 0 < X' := by
    rw [hX']
    exact div_pos (mul_pos (by positivity) (mul_pos (mul_pos (pow_pos hk0 3) (pow_pos hτL0 3))
      (mul_pos (by positivity) (mul_pos hdR hvlo)))) (by norm_num)
  have hY0 : 0 ≤ Y := mul_nonneg hR (mul_nonneg (by positivity) hKν)
  have hY'0 : 0 ≤ Y' := by
    rw [hY']
    exact mul_nonneg (by norm_num) (mul_nonneg hR (mul_nonneg (pow_nonneg (by positivity) 3) hKν))
  have hkA : kAdj c P Q f a₀ ≤ kAdj c P Q (Real.exp 1 * f₀) (1 / K₀) :=
    kAdj_mono hc (by linarith) hQ0.le hf0.le hf' ha₀ (by positivity)
  obtain ⟨W', A, hW', hV', hA⟩ := adjVStep h hP hn hd Ds us hF hc hc1 (by linarith) hQk S₀ A₀
    (s₀ := s₀) (a₀ := a₀) (ν₀ := ν₀) (η₀ := η₀) (f := f) (t := t) (τlo := τL) (X := X) (Y := Y)
    (X' := X') (Y' := Y') (lt_of_lt_of_le (by positivity) ha₀) hs₀ hη₀ hS₀lo hS₀hi
    (le_trans (mul_le_mul_of_nonneg_right hcc' (Nat.cast_nonneg _)) hS₀Ω) hS₀B hS₀ν hA₀ hτL0
    hτlo hτ1 (by rw [hprod]; exact ht) (by linarith) hX0
    (by
      rw [hX]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left has (sq_nonneg _))
        (by positivity))
    hY0
    (by
      rw [hY]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν₀ (sq_nonneg _)) hR)
    W1
    (by
      calc 4 * f * (d * us 3 / n) ≤ 4 * (Real.exp 1 * f₀) * τH :=
            mul_le_mul (by linarith) hus3 hus30 (by positivity)
        _ ≤ k ^ 4 * (1 / K₀) := W2
        _ ≤ k ^ 4 * a₀ := mul_le_mul_of_nonneg_left ha₀ (by positivity))
    hX'0
    (by
      rw [hX']
      have : (d : ℝ) / n * (k ^ 3 * τL ^ 3 * (1 / K₀ * (d * vlo))) ≤
          (d : ℝ) / n * (k ^ 3 * τL ^ 3 * (a₀ * s₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left has (by positivity)) (by positivity)
      linarith)
    hY'0
    (by
      rw [hY']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hν₀ (pow_nonneg (by positivity) 3)) hR) (by norm_num))
    W3
    (by
      refine le_trans ?_ W4
      have hk' : 0 < keepC (k / 2) := keepC_pos (by linarith)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left hη₀' (by positivity))
    (by
      calc kAdj c P Q f a₀ * (Q / k) ^ 3 * ν₀ * t = kAdj c P Q f a₀ * (Q / k) ^ 3 * (ν₀ * t) := by
            ring
        _ ≤ kAdj c P Q (Real.exp 1 * f₀) (1 / K₀) * (Q / k) ^ 3 *
              (nuK C₀ * (1 + Real.exp 1 * f₀ * (d * τH ^ 4) / m)) := by
            have h3 : 0 ≤ kAdj c P Q f a₀ := by
              unfold kAdj
              have := keepC_pos (show 0 < cseq c 3 / 2 by linarith)
              positivity
            have h4 : 0 ≤ ν₀ * t := by
              have : 0 ≤ t := by rw [ht]; positivity
              positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right hkA (by positivity)) hνt h4
              (mul_nonneg (le_trans h3 hkA) (by positivity))
        _ ≤ 9 * m := W5)
  refine ⟨W', A, hW', hV', hA.trans ?_⟩
  have : ⌈4 * f / (keepC (k / 2) * k ^ 3 * a₀)⌉₊ ≤
      ⌈4 * (Real.exp 1 * f₀) / (keepC (k / 2) * k ^ 3 * (1 / K₀))⌉₊ := by
    refine Nat.ceil_mono ?_
    have hk' : 0 < keepC (k / 2) := keepC_pos (by linarith)
    calc 4 * f / (keepC (k / 2) * k ^ 3 * a₀) ≤ 4 * f / (keepC (k / 2) * k ^ 3 * (1 / K₀)) := by
          gcongr
      _ ≤ _ := by gcongr
  rw [← add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right b this) _

set_option maxHeartbeats 8000000 in
/-- **The chain** of the small/large construction: a good set at the target scale `v*`, with
at most `log(n/(dv*)) + log(τ_H/τ_L) + 3` steps. -/
theorem slChain (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (DL DH : FDist (St V)) {uL uH : ℝ} {Ω : Finset V} {c c₁ P Q vs : ℝ} {b : ℕ}
    (hFL : FactorOK G n d DL uL Ω c P Q b) (hFH : FactorOK G n d DH uH Ω c P Q b)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcA : c ≤ finA c₁ C₀) (hcc : c ≤ c₁) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hP1 : 1 ≤ P) (hQk : cseq c 3 ≤ Q)
    (hτH1 : d * uH / n ≤ 1) (hLH : d * uL / n < d * uH / n) (hvs : 0 < vs) (hvsn : vs < n / d)
    {B : Finset V} {Bsz : ℝ} (hBΩ : badSet G n d Ω ⊆ B) (hBsz : (#B : ℝ) ≤ Bsz) (hBsz0 : 0 < Bsz)
    {vl : ℝ} (hvl0 : 0 < vl) (hvl : vl ≤ vs * ((d * uL / n) / (d * uH / n)))
    {f₀ : ℝ} (hf₀ : 324 ≤ f₀)
    (hβ : 1 < f₀ * d * (d * uH / n) ^ 4) (hI : Real.exp 1 * f₀ * d * (d * uL / n) ^ 4 < 1)
    (W1 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * uL / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * vl)))) +
        2 * (R * ((Q / cseq c 3) ^ 2 * (nuK C₀ * ((d : ℝ) / n +
          1 / (m * vl)))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (W2 : 4 * (Real.exp 1 * f₀) * (d * uH / n) ≤ cseq c 3 ^ 4 * (1 / (20 + 2 * C₀)))
    (W3 : P ^ 2 * (1 / ((d : ℝ) / n * (cseq c 3 ^ 3 * (d * uL / n) ^ 3 *
      (1 / (20 + 2 * C₀) * (d * vl))) / 2) +
        2 * (4 * (R * ((Q / cseq c 3) ^ 3 * (nuK C₀ * ((d : ℝ) / n +
          1 / (m * vl))))))) ≤ ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    (W4 : 2 * P * (2 * ((2 * P / cseq c 3 ^ 2) ^ 3 *
      (Bsz * (20 + 2 * C₀) / (d * vl)))) /
        keepC (cseq c 3 / 2) ^ 2 ≤ 1 / 2)
    (W5 : kAdj c P Q (Real.exp 1 * f₀) (1 / (20 + 2 * C₀)) * (Q / cseq c 3) ^ 3 *
      (nuK C₀ * (1 + Real.exp 1 * f₀ * (d * (d * uH / n) ^ 4) / m)) ≤ 9 * m) :
    ∃ W A : Finset V, GoodV G m B vs W ∧ Vis G A W ∧
      (#A : ℝ) ≤ (Real.log (n / (d * vs)) + Real.log ((d * uH / n) / (d * uL / n)) + 3) *
        (3 * b + ⌈4 * (Real.exp 1 * f₀) /
          (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have huL := hFL.u_pos
  have huH := hFH.u_pos
  set τL : ℝ := d * uL / n with hτL
  set τH : ℝ := d * uH / n with hτH
  have hτL0 : 0 < τL := by rw [hτL]; positivity
  have hτH0 : 0 < τH := by rw [hτH]; positivity
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ, Bs = 3 * b + ⌈4 * (Real.exp 1 * f₀) /
      (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b := ⟨_, rfl⟩
  have hBsR : ((Bs : ℕ) : ℝ) = 3 * b + ⌈4 * (Real.exp 1 * f₀) /
      (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ * b := by
    rw [hBs]; push_cast; ring
  rw [← hBsR]
  set vlo : ℝ := vs * (τL / τH) with hvlo
  have hvlo0 : 0 < vlo := by positivity
  have hvlovs : vlo ≤ vs := by
    rw [hvlo]
    have : τL / τH ≤ 1 := by rw [div_le_one hτH0]; linarith
    nlinarith
  -- logarithmic scales
  set x₀ : ℝ := Real.log (n / d) with hx₀
  set a : ℝ := Real.log vlo with ha
  set ℓs : ℝ := Real.log (τH / τL) with hℓs
  set β : ℝ := Real.log (f₀ * d * τH ^ 4) with hβdef
  have hℓ0 : 0 < ℓs := Real.log_pos (by rw [one_lt_div hτL0]; exact hLH)
  have hβ0 : 0 < β := Real.log_pos hβ
  have hay : a + ℓs = Real.log vs := by
    rw [ha, hℓs, hvlo, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hyx : Real.log vs < x₀ := Real.log_lt_log hvs hvsn
  have hβI : β + 1 < (4 : ℕ) * ℓs := by
    rw [hβdef, hℓs]
    have h1 : Real.log (f₀ * d * τH ^ 4) + 1 = Real.log (Real.exp 1 * (f₀ * d * τH ^ 4)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
    have h2 : ((4 : ℕ) : ℝ) * Real.log (τH / τL) = Real.log ((τH / τL) ^ 4) := by
      rw [Real.log_pow]
    rw [h1, h2]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_pow τH τL 4, lt_div_iff₀ (pow_pos hτL0 4)]
    calc Real.exp 1 * (f₀ * d * τH ^ 4) * τL ^ 4 = (Real.exp 1 * f₀ * d * τL ^ 4) * τH ^ 4 := by
          ring
      _ < 1 * τH ^ 4 := by gcongr
      _ = τH ^ 4 := one_mul _
  -- reachability
  let Reach : ℝ → ℕ → Prop := fun x k => a ≤ x ∧ x ≤ x₀ ∧ ((x = x₀ ∧ k = 0) ∨
    ∃ W A : Finset V, GoodV G m B (Real.exp x) W ∧ Vis G A W ∧ #A ≤ k * Bs)
  have hexp_x₀ : Real.exp x₀ = n / d := Real.exp_log (by positivity)
  have hmove : ∀ x k (i : ℕ) (φ : ℝ), Reach x k → i ≤ 4 → 0 ≤ φ → φ ≤ 1 →
      a ≤ x + β + φ - i * ℓs → x + β + φ - i * ℓs ≤ x₀ → Reach (x + β + φ - i * ℓs) (k + 1) := by
    intro x k i φ ⟨hax, hxx, hR⟩ hi hφ0 hφ1 ha' hx'
    refine ⟨ha', hx', Or.inr ?_⟩
    set t := Real.exp (x + β + φ - i * ℓs) with ht
    have hvx : vl ≤ Real.exp x := by
      calc vl ≤ vlo := hvl
        _ = Real.exp a := (Real.exp_log hvlo0).symm
        _ ≤ Real.exp x := Real.exp_le_exp.2 hax
    have hxn : Real.exp x ≤ n / d := by rw [← hexp_x₀]; exact Real.exp_le_exp.2 hxx
    have htn : t ≤ n / d := by rw [← hexp_x₀]; exact Real.exp_le_exp.2 hx'
    have hdx : d * Real.exp x / n ≤ 1 := by
      rw [div_le_one hnR]; rw [le_div_iff₀ hdR] at hxn; linarith
    have hdvlo : d * vl / n ≤ 1 := le_trans (by gcongr) hdx
    have htf : t = (f₀ * Real.exp φ) * (d * Real.exp x) * (τL ^ i * τH ^ (4 - i)) := by
      rw [ht, Real.exp_sub, Real.exp_add, Real.exp_add, hβdef, Real.exp_log (by positivity)]
      have e1 : Real.exp ((i : ℝ) * ℓs) = τH ^ i / τL ^ i := by
        rw [Real.exp_nat_mul, hℓs, Real.exp_log (div_pos hτH0 hτL0), div_pow τH τL i]
      rw [e1]
      have e2 : τH ^ 4 = τH ^ i * τH ^ (4 - i) := by rw [← pow_add]; congr 1; omega
      rw [e2]
      field_simp
    have hf1 : f₀ ≤ f₀ * Real.exp φ :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp hφ0)
    have hf2 : f₀ * Real.exp φ ≤ Real.exp 1 * f₀ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hφ1) (by linarith)
    have hνt_bound : ∀ s₀ ν₀ : ℝ, 0 ≤ ν₀ → ν₀ * t ≤
        nuK C₀ * ((d : ℝ) / n * t + t / (m * Real.exp x)) →
        ν₀ * t ≤ nuK C₀ * (1 + Real.exp 1 * f₀ * (d * τH ^ 4) / m) := by
      intro s₀ ν₀ _ h1
      refine h1.trans ?_
      have hK' : 0 ≤ nuK C₀ := by unfold nuK; positivity
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK'
      · rw [div_mul_eq_mul_div, div_le_one hnR]; rw [le_div_iff₀ hdR] at htn; linarith
      · rw [htf, div_le_div_iff₀ (by positivity) hm0]
        have hp : τL ^ i * τH ^ (4 - i) ≤ τH ^ 4 := by
          calc τL ^ i * τH ^ (4 - i) ≤ τH ^ i * τH ^ (4 - i) := by gcongr
            _ = τH ^ 4 := by rw [← pow_add]; congr 1; omega
        have hex : 0 < Real.exp x := Real.exp_pos x
        calc f₀ * Real.exp φ * (d * Real.exp x) * (τL ^ i * τH ^ (4 - i)) * m =
              (f₀ * Real.exp φ) * (τL ^ i * τH ^ (4 - i)) * d * (m * Real.exp x) := by ring
          _ ≤ (Real.exp 1 * f₀) * τH ^ 4 * d * (m * Real.exp x) := by gcongr
          _ = Real.exp 1 * f₀ * (d * τH ^ 4) * (m * Real.exp x) := by ring
    rcases hR with ⟨rfl, rfl⟩ | ⟨W, A, hW, hV, hA⟩
    · -- from `V(G)`
      obtain ⟨g1, g2, g3, g4⟩ := univStart (G := G) h hP hn hd hc₁ hΩ
      have hs₀ : d * Real.exp x₀ = n := by rw [hexp_x₀]; field_simp
      obtain ⟨W', A', hW', hV', hA'⟩ := slMoveCore h hP hn hd DL DH hFL hFH hc hc1 hP1 hQk
        hτH1 hLH.le hvl0 W1 hf₀ W2 W3 W4 W5 hi hf1 hf2 (s₀ := n) (t := t)
        (by rw [htf, hs₀]) univ ∅ (B := B) (a₀ := 1) (ν₀ := (d : ℝ) / n)
        (η₀ := Bsz / n) (c' := c₁)
        (by rw [div_le_one (by linarith)]; linarith) hnR (by positivity)
        (by rw [g1]; ring_nf; rfl) (by rw [g1]; linarith) hcc g2
        (by rw [univ_inter, g1]; field_simp; exact hBsz) (le_of_eq g4) vis_univ
        (by
          rw [one_mul]
          calc 1 / (20 + 2 * C₀) * (d * vl) ≤ 1 * (d * vl) := by
                gcongr; rw [div_le_one (by linarith)]; linarith
            _ ≤ n := by rw [div_le_one hnR] at hdvlo; linarith)
        (by
          have : 0 ≤ 1 / (m * vl) := div_nonneg zero_le_one (by positivity)
          have hK' : 1 ≤ nuK C₀ := by
            unfold nuK
            have : (1 : ℝ) ≤ (20 + 2 * C₀) ^ 2 := by nlinarith
            have : (1 : ℝ) ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
            nlinarith
          have : (0 : ℝ) ≤ d / n := by positivity
          nlinarith)
        (by
          rw [div_le_div_iff₀ hnR (by positivity)]
          have : d * vl ≤ n := by rw [div_le_one hnR] at hdvlo; linarith
          have hK : (1 : ℝ) ≤ 20 + 2 * C₀ := by linarith
          have : d * vl * 1 ≤ n * (20 + 2 * C₀) := by nlinarith
          nlinarith)
        (hνt_bound n _ (by positivity) (by
          have hK' : 1 ≤ nuK C₀ := by
            unfold nuK
            have : (1 : ℝ) ≤ (20 + 2 * C₀) ^ 2 := by nlinarith
            have : (1 : ℝ) ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
            nlinarith
          have h0 : 0 ≤ (d : ℝ) / n * t := by positivity
          have h1 : 0 ≤ t / (m * Real.exp x₀) := by positivity
          nlinarith))
      refine ⟨W', A', hW', hV', ?_⟩
      rw [hBs]
      simpa only [card_empty, zero_add, one_mul] using hA'
    · -- from `N(W)`
      set v := Real.exp x with hv
      have hv0 : 0 < v := Real.exp_pos x
      obtain ⟨hv1, hv2, he, hB⟩ := hW
      have hB' : (#(W ∩ badSet G n d Ω) : ℝ) ≤ #W / 2 := by
        refine le_trans ?_ hB
        exact_mod_cast card_le_card (inter_subset_inter_left hBΩ)
      obtain ⟨g1, g2, g3, -, g5⟩ := nbhdStart h hP hn hd hc₁ hc₁1 hΩ W hv0 hv1 hv2 he hdx hB'
      have hdv0 : 0 < d * v / n := by positivity
      obtain ⟨W', A', hW', hV', hA'⟩ := slMoveCore h hP hn hd DL DH hFL hFH hc hc1 hP1 hQk
        hτH1 hLH.le hvl0 W1 hf₀ W2 W3 W4 W5 hi hf1 hf2 (s₀ := d * v) (t := t)
        (by rw [htf]) (nbhdSet G W) A (B := B) (a₀ := 1 / (20 + 2 * C₀))
        (ν₀ := nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))
        (η₀ := Bsz * (20 + 2 * C₀) / (d * v)) (c' := finA c₁ C₀)
        le_rfl (by positivity) (by positivity) g1 g2 hcA g3
        (by
          have h1 : (#(nbhdSet G W ∩ B) : ℝ) ≤ Bsz :=
            le_trans (by exact_mod_cast card_le_card inter_subset_right) hBsz
          refine h1.trans ?_
          have hK : (0 : ℝ) < 20 + 2 * C₀ := by linarith
          calc Bsz = Bsz * (20 + 2 * C₀) / (d * v) * (1 / (20 + 2 * C₀) * (d * v)) := by
                field_simp
            _ ≤ Bsz * (20 + 2 * C₀) / (d * v) * #(nbhdSet G W) := by gcongr)
        (by unfold nuK; exact g5)
        hV.nbhdSet
        (by gcongr)
        (by
          have hK' : 0 ≤ nuK C₀ := by unfold nuK; positivity
          gcongr)
        (by gcongr)
        (hνt_bound (d * v) _ (by unfold nuK; positivity) (le_of_eq (by field_simp)))
      refine ⟨W', A', hW', hV', ?_⟩
      calc #A' ≤ #A + Bs := by rw [hBs]; exact hA'
        _ ≤ k * Bs + Bs := by omega
        _ = (k + 1) * Bs := by ring
  -- the approach
  have hax₀ : a ≤ x₀ := by
    rw [ha, hx₀]; exact Real.log_le_log hvlo0 (by linarith)
  have hR₀ : Reach x₀ 0 := ⟨hax₀, le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨x₁, k₁, hx₁a, hx₁ℓ, hx₁0, hR₁, hk₁⟩ := approach hβ0 hℓ0 hβI Reach
    (fun x k i hR hi h1 h2 => by
      have := hmove x k i 0 hR hi le_rfl zero_le_one (by linarith) (by linarith [hR.2.1])
      simpa using this)
    ⌈x₀ - (a + ℓs)⌉₊ x₀ 0 (by linarith) (Nat.le_ceil _) hR₀
  -- the window
  obtain ⟨N, φ, is, xs, -, hN1, hNle, hφ0, hφ1, hxs0, hxsN, his, hstep, hwin⟩ :=
    schedule 0 hβ0 hℓ0 hβI hx₁a hx₁ℓ (by linarith) le_rfl
  have key : ∀ r, r ≤ N → Reach (xs r) (k₁ + r) := by
    intro r hr
    induction r with
    | zero => rw [hxs0]; simpa using hR₁
    | succ r ih =>
      have hRr := ih (by omega)
      have := hmove (xs r) (k₁ + r) (is r) φ hRr (his r) hφ0 hφ1
        (by rw [← hstep r]; exact (hwin (r + 1)).1)
        (by rw [← hstep r]; linarith [(hwin (r + 1)).2])
      rw [← hstep r] at this
      simpa [add_assoc] using this
  obtain ⟨-, -, hfin⟩ := key N le_rfl
  rw [hxsN] at hfin
  rcases hfin with ⟨hc', -⟩ | ⟨W, A, hW, hV, hA⟩
  · linarith
  · rw [hay, Real.exp_log hvs] at hW
    refine ⟨W, A, hW, hV, ?_⟩
    have h1 : (#A : ℝ) ≤ (k₁ + N) * Bs := by exact_mod_cast hA
    refine h1.trans ?_
    have hBs0 : (0 : ℝ) ≤ Bs := Nat.cast_nonneg _
    have hk₁' : (k₁ : ℝ) ≤ ⌈x₀ - (a + ℓs)⌉₊ + 1 := by exact_mod_cast (by omega : k₁ ≤ _)
    have hceil : (⌈x₀ - (a + ℓs)⌉₊ : ℝ) ≤ x₀ - (a + ℓs) + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have hN' : (N : ℝ) ≤ ℓs + 1 := by
      have : (N : ℝ) ≤ ℓs + 1 + (0 : ℕ) := hNle
      push_cast at this; linarith
    have hlog : x₀ - (a + ℓs) = Real.log (n / (d * vs)) := by
      rw [hay, hx₀, ← Real.log_div (by positivity) hvs.ne']
      congr 1; field_simp
    have : (k₁ : ℝ) + N ≤ Real.log (n / (d * vs)) + ℓs + 3 := by linarith
    gcongr

end Chain

end WLUpper
