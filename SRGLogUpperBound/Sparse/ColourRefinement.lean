import SRGLogUpperBound.Sparse.Regimes
import SRGLogUpperBound.Geometric

/-! # Ordinary colour refinement in the sparse range

The small-excess and balanced constructions supply sets visible in the ordinary
equitable partition. We use this information to separate pairs of vertices directly.
The parameter pair may be either the original pair or the rescaled one.
-/

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ}

private theorem discrete_of_separated (h : G.IsSRGWith n d ℓ μ) (hμ : 0 < μ)
    {W S : Finset V} (hsep : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → Sep G S v w)
    (hcard : max ℓ μ * (μ + 2 * d) < μ * (2 * #W - n)) : Discrete G S := by
  classical
  let ψ := Quotient.mk (crp G S)
  let _ : DecidableEq (Quotient (crp G S)) := fun _ _ => Classical.propDecidable _
  have hc := card_sing_ge (ψ := ψ) (W := W)
    (fun v hv w hw hvw he => hsep v hv w hw hvw (Quotient.exact he))
  rw [h.card] at hc
  refine discrete_of_sing h hμ (hcard.trans_le (Nat.mul_le_mul_left _
    ((Nat.sub_le_iff_le_add'.mpr hc).trans (card_le_card ?_))))
  exact fun v hv => mem_sing.mpr fun w h => (mem_filter.mp hv).2 w (Quotient.sound h)

/-- From a visible admissible distribution, obtain a small individualising set.
The cutoff on the order depends only on the numerical constants. -/
private theorem discrete_of_visible_distribution {C C₀ δ : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀)
    {j : ℕ} (hj0 : 0 < j) (hjc : 60 ≤ (1 : ℝ) / 12 * j) (hδ : 0 < δ)
    (hδ₀ : δ * (16 * C ^ 2 + 4 * (16 * j * C ^ 3) + 4) ≤ 1 / (4 * C)) (K : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n d ℓ μ m : ℕ) (u R : ℝ), SparseRange G n d ℓ μ m →
      SparsePair G n d ℓ μ u R C₀ → N ≤ n → ∀ D : Distr V, AdmDistr G n d δ C (1/12) u R D →
      (∀ T, 0 < D.w T → ∃ S : Finset V, #S ≤ K * (Nat.log 2 n + 1) ∧ Vis G S T) →
      ∃ S : Finset V, (#S : ℝ) ≤ (j * K + 4 * C / δ + 1) * (Real.logb 2 n + 1) ∧ Discrete G S := by
  have hCpos : (0 : ℝ) < C := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 64 * j * C * C₀ / δ + 48 * C₀ + 1 := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; positivity
  refine ⟨max ⌈X ^ 10⌉₊ (max ⌈Real.exp (128 * j)⌉₊ (⌈K₁ ^ j⌉₊ + 1)), ?_⟩
  intro V _ _ G _ n d ℓ μ m m' R' H hP hsmall D hD hvis
  obtain ⟨h, -, hμ, hμd, hn, -, -, h8, -⟩ := H
  have hcard := h.card
  have hn0 : 0 < n := by omega
  have hd0 : 0 < d := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hμℓ : μ ≤ ℓ := by omega
  -- `n` is large
  have hXn : X ^ 10 ≤ (n : ℝ) := by
    have : ⌈X ^ 10⌉₊ ≤ n := le_trans (by simp) hsmall
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hmX : X ≤ m' := (le_rpow_tenth hXpos.le hXn).trans hP.m_ge
  have hlogn : 128 * j ≤ Real.log n := by
    refine le_log_of_exp_le ((Nat.le_ceil _).trans ?_)
    have : ⌈Real.exp (128 * j)⌉₊ ≤ n := le_trans (by simp) hsmall
    exact_mod_cast this
  have hKn : K₁ ^ j < n := by
    have : ⌈K₁ ^ j⌉₊ + 1 ≤ n := le_trans (by simp) hsmall
    have h1 := Nat.le_ceil (K₁ ^ j)
    have h2 : ((⌈K₁ ^ j⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at h2
    linarith
  have hnd : m' / C₀ ≤ (n : ℝ) / d := by
    have h1 := hP.s3_hi
    have h2 := hP.R_ge
    have hm' : 0 < m' := lt_of_lt_of_le hXpos hmX
    rw [div_le_div_iff₀ (by linarith) hdR]
    have : (d : ℝ) / n * m' * 1 ≤ C₀ := by
      calc (d : ℝ) / n * m' * 1 ≤ d / n * m' * R' :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ C₀ := h1
    rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ hnR] at this
    linarith
  have hbig1 : 4 * C / (δ * n / d) + 8 / Real.log n ≤ 1 / (8 * j) := by
    have hX1 : 64 * j * C * C₀ / δ ≤ m' := by rw [hX] at hmX; linarith [hC₀]
    have ht : 64 * j * C ≤ δ * n / d := by
      have : 64 * j * C * C₀ / δ / C₀ ≤ m' / C₀ := div_le_div_of_nonneg_right hX1 (by linarith)
      rw [show 64 * j * C * C₀ / δ / C₀ = 64 * j * C / δ by field_simp] at this
      have := this.trans hnd
      rw [div_le_iff₀ hδ] at this
      calc 64 * j * C ≤ (n : ℝ) / d * δ := this
        _ = δ * n / d := by ring
    have hlog : 0 < Real.log n := lt_of_lt_of_le (by positivity) hlogn
    have e1 : 4 * C / (δ * n / d) ≤ 4 * C / (64 * j * C) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    have e2 : 8 / Real.log n ≤ 8 / (128 * j) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogn
    have e3 : 4 * C / (64 * j * C) + 8 / (128 * j) = 1 / (8 * j) := by field_simp; ring
    linarith
  have hbig2 : (n : ℝ) ^ 2 * ((16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀) * m' ^ (-((1 : ℝ) / 12))) ^ j < 1 := by
    rw [← hK₁]
    exact small_fail (by omega) hP.m_ge (by norm_num) hjc hK₁0 hKn
  -- Lemma 7.2
  obtain ⟨Ts, hpos, W, hW, hsepW⟩ := admissible_family h hμℓ hn0 hd0 hP hC hδ D hD j hj0 hδ₀
    hbig1 hbig2
  -- making the outcomes visible
  choose S hS using fun i => hvis (Ts i) (hpos i)
  set S₀ := (univ : Finset (Fin j)).biUnion S
  have hTvis : ∀ i, Vis G S₀ (Ts i) := fun i =>
    (hS i).2.mono (subset_biUnion_of_mem S (mem_univ i))
  have hS₀card : #S₀ ≤ j * (K * (Nat.log 2 n + 1)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i, #(S i) ≤ ∑ _i : Fin j, K * (Nat.log 2 n + 1) := sum_le_sum fun i _ => (hS i).1
      _ = j * (K * (Nat.log 2 n + 1)) := by rw [sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
  -- Separate a large fraction of the vertices by colour refinement.
  have hI : ∀ v w, ∃ i : Fin j, v ∈ W → w ∈ W → v ≠ w →
      δ / (2 * C) * n ≤ #(N1 G ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ Ts i)) := by
    intro v w
    by_cases hp : v ∈ W ∧ w ∈ W ∧ v ≠ w
    · obtain ⟨i, hi⟩ := hsepW v hp.1 w hp.2.1 hp.2.2
      exact ⟨i, fun _ _ _ => hi⟩
    · exact ⟨⟨0, hj0⟩, fun hv hw hvw => absurd ⟨hv, hw, hvw⟩ hp⟩
  choose I hI using hI
  have hη : 0 < δ / (2 * C) := by positivity
  have hη1 : δ / (2 * C) ≤ 1 := by
    have h1 : δ ≤ 1 / (4 * C) := by
      have : δ * 1 ≤ δ * (16 * C ^ 2 + 4 * (16 * j * C ^ 3) + 4) :=
        mul_le_mul_of_nonneg_left (by
          linarith only [sq_nonneg C, show (0 : ℝ) ≤ 16 * j * C ^ 3 by positivity]) hδ.le
      linarith
    rw [div_le_one (by positivity)]
    have : 1 / (4 * C) ≤ 2 * C := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨S₁, hS₀₁, hS₁card, hsep⟩ := greedy_visible (S₀ := S₀) (W := W) (fun v w => Ts (I v w))
    hη hη1 (fun v w => hTvis (I v w))
    (fun v hv w hw hvw => by rw [hcard]; exact hI v w hv hw hvw)
  refine ⟨S₁, ?_, discrete_of_separated h hμ hsep ?_⟩
  · have e1 := card_sdiff_add_card_eq_card hS₀₁
    have h1 : (#(S₁ \ S₀) : ℝ) ≤ 4 * C / δ * (Nat.log 2 n + 1) + 1 := by
      rw [hcard] at hS₁card
      have : (2 : ℝ) * lg n / (δ / (2 * C)) = 4 * C / δ * (Nat.log 2 n + 1) := by
        simp only [lg]; push_cast; field_simp; ring
      linarith
    have h2 : (#S₀ : ℝ) ≤ j * (K * (Nat.log 2 n + 1)) := by exact_mod_cast hS₀card
    have he : (#S₁ : ℝ) = #(S₁ \ S₀) + #S₀ := by exact_mod_cast e1.symm
    have hh : (#S₁ : ℝ) ≤ (j * K + 4 * C / δ + 1) * ((Nat.log 2 n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left (natLog_le_logb n) _) (by positivity))
  · have hm48 : 48 * C₀ < m' := by rw [hX] at hmX; have : 0 ≤ 64 * j * C * C₀ / δ := by positivity
                                   linarith
    exact lemma33_condition hP hn0 hd0 (by omega) hμ hμℓ hm48 hW

/-- The two regimes with a colour-refinement construction. -/
def CoveredPair (n d : ℕ) (b u R : ℝ) : Prop :=
  R ≤ u ^ ((1 : ℝ) / 12) ∨ (u ^ 2 / b ≤ (d : ℝ) ^ 2 / n ∧ (d : ℝ) ^ 2 / n ≤ b * u ^ 2)

theorem discrete_of_covered_pair (hS : SmallExcessAdm) (hB : BalancedAdm)
    {C₀ b : ℝ} (hC₀ : 8 ≤ C₀) (hb : 1 ≤ b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n d ℓ μ m : ℕ) (u R : ℝ), SparseRange G n d ℓ μ m →
      SparsePair G n d ℓ μ u R C₀ → CoveredPair n d b u R →
      ∃ S : Finset V, (#S : ℝ) ≤ A * (Real.logb 2 n + 1) ∧ Discrete G S := by
  obtain ⟨Cs, hs, hS⟩ := hS C₀ hC₀
  obtain ⟨Cb, hc, δ₁, hδ₁, hB⟩ := hB C₀ b hC₀ hb
  let C := Cs + Cb
  have hC : 1 ≤ C := by unfold C; linarith
  have hCpos : 0 < C := by linarith
  let j := 720
  have hj0 : 0 < j := by decide
  let B : ℝ := 16 * C ^ 2 + 4 * (16 * j * C ^ 3) + 4
  have hBpos : 0 < B := by unfold B; positivity
  let δ := min (min 1 δ₁) (1 / (4 * C) / B)
  have hδ : 0 < δ := lt_min (lt_min one_pos hδ₁) (by positivity)
  have hδ₀ : δ * B ≤ 1 / (4 * C) := (le_div_iff₀ hBpos).mp (min_le_right _ _)
  obtain ⟨Ns, Ks, hS⟩ := hS δ hδ ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨Nb, Kb, hB⟩ := hB δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := discrete_of_visible_distribution hC (by linarith : 1 ≤ C₀) hj0
    (by norm_num [j]) hδ hδ₀ (Ks + Kb)
  let A : ℝ := j * ((Ks + Kb : ℕ) : ℝ) + 4 * C / δ + 1
  let M := Ns + Nb + N
  refine ⟨A + M, by unfold A; positivity, fun V _ _ G _ n d ℓ μ m u R H hP cov => ?_⟩
  have hlog := logb_nonneg_nat n
  by_cases hn : n < M
  · have ha : 0 ≤ A := by unfold A; positivity
    refine ⟨univ, ?_, fun v w h => (crp_indiv (mem_univ v) h).symm⟩
    rw [card_univ, H.srg.card]
    nlinarith [show (n : ℝ) ≤ M by exact_mod_cast hn.le, Nat.cast_nonneg (α := ℝ) M]
  unfold M at hn
  have hu := hP.one_le_m (by have := H.half; omega)
  suffices hh : ∃ S : Finset V, (#S : ℝ) ≤ A * (Real.logb 2 n + 1) ∧ Discrete G S by
    obtain ⟨S, hS, hd⟩ := hh
    exact ⟨S, hS.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by linarith)), hd⟩
  by_cases h : R ≤ u ^ ((1 : ℝ) / 12)
  · obtain ⟨D, hd, hv⟩ := hS V G n d ℓ μ m u R H hP h (by omega)
    refine hN V G n d ℓ μ m u R H hP (by omega) D
      (hd.mono hδ.le (by linarith) (by unfold C; linarith) le_rfl hu) ?_
    intro T hT
    obtain ⟨S, hS, hV⟩ := hv T hT
    exact ⟨S, hS.trans (Nat.mul_le_mul_right _ (by omega)), hV⟩
  · obtain ⟨h₁, h₂⟩ := cov.resolve_left h
    obtain ⟨D, hd, hv⟩ := hB V G n d ℓ μ m u R H hP h₁ h₂ (lt_of_not_ge h) (by omega)
    refine hN V G n d ℓ μ m u R H hP (by omega) D
      (hd.mono hδ.le (by linarith) (by unfold C; linarith) (by norm_num) hu) ?_
    intro T hT
    obtain ⟨S, hS, hV⟩ := hv T hT
    exact ⟨S, hS.trans (Nat.mul_le_mul_right _ (by omega)), hV⟩

end WLUpper
