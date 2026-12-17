/-
# Proposition 5.1 (comparable codegrees)

* `CmpSetting.prop51` — the case `d < 2⁻²⁰ n`: Lemma 5.2 gives `4b` singletons `Σ`; the majority
  set `W` is defined; the potential `Φ` is decreased to `0`, so that every marked class has a
  descendant meeting `Δ = N(v) △ N(w)` in between `1` and `b` vertices; unions of these form a
  `1/2048`-separating family (Lemma 3.2), and Lemma 3.3 finishes.
* `prop51_dense` — the case `d ≥ 2⁻²⁰ n`, Babai's argument: every pair is distinguished by
  `|N(v) △ N(w)| ≥ 2d/9` vertices (`card_symmDiff_ge`), each of which separates the pair when
  individualised (Lemma 3.2 with `A_vw = N(v) △ N(w)`).
* `comparable_discrete` combines these two cases with `C = 2²⁴`.
-/
import SRGLogUpperBound.Comparable.Potential

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- From a family of numbers in `[0, b]` with sum at least `b`, a subfamily with sum in
`[b, 2b)`. -/
theorem exists_subset_sum_between {ι : Type*} [DecidableEq ι] (a : ι → ℕ) {b : ℕ} (hb : 0 < b) :
    ∀ F : Finset ι, (∀ i ∈ F, a i ≤ b) → b ≤ ∑ i ∈ F, a i →
      ∃ F' ⊆ F, b ≤ ∑ i ∈ F', a i ∧ ∑ i ∈ F', a i < 2 * b := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro ha hsum
    by_cases hlt : ∑ i ∈ F, a i < 2 * b
    · exact ⟨F, subset_rfl, hsum, hlt⟩
    push Not at hlt
    obtain ⟨i, hi⟩ : F.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      simp at hlt
      omega
    have herase := sum_erase_add F a hi
    obtain ⟨F', hF', h1, h2⟩ := ih (F.erase i) (erase_ssubset hi)
      (fun j hj => ha j (mem_of_mem_erase hj)) (by have := ha i hi; omega)
    exact ⟨F', hF'.trans (erase_subset i F), h1, h2⟩

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

/-- **Proposition 5.1** for `d < 2⁻²⁰ n`. -/
theorem prop51 : ∃ S : Finset V, (#S : ℝ) ≤ 69632 * lg n + 3 ∧ ∀ v w, crp G S v w → v = w := by
  classical
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, H.card_eq]; have := H.half; omega
  have hb := H.b_ge
  -- Lemma 5.2
  obtain ⟨S₁, hS₁card, hS₁sing⟩ := H.seed
  obtain ⟨Sg, hSg, hSgcard⟩ := exists_subset_card_eq hS₁sing
  set W := H.Wset Sg
  have hWvis : Vis G S₁ W := H.vis_Wset hSg
  have hW2 : n < 2 * #W := H.two_mul_card_W hSgcard
  -- the marks
  have hmk : ∀ v w, ∃ M : Finset (Finset V), v ∈ W → w ∈ W → v ≠ w →
      M ⊆ classes G S₁ ∧ #M = H.b ∧
        ∀ K ∈ M, (K ∩ (nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v)).Nonempty := by
    intro v w
    by_cases hp : v ∈ W ∧ w ∈ W ∧ v ≠ w
    · obtain ⟨M, hM, hMc, hMK⟩ := H.exists_marks hSg hp.1 hp.2.1 hp.2.2
      exact ⟨M, fun _ _ _ => ⟨hM, hMc, fun K hK =>
        (hMK K hK).mono (inter_subset_inter_left subset_union_left)⟩⟩
    · exact ⟨∅, fun hv hw hvw => absurd ⟨hv, hw, hvw⟩ hp⟩
  choose mk hmk using hmk
  have hmk' : ∀ p ∈ W.offDiag, ∀ K₀ ∈ mk p.1 p.2, K₀ ∈ classes G S₁ ∧
      (K₀ ∩ (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1)).Nonempty := by
    intro p hp K₀ hK₀
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    exact ⟨(hmk _ _ h1 h2 h3).1 hK₀, (hmk _ _ h1 h2 h3).2.2 K₀ hK₀⟩
  -- the potential
  let Φ : Finset V → ℕ := fun S => ∑ p ∈ W.offDiag, ∑ K₀ ∈ mk p.1 p.2,
    tm G H.b S (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1) K₀
  have hΦ0 : Φ S₁ < 2 ^ (4 * lg n) := by
    have hbn : H.b ≤ n := by have := H.b_le; have := H.half; omega
    have h1 : Φ S₁ ≤ #W.offDiag * (H.b * n) := by
      simp only [Φ]
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul W.offDiag _ (H.b * n) fun p hp => ?_
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
      calc ∑ K₀ ∈ mk p.1 p.2, tm G H.b S₁ (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1) K₀
          ≤ #(mk p.1 p.2) • n := sum_le_card_nsmul _ _ n fun K₀ _ =>
            (tm_le_fm H.b).trans (H.card_eq ▸ fm_le_card)
        _ = H.b * n := by rw [smul_eq_mul, (hmk _ _ h1 h2 h3).2.1]
    have h2 : #W.offDiag ≤ n * n := by
      rw [offDiag_card]
      have := card_le_univ W
      rw [H.card_eq] at this
      have : #W * #W ≤ n * n := Nat.mul_le_mul this this
      omega
    have h3 : n * n * (n * n) < 2 ^ (4 * lg n) := by
      have := lt_two_pow_lg n
      have h4 : n ^ 4 < (2 ^ lg n) ^ 4 := Nat.pow_lt_pow_left this (by norm_num)
      rw [← pow_mul, mul_comm] at h4
      calc n * n * (n * n) = n ^ 4 := by ring
        _ < _ := h4
    calc Φ S₁ ≤ #W.offDiag * (H.b * n) := h1
      _ ≤ n * n * (n * n) := Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ hbn)
      _ < _ := h3
  have hstep : ∀ S, S₁ ⊆ S → 0 < Φ S → ∃ z, (Φ (insert z S) : ℝ) ≤ (1 - 1 / 4096) * Φ S := by
    intro S hS _
    refine exists_le_of_avg ?_
    have hle : ∑ z, (Φ (insert z S) : ℝ) ≤ ∑ p ∈ W.offDiag, ∑ K₀ ∈ mk p.1 p.2,
        (n : ℝ) * ((1 - 1 / 4096) *
          tm G H.b S (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1) K₀) := by
      simp only [Φ, Nat.cast_sum]
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      refine sum_le_sum fun K₀ hK₀ => ?_
      obtain ⟨hK₀c, hK₀ne⟩ := hmk' p hp K₀ hK₀
      have := H.sum_tm_le hS hK₀c hK₀ne
      rw [← mul_assoc]
      exact this
    have heq : ∑ p ∈ W.offDiag, ∑ K₀ ∈ mk p.1 p.2, (n : ℝ) * ((1 - 1 / 4096) *
        tm G H.b S (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1) K₀) =
        n * ((1 - 1 / 4096) * Φ S) := by
      simp only [Φ, Nat.cast_sum, mul_sum]
    rw [H.card_eq, ← heq]
    exact hle
  obtain ⟨S₂, hS₁₂, hS₂card, hΦ₂⟩ := exists_decay (c := 1 / 4096) (by norm_num) (by norm_num)
    hΦ0 hstep
  -- after the potential vanishes, every marked class has a small descendant
  have hsmall : ∀ p ∈ W.offDiag, ∀ K₀ ∈ mk p.1 p.2,
      fm G S₂ (nbhd G p.1 \ nbhd G p.2 ∪ nbhd G p.2 \ nbhd G p.1) K₀ ≤ H.b := by
    intro p hp K₀ hK₀
    have h1 := (sum_eq_zero_iff.1 hΦ₂) p hp
    have h2 := (sum_eq_zero_iff.1 h1) K₀ hK₀
    simp only [tm] at h2
    split_ifs at h2 with h3 <;> omega
  -- the separating family
  have hT : ∀ v w, ∃ T : Finset V, Vis G S₂ T ∧ (v ∈ W → w ∈ W → v ≠ w →
      (1 / 2048 : ℝ) * Fintype.card V ≤
        #(N1 G ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ T))) := by
    intro v w
    by_cases hp : v ∈ W ∧ w ∈ W ∧ v ≠ w
    swap
    · exact ⟨∅, vis_empty, fun hv hw hvw => absurd ⟨hv, hw, hvw⟩ hp⟩
    obtain ⟨hv, hw, hvw⟩ := hp
    have hpW : (v, w) ∈ W.offDiag := mem_offDiag.2 ⟨hv, hw, hvw⟩
    set Δ := nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v
    have hK : ∀ K₀, ∃ K : Finset V, K₀ ∈ mk v w → K ∈ classes G S₂ ∧ K ⊆ K₀ ∧
        (K ∩ Δ).Nonempty ∧ #(K ∩ Δ) ≤ H.b := by
      intro K₀
      by_cases hK₀ : K₀ ∈ mk v w
      · obtain ⟨hK₀c, hK₀ne⟩ := hmk' (v, w) hpW K₀ hK₀
        obtain ⟨K, hKc, hKK₀, hKne, hKeq⟩ := fm_spec hS₁₂ hK₀c hK₀ne
        exact ⟨K, fun _ => ⟨hKc, hKK₀, hKne, hKeq ▸ hsmall (v, w) hpW K₀ hK₀⟩⟩
      · exact ⟨∅, fun h => absurd h hK₀⟩
    choose K hK using hK
    obtain ⟨hmkc, hmkcard, -⟩ := hmk v w hv hw hvw
    have hsum : H.b ≤ ∑ K₀ ∈ mk v w, #(K K₀ ∩ Δ) := by
      calc H.b = ∑ _K₀ ∈ mk v w, 1 := by rw [sum_const, smul_eq_mul, mul_one, hmkcard]
        _ ≤ _ := sum_le_sum fun K₀ hK₀ => card_pos.2 (hK K₀ hK₀).2.2.1
    obtain ⟨F, hF, hF1, hF2⟩ := exists_subset_sum_between (fun K₀ => #(K K₀ ∩ Δ)) (by omega)
      (mk v w) (fun K₀ hK₀ => (hK K₀ hK₀).2.2.2) hsum
    refine ⟨F.biUnion K, Vis.biUnion fun K₀ hK₀ => vis_of_mem_classes (hK K₀ (hF hK₀)).1,
      fun _ _ _ => ?_⟩
    have hdisj : ∀ K₀ ∈ F, ∀ K₁ ∈ F, K₀ ≠ K₁ → Disjoint (K K₀ ∩ Δ) (K K₁ ∩ Δ) := by
      intro K₀ hK₀ K₁ hK₁ hne
      exact ((classes_disjoint (hmkc (hF hK₀)) (hmkc (hF hK₁)) hne).mono
        (hK K₀ (hF hK₀)).2.1 (hK K₁ (hF hK₁)).2.1).mono inter_subset_left inter_subset_left
    have hcard : #(Δ ∩ F.biUnion K) = ∑ K₀ ∈ F, #(K K₀ ∩ Δ) := by
      rw [inter_biUnion, card_biUnion]
      · exact sum_congr rfl fun K₀ _ => by rw [inter_comm]
      · intro K₀ hK₀ K₁ hK₁ hne
        rw [Function.onFun, inter_comm Δ, inter_comm Δ]
        exact hdisj K₀ hK₀ K₁ hK₁ hne
    have h51 := H.card_N1_ge' (Z := Δ ∩ F.biUnion K) (by omega)
    have h2 := H.n_le_db
    have : n ≤ 2048 * #(N1 G (Δ ∩ F.biUnion K)) := by
      rw [hcard] at h51
      have : d * H.b ≤ d * ∑ K₀ ∈ F, #(K K₀ ∩ Δ) := Nat.mul_le_mul_left _ hF1
      nlinarith
    rw [H.card_eq]
    have : (n : ℝ) ≤ 2048 * #(N1 G (Δ ∩ F.biUnion K)) := by exact_mod_cast this
    linarith
  choose T hT using hT
  obtain ⟨S₃, hS₂₃, hS₃card, hsep⟩ := greedy_visible (S₀ := S₂) (W := W) T
    (η := 1 / 2048) (by norm_num) (by norm_num) (fun v w => (hT v w).1)
    (fun v hv w hw hvw => (hT v w).2 hv hw hvw)
  -- `W` consists of singletons; Lemma 3.3
  have hS₁₃ : S₁ ⊆ S₃ := hS₁₂.trans hS₂₃
  have hWsing : W ⊆ sing G S₃ := by
    intro v hv
    refine mem_sing.2 fun x hx => ?_
    have hxW : x ∈ W := (hWvis.mono hS₁₃ v x hx).1 hv
    by_contra hxv
    exact hsep v hv x hxW (Ne.symm hxv) hx
  refine ⟨S₃, ?_, discrete_of_sing H.srg H.mu_pos ?_⟩
  · have e1 := card_sdiff_add_card_eq_card hS₁₂
    have e2 := card_sdiff_add_card_eq_card hS₂₃
    have : (#S₃ : ℝ) = #(S₃ \ S₂) + #(S₂ \ S₁) + #S₁ := by
      have : #S₃ = #(S₃ \ S₂) + #(S₂ \ S₁) + #S₁ := by omega
      exact_mod_cast this
    rw [this]
    have : (2 : ℝ) * lg (Fintype.card V) / (1 / 2048) = 4096 * lg n := by rw [H.card_eq]; ring
    have : ((4 * lg n : ℕ) : ℝ) / (1 / 4096) = 16384 * lg n := by push_cast; ring
    linarith
  · have h1 := card_le_card hWsing
    have hmax : max ℓ μ ≤ 8 * μ := max_le H.lam_le (by omega)
    have h8 := H.mu_le_d
    have hsm := H.small
    have h2 : max ℓ μ * (μ + 2 * d) ≤ 17 * (μ * d) := by
      calc max ℓ μ * (μ + 2 * d) ≤ 8 * μ * (μ + 2 * d) := Nat.mul_le_mul_right _ hmax
        _ = (8 * μ) * μ + 16 * (μ * d) := by ring
        _ ≤ d * μ + 16 * (μ * d) := Nat.add_le_add_right (Nat.mul_le_mul_right _ h8) _
        _ = 17 * (μ * d) := by ring
    have h3 : 17 * d < #W := by omega
    have h4 : μ * (17 * d) < μ * #W := Nat.mul_lt_mul_of_pos_left h3 H.mu_pos
    calc max ℓ μ * (μ + 2 * d) ≤ 17 * (μ * d) := h2
      _ = μ * (17 * d) := by ring
      _ < μ * #W := h4
      _ ≤ μ * #(sing G S₃) := Nat.mul_le_mul_left _ h1

end CmpSetting

/-- **Proposition 5.1** for `d ≥ 2⁻²⁰ n` (Babai). -/
theorem prop51_dense {n d ℓ μ : ℕ} (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hμd : μ < d) (hn : 2 * d + 1 ≤ n) (hℓ : ℓ ≤ 8 * μ) (hdense : n ≤ 2 ^ 20 * d) :
    ∃ S : Finset V, (#S : ℝ) ≤ 9 * 2 ^ 20 * lg n + 1 ∧ ∀ v w, crp G S v w → v = w := by
  obtain ⟨S, -, hScard, hsep⟩ := greedy (G := G) (S₀ := ∅) (W := univ)
    (fun v w => nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) (η := 2 / (9 * 2 ^ 20))
    (by norm_num) (by norm_num) (fun v _ w _ hvw => by
      have h1 := card_symmDiff_ge h hG hμ hμd hn hℓ hvw
      rw [h.card]
      have h2 : (2 * d : ℝ) ≤ 9 * #(nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) := by
        exact_mod_cast h1
      have h3 : (n : ℝ) ≤ 2 ^ 20 * d := by exact_mod_cast hdense
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith)
    (fun v w S z _ hz => sep_insert_of_mem hz)
  refine ⟨S, ?_, fun v w hvw => ?_⟩
  · rw [sdiff_empty, h.card] at hScard
    have : (2 : ℝ) * lg n / (2 / (9 * 2 ^ 20)) = 9 * 2 ^ 20 * lg n := by field_simp
    linarith
  · by_contra hne
    exact hsep v (mem_univ _) w (mem_univ _) hne hvw

/-- Colour refinement suffices in the comparable range. -/
theorem comparable_discrete {n d ℓ μ : ℕ} (h : G.IsSRGWith n d ℓ μ)
    (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d) (hn : 2 * d + 1 ≤ n) (hℓ : ℓ ≤ 8 * μ) :
    ∃ S : Finset V, (#S : ℝ) ≤ 2 ^ 24 * lg n ∧ ∀ v w, crp G S v w → v = w := by
  have hlg : (1 : ℝ) ≤ lg n := by exact_mod_cast (show 1 ≤ lg n by simp [lg])
  by_cases hsm : 2 ^ 20 * d < n
  · obtain ⟨S, h1, h2⟩ := (CmpSetting.mk h hG hμ hμd hn hℓ hsm).prop51
    exact ⟨S, by linarith, h2⟩
  · obtain ⟨S, h1, h2⟩ := prop51_dense h hG hμ hμd hn hℓ (by omega)
    exact ⟨S, by linarith, h2⟩

end WLUpper
