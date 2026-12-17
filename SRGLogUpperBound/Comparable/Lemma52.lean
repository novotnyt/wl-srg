/-
# Lemma 5.2: assembly

One step (`step`): if there are fewer than `4b` singletons, individualising a suitable vertex
either produces `4b` singletons or multiplies the number of classes by `1 + 1/24576`. The largest
of the groups `𝒢₁`, `𝒢₂`, `𝒢₃` contains at least a sixth of all classes. `𝒢₁` and `𝒢₂` are
handled by Claim 5.2.1, `𝒢₃` by `step_G3`.

**Lemma 5.2** (`seed`): `49152 L + 1` individualisations, `L = ⌊log₂ n⌋ + 1`, produce at least
`4b` singletons.
-/
import SRGLogUpperBound.Comparable.StepG3

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

omit H in
theorem not_mem_sing_of_two_le {C : Finset V} {S : Finset V} (hC : C ∈ classes G S)
    (h2 : 2 ≤ #C) {u : V} (hu : u ∈ C) : u ∉ sing G S := by
  intro hs
  have := cls_of_sing hs
  rw [cls_eq_of_mem hC hu] at this
  rw [this, card_singleton] at h2
  omega

/-- **One step of Lemma 5.2.** -/
theorem step {S : Finset V} (hS : #(sing G S) < 4 * H.b) :
    ∃ z, 4 * H.b ≤ #(sing G (insert z S)) ∨
      (1 + 1 / 24576 : ℝ) * ncls G S ≤ ncls G (insert z S) := by
  classical
  set K := classes G S
  set NS := K.filter fun C => 2 ≤ #C
  set G1 := NS.filter fun C => H.b < #C
  set Ls := Lst G S H.b
  set G2 := Ls.filter fun C => d * #C ≤ 4 * #(Dset G S H.b C)
  set G3s := G3 G S H.b d
  have hK : #K ≤ 2 * #NS := H.card_classes_le hS
  have hNS : #NS = #G1 + #G2 + #G3s := by
    have h1 : #G1 + #(NS.filter fun C => ¬ H.b < #C) = #NS := card_filter_add_card_filter_not _
    have h2 : NS.filter (fun C => ¬ H.b < #C) = Ls := by
      ext C
      simp only [NS, Ls, Lst, mem_filter, not_lt]
      tauto
    have h3 : #G2 + #G3s = #Ls := card_filter_add_card_filter_not _
    rw [h2] at h1
    omega
  have hncls : (ncls G S : ℝ) = #K := rfl
  -- the gain needed
  have hfin : ∀ (g : ℝ) (z : V), (#K : ℝ) / 24576 ≤ g →
      (ncls G S : ℝ) + g ≤ ncls G (insert z S) →
      (1 + 1 / 24576 : ℝ) * ncls G S ≤ ncls G (insert z S) := by
    intro g z hg hz
    rw [hncls] at hz ⊢
    linarith
  have hKr : (#K : ℝ) ≤ 2 * #NS := by exact_mod_cast hK
  have hNSr : (#NS : ℝ) = #G1 + #G2 + #G3s := by exact_mod_cast hNS
  have hKpos : (0 : ℝ) ≤ #K := Nat.cast_nonneg _
  by_cases h1 : #NS ≤ 3 * #G1
  · -- `𝒢₁`: the large classes
    obtain ⟨z, hz⟩ := H.claim_pairs (S := S) (I := G1) id
      (fun C hC C' hC' hne => classes_disjoint (mem_filter.1 (mem_filter.1 hC).1).1
        (mem_filter.1 (mem_filter.1 hC').1).1 hne)
      (fun C hC u hu => by
        rw [cls_eq_of_mem (mem_filter.1 (mem_filter.1 hC).1).1 hu]; rfl)
      (fun C hC u hu => not_mem_sing_of_two_le (mem_filter.1 (mem_filter.1 hC).1).1
        (mem_filter.1 (mem_filter.1 hC).1).2 hu)
      (fun C hC => (mem_filter.1 hC).2)
    refine ⟨z, Or.inr (hfin _ z ?_ hz)⟩
    have : (#NS : ℝ) ≤ 3 * #G1 := by exact_mod_cast h1
    linarith
  by_cases h2 : #NS ≤ 3 * #G2
  · -- `𝒢₂`: the sets `D_C \ Σ`
    have hG2 : ∀ C ∈ G2, C ∈ Ls ∧ C ∈ K ∧ 2 ≤ #C ∧ #C ≤ H.b ∧
        d * #C ≤ 4 * #(Dset G S H.b C) := by
      intro C hC
      obtain ⟨hCL, hCD⟩ := mem_filter.1 hC
      obtain ⟨hCK, hC2, hCb⟩ := mem_filter.1 hCL
      exact ⟨hCL, hCK, hC2, hCb, hCD⟩
    obtain ⟨z, hz⟩ := H.claim_pairs (S := S) (I := G2) (fun C => Dset G S H.b C \ sing G S)
      (fun C hC C' hC' hne => (Dset_disjoint (hG2 C hC).1 (hG2 C' hC').1 hne).mono
        sdiff_subset sdiff_subset)
      (fun C hC u hu => cls_subset_of_vis ((vis_Dset (hG2 C hC).2.1).sdiff vis_sing) hu)
      (fun C hC u hu => (mem_sdiff.1 hu).2)
      (fun C hC => by
        obtain ⟨-, -, hC2, -, hCD⟩ := hG2 C hC
        have h1 := card_sdiff_add_card_inter (Dset G S H.b C) (sing G S)
        have h2 := card_le_card (inter_subset_right (s₁ := Dset G S H.b C) (s₂ := sing G S))
        have h3 := H.b_le
        have h4 : 2 * d ≤ d * #C := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hC2
        omega)
    refine ⟨z, Or.inr (hfin _ z ?_ hz)⟩
    have : (#NS : ℝ) ≤ 3 * #G2 := by exact_mod_cast h2
    linarith
  · -- `𝒢₃`
    have h3 : #NS ≤ 3 * #G3s := by omega
    obtain ⟨z, hz | hz⟩ := H.step_G3 hS
    · exact ⟨z, Or.inl hz⟩
    · refine ⟨z, Or.inr (hfin _ z ?_ hz)⟩
      have : (#NS : ℝ) ≤ 3 * #G3s := by exact_mod_cast h3
      linarith

/-- **Lemma 5.2.** After `49152 L + 1` individualisations there are at least `4b` singletons. -/
theorem seed : ∃ S : Finset V, (#S : ℝ) ≤ 49152 * lg n + 1 ∧ 4 * H.b ≤ #(sing G S) := by
  classical
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, H.card_eq]; have := H.half; omega
  obtain ⟨v₀⟩ := hne
  obtain ⟨S, -, hS, hP⟩ := exists_growth (Φ := ncls G) (P := fun S => 4 * H.b ≤ #(sing G S))
    (c := 1 / 24576) (S₀ := ∅) (e := lg n) (by norm_num) (by norm_num)
    (fun S _ => lt_of_le_of_lt (H.card_eq ▸ ncls_le) (lt_two_pow_lg n))
    (card_pos.2 ⟨_, mem_classes.2 ⟨v₀, rfl⟩⟩)
    (fun S _ hP => H.step (by push Not at hP; exact hP))
  refine ⟨S, ?_, hP⟩
  rw [sdiff_empty] at hS
  have : (2 : ℝ) * lg n / (1 / 24576) = 49152 * lg n := by ring
  linarith

end CmpSetting

end WLUpper
