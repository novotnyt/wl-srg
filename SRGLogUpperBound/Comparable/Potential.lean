/-
# Proposition 5.1: following marked classes

For a marked class `K₀` (a class of an earlier colouring) and a set `Δ` meeting it, `fm S Δ K₀` is
the smallest nonempty intersection `|K ∩ Δ|` over the current classes `K ⊆ K₀`. This is the
paper's "followed descendant", without recording the history: the minimum never increases
(`fm_mono`), and if `Z ⊆ K ∩ Δ` for the minimising class `K` and `z ∈ N₁(Z)`, individualising `z`
at least halves it (`fm_half`).

The potential `Φ` of the paper is the sum of the terms `fm S Δ K₀` that exceed `b`
(`tm`); `sum_tm_le` is the averaging step: a random `z` decreases each term by a factor
`1 - 1/4096` in expectation.
-/
import SRGLogUpperBound.Comparable.Majority

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- The smallest nonempty intersection with `Δ` of a current class inside `K₀`. -/
noncomputable def fm (S Δ K₀ : Finset V) : ℕ :=
  sInf (((((classes G S).filter fun K => K ⊆ K₀ ∧ (K ∩ Δ).Nonempty).image
    fun K => #(K ∩ Δ)) : Finset ℕ) : Set ℕ)

variable {S₁ S S' Δ K₀ : Finset V}

theorem fm_spec (hS : S₁ ⊆ S) (hK₀ : K₀ ∈ classes G S₁) (hne : (K₀ ∩ Δ).Nonempty) :
    ∃ K ∈ classes G S, K ⊆ K₀ ∧ (K ∩ Δ).Nonempty ∧ #(K ∩ Δ) = fm G S Δ K₀ := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hmem : (((classes G S).filter fun K => K ⊆ K₀ ∧ (K ∩ Δ).Nonempty).image
      fun K => #(K ∩ Δ) : Set ℕ).Nonempty := by
    refine ⟨#(cls G S x ∩ Δ), mem_coe.2 (mem_image.2 ⟨cls G S x, mem_filter.2
      ⟨mem_classes.2 ⟨x, rfl⟩, fun y hy => ?_, ⟨x, mem_inter.2 ⟨mem_cls_self, (mem_inter.1 hx).2⟩⟩⟩,
      rfl⟩)⟩
    rw [← cls_eq_of_mem hK₀ (mem_inter.1 hx).1]
    exact mem_cls.2 (crp_mono hS (mem_cls.1 hy))
  have := Nat.sInf_mem hmem
  obtain ⟨K, hK, hKeq⟩ := mem_image.1 (mem_coe.1 this)
  obtain ⟨hKcls, hKK₀, hKne⟩ := mem_filter.1 hK
  exact ⟨K, hKcls, hKK₀, hKne, hKeq⟩

theorem fm_le {K : Finset V} (hK : K ∈ classes G S) (hKK₀ : K ⊆ K₀) (hne : (K ∩ Δ).Nonempty) :
    fm G S Δ K₀ ≤ #(K ∩ Δ) := by
  classical
  apply Nat.sInf_le
  exact mem_coe.2 (mem_image.2 ⟨K, mem_filter.2 ⟨hK, hKK₀, hne⟩, rfl⟩)

theorem fm_le_card : fm G S Δ K₀ ≤ Fintype.card V := by
  classical
  by_cases h : (((classes G S).filter fun K => K ⊆ K₀ ∧ (K ∩ Δ).Nonempty).image
      fun K => #(K ∩ Δ) : Set ℕ).Nonempty
  · obtain ⟨K, -, hKeq⟩ := mem_image.1 (mem_coe.1 (Nat.sInf_mem h))
    rw [fm, ← hKeq]
    exact card_le_univ _
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [fm, h, Nat.sInf_empty]
    exact Nat.zero_le _

/-- The minimum never increases. -/
theorem fm_mono (hS : S₁ ⊆ S) (hSS' : S ⊆ S') (hK₀ : K₀ ∈ classes G S₁)
    (hne : (K₀ ∩ Δ).Nonempty) : fm G S' Δ K₀ ≤ fm G S Δ K₀ := by
  obtain ⟨K, hK, hKK₀, ⟨x, hx⟩, hKeq⟩ := fm_spec hS hK₀ hne
  have hsub : cls G S' x ⊆ K := by
    intro y hy
    rw [← cls_eq_of_mem hK (mem_inter.1 hx).1]
    exact mem_cls.2 (crp_mono hSS' (mem_cls.1 hy))
  rw [← hKeq]
  refine (fm_le (mem_classes.2 ⟨x, rfl⟩) (hsub.trans hKK₀)
    ⟨x, mem_inter.2 ⟨mem_cls_self, (mem_inter.1 hx).2⟩⟩).trans ?_
  exact card_le_card (inter_subset_inter_right hsub)

/-- **Halving.** If `Z ⊆ K ∩ Δ` for the minimising class `K` with `|Z| ≥ 2` and `z ∈ N₁(Z)`,
then individualising `z` at least halves the minimum. -/
theorem fm_half (_hS : S₁ ⊆ S) (_hK₀ : K₀ ∈ classes G S₁) {K Z : Finset V}
    (hK : K ∈ classes G S) (hKK₀ : K ⊆ K₀) (hKeq : #(K ∩ Δ) = fm G S Δ K₀)
    (hZ : Z ⊆ K ∩ Δ) (hZ2 : 2 ≤ #Z) {z : V} (hz : z ∈ N1 G Z) :
    2 * fm G (insert z S) Δ K₀ ≤ fm G S Δ K₀ := by
  have hz1 : #(nbhd G z ∩ Z) = 1 := by simpa [N1] using hz
  obtain ⟨z₀, hz₀⟩ := card_eq_one.1 hz1
  have hz₀Z : z₀ ∈ nbhd G z ∩ Z := by rw [hz₀]; exact mem_singleton_self z₀
  obtain ⟨z₁, hz₁Z, hz₁₀⟩ := exists_mem_ne (by omega : 1 < #Z) z₀
  have hz₁N : z₁ ∉ nbhd G z := by
    intro h
    have : z₁ ∈ nbhd G z ∩ Z := mem_inter.2 ⟨h, hz₁Z⟩
    rw [hz₀] at this
    exact hz₁₀ (mem_singleton.1 this)
  set S' := insert z S
  have hKcls : ∀ y ∈ Z, cls G S' y ⊆ K := by
    intro y hy x hx
    rw [← cls_eq_of_mem hK (mem_inter.1 (hZ hy)).1]
    exact mem_cls.2 (crp_mono (subset_insert z S) (mem_cls.1 hx))
  have hNz : Vis G S' (nbhd G z) := vis_nbhd (mem_insert_self z S)
  have hK1 : cls G S' z₀ ⊆ nbhd G z := cls_subset_of_vis hNz (mem_inter.1 hz₀Z).1
  have hK2 : Disjoint (cls G S' z₁) (nbhd G z) := by
    rw [disjoint_left]
    intro x hx hxN
    exact hz₁N ((hNz z₁ x (mem_cls.1 hx)).2 hxN)
  have hdisj : Disjoint (cls G S' z₀ ∩ Δ) (cls G S' z₁ ∩ Δ) :=
    (hK2.symm.mono_left hK1).mono inter_subset_left inter_subset_left
  have hsum : #(cls G S' z₀ ∩ Δ) + #(cls G S' z₁ ∩ Δ) ≤ #(K ∩ Δ) := by
    rw [← card_union_of_disjoint hdisj]
    refine card_le_card (union_subset ?_ ?_)
    · exact inter_subset_inter_right (hKcls z₀ (mem_inter.1 hz₀Z).2)
    · exact inter_subset_inter_right (hKcls z₁ hz₁Z)
  have h1 := fm_le (S := S') (Δ := Δ) (K₀ := K₀) (mem_classes.2 ⟨z₀, rfl⟩)
    ((hKcls z₀ (mem_inter.1 hz₀Z).2).trans hKK₀)
    ⟨z₀, mem_inter.2 ⟨mem_cls_self, (mem_inter.1 (hZ (mem_inter.1 hz₀Z).2)).2⟩⟩
  have h2 := fm_le (S := S') (Δ := Δ) (K₀ := K₀) (mem_classes.2 ⟨z₁, rfl⟩)
    ((hKcls z₁ hz₁Z).trans hKK₀) ⟨z₁, mem_inter.2 ⟨mem_cls_self, (mem_inter.1 (hZ hz₁Z)).2⟩⟩
  omega

/-- The term of the potential: `fm` if it exceeds `b`, else `0`. -/
noncomputable def tm (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (S Δ K₀ : Finset V) : ℕ :=
  if b < fm G S Δ K₀ then fm G S Δ K₀ else 0

theorem tm_le_fm (b : ℕ) : tm G b S Δ K₀ ≤ fm G S Δ K₀ := by
  unfold tm; split_ifs <;> omega

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

/-- **Averaging for one term.** -/
theorem sum_tm_le (hS : S₁ ⊆ S) (hK₀ : K₀ ∈ classes G S₁) (hne : (K₀ ∩ Δ).Nonempty) :
    ∑ z, (tm G H.b (insert z S) Δ K₀ : ℝ) ≤ n * (1 - 1 / 4096) * tm G H.b S Δ K₀ := by
  classical
  have hmono : ∀ z, fm G (insert z S) Δ K₀ ≤ fm G S Δ K₀ := fun z =>
    fm_mono hS (subset_insert z S) hK₀ hne
  by_cases hact : H.b < fm G S Δ K₀
  · obtain ⟨K, hK, hKK₀, -, hKeq⟩ := fm_spec hS hK₀ hne
    obtain ⟨Z, hZ, hZcard⟩ := exists_subset_card_eq (s := K ∩ Δ) (n := H.b) (by omega)
    have hb := H.b_ge
    have hhalf : ∀ z ∈ N1 G Z, 2 * fm G (insert z S) Δ K₀ ≤ fm G S Δ K₀ := fun z hz =>
      fm_half hS hK₀ hK hKK₀ hKeq hZ (by omega) hz
    have htm : tm G H.b S Δ K₀ = fm G S Δ K₀ := by simp [tm, hact]
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = fm G S Δ K₀ := ⟨_, rfl⟩
    have hterm : ∀ z, (tm G H.b (insert z S) Δ K₀ : ℝ) ≤ F - if z ∈ N1 G Z then F / 2 else 0 := by
      intro z
      have h1 : (tm G H.b (insert z S) Δ K₀ : ℝ) ≤ fm G (insert z S) Δ K₀ := by
        exact_mod_cast tm_le_fm H.b
      split_ifs with hz
      · have : (2 * fm G (insert z S) Δ K₀ : ℝ) ≤ fm G S Δ K₀ := by exact_mod_cast hhalf z hz
        rw [← hF] at this
        linarith
      · have : (fm G (insert z S) Δ K₀ : ℝ) ≤ fm G S Δ K₀ := by exact_mod_cast hmono z
        rw [← hF] at this
        linarith
    have hN1 : (n : ℝ) ≤ 2048 * #(N1 G Z) := by
      have h1 := H.card_N1_ge' (Z := Z) (by omega)
      rw [hZcard] at h1
      have h2 := H.n_le_db
      have : n ≤ 2048 * #(N1 G Z) := by nlinarith
      exact_mod_cast this
    have hsum : ∑ z, (F - if z ∈ N1 G Z then F / 2 else 0) = n * F - #(N1 G Z) * (F / 2) := by
      rw [sum_sub_distrib, sum_const, card_univ, H.card_eq, nsmul_eq_mul, sum_ite_mem,
        univ_inter, sum_const, nsmul_eq_mul]
    rw [htm, ← hF]
    have hF0 : (0 : ℝ) ≤ F := hF ▸ Nat.cast_nonneg _
    calc ∑ z, (tm G H.b (insert z S) Δ K₀ : ℝ) ≤ ∑ z, (F - if z ∈ N1 G Z then F / 2 else 0) :=
          sum_le_sum fun z _ => hterm z
      _ = n * F - #(N1 G Z) * (F / 2) := hsum
      _ ≤ n * (1 - 1 / 4096) * F := by nlinarith
  · have hzero : ∀ z, tm G H.b (insert z S) Δ K₀ = 0 := fun z => by
      have := hmono z
      simp only [tm]
      split_ifs <;> omega
    simp [hzero]
    have : tm G H.b S Δ K₀ = 0 := by simp only [tm]; split_ifs; omega
    simp [this]

end CmpSetting

end WLUpper
