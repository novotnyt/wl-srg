import SRGLogUpperBound.Separation

open Finset Function

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- If the vertices of `W` have pairwise distinct colours, at least `2|W| - n` vertices are
singletons. -/
theorem card_sing_ge {C : Type*} {ψ : V → C} {W : Finset V}
    (hW : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → ψ v ≠ ψ w) :
    2 * #W ≤ Fintype.card V + #(univ.filter fun v => ∀ w, ψ v = ψ w → w = v) := by
  classical
  set Sg := univ.filter fun v => ∀ w, ψ v = ψ w → w = v
  have hmate : ∀ v ∈ W \ Sg, ∃ w, ψ v = ψ w ∧ w ≠ v := by
    intro v hv
    by_contra h
    push Not at h
    exact (mem_sdiff.1 hv).2 (mem_filter.2 ⟨mem_univ _, h⟩)
  choose f hf using fun v (hv : v ∈ W \ Sg) => hmate v hv
  have h1 : #(W \ Sg) ≤ #(univ \ W) := by
    refine card_le_card_of_injOn (fun v => if hv : v ∈ W \ Sg then f v hv else v)
      (fun v hv => ?_) (fun v hv v' hv' h => ?_)
    · simp only [mem_coe] at hv
      simp only [hv, dite_true, mem_coe, mem_sdiff, mem_univ, true_and]
      intro hw
      exact hW v (mem_sdiff.1 hv).1 _ hw (hf v hv).2.symm (hf v hv).1
    · simp only [mem_coe] at hv hv'
      simp only [hv, hv', dite_true] at h
      by_contra hne
      exact hW v (mem_sdiff.1 hv).1 v' (mem_sdiff.1 hv').1 hne
        ((hf v hv).1.trans (h ▸ (hf v' hv').1.symm))
  have h2 := card_sdiff_add_card_inter W Sg
  have h3 : #(univ \ W) = Fintype.card V - #W := by
    rw [card_sdiff_of_subset (subset_univ W), card_univ]
  have h4 := card_le_card (inter_subset_right (s₁ := W) (s₂ := Sg))
  have h5 := card_le_univ W
  omega

end WLUpper
