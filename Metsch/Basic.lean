/-
# Counting common neighbours in strongly regular graphs

Elementary counting used for Metsch's theorem (`Metsch/Cliques.lean`) and for the
Koolen–Lv–Markowsky–Park theorem (`KLMP/Metsch.lean`, `KLMP/MuOne.lean`, `KLMP/Thm43.lean`).

* `bonferroni`: Bonferroni's inequality `|⋃ A_i| ≥ Σ |A_i| - Σ_{i<j} |A_i ∩ A_j|`, with uniform
  bounds;
* `card_common_of_adj`, `card_common_of_not_adj`: adjacent vertices have `λ` common neighbours,
  distinct non-adjacent ones `μ`;
* `card_closedNbhd_inter`, `card_closedNbhd_inter_inter_le`: for neighbours `y ≠ y'` of `x`, the
  sets `N[y] ∩ Γ(x)` have `λ + 1` elements and, if `y ≁ y'`, meet in at most `μ - 1` elements.
-/
import Mathlib

open Finset

namespace Metsch

/-- **Bonferroni's inequality** with uniform bounds: if `|A_i| ≥ a` and `|A_i ∩ A_j| ≤ b` for
`i ≠ j` in `s`, then `|⋃ A_i| ≥ p a - p (p - 1) b / 2` for `p = |s|`. -/
theorem bonferroni {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (A : ι → Finset α) {a b : ℕ} (ha : ∀ i ∈ s, a ≤ #(A i))
    (hb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → #(A i ∩ A j) ≤ b) :
    2 * #s * a + #s * b ≤ 2 * #(s.biUnion A) + #s * #s * b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih' := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj j' hj' => hb j (mem_insert_of_mem hj) j' (mem_insert_of_mem hj'))
    rw [card_insert_of_notMem hi, biUnion_insert]
    have hu := card_union_add_card_inter (A i) (s.biUnion A)
    have hint : #(A i ∩ s.biUnion A) ≤ #s * b := by
      rw [inter_biUnion]
      calc _ ≤ ∑ j ∈ s, #(A i ∩ A j) := card_biUnion_le
        _ ≤ ∑ _j ∈ s, b := sum_le_sum fun j hj =>
            hb i (mem_insert_self _ _) j (mem_insert_of_mem hj) fun h => hi (h ▸ hj)
        _ = #s * b := by rw [sum_const, smul_eq_mul]
    have hai := ha i (mem_insert_self _ _)
    nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-! ### Common neighbours -/

omit [DecidableEq V] in
/-- Two distinct non-adjacent vertices have `μ` common neighbours. -/
theorem card_common_of_not_adj (h : G.IsSRGWith n k ℓ μ) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) : #(univ.filter fun z => G.Adj v z ∧ G.Adj w z) = μ := by
  rw [← h.of_not_adj hvw hadj, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by
    simp [SimpleGraph.mem_commonNeighbors])

omit [DecidableEq V] in
/-- Two adjacent vertices have `λ` common neighbours. -/
theorem card_common_of_adj (h : G.IsSRGWith n k ℓ μ) {v w : V} (hadj : G.Adj v w) :
    #(univ.filter fun z => G.Adj v z ∧ G.Adj w z) = ℓ := by
  rw [← h.of_adj v w hadj, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by
    simp [SimpleGraph.mem_commonNeighbors])

/-! ### Closed neighbourhoods inside a neighbourhood -/

/-- For a neighbour `y` of `x`, the set `N[y] ∩ Γ(x)` (`y` and its neighbours in `Γ(x)`) has
`λ + 1` elements. -/
theorem card_closedNbhd_inter (h : G.IsSRGWith n k ℓ μ) {x y : V} (hxy : G.Adj x y) :
    #((G.neighborFinset x).filter fun z => z = y ∨ G.Adj y z) = ℓ + 1 := by
  have : (G.neighborFinset x).filter (fun z => z = y ∨ G.Adj y z) =
      insert y (univ.filter fun z => G.Adj x z ∧ G.Adj y z) := by
    ext z
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert, mem_univ, true_and]
    constructor
    · rintro ⟨hxz, rfl | hyz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxz, hyz⟩
    · rintro (rfl | ⟨hxz, hyz⟩)
      · exact ⟨hxy, Or.inl rfl⟩
      · exact ⟨hxz, Or.inr hyz⟩
  rw [this, card_insert_of_notMem (by simp), card_common_of_adj h hxy]

/-- For distinct non-adjacent neighbours `y, y'` of `x`, the sets `N[y] ∩ Γ(x)` and
`N[y'] ∩ Γ(x)` meet in at most `μ - 1` elements: common neighbours of `y` and `y'` other than
`x`. -/
theorem card_closedNbhd_inter_inter_le (h : G.IsSRGWith n k ℓ μ) {x y y' : V} (hxy : G.Adj x y)
    (hxy' : G.Adj x y') (hyy' : y ≠ y') (hadj : ¬ G.Adj y y') :
    #(((G.neighborFinset x).filter fun z => z = y ∨ G.Adj y z) ∩
      ((G.neighborFinset x).filter fun z => z = y' ∨ G.Adj y' z)) ≤ μ - 1 := by
  have hsub : (((G.neighborFinset x).filter fun z => z = y ∨ G.Adj y z) ∩
      ((G.neighborFinset x).filter fun z => z = y' ∨ G.Adj y' z)) ⊆
      (univ.filter fun z => G.Adj y z ∧ G.Adj y' z).erase x := by
    intro z hz
    simp only [mem_inter, mem_filter, SimpleGraph.mem_neighborFinset] at hz
    obtain ⟨⟨hxz, hz1⟩, -, hz2⟩ := hz
    refine mem_erase.2 ⟨fun h => by subst h; exact G.irrefl hxz, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩
    · rcases hz1 with rfl | h1
      · rcases hz2 with h2 | h2
        · exact absurd h2 hyy'
        · exact absurd h2.symm hadj
      · exact h1
    · rcases hz2 with rfl | h2
      · rcases hz1 with h1 | h1
        · exact absurd h1.symm hyy'
        · exact absurd h1 hadj
      · exact h2
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hxy.symm, hxy'.symm⟩),
    card_common_of_not_adj h hyy' hadj]

end Metsch
