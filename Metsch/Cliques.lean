/-
# Large cliques through every edge

Let `G` be a strongly regular graph with parameters `(n, k, λ, μ)`, `μ ≥ 1`, and let `σ ≥ 1` with

  (A) `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)`,
  (B) `λ + 1 > (μ - 1)(2σ - 1)`.

* `card_coclique_le` (from (A)): a neighbourhood `Γ(x)` contains at most `σ` pairwise
  non-adjacent vertices. For `σ + 1` of them, the sets `N[y_i] ∩ Γ(x)` have `λ + 1` elements and
  pairwise intersections of size at most `μ - 1`, so Bonferroni's inequality gives
  `k ≥ (σ + 1)(λ + 1) - C(σ + 1, 2)(μ - 1)`.
* `exists_large_clique` (from (A) and (B)): every edge `xy` lies in a clique with at least
  `λ + 2 - (μ - 1)(σ - 1)` vertices. Let `C = Γ(x) ∩ Γ(y)` (`λ` vertices),
  `D = Γ(x) \ N[y]`, and let `W ⊆ D` be a maximal set of pairwise non-adjacent vertices; with `y`
  it is pairwise non-adjacent in `Γ(x)`, so `|W| ≤ σ - 1`. Let `K ⊆ C` be the vertices with no
  neighbour in `W`.
  - A vertex `w ∈ W` has at most `μ - 1` neighbours in `C` (common neighbours of `y ≁ w` other
    than `x`), so `|K| ≥ λ - |W| (μ - 1)`.
  - A vertex `u ∈ K` has `λ` neighbours in `Γ(x)`: `y`, some in `C`, and some in `D`. Each of the
    latter lies outside `W` and so is adjacent to some `w ∈ W` (maximality): it is a common
    neighbour of `u ≁ w` other than `x`. Hence `u` has at least `λ - 1 - |W| (μ - 1)` neighbours
    in `C`.
  - Two non-adjacent `u, u' ∈ K` would then have at least `λ - 2|W|(μ - 1)` common neighbours in
    `C`, and also `x` and `y`: so `μ ≥ λ + 2 - 2(σ - 1)(μ - 1)`, against (B).
  So `K` is a clique, and `K ∪ {x, y}` is the required clique.
-/
import Metsch.Basic

open Finset

namespace Metsch

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- **Claw bound.** Under (A), a neighbourhood contains at most `σ` pairwise non-adjacent
vertices. -/
theorem card_coclique_le (h : G.IsSRGWith n k ℓ μ) {σ : ℕ}
    (h1 : (μ - 1) * (σ * (σ + 1)) + 2 * k < 2 * ((σ + 1) * (ℓ + 1))) {x : V} {T : Finset V}
    (hT : ∀ y ∈ T, G.Adj x y) (hTc : ∀ y ∈ T, ∀ y' ∈ T, y ≠ y' → ¬ G.Adj y y') : #T ≤ σ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T', hT'T, hT'c⟩ := exists_subset_card_eq (show σ + 1 ≤ #T by omega)
  have hb := bonferroni T' (fun y => (G.neighborFinset x).filter fun z => z = y ∨ G.Adj y z)
    (a := ℓ + 1) (b := μ - 1) (fun y hy => (card_closedNbhd_inter h (hT y (hT'T hy))).ge)
    fun y hy y' hy' hyy' => card_closedNbhd_inter_inter_le h (hT y (hT'T hy)) (hT y' (hT'T hy'))
      hyy' (hTc y (hT'T hy) y' (hT'T hy') hyy')
  have hU : #(T'.biUnion fun y => (G.neighborFinset x).filter fun z => z = y ∨ G.Adj y z) ≤ k := by
    rw [← h.regular.degree_eq x, ← G.card_neighborFinset_eq_degree]
    exact card_le_card (biUnion_subset.2 fun y _ => filter_subset _ _)
  rw [hT'c] at hb
  nlinarith

/-- **Large cliques.** Under (A) and (B), every edge `xy` lies in a clique with at least
`λ + 2 - (μ - 1)(σ - 1)` vertices. -/
theorem exists_large_clique (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) {σ : ℕ} (hσ : 1 ≤ σ)
    (h1 : (μ - 1) * (σ * (σ + 1)) + 2 * k < 2 * ((σ + 1) * (ℓ + 1)))
    (h2 : (μ - 1) * (2 * σ - 1) < ℓ + 1) {x y : V} (hxy : G.Adj x y) :
    ∃ C : Finset V, G.IsClique (C : Set V) ∧ x ∈ C ∧ y ∈ C ∧
      ℓ + 2 ≤ #C + (μ - 1) * (σ - 1) := by
  -- the common neighbours `Cxy` of `x` and `y`, and `D = Γ(x) \ N[y]`
  set Cxy := univ.filter fun z => G.Adj x z ∧ G.Adj y z with hCxy
  set D := univ.filter fun z => G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z with hD
  have hCc : #Cxy = ℓ := card_common_of_adj h hxy
  have hxC : x ∉ Cxy := by simp [hCxy]
  have hyC : y ∉ Cxy := by simp [hCxy]
  -- a maximal set `W ⊆ D` of pairwise non-adjacent vertices
  obtain ⟨W, hWmem, hWmax⟩ := exists_max_image
    (D.powerset.filter fun W => ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hWD, hWc⟩ := mem_filter.1 hWmem
  rw [mem_powerset] at hWD
  have hWD' : ∀ w ∈ W, G.Adj x w ∧ w ≠ y ∧ ¬ G.Adj y w := fun w hw => by
    have := hWD hw; rw [hD, mem_filter] at this; exact this.2
  have hmaxW : ∀ z ∈ D, z ∉ W → ∃ w ∈ W, G.Adj z w := by
    intro z hz hzW
    by_contra hcon
    push Not at hcon
    have := hWmax (insert z W) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hz hWD), by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hcon b hb'
      · exact fun h' => hcon a ha' h'.symm
      · exact hWc a ha' b hb' hab⟩)
    rw [card_insert_of_notMem hzW] at this
    omega
  -- `|W| ≤ σ - 1`: `W ∪ {y}` is pairwise non-adjacent in `Γ(x)`
  have hyW : y ∉ W := fun hy => (hWD' y hy).2.1 rfl
  have hWσ : #W + 1 ≤ σ := by
    have := card_coclique_le h h1 (x := x) (T := insert y W) (fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact hxy
      · exact (hWD' z hz).1) (by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact (hWD' b hb').2.2
      · exact fun h' => (hWD' a ha').2.2 h'.symm
      · exact hWc a ha' b hb' hab)
    rwa [card_insert_of_notMem hyW] at this
  -- each `w ∈ W` has at most `μ - 1` neighbours in `Cxy`
  have hWnb : ∀ w ∈ W, #(Cxy.filter (G.Adj w)) ≤ μ - 1 := by
    intro w hw
    obtain ⟨hxw, hwy, hyw⟩ := hWD' w hw
    have hsub : Cxy.filter (G.Adj w) ⊆
        (univ.filter fun z => G.Adj y z ∧ G.Adj w z).erase x := by
      intro z hz
      obtain ⟨hzC, hwz⟩ := mem_filter.1 hz
      exact mem_erase.2 ⟨fun hzx => hxC (hzx ▸ hzC),
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hzC).2.2, hwz⟩⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hxy.symm, hxw.symm⟩),
      card_common_of_not_adj h (Ne.symm hwy) hyw]
  -- each `u ∈ Cxy` with no neighbour in `W` has at most `|W| (μ - 1)` neighbours in `D`
  have hDnb : ∀ u ∈ Cxy, (∀ w ∈ W, ¬ G.Adj u w) → #(D.filter (G.Adj u)) ≤ #W * (μ - 1) := by
    intro u hu huW
    obtain ⟨hxu, hyu⟩ := (mem_filter.1 hu).2
    have hsub : D.filter (G.Adj u) ⊆
        W.biUnion fun w => (univ.filter fun z => G.Adj u z ∧ G.Adj w z).erase x := by
      intro z hz
      obtain ⟨hzD, huz⟩ := mem_filter.1 hz
      have hzW : z ∉ W := fun hzW => huW z hzW huz
      obtain ⟨w, hw, hzw⟩ := hmaxW z hzD hzW
      have hxz : G.Adj x z := (mem_filter.1 hzD).2.1
      exact mem_biUnion.2 ⟨w, hw, mem_erase.2 ⟨fun hzx => by subst hzx; exact G.irrefl hxz,
        mem_filter.2 ⟨mem_univ _, huz, hzw.symm⟩⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ w ∈ W, #((univ.filter fun z => G.Adj u z ∧ G.Adj w z).erase x)
        ≤ ∑ _w ∈ W, (μ - 1) := sum_le_sum fun w hw => by
          obtain ⟨hxw, hwy, hyw⟩ := hWD' w hw
          have huw : u ≠ w := fun h' => hyw (h' ▸ hyu)
          rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, hxu.symm, hxw.symm⟩),
            card_common_of_not_adj h huw (huW w hw)]
      _ = #W * (μ - 1) := by rw [sum_const, smul_eq_mul]
  -- so it has at least `λ - 1 - |W| (μ - 1)` neighbours in `Cxy`
  have hCnb : ∀ u ∈ Cxy, (∀ w ∈ W, ¬ G.Adj u w) →
      ℓ ≤ 1 + #(Cxy.filter (G.Adj u)) + #W * (μ - 1) := by
    intro u hu huW
    obtain ⟨hxu, hyu⟩ := (mem_filter.1 hu).2
    have hsub : (univ.filter fun z => G.Adj x z ∧ G.Adj u z) ⊆
        insert y (Cxy.filter (G.Adj u) ∪ D.filter (G.Adj u)) := by
      intro z hz
      obtain ⟨hxz, huz⟩ := (mem_filter.1 hz).2
      by_cases hzy : z = y
      · exact hzy ▸ mem_insert_self _ _
      refine mem_insert_of_mem (mem_union.2 ?_)
      by_cases hyz : G.Adj y z
      · exact Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hxz, hyz⟩, huz⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hxz, hzy, hyz⟩, huz⟩)
    have h1' := card_le_card hsub
    rw [card_common_of_adj h hxu] at h1'
    have h2' := (card_insert_le _ _).trans' h1'
    have h3' := card_union_le (Cxy.filter (G.Adj u)) (D.filter (G.Adj u))
    have h4' := hDnb u hu huW
    omega
  -- the clique `K`
  set K := Cxy.filter fun u => ∀ w ∈ W, ¬ G.Adj u w with hK
  have hKC : K ⊆ Cxy := filter_subset _ _
  have hKcard : ℓ ≤ #K + #W * (μ - 1) := by
    have hsplit := card_filter_add_card_filter_not (s := Cxy)
      (fun u => ∀ w ∈ W, ¬ G.Adj u w)
    have hbad : #(Cxy.filter fun u => ¬ ∀ w ∈ W, ¬ G.Adj u w) ≤ #W * (μ - 1) := by
      have hsub : (Cxy.filter fun u => ¬ ∀ w ∈ W, ¬ G.Adj u w) ⊆
          W.biUnion fun w => Cxy.filter (G.Adj w) := by
        intro u hu
        obtain ⟨huC, hu'⟩ := mem_filter.1 hu
        push Not at hu'
        obtain ⟨w, hw, huw⟩ := hu'
        exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨huC, huw.symm⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ w ∈ W, #(Cxy.filter (G.Adj w)) ≤ ∑ _w ∈ W, (μ - 1) := sum_le_sum hWnb
        _ = #W * (μ - 1) := by rw [sum_const, smul_eq_mul]
    rw [← hK] at hsplit
    omega
  have hWμ : #W * (μ - 1) ≤ (μ - 1) * (σ - 1) := by
    rw [mul_comm (μ - 1)]; exact Nat.mul_le_mul_right _ (by omega)
  have hKcl : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → G.Adj u u' := by
    intro u hu u' hu' huu'
    by_contra hnadj
    obtain ⟨huC, huW⟩ := mem_filter.1 hu
    obtain ⟨hu'C, hu'W⟩ := mem_filter.1 hu'
    have hnu := hCnb u huC huW
    have hnu' := hCnb u' hu'C hu'W
    -- the neighbourhoods of `u` and `u'` in `Cxy` lie in `Cxy \ {u, u'}`
    have hU : #(Cxy.filter (G.Adj u) ∪ Cxy.filter (G.Adj u')) + 2 ≤ ℓ := by
      have hsub : Cxy.filter (G.Adj u) ∪ Cxy.filter (G.Adj u') ⊆ (Cxy.erase u).erase u' := by
        intro z hz
        rcases mem_union.1 hz with hz | hz <;> obtain ⟨hzC, hz'⟩ := mem_filter.1 hz
        · exact mem_erase.2 ⟨fun h' => hnadj (h' ▸ hz'),
            mem_erase.2 ⟨fun h' => by subst h'; exact G.irrefl hz', hzC⟩⟩
        · exact mem_erase.2 ⟨fun h' => by subst h'; exact G.irrefl hz',
            mem_erase.2 ⟨fun h' => hnadj (h' ▸ hz').symm, hzC⟩⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm huu', hu'C⟩), card_erase_of_mem huC,
        hCc] at this
      have : 2 ≤ ℓ := by
        have : 2 ≤ #Cxy := one_lt_card.2 ⟨u, huC, u', hu'C, huu'⟩
        omega
      omega
    have hI := card_union_add_card_inter (Cxy.filter (G.Adj u)) (Cxy.filter (G.Adj u'))
    -- their common neighbours include `x`, `y` and the common neighbours in `Cxy`
    have hcom : #(Cxy.filter (G.Adj u) ∩ Cxy.filter (G.Adj u')) + 2 ≤ μ := by
      have hsub : insert x (insert y (Cxy.filter (G.Adj u) ∩ Cxy.filter (G.Adj u'))) ⊆
          univ.filter fun z => G.Adj u z ∧ G.Adj u' z := by
        intro z hz
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases mem_insert.1 hz with rfl | hz
        · exact ⟨(mem_filter.1 huC).2.1.symm, (mem_filter.1 hu'C).2.1.symm⟩
        rcases mem_insert.1 hz with rfl | hz
        · exact ⟨(mem_filter.1 huC).2.2.symm, (mem_filter.1 hu'C).2.2.symm⟩
        obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
        exact ⟨(mem_filter.1 hz1).2, (mem_filter.1 hz2).2⟩
      have := card_le_card hsub
      rw [card_common_of_not_adj h huu' hnadj, card_insert_of_notMem, card_insert_of_notMem]
        at this
      · exact this
      · exact fun hy => hyC (mem_filter.1 (mem_inter.1 hy).1).1
      · rw [mem_insert, not_or]
        exact ⟨G.ne_of_adj hxy, fun hx => hxC (mem_filter.1 (mem_inter.1 hx).1).1⟩
    have hσ2 : (μ - 1) * (2 * σ - 1) = 2 * ((μ - 1) * (σ - 1)) + (μ - 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, σ = s + 1 := ⟨σ - 1, by omega⟩
      rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, Nat.add_sub_cancel]
      ring
    omega
  -- the clique `K ∪ {x, y}`
  have hxK : x ∉ insert y K := by
    rw [mem_insert, not_or]
    exact ⟨G.ne_of_adj hxy, fun hx => hxC (hKC hx)⟩
  have hyK : y ∉ K := fun hy => hyC (hKC hy)
  refine ⟨insert x (insert y K), ?_, mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_self _ _), ?_⟩
  · rw [coe_insert, coe_insert, SimpleGraph.isClique_insert, SimpleGraph.isClique_insert]
    refine ⟨⟨fun u hu u' hu' huu' => hKcl u hu u' hu' huu', fun u hu _ => ?_⟩, fun u hu _ => ?_⟩
    · exact (mem_filter.1 (hKC hu)).2.2
    · rcases hu with rfl | hu
      · exact hxy
      · exact (mem_filter.1 (hKC hu)).2.1
  · rw [card_insert_of_notMem hxK, card_insert_of_notMem hyK]
    omega

end Metsch
