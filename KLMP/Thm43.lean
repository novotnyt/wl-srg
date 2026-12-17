/-
# Theorem 4.3 of Koolen–Lv–Markowsky–Park: every vertex is a Delsarte vertex

Let `Lns` be a line system of `G` whose lines are maximal cliques with at least `c ≥ σ(μ - 1) + 2`
points, and every vertex on at most `σ` lines. Suppose `k = m s`, `μ = m α` with `α ≥ 1`, so that
`λ + 1 = s + (m - 1)(α - 1)`. A line `C` is *Delsarte* if `m (|C| - 1) = k`, i.e. `|C| = s + 1`.
Write `W` for the set of non-Delsarte vertices (`τ(x) > m`). Fix `δ` with `2 ≤ δ ≤ m`.

* `case1`: there is no `x ∈ W` on at least `m - δ + 1` Delsarte lines, provided
  `p (p - 1)(μ - 1) < 2 s (p + 1 - δ)` for `δ ≤ p ≤ σ - m + δ - 1`. Indeed, take `m - δ + 1`
  Delsarte lines through `x` and let `p = τ(x) - (m - δ + 1)` be the number of the remaining lines;
  then `p ≥ δ`. The remaining lines cover a set `T ⊆ Γ(x)` of size `(δ - 1) s`. Choose pairwise
  non-adjacent `y_D ≠ x` on them (`exists_nonadj_choice`). Each `N[y_D] ∩ T` has at least `s`
  points, since `y_D` has exactly `α - 1` neighbours on each chosen Delsarte line besides `x`, and
  two of these sets share at most `μ - 1` points. Bonferroni's inequality gives
  `2 s (p + 1 - δ) ≤ p (p - 1)(μ - 1)`.
  (The paper chooses the `y_D` arbitrarily, but then two of the sets can share up to `λ` points.)
* `case2`: if every `x ∈ W` lies on at most `m - δ` Delsarte lines and `δ (δ - 1) ≥ m`, then
  `W = ∅`. Indeed, every `x ∈ W` has at least `δ s` neighbours in `W`, as its neighbours that are
  Delsarte vertices lie on Delsarte lines through `x`. Counting the vertices of `W` at distance `1`
  and `2` from some `x₀ ∈ W` gives `μ |W| ≥ X := μ + μ δ s + δ s (δ s - λ - 1)`. By Lemma 3.2,
  `c |W| ≤ c |Lns| ≤ σ n`, and `μ n = Y := μ + k μ + k (k - λ - 1)`. But `(μ - 1) X ≥ Y`.
* `all_delsarte` (**Theorem 4.3**): both cases together give `τ(x) = m` for every `x`.
-/
import KLMP.Metsch

open Finset

namespace KLMP

open Metsch

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

namespace IsLineSystem

variable {Lns : Finset (Finset V)} {θ : ℝ} {m : ℕ}

variable (Lns) in
/-- The Delsarte lines through `x`: the lines `C ∋ x` with `m (|C| - 1) = k`. -/
def delsLines (m k : ℕ) (x : V) : Finset (Finset V) :=
  Lns.filter fun C => x ∈ C ∧ m * (#C - 1) = k

omit [Fintype V] in
theorem delsLines_subset (m k : ℕ) (x : V) : delsLines Lns m k x ⊆ Lns.filter (x ∈ ·) :=
  fun _ hC => mem_filter.2 ⟨(mem_filter.1 hC).1, (mem_filter.1 hC).2.1⟩

omit [Fintype V] in
theorem card_sub_one_of_mem_delsLines (hm : 0 < m) {s : ℕ} (hks : k = m * s) {x : V}
    {C : Finset V} (hC : C ∈ delsLines Lns m k x) : #C - 1 = s :=
  Nat.eq_of_mul_eq_mul_left hm ((mem_filter.1 hC).2.2.trans hks)

omit [Fintype V] [DecidableRel G.Adj] in
theorem card_biUnion_erase (hL : IsLineSystem G Lns) {x : V} {𝒮 : Finset (Finset V)}
    (h𝒮 : 𝒮 ⊆ Lns.filter (x ∈ ·)) :
    #(𝒮.biUnion fun C => C.erase x) = ∑ C ∈ 𝒮, (#C - 1) := by
  rw [card_biUnion ((hL.pairwiseDisjoint_erase x).subset (coe_subset.2 h𝒮))]
  exact sum_congr rfl fun C hC => card_erase_of_mem (mem_filter.1 (h𝒮 hC)).2

omit [Fintype V] [DecidableRel G.Adj] in
theorem card_biUnion_erase_dels (hL : IsLineSystem G Lns) (hm : 0 < m) {s : ℕ}
    (hks : k = m * s) {x : V} {𝒞 : Finset (Finset V)} (h𝒞 : 𝒞 ⊆ delsLines Lns m k x) :
    #(𝒞.biUnion fun C => C.erase x) = #𝒞 * s := by
  rw [hL.card_biUnion_erase (h𝒞.trans (delsLines_subset m k x)),
    sum_congr rfl fun C hC => card_sub_one_of_mem_delsLines hm hks (h𝒞 hC), sum_const,
    smul_eq_mul]

/-- Lines through a Delsarte vertex are Delsarte, in `ℕ`. -/
theorem delsarte_nat (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {x : V} (hτ : tau Lns x ≤ m) {C : Finset V} (hC : C ∈ Lns) (hx : x ∈ C) :
    m * (#C - 1) = k := by
  have := hL.delsarte_of_tau_le h hG hμ hθ hm hθm hk hτ hC hx
  rw [← Nat.cast_one, ← Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at this
  exact_mod_cast this

/-- The neighbours of `x` that are Delsarte vertices lie on Delsarte lines through `x`. -/
theorem card_nbr_delsarte_le (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {s : ℕ} (hks : k = m * s) (x : V) :
    #((G.neighborFinset x).filter fun y => tau Lns y = m) ≤ #(delsLines Lns m k x) * s := by
  have hsub : (G.neighborFinset x).filter (fun y => tau Lns y = m) ⊆
      (delsLines Lns m k x).biUnion fun C => C.erase x := by
    intro y hy
    obtain ⟨hxy, hy⟩ := mem_filter.1 hy
    rw [SimpleGraph.mem_neighborFinset] at hxy
    obtain ⟨C, hC, hxC, hyC⟩ := hL.exists_mem hxy
    exact mem_biUnion.2 ⟨C, mem_filter.2 ⟨hC, hxC, hL.delsarte_nat h hG hμ hθ hm hθm hk hy.le hC
      hyC⟩, mem_erase.2 ⟨hxy.ne.symm, hyC⟩⟩
  exact (card_le_card hsub).trans (hL.card_biUnion_erase_dels hm hks subset_rfl).le

/-- A vertex on at most `m - δ` Delsarte lines has at least `δ s` neighbours that are not Delsarte
vertices. -/
theorem le_card_nbr_nondelsarte (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {s δ : ℕ} (hks : k = m * s) (hδm : δ ≤ m) {x : V} (hx : #(delsLines Lns m k x) ≤ m - δ) :
    δ * s ≤ #((G.neighborFinset x).filter fun y => tau Lns y ≠ m) := by
  have h1 := card_filter_add_card_filter_not (s := G.neighborFinset x) (fun y => tau Lns y ≠ m)
  have h2 := hL.card_nbr_delsarte_le h hG hμ hθ hm hθm hk hks x
  rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq] at h1
  simp only [not_not] at h1
  have h3 : #(delsLines Lns m k x) * s ≤ (m - δ) * s := Nat.mul_le_mul_right s hx
  have h4 : (m - δ) * s + δ * s = m * s := by rw [← add_mul, Nat.sub_add_cancel hδm]
  linarith

/-! ### Case 1 -/

/-- **Case 1** of Theorem 4.3. -/
theorem case1 (hL : IsLineSystem G Lns) (hmax : ∀ C ∈ Lns, IsMaxClique G C)
    (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 2 ≤ m)
    (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k) {σ c : ℕ}
    (hc : σ * (μ - 1) + 2 ≤ c) (hcC : ∀ C ∈ Lns, c ≤ #C) (hσ : ∀ x, tau Lns x ≤ σ)
    {s α δ : ℕ} (hks : k = m * s) (hα : μ = m * α) (hℓ : ℓ + 1 = s + (m - 1) * (α - 1))
    (hδ2 : 2 ≤ δ) (hδm : δ ≤ m)
    (hcase1 : ∀ p, δ ≤ p → p + m + 1 ≤ σ + δ →
      p * p * (μ - 1) + 2 * s * δ < 2 * s * (p + 1) + p * (μ - 1))
    {x : V} (hx : tau Lns x ≠ m) (hxD : m - δ + 1 ≤ #(delsLines Lns m k x)) : False := by
  have hm0 : 0 < m := by omega
  have hτx : m + 1 ≤ tau Lns x :=
    lt_of_le_of_ne (hL.le_tau h hG hμ hθ hm0 hθm hk hk0 x) (Ne.symm hx)
  obtain ⟨𝒞, h𝒞sub, h𝒞card⟩ := exists_subset_card_eq hxD
  have h𝒞L : 𝒞 ⊆ Lns.filter (x ∈ ·) := h𝒞sub.trans (delsLines_subset m k x)
  set 𝒟 := Lns.filter (x ∈ ·) \ 𝒞 with h𝒟def
  have h𝒟card : #𝒟 + (m - δ + 1) = tau Lns x := by
    rw [card_sdiff_of_subset h𝒞L, h𝒞card]
    have : #𝒞 ≤ #(Lns.filter (x ∈ ·)) := card_le_card h𝒞L
    rw [h𝒞card] at this
    unfold tau
    omega
  have hp1 : δ ≤ #𝒟 := by omega
  have hp2 : #𝒟 + m + 1 ≤ σ + δ := by have := hσ x; omega
  have h𝒟 : ∀ D ∈ 𝒟, D ∈ Lns ∧ x ∈ D := fun D hD => mem_filter.1 (mem_sdiff.1 hD).1
  obtain ⟨f, hf1, hf2⟩ := exists_nonadj_choice hL hmax h 𝒟 h𝒟 fun D hD => by
    have := hcC D (h𝒟 D hD).1
    have hp : #𝒟 ≤ σ := by have := hσ x; omega
    calc (#𝒟 - 1) * (μ - 1) ≤ σ * (μ - 1) := Nat.mul_le_mul_right _ (by omega)
      _ < #D - 1 := by omega
  have hxf : ∀ D ∈ 𝒟, G.Adj x (f D) := fun D hD =>
    hL.adj (h𝒟 D hD).1 (h𝒟 D hD).2 (hf1 D hD).1 (hf1 D hD).2.symm
  -- `f D` lies on no chosen Delsarte line
  have hf𝒞 : ∀ D ∈ 𝒟, ∀ C ∈ 𝒞, f D ∉ C := fun D hD C hC hfC => by
    have hCL := mem_filter.1 (h𝒞L hC)
    have heq := hL.eq_of_mem (h𝒟 D hD).1 hCL.1 (hf1 D hD).2.symm (h𝒟 D hD).2 (hf1 D hD).1 hCL.2
      hfC
    exact (mem_sdiff.1 hD).2 (by rw [heq]; exact hC)
  -- `T`: the points other than `x` on the remaining lines; `|T| = (δ - 1) s`
  set T := 𝒟.biUnion fun D => D.erase x with hTdef
  have hT : #T + (m - δ + 1) * s = k := by
    have e1 := hL.card_biUnion_erase (𝒮 := 𝒟) sdiff_subset
    have e2 := hL.sum_card_sub_one h x
    have e3 : ∑ C ∈ 𝒟, (#C - 1) + ∑ C ∈ 𝒞, (#C - 1) =
        ∑ C ∈ Lns.filter (x ∈ ·), (#C - 1) := sum_sdiff h𝒞L
    have e4 : ∑ C ∈ 𝒞, (#C - 1) = (m - δ + 1) * s := by
      rw [sum_congr rfl fun C hC => card_sub_one_of_mem_delsLines hm0 hks (h𝒞sub hC), sum_const,
        smul_eq_mul, h𝒞card]
    rw [e1]
    omega
  have hTΓ : T ⊆ G.neighborFinset x := by
    rw [hL.neighborFinset_eq_biUnion x]
    exact biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  have hΓ : G.neighborFinset x ⊆ T ∪ 𝒞.biUnion fun C => C.erase x := by
    intro z hz
    rw [hL.neighborFinset_eq_biUnion x] at hz
    obtain ⟨C, hC, hzC⟩ := mem_biUnion.1 hz
    by_cases hC𝒞 : C ∈ 𝒞
    · exact mem_union_right _ (mem_biUnion.2 ⟨C, hC𝒞, hzC⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨C, mem_sdiff.2 ⟨hC, hC𝒞⟩, hzC⟩)
  -- the sets `A_D = N[f D] ∩ T`
  have hA : ∀ D ∈ 𝒟, s ≤ #(T.filter fun z => z = f D ∨ G.Adj (f D) z) := by
    intro D hD
    have hCα : ∀ C ∈ 𝒞, #((C.erase x).filter (G.Adj (f D))) ≤ α - 1 := by
      intro C hC
      have hCL := mem_filter.1 (h𝒞L hC)
      have hCd : (m : ℝ) * ((#C : ℝ) - 1) = k := by
        have := (mem_filter.1 (h𝒞sub hC)).2.2
        rw [← this, Nat.cast_mul, Nat.cast_sub (card_pos.2 ⟨x, hCL.2⟩), Nat.cast_one]
      have := card_filter_adj_of_delsarte h hG hμ (m := (m : ℝ)) (by exact_mod_cast hm0) hθm hk
        (hL.isClique C hCL.1) hCd ⟨x, hCL.2⟩ (hf𝒞 D hD C hC)
      rw [hα] at this
      have hcα : #(C.filter (G.Adj (f D))) = α :=
        Nat.eq_of_mul_eq_mul_left hm0 (by exact_mod_cast this)
      have hsub : (C.erase x).filter (G.Adj (f D)) = (C.filter (G.Adj (f D))).erase x := by
        ext u; simp [and_assoc]
      rw [hsub, card_erase_of_mem (mem_filter.2 ⟨hCL.2, (hxf D hD).symm⟩), hcα]
    have hsub : (G.neighborFinset x).filter (fun z => z = f D ∨ G.Adj (f D) z) ⊆
        (T.filter fun z => z = f D ∨ G.Adj (f D) z) ∪
          𝒞.biUnion fun C => (C.erase x).filter (G.Adj (f D)) := by
      intro z hz
      obtain ⟨hzx, hz⟩ := mem_filter.1 hz
      rcases mem_union.1 (hΓ hzx) with hzT | hzC
      · exact mem_union_left _ (mem_filter.2 ⟨hzT, hz⟩)
      · obtain ⟨C, hC, hzC⟩ := mem_biUnion.1 hzC
        refine mem_union_right _ (mem_biUnion.2 ⟨C, hC, mem_filter.2 ⟨hzC, ?_⟩⟩)
        rcases hz with rfl | hz
        · exact absurd (mem_erase.1 hzC).2 (hf𝒞 D hD C hC)
        · exact hz
    have h1 := card_le_card hsub
    have h2 := Finset.card_union_le (T.filter fun z => z = f D ∨ G.Adj (f D) z)
      (𝒞.biUnion fun C => (C.erase x).filter (G.Adj (f D)))
    have h3 : #(𝒞.biUnion fun C => (C.erase x).filter (G.Adj (f D))) ≤ #𝒞 * (α - 1) := by
      refine card_biUnion_le.trans ?_
      calc ∑ C ∈ 𝒞, #((C.erase x).filter (G.Adj (f D))) ≤ ∑ _C ∈ 𝒞, (α - 1) := sum_le_sum hCα
        _ = #𝒞 * (α - 1) := by rw [sum_const, smul_eq_mul]
    have h4 := card_closedNbhd_inter h (hxf D hD)
    have h5 : (m - δ + 1) * (α - 1) ≤ (m - 1) * (α - 1) := Nat.mul_le_mul_right _ (by omega)
    rw [h𝒞card] at h3
    omega
  have hAA : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' →
      #((T.filter fun z => z = f D ∨ G.Adj (f D) z) ∩
        (T.filter fun z => z = f D' ∨ G.Adj (f D') z)) ≤ μ - 1 := by
    intro D hD D' hD' hDD'
    refine le_trans (card_le_card ?_) (card_closedNbhd_inter_inter_le h (hxf D hD) (hxf D' hD')
      (hf2 D hD D' hD' hDD').1 (hf2 D hD D' hD' hDD').2)
    intro z hz
    simp only [mem_inter, mem_filter] at hz ⊢
    obtain ⟨⟨hzT, h1⟩, -, h2⟩ := hz
    exact ⟨⟨hTΓ hzT, h1⟩, hTΓ hzT, h2⟩
  have hb := bonferroni 𝒟 (fun D => T.filter fun z => z = f D ∨ G.Adj (f D) z) hA hAA
  have hU : #(𝒟.biUnion fun D => T.filter fun z => z = f D ∨ G.Adj (f D) z) ≤ #T :=
    card_le_card (biUnion_subset.2 fun D _ => filter_subset _ _)
  have hc1 := hcase1 #𝒟 hp1 hp2
  have e : (m - δ + 1) * s + δ * s = m * s + s := by
    rw [← add_mul, show m - δ + 1 + δ = m + 1 by omega, add_mul, one_mul]
  nlinarith

/-! ### Case 2 -/

/-- **Case 2** of Theorem 4.3. -/
theorem case2 (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hm : 2 ≤ m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k)
    {σ c : ℕ} (hc : σ * (μ - 1) + 2 ≤ c) (hcC : ∀ C ∈ Lns, c ≤ #C) (hσ : ∀ x, tau Lns x ≤ σ)
    {s α δ : ℕ} (hks : k = m * s) (hα : μ = m * α) (hα1 : 1 ≤ α)
    (hℓ : ℓ + 1 = s + (m - 1) * (α - 1)) (hs : (m - 1) * (α - 1) < s) (hδ2 : 2 ≤ δ)
    (hδm : δ ≤ m) (hδ : m ≤ δ * (δ - 1)) {x₀ : V} (hx₀ : tau Lns x₀ ≠ m)
    (hcase : ∀ x, tau Lns x ≠ m → #(delsLines Lns m k x) ≤ m - δ) : False := by
  have hm0 : 0 < m := by omega
  set N₁ := (G.neighborFinset x₀).filter fun y => tau Lns y ≠ m with hN₁def
  set N₂ := univ.filter fun z => tau Lns z ≠ m ∧ z ≠ x₀ ∧ ¬ G.Adj x₀ z with hN₂def
  set W := univ.filter fun z => tau Lns z ≠ m with hWdef
  have hN₁ : δ * s ≤ #N₁ :=
    hL.le_card_nbr_nondelsarte h hG hμ hθ hm0 hθm hk hks hδm (hcase x₀ hx₀)
  -- each `y ∈ N₁` has at least `δ s - λ - 1` neighbours in `N₂`
  have hup : ∀ y ∈ N₁, δ * s ≤ #(N₂.bipartiteAbove G.Adj y) + (ℓ + 1) := by
    intro y hy
    obtain ⟨hxy, hy⟩ := mem_filter.1 hy
    rw [SimpleGraph.mem_neighborFinset] at hxy
    have h1 := hL.le_card_nbr_nondelsarte h hG hμ hθ hm0 hθm hk hks hδm (hcase y hy)
    have hsub : (G.neighborFinset y).filter (fun z => tau Lns z ≠ m) ⊆
        N₂.bipartiteAbove G.Adj y ∪
          insert x₀ (univ.filter fun z => G.Adj x₀ z ∧ G.Adj y z) := by
      intro z hz
      obtain ⟨hyz, hz⟩ := mem_filter.1 hz
      rw [SimpleGraph.mem_neighborFinset] at hyz
      by_cases hzx : z = x₀
      · exact mem_union_right _ (hzx ▸ mem_insert_self _ _)
      by_cases hxz : G.Adj x₀ z
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hxz, hyz⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hz, hzx, hxz⟩, hyz⟩)
    have h2 := card_le_card hsub
    have h3 := Finset.card_union_le (N₂.bipartiteAbove G.Adj y)
      (insert x₀ (univ.filter fun z => G.Adj x₀ z ∧ G.Adj y z))
    have h4 := card_insert_le x₀ (univ.filter fun z => G.Adj x₀ z ∧ G.Adj y z)
    rw [card_common_of_adj h hxy] at h4
    omega
  -- each `z ∈ N₂` has at most `μ` neighbours in `N₁`
  have hdown : ∀ z ∈ N₂, #(N₁.bipartiteBelow G.Adj z) ≤ μ := by
    intro z hz
    obtain ⟨-, -, hzx, hxz⟩ := mem_filter.1 hz
    rw [← card_common_of_not_adj h (Ne.symm hzx) hxz]
    refine card_le_card fun y hy => ?_
    obtain ⟨hy1, hyz⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨mem_univ _, (G.mem_neighborFinset _ _).1 (mem_filter.1 hy1).1, hyz.symm⟩
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := N₁) (t := N₂) (r := G.Adj)
  have hsum1 : #N₁ * (δ * s) ≤ (∑ y ∈ N₁, #(N₂.bipartiteAbove G.Adj y)) + #N₁ * (ℓ + 1) := by
    calc #N₁ * (δ * s) = ∑ _y ∈ N₁, δ * s := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ N₁, (#(N₂.bipartiteAbove G.Adj y) + (ℓ + 1)) := sum_le_sum hup
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hsum2 : (∑ z ∈ N₂, #(N₁.bipartiteBelow G.Adj z)) ≤ #N₂ * μ := by
    calc _ ≤ ∑ _z ∈ N₂, μ := sum_le_sum hdown
      _ = #N₂ * μ := by rw [sum_const, smul_eq_mul]
  -- `|W| ≥ 1 + |N₁| + |N₂|`
  have hW : 1 + #N₁ + #N₂ ≤ #W := by
    have hsub : insert x₀ (N₁ ∪ N₂) ⊆ W := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_filter.2 ⟨mem_univ _, hx₀⟩
      rcases mem_union.1 hz with hz | hz
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩
    have hx : x₀ ∉ N₁ ∪ N₂ := by
      intro hx
      rcases mem_union.1 hx with hx | hx
      · exact G.irrefl ((G.mem_neighborFinset _ _).1 (mem_filter.1 hx).1)
      · exact (mem_filter.1 hx).2.2.1 rfl
    have hdisj : Disjoint N₁ N₂ := by
      rw [disjoint_left]
      intro z hz1 hz2
      exact (mem_filter.1 hz2).2.2.2 ((G.mem_neighborFinset _ _).1 (mem_filter.1 hz1).1)
    have := card_le_card hsub
    rw [card_insert_of_notMem hx, card_union_of_disjoint hdisj] at this
    omega
  -- `c |W| ≤ σ n`
  have hWL : #W * c ≤ n * σ := by
    have h1 := hL.card_le_card_add_card_delsarte h hG hμ hθ hm0 hθm hk hk0
    have h2 : #W + #(univ.filter fun x => tau Lns x = m) = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun z => tau Lns z ≠ m)
      rw [card_univ, h.card] at this
      rw [← this]
      congr 2
      ext z
      simp
    have h3 := card_mul_le Lns h.card hcC hσ
    have h4 : #W ≤ #Lns := by omega
    exact (Nat.mul_le_mul_right c h4).trans h3
  -- the arithmetic, over `ℝ`
  have hpar := h.param_eq_real hG hμ
  have hm1 : (1 : ℝ) ≤ m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hα1' : (1 : ℝ) ≤ α := by exact_mod_cast hα1
  have hδ2' : (2 : ℝ) ≤ δ := by exact_mod_cast hδ2
  have hkR : (k : ℝ) = m * s := by exact_mod_cast hks
  have hμR : (μ : ℝ) = m * α := by exact_mod_cast hα
  have hℓR : (ℓ : ℝ) + 1 = s + (m - 1) * (α - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hℓ
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hα1] at this
    linarith
  have hδR : (m : ℝ) ≤ δ * (δ - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.sub_add_cancel (by omega : 1 ≤ δ))
    have h' : (m : ℝ) ≤ ((δ * (δ - 1) : ℕ) : ℝ) := by exact_mod_cast hδ
    push_cast [Nat.cast_sub (by omega : 1 ≤ δ)] at h'
    exact h'
  have hsR : ((m : ℝ) - 1) * (α - 1) < s := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.sub_add_cancel (by omega : 1 ≤ m))
    have h' : (((m - 1) * (α - 1) : ℕ) : ℝ) < s := by exact_mod_cast hs
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hα1] at h'
    exact h'
  have hμ1 : ((μ - 1 : ℕ) : ℝ) = μ - 1 := by push_cast [Nat.cast_sub hμ]; ring
  have hcR : (σ : ℝ) * (μ - 1) + 2 ≤ c := by
    have : ((σ * (μ - 1) + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast [Nat.cast_sub hμ] at this
    exact this
  have hWR : (1 : ℝ) + #N₁ + #N₂ ≤ #W := by exact_mod_cast hW
  have hWLR : (#W : ℝ) * c ≤ n * σ := by exact_mod_cast hWL
  have hN₁R : (δ : ℝ) * s ≤ #N₁ := by exact_mod_cast hN₁
  have hsumR : (#N₁ : ℝ) * (δ * s) ≤ #N₂ * μ + #N₁ * (ℓ + 1) := by
    have : #N₁ * (δ * s) ≤ #N₂ * μ + #N₁ * (ℓ + 1) := by linarith
    exact_mod_cast this
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
  have hm0R : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- `u = δ s - λ - 1 > 0`
  have hu : 0 < (δ : ℝ) * s - (ℓ + 1) := by
    have : (2 : ℝ) * s ≤ δ * s := mul_le_mul_of_nonneg_right hδ2' hs0
    linarith
  set X : ℝ := μ + μ * (δ * s) + δ * s * (δ * s - (ℓ + 1)) with hX
  set Y : ℝ := μ + k * μ + k * (k - ℓ - 1) with hY
  -- `μ |W| ≥ X`
  have hXW : X ≤ μ * #W := by
    have h1 : (#N₁ : ℝ) * (δ * s - (ℓ + 1)) ≤ #N₂ * μ := by linarith
    have h2 : (δ : ℝ) * s * (δ * s - (ℓ + 1)) ≤ #N₁ * (δ * s - (ℓ + 1)) :=
      mul_le_mul_of_nonneg_right hN₁R hu.le
    have h3 : (μ : ℝ) * (δ * s) ≤ μ * #N₁ := mul_le_mul_of_nonneg_left hN₁R hμ0.le
    have h4 : (μ : ℝ) * (1 + #N₁ + #N₂) ≤ μ * #W := mul_le_mul_of_nonneg_left hWR hμ0.le
    rw [hX]
    linarith
  -- `μ n = Y`
  have hnY : (n : ℝ) * μ = Y := by rw [hY]; linarith
  -- `c X ≤ σ Y`
  have hcX : c * X ≤ σ * Y := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    calc (c : ℝ) * X ≤ c * (μ * #W) := mul_le_mul_of_nonneg_left hXW hc0
      _ = μ * (#W * c) := by ring
      _ ≤ μ * (n * σ) := mul_le_mul_of_nonneg_left hWLR hμ0.le
      _ = σ * Y := by rw [← hnY]; ring
  -- `(μ - 1) X ≥ Y`
  have hkey : (μ - 1 : ℝ) * X - Y = m * α * (m * α - 2) +
      s * (m + α - 1) * ((m * α - 1) * δ - m) +
      s ^ 2 * ((m * α - 1) * (δ * (δ - 1)) - m * (m - 1)) := by
    rw [hX, hY, hkR, hμR, show (ℓ : ℝ) = s + (m - 1) * (α - 1) - 1 by linarith]
    ring
  have hmmα : (m : ℝ) ≤ m * α := by
    calc (m : ℝ) = m * 1 := by ring
      _ ≤ m * α := mul_le_mul_of_nonneg_left hα1' hm0R
  have hmα : (2 : ℝ) ≤ m * α := by linarith
  have t1 : 0 ≤ (m : ℝ) * α * (m * α - 2) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (s : ℝ) * (m + α - 1) * ((m * α - 1) * δ - m) := by
    have : ((m : ℝ) * α - 1) * 2 ≤ ((m : ℝ) * α - 1) * δ :=
      mul_le_mul_of_nonneg_left hδ2' (by linarith)
    have : 0 ≤ ((m : ℝ) * α - 1) * δ - m := by linarith
    have : 0 ≤ (m : ℝ) + α - 1 := by linarith
    positivity
  have t3 : 0 ≤ (s : ℝ) ^ 2 * ((m * α - 1) * (δ * (δ - 1)) - m * (m - 1)) := by
    have h2 : (0 : ℝ) ≤ δ * (δ - 1) := mul_nonneg (by linarith) (by linarith)
    have h3 : ((m : ℝ) - 1) * (δ * (δ - 1)) ≤ ((m : ℝ) * α - 1) * (δ * (δ - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : ((m : ℝ) - 1) * m ≤ ((m : ℝ) - 1) * (δ * (δ - 1)) :=
      mul_le_mul_of_nonneg_left hδR (by linarith)
    have : 0 ≤ ((m : ℝ) * α - 1) * (δ * (δ - 1)) - m * (m - 1) := by linarith
    positivity
  have hXY : Y ≤ (μ - 1 : ℝ) * X := by linarith
  have hX0 : 0 < X := by
    have : 0 ≤ (μ : ℝ) * (δ * s) := by positivity
    have : 0 ≤ (δ : ℝ) * s * (δ * s - (ℓ + 1)) := by
      have : (0 : ℝ) ≤ δ * s := by positivity
      exact mul_nonneg this hu.le
    linarith
  -- `c X ≥ σ (μ - 1) X + 2 X > σ Y`
  have : (σ : ℝ) * Y + 2 * X ≤ c * X := by
    calc (σ : ℝ) * Y + 2 * X ≤ σ * ((μ - 1) * X) + 2 * X := by
          have := mul_le_mul_of_nonneg_left hXY hσ0
          linarith
      _ = (σ * (μ - 1) + 2) * X := by ring
      _ ≤ c * X := mul_le_mul_of_nonneg_right hcR hX0.le
  linarith

/-! ### Theorem 4.3 -/

/-- **Theorem 4.3**: every vertex is a Delsarte vertex. -/
theorem all_delsarte (hL : IsLineSystem G Lns) (hmax : ∀ C ∈ Lns, IsMaxClique G C)
    (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 2 ≤ m)
    (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k) {σ c : ℕ}
    (hc : σ * (μ - 1) + 2 ≤ c) (hcC : ∀ C ∈ Lns, c ≤ #C) (hσ : ∀ x, tau Lns x ≤ σ)
    {s α δ : ℕ} (hks : k = m * s) (hα : μ = m * α) (hα1 : 1 ≤ α)
    (hℓ : ℓ + 1 = s + (m - 1) * (α - 1)) (hs : (m - 1) * (α - 1) < s) (hδ2 : 2 ≤ δ)
    (hδm : δ ≤ m) (hδ : m ≤ δ * (δ - 1))
    (hcase1 : ∀ p, δ ≤ p → p + m + 1 ≤ σ + δ →
      p * p * (μ - 1) + 2 * s * δ < 2 * s * (p + 1) + p * (μ - 1)) :
    ∀ x, tau Lns x = m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hcon
  by_cases hc1 : ∃ x, tau Lns x ≠ m ∧ m - δ + 1 ≤ #(delsLines Lns m k x)
  · obtain ⟨x, hx, hxD⟩ := hc1
    exact hL.case1 hmax h hG hμ hθ hm hθm hk hk0 hc hcC hσ hks hα hℓ hδ2 hδm hcase1 hx hxD
  · push Not at hc1
    exact hL.case2 h hG hμ hθ hm hθm hk hk0 hc hcC hσ hks hα hα1 hℓ hs hδ2 hδm hδ hx₀
      fun x hx => by have := hc1 x hx; omega

end IsLineSystem

end KLMP
