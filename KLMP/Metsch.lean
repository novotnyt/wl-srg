/-
# The partial linear space of Metsch

Let `G` be a strongly regular graph with `μ ≥ 1` and let `c` be an integer with
`λ + 2 + μ < 2c` and `σ (μ - 1) + 2 ≤ c`. The *lines* are the maximal cliques with at least `c`
vertices (`metschLines`). If every edge lies in a clique with at least `c` vertices (by Metsch's
theorem, `Metsch.metschCliques`), then:

* `isLineSystem_metschLines`: every edge lies in exactly one line. Two maximal cliques `C ≠ D`
  meet in at most `μ` vertices, and if they share an edge, `|C ∪ D| ≤ λ + 2`; so `2c ≤ λ + 2 + μ`.
* `IsLineSystem.tau_le`: if `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)`, every vertex lies on at
  most `σ` lines: on `σ + 1` lines through `x` we find pairwise non-adjacent vertices `y_i ≠ x`
  (`exists_nonadj_choice`), and their closed neighbourhoods in `Γ(x)` have `λ + 1` vertices each and
  pairwise intersections of size at most `μ - 1`, which is too many for `|Γ(x)| = k`
  (`Metsch.bonferroni`).

Both `exists_nonadj_choice` and `Metsch.bonferroni` are used again in the proof of Theorem 4.3.
The counting lemmas on common neighbours are in `Metsch/Basic.lean`.
-/
import KLMP.Lines
import Metsch.Basic

open Finset

namespace KLMP

open Metsch

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-! ### Maximal cliques -/

variable (G) in
/-- `C` is a maximal clique. -/
def IsMaxClique (C : Finset V) : Prop :=
  G.IsClique (C : Set V) ∧ ∀ y ∉ C, ∃ z ∈ C, ¬ G.Adj y z

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem IsMaxClique.adj {C : Finset V} (hC : IsMaxClique G C) {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) : G.Adj x y :=
  hC.1 (mem_coe.2 hx) (mem_coe.2 hy) hxy

omit [DecidableEq V] in
/-- Every clique lies in a maximal clique. -/
theorem exists_isMaxClique_superset {C : Finset V} (hC : G.IsClique (C : Set V)) :
    ∃ D, C ⊆ D ∧ IsMaxClique G D := by
  classical
  obtain ⟨D, hD, hmax⟩ := exists_max_image
    (univ.filter fun D : Finset V => G.IsClique (D : Set V) ∧ C ⊆ D) card ⟨C, by simp [hC]⟩
  obtain ⟨hDc, hCD⟩ := (mem_filter.1 hD).2
  refine ⟨D, hCD, hDc, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : G.IsClique ((insert y D : Finset V) : Set V) := by
    rw [coe_insert]
    exact hDc.insert fun z hz _ => hcon z hz
  have := hmax (insert y D) (mem_filter.2 ⟨mem_univ _, hins, hCD.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem hy] at this
  omega

omit [DecidableEq V] in
/-- A vertex outside a maximal clique `D` has at most `μ` neighbours in `D`. -/
theorem card_filter_adj_le_mu (h : G.IsSRGWith n k ℓ μ) {D : Finset V} (hD : IsMaxClique G D)
    {y : V} (hy : y ∉ D) : #(D.filter (G.Adj y)) ≤ μ := by
  obtain ⟨z, hz, hyz⟩ := hD.2 y hy
  have hne : y ≠ z := fun h => hy (h ▸ hz)
  rw [← card_common_of_not_adj h hne hyz]
  refine card_le_card fun u hu => ?_
  obtain ⟨huD, hyu⟩ := mem_filter.1 hu
  have hzu : z ≠ u := fun h => hyz (h ▸ hyu)
  exact mem_filter.2 ⟨mem_univ _, hyu, hD.adj hz huD hzu⟩

/-- If a vertex `y` outside a maximal clique `D` is adjacent to `x ∈ D`, it has at most `μ - 1`
neighbours in `D \ {x}`. -/
theorem card_filter_adj_erase_le (h : G.IsSRGWith n k ℓ μ) {D : Finset V}
    (hD : IsMaxClique G D) {x y : V} (hx : x ∈ D) (hy : y ∉ D) (hxy : G.Adj y x) :
    #((D.erase x).filter (G.Adj y)) ≤ μ - 1 := by
  have := card_filter_adj_le_mu h hD hy
  have hsub : (D.erase x).filter (G.Adj y) = (D.filter (G.Adj y)).erase x := by
    ext u; simp [and_assoc]
  rw [hsub, card_erase_of_mem (mem_filter.2 ⟨hx, hxy⟩)]
  omega

/-- Two distinct maximal cliques share at most `μ` vertices. -/
theorem card_inter_le_mu (h : G.IsSRGWith n k ℓ μ) {C D : Finset V} (hC : IsMaxClique G C)
    (hD : IsMaxClique G D) (hCD : C ≠ D) : #(C ∩ D) ≤ μ := by
  -- `C ⊄ D`: otherwise a vertex of `D \ C` extends `C`
  obtain ⟨c, hcC, hcD⟩ : ∃ c ∈ C, c ∉ D := by
    by_contra hcon
    push Not at hcon
    obtain ⟨d, hdD, hdC⟩ : ∃ d ∈ D, d ∉ C := by
      by_contra hcon'
      push Not at hcon'
      exact hCD (subset_antisymm hcon hcon')
    obtain ⟨z, hzC, hdz⟩ := hC.2 d hdC
    exact hdz (hD.adj hdD (hcon z hzC) fun h => hdC (h ▸ hzC))
  calc #(C ∩ D) ≤ #(D.filter (G.Adj c)) := card_le_card fun u hu => by
        obtain ⟨huC, huD⟩ := mem_inter.1 hu
        exact mem_filter.2 ⟨huD, hC.adj hcC huC fun h => hcD (h ▸ huD)⟩
    _ ≤ μ := card_filter_adj_le_mu h hD hcD

theorem card_union_le_of_mem (h : G.IsSRGWith n k ℓ μ) {C D : Finset V} (hC : G.IsClique (C : Set V))
    (hD : G.IsClique (D : Set V)) {x y : V} (hxy : x ≠ y) (hxC : x ∈ C) (hyC : y ∈ C)
    (hxD : x ∈ D) (hyD : y ∈ D) : #(C ∪ D) ≤ ℓ + 2 := by
  have hadj : G.Adj x y := hC (mem_coe.2 hxC) (mem_coe.2 hyC) hxy
  have hsub : C ∪ D ⊆ insert x (insert y (univ.filter fun z => G.Adj x z ∧ G.Adj y z)) := by
    intro u hu
    by_cases hux : u = x
    · exact hux ▸ mem_insert_self _ _
    by_cases huy : u = y
    · exact huy ▸ mem_insert_of_mem (mem_insert_self _ _)
    refine mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩))
    rcases mem_union.1 hu with hu | hu
    · exact ⟨hC (mem_coe.2 hxC) (mem_coe.2 hu) (Ne.symm hux),
        hC (mem_coe.2 hyC) (mem_coe.2 hu) (Ne.symm huy)⟩
    · exact ⟨hD (mem_coe.2 hxD) (mem_coe.2 hu) (Ne.symm hux),
        hD (mem_coe.2 hyD) (mem_coe.2 hu) (Ne.symm huy)⟩
  calc #(C ∪ D) ≤ _ := card_le_card hsub
    _ ≤ #(insert y (univ.filter fun z => G.Adj x z ∧ G.Adj y z)) + 1 := card_insert_le _ _
    _ ≤ #(univ.filter fun z => G.Adj x z ∧ G.Adj y z) + 1 + 1 := by
        have := card_insert_le y (univ.filter fun z => G.Adj x z ∧ G.Adj y z); omega
    _ = ℓ + 2 := by rw [card_common_of_adj h hadj]

/-! ### The lines -/

open Classical in
variable (G) in
/-- The maximal cliques with at least `c` vertices. -/
noncomputable def metschLines (c : ℕ) : Finset (Finset V) :=
  univ.filter fun C => IsMaxClique G C ∧ c ≤ #C

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_metschLines {c : ℕ} {C : Finset V} :
    C ∈ metschLines G c ↔ IsMaxClique G C ∧ c ≤ #C := by
  classical
  simp [metschLines]

/-- If every edge lies in a clique with at least `c` vertices and `λ + 2 + μ < 2c`, the maximal
cliques with at least `c` vertices form a line system. -/
theorem isLineSystem_metschLines (h : G.IsSRGWith n k ℓ μ) {c : ℕ} (hc2 : ℓ + 2 + μ < 2 * c)
    (hcl : ∀ x y, G.Adj x y → ∃ C : Finset V, G.IsClique (C : Set V) ∧ x ∈ C ∧ y ∈ C ∧ c ≤ #C) :
    IsLineSystem G (metschLines G c) where
  isClique C hC := (mem_metschLines.1 hC).1.1
  one_lt_card C hC := by have := (mem_metschLines.1 hC).2; omega
  exists_mem x y hxy := by
    obtain ⟨C, hC, hx, hy, hcC⟩ := hcl x y hxy
    obtain ⟨D, hCD, hD⟩ := exists_isMaxClique_superset hC
    exact ⟨D, mem_metschLines.2 ⟨hD, hcC.trans (card_le_card hCD)⟩, hCD hx, hCD hy⟩
  eq_of_mem C hC D hD x y hxy hxC hyC hxD hyD := by
    obtain ⟨hCm, hcC⟩ := mem_metschLines.1 hC
    obtain ⟨hDm, hcD⟩ := mem_metschLines.1 hD
    by_contra hCD
    have h1 := card_inter_le_mu h hCm hDm hCD
    have h2 := card_union_le_of_mem h hCm.1 hDm.1 hxy hxC hyC hxD hyD
    have h3 := card_union_add_card_inter C D
    omega

/-! ### Choosing pairwise non-adjacent points on lines through `x` -/

/-- Let `𝒟` be lines through `x` that are maximal cliques, each with more than
`(|𝒟| - 1)(μ - 1)` points besides `x`. Then we can choose points `f D ∈ D \ {x}` that are pairwise
distinct and non-adjacent. -/
theorem exists_nonadj_choice {Lns : Finset (Finset V)} (hL : IsLineSystem G Lns)
    (hmax : ∀ C ∈ Lns, IsMaxClique G C) (h : G.IsSRGWith n k ℓ μ) {x : V}
    (𝒟 : Finset (Finset V)) (h𝒟 : ∀ D ∈ 𝒟, D ∈ Lns ∧ x ∈ D)
    (hcard : ∀ D ∈ 𝒟, (#𝒟 - 1) * (μ - 1) < #D - 1) :
    ∃ f : Finset V → V, (∀ D ∈ 𝒟, f D ∈ D ∧ f D ≠ x) ∧
      ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → f D ≠ f D' ∧ ¬ G.Adj (f D) (f D') := by
  induction 𝒟 using Finset.induction_on with
  | empty => exact ⟨fun _ => x, by simp, by simp⟩
  | insert D₀ 𝒟 hD₀ ih =>
    rw [card_insert_of_notMem hD₀, Nat.add_sub_cancel] at hcard
    obtain ⟨f, hf1, hf2⟩ := ih (fun D hD => h𝒟 D (mem_insert_of_mem hD)) fun D hD =>
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (hcard D (mem_insert_of_mem hD))
    obtain ⟨hD₀L, hxD₀⟩ := h𝒟 D₀ (mem_insert_self _ _)
    -- `f D ∉ D₀` and `f D` has at most `μ - 1` neighbours in `D₀ \ {x}`
    have hfD₀ : ∀ D ∈ 𝒟, f D ∉ D₀ := fun D hD hfD => by
      obtain ⟨hDL, hxD⟩ := h𝒟 D (mem_insert_of_mem hD)
      have := hL.eq_of_mem hDL hD₀L (hf1 D hD).2.symm hxD (hf1 D hD).1 hxD₀ hfD
      exact hD₀ (this ▸ hD)
    set bad := 𝒟.biUnion fun D => (D₀.erase x).filter fun y => y = f D ∨ G.Adj (f D) y
    have hbad : #bad ≤ #𝒟 * (μ - 1) := by
      calc #bad ≤ ∑ D ∈ 𝒟, #((D₀.erase x).filter fun y => y = f D ∨ G.Adj (f D) y) :=
            card_biUnion_le
        _ ≤ ∑ _D ∈ 𝒟, (μ - 1) := sum_le_sum fun D hD => by
            obtain ⟨hDL, hxD⟩ := h𝒟 D (mem_insert_of_mem hD)
            have hsub : ((D₀.erase x).filter fun y => y = f D ∨ G.Adj (f D) y) ⊆
                (D₀.erase x).filter (G.Adj (f D)) := by
              intro y hy
              obtain ⟨hy, hy'⟩ := mem_filter.1 hy
              refine mem_filter.2 ⟨hy, hy'.resolve_left fun h => hfD₀ D hD ?_⟩
              exact h ▸ (mem_erase.1 hy).2
            refine (card_le_card hsub).trans (card_filter_adj_erase_le h (hmax D₀ hD₀L) hxD₀
              (hfD₀ D hD) ?_)
            exact hL.adj hDL (hf1 D hD).1 hxD (hf1 D hD).2
        _ = #𝒟 * (μ - 1) := by rw [sum_const, smul_eq_mul]
    have hlt : #bad < #(D₀.erase x) := by
      rw [card_erase_of_mem hxD₀]
      exact lt_of_le_of_lt hbad (hcard D₀ (mem_insert_self _ _))
    obtain ⟨y₀, hy₀, hy₀bad⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hy₀' : ∀ D ∈ 𝒟, y₀ ≠ f D ∧ ¬ G.Adj (f D) y₀ := fun D hD => by
      have : y₀ ∉ (D₀.erase x).filter fun y => y = f D ∨ G.Adj (f D) y := fun hm =>
        hy₀bad (mem_biUnion.2 ⟨D, hD, hm⟩)
      rw [mem_filter, not_and, not_or] at this
      exact this hy₀
    have key : ∀ D ∈ 𝒟, D ≠ D₀ := fun D hD (h : D = D₀) => hD₀ (h ▸ hD)
    refine ⟨fun D => if D = D₀ then y₀ else f D, fun D hD => ?_, fun D hD D' hD' hDD' => ?_⟩
    · dsimp only
      rcases mem_insert.1 hD with rfl | hD
      · simp only [ite_true]
        exact ⟨(mem_erase.1 hy₀).2, (mem_erase.1 hy₀).1⟩
      · simp only [key D hD, ite_false]
        exact hf1 D hD
    · dsimp only
      rcases mem_insert.1 hD with rfl | hD1 <;> rcases mem_insert.1 hD' with rfl | hD1'
      · exact absurd rfl hDD'
      · simp only [key D' hD1', ite_true, ite_false]
        exact ⟨(hy₀' D' hD1').1, fun h => (hy₀' D' hD1').2 h.symm⟩
      · simp only [key D hD1, ite_true, ite_false]
        exact ⟨fun h => (hy₀' D hD1).1 h.symm, (hy₀' D hD1).2⟩
      · simp only [key D hD1, key D' hD1', ite_false]
        exact hf2 D hD1 D' hD1' hDD'

/-! ### Every vertex lies on at most `σ` lines -/

/-- **Every vertex lies on at most `σ` lines** if `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)` and
the lines are maximal cliques with at least `σ (μ - 1) + 2` points: otherwise `σ + 1` lines through
`x` give pairwise non-adjacent `y_0, …, y_σ ∈ Γ(x)`, and Bonferroni's inequality for the sets
`N[y_i] ∩ Γ(x)` gives `k ≥ (σ + 1)(λ + 1) - C(σ + 1, 2)(μ - 1)`. -/
theorem IsLineSystem.tau_le {Lns : Finset (Finset V)} (hL : IsLineSystem G Lns)
    (hmax : ∀ C ∈ Lns, IsMaxClique G C) (h : G.IsSRGWith n k ℓ μ) {σ c : ℕ}
    (hc : σ * (μ - 1) + 2 ≤ c) (hcC : ∀ C ∈ Lns, c ≤ #C)
    (h1 : (μ - 1) * (σ * (σ + 1)) + 2 * k < 2 * ((σ + 1) * (ℓ + 1))) (x : V) :
    tau Lns x ≤ σ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨𝒟, h𝒟sub, h𝒟card⟩ := exists_subset_card_eq (s := Lns.filter (x ∈ ·)) hlt
  have h𝒟 : ∀ D ∈ 𝒟, D ∈ Lns ∧ x ∈ D := fun D hD => mem_filter.1 (h𝒟sub hD)
  obtain ⟨f, hf1, hf2⟩ := exists_nonadj_choice hL hmax h 𝒟 h𝒟 fun D hD => by
    rw [h𝒟card, Nat.succ_sub_one]
    have := hcC D (h𝒟 D hD).1
    omega
  have hxf : ∀ D ∈ 𝒟, G.Adj x (f D) := fun D hD =>
    hL.adj (h𝒟 D hD).1 (h𝒟 D hD).2 (hf1 D hD).1 (hf1 D hD).2.symm
  have hb := bonferroni 𝒟 (fun D => (G.neighborFinset x).filter fun z => z = f D ∨ G.Adj (f D) z)
    (a := ℓ + 1) (b := μ - 1) (fun D hD => (card_closedNbhd_inter h (hxf D hD)).ge)
    fun D hD D' hD' hDD' => card_closedNbhd_inter_inter_le h (hxf D hD) (hxf D' hD')
      (hf2 D hD D' hD' hDD').1 (hf2 D hD D' hD' hDD').2
  have hU : #(𝒟.biUnion fun D => (G.neighborFinset x).filter fun z => z = f D ∨ G.Adj (f D) z)
      ≤ k := by
    rw [← h.regular.degree_eq x, ← G.card_neighborFinset_eq_degree]
    exact card_le_card (biUnion_subset.2 fun D _ => filter_subset _ _)
  rw [h𝒟card] at hb
  nlinarith

end KLMP
