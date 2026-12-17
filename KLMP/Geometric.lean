/-
# Geometric strongly regular graphs

Let `Lns` be a line system of `G` (`KLMP/Lines.lean`) in which every vertex lies on exactly `m`
lines, i.e. every vertex is a Delsarte vertex. Then every line is a Delsarte clique with `s + 1`
points, where `k = m s`, and `(V, Lns, ∈)` is a partial geometry `pg(s, m - 1, α)` with `μ = m α`
(`toPartialGeometry`) whose point graph is `G` (`toPartialGeometry_graph`).

For `μ = m(m - 1)` (`α = t`) this is a net, so `G` is a Latin square graph (`KLMP/Net.lean`); for
`μ = m²` (`α = t + 1`) it is the dual of a Steiner `2`-design with blocks of size `m`, and `G` is
the block graph of that design (`KLMP/Steiner.lean`). This is `net_or_steiner`.
-/
import KLMP.Lines
import KLMP.Net

open Finset

namespace KLMP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

namespace IsLineSystem

variable {Lns : Finset (Finset V)} {θ : ℝ} {m : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem card_filter_univ (P : Finset V → Prop) [DecidablePred P] :
    #(univ.filter fun C : Lns => P C.1) = #(Lns.filter P) := by
  rw [← card_map (Function.Embedding.subtype (· ∈ Lns))]
  congr 1
  ext C
  simp [and_comm]

/-- If every vertex is a Delsarte vertex and `k = m s`, every line has `s + 1` points. -/
theorem card_eq (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    (hall : ∀ x, tau Lns x = m) {s : ℕ} (hks : k = m * s) {C : Finset V} (hC : C ∈ Lns) :
    #C = s + 1 := by
  have h1 := hL.one_lt_card C hC
  obtain ⟨x, hx⟩ : C.Nonempty := card_pos.1 (by omega)
  have hD := hL.delsarte_of_tau_le h hG hμ hθ hm hθm hk (hall x).le hC hx
  rw [hks] at hD
  push_cast at hD
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (#C : ℝ) = s + 1 := by linarith [mul_left_cancel₀ hm' hD]
  exact_mod_cast this

omit [Fintype V] in
/-- For `x ∉ C`, the lines through `x` meeting `C` correspond to the neighbours of `x` in `C`. -/
theorem card_filter_meet (hL : IsLineSystem G Lns) {C : Finset V} (hC : C ∈ Lns) {x : V}
    (hx : x ∉ C) :
    #(Lns.filter fun D => x ∈ D ∧ (C ∩ D).Nonempty) = #(C.filter (G.Adj x)) := by
  set F := Lns.filter fun D => x ∈ D ∧ (C ∩ D).Nonempty
  have heq : C.filter (G.Adj x) = F.biUnion fun D => C ∩ D := by
    ext y
    simp only [F, mem_filter, mem_biUnion, mem_inter]
    constructor
    · rintro ⟨hyC, hxy⟩
      obtain ⟨D, hD, hxD, hyD⟩ := hL.exists_mem hxy
      exact ⟨D, ⟨hD, hxD, y, mem_inter.2 ⟨hyC, hyD⟩⟩, hyC, hyD⟩
    · rintro ⟨D, ⟨hD, hxD, -⟩, hyC, hyD⟩
      exact ⟨hyC, hL.adj hD hxD hyD fun h => hx (h ▸ hyC)⟩
  have hdisj : (F : Set (Finset V)).PairwiseDisjoint fun D => C ∩ D := by
    intro D hD D' hD' hDD'
    simp only [F, coe_filter, Set.mem_ofPred_eq] at hD hD'
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    have hxy : x ≠ y := fun h => hx (h ▸ (mem_inter.1 hy).1)
    exact hDD' (hL.eq_of_mem hD.1 hD'.1 hxy hD.2.1 (mem_inter.1 hy).2 hD'.2.1 (mem_inter.1 hy').2)
  rw [heq, card_biUnion hdisj]
  symm
  calc ∑ D ∈ F, #(C ∩ D) = ∑ _D ∈ F, 1 := by
        refine sum_congr rfl fun D hD => ?_
        obtain ⟨hD, hxD, hne⟩ := mem_filter.1 hD
        refine le_antisymm ?_ (card_pos.2 hne)
        rw [card_le_one]
        intro y hy z hz
        by_contra hyz
        exact hx (hL.eq_of_mem hD hC hyz (mem_inter.1 hy).2 (mem_inter.1 hz).2 (mem_inter.1 hy).1
          (mem_inter.1 hz).1 ▸ hxD)
    _ = #F := (card_eq_sum_ones F).symm

/-- The partial geometry `pg(s, t, α)` of a line system in which every vertex lies on
`m = t + 1` lines, where `k = m s` and `μ = m α`. -/
def toPartialGeometry (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    (hall : ∀ x, tau Lns x = m) {s t α : ℕ} (hks : k = m * s) (ht : m = t + 1)
    (hα : μ = m * α) : PartialGeometry V Lns s t α where
  pts C := C.1
  card_pts C := hL.card_eq h hG hμ hθ hm hθm hk hall hks C.2
  card_lines x := by
    show #(univ.filter fun C : Lns => x ∈ C.1) = t + 1
    rw [card_filter_univ (x ∈ ·), ← ht]
    exact hall x
  unique x y hxy C D hxC hyC hxD hyD := Subtype.ext (hL.eq_of_mem C.2 D.2 hxy hxC hyC hxD hyD)
  alpha x C hx := by
    show #(univ.filter fun D : Lns => x ∈ D.1 ∧ (C.1 ∩ D.1).Nonempty) = α
    rw [card_filter_univ (fun D => x ∈ D ∧ (C.1 ∩ D).Nonempty), hL.card_filter_meet C.2 hx]
    have hcard := hL.card_eq h hG hμ hθ hm hθm hk hall hks C.2
    have hD : (m : ℝ) * ((#C.1 : ℝ) - 1) = k := by
      rw [hcard, hks]
      push_cast
      ring
    obtain ⟨y, hy⟩ : C.1.Nonempty := card_pos.1 (by omega)
    have := card_filter_adj_of_delsarte h hG hμ (m := (m : ℝ)) (by exact_mod_cast hm) hθm hk
      (hL.isClique C.1 C.2) hD ⟨y, hy⟩ hx
    rw [hα] at this
    exact Nat.eq_of_mul_eq_mul_left hm (by exact_mod_cast this)

theorem toPartialGeometry_graph (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ)
    (hG : G ≠ ⊤) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ)
    (hk : (k : ℝ) - μ = θ * m) (hall : ∀ x, tau Lns x = m) {s t α : ℕ} (hks : k = m * s)
    (ht : m = t + 1) (hα : μ = m * α) :
    (hL.toPartialGeometry h hG hμ hθ hm hθm hk hall hks ht hα).graph = G := by
  ext x y
  rw [PartialGeometry.graph_adj]
  constructor
  · rintro ⟨hxy, C, hx, hy⟩
    exact hL.adj C.2 hx hy hxy
  · intro hxy
    obtain ⟨C, hC, hx, hy⟩ := hL.exists_mem hxy
    exact ⟨hxy.ne, ⟨C, hC⟩, hx, hy⟩

end IsLineSystem

/-- **Geometric case**: if every vertex lies on exactly `m ≥ 2` lines of a line system and
`μ ∈ {m(m - 1), m²}`, then `G` is a Latin square graph or the block graph of a Steiner
`2`-design with blocks of size `m`. -/
theorem net_or_steiner {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Lns : Finset (Finset V)} (hL : IsLineSystem G Lns)
    (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ : ℝ} (hθ : 0 ≤ θ) {m : ℕ}
    (hm : 2 ≤ m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k)
    (hall : ∀ x, tau Lns x = m) (hμm : μ = m * (m - 1) ∨ μ = m * m) :
    (∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (S : OrthQuasigroups Q (m - 2)),
        Nonempty (G ≃g S.graph)) ∨
      (∃ (P L : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Fintype L) (_ : DecidableEq L)
        (D : SteinerSystem P L m), Nonempty (G ≃g D.blockGraph)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  -- a line `C`, to find `s` with `k = m s`
  have hn := h.add_two_le_card hG
  obtain ⟨x⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, h.card]
    omega
  obtain ⟨y, hxy⟩ : ∃ y, G.Adj x y := by
    have : 0 < #(G.neighborFinset x) := by
      rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq x]
      exact hk0
    obtain ⟨y, hy⟩ := card_pos.1 this
    exact ⟨y, (G.mem_neighborFinset x y).1 hy⟩
  obtain ⟨C, hC, hxC, -⟩ := hL.exists_mem hxy
  have hC1 := hL.one_lt_card C hC
  have hD := hL.delsarte_of_tau_le h hG hμ hθ (by omega) hθm hk (hall x).le hC hxC
  have hks : k = (j + 2) * (#C - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)] at hD
    exact_mod_cast hD.symm
  have hs : 1 ≤ #C - 1 := by omega
  rcases hμm with hα | hα
  · left
    have hα' : μ = (j + 2) * (j + 1) := by rw [hα]; rfl
    obtain ⟨S, ⟨e⟩⟩ := Net.exists_orthQuasigroups
      (hL.toPartialGeometry h hG hμ hθ (by omega) hθm hk hall hks rfl hα') x
    rw [IsLineSystem.toPartialGeometry_graph] at e
    exact ⟨Fin (#C - 1 + 1), inferInstance, inferInstance, S, ⟨e⟩⟩
  · right
    have hα' : μ = (j + 2) * (j + 1 + 1) := hα
    let pg := hL.toPartialGeometry h hG hμ hθ (by omega) hθm hk hall hks rfl hα'
    refine ⟨Lns, V, inferInstance, inferInstance, inferInstance, inferInstance,
      steinerSystem pg hs, ⟨?_⟩⟩
    rw [steinerSystem_blockGraph, IsLineSystem.toPartialGeometry_graph]

end KLMP
