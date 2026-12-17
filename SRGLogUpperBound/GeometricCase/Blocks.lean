/-
# Nets and block graphs of Steiner designs

The points represented by a vertex form a block. Distinct blocks intersect in at
most one point. The parameter estimates in the geometric range give enough
blocks through each point for the counting argument of Section 4.2.
-/
import SRGLogUpperBound.Params
import KLMP.MainTheorem
import SRG.LatinSquare.Lines
import SRG.Steiner.Lines

open Finset

namespace WLUpper.Geo

/-- A block structure with (G1)–(G3) on the vertices of `G`: every vertex `v` is a block
`blk v` of `m` points of `P`. -/
structure Geom {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Type*) [DecidableEq P]
    (m t : ℕ) where
  /-- The block of a vertex. -/
  blk : V → Finset P
  card_blk : ∀ v, (blk v).card = m
  /-- (G1) -/
  adj_iff : ∀ v w, G.Adj v w ↔ v ≠ w ∧ (blk v ∩ blk w).Nonempty
  /-- (G2) -/
  uniq : ∀ ⦃p q : P⦄, p ≠ q → ∀ ⦃v w : V⦄, p ∈ blk v → q ∈ blk v → p ∈ blk w → q ∈ blk w →
    v = w
  /-- (G3) -/
  star_card : ∀ p, (univ.filter fun v => p ∈ blk v).card = t

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Type*} [DecidableEq P] {m t : ℕ}

/-! ### Nets -/

section Net

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The block structure of the point graph of a net with `m` parallel classes (`m - 2` orthogonal
quasigroups): the points are the lines `(i, c) = {x | coordᵢ x = c}`, and the block of a vertex
is the set of the `m` lines through it. Every line has `|Q|` vertices. -/
def netGeom {j : ℕ} (S : OrthQuasigroups Q j) :
    Geom S.graph (Fin (j + 2) × Q) (j + 2) (Fintype.card Q) where
  blk x := univ.image fun i => (i, S.coord i x)
  card_blk x := by
    rw [card_image_of_injective _ fun i i' h => (Prod.ext_iff.1 h).1]
    simp only [card_univ, Fintype.card_fin]
  adj_iff x y := by
    rw [S.graph_adj]
    refine and_congr_right fun _ => ⟨fun ⟨i, hi⟩ => ⟨(i, S.coord i x), ?_⟩, fun ⟨p, hp⟩ => ?_⟩
    · simp only [mem_inter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨⟨i, rfl, rfl⟩, ⟨i, rfl, hi.symm⟩⟩
    · simp only [mem_inter, mem_image, mem_univ, true_and] at hp
      obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hp
      rw [← hi'] at hi
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hi
      exact ⟨i, by simpa using h⟩
  uniq p q hpq x y hp hq hp' hq' := by
    simp only [mem_image, mem_univ, true_and] at hp hq hp' hq'
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨i', rfl⟩ := hq
    obtain ⟨k, hk⟩ := hp'
    obtain ⟨k', hk'⟩ := hq'
    obtain ⟨rfl, hk⟩ := Prod.ext_iff.1 hk
    obtain ⟨rfl, hk'⟩ := Prod.ext_iff.1 hk'
    have hii' : k ≠ k' := fun h => hpq (by rw [h])
    exact (S.eq_of_coord_eq hii' hk hk').symm
  star_card p := by
    rw [← S.card_filter_coord_eq p.1 p.2]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi], fun h => ⟨p.1, by rw [h]⟩⟩

end Net

/-! ### Steiner designs -/

/-- The block structure of the block graph of a Steiner `2`-design: the points are the design
points, and every point lies in `r` blocks. -/
def steinerGeom {L : Type*} [Fintype P] [Fintype L] {m : ℕ} (hm : 2 ≤ m)
    (D : SteinerSystem P L m) : Geom D.blockGraph P m D.r where
  blk := D.pts
  card_blk := D.card_pts
  adj_iff _ _ := Iff.rfl
  uniq _ _ hpq _ _ hp hq hp' hq' := (D.unique hpq).unique ⟨hp, hq⟩ ⟨hp', hq'⟩
  star_card p := D.card_lines_through_eq_r hm p

/-! ### The parameters -/

section Params

variable [DecidableEq V] [DecidableRel G.Adj] {n d ℓ μ : ℕ}

omit [DecidableEq V] in
theorem card_commonNeighbors_iso {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (v w : V) :
    Fintype.card (G.commonNeighbors v w) =
      (univ.filter fun z => H.Adj (e v) z ∧ H.Adj (e w) z).card := by
  rw [← Set.toFinset_card]
  refine card_bij (fun z _ => e z) (fun z hz => ?_) (fun a _ b _ h => e.injective h)
    (fun z hz => ⟨e.symm z, ?_, by simp⟩)
  · simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hz
    simp only [mem_filter, mem_univ, true_and, e.map_adj_iff]
    exact hz
  · simp only [mem_filter, mem_univ, true_and] at hz
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    simpa using hz

/-- Primitive strongly regular graphs have an edge and a non-edge. -/
theorem exists_adj_and_not_adj (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμd : μ < d) :
    (∃ v w, G.Adj v w) ∧ ∃ v w, v ≠ w ∧ ¬ G.Adj v w := by
  obtain ⟨v, w, hvw, hn⟩ := SimpleGraph.IsSRGWith.exists_ne_not_adj_of_ne_top hG
  refine ⟨?_, v, w, hvw, hn⟩
  have hdeg : 0 < G.degree v := by rw [h.regular v]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨u, hu⟩ := hdeg
  exact ⟨v, u, (SimpleGraph.mem_neighborFinset _ _ _).1 hu⟩

/-- The non-adjacent and adjacent codegrees of a net. -/
theorem net_parameters {Q : Type} [Fintype Q] [DecidableEq Q] {m : ℕ}
    (S : OrthQuasigroups Q (m - 2)) (e : G ≃g S.graph) (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤)
    (hμd : μ < d) :
    μ = (m - 2 + 1 + 1) * (m - 2 + 1) ∧
    ℓ ≤ Fintype.card Q - 1 - 1 + (m - 2 + 1) * (m - 2 + 1 - 1) := by
  obtain ⟨⟨a, b, hab⟩, ⟨v, w, hvw, hn⟩⟩ := exists_adj_and_not_adj h hG hμd
  have hq2 : 2 ≤ Fintype.card Q := by
    have hV : 2 ≤ Fintype.card V := by
      have : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
      exact this ▸ Finset.card_le_univ _
    have hcard : Fintype.card V = Fintype.card Q * Fintype.card Q := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
    by_contra hq
    have : Fintype.card Q * Fintype.card Q ≤ 1 := by
      have : Fintype.card Q ≤ 1 := by omega
      nlinarith
    omega
  set pg := S.toPartialGeometry hq2
  have hgraph : ∀ x y, S.graph.Adj x y ↔ pg.graph.Adj x y := fun x y => by
    rw [S.toPartialGeometry_graph hq2]
  have hμ' : μ = (m - 2 + 1 + 1) * (m - 2 + 1) := by
    rw [← h.of_not_adj hvw hn, card_commonNeighbors_iso e, ← pg.card_common_of_not_adj
      (e.injective.ne hvw) (by rw [← hgraph, e.map_adj_iff]; exact hn)]
    exact congrArg card (filter_congr fun z _ => by rw [hgraph, hgraph])
  have hℓ' : ℓ ≤ Fintype.card Q - 1 - 1 + (m - 2 + 1) * (m - 2 + 1 - 1) := by
    rw [← h.of_adj a b hab, card_commonNeighbors_iso e]
    refine le_of_eq_of_le ?_ (pg.card_common_of_adj (by rw [← hgraph, e.map_adj_iff]; exact hab)).le
    exact congrArg card (filter_congr fun z _ => by rw [hgraph, hgraph])
  exact ⟨hμ', hℓ'⟩

/-- Parameters of a net: in the point graph of `m - 2` orthogonal quasigroups of order `q`, if
`λ > 3mμ` then `q ≥ 2m² + 3` (as `μ = m (m - 1)` and `λ = q - 2 + (m - 1)(m - 2)`). -/
theorem net_card_ge {Q : Type} [Fintype Q] [DecidableEq Q] {m : ℕ} (hm : 3 ≤ m)
    (S : OrthQuasigroups Q (m - 2)) (e : G ≃g S.graph) (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤)
    (hμd : μ < d) (hgeo : 3 * m * μ < ℓ) : 2 * m ^ 2 + 3 ≤ Fintype.card Q := by
  obtain ⟨hμ', hℓ'⟩ := net_parameters (m := m) S e h hG hμd
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have e1 : k + 3 - 2 + 1 + 1 = k + 3 := by omega
  have e2 : k + 3 - 2 + 1 = k + 2 := by omega
  have e3 : k + 2 - 1 = k + 1 := by omega
  rw [e1, e2] at hμ'
  rw [e2, e3] at hℓ'
  subst hμ'
  by_contra hq
  push Not at hq
  have h1 : Fintype.card Q - 1 - 1 ≤ 2 * (k + 3) ^ 2 := by omega
  nlinarith

/-- The non-adjacent and adjacent codegrees of a Steiner block graph. -/
theorem steiner_parameters {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    {m : ℕ} (hm : 2 ≤ m) (D : SteinerSystem P L m) (e : G ≃g D.blockGraph)
    (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμd : μ < d) :
    m < Fintype.card P ∧ μ = m * m ∧ ℓ ≤ D.r - 1 - 1 + (m - 1) * (m - 1) := by
  obtain ⟨⟨a, b, hab⟩, ⟨v, w, hvw, hn⟩⟩ := exists_adj_and_not_adj h hG hμd
  have hv : m < Fintype.card P := by
    by_contra hle
    push Not at hle
    have hall : ∀ l, D.pts l = univ := fun l =>
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (by rw [D.card_pts l]; exact hle))
    apply hn
    rw [← e.map_adj_iff]
    refine ⟨e.injective.ne hvw, ?_⟩
    have hpos : 0 < (D.pts (e v)).card := by rw [D.card_pts]; omega
    obtain ⟨p, -⟩ := card_pos.1 hpos
    exact ⟨p, by simp [hall]⟩
  refine ⟨hv, ?_⟩
  set pg := D.dual (by omega) hv
  have hgraph : ∀ x y, D.blockGraph.Adj x y ↔ pg.graph.Adj x y := fun x y => by
    rw [D.dual_graph]
  have hμ' : μ = (m - 1 + 1) * m := by
    rw [← h.of_not_adj hvw hn, card_commonNeighbors_iso e, ← pg.card_common_of_not_adj
      (e.injective.ne hvw) (by rw [← hgraph, e.map_adj_iff]; exact hn)]
    exact congrArg card (filter_congr fun z _ => by rw [hgraph, hgraph])
  have hℓ' : ℓ ≤ D.r - 1 - 1 + (m - 1) * (m - 1) := by
    rw [← h.of_adj a b hab, card_commonNeighbors_iso e]
    refine le_of_eq_of_le ?_ (pg.card_common_of_adj (by rw [← hgraph, e.map_adj_iff]; exact hab)).le
    exact congrArg card (filter_congr fun z _ => by rw [hgraph, hgraph])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hμ'
  exact ⟨hμ', hℓ'⟩

/-- Parameters of a Steiner design: in the block graph of `S(2, m, v)`, if `λ > 3mμ`, then
`r ≥ 2m² + 3` (as `μ = m²` and `λ = r - 2 + (m - 1)²`). -/
theorem steiner_r_ge {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    {m : ℕ} (hm : 3 ≤ m) (D : SteinerSystem P L m) (e : G ≃g D.blockGraph)
    (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμd : μ < d) (hgeo : 3 * m * μ < ℓ) :
    m < Fintype.card P ∧ 2 * m ^ 2 + 3 ≤ D.r := by
  obtain ⟨hv, hμ', hℓ'⟩ := steiner_parameters (by omega) D e h hG hμd
  refine ⟨hv, ?_⟩
  subst hμ'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have e3 : k + 3 - 1 = k + 2 := by omega
  rw [e3] at hℓ'
  by_contra hq
  push Not at hq
  have h1 : D.r - 1 - 1 ≤ 2 * (k + 3) ^ 2 := by omega
  nlinarith

end Params

end WLUpper.Geo
