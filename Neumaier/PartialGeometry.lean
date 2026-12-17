/-
# Point graphs of partial geometries

* `pg_isSRGWith`: the point graph of a partial geometry `pg(s, t, α)` is strongly regular with
  parameters `(|P|, s (t + 1), s - 1 + t (α - 1), (t + 1) α)`.
* `pgDual`: the dual partial geometry `pg(t, s, α)`, whose points are the lines and whose lines are
  the points (a point `x` is the set of lines through `x`).
-/
import SRG.PartialGeometry

open Finset

namespace Neumaier

/-- The number of common neighbours as the cardinality of a `Finset`. -/
theorem card_commonNeighbors_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : V) :
    Fintype.card (G.commonNeighbors v w) = (univ.filter fun z => G.Adj v z ∧ G.Adj w z).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext z
  simp [SimpleGraph.mem_commonNeighbors]

variable {P L : Type*} [Fintype P] [DecidableEq P] [Fintype L] {s t α : ℕ}

/-- Every point has `s (t + 1)` neighbours. -/
theorem pg_degree [DecidableEq L] (pg : PartialGeometry P L s t α) (x : P) :
    pg.graph.degree x = s * (t + 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : pg.graph.neighborFinset x = (pg.linesThrough x).biUnion fun l => (pg.pts l).erase x := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_erase, PartialGeometry.mem_linesThrough, pg.graph_adj]
    constructor
    · rintro ⟨hxz, l, hx, hz⟩
      exact ⟨l, hx, Ne.symm hxz, hz⟩
    · rintro ⟨l, hx, hzx, hz⟩
      exact ⟨Ne.symm hzx, l, hx, hz⟩
  rw [hN, card_biUnion]
  · have : ∀ l ∈ pg.linesThrough x, ((pg.pts l).erase x).card = s := fun l hl => by
      rw [card_erase_of_mem (PartialGeometry.mem_linesThrough.1 hl), pg.card_pts]
      rfl
    rw [sum_congr rfl this, sum_const, PartialGeometry.card_linesThrough, smul_eq_mul, mul_comm]
  · intro l hl l' hl' hll'
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    exact hll' (pg.unique (Ne.symm (mem_erase.1 hz).1) (PartialGeometry.mem_linesThrough.1 hl) (mem_erase.1 hz).2
      (PartialGeometry.mem_linesThrough.1 hl') (mem_erase.1 hz').2)

/-- **The point graph of a partial geometry `pg(s, t, α)` is strongly regular** with parameters
`(|P|, s (t + 1), s - 1 + t (α - 1), (t + 1) α)`. -/
theorem pg_isSRGWith [DecidableEq L] (pg : PartialGeometry P L s t α) :
    pg.graph.IsSRGWith (Fintype.card P) (s * (t + 1)) (s - 1 + t * (α - 1)) ((t + 1) * α) where
  card := rfl
  regular x := pg_degree pg x
  of_adj x y hxy := by
    rw [card_commonNeighbors_eq]
    exact pg.card_common_of_adj hxy
  of_not_adj x y hxy hn := by
    rw [card_commonNeighbors_eq]
    exact pg.card_common_of_not_adj hxy hn

/-- **The dual partial geometry** `pg(t, s, α)`: its points are the lines, and the line
corresponding to a point `x` consists of the lines through `x`. -/
def pgDual [DecidableEq L] (pg : PartialGeometry P L s t α) : PartialGeometry L P t s α where
  pts x := pg.linesThrough x
  card_pts x := pg.card_linesThrough x
  card_lines l := by
    have : (univ.filter fun x => l ∈ pg.linesThrough x) = pg.pts l := by
      ext x
      simp [PartialGeometry.mem_linesThrough]
    rw [this, pg.card_pts]
  unique l l' hll' x y hlx hl'x hly hl'y := by
    by_contra hxy
    exact hll' (pg.unique hxy (PartialGeometry.mem_linesThrough.1 hlx) (PartialGeometry.mem_linesThrough.1 hly) (PartialGeometry.mem_linesThrough.1 hl'x)
      (PartialGeometry.mem_linesThrough.1 hl'y))
  alpha l x hlx := by
    have hx : x ∉ pg.pts l := fun h => hlx (PartialGeometry.mem_linesThrough.2 h)
    refine Eq.trans ?_ (pg.card_filter_adj hx)
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, PartialGeometry.mem_linesThrough, Finset.Nonempty, mem_inter,
      pg.graph_adj]
    constructor
    · rintro ⟨hy, l', hxl', hyl'⟩
      exact ⟨hy, by rintro rfl; exact hx hy, l', hxl', hyl'⟩
    · rintro ⟨hy, -, l', hxl', hyl'⟩
      exact ⟨hy, l', hxl', hyl'⟩

theorem pgDual_graph_adj [DecidableEq L] (pg : PartialGeometry P L s t α) {l l' : L} :
    (pgDual pg).graph.Adj l l' ↔ l ≠ l' ∧ ∃ x, x ∈ pg.pts l ∧ x ∈ pg.pts l' := by
  simp only [PartialGeometry.graph_adj, pgDual, PartialGeometry.mem_linesThrough]

end Neumaier
