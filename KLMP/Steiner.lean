/-
# Partial geometries with `α = t + 1` are dual Steiner designs

Let `pg` be a partial geometry `pg(s, t, t + 1)` with `s ≥ 1`. Then any two distinct lines meet in
exactly one point: a point `p` of `l'` off `l` lies on `t + 1` lines, all of which meet `l`. Hence
the lines are the points and the points are the blocks of a Steiner `2`-design with block size
`t + 1` (the blocks are the sets of lines through a point), and the point graph of `pg` is the
block graph of this design (`steinerSystem_blockGraph`).

This is the identification of `pg(s, t, t + 1)` with dual Steiner designs in case (ii) (`μ = m²`)
of Theorems 1.2 and 1.3 of Koolen–Lv–Markowsky–Park, which they take from Bose.
-/
import SRG.PartialGeometry
import SRG.Steiner.Basic

open Finset

namespace KLMP

variable {P L : Type*} [Fintype P] [DecidableEq P] [Fintype L] {s t : ℕ}

/-- With `s ≥ 1`, a line is determined by its point set. -/
theorem exists_mem_not_mem {α : ℕ} (pg : PartialGeometry P L s t α) (hs : 1 ≤ s) {l l' : L}
    (hne : l ≠ l') : ∃ p ∈ pg.pts l', p ∉ pg.pts l := by
  by_contra hcon
  push Not at hcon
  have hsub : pg.pts l' ⊆ pg.pts l := fun p hp => hcon p hp
  have heq : pg.pts l' = pg.pts l :=
    eq_of_subset_of_card_le hsub (by rw [pg.card_pts, pg.card_pts])
  have h2 : 1 < (pg.pts l).card := by rw [pg.card_pts]; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h2
  exact hne (pg.unique hpq hp hq (heq ▸ hp) (heq ▸ hq))

/-- In `pg(s, t, t + 1)` with `s ≥ 1`, any two lines meet. -/
theorem inter_nonempty (pg : PartialGeometry P L s t (t + 1)) (hs : 1 ≤ s) (l l' : L) :
    (pg.pts l ∩ pg.pts l').Nonempty := by
  by_cases hll : l = l'
  · subst hll
    rw [inter_self, ← card_pos, pg.card_pts]
    omega
  obtain ⟨p, hpl', hpl⟩ := exists_mem_not_mem pg hs hll
  -- all `t + 1` lines through `p` meet `l`
  have hsub : (univ.filter fun l'' => p ∈ pg.pts l'' ∧ (pg.pts l ∩ pg.pts l'').Nonempty) ⊆
      pg.linesThrough p := fun l'' hl'' => PartialGeometry.mem_linesThrough.2 (mem_filter.1 hl'').2.1
  have heq := eq_of_subset_of_card_le hsub (by rw [PartialGeometry.card_linesThrough, pg.alpha hpl])
  have : l' ∈ univ.filter fun l'' => p ∈ pg.pts l'' ∧ (pg.pts l ∩ pg.pts l'').Nonempty :=
    heq ▸ PartialGeometry.mem_linesThrough.2 hpl'
  exact (mem_filter.1 this).2.2

variable [DecidableEq L]

/-- The dual Steiner design of `pg(s, t, t + 1)`: its points are the lines of `pg`, its blocks
are the sets of lines through the points of `pg`. -/
def steinerSystem (pg : PartialGeometry P L s t (t + 1)) (hs : 1 ≤ s) :
    SteinerSystem L P (t + 1) where
  pts := pg.linesThrough
  card_pts := PartialGeometry.card_linesThrough pg
  unique := by
    intro l l' hll
    obtain ⟨p, hp⟩ := inter_nonempty pg hs l l'
    obtain ⟨hpl, hpl'⟩ := mem_inter.1 hp
    refine ⟨p, ⟨PartialGeometry.mem_linesThrough.2 hpl, PartialGeometry.mem_linesThrough.2 hpl'⟩, fun q ⟨hql, hql'⟩ => ?_⟩
    by_contra hqp
    exact hll (pg.unique hqp (PartialGeometry.mem_linesThrough.1 hql) hpl (PartialGeometry.mem_linesThrough.1 hql') hpl')

/-- The point graph of `pg(s, t, t + 1)` is the block graph of its dual Steiner design. -/
theorem steinerSystem_blockGraph (pg : PartialGeometry P L s t (t + 1)) (hs : 1 ≤ s) :
    (steinerSystem pg hs).blockGraph = pg.graph := by
  ext p q
  simp only [SteinerSystem.blockGraph, steinerSystem, PartialGeometry.graph_adj]
  constructor
  · rintro ⟨hpq, l, hl⟩
    obtain ⟨hlp, hlq⟩ := mem_inter.1 hl
    exact ⟨hpq, l, PartialGeometry.mem_linesThrough.1 hlp, PartialGeometry.mem_linesThrough.1 hlq⟩
  · rintro ⟨hpq, l, hp, hq⟩
    exact ⟨hpq, l, mem_inter.2 ⟨PartialGeometry.mem_linesThrough.2 hp, PartialGeometry.mem_linesThrough.2 hq⟩⟩

end KLMP
