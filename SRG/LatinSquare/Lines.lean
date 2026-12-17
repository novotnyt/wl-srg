import SRG.LatinSquare.Basic
import SRG.PartialGeometry

/-!
# Lines of Latin square graphs

The lines `{x | coordᵢ x = c}` of a Latin square graph `G(𝒬) ∈ LS_m(n)` form a partial geometry
`pg(n - 1, m - 1, m - 1)` whose point graph is `G(𝒬)`. Applying Lemma 3.5 gives Lemma 3.9, which
recovers the lines from the graph when `n > (m - 1)²`.
-/

open Finset

namespace OrthQuasigroups

variable {Q : Type*} {j : ℕ} (S : OrthQuasigroups Q j) [DecidableEq Q]

omit [DecidableEq Q] in
/-- Two vertices agreeing in two distinct coordinates are equal (by the quasigroup property and
orthogonality). -/
theorem eq_of_coord_eq {x y : Q × Q} {i i' : Fin (j + 2)} (hii' : i ≠ i')
    (hi : S.coord i x = S.coord i y) (hi' : S.coord i' x = S.coord i' y) : x = y := by
  have h₀ (k : Fin j) (h : x.1 = y.1) (h' : S.op k x.1 x.2 = S.op k y.1 y.2) : x = y :=
    Prod.ext h (((S.isQuasigroup k).1 y.1).1 (by rwa [h] at h'))
  have h₁ (k : Fin j) (h : x.2 = y.2) (h' : S.op k x.1 x.2 = S.op k y.1 y.2) : x = y :=
    Prod.ext (((S.isQuasigroup k).2 y.2).1 (by rwa [h] at h')) h
  cases i using Fin.cases with
  | zero =>
    cases i' using Fin.cases with
    | zero => exact absurd rfl hii'
    | succ i' =>
      cases i' using Fin.cases with
      | zero => exact Prod.ext hi hi'
      | succ k => exact h₀ k hi hi'
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero => exact Prod.ext hi' hi
      | succ i' =>
        cases i' using Fin.cases with
        | zero => exact absurd rfl hii'
        | succ k => exact h₁ k hi hi'
    | succ k =>
      cases i' using Fin.cases with
      | zero => exact h₀ k hi' hi
      | succ i' =>
        cases i' using Fin.cases with
        | zero => exact h₁ k hi' hi
        | succ k' =>
          obtain ⟨h, h'⟩ := S.orth k k' (fun h => hii' (by rw [h])) _ _ _ _ hi hi'
          exact Prod.ext h h'

omit [DecidableEq Q] in
/-- Two distinct vertices agree in at most one coordinate (by orthogonality). -/
theorem coord_eq_of_coord_eq {x y : Q × Q} (hxy : x ≠ y) {i i' : Fin (j + 2)}
    (hi : S.coord i x = S.coord i y) (hi' : S.coord i' x = S.coord i' y) : i = i' := by
  by_contra h
  exact hxy (S.eq_of_coord_eq h hi hi')

omit [DecidableEq Q] in
/-- The paper's definition of adjacency: exactly one coordinate agrees. -/
theorem adj_iff_existsUnique {x y : Q × Q} :
    S.graph.Adj x y ↔ ∃! i, S.coord i x = S.coord i y := by
  constructor
  · rintro ⟨hxy, i, hi⟩
    exact ⟨i, hi, fun i' hi' => S.coord_eq_of_coord_eq hxy hi' hi⟩
  · rintro ⟨i, hi, huniq⟩
    refine ⟨fun hxy => ?_, i, hi⟩
    subst hxy
    exact absurd ((huniq 0 rfl).trans (huniq 1 rfl).symm) (by simp)

variable [Fintype Q]

omit [DecidableEq Q] in
/-- For `i ≠ i'`, the map `x ↦ (coordᵢ x, coordᵢ' x)` is a bijection of `Q × Q`. -/
theorem bijective_coord_pair {i i' : Fin (j + 2)} (h : i ≠ i') :
    Function.Bijective fun x : Q × Q => (S.coord i x, S.coord i' x) :=
  Finite.injective_iff_bijective.1 fun _ _ hxy =>
    S.eq_of_coord_eq h (Prod.ext_iff.1 hxy).1 (Prod.ext_iff.1 hxy).2

/-- Each line `{x | coordᵢ x = c}` has `n = |Q|` points. -/
theorem card_filter_coord_eq (i : Fin (j + 2)) (c : Q) :
    (univ.filter fun x : Q × Q => S.coord i x = c).card = Fintype.card Q := by
  obtain ⟨i', hi'⟩ := exists_ne i
  rw [← card_univ]
  refine card_bij (fun x _ => S.coord i' x) (fun _ _ => mem_univ _)
    (fun x hx y hy h => ?_) (fun c' _ => ?_)
  · exact S.eq_of_coord_eq hi'.symm ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) h
  · obtain ⟨x, hx⟩ := (S.bijective_coord_pair hi'.symm).2 (c, c')
    exact ⟨x, mem_filter.2 ⟨mem_univ _, (Prod.ext_iff.1 hx).1⟩, (Prod.ext_iff.1 hx).2⟩

/-- The Latin square graph is the point graph of the partial geometry `pg(n - 1, m - 1, m - 1)`
whose lines are the sets `{x | coordᵢ x = c}`. -/
def toPartialGeometry (hn : 2 ≤ Fintype.card Q) :
    PartialGeometry (Q × Q) (Fin (j + 2) × Q) (Fintype.card Q - 1) (j + 1) (j + 1) where
  pts l := univ.filter fun x => S.coord l.1 x = l.2
  card_pts l := by
    rw [S.card_filter_coord_eq]
    omega
  card_lines p := by
    calc _ = (univ : Finset (Fin (j + 2))).card :=
          card_nbij' Prod.fst (fun i => (i, S.coord i p)) (fun _ _ => mem_univ _)
            (fun _ _ => by simp) (fun l hl => Prod.ext rfl (by simpa using hl)) fun _ _ => rfl
      _ = j + 1 + 1 := by simp
  unique := by
    rintro p q hpq ⟨i, c⟩ ⟨i', c'⟩ hp hq hp' hq'
    simp only [mem_filter, mem_univ, true_and] at hp hq hp' hq'
    obtain rfl := S.coord_eq_of_coord_eq hpq (hp.trans hq.symm) (hp'.trans hq'.symm)
    rw [← hp, ← hp']
  alpha := by
    -- The lines through `p` are the `(i', coordᵢ' p)`; all but the one with `i' = i` meet `l`.
    rintro p ⟨i, c⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    calc _ = (univ.erase i).card :=
          card_nbij' Prod.fst (fun i' => (i', S.coord i' p)) ?_ ?_
            (fun l hl => Prod.ext rfl (by simp_all)) fun _ _ => rfl
      _ = j + 1 := by simp
    · rintro ⟨i', c'⟩ hl
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hl
      obtain ⟨hp', x, hx⟩ := hl
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hx
      obtain ⟨hx, hx'⟩ := hx
      rw [mem_coe, mem_erase]
      refine ⟨?_, mem_univ _⟩
      rintro rfl
      exact hp (hp'.trans (hx'.symm.trans hx))
    · intro i' hi'
      rw [mem_coe, mem_erase] at hi'
      obtain ⟨x, hx⟩ := (S.bijective_coord_pair (Ne.symm hi'.1)).2 (c, S.coord i' p)
      simp only [Prod.mk.injEq] at hx
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, by simp, x, by simp [hx]⟩

/-- The points of the line `(i, c)` are the vertices with `coordᵢ x = c`. -/
@[simp]
theorem mem_toPartialGeometry_pts (hn : 2 ≤ Fintype.card Q) {x : Q × Q}
    {l : Fin (j + 2) × Q} : x ∈ (S.toPartialGeometry hn).pts l ↔ S.coord l.1 x = l.2 := by
  simp [toPartialGeometry]

theorem toPartialGeometry_graph (hn : 2 ≤ Fintype.card Q) :
    (S.toPartialGeometry hn).graph = S.graph := by
  ext x y
  rw [PartialGeometry.graph_adj, graph_adj]
  refine and_congr_right fun _ => ⟨fun ⟨l, hx, hy⟩ => ?_, fun ⟨i, h⟩ => ?_⟩
  · rw [mem_toPartialGeometry_pts] at hx hy
    exact ⟨l.1, hx.trans hy.symm⟩
  · exact ⟨(i, S.coord i y), by simpa using h, by simp⟩

/-- **Lemma 3.9** (lines of the Latin square graph). Suppose `n > (m - 1)²`, let `v w` be adjacent
and agree in coordinate `i`, so that `ℓ(v, w) = {z | coordᵢ z = coordᵢ v}`. Then `z ∈ ℓ(v, w)` iff
`z ∈ {v, w}` or `z` is a common neighbour of `v, w` with at least `n - 3` common neighbours with
`v` and `w`. -/
theorem mem_line_iff (hn : (j + 1) ^ 2 < Fintype.card Q) {v w z : Q × Q} (hvw : S.graph.Adj v w)
    {i : Fin (j + 2)} (hi : S.coord i v = S.coord i w) :
    S.coord i z = S.coord i v ↔
      z = v ∨ z = w ∨ (S.graph.Adj z v ∧ S.graph.Adj z w ∧ Fintype.card Q - 3 ≤
        (univ.filter fun u => S.graph.Adj u v ∧ S.graph.Adj u w ∧ S.graph.Adj u z).card) := by
  have hn' : 2 ≤ Fintype.card Q := by
    have : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ j.succ_pos
    omega
  set pg := S.toPartialGeometry hn'
  have hpg : pg.graph = S.graph := S.toPartialGeometry_graph hn'
  have hs : (j + 1 + 1) * (j + 1 - 1) < Fintype.card Q - 1 := by
    have : (j + 1) ^ 2 = (j + 1 + 1) * j + 1 := by ring
    rw [Nat.add_sub_cancel]
    omega
  -- Lemma 3.5 for the partial geometry `pg(n - 1, j + 1, j + 1)`.
  have key {z : Q × Q} (hvz : S.graph.Adj v z) (hwz : S.graph.Adj w z) :
      (∃ l, v ∈ pg.pts l ∧ w ∈ pg.pts l ∧ z ∈ pg.pts l) ↔ Fintype.card Q - 3 ≤
        (univ.filter fun u => S.graph.Adj u v ∧ S.graph.Adj u w ∧ S.graph.Adj u z).card := by
    have := pg.collinear_iff (by omega) hs (hpg ▸ hvw) (hpg ▸ hvz) (hpg ▸ hwz)
    simp only [hpg] at this
    rw [this]
    omega
  constructor
  · intro hz
    by_cases hzv : z = v
    · exact Or.inl hzv
    by_cases hzw : z = w
    · exact Or.inr (Or.inl hzw)
    have hvz : S.graph.Adj v z := ⟨Ne.symm hzv, i, hz.symm⟩
    have hwz : S.graph.Adj w z := ⟨Ne.symm hzw, i, (hz.trans hi).symm⟩
    refine Or.inr (Or.inr ⟨hvz.symm, hwz.symm, (key hvz hwz).1 ⟨(i, S.coord i v), ?_⟩⟩)
    simp [pg, hi, hz]
  · rintro (rfl | rfl | ⟨hzv, hzw, hcard⟩)
    · rfl
    · exact hi.symm
    · obtain ⟨l, hv, hw, hz⟩ := (key hzv.symm hzw.symm).2 hcard
      simp only [pg, mem_toPartialGeometry_pts] at hv hw hz
      rw [S.coord_eq_of_coord_eq hvw.ne hi (hv.trans hw.symm)]
      exact hz.trans hv.symm

end OrthQuasigroups
