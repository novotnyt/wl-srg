import SRG.Steiner.Basic
import SRG.PartialGeometry

/-!
# Counting in Steiner systems and Lemma 3.18

* the counting identities: each point lies on `r = (v-1)/(k-1)` lines, `|L| k = v r`, `r ≥ k`, and
  hence `v ≤ |L|`;
* `SteinerSystem.dual`: the dual partial geometry `pg(r - 1, k - 1, k)` (points = lines,
  lines = pencils of points), whose point graph is the block graph;
* Lemma 3.18 (`SteinerSystem.mem_pencil_iff`): for `r ≥ k² - k + 2`, the pencil of the intersection
  point of two lines is recovered from the block graph.
-/

open Finset

namespace SteinerSystem

variable {P L : Type*} [DecidableEq P] {k : ℕ} (D : SteinerSystem P L k)
variable [Fintype P] [Fintype L]

/-- Every point lies on exactly `r = (v - 1)/(k - 1)` lines, and `(k - 1) ∣ (v - 1)`. -/
theorem card_lines_through (_hk : 2 ≤ k) (p : P) :
    (univ.filter fun l => p ∈ D.pts l).card * (k - 1) = Fintype.card P - 1 := by
  -- The sets `l \ {p}` for the lines `l ∋ p` partition `P \ {p}`.
  have hcover : ((univ.filter fun l => p ∈ D.pts l).biUnion fun l => (D.pts l).erase p) =
      univ.erase p := by
    ext q
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨l, -, hqp, -⟩
      exact hqp
    · intro hqp
      obtain ⟨l, ⟨hpl, hql⟩, -⟩ := D.unique (Ne.symm hqp)
      exact ⟨l, hpl, hqp, hql⟩
  calc _ = ∑ l ∈ univ.filter (fun l => p ∈ D.pts l), ((D.pts l).erase p).card :=
        (sum_const_nat fun l hl => by
          rw [card_erase_of_mem (mem_filter.1 hl).2, D.card_pts]).symm
    _ = ((univ.filter fun l => p ∈ D.pts l).biUnion fun l => (D.pts l).erase p).card := by
        refine (card_biUnion fun l hl l' hl' hne => ?_).symm
        rw [Function.onFun, disjoint_left]
        intro q hq hq'
        rw [mem_erase] at hq hq'
        exact hne ((D.unique (Ne.symm hq.1)).unique ⟨(mem_filter.1 (mem_coe.1 hl)).2, hq.2⟩
          ⟨(mem_filter.1 (mem_coe.1 hl')).2, hq'.2⟩)
    _ = Fintype.card P - 1 := by rw [hcover, card_erase_of_mem (mem_univ p), card_univ]

/-- Every point lies on exactly `r` lines. -/
theorem card_lines_through_eq_r (hk : 2 ≤ k) (p : P) :
    (univ.filter fun l => p ∈ D.pts l).card = D.r := by
  rw [r, ← D.card_lines_through hk p, Nat.mul_div_cancel _ (by omega)]

/-- Double counting of flags: `|L| k = v r`. -/
theorem card_lines_mul (hk : 2 ≤ k) : Fintype.card L * k = Fintype.card P * D.r := by
  calc Fintype.card L * k = ∑ l : L, (univ.filter fun p => p ∈ D.pts l).card := by
        simp [D.card_pts, mul_comm]
    _ = ∑ p : P, (univ.filter fun l => p ∈ D.pts l).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun l p => p ∈ D.pts l)
    _ = Fintype.card P * D.r := by simp [D.card_lines_through_eq_r hk]

/-- `r ≥ k` (a point off a line lies on `k` lines meeting it), so `v ≤ |L|`. -/
theorem k_le_r (hk : 2 ≤ k) (hkv : k < Fintype.card P) : k ≤ D.r := by
  -- Pick a line `l` and a point `p ∉ l`.
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card P)
  obtain ⟨l, -, -⟩ := D.unique hab
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_card_lt_card (s := D.pts l) (t := univ)
    (by rw [D.card_pts, card_univ]; exact hkv)
  -- The lines `f q` joining `p` to the points `q ∈ l` are pairwise distinct.
  have h (q : P) : ∃ m, q ∈ D.pts l → p ∈ D.pts m ∧ q ∈ D.pts m := by
    by_cases hq : q ∈ D.pts l
    · obtain ⟨m, hm, -⟩ := D.unique (fun h : p = q => hp (h ▸ hq))
      exact ⟨m, fun _ => hm⟩
    · exact ⟨l, fun h => absurd h hq⟩
  choose f hf using h
  calc k = (D.pts l).card := (D.card_pts l).symm
    _ ≤ (univ.filter fun m => p ∈ D.pts m).card := by
      refine card_le_card_of_injOn f (fun q hq => mem_filter.2 ⟨mem_univ _, (hf q hq).1⟩)
        fun q₁ hq₁ q₂ hq₂ h => ?_
      by_contra hne
      have hq₂m : q₂ ∈ D.pts (f q₁) := h ▸ (hf q₂ hq₂).2
      exact hp ((D.unique hne).unique ⟨hq₁, hq₂⟩ ⟨(hf q₁ hq₁).2, hq₂m⟩ ▸ (hf q₁ hq₁).1)
    _ = D.r := D.card_lines_through_eq_r hk p

include D in
theorem card_points_le_card_lines (hk : 2 ≤ k) (hkv : k < Fintype.card P) :
    Fintype.card P ≤ Fintype.card L := by
  refine le_of_mul_le_mul_right ?_ (by omega : 0 < k)
  rw [D.card_lines_mul hk]
  exact Nat.mul_le_mul_left _ (D.k_le_r hk hkv)

/-- The dual of a Steiner system `S(2, k, v)` with `2 ≤ k < v` is a partial geometry
`pg(r - 1, k - 1, k)`: its points are the lines of the design, its lines are the pencils
`ℓ(p) = {l | p ∈ l}`. -/
def dual [DecidableEq L] (hk : 2 ≤ k) (hkv : k < Fintype.card P) :
    PartialGeometry L P (D.r - 1) (k - 1) k where
  pts p := univ.filter fun l => p ∈ D.pts l
  card_pts p := by
    have := D.k_le_r hk hkv
    rw [D.card_lines_through_eq_r hk]
    omega
  card_lines l := by
    simp only [mem_filter, mem_univ, true_and, filter_mem_eq_inter, univ_inter, D.card_pts]
    omega
  unique := by
    intro a b hab x y hax hbx hay hby
    simp only [mem_filter, mem_univ, true_and] at hax hbx hay hby
    by_contra hxy
    exact hab ((D.unique hxy).unique ⟨hax, hay⟩ ⟨hbx, hby⟩)
  alpha := by
    -- Every point `y` of the line `a` is joined to `x ∉ a` by a line.
    intro a x hax
    simp only [mem_filter, mem_univ, true_and] at hax
    refine Eq.trans ?_ (D.card_pts a)
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨And.left, fun hy => ⟨hy, ?_⟩⟩
    obtain ⟨m, hm, -⟩ := D.unique (fun h : x = y => hax (h ▸ hy))
    exact ⟨m, by simp [hm]⟩

/-- The line `l` lies in the pencil of `p` iff `p ∈ l`. -/
@[simp]
theorem mem_dual_pts [DecidableEq L] (hk : 2 ≤ k) (hkv : k < Fintype.card P) {l : L} {p : P} :
    l ∈ (D.dual hk hkv).pts p ↔ p ∈ D.pts l := by
  simp [dual]

theorem dual_graph [DecidableEq L] (hk : 2 ≤ k) (hkv : k < Fintype.card P) :
    (D.dual hk hkv).graph = D.blockGraph := by
  ext a b
  rw [PartialGeometry.graph_adj]
  change _ ↔ a ≠ b ∧ (D.pts a ∩ D.pts b).Nonempty
  simp [Finset.Nonempty]

/-- **Lemma 3.18.** If `r ≥ k² - k + 2` and `l₁, l₂` are distinct lines meeting in the point `p`,
then a line `l` passes through `p` iff `l ∈ {l₁, l₂}` or `l` meets both `l₁, l₂` and the three lines
have at least `r - 3` common neighbours in the block graph. -/
theorem mem_pencil_iff [DecidableEq L] (hk : 2 ≤ k) (hkv : k < Fintype.card P)
    (hr : k ^ 2 - k + 2 ≤ D.r) {l₁ l₂ l : L} {p : P} (h₁₂ : l₁ ≠ l₂) (hp₁ : p ∈ D.pts l₁)
    (hp₂ : p ∈ D.pts l₂) :
    p ∈ D.pts l ↔ l = l₁ ∨ l = l₂ ∨
      (D.blockGraph.Adj l l₁ ∧ D.blockGraph.Adj l l₂ ∧ D.r - 3 ≤
        (univ.filter fun u => D.blockGraph.Adj u l₁ ∧ D.blockGraph.Adj u l₂ ∧
          D.blockGraph.Adj u l).card) := by
  set pg := D.dual hk hkv
  have hpg : pg.graph = D.blockGraph := D.dual_graph hk hkv
  have hs : (k - 1 + 1) * (k - 1) < D.r - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have : (m + 2) ^ 2 = (m + 1 + 1) * (m + 1) + (m + 2) := by ring
    rw [show m + 2 - 1 = m + 1 by omega]
    omega
  -- Lemma 3.5 for the dual partial geometry `pg(r - 1, k - 1, k)`.
  have key {l : L} (h₁ : D.blockGraph.Adj l₁ l) (h₂ : D.blockGraph.Adj l₂ l) :
      (∃ x, l₁ ∈ pg.pts x ∧ l₂ ∈ pg.pts x ∧ l ∈ pg.pts x) ↔ D.r - 3 ≤
        (univ.filter fun u => D.blockGraph.Adj u l₁ ∧ D.blockGraph.Adj u l₂ ∧
          D.blockGraph.Adj u l).card := by
    have h₁₂' : pg.graph.Adj l₁ l₂ := pg.graph_adj.2 ⟨h₁₂, p, by simpa [pg] using ⟨hp₁, hp₂⟩⟩
    have := pg.collinear_iff (by omega) hs h₁₂' (hpg ▸ h₁) (hpg ▸ h₂)
    simp only [hpg] at this
    rw [this]
    omega
  constructor
  · intro hp
    by_cases h₁ : l = l₁
    · exact Or.inl h₁
    by_cases h₂ : l = l₂
    · exact Or.inr (Or.inl h₂)
    have ha₁ : D.blockGraph.Adj l₁ l := ⟨Ne.symm h₁, p, mem_inter.2 ⟨hp₁, hp⟩⟩
    have ha₂ : D.blockGraph.Adj l₂ l := ⟨Ne.symm h₂, p, mem_inter.2 ⟨hp₂, hp⟩⟩
    exact Or.inr (Or.inr ⟨ha₁.symm, ha₂.symm, (key ha₁ ha₂).1 ⟨p, by simp [pg, hp₁, hp₂, hp]⟩⟩)
  · rintro (rfl | rfl | ⟨ha₁, ha₂, hcard⟩)
    · exact hp₁
    · exact hp₂
    · obtain ⟨x, hx₁, hx₂, hx⟩ := (key ha₁.symm ha₂.symm).2 hcard
      simp only [pg, mem_dual_pts] at hx₁ hx₂ hx
      by_cases hxp : x = p
      · exact hxp ▸ hx
      · exact absurd ((D.unique hxp).unique ⟨hx₁, hp₁⟩ ⟨hx₂, hp₂⟩) h₁₂

end SteinerSystem
