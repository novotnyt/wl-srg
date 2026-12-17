import Mathlib

/-!
# Partial geometries

A *partial geometry* `pg(s, t, α)` is a partial linear space in which each line has `s + 1` points,
each point lies on `t + 1` lines, and for every point `p` and line `l` with `p ∉ l` there are
exactly `α` lines through `p` meeting `l`.

Lines are indexed by a type `L` and given by their point sets `pts l`.

The main result is Lemma 3.5 of the paper (`PartialGeometry.collinear_iff`): if
`s > (t + 1)(α - 1)`, three pairwise collinear points lie on a common line iff they have at least
`s - 2` common neighbours in the point graph.
-/

open Finset

/-- A partial geometry `pg(s, t, α)` with points `P` and lines indexed by `L`. -/
structure PartialGeometry (P L : Type*) [Fintype P] [DecidableEq P] [Fintype L] (s t α : ℕ) where
  /-- The set of points of a line. -/
  pts : L → Finset P
  card_pts : ∀ l, (pts l).card = s + 1
  card_lines : ∀ p, (univ.filter fun l => p ∈ pts l).card = t + 1
  /-- Two distinct points lie on at most one common line. -/
  unique : ∀ ⦃p q : P⦄, p ≠ q → ∀ ⦃l l' : L⦄,
    p ∈ pts l → q ∈ pts l → p ∈ pts l' → q ∈ pts l' → l = l'
  /-- For `p ∉ l`, exactly `α` lines through `p` meet `l`. -/
  alpha : ∀ ⦃p : P⦄ ⦃l : L⦄, p ∉ pts l →
    (univ.filter fun l' => p ∈ pts l' ∧ (pts l ∩ pts l').Nonempty).card = α

namespace PartialGeometry

variable {P L : Type*} [Fintype P] [DecidableEq P] [Fintype L] {s t α : ℕ}
  (pg : PartialGeometry P L s t α)

/-- The point graph (collinearity graph) of a partial geometry. -/
def graph : SimpleGraph P where
  Adj p q := p ≠ q ∧ ∃ l, p ∈ pg.pts l ∧ q ∈ pg.pts l
  symm := ⟨fun _ _ ⟨h, l, hp, hq⟩ => ⟨Ne.symm h, l, hq, hp⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel pg.graph.Adj := fun p q => by
  unfold graph; infer_instance

theorem graph_adj {p q : P} : pg.graph.Adj p q ↔ p ≠ q ∧ ∃ l, p ∈ pg.pts l ∧ q ∈ pg.pts l :=
  Iff.rfl

/-- A point `p` off a line `l` is collinear with exactly `α` points of `l`: the map sending such a
point `y` to the line through `p` and `y` is a bijection onto the lines through `p` meeting `l`. -/
theorem card_filter_adj {p : P} {l : L} (hp : p ∉ pg.pts l) :
    ((pg.pts l).filter fun y => pg.graph.Adj p y).card = α := by
  refine (card_bij (fun y hy => (pg.graph_adj.1 (mem_filter.1 hy).2).2.choose)
    (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ h => ?_) (fun m hm => ?_)).trans (pg.alpha hp)
  · obtain ⟨hpm, hym⟩ := (pg.graph_adj.1 (mem_filter.1 hy).2).2.choose_spec
    exact mem_filter.2 ⟨mem_univ _, hpm, y, mem_inter.2 ⟨(mem_filter.1 hy).1, hym⟩⟩
  · obtain ⟨hpm, hy₁m⟩ := (pg.graph_adj.1 (mem_filter.1 hy₁).2).2.choose_spec
    obtain ⟨-, hy₂m⟩ := (pg.graph_adj.1 (mem_filter.1 hy₂).2).2.choose_spec
    rw [← h] at hy₂m
    by_contra hne
    exact hp (pg.unique hne (mem_filter.1 hy₁).1 (mem_filter.1 hy₂).1 hy₁m hy₂m ▸ hpm)
  · obtain ⟨-, hpm, z, hz⟩ := mem_filter.1 hm
    obtain ⟨hzl, hzm⟩ := mem_inter.1 hz
    have hpz : p ≠ z := fun h => hp (h ▸ hzl)
    have hz' : z ∈ (pg.pts l).filter fun y => pg.graph.Adj p y :=
      mem_filter.2 ⟨hzl, hpz, m, hpm, hzm⟩
    obtain ⟨hpm', hzm'⟩ := (pg.graph_adj.1 (mem_filter.1 hz').2).2.choose_spec
    exact ⟨z, hz', pg.unique hpz hpm' hzm' hpm hzm⟩

/-- The lines through a point. -/
def linesThrough (x : P) : Finset L := univ.filter fun l => x ∈ pg.pts l

variable {pg} in
theorem mem_linesThrough {x : P} {l : L} : l ∈ pg.linesThrough x ↔ x ∈ pg.pts l := by
  simp [linesThrough]

theorem card_linesThrough (x : P) : (pg.linesThrough x).card = t + 1 := pg.card_lines x

/-- Two distinct non-collinear points have `(t + 1) α` common neighbours. -/
theorem card_common_of_not_adj {x y : P} (hxy : x ≠ y) (hn : ¬ pg.graph.Adj x y) :
    (univ.filter fun z => pg.graph.Adj x z ∧ pg.graph.Adj y z).card = (t + 1) * α := by
  have hyl : ∀ l ∈ pg.linesThrough x, y ∉ pg.pts l := fun l hl hy =>
    hn ⟨hxy, l, (mem_filter.1 hl).2, hy⟩
  have hcn : (univ.filter fun z => pg.graph.Adj x z ∧ pg.graph.Adj y z) =
      (pg.linesThrough x).biUnion fun l => (pg.pts l).filter fun z => pg.graph.Adj y z := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, linesThrough]
    constructor
    · rintro ⟨⟨-, l, hx, hz⟩, hyz⟩
      exact ⟨l, hx, hz, hyz⟩
    · rintro ⟨l, hx, hz, hyz⟩
      have hxz : x ≠ z := by rintro rfl; exact hn hyz.symm
      exact ⟨⟨hxz, l, hx, hz⟩, hyz⟩
  rw [hcn, card_biUnion]
  · rw [sum_congr rfl fun l hl => pg.card_filter_adj (hyl l hl), sum_const, card_linesThrough,
      smul_eq_mul]
  · intro l hl l' hl' hll'
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    simp only [mem_filter] at hz hz'
    have hxz : x ≠ z := by rintro rfl; exact hn hz.2.symm
    exact hll' (pg.unique hxz (mem_filter.1 hl).2 hz.1 (mem_filter.1 hl').2 hz'.1)

/-- Two collinear points have `s - 1 + t (α - 1)` common neighbours: the other `s - 1` points of
their line, and `α - 1` points on each of the other `t` lines through the first point. -/
theorem card_common_of_adj [DecidableEq L] {x y : P} (hxy : pg.graph.Adj x y) :
    (univ.filter fun z => pg.graph.Adj x z ∧ pg.graph.Adj y z).card = s - 1 + t * (α - 1) := by
  obtain ⟨hne, l₀, hx₀, hy₀⟩ := hxy
  have hl₀ : l₀ ∈ pg.linesThrough x := mem_linesThrough.2 hx₀
  set f : L → Finset P := fun l => ((pg.pts l).filter fun z => pg.graph.Adj y z).erase x
  have hS : (univ.filter fun z => pg.graph.Adj x z ∧ pg.graph.Adj y z) =
      (((pg.pts l₀).erase x).erase y) ∪ ((pg.linesThrough x).erase l₀).biUnion f := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase, mem_biUnion, mem_linesThrough, f]
    constructor
    · rintro ⟨⟨hxz, l, hx, hz⟩, hyz⟩
      by_cases hl : l = l₀
      · subst hl
        exact Or.inl ⟨fun h => hyz.ne h.symm, Ne.symm hxz, hz⟩
      · exact Or.inr ⟨l, ⟨hl, hx⟩, Ne.symm hxz, hz, hyz⟩
    · rintro (⟨hzy, hzx, hz⟩ | ⟨l, ⟨-, hx⟩, hzx, hz, hyz⟩)
      · exact ⟨⟨Ne.symm hzx, l₀, hx₀, hz⟩, ⟨Ne.symm hzy, l₀, hy₀, hz⟩⟩
      · exact ⟨⟨Ne.symm hzx, l, hx, hz⟩, hyz⟩
  have hdisj : Disjoint (((pg.pts l₀).erase x).erase y) (((pg.linesThrough x).erase l₀).biUnion f) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨l, hl, hzl⟩ := mem_biUnion.1 hz'
    obtain ⟨hll₀, hxl⟩ := mem_erase.1 hl
    simp only [f, mem_erase, mem_filter] at hzl
    simp only [mem_erase] at hz
    exact hll₀ (pg.unique (Ne.symm hzl.1) (mem_linesThrough.1 hxl) hzl.2.1 hx₀ hz.2.2)
  have hf : ∀ l ∈ (pg.linesThrough x).erase l₀, (f l).card = α - 1 := by
    intro l hl
    obtain ⟨hll₀, hl⟩ := mem_erase.1 hl
    have hxl : x ∈ pg.pts l := mem_linesThrough.1 hl
    have hyl : y ∉ pg.pts l := fun hy => hll₀ (pg.unique hne hxl hy hx₀ hy₀)
    rw [card_erase_of_mem (mem_filter.2 ⟨hxl, ⟨Ne.symm hne, l₀, hy₀, hx₀⟩⟩),
      pg.card_filter_adj hyl]
  have hU : (((pg.linesThrough x).erase l₀).biUnion f).card = t * (α - 1) := by
    rw [card_biUnion, sum_congr rfl hf, sum_const, card_erase_of_mem hl₀, card_linesThrough,
      smul_eq_mul]
    · rfl
    · intro l hl l' hl' hll'
      rw [Function.onFun, disjoint_left]
      intro z hz hz'
      simp only [f, mem_erase, mem_filter] at hz hz'
      exact hll' (pg.unique (Ne.symm hz.1) (mem_linesThrough.1 (mem_erase.1 hl).2) hz.2.1
        (mem_linesThrough.1 (mem_erase.1 hl').2) hz'.2.1)
  rw [hS, card_union_of_disjoint hdisj, hU, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, hy₀⟩),
    card_erase_of_mem hx₀, pg.card_pts]
  rfl

/-- **Lemma 3.5.** Let `x₁, x₂, x₃` be pairwise collinear points of a partial geometry
`pg(s, t, α)` with `s > (t + 1)(α - 1)`. Then they lie on a common line if and only if they have at
least `s - 2` common neighbours. -/
theorem collinear_iff (hα : 1 ≤ α) (hs : (t + 1) * (α - 1) < s) {x₁ x₂ x₃ : P}
    (h₁₂ : pg.graph.Adj x₁ x₂) (h₁₃ : pg.graph.Adj x₁ x₃) (h₂₃ : pg.graph.Adj x₂ x₃) :
    (∃ l, x₁ ∈ pg.pts l ∧ x₂ ∈ pg.pts l ∧ x₃ ∈ pg.pts l) ↔
      s - 2 ≤ (univ.filter fun y =>
        pg.graph.Adj y x₁ ∧ pg.graph.Adj y x₂ ∧ pg.graph.Adj y x₃).card := by
  classical
  constructor
  · -- The points of the common line other than `x₁, x₂, x₃` are common neighbours.
    rintro ⟨l, h₁, h₂, h₃⟩
    have hx₂ : x₂ ∈ (pg.pts l).erase x₁ := mem_erase.2 ⟨h₁₂.ne.symm, h₂⟩
    have hx₃ : x₃ ∈ ((pg.pts l).erase x₁).erase x₂ :=
      mem_erase.2 ⟨h₂₃.ne.symm, mem_erase.2 ⟨h₁₃.ne.symm, h₃⟩⟩
    calc s - 2 = ((((pg.pts l).erase x₁).erase x₂).erase x₃).card := by
          rw [card_erase_of_mem hx₃, card_erase_of_mem hx₂, card_erase_of_mem h₁, pg.card_pts]
          omega
      _ ≤ _ := card_le_card fun y hy => by
          obtain ⟨hy₃, hy₂, hy₁, hy⟩ := by simpa only [mem_erase] using hy
          exact mem_filter.2 ⟨mem_univ _, ⟨hy₁, l, hy, h₁⟩, ⟨hy₂, l, hy, h₂⟩, ⟨hy₃, l, hy, h₃⟩⟩
  · /- Conversely, let `l` be the line through `x₁, x₂` and suppose `x₃ ∉ l`. The set `C` of common
    neighbours of `x₁, x₂` has at most `(s - 1) + t (α - 1)` elements, and it contains `W`, `x₃`
    and the `s + 1 - α` points of `l` not collinear with `x₃`. -/
    intro hW
    by_contra hcol
    obtain ⟨l, h₁, h₂⟩ := (pg.graph_adj.1 h₁₂).2
    have h₃ : x₃ ∉ pg.pts l := fun h₃ => hcol ⟨l, h₁, h₂, h₃⟩
    set W := univ.filter fun y => pg.graph.Adj y x₁ ∧ pg.graph.Adj y x₂ ∧ pg.graph.Adj y x₃
    set C := univ.filter fun y => pg.graph.Adj y x₁ ∧ pg.graph.Adj y x₂
    set D := (pg.pts l).filter fun y => ¬pg.graph.Adj x₃ y
    have hD : D.card + α = s + 1 := by
      rw [← pg.card_filter_adj h₃, ← pg.card_pts l, add_comm]
      convert card_filter_add_card_filter_not (s := pg.pts l) fun y => pg.graph.Adj x₃ y
    -- `W`, `D` and `{x₃}` are disjoint subsets of `C`.
    have hWD : Disjoint W D := disjoint_left.2 fun y hyW hyD =>
      (mem_filter.1 hyD).2 (mem_filter.1 hyW).2.2.2.symm
    have hx₃ : x₃ ∉ W ∪ D := by
      simp only [W, D, mem_union, mem_filter, SimpleGraph.irrefl, and_false, h₃, false_and,
        or_self, not_false_eq_true]
    have hsub : insert x₃ (W ∪ D) ⊆ C := by
      intro y hy
      simp only [W, C, D, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hy ⊢
      rcases hy with rfl | ⟨hy₁, hy₂, -⟩ | ⟨hyl, hy⟩
      · exact ⟨h₁₃.symm, h₂₃.symm⟩
      · exact ⟨hy₁, hy₂⟩
      · refine ⟨⟨?_, l, hyl, h₁⟩, ⟨?_, l, hyl, h₂⟩⟩ <;> rintro rfl
        exacts [hy h₁₃.symm, hy h₂₃.symm]
    have hWC : W.card + D.card + 1 ≤ C.card := by
      rw [← card_union_of_disjoint hWD, ← card_insert_of_notMem hx₃]
      exact card_le_card hsub
    -- Counting `C` along the lines `m` through `x₂`: each `m ≠ l` contributes `α - 1` points.
    set T := univ.filter fun m => x₂ ∈ pg.pts m
    set g := fun m => ((pg.pts m).filter fun y => pg.graph.Adj x₁ y).erase x₂
    have hlT : l ∈ T := mem_filter.2 ⟨mem_univ _, h₂⟩
    have hCT : C ⊆ T.biUnion g := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := (mem_filter.1 hy).2
      obtain ⟨hne, m, hym, hx₂m⟩ := pg.graph_adj.1 hy₂
      exact mem_biUnion.2 ⟨m, mem_filter.2 ⟨mem_univ _, hx₂m⟩,
        mem_erase.2 ⟨hne, mem_filter.2 ⟨hym, hy₁.symm⟩⟩⟩
    have hgl : (g l).card ≤ s - 1 := by
      have hx₂ : x₂ ∈ (pg.pts l).erase x₁ := mem_erase.2 ⟨h₁₂.ne.symm, h₂⟩
      calc (g l).card ≤ (((pg.pts l).erase x₁).erase x₂).card := card_le_card fun y hy => by
            obtain ⟨hy₂, hyl, hy₁⟩ := by simpa only [g, mem_erase, mem_filter] using hy
            exact mem_erase.2 ⟨hy₂, mem_erase.2 ⟨hy₁.ne.symm, hyl⟩⟩
        _ = s - 1 := by
          rw [card_erase_of_mem hx₂, card_erase_of_mem h₁, pg.card_pts]
          omega
    have hgm : ∀ m ∈ T.erase l, (g m).card = α - 1 := by
      intro m hm
      obtain ⟨hml, hm⟩ := mem_erase.1 hm
      have hx₂m := (mem_filter.1 hm).2
      have hx₁m : x₁ ∉ pg.pts m := fun hx₁m => hml (pg.unique h₁₂.ne h₁ h₂ hx₁m hx₂m).symm
      rw [card_erase_of_mem (mem_filter.2 ⟨hx₂m, h₁₂⟩), pg.card_filter_adj hx₁m]
    have hC : C.card ≤ (s - 1) + t * (α - 1) :=
      calc C.card ≤ (T.biUnion g).card := card_le_card hCT
        _ ≤ ∑ m ∈ T, (g m).card := card_biUnion_le
        _ = (g l).card + ∑ m ∈ T.erase l, (g m).card := (add_sum_erase _ _ hlT).symm
        _ ≤ (s - 1) + t * (α - 1) := by
          rw [sum_const_nat hgm, card_erase_of_mem hlT, pg.card_lines, Nat.add_sub_cancel]
          exact Nat.add_le_add_right hgl _
    have : (t + 1) * (α - 1) = t * (α - 1) + (α - 1) := add_one_mul _ _
    omega

end PartialGeometry
