/-
# Partial geometries with `α = t` are nets

Let `pg` be a partial geometry `pg(s, t, t)` with `t = j + 1 ≥ 1`. Call two lines *parallel* if
they are equal or disjoint. A point `p` off a line `l` lies on `t + 1` lines, `t` of which meet `l`,
so exactly one line through `p` is parallel to `l` (`exists_par`, `eq_of_par`). Hence parallelism
is an equivalence relation (`par_trans`), and through every point there is exactly one line of
each class. The `t + 1` lines through a fixed point `p₀` represent the classes (`base`,
`exists_class`), and lines from different classes meet.

The line of class `i` through `x` is `crd i x`. Encoding the lines of class `i` by their meeting
points with a base line of another class, and those points by `Fin (s + 1)`, gives coordinates
`κ i x ∈ Fin (s + 1)` with `κ i x = κ i y ↔ crd i x = crd i y`. The first two coordinates identify
the points with `Fin (s + 1) × Fin (s + 1)`, every further class gives a quasigroup, these `j`
quasigroups are pairwise orthogonal, and the point graph of `pg` is the Latin square graph
`OrthQuasigroups.graph` (`exists_orthQuasigroups`).

This is the identification of `pg(s, t, t)` with nets in case (i) (`μ = m(m - 1)`) of Theorems 1.2
and 1.3 of Koolen–Lv–Markowsky–Park, which they take from Bruck.
-/
import KLMP.Steiner
import SRG.LatinSquare.Basic

open Finset

namespace KLMP.Net

variable {P L : Type*} [Fintype P] [DecidableEq P] [Fintype L] {s j : ℕ}
  {pg : PartialGeometry P L s (j + 1) (j + 1)}

/-! ### Parallel classes -/

variable (pg) in
/-- Two lines are parallel if they are equal or disjoint. -/
def Par (l l' : L) : Prop := l = l' ∨ Disjoint (pg.pts l) (pg.pts l')

theorem par_refl (l : L) : Par pg l l := Or.inl rfl

theorem par_symm {l l' : L} (h : Par pg l l') : Par pg l' l :=
  h.imp Eq.symm fun hd => hd.symm

/-- A point off `l` lies on exactly one line disjoint from `l`. -/
theorem card_disjoint {p : P} {l : L} (hp : p ∉ pg.pts l) :
    ((pg.linesThrough p).filter fun l' => Disjoint (pg.pts l) (pg.pts l')).card = 1 := by
  have h1 := pg.alpha hp
  have h2 : (univ.filter fun l' => p ∈ pg.pts l' ∧ (pg.pts l ∩ pg.pts l').Nonempty) =
      (pg.linesThrough p).filter fun l' => (pg.pts l ∩ pg.pts l').Nonempty := by
    ext l'
    simp [PartialGeometry.linesThrough]
  have h3 := card_filter_add_card_filter_not (s := pg.linesThrough p)
    (fun l' => (pg.pts l ∩ pg.pts l').Nonempty)
  have h4 : ((pg.linesThrough p).filter fun l' => ¬ (pg.pts l ∩ pg.pts l').Nonempty) =
      (pg.linesThrough p).filter fun l' => Disjoint (pg.pts l) (pg.pts l') := by
    apply filter_congr
    intro l' _
    rw [not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  rw [h4, PartialGeometry.card_linesThrough] at h3
  rw [h2] at h1
  omega

/-- Through a point there is at most one line parallel to a given line. -/
theorem eq_of_par {p : P} {l l₁ l₂ : L} (h₁ : p ∈ pg.pts l₁) (h₂ : p ∈ pg.pts l₂)
    (hp₁ : Par pg l l₁) (hp₂ : Par pg l l₂) : l₁ = l₂ := by
  by_cases hp : p ∈ pg.pts l
  · have e : ∀ {l'}, p ∈ pg.pts l' → Par pg l l' → l = l' := fun {_} h hpar =>
      hpar.resolve_right fun hd => disjoint_left.1 hd hp h
    exact (e h₁ hp₁).symm.trans (e h₂ hp₂)
  · have hd : ∀ {l'}, p ∈ pg.pts l' → Par pg l l' → Disjoint (pg.pts l) (pg.pts l') :=
      fun {_} h hpar => hpar.resolve_left fun he => hp (by rw [he]; exact h)
    exact card_le_one.1 (card_disjoint hp).le l₁
      (mem_filter.2 ⟨PartialGeometry.mem_linesThrough.2 h₁, hd h₁ hp₁⟩) l₂
      (mem_filter.2 ⟨PartialGeometry.mem_linesThrough.2 h₂, hd h₂ hp₂⟩)

/-- Through every point there is a line parallel to a given line. -/
theorem exists_par (l : L) (p : P) : ∃ l', p ∈ pg.pts l' ∧ Par pg l l' := by
  by_cases hp : p ∈ pg.pts l
  · exact ⟨l, hp, par_refl l⟩
  · obtain ⟨l', hl'⟩ := card_eq_one.1 (card_disjoint hp)
    have : l' ∈ (pg.linesThrough p).filter fun l' => Disjoint (pg.pts l) (pg.pts l') := by
      rw [hl']
      exact mem_singleton_self _
    obtain ⟨h1, h2⟩ := mem_filter.1 this
    exact ⟨l', PartialGeometry.mem_linesThrough.1 h1, Or.inr h2⟩

/-- Parallelism is transitive. -/
theorem par_trans {l₁ l₂ l₃ : L} (h₁ : Par pg l₁ l₂) (h₂ : Par pg l₂ l₃) : Par pg l₁ l₃ := by
  rcases h₁ with rfl | h₁
  · exact h₂
  rcases h₂ with rfl | h₂
  · exact Or.inr h₁
  by_cases h13 : l₁ = l₃
  · exact Or.inl h13
  refine Or.inr ?_
  by_contra hn
  obtain ⟨p, hp₁, hp₃⟩ := not_disjoint_iff.1 hn
  exact h13 (eq_of_par hp₁ hp₃ (Or.inr h₁.symm) (Or.inr h₂))

/-- Lines that are not parallel meet. -/
theorem exists_mem_of_not_par {l l' : L} (h : ¬ Par pg l l') :
    ∃ x, x ∈ pg.pts l ∧ x ∈ pg.pts l' :=
  not_disjoint_iff.1 fun hd => h (Or.inr hd)

/-! ### The classes, represented by the lines through `p₀` -/

variable (pg) in
/-- The lines through `p₀`, one for each parallel class. -/
noncomputable def base (p₀ : P) (i : Fin (j + 2)) : L :=
  ((pg.linesThrough p₀).equivFinOfCardEq (pg.card_linesThrough p₀)).symm i

theorem mem_base (p₀ : P) (i : Fin (j + 2)) : p₀ ∈ pg.pts (base pg p₀ i) :=
  PartialGeometry.mem_linesThrough.1 (((pg.linesThrough p₀).equivFinOfCardEq (pg.card_linesThrough p₀)).symm i).2

theorem base_injective (p₀ : P) : Function.Injective (base pg p₀) := fun _ _ h =>
  ((pg.linesThrough p₀).equivFinOfCardEq (pg.card_linesThrough p₀)).symm.injective
    (Subtype.ext h)

theorem par_base_iff {p₀ : P} {i i' : Fin (j + 2)} :
    Par pg (base pg p₀ i) (base pg p₀ i') ↔ i = i' := by
  constructor
  · intro h
    exact base_injective p₀ (eq_of_par (mem_base p₀ i) (mem_base p₀ i') (par_refl _) h)
  · rintro rfl
    exact par_refl _

/-- Every line is parallel to one of the base lines. -/
theorem exists_class (p₀ : P) (l : L) : ∃ i, Par pg (base pg p₀ i) l := by
  obtain ⟨l', hp₀, hpar⟩ := exists_par (pg := pg) l p₀
  set e := (pg.linesThrough p₀).equivFinOfCardEq (pg.card_linesThrough p₀)
  refine ⟨e ⟨l', PartialGeometry.mem_linesThrough.2 hp₀⟩, ?_⟩
  have : base pg p₀ (e ⟨l', PartialGeometry.mem_linesThrough.2 hp₀⟩) = l' := by
    simp only [base, e, Equiv.symm_apply_apply]
  rw [this]
  exact par_symm hpar

/-! ### The line of class `i` through a point -/

variable (pg) in
/-- The line of class `i` through `x`. -/
noncomputable def crd (p₀ : P) (i : Fin (j + 2)) (x : P) : L :=
  (exists_par (pg := pg) (base pg p₀ i) x).choose

variable {p₀ : P}

theorem mem_crd (i : Fin (j + 2)) (x : P) : x ∈ pg.pts (crd pg p₀ i x) :=
  (exists_par (pg := pg) (base pg p₀ i) x).choose_spec.1

theorem par_crd (i : Fin (j + 2)) (x : P) : Par pg (base pg p₀ i) (crd pg p₀ i x) :=
  (exists_par (pg := pg) (base pg p₀ i) x).choose_spec.2

theorem crd_eq {i : Fin (j + 2)} {x : P} {l : L} (hx : x ∈ pg.pts l)
    (hl : Par pg (base pg p₀ i) l) : crd pg p₀ i x = l :=
  eq_of_par (mem_crd i x) hx (par_crd i x) hl

/-- Lines of different classes are not parallel. -/
theorem not_par_of_ne {i i' : Fin (j + 2)} (hii : i ≠ i') {l l' : L}
    (hl : Par pg (base pg p₀ i) l) (hl' : Par pg (base pg p₀ i') l') : ¬ Par pg l l' := fun h =>
  hii (par_base_iff.1 (par_trans hl (par_trans h (par_symm hl'))))

/-- Two coordinates determine a point. -/
theorem eq_of_crd_eq {i i' : Fin (j + 2)} (hii : i ≠ i') {x y : P}
    (h : crd pg p₀ i x = crd pg p₀ i y) (h' : crd pg p₀ i' x = crd pg p₀ i' y) : x = y := by
  by_contra hxy
  have hy : y ∈ pg.pts (crd pg p₀ i x) := h ▸ mem_crd i y
  have hy' : y ∈ pg.pts (crd pg p₀ i' x) := h' ▸ mem_crd i' y
  have := pg.unique hxy (mem_crd i x) hy (mem_crd i' x) hy'
  exact not_par_of_ne hii (par_crd i x) (par_crd i' x) (by rw [this]; exact par_refl _)

/-- Two points are collinear iff they share a coordinate. -/
theorem adj_iff {x y : P} :
    pg.graph.Adj x y ↔ x ≠ y ∧ ∃ i, crd pg p₀ i x = crd pg p₀ i y := by
  rw [PartialGeometry.graph_adj]
  constructor
  · rintro ⟨hxy, l, hx, hy⟩
    obtain ⟨i, hi⟩ := exists_class (pg := pg) p₀ l
    exact ⟨hxy, i, (crd_eq hx hi).trans (crd_eq hy hi).symm⟩
  · rintro ⟨hxy, i, h⟩
    exact ⟨hxy, crd pg p₀ i x, mem_crd i x, h ▸ mem_crd i y⟩

/-! ### Coordinates in `Fin (s + 1)` -/

/-- A class different from `i`. -/
def other (i : Fin (j + 2)) : Fin (j + 2) := if i = 0 then 1 else 0

theorem other_ne (i : Fin (j + 2)) : other i ≠ i := by
  unfold other
  split_ifs with h
  · rw [h]
    exact fun h' => by simp at h'
  · exact fun h' => h h'.symm

variable (pg p₀) in
/-- The point of the base line of class `other i` on the line of class `i` through `x`. -/
noncomputable def foot (i : Fin (j + 2)) (x : P) : P :=
  if h : ∃ y, y ∈ pg.pts (base pg p₀ (other i)) ∧ y ∈ pg.pts (crd pg p₀ i x) then h.choose
  else p₀

theorem foot_spec (i : Fin (j + 2)) (x : P) :
    foot pg p₀ i x ∈ pg.pts (base pg p₀ (other i)) ∧
      foot pg p₀ i x ∈ pg.pts (crd pg p₀ i x) := by
  have h : ∃ y, y ∈ pg.pts (base pg p₀ (other i)) ∧ y ∈ pg.pts (crd pg p₀ i x) :=
    exists_mem_of_not_par (not_par_of_ne (other_ne i) (par_refl _) (par_crd i x))
  rw [foot, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem foot_congr {i : Fin (j + 2)} {x y : P} (h : crd pg p₀ i x = crd pg p₀ i y) :
    foot pg p₀ i x = foot pg p₀ i y := by
  simp only [foot, h]

/-- A point of the base line of class `other i` is its own foot. -/
theorem foot_self {i : Fin (j + 2)} {y : P} (hy : y ∈ pg.pts (base pg p₀ (other i))) :
    foot pg p₀ i y = y := by
  by_contra hne
  obtain ⟨h1, h2⟩ := foot_spec (pg := pg) (p₀ := p₀) i y
  have := pg.unique hne h1 hy h2 (mem_crd i y)
  exact not_par_of_ne (other_ne i) (par_refl _) (par_crd i y) (by rw [this]; exact par_refl _)

variable (pg p₀) in
/-- The coordinate of class `i` of `x`, in `Fin (s + 1)`. -/
noncomputable def κ (i : Fin (j + 2)) (x : P) : Fin (s + 1) :=
  (pg.pts (base pg p₀ (other i))).equivFinOfCardEq (pg.card_pts _)
    ⟨foot pg p₀ i x, (foot_spec i x).1⟩

theorem κ_eq_iff {i : Fin (j + 2)} {x y : P} :
    κ pg p₀ i x = κ pg p₀ i y ↔ crd pg p₀ i x = crd pg p₀ i y := by
  constructor
  · intro h
    have hf : foot pg p₀ i x = foot pg p₀ i y :=
      congrArg Subtype.val ((Equiv.injective _) h)
    have hx := crd_eq (foot_spec (pg := pg) (p₀ := p₀) i x).2 (par_crd i x)
    have hy := crd_eq (foot_spec (pg := pg) (p₀ := p₀) i y).2 (par_crd i y)
    rw [← hx, ← hy, hf]
  · intro h
    simp only [κ, foot_congr h]

/-- The first two coordinates. -/
noncomputable def vtx (x : P) : Fin (s + 1) × Fin (s + 1) := (κ pg p₀ 0 x, κ pg p₀ 1 x)

theorem zero_ne_one' : (0 : Fin (j + 2)) ≠ 1 := fun h => by simp at h

theorem vtx_bijective : Function.Bijective (vtx (pg := pg) (p₀ := p₀)) := by
  constructor
  · intro x y h
    simp only [vtx, Prod.mk.injEq] at h
    exact eq_of_crd_eq zero_ne_one' (κ_eq_iff.1 h.1) (κ_eq_iff.1 h.2)
  · rintro ⟨a, c⟩
    set e₁ := (pg.pts (base pg p₀ (other 0))).equivFinOfCardEq (pg.card_pts _)
    set e₀ := (pg.pts (base pg p₀ (other 1))).equivFinOfCardEq (pg.card_pts _)
    set y₁ := e₁.symm a
    set y₀ := e₀.symm c
    obtain ⟨x, hx₁, hx₀⟩ := exists_mem_of_not_par
      (not_par_of_ne zero_ne_one' (par_crd (pg := pg) (p₀ := p₀) 0 y₁.1) (par_crd 1 y₀.1))
    refine ⟨x, ?_⟩
    have h0 : crd pg p₀ 0 x = crd pg p₀ 0 y₁.1 := crd_eq hx₁ (par_crd 0 _)
    have h1 : crd pg p₀ 1 x = crd pg p₀ 1 y₀.1 := crd_eq hx₀ (par_crd 1 _)
    simp only [vtx, Prod.mk.injEq]
    constructor
    · rw [κ_eq_iff.2 h0, κ]
      have : foot pg p₀ 0 y₁.1 = y₁.1 := foot_self y₁.2
      simp only [this, Subtype.coe_eta, y₁, e₁, Equiv.apply_symm_apply]
    · rw [κ_eq_iff.2 h1, κ]
      have : foot pg p₀ 1 y₀.1 = y₀.1 := foot_self y₀.2
      simp only [this, Subtype.coe_eta, y₀, e₀, Equiv.apply_symm_apply]

variable (pg p₀) in
/-- The points as `Fin (s + 1) × Fin (s + 1)`. -/
noncomputable def φ : P ≃ Fin (s + 1) × Fin (s + 1) :=
  Equiv.ofBijective _ (vtx_bijective (pg := pg) (p₀ := p₀))

theorem φ_apply (x : P) : φ pg p₀ x = (κ pg p₀ 0 x, κ pg p₀ 1 x) := rfl

/-! ### The orthogonal quasigroups -/

variable (pg p₀) in
/-- The quasigroup of class `i + 2`. -/
noncomputable def op (i : Fin j) (a c : Fin (s + 1)) : Fin (s + 1) :=
  κ pg p₀ i.succ.succ ((φ pg p₀).symm (a, c))

theorem κ_zero_symm (a c : Fin (s + 1)) : κ pg p₀ 0 ((φ pg p₀).symm (a, c)) = a := by
  have := congrArg Prod.fst ((φ pg p₀).apply_symm_apply (a, c))
  rwa [φ_apply] at this

theorem κ_one_symm (a c : Fin (s + 1)) : κ pg p₀ 1 ((φ pg p₀).symm (a, c)) = c := by
  have := congrArg Prod.snd ((φ pg p₀).apply_symm_apply (a, c))
  rwa [φ_apply] at this

theorem succ_succ_ne_zero (i : Fin j) : (i.succ.succ : Fin (j + 2)) ≠ 0 :=
  Fin.succ_ne_zero _

theorem succ_succ_ne_one (i : Fin j) : (i.succ.succ : Fin (j + 2)) ≠ 1 := fun h => by
  simp [Fin.ext_iff] at h

variable (pg p₀) in
/-- The net as a system of `j` pairwise orthogonal quasigroups. -/
noncomputable def orthQuasigroups : OrthQuasigroups (Fin (s + 1)) j where
  op := op pg p₀
  isQuasigroup i := by
    refine ⟨fun a => Finite.injective_iff_bijective.1 fun c c' h => ?_,
      fun c => Finite.injective_iff_bijective.1 fun a a' h => ?_⟩
    · have hx := eq_of_crd_eq (succ_succ_ne_zero i).symm
        (κ_eq_iff.1 ((κ_zero_symm a c).trans (κ_zero_symm a c').symm)) (κ_eq_iff.1 h)
      simpa using congrArg Prod.snd ((φ pg p₀).symm.injective hx)
    · have hx := eq_of_crd_eq (succ_succ_ne_one i).symm
        (κ_eq_iff.1 ((κ_one_symm a c).trans (κ_one_symm a' c).symm)) (κ_eq_iff.1 h)
      simpa using congrArg Prod.fst ((φ pg p₀).symm.injective hx)
  orth i i' hii a b a' b' h h' := by
    have hne : (i.succ.succ : Fin (j + 2)) ≠ i'.succ.succ := fun e =>
      hii (Fin.succ_injective _ (Fin.succ_injective _ e))
    have hx := eq_of_crd_eq hne (κ_eq_iff.1 h) (κ_eq_iff.1 h')
    have := (φ pg p₀).symm.injective hx
    simp only [Prod.mk.injEq] at this
    exact this

theorem coord_φ (x : P) (idx : Fin (j + 2)) :
    (orthQuasigroups pg p₀).coord idx (φ pg p₀ x) = κ pg p₀ idx x := by
  induction idx using Fin.cases with
  | zero => rfl
  | succ i' =>
    induction i' using Fin.cases with
    | zero => rw [Fin.succ_zero_eq_one]; rfl
    | succ i =>
      rw [OrthQuasigroups.coord_succ_succ]
      show κ pg p₀ i.succ.succ ((φ pg p₀).symm (φ pg p₀ x)) = _
      rw [Equiv.symm_apply_apply]

/-- **Partial geometries with `α = t` are nets**: the point graph of `pg(s, j + 1, j + 1)` is the
Latin square graph of a system of `j` pairwise orthogonal quasigroups of order `s + 1`. -/
theorem exists_orthQuasigroups (pg : PartialGeometry P L s (j + 1) (j + 1)) (p₀ : P) :
    ∃ S : OrthQuasigroups (Fin (s + 1)) j, Nonempty (pg.graph ≃g S.graph) := by
  refine ⟨orthQuasigroups pg p₀, ⟨⟨φ pg p₀, fun {x y} => ?_⟩⟩⟩
  rw [OrthQuasigroups.graph_adj, adj_iff (p₀ := p₀)]
  simp only [coord_φ, κ_eq_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]

end KLMP.Net
