import SRG.LatinSquare.Basic
import SRG.Steiner.Basic

/-! # The two exceptional families

Rook graphs are nets with two parallel classes. Triangular graphs are block
graphs of Steiner systems with block size two.
-/

open Finset

namespace WL

/-- The `q × q` rook's graph. -/
def rookGraph (Q : Type*) : SimpleGraph (Q × Q) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨Ne.symm h, h'.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {Q : Type*} [DecidableEq Q] : DecidableRel (rookGraph Q).Adj := fun x y => by
  unfold rookGraph; infer_instance

theorem rookGraph_adj {Q : Type*} {x y : Q × Q} :
    (rookGraph Q).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2) := Iff.rfl

/-- The triangular graph `T(X)`: the `2`-subsets of `X`, adjacent iff they are distinct and
meet. -/
def triGraph (X : Type*) : SimpleGraph {s : Finset X // s.card = 2} where
  Adj s t := s ≠ t ∧ ∃ a ∈ s.1, a ∈ t.1
  symm := ⟨fun _ _ ⟨h, a, ha, hb⟩ => ⟨Ne.symm h, a, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {X : Type*} [DecidableEq X] : DecidableRel (triGraph X).Adj := fun s t => by
  unfold triGraph; infer_instance

theorem triGraph_adj {X : Type*} {s t : {s : Finset X // s.card = 2}} :
    (triGraph X).Adj s t ↔ s ≠ t ∧ ∃ a ∈ s.1, a ∈ t.1 := Iff.rfl

/-- The triangular graph is functorial in bijections. -/
def triGraphCongr {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    triGraph X ≃g triGraph Y where
  toEquiv := Equiv.subtypeEquiv (Equiv.finsetCongr e) fun s => by simp
  map_rel_iff' {s t} := by
    simp only [Equiv.subtypeEquiv_apply, triGraph_adj, ne_eq, Equiv.finsetCongr_apply,
      mem_map_equiv, Subtype.ext_iff, Finset.map_inj]
    constructor
    · rintro ⟨h, a, ha, hb⟩; exact ⟨h, e.symm a, ha, hb⟩
    · rintro ⟨h, a, ha, hb⟩; exact ⟨h, e a, by simpa using ha, by simpa using hb⟩

end WL

namespace OrthQuasigroups

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- For `m = 2` the Latin square graph is the rook's graph. -/
def rookIso (S : OrthQuasigroups Q 0) : WL.rookGraph Q ≃g S.graph where
  toEquiv := Equiv.refl _
  map_rel_iff' {x y} := by
    simp only [Equiv.refl_apply, graph_adj, WL.rookGraph_adj]
    refine and_congr_right' ⟨fun ⟨i, hi⟩ => ?_, fun h => ?_⟩
    · obtain ⟨i, hi'⟩ := i
      interval_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rcases h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩

end OrthQuasigroups

namespace SteinerSystem

variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- The points of a line of `S(2, 2, v)`, as a `2`-subset. -/
def toTwoSet (D : SteinerSystem P L 2) (l : L) : {s : Finset P // s.card = 2} :=
  ⟨D.pts l, D.card_pts l⟩

omit [Fintype P] [Fintype L] [DecidableEq L] in
theorem toTwoSet_bijective (D : SteinerSystem P L 2) : Function.Bijective D.toTwoSet := by
  constructor
  · intro l l' h
    have h' : D.pts l = D.pts l' := congrArg Subtype.val h
    obtain ⟨a, b, hab, hl⟩ := Finset.card_eq_two.1 (D.card_pts l)
    have ha : a ∈ D.pts l := by rw [hl]; simp
    have hb : b ∈ D.pts l := by rw [hl]; simp
    exact (D.unique hab).unique ⟨ha, hb⟩ ⟨h' ▸ ha, h' ▸ hb⟩
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    obtain ⟨l, ⟨ha, hb⟩, -⟩ := D.unique hab
    refine ⟨l, Subtype.ext ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ha
      · exact hb
    · exact (D.card_pts l).le.trans hs.ge

/-- The block graph of `S(2, 2, v)` is the triangular graph `T(v)`. -/
noncomputable def triIso (D : SteinerSystem P L 2) : D.blockGraph ≃g WL.triGraph P where
  toEquiv := Equiv.ofBijective _ D.toTwoSet_bijective
  map_rel_iff' {l l'} := by
    simp only [Equiv.ofBijective_apply, WL.triGraph_adj, D.toTwoSet_bijective.1.ne_iff]
    simp only [toTwoSet, blockGraph, Finset.Nonempty, Finset.mem_inter]

end SteinerSystem
