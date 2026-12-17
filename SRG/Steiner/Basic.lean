import WL.ColourRefinement

/-!
# Steiner 2-designs

A Steiner 2-design `S(2, k, v)` is a set `P` of `v` points with a family of `k`-element blocks
(lines), indexed by `L`, such that every two distinct points lie on exactly one common line.

* `SteinerSystem.blockGraph`: the line graph (block graph) — lines, adjacent iff they intersect;
* `SteinerSystem.incidenceGraph`: the bipartite point–line incidence graph;
* `SteinerSystem.indivColouring S`: the initial colouring of the incidence graph in which the points
  of `S` are individualised;
* `SteinerSystem.r`: the replication number `r = (v - 1)/(k - 1)`.
-/

open Finset

/-- A Steiner 2-design `S(2, k, v)` on the points `P` (with `v = |P|`). -/
structure SteinerSystem (P L : Type*) [DecidableEq P] (k : ℕ) where
  /-- The set of points of a line (block). -/
  pts : L → Finset P
  card_pts : ∀ l, (pts l).card = k
  /-- Every two distinct points lie on exactly one common line. -/
  unique : ∀ ⦃p q : P⦄, p ≠ q → ∃! l, p ∈ pts l ∧ q ∈ pts l

namespace SteinerSystem

variable {P L : Type*} [DecidableEq P] {k : ℕ} (D : SteinerSystem P L k)

/-- The line graph (block graph) of a Steiner system. -/
def blockGraph : SimpleGraph L where
  Adj l l' := l ≠ l' ∧ (D.pts l ∩ D.pts l').Nonempty
  symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨Ne.symm h, by rw [inter_comm]; exact hne⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq L] : DecidableRel D.blockGraph.Adj := fun l l' => by
  unfold blockGraph; infer_instance

/-- The point–line incidence graph of a Steiner system. -/
def incidenceGraph : SimpleGraph (P ⊕ L) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inr l => p ∈ D.pts l
    | Sum.inr l, Sum.inl p => p ∈ D.pts l
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h => by cases x <;> simp_all⟩

instance : DecidableRel D.incidenceGraph.Adj := fun x y => by
  cases x <;> cases y <;> unfold incidenceGraph <;> infer_instance

@[simp] theorem inc_adj_inl_inr {p : P} {l : L} :
    D.incidenceGraph.Adj (Sum.inl p) (Sum.inr l) ↔ p ∈ D.pts l := Iff.rfl

@[simp] theorem inc_adj_inr_inl {p : P} {l : L} :
    D.incidenceGraph.Adj (Sum.inr l) (Sum.inl p) ↔ p ∈ D.pts l := Iff.rfl

@[simp] theorem inc_not_adj_inl_inl {p q : P} : ¬ D.incidenceGraph.Adj (Sum.inl p) (Sum.inl q) :=
  id

@[simp] theorem inc_not_adj_inr_inr {l l' : L} :
    ¬ D.incidenceGraph.Adj (Sum.inr l) (Sum.inr l') := id

/-- The initial colouring of the incidence graph after individualising the points of `S`. -/
@[nolint unusedArguments]
def indivColouring (_D : SteinerSystem P L k) (S : Finset P) : P ⊕ L → Bool × Option P :=
  Sum.elim (fun p => (false, if p ∈ S then some p else none)) fun _ => (true, none)

variable [Fintype P] [Fintype L]

/-- The replication number `r = (v - 1) / (k - 1)`. -/
@[nolint unusedArguments]
def r (_D : SteinerSystem P L k) : ℕ := (Fintype.card P - 1) / (k - 1)

end SteinerSystem
