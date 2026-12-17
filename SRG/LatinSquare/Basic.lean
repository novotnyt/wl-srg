import Mathlib

/-!
# Quasigroups and Latin square graphs

A *quasigroup* is a binary operation for which all left and right multiplications are bijective.
A *system of `m - 2` pairwise orthogonal quasigroups* on `Q` is a family `(·ᵢ)` of quasigroup
operations (here indexed by `Fin j` with `j = m - 2`) such that `a ·ᵢ b = a' ·ᵢ b'` and
`a ·ᵢ' b = a' ·ᵢ' b'` for `i ≠ i'` imply `(a, b) = (a', b')`.

The *Latin square graph* `G(𝒬) ∈ LS_m(n)` has the vertices `(a, b, a ·₁ b, …, a ·ⱼ b)` for
`a, b ∈ Q`, which we identify with `(a, b) ∈ Q × Q`. Two distinct vertices are adjacent iff they
agree in some coordinate. (The paper asks for *exactly one* coordinate; for distinct vertices this
is equivalent by orthogonality, see `OrthQuasigroups.adj_iff_existsUnique` in
`SRG.LatinSquare.Lines`.)

The lines of the graph are the sets `{x | coordᵢ x = c}`; they form a partial geometry
`pg(n - 1, m - 1, m - 1)` whose point graph is `G(𝒬)` (see `SRG.LatinSquare.Lines`).
-/

open Finset

/-- A quasigroup operation: all left and right multiplications are bijections. -/
def IsQuasigroup {Q : Type*} (op : Q → Q → Q) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧ ∀ b, Function.Bijective fun a => op a b

/-- A system of `j` (`= m - 2`) pairwise orthogonal quasigroups on `Q`. -/
structure OrthQuasigroups (Q : Type*) (j : ℕ) where
  op : Fin j → Q → Q → Q
  isQuasigroup : ∀ i, IsQuasigroup (op i)
  orth : ∀ i i', i ≠ i' → ∀ a b a' b' : Q,
    op i a b = op i a' b' → op i' a b = op i' a' b' → a = a' ∧ b = b'

namespace OrthQuasigroups

variable {Q : Type*} {j : ℕ} (S : OrthQuasigroups Q j)

/-- The `m = j + 2` coordinates `(a, b, a ·₁ b, …, a ·ⱼ b)` of the vertex `(a, b)`. -/
def coord : Fin (j + 2) → Q × Q → Q :=
  Fin.cases Prod.fst (Fin.cases Prod.snd fun i x => S.op i x.1 x.2)

@[simp] theorem coord_zero (x : Q × Q) : S.coord 0 x = x.1 := rfl
@[simp] theorem coord_one (x : Q × Q) : S.coord 1 x = x.2 := rfl
@[simp] theorem coord_succ_succ (i : Fin j) (x : Q × Q) :
    S.coord i.succ.succ x = S.op i x.1 x.2 := rfl

/-- The Latin square graph `G(𝒬)`. -/
def graph : SimpleGraph (Q × Q) where
  Adj x y := x ≠ y ∧ ∃ i, S.coord i x = S.coord i y
  symm := ⟨fun _ _ ⟨h, i, hi⟩ => ⟨Ne.symm h, i, hi.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj {x y : Q × Q} : S.graph.Adj x y ↔ x ≠ y ∧ ∃ i, S.coord i x = S.coord i y :=
  Iff.rfl

instance [DecidableEq Q] : DecidableRel S.graph.Adj := fun x y => by
  unfold graph; infer_instance

end OrthQuasigroups
