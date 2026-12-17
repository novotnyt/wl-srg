import Mathlib

/-!
# Colour refinement (1-WL)

Colour refinement on a graph `G` with an initial vertex colouring `c`: the partition in round
`t + 1` refines the partition in round `t` by the multiset of colours of neighbours. We represent
the colouring of round `t` by the partition (`Setoid`) it induces.

Colour refinement *discretises* `(G, c)` if some round has only singleton classes.
-/

open Finset

namespace CR

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One round of colour refinement on the partition `π`. -/
def refine (π : Setoid V) : Setoid V :=
  Setoid.ker fun x => (Quotient.mk π x, (univ.filter (G.Adj x)).val.map (Quotient.mk π))

/-- The partition computed by colour refinement in round `t`, starting from the colouring `c`. -/
def part {α : Type*} (c : V → α) : ℕ → Setoid V
  | 0 => Setoid.ker c
  | t + 1 => refine G (part c t)

/-- Colour refinement on `(G, c)` produces the discrete colouring. -/
def Discrete {α : Type*} (c : V → α) : Prop :=
  ∃ t, ∀ x y, part G c t x y → x = y

theorem refine_iff (π : Setoid V) (x y : V) :
    refine G π x y ↔ π x y ∧
      (univ.filter (G.Adj x)).val.map (Quotient.mk π) =
        (univ.filter (G.Adj y)).val.map (Quotient.mk π) := by
  unfold refine
  rw [Setoid.ker_def, Prod.mk.injEq, Quotient.eq]

theorem part_succ_iff {α : Type*} (c : V → α) (t : ℕ) (x y : V) :
    part G c (t + 1) x y ↔ part G c t x y ∧
      (univ.filter (G.Adj x)).val.map (Quotient.mk (part G c t)) =
        (univ.filter (G.Adj y)).val.map (Quotient.mk (part G c t)) :=
  refine_iff G _ x y

theorem part_zero_iff {α : Type*} (c : V → α) (x y : V) : part G c 0 x y ↔ c x = c y :=
  Setoid.ker_def

/-- Round colours for comparing *different* graphs from the constant initial colouring.
Unlike the quotients in `part`, their type is independent of the vertex type. -/
def Colour : ℕ → Type
  | 0 => Unit
  | r + 1 => Colour r × Multiset (Colour r)

def colour : (r : ℕ) → V → Colour r
  | 0, _ => ()
  | r + 1, x =>
    ((colour r x, (univ.filter (G.Adj x)).val.map (colour r)) :
      Colour r × Multiset (Colour r))

def hist (r : ℕ) : Multiset (Colour r) := univ.val.map (colour G r)

/-- A bijection matching the neighbours of two vertices and their colours matches
the multisets used in the next refinement step. -/
theorem map_neighbors {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x : V) (y : W) (f : V ≃ W) (ha : ∀ z, G.Adj x z ↔ H.Adj y (f z))
    (r : ℕ) (hc : ∀ z, colour G r z = colour H r (f z)) :
    (univ.filter (G.Adj x)).val.map (colour G r) =
      (univ.filter (H.Adj y)).val.map (colour H r) := by
  have he : univ.filter (H.Adj y) = (univ.filter (G.Adj x)).map f.toEmbedding := by
    ext z
    obtain ⟨z, rfl⟩ := f.surjective z
    simp [ha]
  rw [he, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => hc z

end CR
