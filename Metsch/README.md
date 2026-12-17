# `Metsch`: large cliques through every edge of a strongly regular graph

A formalisation of a weak form of the theorem of

> K. Metsch, *Improvement of Bruck's completion theorem*, Des. Codes Cryptogr. 1 (1991)

as quoted in Theorem 2.2 of Koolen–Lv–Markowsky–Park (arXiv:2506.04964, v2), which also cites
Result 2.1 of Metsch, Europ. J. Combin. 20 (1999). Only the existence of a large clique through
every edge is formalised (see [Deviations](#deviations-from-the-paper)).

It is stated as `MetschCliques` in `Metsch/Statement.lean` and proved here without hypotheses. It
is used for the Koolen–Lv–Markowsky–Park theorem (`KLMP.klmp_main` in `KLMP/Assembly.lean`); the
counting lemmas of `Metsch/Basic.lean` are also used in `KLMP/Metsch.lean`, `KLMP/MuOne.lean` and
`KLMP/Thm43.lean`. No `sorry`, no added axioms. The library imports only Mathlib. Paths below are
relative to `leanproof/`; all declarations except the statement `MetschCliques` are in the
namespace `Metsch`.

## Statement

`Metsch/MainTheorem.lean`:

```lean
theorem Metsch.metschCliques : MetschCliques
```

where (`Metsch/Statement.lean`)

```lean
def MetschCliques : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ σ : ℕ), G.IsSRGWith n k ℓ μ → G ≠ ⊤ → 0 < μ → 2 ≤ σ →
    ((μ : ℤ) - 1) * (σ * (σ + 1)) < 2 * (((σ : ℤ) + 1) * (ℓ + 1) - k) →
    ((μ : ℤ) - 1) * (2 * σ - 1) < ℓ + 1 →
    ∀ x y, G.Adj x y → ∃ C : Finset V, G.IsClique (C : Set V) ∧ x ∈ C ∧ y ∈ C ∧
      (ℓ : ℤ) + 2 - ((μ : ℤ) - 1) * (σ - 1) ≤ #C
```

In a non-complete strongly regular graph with parameters `(n, k, λ, μ)`, `μ ≥ 1`, satisfying
Metsch's two conditions

  (A) `2((σ + 1)(λ + 1) - k) > (μ - 1) σ (σ + 1)`,
  (B) `λ + 1 > (μ - 1)(2σ - 1)`

for some `σ ≥ 2`, every edge lies in a clique with at least `λ + 2 - (μ - 1)(σ - 1)` vertices.
The conditions are stated in `ℤ`. The underlying theorem `Metsch.exists_large_clique` states them
in `ℕ` and needs only `σ ≥ 1`.

## Proof outline

Let `G` be as above and `Γ(x)` the neighbourhood of `x`; write `N[y]` for `{y} ∪ Γ(y)`.

1. **Counting** (`Metsch/Basic.lean`). Adjacent vertices have `λ` common neighbours, distinct
   non-adjacent ones `μ`. For a neighbour `y` of `x`, `|N[y] ∩ Γ(x)| = λ + 1`; for non-adjacent
   neighbours `y ≠ y'` of `x`, the sets `N[y] ∩ Γ(x)` and `N[y'] ∩ Γ(x)` share at most `μ - 1`
   vertices. Bonferroni's inequality bounds `|⋃ A_i|` from below by `Σ |A_i| - Σ_{i<j} |A_i ∩ A_j|`.
2. **Claw bound** (from (A)). `Γ(x)` contains at most `σ` pairwise non-adjacent vertices: for
   `σ + 1` of them, Bonferroni's inequality for the sets `N[y_i] ∩ Γ(x)` gives
   `k ≥ (σ + 1)(λ + 1) - C(σ + 1, 2)(μ - 1)`, against (A).
3. **Large cliques** (from (A) and (B)). Let `xy` be an edge, `C = Γ(x) ∩ Γ(y)` (`λ` vertices),
   `D = Γ(x) \ N[y]`, and `W ⊆ D` a maximal set of pairwise non-adjacent vertices. With `y` it is
   pairwise non-adjacent in `Γ(x)`, so `|W| ≤ σ - 1`. Let `K ⊆ C` be the vertices with no neighbour
   in `W`.
   * A vertex `w ∈ W` has at most `μ - 1` neighbours in `C` (common neighbours of `y ≁ w` other
     than `x`), so `|K| ≥ λ - |W| (μ - 1)`.
   * A vertex `u ∈ K` has `λ` neighbours in `Γ(x)`. Those in `D` lie outside `W`, so by
     maximality each is adjacent to some `w ∈ W`: a common neighbour of `u ≁ w` other than `x`.
     Hence `u` has at least `λ - 1 - |W| (μ - 1)` neighbours in `C`.
   * Two non-adjacent `u, u' ∈ K` would have at least `λ - 2|W|(μ - 1)` common neighbours in `C`,
     and also `x` and `y`: so `μ ≥ λ + 2 - 2(σ - 1)(μ - 1)`, against (B).

   So `K` is a clique, and `K ∪ {x, y}` has at least `λ + 2 - (μ - 1)(σ - 1)` vertices.

## Paper ↔ Lean

| Paper | Lean | File |
|---|---|---|
| `λ` and `μ` common neighbours | `card_common_of_adj`, `card_common_of_not_adj` | `Metsch/Basic.lean` |
| `|N[y] ∩ Γ(x)| = λ + 1`, pairwise intersections at most `μ - 1` | `card_closedNbhd_inter`, `card_closedNbhd_inter_inter_le` | `Metsch/Basic.lean` |
| Bonferroni's inequality | `bonferroni` | `Metsch/Basic.lean` |
| claw bound from condition (1) of Theorem 2.2 of KLMP: at most `σ` pairwise non-adjacent vertices in `Γ(x)` | `card_coclique_le` | `Metsch/Cliques.lean` |
| Theorem 2.2 of KLMP, conditions (1) and (2): a large clique through every edge | `exists_large_clique` | `Metsch/Cliques.lean` |
| the statement, in the form used by KLMP | `MetschCliques`, `metschCliques` | `Metsch/Statement.lean`, `Metsch/MainTheorem.lean` |

## Deviations from the paper

1. **Weak form.** Metsch's theorem, as quoted in Theorem 2.2 of Koolen–Lv–Markowsky–Park, also
   states that the maximal cliques with at least `λ + 2 - (μ - 1)(σ - 1)` vertices are the lines
   of a partial linear space with point graph `G`, with at most `σ` lines through each vertex. Only
   the existence of the cliques is formalised here. The partial linear space and the bound on the
   number of lines are proved in the library `KLMP` (`KLMP.isLineSystem_metschLines`,
   `KLMP.IsLineSystem.tau_le` in `KLMP/Metsch.lean`).
2. **Strongly regular graphs.** Theorem 2.2 of Koolen–Lv–Markowsky–Park is stated for amply
   regular graphs. Here `G` is strongly regular (`SimpleGraph.IsSRGWith`), which is all the
   Koolen–Lv–Markowsky–Park theorem needs.
3. **Hypotheses of `MetschCliques`.** The statement assumes `σ ≥ 2` and `G ≠ ⊤`, which hold where
   it is used. The proof needs only `σ ≥ 1` (`exists_large_clique`) and does not use `G ≠ ⊤`.

## Files

| File | Contents |
|---|---|
| `Basic.lean` | Bonferroni's inequality; counting common neighbours in an SRG |
| `Cliques.lean` | the claw bound and large cliques through every edge |
| `Statement.lean` | the statement `MetschCliques` |
| `MainTheorem.lean` | `metschCliques` only |
