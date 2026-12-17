# `KLMP`: the Koolen–Lv–Markowsky–Park theorem

A formalisation of the case `λ > 3mμ` of Theorem 1.3 of

> J. H. Koolen, C. Lv, G. Markowsky, J. Park, *An improved bound for strongly regular graphs with
> smallest eigenvalue `-m`*, arXiv:2506.04964 (v2, January 2026).

The proof is complete and has no hypotheses. It uses two classical results (see
[Classical results](#classical-results)), both proved in this project: Metsch's theorem, in a weak
form, in the library [`Metsch`](../Metsch/) (`Metsch.metschCliques`), and Neumaier's bound for
partial geometries in the library [`Neumaier`](../Neumaier/) (`Neumaier.neumaierPG`). No `sorry`,
no added axioms: `#print axioms KLMP.klmp` reports only `propext`, `Classical.choice`,
`Quot.sound`. Paths below are relative to `leanproof/`; all declarations of this library except the
statement `KLMP` are in the namespace `KLMP`.

Dependencies: `SRG`, `Metsch` (the theorem `Metsch.metschCliques` and the counting lemmas of
`Metsch/Basic.lean`) and `Neumaier` (the theorem `Neumaier.neumaierPG`). The theorem `KLMP.klmp` is
used for Theorem 1.1 (`SRGLogUpperBound`).

## Statement

`KLMP/Statement.lean` (imports only `SRG`):

```lean
def KLMP : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n d ℓ μ m : ℕ), G.IsSRGWith n d ℓ μ → G ≠ ⊤ → 0 < μ → μ < d → 2 ≤ m →
    srgEigS d ℓ μ = -(m : ℝ) → 3 * m * μ < ℓ →
    (∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (S : OrthQuasigroups Q (m - 2)),
        Nonempty (G ≃g S.graph)) ∨
    (∃ (P L : Type) (_ : Fintype P) (_ : DecidableEq P) (_ : Fintype L) (_ : DecidableEq L)
        (D : SteinerSystem P L m), Nonempty (G ≃g D.blockGraph))
```

A primitive SRG (`0 < μ < d`) with smallest eigenvalue `-m`, `m ≥ 2`, and `λ > 3mμ` is the point
graph of a net with `m` parallel classes (`m - 2` mutually orthogonal Latin squares) or the block
graph of a Steiner `2`-design with block size `m`. This is the form used as Theorem 4.1 of the WL
paper, in the proof of Theorem 1.1 (`SRGLogUpperBound.wl_dim_le_log`). Since
`3mμ > (8/3) m (μ - 1) - (2/3) μ + 3m - 10/3 = f(m, μ)`, it follows from the paper's Theorem 1.3.

The main theorem, `KLMP/MainTheorem.lean`:

```lean
theorem KLMP.klmp : KLMP
```

## Proof outline

Write `θ ≥ 0` for the other nontrivial eigenvalue, so `θ - m = λ - μ`, `k - μ = θ m` and
`k = μ + m (λ + m - μ)`. The last step is `klmp_main` (`KLMP/Assembly.lean`).

1. **`μ = 1` is impossible.** The maximal cliques with at least two vertices form a line system,
   every line has at least `λ + 2` vertices, and there is no Delsarte vertex. So `n ≤ |L|`
   (Lemma 3.2), and double counting gives `(λ + 1)(λ + 2) ≤ k = m (λ + m - 1) + 1`, which fails
   for `λ > 3m`.
2. **Metsch's partial linear space.** Let `μ ≥ 2`, `d = ⌈m / 2⌉`, `σ = m + d - 1` and
   `c = λ + 2 - (μ - 1)(σ - 1)`. Metsch's two conditions hold, so every edge lies in a clique with
   at least `c` vertices (`Metsch.metschCliques`). The maximal cliques with at least `c` vertices
   then form a line system with at most `σ` lines per vertex (`KLMP/Metsch.lean`).
3. **Geometric parameters.** By Lemmas 3.2 and 3.3 there are two Delsarte vertices (on exactly
   `m` lines). So `μ = m α` with `1 ≤ α ≤ m` (Lemma 3.5), `k = m s` and
   `λ + 1 = s + (m - 1)(α - 1)`. Also `s ≥ (3m - 1) μ + 3`.
4. **Every vertex is a Delsarte vertex** (Theorem 4.3), with `δ` least such that
   `δ (δ - 1) ≥ m`. The lines then form a partial geometry `pg(s, m - 1, α)` with point graph `G`.
5. **Neumaier's bound** `s ≤ (m - α)² (2α - 1)` (`Neumaier.neumaierPG`) rules out `α ≤ m - 2`, as
   `s > 2 m² α`. So `μ = m (m - 1)` (a net, hence Latin squares) or `μ = m²` (the dual of a
   Steiner `2`-design, hence a block graph).

## Paper ↔ Lean

| Paper | Lean | File |
|---|---|---|
| Delsarte bound `m (|C| - 1) ≤ k` (§2.2) | `card_clique_le` | `KLMP/Delsarte.lean` |
| Lemma 2.1 (a vertex off a Delsarte clique has `μ / m` neighbours on it; the paper cites [BvM, Lemma 8.6.6]) | `card_filter_adj_of_delsarte` | `KLMP/Delsarte.lean` |
| positive semidefiniteness of `(k + m)(θI - A) + μJ` and of `A + mI` | `quadForm_nonneg`, `adj_add_nonneg` | `KLMP/Delsarte.lean`, `KLMP/Lines.lean` |
| partial linear space with point graph `G` | `IsLineSystem`, `tau` | `KLMP/Lines.lean` |
| Theorem 2.2 (Metsch), the partial linear space | `metschLines`, `isLineSystem_metschLines` | `KLMP/Metsch.lean` |
| Theorem 2.2 (Metsch), at most `σ` lines per vertex | `IsLineSystem.tau_le` | `KLMP/Metsch.lean` |
| Theorem 2.2 (Metsch), large cliques through every edge | `MetschCliques`, proved as `Metsch.metschCliques` | `Metsch/Statement.lean`, `Metsch/MainTheorem.lean` |
| Theorem 2.3 (Neumaier's bound for partial geometries) | `NeumaierPG`, proved as `Neumaier.neumaierPG` | `Neumaier/Statement.lean`, `Neumaier/MainTheorem.lean` |
| Lemma 3.1, Delsarte vertices | `IsLineSystem.le_tau`, `IsLineSystem.delsarte_of_tau_le` | `KLMP/Lines.lean` |
| Lemma 3.2 (`|V_D| ≥ n - |L|`), `MᵀM = A + diag(τ)` | `IsLineSystem.card_le_card_add_card_delsarte`, `IsLineSystem.incMatrix_transpose_mul` | `KLMP/Lines.lean` |
| Lemma 3.3 (two Delsarte vertices) | `card_mul_le`, and the step `hv` of `klmp_main` | `KLMP/Lines.lean`, `KLMP/Assembly.lean` |
| Lemma 3.4, case `μ = 1` of the proof of Thm 1.3 | `lam_le_of_mu_eq_one` | `KLMP/MuOne.lean` |
| Lemma 3.5 (`μ = m α`, `α ≤ m`) | `IsLineSystem.exists_alpha` | `KLMP/Lines.lean` |
| Theorem 4.1 (Metsch's conditions) | `metsch_cond1`, `metsch_cond2` | `KLMP/Assembly.lean` |
| Theorem 4.3, Case 1 | `IsLineSystem.case1`, with `exists_nonadj_choice`, `Metsch.bonferroni` | `KLMP/Thm43.lean`, `KLMP/Metsch.lean`, `Metsch/Basic.lean` |
| Theorem 4.3, Case 2 | `IsLineSystem.case2` | `KLMP/Thm43.lean` |
| Theorem 4.3 | `IsLineSystem.all_delsarte`, arithmetic `case1_arith` | `KLMP/Thm43.lean`, `KLMP/Assembly.lean` |
| geometric SRG is the point graph of `pg(s, t, α)` | `IsLineSystem.toPartialGeometry`, `IsLineSystem.toPartialGeometry_graph` | `KLMP/Geometric.lean` |
| Thm 1.3 (i): `α = t` gives a net (the paper cites Bruck) | `Net.exists_orthQuasigroups` | `KLMP/Net.lean` |
| Thm 1.3 (ii): `α = t + 1` gives a dual Steiner design (the paper cites Bose) | `steinerSystem`, `steinerSystem_blockGraph` | `KLMP/Steiner.lean` |
| (i) or (ii) | `net_or_steiner` | `KLMP/Geometric.lean` |
| proof of Theorem 1.3 | `klmp_main`, `neumaier_arith` | `KLMP/Assembly.lean` |

## Classical results

The proof uses two classical results. Each is a `def … : Prop`, stated in a form implied by the
published result, in the library that proves it; `klmp_main` applies the proofs directly.

| Lean | Result | Proved as |
|---|---|---|
| `MetschCliques` (`Metsch/Statement.lean`) | Metsch, *Improvement of Bruck's completion theorem*, Des. Codes Cryptogr. 1 (1991); Result 2.1 of Metsch, Europ. J. Combin. 20 (1999); Theorem 2.2 of the paper. Only one part: under Metsch's two conditions (and `σ ≥ 2`), every edge of a non-complete SRG lies in a clique with at least `λ + 2 - (μ - 1)(σ - 1)` vertices. That the maximal such cliques form a partial linear space with at most `σ` lines per vertex is proved in `KLMP/Metsch.lean`. | `Metsch.metschCliques` (`Metsch/MainTheorem.lean`) |
| `NeumaierPG` (`Neumaier/Statement.lean`) | Neumaier, *Strongly regular graphs with smallest eigenvalue `-m`*, Arch. Math. 33 (1979), Theorem 4.5, in the dual form of Theorem 2.3 of the paper: a `pg(s, t, α)` with at least one point and `1 ≤ α ≤ t - 1` has `s ≤ (t - α + 1)² (2α - 1)`. For `α = 1` this is Higman's inequality. Nonemptiness is needed: with no points and no lines the axioms of `PartialGeometry` hold for every `s`. | `Neumaier.neumaierPG` (`Neumaier/MainTheorem.lean`) |

Everything else the paper cites is proved here as well:
* Lemma 2.1, cited there from Brouwer–Van Maldeghem;
* that `A + mI` is positive semidefinite, without the spectral theorem;
* the identification of `pg(s, t, t)` with nets and of `pg(s, t, t + 1)` with dual Steiner
  designs, cited there from Bruck and Bose.

## Differences from the paper

1. **Hypothesis `λ > 3mμ`** instead of `λ > f(m, μ)`. This is all the WL paper needs, and it makes
   the arithmetic simpler. The case distinction `μ ∈ {m(m - 1), m²}` versus (iii) is part of the
   proof: under `λ > 3mμ` the other values of `μ` are impossible.
2. **`m = 2` needs no separate treatment.** The paper uses the classification of SRGs with
   smallest eigenvalue `-2` for `m = 2`; the argument below works for all `m ≥ 2`.
3. **`μ = 1`** (`KLMP/MuOne.lean`). The paper combines Lemma 3.4 (proved via Metsch's theorem
   with `σ = λ + 1`) with `k < m(λ + m)` from Koolen–Bang. We argue directly, without Metsch:
   * with `μ = 1` the maximal cliques form a line system of lines of size at least `λ + 2`;
   * there is no Delsarte vertex, since `m |Γ(y) ∩ C| = μ = 1` is impossible for `m ≥ 2`;
   * Lemma 3.2 and double counting give `(λ + 1)(λ + 2) ≤ k = m(λ + m - 1) + 1`.
4. **Metsch's theorem in two parts.** The library `Metsch` proves only the existence of a large
   clique through every edge (`MetschCliques`). The partial linear space and the bound
   `τ(x) ≤ σ` are proved here (`isLineSystem_metschLines`, `IsLineSystem.tau_le`). The paper takes
   them from Theorem 2.2.
5. **Choice of `σ` and `δ`.** We take `σ = m + ⌈m / 2⌉ - 1` instead of `⌈(4t + 1)/3⌉` (with
   `t = m - 1`). We take `δ` least with `δ (δ - 1) ≥ m` instead of `⌊√(5t)⌋`. So
   `δ (δ - 1) ≤ 3m - 2`, and the conditions of Theorem 4.3 reduce to the polynomial inequality
   `case1_arith`, with no square roots.
6. **Case 1 of Theorem 4.3: the points `y_i` must be pairwise non-adjacent.** The paper chooses
   `y_i ∈ D_i \ {x}` arbitrarily and bounds `|T_i ∩ T_j| ≤ μ - 1`, where
   `T_i = (Γ(y_i) ∪ {y_i}) ∩ T`. That bound fails when `y_i` and `y_j` are adjacent: they then
   have `λ` common neighbours. We choose the `y_i` pairwise non-adjacent (`exists_nonadj_choice`),
   which is possible because the lines are maximal cliques with at least `σ(μ - 1) + 2` points.
   The intersections then have at most `μ - 1` points, since `x ∉ T`. The bound `|T_i| ≥ s` and
   Bonferroni's inequality (`Metsch.bonferroni`) finish the case as in the paper.
7. **The final step of the proof of Theorem 1.3.** The paper writes
   `s ≤ (t - α + 1)²(2α - 1) < 2t²(α - 1) < (5/2) t(tα + α - 1)`. The middle inequality is false
   for `α = 1`, where it reads `t² < 0`. The intended chain is
   `(t - α + 1)²(2α - 1) < 2t²α ≤ (5/2) t(tα + α - 1)`, and the conclusion is unaffected. Here
   (`neumaier_arith`): `s ≥ (3m - 1) μ + 3 > 2 m² α ≥ (m - α)² (2α - 1)`.
8. **Lemma 3.2** is only used in the form `n ≤ |L| + |V_D|`. The bound by the multiplicity `g` is
   not needed.

## Files

| File | Contents |
|---|---|
| `Statement.lean` | the statement `KLMP` |
| `Delsarte.lean` | eigenvalue parameters, the quadratic form, Delsarte cliques (Lemma 2.1) |
| `Lines.lean` | line systems, `τ`, Lemmas 3.1, 3.2, 3.5 |
| `Metsch.lean` | Metsch's lines, `τ ≤ σ`, the choice of non-adjacent points (counting lemmas and Bonferroni's inequality are in `Metsch/Basic.lean`) |
| `MuOne.lean` | the case `μ = 1` |
| `Thm43.lean` | Theorem 4.3 |
| `Geometric.lean` | the partial geometry, nets or Steiner designs |
| `Net.lean` | `pg(s, t, t)` is a net, i.e. orthogonal quasigroups |
| `Steiner.lean` | `pg(s, t, t + 1)` is a dual Steiner `2`-design |
| `Assembly.lean` | arithmetic and the proof `klmp_main`, using `Metsch.metschCliques` and `Neumaier.neumaierPG` |
| `MainTheorem.lean` | the main theorem `KLMP.klmp` only |
