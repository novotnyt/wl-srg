# `Neumaier`: Neumaier's bounds for strongly regular graphs and partial geometries

A formalisation of Theorems 3.1 and 4.5 of

> A. Neumaier, *Strongly regular graphs with smallest eigenvalue `-m`*, Arch. Math. 33 (1979),
> 392–400.

They are stated as `NeumaierMuBound` and `NeumaierPG` in `Neumaier/Statement.lean` and proved
here without hypotheses. `NeumaierMuBound` is used for Theorem 1.1 (`SRGLogUpperBound`, Lemma 6.1
of the WL paper: `κ ≤ 8m⁴`); `NeumaierPG` is used for the Koolen–Lv–Markowsky–Park theorem
(`KLMP.klmp_main` in `KLMP/Assembly.lean`). No `sorry`, no added axioms: `#print axioms` reports
only `propext`, `Classical.choice`, `Quot.sound` for `Neumaier.neumaierMuBound` and
`Neumaier.neumaierPG`. Paths below are relative to `leanproof/`; the library depends only on `SRG`.
All declarations except the statements `NeumaierMuBound` and `NeumaierPG` are in the namespace
`Neumaier`.

## Statements

`Neumaier/MainTheorem.lean`:

```lean
theorem Neumaier.neumaierMuBound : NeumaierMuBound
theorem Neumaier.neumaierPG : NeumaierPG
```

where (`Neumaier/Statement.lean`)

```lean
def NeumaierMuBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k ℓ μ m : ℕ), G.IsSRGWith n k ℓ μ → G ≠ ⊤ → 0 < μ → μ < k → 2 ≤ m →
    srgEigS k ℓ μ = -(m : ℝ) → μ ≤ m ^ 3 * (2 * m - 3)

def NeumaierPG : Prop :=
  ∀ (P L : Type) [Fintype P] [DecidableEq P] [Fintype L] (s t α : ℕ),
    PartialGeometry P L s t α → Nonempty P → 1 ≤ α → α + 1 ≤ t →
      s ≤ (t - α + 1) ^ 2 * (2 * α - 1)
```

`NeumaierPG` is Theorem 4.5 in dual form, as stated in Theorem 2.3 of Koolen–Lv–Markowsky–Park:
`pg(s, t, α)` has lines with `s + 1` points and `t + 1` lines through each point.

## Proof outline

Let `G` have parameters `(n, k, λ, μ)`, `G ≠ ⊤`, `0 < μ < k`, smallest eigenvalue `-m` with
`m > 1`, and other nontrivial eigenvalue `r ≥ 0`; so `r - m = λ - μ`, `k - μ = r m` and
`n μ = (k - r)(k + m)`.

1. **The idempotent.** With `c = (k + m)/n`, the matrix `E = (A + mI - cJ)/(r + m)` is symmetric and
   idempotent: the orthogonal projection onto the `r`-eigenspace. Its entries take three values
   (diagonal, adjacent, non-adjacent).
2. **Krein condition** (Lemma 2.1, inequality (7)): `μ (r + 2m - m²) ≤ r (m - 1)(r + m²)`. For a
   symmetric idempotent `E`, `∑ E(x, y)³ = ∑_{a, b, c} (∑ₓ E(a, x) E(b, x) E(c, x))² ≥ 0`;
   evaluating the left side with the three entry values gives (7).
3. **Absolute bound** (Lemma 2.2, inequality (8)): the multiplicity `f` of `r`, with
   `f μ (r + m) = k (m - 1)(k + m)`, satisfies `2n ≤ f (f + 3)`. Here `f = tr E = rank E`, the
   entrywise square `E ∘ E` has rank at most `C(f + 1, 2)`, and `E ∘ E` is injective on the kernel
   of `E`, so `n ≤ rank E + rank (E ∘ E)`.
4. **Theorem 3.1** (`μ ≤ m³ (2m - 3)` for integral `m ≥ 2`): Neumaier's four cases by the size of
   `r`, using `μ μ̄ = m (m - 1) r (r + 1)` with `μ̄ = n - 2k + λ ≥ r - m + 2` (the `μ` of the
   complement), the Krein condition, and, for `r > m² (2m - 3)`, the absolute bound.
5. **Theorem 4.5.** The point graph of a partial geometry is strongly regular (Bose). Apply it to
   the dual `pg(t, s, α)`. The complement of its point graph has smallest eigenvalue `-m` with
   `m = t - α + 1 ≥ 2`, other eigenvalue `s`, and `μ̄ α = s m (m - 1)`. For `m ≤ α`, Theorem 3.1
   bounds `μ̄`; for `m ≥ α + 1`, the Krein condition gives `s (m - α) ≤ m² (m + α - 2)`. Both give
   `s ≤ m² (2α - 1)`.

## Paper ↔ Lean

| Paper | Lean | File |
|---|---|---|
| parameter relations (4)–(6): `r - m = λ - μ`, `k - μ = r m`, `n μ = (k - r)(k + m)` | `params_of_srgEigS`, `card_mul_mu` | `Neumaier/Krein.lean` |
| `λ̄ ≥ 0` for the complement | `two_mul_add_two_le` | `Neumaier/MuBound.lean` |
| the projection onto the `r`-eigenspace | `matM`, `matM_mul_matM`, `setup` | `Neumaier/Krein.lean` |
| `∑ E(x, y)³ ≥ 0` for a symmetric idempotent | `sum_cube_nonneg` | `Neumaier/Idempotent.lean` |
| Lemma 2.1 (Krein condition (7)) | `krein` | `Neumaier/Krein.lean` |
| `tr E = rank E`, `rank (E ∘ E) ≤ C(rank E + 1, 2)`, rank–nullity | `trace_eq_rank`, `rank_sq_le`, `card_le_rank_add_rank` | `Neumaier/Idempotent.lean` |
| Lemma 2.2 (absolute bound (8)) | `absolute_bound` | `Neumaier/Krein.lean` |
| Theorem 3.1, cases (i)–(iv) | `case_one`, `case_two`, `case_three`, `case_four` (with `case_four_poly`), `mu_le_of_ineqs` | `Neumaier/MuBound.lean` |
| Theorem 3.1 | `mu_le` | `Neumaier/MuBound.lean` |
| Theorem 4.4 (Bose: the point graph of a partial geometry is strongly regular) | `pg_isSRGWith` | `Neumaier/PartialGeometry.lean` |
| the dual partial geometry | `pgDual`, `pgDual_graph_adj` | `Neumaier/PartialGeometry.lean` |
| Theorem 4.5, inequalities (13), (14) | `pg_bound`, arithmetic `pg_arith`, eigenvalues `srgEig_of` | `Neumaier/PG.lean` |

## Differences from the paper

1. **Krein condition and absolute bound are proved, not cited.** Neumaier quotes them from Seidel.
   Here they are derived from the single projection `E`: the Krein condition from
   `∑ E(x, y)³ ≥ 0`, the absolute bound from ranks of `E` and `E ∘ E`. No spectral theorem is
   used: `E` is written down explicitly, and `E² = E` is a matrix identity.
2. **Case (iv) of Theorem 3.1** (`r > m² (2m - 3)`). Neumaier argues with explicit estimates. Here,
   assuming `μ > m³ (2m - 3)` and substituting `m = t + 2`, `μ = m s`, `s = m² (2m - 3) + a`,
   `r = s + b` with `t ≥ 0`, `a, b > 0`, the quantity `(2n - f (f + 3)) (μ (r + m))² / (k + m)`
   becomes a polynomial in `a, b, t` with positive coefficients (`case_four_poly`, closed by
   `ring_nf; positivity`). This contradicts the absolute bound. The polynomial was found by
   computer algebra; Lean checks it.
3. **Dual form of Theorem 4.5.** Neumaier states `R - 1 ≤ (K - α)² (2α - 1)` for a geometry with
   `K` points per line and `R` lines per point, using the complement of its point graph. The form
   `NeumaierPG`, `s ≤ (t - α + 1)² (2α - 1)`, is the same statement for the dual geometry, so the
   proof applies Neumaier's argument to the point graph of `pgDual`. The case split `m ≤ α` /
   `m ≥ α + 1` is Neumaier's `K ≤ 2α` / `K ≥ 2α + 1`.
4. **Nonemptiness.** `NeumaierPG` assumes the geometry has a point. Without it the statement is
   false: with no points and no lines, the axioms of `PartialGeometry` hold for every `s`.
5. **Equality cases** of Theorems 3.1 and 4.5 are not formalised.

## Files

| File | Contents |
|---|---|
| `Statement.lean` | the statements `NeumaierMuBound`, `NeumaierPG` |
| `Idempotent.lean` | symmetric idempotent real matrices: `∑ E³ ≥ 0`, trace = rank, rank of `E ∘ E` |
| `Krein.lean` | the projection `E` of an SRG; the Krein condition and the absolute bound |
| `MuBound.lean` | Theorem 3.1 |
| `PartialGeometry.lean` | the point graph of a partial geometry is an SRG; the dual geometry |
| `PG.lean` | Theorem 4.5 |
| `MainTheorem.lean` | `neumaierMuBound`, `neumaierPG` only |
