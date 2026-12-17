# Theorem 1.2 and the lower bound

[`MainTheorem.lean`](MainTheorem.lean) proves
`SRGLogLowerBound.latin_square_lower_bound`. The same two groups of nilpotency
class two give the non-isomorphic Latin square graphs, the WL game witnesses
and the real lower bound `(log₂ n − 34) / 9248`.
`SRGLogLowerBound.infinitely_many_orders` gives the infinite set of orders.
`SRGLogLowerBound.exists_srg_wl_dim_ge_log` is the graph-only form below.

The pebble game and its connection to `k`-WL are in the library `WL` (`WL/PebbleGame.lean`).
Paths below are relative to this folder.


```lean
theorem WLLower.lower_bound (k : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      G.IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      H.IsSRGWith (qOf k ^ 2) (3 * (qOf k - 1)) (qOf k) 6 ∧
      IsEmpty (G ≃g H) ∧ WL.Indist k G H ∧
      Fintype.card V = 2 ^ (9248 * (k + 1) + 34) ∧
      (Nat.log 2 (Fintype.card V) - 34) / 9248 = k + 1 ∧
      k + 1 ≤ WL.dim G ∧ k + 1 ≤ WL.dim H
```

with `qOf k = 2 ^ (4624 * (k + 1) + 17)`. `WLLower.lower_bound_groups` adds that both graphs are
Latin square graphs of groups of order `q` and nilpotency class two, and that `j`-WL does not
distinguish them for every `j ≤ k`.

| Paper | Lean | File |
|---|---|---|
| §8.1 Latin square graph `LS(Γ)` | `LS` | `LatinSquare.lean` |
| (L1) `LS(Γ)` is SRG `(q², 3(q-1), q, 6)` | `LS_isSRG` (via three-nets, `IsNet3.isSRGWith`) | `LatinSquare.lean` |
| (L2) `LS(Γ) ≅ LS(Γ')` ⇒ `Γ ≅ Γ'` for `q ≥ 5` | `nonempty_mulEquiv_of_LS_iso` | `LatinSquareIso.lean` |
| eq. (8.2), the groups `Γ_ε` | `Γ`, `coc`, `CExt` | `Group.lean` |
| Lemma 8.1 | `card_Γ_eq`, `nilpotencyClass_Γ`, `π_mul`; `M` abelian: `Msub_comm` | `Group.lean`; `NonIso.lean` |
| Prop 8.2 | `Γ_not_iso` (`no_section`, `π_map_eq_zero`) | `NonIso.lean` |
| Lemma 8.3 | `Φ_mul` (a), `IsSection.extend` (b) | `Section.lean` |
| Def 8.4 | `IsWitness`, `Consistent` | `Witness.lean` |
| Lemma 8.5 | `Consistent.squares` | `Witness.lean` |
| Lemma 8.6 | `IsWitness.rk_le` | `Witness.lean` |
| Lemma 8.7 | `Consistent.extend` | `Witness.lean` |
| §8.4 Duplicator's strategy | `Good`, `Good.step`, `duplicator_wins` | `Game.lean` |
| Lemma 8.8 (symmetric dimension expanders) | `exists_expanding` | `Expander.lean` |
| Thm 2.3, direction "Duplicator wins ⇒ `k`-WL does not distinguish" | `WL.indist_of_duplicatorWins` | `../WL/PebbleGame.lean` |
| Thm 1.2 | `lower_bound_groups`, `lower_bound`; restated as `SRGLogLowerBound.exists_srg_wl_dim_ge_log` | `Assembly.lean`, `MainTheorem.lean` |

## Notes

1. **(L2) is proved**, not cited. A clique of at least 5 points of a three-net lies on a line
   (`IsNet3.clique_subset_line`), so a graph isomorphism permutes the three parallel classes
   (`IsNet3.exists_coord_perm`). Each of the six permutations gives an isotopy, possibly after
   inverting a coordinate or reversing the product, and Albert's theorem
   (`nonempty_mulEquiv_of_isotopy`, `nonempty_mulEquiv_of_anti_isotopy`) gives a group isomorphism.
2. **The game-to-WL direction of Theorem 2.3 is proved** for `WL.Indist k G H`.
   At dimension one the proof uses the neighbour-colour multisets of `CR.colour`.
3. `WL.dim G = sInf {k | 1 ≤ k ∧ WL.Identifies k G}` (`../WL/Basic.lean`). The bound `k + 1 ≤ WL.dim G`
   (`WL.le_dim_of_indist`, `../WL/PebbleGame.lean`) uses that `j`-WL does not distinguish the
   graphs for every `j ≤ k`, which the construction gives directly, and that the set is nonempty
   (`WL.identifies_card_add_two`, `../WL/Individualisation.lean`).
4. The statement holds for all `k ≥ 0`; the paper states `k ≥ 1`.
5. Proposition 8.2, Lemmas 8.5–8.7 and Duplicator's strategy are proved for any number `s` of
   matrices `Lᵢ` (Proposition 8.2 needs `s ≥ 2`), with the constants `2(s+1)` in Lemma 8.6 and
   `8(s+1)` in Lemma 8.7 (`34` and `136` for `s = 16`). The value `s = 16` is fixed only in
   Lemma 8.8, in the group order `card_Γ_eq` and in `lower_bound_groups`.
6. Lemma 8.3(b) is formalised in the form used in §8.4. A section over `H` is encoded by its
   `Z`-component `a` (`IsSection`). `IsSection.extend` extends a section from `H` to `H' ≥ H`
   assuming `C_{F'}(v, v) = 0` on `H'`, which is (8.3) for `F'`; `Consistent.CF_self` derives
   this from Lemma 8.5. The necessity of (8.3) is not formalised. For (a), `Φ` is defined on
   all of `Γ₀`, with inverse `Φinv`, and is multiplicative on `π₀⁻¹(H)` (`Φ_mul`).
7. In Lemma 8.8 the union bound uses subspaces `S` of dimension at most `⌊(3t-1)/2⌋` (the paper:
   `⌊3t/2⌋`) and the bound `2^{-t}` for the failure probability in dimension `t` (the paper:
   `2^{-tr/2}`), which suffices since `∑_{t ≥ 1} 2^{-t} < 1` (`card_badSet_mul_le`,
   `geom_sum_two`).
