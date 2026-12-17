# Theorems 1.1 and 1.3

The public statements are in [MainTheorem.lean](MainTheorem.lean).
Theorem 1.3 of [the paper](../../wl-srg-version5.tex) is
`SRGLogUpperBound.colour_refinement_bound`. It gives a single set `S` of
size at most `C log₂ n` with all three conclusions.

* Ordinary colour refinement from `indivCol S` is discrete.
* The pointwise stabiliser of `S` is trivial.
* The automorphism group has order at most `n^(C log₂ n)`.

The graph and its complement must be connected. The triangular and square
lattice graphs and their complements are excluded up to isomorphism.
[Exceptional.lean](Exceptional.lean) defines these families.
[Automorphisms.lean](Automorphisms.lean) relates the equitable partition
used in the proof to `CR.Discrete` and proves the group order estimate.

## Guide to the proof

[ColourRefinement.lean](ColourRefinement.lean) handles complementation,
the split by parameters and the passage to the WL dimension. The proof
first works with degree at most half the order. Theorem 1.1 also covers the
exceptional and imprimitive graphs, using 2-WL identification.

[Progress](Progress/) formalises the list argument in Section 3.
A trial individualises a bounded number of new vertices. A fixed initial
set can be reused across trials. In the geometric case, [the trial on
points](GeometricCase/Trial.lean) applies to both nets and Steiner block
graphs. [Geometric.lean](Geometric.lean) obtains these structures from KLMP.

The non-geometric proof combines the paper's [pair criterion](PairCriterion.lean)
with estimates from the earlier development. The split into parameter
ranges differs from the one in Sections 6 and 7 of the paper. File names
and local lemma numbers in `Sparse/` and `Outside/` retain the numbering of
the earlier estimates. The public theorem comments use version 5.

| Range | Proof |
|---|---|
| Comparable common-neighbour counts | [Comparable/Main.lean](Comparable/Main.lean) |
| Small excess, balanced and rescaled pairs | [Sparse/ColourRefinement.lean](Sparse/ColourRefinement.lean) |
| Growth from a singleton | [Trials/Singleton.lean](Trials/Singleton.lean) |
| Edge sampling and single intersections | [Trials/Intersections.lean](Trials/Intersections.lean) |
| Repeated intersections | [Trials/Growth.lean](Trials/Growth.lean) and [Trials/Parameters.lean](Trials/Parameters.lean) |

[Assembly.lean](Assembly.lean) combines the ranges with uniform constants.
In the repeated intersection case [Moments.lean](Trials/Moments.lean)
normalises each surviving set by its own size. [Step.lean](Trials/Step.lean)
and [Chain.lean](Trials/Chain.lean) bound the resulting pair averages.
[Survival.lean](Trials/Survival.lean) proves that each step is visible to
ordinary colour refinement and [Sizes.lean](Trials/Sizes.lean) bounds the
size of the shared initial set.
