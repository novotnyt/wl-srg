# Strongly regular graphs

[Basic.lean](Basic.lean) develops the parameter and eigenvalue identities
for Mathlib's `SimpleGraph.IsSRGWith`, including the case of non-integral
eigenvalues. [Trivial.lean](Trivial.lean) proves 2-WL identification for
the imprimitive cases used in Theorem 1.1 of
[the paper](../../wl-srg-version5.tex).

[PartialGeometry.lean](PartialGeometry.lean), [LatinSquare](LatinSquare/)
and [Steiner](Steiner/) develop the incidence structures used by the
[KLMP classification](../KLMP/MainTheorem.lean).
[EigenvalueTwo.lean](EigenvalueTwo.lean) relates the block-size-two
cases to triangular graphs and square lattice graphs.

The ordinary colour-refinement argument for nets and Steiner block graphs
is in [Geometric.lean](../SRGLogUpperBound/Geometric.lean).
