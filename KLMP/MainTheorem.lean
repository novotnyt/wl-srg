/-
# The Koolen–Lv–Markowsky–Park theorem

This file contains only the main result of the `KLMP` library. The statement `KLMP` is in
`KLMP/Statement.lean`; the proof is in the other files of the library, its last step is
`KLMP.klmp_main` (`KLMP/Assembly.lean`). It uses two classical results, both proved in this
project: Metsch's theorem on large cliques (`Metsch.metschCliques`, library `Metsch`) and
Neumaier's bound for partial geometries (`Neumaier.neumaierPG`, library `Neumaier`).
-/
import KLMP.Assembly

namespace KLMP

/-- **The Koolen–Lv–Markowsky–Park theorem** (for `λ > 3mμ`). A primitive strongly regular graph
with smallest eigenvalue `-m`, `m ≥ 2` an integer, and `λ > 3mμ` is the point graph of a net with
`m` parallel classes (equivalently, of `m - 2` mutually orthogonal Latin squares) or the block graph
of a Steiner `2`-design with block size `m`. -/
theorem klmp : KLMP :=
  klmp_main

end KLMP
