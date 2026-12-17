/-
# Partial linear spaces in a strongly regular graph

Let `G` be a strongly regular graph as in `KLMP/Delsarte.lean`, with nontrivial eigenvalues
`θ ≥ 0` and `-m`, `m ∈ ℕ`. Let `Lns` be a set of cliques of `G` such that every edge of `G` lies in
exactly one of them (`IsLineSystem`): `G` is the point graph of the partial linear space
`(V, Lns, ∈)`. Write `τ(x)` (`tau Lns x`) for the number of lines through `x`.

* `IsLineSystem.neighborFinset_eq_biUnion`, `IsLineSystem.sum_card_sub_one`: the lines through `x`
  partition `Γ(x)`, so `∑_{C ∋ x} (|C| - 1) = k`.
* `IsLineSystem.le_tau` (Lemma 3.1 of Koolen–Lv–Markowsky–Park): `τ(x) ≥ m`, as the lines have
  at most `k / m + 1` points (Delsarte bound).
  `IsLineSystem.delsarte_of_tau_le`: if `τ(x) ≤ m`, every line through `x` is a Delsarte clique;
  `x` is then a *Delsarte vertex*.
* `adj_add_nonneg`: `A + m I` is positive semidefinite.
* `IsLineSystem.incMatrix_transpose_mul`: `Mᵀ M = A + diag(τ)` for the line–vertex incidence
  matrix `M`.
* `IsLineSystem.card_le_card_add_card_delsarte` (Lemma 3.2): `n ≤ |Lns| + |V_D|`, where `V_D` is
  the set of Delsarte vertices, since every `f ∈ ker M` vanishes outside `V_D`.
* `sum_card_eq_sum_tau` (proof of Lemma 3.3): `∑_C |C| = ∑_x τ(x)`.
* `IsLineSystem.exists_alpha` (Lemma 3.5): two Delsarte vertices give `μ = m α` with `α ≤ m`.
-/
import KLMP.Delsarte

open Finset Matrix

namespace KLMP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-! ### `A + m I` is positive semidefinite -/

/-- With `h = A f + m f`:
`n (k + m)(θ + m)(fᵀ A f + m ∑ f²) = (k + m)(n ∑ h² - (∑ h)²) + (k + m)²(θ + m)(∑ f)²`. -/
theorem adj_add_identity (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ m : ℝ}
    (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (f : V → ℝ) :
    (n : ℝ) * ((k : ℝ) + m) * (θ + m) * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + m * (f ⬝ᵥ f)) =
      ((k : ℝ) + m) * ((n : ℝ) * ((G.adjMatrix ℝ *ᵥ f + m • f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f + m • f)) -
        (∑ i, (G.adjMatrix ℝ *ᵥ f + m • f) i) ^ 2) +
      ((k : ℝ) + m) ^ 2 * (θ + m) * (∑ i, f i) ^ 2 := by
  have hc := adj_dot_adj_eq h f
  have hhh : (G.adjMatrix ℝ *ᵥ f + m • f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f + m • f) =
      (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + 2 * m * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) +
        m ^ 2 * (f ⬝ᵥ f) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (G.adjMatrix ℝ *ᵥ f) f]
    ring
  have hsh : ∑ i, (G.adjMatrix ℝ *ᵥ f + m • f) i = ((k : ℝ) + m) * ∑ i, f i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h.sum_adjMatrix_mulVec]
    ring
  have hn := h.card_mul_mu hG hμ hθm hk
  rw [hhh, hsh, hc]
  linear_combination (-(n : ℝ) * ((k : ℝ) + m) * (f ⬝ᵥ f)) * hk +
    ((n : ℝ) * ((k : ℝ) + m) * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f))) * hθm +
    (-((k : ℝ) + m) * (∑ i, f i) ^ 2) * hn

/-- **`A + m I` is positive semidefinite**: `fᵀ A f + m ∑ f² ≥ 0`. -/
theorem adj_add_nonneg (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ m : ℝ}
    (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (f : V → ℝ) :
    0 ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + m * (f ⬝ᵥ f) := by
  have hid := adj_add_identity h hG hμ hθm hk f
  have hcs := sq_sum_le_card_mul h (G.adjMatrix ℝ *ᵥ f + m • f)
  have hn : (0 : ℝ) < n := by
    have := h.add_two_le_card hG
    exact_mod_cast (by omega : 0 < n)
  have hk0 : 0 < (k : ℝ) + m := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hpos : 0 < (n : ℝ) * ((k : ℝ) + m) * (θ + m) := by positivity
  have : 0 ≤ (n : ℝ) * ((k : ℝ) + m) * (θ + m) * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + m * (f ⬝ᵥ f)) := by
    rw [hid]
    have : 0 ≤ ((k : ℝ) + m) ^ 2 * (θ + m) * (∑ i, f i) ^ 2 := by
      have : 0 < θ + m := by linarith
      positivity
    nlinarith
  by_contra hneg
  push Not at hneg
  linarith [mul_neg_of_pos_of_neg hpos hneg]

/-! ### Line systems -/

/-- `Lns` is a set of cliques of `G`, each with at least two vertices, such that every edge of `G`
lies in exactly one of them, i.e. `G` is the point graph of the partial linear space
`(V, Lns, ∈)`. -/
structure IsLineSystem (G : SimpleGraph V) (Lns : Finset (Finset V)) : Prop where
  isClique : ∀ C ∈ Lns, G.IsClique (C : Set V)
  one_lt_card : ∀ C ∈ Lns, 1 < #C
  exists_mem : ∀ ⦃x y : V⦄, G.Adj x y → ∃ C ∈ Lns, x ∈ C ∧ y ∈ C
  eq_of_mem : ∀ ⦃C : Finset V⦄, C ∈ Lns → ∀ ⦃D : Finset V⦄, D ∈ Lns → ∀ ⦃x y : V⦄, x ≠ y →
    x ∈ C → y ∈ C → x ∈ D → y ∈ D → C = D

/-- The number of lines through `x`. -/
def tau (Lns : Finset (Finset V)) (x : V) : ℕ := #(Lns.filter (x ∈ ·))

/-- Double counting of incident point–line pairs: `∑_C |C| = ∑_x τ(x)`. -/
theorem sum_card_eq_sum_tau (Lns : Finset (Finset V)) : ∑ C ∈ Lns, #C = ∑ x, tau Lns x := by
  calc ∑ C ∈ Lns, #C = ∑ C ∈ Lns, ∑ x, if x ∈ C then 1 else 0 := by
        refine sum_congr rfl fun C _ => ?_
        rw [← card_filter, filter_univ_mem]
    _ = ∑ x, ∑ C ∈ Lns, if x ∈ C then 1 else 0 := sum_comm
    _ = ∑ x, tau Lns x := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_filter]
        rfl

/-- **Counting lines** (proof of Lemma 3.3): if every line has at least `c` points and every
point is on at most `σ` lines, then `|Lns| c ≤ n σ`. -/
theorem card_mul_le (Lns : Finset (Finset V)) (hn : Fintype.card V = n) {c σ : ℕ}
    (hc : ∀ C ∈ Lns, c ≤ #C) (hσ : ∀ x, tau Lns x ≤ σ) : #Lns * c ≤ n * σ := by
  calc #Lns * c = ∑ _C ∈ Lns, c := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ C ∈ Lns, #C := sum_le_sum hc
    _ = ∑ x, tau Lns x := sum_card_eq_sum_tau Lns
    _ ≤ ∑ _x : V, σ := sum_le_sum fun x _ => hσ x
    _ = n * σ := by rw [sum_const, card_univ, hn, smul_eq_mul]

namespace IsLineSystem

variable {Lns : Finset (Finset V)}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem adj (hL : IsLineSystem G Lns) {C : Finset V} (hC : C ∈ Lns) {x y : V} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) : G.Adj x y :=
  hL.isClique C hC (mem_coe.2 hx) (mem_coe.2 hy) hxy

/-- The lines through `x`, with `x` removed, partition the neighbourhood of `x`. -/
theorem neighborFinset_eq_biUnion (hL : IsLineSystem G Lns) (x : V) :
    G.neighborFinset x = (Lns.filter (x ∈ ·)).biUnion fun C => C.erase x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, mem_biUnion, mem_filter, mem_erase]
  constructor
  · intro hxy
    obtain ⟨C, hC, hx, hy⟩ := hL.exists_mem hxy
    exact ⟨C, ⟨hC, hx⟩, hxy.ne.symm, hy⟩
  · rintro ⟨C, ⟨hC, hx⟩, hyx, hy⟩
    exact hL.adj hC hx hy (Ne.symm hyx)

omit [Fintype V] [DecidableRel G.Adj] in
theorem pairwiseDisjoint_erase (hL : IsLineSystem G Lns) (x : V) :
    ((Lns.filter (x ∈ ·) : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      fun C => C.erase x := by
  intro C hC D hD hCD
  simp only [coe_filter, Set.mem_ofPred_eq] at hC hD
  rw [Function.onFun, disjoint_left]
  intro y hyC hyD
  rw [mem_erase] at hyC hyD
  exact hCD (hL.eq_of_mem hC.1 hD.1 (Ne.symm hyC.1) hC.2 hyC.2 hD.2 hyD.2)

/-- `∑_{C ∋ x} (|C| - 1) = k`. -/
theorem sum_card_sub_one (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (x : V) :
    ∑ C ∈ Lns.filter (x ∈ ·), (#C - 1) = k := by
  rw [← h.regular.degree_eq x, ← G.card_neighborFinset_eq_degree, hL.neighborFinset_eq_biUnion x,
    card_biUnion (hL.pairwiseDisjoint_erase x)]
  exact sum_congr rfl fun C hC => (card_erase_of_mem (mem_filter.1 hC).2).symm

theorem sum_card_sub_one_real (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (x : V) :
    ∑ C ∈ Lns.filter (x ∈ ·), ((#C : ℝ) - 1) = k := by
  rw [← hL.sum_card_sub_one h x, Nat.cast_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [Nat.cast_sub (card_pos.2 ⟨x, (mem_filter.1 hC).2⟩), Nat.cast_one]

variable {θ : ℝ} {m : ℕ}

/-- **Lemma 3.1**: every vertex lies on at least `m` lines. -/
theorem le_tau (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k)
    (x : V) : m ≤ tau Lns x := by
  have hle : ∀ C ∈ Lns.filter (x ∈ ·), (m : ℝ) * ((#C : ℝ) - 1) ≤ k := fun C hC =>
    card_clique_le h hG hμ hθ (by exact_mod_cast hm) hθm hk (hL.isClique C (mem_filter.1 hC).1)
  have : (m : ℝ) * k ≤ (tau Lns x : ℝ) * k := by
    calc (m : ℝ) * k = ∑ C ∈ Lns.filter (x ∈ ·), (m : ℝ) * ((#C : ℝ) - 1) := by
          rw [← mul_sum, hL.sum_card_sub_one_real h x]
      _ ≤ ∑ C ∈ Lns.filter (x ∈ ·), (k : ℝ) := sum_le_sum hle
      _ = (tau Lns x : ℝ) * k := by rw [sum_const, nsmul_eq_mul]; rfl
  exact_mod_cast le_of_mul_le_mul_right this (by exact_mod_cast hk0)

/-- If `x` lies on at most `m` lines, every line through `x` is a Delsarte clique. -/
theorem delsarte_of_tau_le (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {x : V} (hτ : tau Lns x ≤ m) {C : Finset V} (hC : C ∈ Lns) (hx : x ∈ C) :
    (m : ℝ) * ((#C : ℝ) - 1) = k := by
  have hle : ∀ D ∈ Lns.filter (x ∈ ·), 0 ≤ (k : ℝ) - m * ((#D : ℝ) - 1) := fun D hD =>
    sub_nonneg.2 (card_clique_le h hG hμ hθ (by exact_mod_cast hm) hθm hk
      (hL.isClique D (mem_filter.1 hD).1))
  have hsum : ∑ D ∈ Lns.filter (x ∈ ·), ((k : ℝ) - m * ((#D : ℝ) - 1)) = 0 := by
    apply le_antisymm _ (sum_nonneg hle)
    rw [sum_sub_distrib, ← mul_sum, hL.sum_card_sub_one_real h x, sum_const, nsmul_eq_mul]
    have : (#(Lns.filter (x ∈ ·)) : ℝ) ≤ m := by exact_mod_cast hτ
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have := (sum_eq_zero_iff_of_nonneg hle).1 hsum C (mem_filter.2 ⟨hC, hx⟩)
  linarith

/-! ### The incidence matrix and Lemma 3.2 -/

variable (Lns) in
/-- The line–vertex incidence matrix. -/
def incMatrix : Matrix Lns V ℝ := fun C x => if x ∈ (C : Finset V) then 1 else 0

omit [Fintype V] in
/-- The number of lines through two points. -/
theorem card_filter_mem_mem (hL : IsLineSystem G Lns) (x y : V) :
    #(Lns.filter fun C => x ∈ C ∧ y ∈ C) =
      if x = y then tau Lns x else if G.Adj x y then 1 else 0 := by
  split_ifs with hxy hadj
  · subst hxy
    simp only [and_self]
    rfl
  · obtain ⟨C, hC, hx, hy⟩ := hL.exists_mem hadj
    rw [card_eq_one]
    refine ⟨C, ext fun D => ?_⟩
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hD, hxD, hyD⟩
      exact hL.eq_of_mem hD hC hxy hxD hyD hx hy
    · rintro rfl
      exact ⟨hC, hx, hy⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro C hC ⟨hx, hy⟩
    exact hadj (hL.adj hC hx hy hxy)

omit [Fintype V] in
/-- `Mᵀ M = A + diag(τ)`. -/
theorem incMatrix_transpose_mul (hL : IsLineSystem G Lns) :
    (incMatrix Lns)ᵀ * incMatrix Lns = G.adjMatrix ℝ + diagonal fun x => (tau Lns x : ℝ) := by
  ext x y
  have : ((incMatrix Lns)ᵀ * incMatrix Lns) x y = #(Lns.filter fun C => x ∈ C ∧ y ∈ C) := by
    rw [mul_apply]
    simp only [transpose_apply, incMatrix, mul_ite, ite_mul, one_mul, zero_mul, mul_zero,
      ← ite_and]
    rw [sum_coe_sort Lns (fun C => if y ∈ C ∧ x ∈ C then (1 : ℝ) else 0), sum_boole]
    simp only [and_comm]
  rw [this, hL.card_filter_mem_mem, Matrix.add_apply, diagonal_apply, SimpleGraph.adjMatrix_apply]
  split_ifs with hxy hadj hadj <;> simp_all

/-- `‖M f‖² = fᵀ A f + ∑ τ(x) f(x)²`. -/
theorem incMatrix_mulVec_dot (hL : IsLineSystem G Lns) (f : V → ℝ) :
    (incMatrix Lns *ᵥ f) ⬝ᵥ (incMatrix Lns *ᵥ f) =
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + ∑ x, (tau Lns x : ℝ) * f x ^ 2 := by
  have : (incMatrix Lns *ᵥ f) ⬝ᵥ (incMatrix Lns *ᵥ f) =
      f ⬝ᵥ (((incMatrix Lns)ᵀ * incMatrix Lns) *ᵥ f) := by
    rw [← mulVec_mulVec, dotProduct_mulVec f, vecMul_transpose]
  rw [this, hL.incMatrix_transpose_mul, add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun x _ => by ring

/-- A vector in the kernel of `M` vanishes outside the Delsarte vertices. -/
theorem eq_zero_of_mulVec_eq_zero (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ)
    (hG : G ≠ ⊤) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ)
    (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k) {f : V → ℝ} (hf : incMatrix Lns *ᵥ f = 0) {x : V}
    (hx : tau Lns x ≠ m) : f x = 0 := by
  have h1 := hL.incMatrix_mulVec_dot f
  rw [hf, zero_dotProduct] at h1
  have h2 := adj_add_nonneg h hG hμ hθ (m := (m : ℝ)) (by exact_mod_cast hm) hθm hk f
  have hτ : ∀ y, (m : ℝ) ≤ tau Lns y := fun y => by
    exact_mod_cast hL.le_tau h hG hμ hθ hm hθm hk hk0 y
  have hnn : ∀ y ∈ (univ : Finset V), 0 ≤ ((tau Lns y : ℝ) - m) * f y ^ 2 := fun y _ =>
    mul_nonneg (sub_nonneg.2 (hτ y)) (sq_nonneg _)
  have hs : ∑ y, ((tau Lns y : ℝ) - m) * f y ^ 2 = 0 := by
    apply le_antisymm _ (sum_nonneg hnn)
    have : ∑ y, ((tau Lns y : ℝ) - m) * f y ^ 2 =
        ∑ y, (tau Lns y : ℝ) * f y ^ 2 - m * (f ⬝ᵥ f) := by
      simp only [sub_mul, sum_sub_distrib, dotProduct, mul_sum, sq]
    linarith
  have hx0 := (sum_eq_zero_iff_of_nonneg hnn).1 hs x (mem_univ x)
  have hpos : (0 : ℝ) < (tau Lns x : ℝ) - m :=
    sub_pos.2 (by exact_mod_cast lt_of_le_of_ne (hL.le_tau h hG hμ hθ hm hθm hk hk0 x) (Ne.symm hx))
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 hx0).resolve_left hpos.ne')

/-- **Lemma 3.2**: `n ≤ |Lns| + |V_D|`, where `V_D` is the set of Delsarte vertices. -/
theorem card_le_card_add_card_delsarte (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ)
    (hG : G ≠ ⊤) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ)
    (hk : (k : ℝ) - μ = θ * m) (hk0 : 0 < k) :
    n ≤ #Lns + #(univ.filter fun x => tau Lns x = m) := by
  set VD := univ.filter fun x => tau Lns x = m
  have h1 := LinearMap.finrank_range_add_finrank_ker (incMatrix Lns).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, h.card] at h1
  have h2 : Module.finrank ℝ (LinearMap.range (incMatrix Lns).mulVecLin) ≤ #Lns := by
    have := Submodule.finrank_le (LinearMap.range (incMatrix Lns).mulVecLin)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have h3 : Module.finrank ℝ (LinearMap.ker (incMatrix Lns).mulVecLin) ≤ #VD := by
    let φ : LinearMap.ker (incMatrix Lns).mulVecLin →ₗ[ℝ] (VD → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Subtype.val : VD → V)).comp
        (LinearMap.ker (incMatrix Lns).mulVecLin).subtype
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hf0 : incMatrix Lns *ᵥ f.1 = 0 := LinearMap.mem_ker.1 f.2
      refine Subtype.ext (funext fun x => ?_)
      by_cases hx : tau Lns x = m
      · exact congrFun hf ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
      · exact hL.eq_zero_of_mulVec_eq_zero h hG hμ hθ hm hθm hk hk0 hf0 hx
    have := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  omega

/-! ### Lemma 3.5 -/

omit [Fintype V] in
/-- A point off a line `C` is adjacent to at most `τ(x)` points of `C`: the lines through `x`
meet `C` in at most one point each. -/
theorem card_filter_adj_le_tau (hL : IsLineSystem G Lns) {C : Finset V} (hC : C ∈ Lns) {x : V}
    (hx : x ∉ C) : #(C.filter (G.Adj x)) ≤ tau Lns x := by
  have hsub : C.filter (G.Adj x) ⊆ (Lns.filter (x ∈ ·)).biUnion fun D => D ∩ C := by
    intro y hy
    obtain ⟨hyC, hxy⟩ := mem_filter.1 hy
    obtain ⟨D, hD, hxD, hyD⟩ := hL.exists_mem hxy
    exact mem_biUnion.2 ⟨D, mem_filter.2 ⟨hD, hxD⟩, mem_inter.2 ⟨hyD, hyC⟩⟩
  have hle : ∀ D ∈ Lns.filter (x ∈ ·), #(D ∩ C) ≤ 1 := by
    intro D hD
    obtain ⟨hD, hxD⟩ := mem_filter.1 hD
    rw [card_le_one]
    intro y hy z hz
    by_contra hyz
    obtain ⟨hyD, hyC⟩ := mem_inter.1 hy
    obtain ⟨hzD, hzC⟩ := mem_inter.1 hz
    exact hx (hL.eq_of_mem hD hC hyz hyD hzD hyC hzC ▸ hxD)
  calc #(C.filter (G.Adj x)) ≤ #((Lns.filter (x ∈ ·)).biUnion fun D => D ∩ C) := card_le_card hsub
    _ ≤ ∑ D ∈ Lns.filter (x ∈ ·), #(D ∩ C) := card_biUnion_le
    _ ≤ ∑ D ∈ Lns.filter (x ∈ ·), 1 := sum_le_sum hle
    _ = tau Lns x := by rw [sum_const, smul_eq_mul, mul_one]; rfl

omit [Fintype V] [DecidableRel G.Adj] in
/-- If `y` lies on at least two lines and `x ≠ y`, some line through `y` misses `x`. -/
theorem exists_mem_not_mem (hL : IsLineSystem G Lns) {x y : V} (hxy : x ≠ y)
    (hy : 2 ≤ tau Lns y) : ∃ C ∈ Lns, y ∈ C ∧ x ∉ C := by
  by_contra hcon
  push Not at hcon
  have : tau Lns y ≤ 1 := by
    rw [tau, card_le_one]
    intro C hC D hD
    obtain ⟨hC, hyC⟩ := mem_filter.1 hC
    obtain ⟨hD, hyD⟩ := mem_filter.1 hD
    exact hL.eq_of_mem hC hD hxy (hcon C hC hyC) hyC (hcon D hD hyD) hyD
  omega

/-- **Lemma 3.5**: if there are two distinct Delsarte vertices, then `μ = m α` with `α ≤ m`. -/
theorem exists_alpha (hL : IsLineSystem G Lns) (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hm : 2 ≤ m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {x y : V} (hxy : x ≠ y) (hx : tau Lns x = m) (hy : tau Lns y = m) :
    ∃ α, μ = m * α ∧ α ≤ m := by
  obtain ⟨C, hC, hyC, hxC⟩ := hL.exists_mem_not_mem hxy (hy ▸ hm)
  have hD := hL.delsarte_of_tau_le h hG hμ hθ (by omega) hθm hk hy.le hC hyC
  have heq := card_filter_adj_of_delsarte h hG hμ (m := (m : ℝ)) (by exact_mod_cast (by omega : 0 < m))
    hθm hk (hL.isClique C hC) hD ⟨y, hyC⟩ hxC
  have hle := hL.card_filter_adj_le_tau hC hxC
  refine ⟨#(C.filter (G.Adj x)), ?_, hx ▸ hle⟩
  exact_mod_cast heq.symm

end IsLineSystem

end KLMP
