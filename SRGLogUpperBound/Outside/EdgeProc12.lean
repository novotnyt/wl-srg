/-
# Sampling around an edge: the draw sequences (Section 12.3)

Choose a uniformly random ordered edge `vw` and draw `a` vertices independently and uniformly
from `N(v) ∩ N(w)`. A draw sequence `z` then has probability `e(U(z))/(ndλ^a)` (`(12.4)`),
where `U(z) = N(z₁) ∩ ⋯ ∩ N(z_a)` and `e` counts ordered edges: the possible edges are exactly
the ordered edges inside `U(z)` (`sum_ew_edge`). We work with the weight `ew z = e(U(z))` on
`V^a`; its total is `ndλ^a` (`sum_ew`), and it marginalises: summing over the first draw
multiplies by `λ` (`sum_ew_cons`).

Estimates:
1. non-edges: `∑ ew·[2e(U) < ne(U)] ≤ n²μ^a/2` (`est_ratio`);
2. small sets: `∑ ew·[|U| < y] ≤ y n d^a` (`est_small`);
3. jumps: a set with `|U| > u`, `|U|(|U|-1) ≤ 3e(U)` drops below `y` in one step with weight at
   most `3yd/(u-1)` times the total (`est_jump`).
-/
import SRGLogUpperBound.Outside.CliqueLem12

open Finset Fintype

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

variable (G) in
/-- The weight of a draw sequence: ordered edges in the common neighbourhood. -/
noncomputable def ew {a : ℕ} (z : Fin a → V) : ℝ := eST G (interU G z) (interU G z)

theorem ew_nonneg {a : ℕ} (z : Fin a → V) : 0 ≤ ew G z := Nat.cast_nonneg _

theorem eST_le_sq (U : Finset V) : (eST G U U : ℝ) ≤ (#U : ℝ) ^ 2 := by
  have : eST G U U ≤ #U * #U := by
    unfold eST; exact (card_filter_le _ _).trans (by rw [card_product])
  have : (eST G U U : ℝ) ≤ (#U : ℝ) * #U := by exact_mod_cast this
  rwa [← sq] at this

theorem ew_le_sq {a : ℕ} (z : Fin a → V) : ew G z ≤ (#(interU G z) : ℝ) ^ 2 := eST_le_sq _

theorem interU_cons {a : ℕ} (x : V) (z : Fin a → V) :
    interU G (Fin.cons x z : Fin (a + 1) → V) = nbhd G x ∩ interU G z := by
  ext y
  simp [interU, Fin.forall_fin_succ, mem_nbhd]

theorem sum_fin_succ_pi {a : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (a + 1) → V) → M) :
    ∑ z, F z = ∑ x, ∑ z' : Fin a → V, F (Fin.cons x z') := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

theorem eST_eq_sum3 (U : Finset V) :
    (eST G U U : ℝ) = ∑ p ∈ univ ×ˢ univ,
      if G.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U then (1 : ℝ) else 0 := by
  unfold eST
  rw [sum_boole]
  congr 2
  ext p
  simp only [mem_filter, mem_product, mem_univ, true_and]
  tauto

/-- `∑_x e(N(x) ∩ U) = λ e(U)`. -/
theorem sum_eST_inter_nbhd (h : G.IsSRGWith n d ℓ μ) (U : Finset V) :
    ∑ x, (eST G (nbhd G x ∩ U) (nbhd G x ∩ U) : ℝ) = ℓ * eST G U U := by
  simp only [eST_eq_sum3]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : G.Adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U
  · rw [if_pos hp, mul_one, sum_boole, ← card_inter_of_adj h hp.1]
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_nbhd]
    constructor
    · rintro ⟨-, ⟨h1, -⟩, ⟨h2, -⟩⟩; exact ⟨G.adj_symm h1, G.adj_symm h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hp.1, ⟨G.adj_symm h1, hp.2.1⟩, ⟨G.adj_symm h2, hp.2.2⟩⟩
  · rw [if_neg hp, mul_zero]
    exact sum_eq_zero fun x _ => if_neg fun hc => hp ⟨hc.1, (mem_inter.1 hc.2.1).2,
      (mem_inter.1 hc.2.2).2⟩

/-- **Marginalisation**: summing over the first draw multiplies the weight by `λ`. -/
theorem sum_ew_cons (h : G.IsSRGWith n d ℓ μ) {a : ℕ} (g : (Fin a → V) → ℝ) :
    ∑ z : Fin (a + 1) → V, ew G z * g (Fin.tail z) = ℓ * ∑ z' : Fin a → V, ew G z' * g z' := by
  rw [sum_fin_succ_pi, sum_comm, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  simp only [Fin.tail_cons, ew, interU_cons]
  rw [← sum_mul, sum_eST_inter_nbhd h]
  ring

/-- **The total weight** is `ndλ^a`. -/
theorem sum_ew (h : G.IsSRGWith n d ℓ μ) (a : ℕ) :
    ∑ z : Fin a → V, ew G z = n * d * (ℓ : ℝ) ^ a := by
  induction a with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, mul_one]
    have : interU G (default : Fin 0 → V) = univ := by ext y; simp [interU]
    unfold ew; rw [this, eST_univ h]; push_cast; ring
  | succ a ih =>
    have := sum_ew_cons h (a := a) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ih, pow_succ]; ring

/-- **The edge representation** of the weight. -/
theorem sum_ew_edge {a : ℕ} (P : (Fin a → V) → Prop) [DecidablePred P] :
    ∑ z : Fin a → V, ew G z * (if P z then 1 else 0) =
      ∑ p ∈ (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2),
        (#((piFinset fun _ : Fin a => nbhd G p.1 ∩ nbhd G p.2).filter P) : ℝ) := by
  simp only [ew, eST_eq_sum3, sum_mul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : G.Adj p.1 p.2
  · rw [if_pos hp]
    have : ∀ z : Fin a → V, (if G.Adj p.1 p.2 ∧ p.1 ∈ interU G z ∧ p.2 ∈ interU G z then (1 : ℝ)
        else 0) * (if P z then 1 else 0) =
        if z ∈ (piFinset fun _ : Fin a => nbhd G p.1 ∩ nbhd G p.2).filter P then 1 else 0 := by
      intro z
      simp only [mem_filter, mem_piFinset, mem_inter, mem_nbhd, mem_interU']
      by_cases hz : (∀ j, G.Adj (z j) p.1) ∧ (∀ j, G.Adj (z j) p.2)
      · have : ∀ j, G.Adj p.1 (z j) ∧ G.Adj p.2 (z j) :=
          fun j => ⟨G.adj_symm (hz.1 j), G.adj_symm (hz.2 j)⟩
        simp only [hp, hz.1, hz.2, this, true_and, implies_true]
        split_ifs <;> simp
      · have h1 : ¬ ((∀ j, G.Adj (z j) p.1) ∧ ∀ j, G.Adj (z j) p.2) := hz
        have h2 : ¬ ((∀ j, G.Adj p.1 (z j) ∧ G.Adj p.2 (z j)) ∧ P z) := by
          rintro ⟨h3, -⟩
          exact hz ⟨fun j => G.adj_symm (h3 j).1, fun j => G.adj_symm (h3 j).2⟩
        rw [if_neg h2, if_neg fun hc => h1 ⟨hc.2.1, hc.2.2⟩, zero_mul]
    rw [sum_congr rfl fun z _ => this z, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul,
      mul_one]
  · rw [if_neg hp]
    exact sum_eq_zero fun z _ => by rw [if_neg fun hc => hp hc.1, zero_mul]

/-! ### The estimates -/

/-- `e(U) + |U| ≤ |U|²`: no loops. -/
theorem eST_add_card_le (U : Finset V) : (eST G U U : ℝ) + #U ≤ (#U : ℝ) ^ 2 := by
  have h1 : (U ×ˢ U).filter (fun p : V × V => G.Adj p.1 p.2) ⊆ U.offDiag := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    exact mem_offDiag.2 ⟨hp.1.1, hp.1.2, G.ne_of_adj hp.2⟩
  have h2 := card_le_card h1
  rw [offDiag_card] at h2
  have h3 : #U ≤ #U * #U := Nat.le_mul_self _
  have h4 : (eST G U U : ℝ) ≤ ((#U * #U - #U : ℕ) : ℝ) := by unfold eST; exact_mod_cast h2
  rw [Nat.cast_sub h3, Nat.cast_mul] at h4
  nlinarith

/-- **Estimate (1)**: draw sequences whose common neighbourhood is not dense
(`3e(U) < |U|² - |U|`) have weight at most `n²μ^a/2`. -/
theorem est_ratio (h : G.IsSRGWith n d ℓ μ) (a : ℕ) :
    ∑ z : Fin a → V, ew G z *
      (if 3 * ew G z < (#(interU G z) : ℝ) ^ 2 - #(interU G z) then 1 else 0) ≤
      (n : ℝ) ^ 2 * (μ : ℝ) ^ a / 2 := by
  have hpt : ∀ z : Fin a → V, ew G z *
      (if 3 * ew G z < (#(interU G z) : ℝ) ^ 2 - #(interU G z) then 1 else 0) ≤
      ((#(interU G z) : ℝ) ^ 2 - #(interU G z) - ew G z) / 2 := by
    intro z
    have := eST_add_card_le (G := G) (interU G z)
    change ew G z + _ ≤ _ at this
    split_ifs with hz
    · linarith
    · rw [mul_zero]; linarith
  refine (sum_le_sum fun z _ => hpt z).trans ?_
  rw [← sum_div, sum_sub_distrib, sum_sub_distrib, sum_card_interU h, sum_ew h]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have := sum_card_interU_sq_le h a
  linarith

/-- **Estimate (2)**: small common neighbourhoods, `∑ e(U)·[|U| < y] ≤ y n d^a`. -/
theorem est_small (h : G.IsSRGWith n d ℓ μ) (a : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ z : Fin a → V, ew G z * (if (#(interU G z) : ℝ) < y then 1 else 0) ≤
      y * (n * (d : ℝ) ^ a) := by
  rw [← sum_card_interU h, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h2 : (0 : ℝ) ≤ #(interU G z) := Nat.cast_nonneg _
  split_ifs with hz
  · rw [mul_one]
    have h1 := ew_le_sq (G := G) z
    nlinarith
  · rw [mul_zero]; positivity

/-- **Estimate (3)**: a dense common neighbourhood of size `> u` drops below `y` in one step
with weight at most `3yd/(u-1)` times the total. -/
theorem est_jump (h : G.IsSRGWith n d ℓ μ) (a : ℕ) {y us : ℝ} (hy : 0 ≤ y) (hus : 1 < us) :
    ∑ z : Fin (a + 1) → V, ew G z * ((if (#(interU G z) : ℝ) < y then 1 else 0) *
      (if us < (#(interU G (Fin.tail z)) : ℝ) ∧
        (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) ≤ 3 * ew G (Fin.tail z)
        then 1 else 0)) ≤
      3 * y * d / (us - 1) * (n * d * (ℓ : ℝ) ^ a) := by
  rw [sum_fin_succ_pi, sum_comm, ← sum_ew h a, mul_sum]
  refine sum_le_sum fun z' _ => ?_
  simp only [Fin.tail_cons]
  have hus1 : 0 < us - 1 := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  by_cases hc : us < (#(interU G z') : ℝ) ∧
      (#(interU G z') : ℝ) ^ 2 - #(interU G z') ≤ 3 * ew G z'
  · simp only [if_pos hc, mul_one]
    have h1 : ∀ x, ew G (Fin.cons x z' : Fin (a + 1) → V) *
        (if (#(interU G (Fin.cons x z' : Fin (a + 1) → V)) : ℝ) < y then 1 else 0) ≤
        y * #(nbhd G x ∩ interU G z') := by
      intro x
      have h2 := ew_le_sq (G := G) (Fin.cons x z' : Fin (a + 1) → V)
      rw [interU_cons] at h2 ⊢
      have h3 : (0 : ℝ) ≤ #(nbhd G x ∩ interU G z') := Nat.cast_nonneg _
      split_ifs with hz
      · rw [mul_one]; nlinarith
      · rw [mul_zero]; positivity
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    rw [← mul_sum]
    have h4 : ∑ x, (#(nbhd G x ∩ interU G z') : ℝ) = d * #(interU G z') := by
      exact_mod_cast sum_card_nbhd_inter h (interU G z')
    rw [h4]
    -- `|U'|(u - 1) ≤ |U'|(|U'| - 1) ≤ 3 e(U')`
    have h5 : (#(interU G z') : ℝ) * (us - 1) ≤ 3 * ew G z' := by nlinarith
    have h6 : (#(interU G z') : ℝ) ≤ 3 * ew G z' / (us - 1) := by rwa [le_div_iff₀ hus1]
    have h7 : y * (d * #(interU G z')) ≤ y * (d * (3 * ew G z' / (us - 1))) := by gcongr
    refine h7.trans (le_of_eq ?_)
    field_simp
  · simp only [if_neg hc, mul_zero, sum_const_zero]
    have := ew_nonneg (G := G) z'
    positivity

/-- The one-step case analysis. -/
theorem trans_pt {a : ℕ} (z : Fin (a + 1) → V) (y us : ℝ) :
    (if us < (#(interU G (Fin.tail z)) : ℝ) then (1 : ℝ) else 0) ≤
      (if us < (#(interU G z) : ℝ) then 1 else 0) +
      (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0) +
      (if 3 * ew G (Fin.tail z) <
        (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) then 1 else 0) +
      (if (#(interU G z) : ℝ) < y then 1 else 0) *
        (if us < (#(interU G (Fin.tail z)) : ℝ) ∧
          (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) ≤ 3 * ew G (Fin.tail z)
          then 1 else 0) := by
  set u := (#(interU G z) : ℝ)
  set u' := (#(interU G (Fin.tail z)) : ℝ)
  set e' := ew G (Fin.tail z)
  have i1 : (0 : ℝ) ≤ if us < u then 1 else 0 := by split_ifs <;> norm_num
  have i2 : (0 : ℝ) ≤ if y ≤ u ∧ u ≤ us then 1 else 0 := by split_ifs <;> norm_num
  have i3 : (0 : ℝ) ≤ if 3 * e' < u' ^ 2 - u' then 1 else 0 := by split_ifs <;> norm_num
  have i4 : (0 : ℝ) ≤ (if u < y then 1 else 0) *
      (if us < u' ∧ u' ^ 2 - u' ≤ 3 * e' then 1 else 0) := by
    apply mul_nonneg <;> split_ifs <;> norm_num
  by_cases h1 : us < u'
  · rw [if_pos h1]
    by_cases h2 : us < u
    · rw [if_pos h2]; linarith
    by_cases h3 : y ≤ u
    · rw [if_pos (show y ≤ u ∧ u ≤ us from ⟨h3, le_of_not_gt h2⟩)]; linarith
    by_cases h4 : 3 * e' < u' ^ 2 - u'
    · rw [if_pos h4]; linarith
    · rw [if_pos (show u < y from lt_of_not_ge h3),
        if_pos (show us < u' ∧ u' ^ 2 - u' ≤ 3 * e' from ⟨h1, le_of_not_gt h4⟩)]; linarith
  · rw [if_neg h1]; linarith

/-- **One step of the process**: `λ A_a ≤ A_{a+1} + M_{a+1} + λ n²μ^a/2 + 3yd/(u-1) · ndλ^a`,
where `A` is the weight of `|U| > u` and `M` that of `y ≤ |U| ≤ u`. -/
theorem level_step (h : G.IsSRGWith n d ℓ μ) (a : ℕ) {y us : ℝ} (hy : 0 ≤ y) (hus : 1 < us) :
    (ℓ : ℝ) * ∑ z : Fin a → V, ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) ≤
      ∑ z : Fin (a + 1) → V, ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) +
      ∑ z : Fin (a + 1) → V,
        ew G z * (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0) +
      (ℓ : ℝ) * ((n : ℝ) ^ 2 * (μ : ℝ) ^ a / 2) +
      3 * y * d / (us - 1) * (n * d * (ℓ : ℝ) ^ a) := by
  rw [← sum_ew_cons h (fun z' => if us < (#(interU G z') : ℝ) then (1 : ℝ) else 0)]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hbad : ∑ z : Fin (a + 1) → V, ew G z * (if 3 * ew G (Fin.tail z) <
      (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) then 1 else 0) ≤
      (ℓ : ℝ) * ((n : ℝ) ^ 2 * (μ : ℝ) ^ a / 2) := by
    have e := sum_ew_cons h (a := a) (fun z' => if 3 * ew G z' < (#(interU G z') : ℝ) ^ 2 - #(interU G z')
      then (1 : ℝ) else 0)
    rw [e]
    exact mul_le_mul_of_nonneg_left (est_ratio h a) hℓ
  have hjump := est_jump h a hy hus
  have hpt : ∀ z : Fin (a + 1) → V,
      ew G z * (if us < (#(interU G (Fin.tail z)) : ℝ) then 1 else 0) ≤
      ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) +
      ew G z * (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0) +
      ew G z * (if 3 * ew G (Fin.tail z) <
        (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) then 1 else 0) +
      ew G z * ((if (#(interU G z) : ℝ) < y then 1 else 0) *
        (if us < (#(interU G (Fin.tail z)) : ℝ) ∧
          (#(interU G (Fin.tail z)) : ℝ) ^ 2 - #(interU G (Fin.tail z)) ≤ 3 * ew G (Fin.tail z)
          then 1 else 0)) := by
    intro z
    have := mul_le_mul_of_nonneg_left (trans_pt (G := G) z y us) (ew_nonneg (G := G) z)
    linarith
  refine (sum_le_sum fun z _ => hpt z).trans ?_
  simp only [sum_add_distrib]
  linarith

/-! ### Selecting a level -/

/-- **Telescoping and pigeonhole.** -/
theorem select_level {A M : ℕ → ℝ} {h₀ J : ℕ} {S ε η : ℝ}
    (h0 : 1 ≤ A h₀ + M h₀ + S)
    (hstep : ∀ i, i < J → A (h₀ + i) ≤ A (h₀ + i + 1) + M (h₀ + i + 1) + ε)
    (hend : A (h₀ + J) ≤ η) (htot : S + η + J * ε ≤ 1 / 2) :
    ∃ i ≤ J, 1 / (2 * ((J : ℝ) + 1)) ≤ M (h₀ + i) := by
  have tele : ∀ j ≤ J, A h₀ ≤ A (h₀ + j) + ∑ i ∈ range j, M (h₀ + i + 1) + j * ε := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (by omega)
      rw [sum_range_succ]
      push_cast
      rw [show h₀ + (j + 1) = h₀ + j + 1 by ring]
      linarith
  have h1 := tele J le_rfl
  have hsum : 1 / 2 ≤ ∑ i ∈ range (J + 1), M (h₀ + i) := by
    rw [sum_range_succ']
    simp only [add_zero]
    have e : ∀ i, h₀ + (i + 1) = h₀ + i + 1 := fun i => by ring
    simp only [e]
    linarith
  have hne : (range (J + 1)).Nonempty := ⟨0, mem_range.2 (Nat.succ_pos J)⟩
  have hle : ∑ _i ∈ range (J + 1), 1 / (2 * ((J : ℝ) + 1)) ≤ ∑ i ∈ range (J + 1), M (h₀ + i) := by
    rw [sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((J + 1 : ℕ) : ℝ) * (1 / (2 * ((J : ℝ) + 1))) = 1 / 2 := by
      push_cast; field_simp
    linarith
  obtain ⟨i, hi, hM⟩ := exists_le_of_sum_le hne hle
  exact ⟨i, by rw [mem_range] at hi; omega, hM⟩

/-- **The level selection** (the claim of Section 12.3, with a fixed number of draws): if the
non-dense, the small-start and the jump contributions are small and few sequences of `H` draws
have a large common neighbourhood, then for some `a ∈ [h₀, H]` the sequences of `a` draws with
`y ≤ |U| ≤ u` carry a `1/(2(H - h₀ + 1))`-fraction of the weight. -/
theorem edge_level (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d) (hℓ : 0 < ℓ)
    {h₀ H : ℕ} (hhH : h₀ ≤ H) {y us ε₁ ε₂ ε₃ η : ℝ} (hy : 0 ≤ y) (hus : 1 < us)
    (hbad : ∀ a, h₀ ≤ a → (n : ℝ) * (μ : ℝ) ^ a / (2 * d * (ℓ : ℝ) ^ a) ≤ ε₁)
    (hjump : 3 * y * d / ((us - 1) * ℓ) ≤ ε₂)
    (hsmall : y * (d : ℝ) ^ h₀ / (d * (ℓ : ℝ) ^ h₀) ≤ ε₃)
    (hbig : ∑ z : Fin H → V, ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) ≤
      η * (n * d * (ℓ : ℝ) ^ H))
    (htot : ε₃ + η + (H - h₀ : ℕ) * (ε₁ + ε₂) ≤ 1 / 2) :
    ∃ a, h₀ ≤ a ∧ a ≤ H ∧ n * d * (ℓ : ℝ) ^ a / (2 * (((H - h₀ : ℕ) : ℝ) + 1)) ≤
      ∑ z : Fin a → V,
        ew G z * (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hW : ∀ a : ℕ, (0 : ℝ) < n * d * (ℓ : ℝ) ^ a := fun a => by positivity
  set A : ℕ → ℝ := fun a => (∑ z : Fin a → V, ew G z *
    (if us < (#(interU G z) : ℝ) then 1 else 0)) / (n * d * (ℓ : ℝ) ^ a) with hA
  set M : ℕ → ℝ := fun a => (∑ z : Fin a → V, ew G z *
    (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0)) /
      (n * d * (ℓ : ℝ) ^ a) with hM
  set S : ℝ := (∑ z : Fin h₀ → V, ew G z * (if (#(interU G z) : ℝ) < y then 1 else 0)) /
    (n * d * (ℓ : ℝ) ^ h₀) with hS
  -- the partition at level `h₀`
  have h0 : 1 ≤ A h₀ + M h₀ + S := by
    have hpt : ∀ z : Fin h₀ → V, ew G z ≤
        ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0) +
        ew G z * (if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0) +
        ew G z * (if (#(interU G z) : ℝ) < y then 1 else 0) := by
      intro z
      have h1 := ew_nonneg (G := G) z
      rw [← mul_add, ← mul_add]
      refine le_mul_of_one_le_right h1 ?_
      by_cases h2 : us < (#(interU G z) : ℝ)
      · rw [if_pos h2]
        have : (0 : ℝ) ≤ if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0 := by
          split_ifs <;> norm_num
        have : (0 : ℝ) ≤ if (#(interU G z) : ℝ) < y then 1 else 0 := by split_ifs <;> norm_num
        linarith
      by_cases h3 : y ≤ (#(interU G z) : ℝ)
      · rw [if_neg h2, if_pos (show y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us from
          ⟨h3, le_of_not_gt h2⟩)]
        have : (0 : ℝ) ≤ if (#(interU G z) : ℝ) < y then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · rw [if_neg h2, if_pos (show (#(interU G z) : ℝ) < y from lt_of_not_ge h3)]
        have : (0 : ℝ) ≤ if y ≤ (#(interU G z) : ℝ) ∧ (#(interU G z) : ℝ) ≤ us then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    have h1 := sum_le_sum fun z (_ : z ∈ univ) => hpt z
    rw [sum_ew h, sum_add_distrib, sum_add_distrib] at h1
    simp only [hA, hM, hS]
    rw [← add_div, ← add_div, le_div_iff₀ (hW h₀), one_mul]
    exact h1
  -- the steps
  have hstep : ∀ i, i < H - h₀ → A (h₀ + i) ≤ A (h₀ + i + 1) + M (h₀ + i + 1) + (ε₁ + ε₂) := by
    intro i _
    set a := h₀ + i
    have h1 := level_step h a hy (by linarith : 1 < us)
    have h2 : (ℓ : ℝ) * ((n : ℝ) ^ 2 * (μ : ℝ) ^ a / 2) / (n * d * (ℓ : ℝ) ^ (a + 1)) =
        (n : ℝ) * (μ : ℝ) ^ a / (2 * d * (ℓ : ℝ) ^ a) := by
      rw [pow_succ]; field_simp; ring
    have h3 : 3 * y * d / (us - 1) * (n * d * (ℓ : ℝ) ^ a) / (n * d * (ℓ : ℝ) ^ (a + 1)) =
        3 * y * d / ((us - 1) * ℓ) := by
      have : us - 1 ≠ 0 := by linarith
      rw [pow_succ]; field_simp
    have h4 : (ℓ : ℝ) * (∑ z : Fin a → V, ew G z * (if us < (#(interU G z) : ℝ) then 1 else 0)) /
        (n * d * (ℓ : ℝ) ^ (a + 1)) = A a := by
      simp only [hA]; rw [pow_succ]; field_simp
    have h5 := div_le_div_of_nonneg_right h1 (hW (a + 1)).le
    rw [add_div, add_div, add_div, h2, h3, h4] at h5
    have h6 := hbad a (by omega)
    simp only [hA, hM] at h5 ⊢
    linarith
  -- the end
  have hend : A (h₀ + (H - h₀)) ≤ η := by
    rw [show h₀ + (H - h₀) = H by omega]
    simp only [hA]
    rw [div_le_iff₀ (hW H)]; exact hbig
  have hSε : S ≤ ε₃ := by
    simp only [hS]
    refine (div_le_div_of_nonneg_right (est_small h h₀ hy) (hW h₀).le).trans (le_of_eq_of_le ?_ hsmall)
    field_simp
  obtain ⟨i, hi, hMi⟩ := select_level (S := ε₃) (by linarith) hstep hend htot
  refine ⟨h₀ + i, by omega, by omega, ?_⟩
  simp only [hM] at hMi
  rw [le_div_iff₀ (hW _)] at hMi
  refine le_of_eq_of_le ?_ hMi
  field_simp

end WLUpper
