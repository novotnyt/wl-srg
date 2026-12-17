/-
# Lemma 7.4: independent intersections

For a fixed set `S` and `j` independent samples `F₁, …, F_j` of a random set `F`, the set
`T = S ∩ F₁ ∩ ⋯ ∩ F_j` (`interAll`) has `Pr(x ∈ T) = [x ∈ S] Pr(x ∈ F)ʲ` and
`Pr(x, y ∈ T) = [x, y ∈ S] Pr(x, y ∈ F)ʲ`.

* `exp_card_interAll`, `exp_card_sq_interAll`, `exp_eST_interAll` — the first two moments of
  `|T|` and the expected number of internal edges, as sums of these probabilities;
* `pz_window` — a Paley–Zygmund inequality with an upper cut-off:
  `Pr(μ/2 ≤ X ≤ 4𝔼X²/μ) ≥ μ²/(16 𝔼X²)` for `X ≥ 0` with mean `μ > 0`;
* `one_add_pow_le` — `(b + ξ)ʲ ≤ bʲ + j(b + L)ʲ⁻¹ ξ` for `0 ≤ ξ ≤ L`;
* `prod_event`, `product_core` — **Lemma 7.4**: conditioned on an event of probability at least
  `p₀/2`, the distribution of `T` is `δ`-admissible with constants `(prodC, 1/4)`;
  `product_adm` adds visibility for colour refinement.
-/
import SRGLogUpperBound.Sparse.Fast

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Intersections of independent samples -/

/-- `S ∩ F₁ ∩ ⋯ ∩ F_j`. -/
def interAll (S : Finset V) {j : ℕ} (fs : Fin j → St V) : Finset V :=
  S.filter fun x => ∀ i, x ∈ (fs i).1

omit [Fintype V] in
theorem mem_interAll {S : Finset V} {j : ℕ} {fs : Fin j → St V} {x : V} :
    x ∈ interAll S fs ↔ x ∈ S ∧ ∀ i, x ∈ (fs i).1 := by
  simp [interAll]

theorem prob_mem_interAll (F : FDist (St V)) (S : Finset V) (j : ℕ) (x : V) :
    (F.pi j).prob (fun fs => x ∈ interAll S fs) = if x ∈ S then incl F x ^ j else 0 := by
  classical
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    rw [FDist.prob_pi_forall F j (fun _ f => x ∈ f.1) _ fun fs => by
      simp [mem_interAll, hx]]
    simp [incl]
  · rw [ite_eq_right hx]
    rw [← FDist.prob_false (F.pi j)]
    exact FDist.prob_congr _ fun fs => ⟨fun h => hx (mem_interAll.1 h).1, False.elim⟩

theorem prob_mem₂_interAll (F : FDist (St V)) (S : Finset V) (j : ℕ) (x y : V) :
    (F.pi j).prob (fun fs => x ∈ interAll S fs ∧ y ∈ interAll S fs) =
      if x ∈ S ∧ y ∈ S then incl2 F x y ^ j else 0 := by
  classical
  by_cases hxy : x ∈ S ∧ y ∈ S
  · rw [ite_eq_left hxy]
    rw [FDist.prob_pi_forall F j (fun _ f => x ∈ f.1 ∧ y ∈ f.1) _ fun fs => by
      simp only [mem_interAll, hxy.1, hxy.2, true_and]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩]
    simp [incl2]
  · rw [ite_eq_right hxy]
    rw [← FDist.prob_false (F.pi j)]
    exact FDist.prob_congr _ fun fs =>
      ⟨fun h => hxy ⟨(mem_interAll.1 h.1).1, (mem_interAll.1 h.2).1⟩, False.elim⟩

omit [Fintype V] in
theorem interAll_subset (S : Finset V) {j : ℕ} (fs : Fin j → St V) : interAll S fs ⊆ S :=
  filter_subset _ _

/-- `𝔼|T| = ∑_{x ∈ S} Pr(x ∈ F)ʲ`. -/
theorem exp_card_interAll (F : FDist (St V)) (S : Finset V) (j : ℕ) :
    (F.pi j).exp (fun fs => (#(interAll S fs) : ℝ)) = ∑ x ∈ S, incl F x ^ j := by
  have e : ∀ fs : Fin j → St V, (#(interAll S fs) : ℝ) =
      ∑ x ∈ S, if x ∈ interAll S fs then (1 : ℝ) else 0 := by
    intro fs
    rw [← card_inter_eq_sum, inter_eq_right.2 (interAll_subset S fs)]
  simp_rw [e]
  rw [FDist.exp_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← FDist.prob_eq_exp, prob_mem_interAll, ite_eq_left hx]

/-- `𝔼|T|² = ∑_{x,y ∈ S} Pr(x, y ∈ F)ʲ`. -/
theorem exp_card_sq_interAll (F : FDist (St V)) (S : Finset V) (j : ℕ) :
    (F.pi j).exp (fun fs => (#(interAll S fs) : ℝ) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, incl2 F x y ^ j := by
  have e : ∀ fs : Fin j → St V, (#(interAll S fs) : ℝ) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, if x ∈ interAll S fs ∧ y ∈ interAll S fs then (1 : ℝ) else 0 := by
    intro fs
    rw [← card_inter_sq_eq_sum, inter_eq_right.2 (interAll_subset S fs)]
  simp_rw [e]
  rw [FDist.exp_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [FDist.exp_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← FDist.prob_eq_exp, prob_mem₂_interAll, ite_eq_left ⟨hx, hy⟩]

/-- `𝔼 e(T,T) = ∑_{x,y ∈ S, x ~ y} Pr(x, y ∈ F)ʲ`. -/
theorem exp_eST_interAll (F : FDist (St V)) (S : Finset V) (j : ℕ) :
    (F.pi j).exp (fun fs => (eST G (interAll S fs) (interAll S fs) : ℝ)) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then incl2 F x y ^ j else 0 := by
  have e : ∀ fs : Fin j → St V, (eST G (interAll S fs) (interAll S fs) : ℝ) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then
        (if x ∈ interAll S fs ∧ y ∈ interAll S fs then (1 : ℝ) else 0) else 0 := by
    intro fs
    have := eST_inter_eq_sum (G := G) S (interAll S fs)
    rw [inter_eq_right.2 (interAll_subset S fs)] at this
    rw [this, sum_filter, sum_product]
  simp_rw [e]
  rw [FDist.exp_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [FDist.exp_sum]
  refine sum_congr rfl fun y hy => ?_
  split_ifs with hadj
  · rw [← FDist.prob_eq_exp, prob_mem₂_interAll, ite_eq_left ⟨hx, hy⟩]
  · exact FDist.exp_const _ 0

/-! ### Elementary inequalities -/

/-- `(b + ξ)ʲ ≤ bʲ + j(b + L)ʲ⁻¹ ξ` for `0 ≤ b`, `0 ≤ ξ ≤ L`. -/
theorem one_add_pow_le {b ξ L : ℝ} (hb : 0 ≤ b) (hξ : 0 ≤ ξ) (hξL : ξ ≤ L) (j : ℕ) :
    (b + ξ) ^ j ≤ b ^ j + j * (b + L) ^ (j - 1) * ξ := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    have hbL : b + ξ ≤ b + L := by linarith
    have h1 : (b + ξ) ^ (k + 1) = (b + ξ) ^ k * (b + ξ) := pow_succ _ _
    have h2 : (b + ξ) ^ k ≤ (b + L) ^ k := pow_le_pow_left₀ (by linarith) hbL k
    have hk1 : k + 1 - 1 = k := by omega
    have hk2 : k - 1 + 1 = k := by omega
    rw [h1, hk1]
    have e1 : (b + ξ) ^ k * (b + ξ) = (b + ξ) ^ k * b + (b + ξ) ^ k * ξ := by ring
    rw [e1]
    have e2 : (b + ξ) ^ k * b ≤ (b ^ k + k * (b + L) ^ (k - 1) * ξ) * b :=
      mul_le_mul_of_nonneg_right ih hb
    have e3 : (b + ξ) ^ k * ξ ≤ (b + L) ^ k * ξ := mul_le_mul_of_nonneg_right h2 hξ
    have e4 : (b + L) ^ (k - 1) * b ≤ (b + L) ^ k := by
      calc (b + L) ^ (k - 1) * b ≤ (b + L) ^ (k - 1) * (b + L) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
        _ = (b + L) ^ k := by rw [← pow_succ, hk2]
    have e5 : (k : ℝ) * (b + L) ^ (k - 1) * ξ * b ≤ k * (b + L) ^ k * ξ := by
      have : (k : ℝ) * ξ * ((b + L) ^ (k - 1) * b) ≤ k * ξ * (b + L) ^ k :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
      linarith [this]
    have e6 : (b ^ k + k * (b + L) ^ (k - 1) * ξ) * b =
        b ^ (k + 1) + k * (b + L) ^ (k - 1) * ξ * b := by ring
    push_cast
    have e7 : ((k : ℝ) + 1) * (b + L) ^ k * ξ = k * (b + L) ^ k * ξ + (b + L) ^ k * ξ := by ring
    linarith [e2, e3, e5, e6, e7]

/-- **Paley–Zygmund** with an upper cut-off: for `X ≥ 0` with mean `μ > 0`,
`Pr(μ/2 ≤ X ≤ 4𝔼X²/μ) ≥ μ²/(16 𝔼X²)`. -/
theorem pz_window {α : Type*} [Fintype α] (D : FDist α) (X : α → ℝ) (hX : ∀ a, 0 ≤ X a)
    (hμ : 0 < D.exp X) :
    D.exp X ^ 2 / (16 * D.exp fun a => X a ^ 2) ≤ D.prob fun a =>
      D.exp X / 2 ≤ X a ∧ X a ≤ 4 * (D.exp fun a => X a ^ 2) / D.exp X := by
  classical
  set μ' := D.exp X
  set E2 := D.exp fun a => X a ^ 2
  have hE2 : 0 < E2 := by
    have : μ' ^ 2 ≤ E2 := by
      have := D.var_le X
      have h0 : 0 ≤ D.exp (fun a => (X a - D.exp X) ^ 2) := D.exp_nonneg fun a _ => sq_nonneg _
      linarith
    nlinarith
  set M := 4 * E2 / μ'
  have hM : 0 < M := by positivity
  -- pointwise: `X ≤ μ/2 + M·1_A + X²/M`
  have hpt : ∀ a, X a ≤ μ' / 2 + M * (if μ' / 2 ≤ X a ∧ X a ≤ M then 1 else 0) + X a ^ 2 / M := by
    intro a
    have hXa := hX a
    have hq : 0 ≤ X a ^ 2 / M := by positivity
    by_cases h1 : X a < μ' / 2
    · have : 0 ≤ M * (if μ' / 2 ≤ X a ∧ X a ≤ M then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · push Not at h1
      by_cases h2 : X a ≤ M
      · rw [ite_eq_left ⟨h1, h2⟩]; linarith
      · rw [ite_eq_right (by tauto)]
        push Not at h2
        have : X a ≤ X a ^ 2 / M := by
          rw [le_div_iff₀ hM]; nlinarith
        linarith
  have hexp := D.exp_mono fun a _ => hpt a
  rw [D.exp_add, D.exp_add, D.exp_const, D.exp_mul_left] at hexp
  have hdiv : D.exp (fun a => X a ^ 2 / M) = E2 / M := by
    rw [show (fun a => X a ^ 2 / M) = fun a => X a ^ 2 * (1 / M) by ext; ring, D.exp_mul_right]
    ring
  rw [hdiv, ← FDist.prob_eq_exp] at hexp
  have hE2M : E2 / M = μ' / 4 := by
    simp only [M]; field_simp
  rw [hE2M] at hexp
  -- `M Pr(A) ≥ μ/4`
  have hP : μ' / 4 ≤ M * D.prob (fun a => μ' / 2 ≤ X a ∧ X a ≤ M) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : μ' ^ 2 = 16 * E2 * (μ' / 4) / M := by
    simp only [M]; field_simp; ring
  rw [e, div_le_iff₀ hM]
  nlinarith [hP]

/-! ### The moments under (P1)–(P3) -/

/-- **The mean**: `𝔼|T| ≥ a^{j+1} |S| τʲ`. -/
theorem prod_mean_ge (F : FDist (St V)) (S : Finset V) (j : ℕ) {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (hP1' : a * #S ≤ #(S.filter fun x => a * τ ≤ incl F x)) :
    a ^ (j + 1) * (#S * τ ^ j) ≤ (F.pi j).exp (fun fs => (#(interAll S fs) : ℝ)) := by
  rw [exp_card_interAll]
  have h1 : ∑ x ∈ S.filter (fun x => a * τ ≤ incl F x), (a * τ) ^ j ≤ ∑ x ∈ S, incl F x ^ j := by
    calc ∑ x ∈ S.filter (fun x => a * τ ≤ incl F x), (a * τ) ^ j ≤
          ∑ x ∈ S.filter (fun x => a * τ ≤ incl F x), incl F x ^ j :=
          sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (mem_filter.1 hx).2 j
      _ ≤ ∑ x ∈ S, incl F x ^ j :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => pow_nonneg (incl_nonneg F x) j
  rw [sum_const, nsmul_eq_mul] at h1
  calc a ^ (j + 1) * (#S * τ ^ j) = (a * #S) * (a * τ) ^ j := by ring
    _ ≤ #(S.filter fun x => a * τ ≤ incl F x) * (a * τ) ^ j := by gcongr
    _ ≤ _ := h1

/-- `(b + L)^{j-1} L ≤ (b + 1)^{j-1} Lʲ` for `L ≥ 1`. -/
theorem bL_pow_le {b L : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L) {j : ℕ} (hj : 1 ≤ j) :
    (b + L) ^ (j - 1) * L ≤ (b + 1) ^ (j - 1) * L ^ j := by
  have h1 : b + L ≤ (b + 1) * L := by nlinarith
  have h2 : (b + L) ^ (j - 1) ≤ ((b + 1) * L) ^ (j - 1) := pow_le_pow_left₀ (by linarith) h1 _
  have e : ((b + 1) * L) ^ (j - 1) * L = (b + 1) ^ (j - 1) * L ^ j := by
    rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
  calc (b + L) ^ (j - 1) * L ≤ ((b + 1) * L) ^ (j - 1) * L :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = _ := e

/-- The error terms: `j(b + L)^{j-1} N L/m ≤ j(b + 1)^{j-1} N|S|²/n²` when `n²L^{2j} ≤ |S|²m`. -/
theorem err_le {b L N m nn S2 : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L) (hm : 0 < m) (hN : 0 ≤ N)
    (hnn : 0 < nn) {j : ℕ} (hj : 1 ≤ j) (hS : nn * L ^ (2 * j) ≤ S2 * m) :
    j * (b + L) ^ (j - 1) * (N * L / m) ≤ j * (b + 1) ^ (j - 1) * (N * S2 / nn) := by
  have h1 := bL_pow_le hb hL hj
  have hLj : L ^ j ≤ L ^ (2 * j) := pow_le_pow_right₀ hL (by omega)
  have hb1 : 0 ≤ (b + 1) ^ (j - 1) := by positivity
  have h2 : (b + L) ^ (j - 1) * (N * L / m) ≤ (b + 1) ^ (j - 1) * (N * S2 / nn) := by
    have e : (b + L) ^ (j - 1) * (N * L / m) = ((b + L) ^ (j - 1) * L) * (N / m) := by ring
    rw [e]
    have hL2 : L ^ j * (N / m) ≤ N * S2 / nn := by
      calc L ^ j * (N / m) ≤ L ^ (2 * j) * (N / m) := by gcongr
        _ = N * (nn * L ^ (2 * j)) / (nn * m) := by field_simp
        _ ≤ N * (S2 * m) / (nn * m) := by gcongr
        _ = N * S2 / nn := by field_simp
    calc ((b + L) ^ (j - 1) * L) * (N / m) ≤ ((b + 1) ^ (j - 1) * L ^ j) * (N / m) := by gcongr
      _ = (b + 1) ^ (j - 1) * (L ^ j * (N / m)) := by ring
      _ ≤ (b + 1) ^ (j - 1) * (N * S2 / nn) := by gcongr
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  calc j * (b + L) ^ (j - 1) * (N * L / m) = j * ((b + L) ^ (j - 1) * (N * L / m)) := by ring
    _ ≤ j * ((b + 1) ^ (j - 1) * (N * S2 / nn)) := by gcongr
    _ = j * (b + 1) ^ (j - 1) * (N * S2 / nn) := by ring

/-- The pair term: `Pr(x,y ∈ F)ʲ ≤ τ^{2j}(bʲ + j(b+L)^{j-1}ξ)` for `x ≠ y`. -/
theorem incl2_pow_le (F : FDist (St V)) {j : ℕ} {τ L b : ℝ} (hb : 1 ≤ b) (ξ : V → V → ℝ)
    (hξ0 : ∀ x y, 0 ≤ ξ x y) (hξL : ∀ x y, ξ x y ≤ L)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y)) {x y : V} (hxy : x ≠ y) :
    incl2 F x y ^ j ≤ τ ^ (2 * j) * (b ^ j + j * (b + L) ^ (j - 1) * ξ x y) := by
  calc incl2 F x y ^ j ≤ (τ ^ 2 * (b + ξ x y)) ^ j :=
        pow_le_pow_left₀ (incl2_nonneg F x y) (hP2 x y hxy) j
    _ = τ ^ (2 * j) * (b + ξ x y) ^ j := by rw [mul_pow, ← pow_mul]
    _ ≤ τ ^ (2 * j) * (b ^ j + j * (b + L) ^ (j - 1) * ξ x y) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le (by linarith) (hξ0 x y) (hξL x y) j)
          (by rw [pow_mul]; positivity)

/-- **The second moment**: `𝔼|T|² ≤ C₂ (|S|τʲ)²`, `C₂ = 1 + bʲ + j(b+1)^{j-1}`. -/
theorem prod_E2_le (F : FDist (St V)) (S : Finset V) {j : ℕ} (hj : 1 ≤ j) {τ L b m : ℝ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (hb : 1 ≤ b) (hm : 0 < m) (hn : 0 < n)
    (hP1 : ∀ x, incl F x ≤ L * τ) (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y)
    (hξL : ∀ x y, ξ x y ≤ L) (hξ1 : ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * L / m)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y))
    (hS : (n : ℝ) ^ 2 * L ^ (2 * j) ≤ (#S : ℝ) ^ 2 * m) (hLs : L ^ j ≤ #S * τ ^ j) :
    (F.pi j).exp (fun fs => (#(interAll S fs) : ℝ) ^ 2) ≤
      (1 + b ^ j + j * (b + 1) ^ (j - 1)) * (#S * τ ^ j) ^ 2 := by
  rw [exp_card_sq_interAll]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ x y, incl2 F x y ^ j ≤ (if x = y then (L * τ) ^ j else 0) +
      τ ^ (2 * j) * (b ^ j + j * (b + L) ^ (j - 1) * ξ x y) := by
    intro x y
    have h0 : 0 ≤ τ ^ (2 * j) * (b ^ j + j * (b + L) ^ (j - 1) * ξ x y) := by
      have := hξ0 x y
      have : 0 ≤ b + L := by linarith
      positivity
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, incl2_self]
      have := pow_le_pow_left₀ (incl_nonneg F x) (hP1 x) j
      linarith
    · rw [ite_eq_right hxy, zero_add]
      exact incl2_pow_le F hb ξ hξ0 hξL hP2 hxy
  set c : ℝ := j * (b + L) ^ (j - 1)
  have hsum := sum_le_sum fun x (_ : x ∈ S) => sum_le_sum fun y (_ : y ∈ S) => hterm x y
  have hA : ∑ x ∈ S, ∑ y ∈ S, (if x = y then (L * τ) ^ j else 0) = #S * (L * τ) ^ j := by
    rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]
  have hB : ∑ x ∈ S, ∑ y ∈ S, τ ^ (2 * j) * (b ^ j + c * ξ x y) =
      τ ^ (2 * j) * ((#S : ℝ) ^ 2 * b ^ j) + τ ^ (2 * j) * (c * ∑ x ∈ S, ∑ y ∈ S, ξ x y) := by
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  simp only [sum_add_distrib] at hsum
  rw [hA, hB] at hsum
  refine hsum.trans ?_
  have hξS : ∑ x ∈ S, ∑ y ∈ S, ξ x y ≤ (n : ℝ) ^ 2 * L / m := by
    refine le_trans ?_ hξ1
    refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun y _ _ => hξ0 x y).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ =>
      sum_nonneg fun y _ => hξ0 x y
  have herr := err_le (b := b) (L := L) (m := m) (N := (n : ℝ) ^ 2) (nn := (n : ℝ) ^ 2)
    (S2 := (#S : ℝ) ^ 2) (by linarith) hL hm (by positivity) (by positivity) hj hS
  rw [show (n : ℝ) ^ 2 * (#S : ℝ) ^ 2 / (n : ℝ) ^ 2 = (#S : ℝ) ^ 2 by field_simp] at herr
  have hτ2 : (0 : ℝ) ≤ τ ^ (2 * j) := by positivity
  have hc0 : 0 ≤ c := by positivity
  have h1 : c * ∑ x ∈ S, ∑ y ∈ S, ξ x y ≤ j * (b + 1) ^ (j - 1) * (#S : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hξS hc0).trans herr
  have hLτ : (#S : ℝ) * (L * τ) ^ j ≤ (#S * τ ^ j) ^ 2 := by
    rw [mul_pow]
    have hs0 : (0 : ℝ) ≤ #S * τ ^ j := by positivity
    calc (#S : ℝ) * (L ^ j * τ ^ j) = L ^ j * (#S * τ ^ j) := by ring
      _ ≤ (#S * τ ^ j) * (#S * τ ^ j) := mul_le_mul_of_nonneg_right hLs hs0
      _ = (#S * τ ^ j) ^ 2 := by ring
  have e2 : (#S * τ ^ j) ^ 2 = τ ^ (2 * j) * (#S : ℝ) ^ 2 := by ring
  have h2 := mul_le_mul_of_nonneg_left h1 hτ2
  have e3 : (1 + b ^ j + j * (b + 1) ^ (j - 1)) * (#S * τ ^ j) ^ 2 =
      (#S * τ ^ j) ^ 2 + τ ^ (2 * j) * ((#S : ℝ) ^ 2 * b ^ j) +
        τ ^ (2 * j) * (j * (b + 1) ^ (j - 1) * (#S : ℝ) ^ 2) := by rw [e2]; ring
  rw [e3]
  linarith

/-- **The edges**: `𝔼 e(T,T) ≤ C₃ (d/n)(|S|τʲ)²`, `C₃ = b^{j+1} + j(b+1)^{j-1}`. -/
theorem prod_Ee_le (F : FDist (St V)) (S : Finset V) {j : ℕ} (hj : 1 ≤ j) {τ L b m : ℝ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (hb : 1 ≤ b) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y) (hξL : ∀ x y, ξ x y ≤ L)
    (hξ2 : ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * L / m)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y))
    (hS : (n : ℝ) ^ 2 * L ^ (2 * j) ≤ (#S : ℝ) ^ 2 * m) (hν : nu G S ≤ b * ((d : ℝ) / n)) :
    (F.pi j).exp (fun fs => (eST G (interAll S fs) (interAll S fs) : ℝ)) ≤
      (b ^ (j + 1) + j * (b + 1) ^ (j - 1)) * ((d : ℝ) / n) * (#S * τ ^ j) ^ 2 := by
  rw [exp_eST_interAll]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm : ∀ x y, (if G.Adj x y then incl2 F x y ^ j else 0) ≤
      τ ^ (2 * j) * (b ^ j * (if G.Adj x y then 1 else 0) +
        j * (b + L) ^ (j - 1) * (if G.Adj x y then ξ x y else 0)) := by
    intro x y
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj, mul_one]
      exact incl2_pow_le F hb ξ hξ0 hξL hP2 (G.ne_of_adj hadj)
    · simp [ite_eq_right hadj]
  set c : ℝ := j * (b + L) ^ (j - 1)
  have hsum := sum_le_sum fun x (_ : x ∈ S) => sum_le_sum fun y (_ : y ∈ S) => hterm x y
  have hB : ∑ x ∈ S, ∑ y ∈ S, τ ^ (2 * j) * (b ^ j * (if G.Adj x y then (1 : ℝ) else 0) +
        c * (if G.Adj x y then ξ x y else 0)) =
      τ ^ (2 * j) * (b ^ j * ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0)) +
        τ ^ (2 * j) * (c * ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then ξ x y else 0)) := by
    simp only [mul_add, sum_add_distrib, ← mul_sum]
  rw [hB] at hsum
  refine hsum.trans ?_
  have hξS : ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then ξ x y else 0) ≤ n * d * L / m := by
    have h0 : ∀ x y, 0 ≤ (if G.Adj x y then ξ x y else 0) := fun x y => by
      split_ifs; exacts [hξ0 x y, le_rfl]
    refine le_trans ?_ hξ2
    refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun y _ _ => h0 x y).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ =>
      sum_nonneg fun y _ => h0 x y
  have herr := err_le (b := b) (L := L) (m := m) (N := (n : ℝ) * d) (nn := (n : ℝ) ^ 2)
    (S2 := (#S : ℝ) ^ 2) (by linarith) hL hm (by positivity) (by positivity) hj hS
  rw [show (n : ℝ) * d * (#S : ℝ) ^ 2 / (n : ℝ) ^ 2 = (d : ℝ) / n * (#S : ℝ) ^ 2 by field_simp]
    at herr
  have he : ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) ≤
      b * ((d : ℝ) / n) * (#S : ℝ) ^ 2 := by
    rw [← eST_eq_sum]
    rcases S.eq_empty_or_nonempty with hS0 | hS0
    · subst hS0; simp [eST]
    · have hS2 : (0 : ℝ) < (#S : ℝ) ^ 2 := by have := hS0.card_pos; positivity
      unfold nu at hν
      rw [div_le_iff₀ hS2] at hν
      exact hν
  have hτ2 : (0 : ℝ) ≤ τ ^ (2 * j) := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hb0 : (0 : ℝ) ≤ b ^ j := by positivity
  have h1 : c * ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then ξ x y else 0) ≤
      j * (b + 1) ^ (j - 1) * ((d : ℝ) / n * (#S : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left hξS hc0).trans herr
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hb0) hτ2
  have h3 := mul_le_mul_of_nonneg_left h1 hτ2
  have e3 : (b ^ (j + 1) + j * (b + 1) ^ (j - 1)) * ((d : ℝ) / n) * (#S * τ ^ j) ^ 2 =
      τ ^ (2 * j) * (b ^ j * (b * ((d : ℝ) / n) * (#S : ℝ) ^ 2)) +
        τ ^ (2 * j) * (j * (b + 1) ^ (j - 1) * ((d : ℝ) / n * (#S : ℝ) ^ 2)) := by ring
  rw [e3]
  linarith

/-! ### Lemma 7.4 -/

/-- `C₂ = 1 + bʲ + j(b+1)^{j-1}`. -/
noncomputable def pC2 (j : ℕ) (b : ℝ) : ℝ := 1 + b ^ j + j * (b + 1) ^ (j - 1)

/-- `C₃ = b^{j+1} + j(b+1)^{j-1}`. -/
noncomputable def pC3 (j : ℕ) (b : ℝ) : ℝ := b ^ (j + 1) + j * (b + 1) ^ (j - 1)

/-- The Paley–Zygmund probability `p₀ = a^{2j+2}/(16C₂)`. -/
noncomputable def pP0 (j : ℕ) (a b : ℝ) : ℝ := a ^ (2 * j + 2) / (16 * pC2 j b)

/-- The edge cut-off `C₃' = 2C₃/p₀`. -/
noncomputable def pC3' (j : ℕ) (a b : ℝ) : ℝ := 2 * pC3 j b / pP0 j a b

/-- The admissibility constant of Lemma 7.4. -/
noncomputable def prodC (j : ℕ) (a b c₄ C₀ : ℝ) : ℝ :=
  max 1 (max (2 * c₄ / a ^ (j + 1))
    (max (4 * pC2 j b * c₄ / a ^ (j + 1)) (4 * pC3' j a b * C₀ ^ 2 / a ^ (2 * j + 2))))

/-- The threshold of Lemma 7.4. -/
noncomputable def prodK (j : ℕ) (a b c₄ C₀ : ℝ) : ℝ :=
  max (2 * c₄ / pP0 j a b)
    (max (2 * (b + 1) ^ j * c₄ ^ 2 / pP0 j a b) (4 * pC3' j a b * C₀ / a ^ (2 * j + 2)))

theorem pC2_pos {j : ℕ} {b : ℝ} (hb : 1 ≤ b) : 1 ≤ pC2 j b := by
  unfold pC2
  have : 0 ≤ b ^ j := by positivity
  have : (0 : ℝ) ≤ j * (b + 1) ^ (j - 1) := by positivity
  linarith

theorem pP0_pos {j : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) : 0 < pP0 j a b := by
  unfold pP0
  have := pC2_pos (j := j) hb
  positivity

theorem pC3_nonneg {j : ℕ} {b : ℝ} (hb : 1 ≤ b) : 0 ≤ pC3 j b := by
  unfold pC3
  have : 0 ≤ b := by linarith
  positivity

open Classical in
/-- The good event of Lemma 7.4 has probability at least `p₀/2`, and on it
`a^{j+1}s/2 ≤ |T| ≤ 4C₂s/a^{j+1}` and `e(T,T) ≤ C₃'(d/n)s²`, where `s = |S|τʲ`. -/
theorem prod_event (F : FDist (St V)) (S : Finset V) {j : ℕ} (hj : 1 ≤ j) {τ L a b m : ℝ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (ha : 0 < a) (hb : 1 ≤ b) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hP1 : ∀ x, incl F x ≤ L * τ) (hP1' : a * #S ≤ #(S.filter fun x => a * τ ≤ incl F x))
    (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y) (hξL : ∀ x y, ξ x y ≤ L)
    (hξ1 : ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * L / m)
    (hξ2 : ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * L / m)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y))
    (hP3a : nu G S ≤ b * ((d : ℝ) / n)) (hS : (n : ℝ) ^ 2 * L ^ (2 * j) ≤ (#S : ℝ) ^ 2 * m)
    (hP3c : L ^ j ≤ #S * τ ^ j) :
    pP0 j a b / 2 ≤ (F.pi j).prob (fun fs =>
      a ^ (j + 1) * (#S * τ ^ j) / 2 ≤ #(interAll S fs) ∧
      (#(interAll S fs) : ℝ) ≤ 4 * pC2 j b * (#S * τ ^ j) / a ^ (j + 1) ∧
      (eST G (interAll S fs) (interAll S fs) : ℝ) ≤ pC3' j a b * ((d : ℝ) / n) * (#S * τ ^ j) ^ 2) := by
  set P := F.pi j
  set sS : ℝ := #S * τ ^ j with hsS
  have hs1 : 1 ≤ sS := le_trans (one_le_pow₀ hL) hP3c
  have hs0 : 0 < sS := by linarith
  set X : (Fin j → St V) → ℝ := fun fs => (#(interAll S fs) : ℝ)
  have hX0 : ∀ fs, 0 ≤ X fs := fun fs => Nat.cast_nonneg _
  have hμ := prod_mean_ge F S j hτ ha hP1'
  have hE2 := prod_E2_le F S hj hτ hL hb hm hn hP1 ξ hξ0 hξL hξ1 hP2 hS hP3c
  have hEe := prod_Ee_le (G := G) F S hj hτ hL hb hm hn hd ξ hξ0 hξL hξ2 hP2 hS hP3a
  set μ' := P.exp X
  set E2 := P.exp fun fs => X fs ^ 2
  have hC2 := pC2_pos (j := j) hb
  have ha1 : 0 < a ^ (j + 1) := by positivity
  have hμ0 : 0 < μ' := lt_of_lt_of_le (by positivity) hμ
  have hpz := pz_window P X hX0 hμ0
  -- `p₀ ≤ μ²/(16 E2)`
  have hp0 : pP0 j a b ≤ μ' ^ 2 / (16 * E2) := by
    have hE20 : 0 < E2 := by
      have : μ' ^ 2 ≤ E2 := by
        have := P.var_le X
        have h0 : 0 ≤ P.exp (fun a => (X a - P.exp X) ^ 2) := P.exp_nonneg fun a _ => sq_nonneg _
        linarith
      nlinarith
    unfold pP0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (a ^ (j + 1) * sS) ^ 2 ≤ μ' ^ 2 := pow_le_pow_left₀ (by positivity) hμ 2
    have e : a ^ (2 * j + 2) = (a ^ (j + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [e]
    calc (a ^ (j + 1)) ^ 2 * (16 * E2) ≤ (a ^ (j + 1)) ^ 2 * (16 * (pC2 j b * sS ^ 2)) := by
          gcongr; unfold pC2; exact hE2
      _ = 16 * pC2 j b * (a ^ (j + 1) * sS) ^ 2 := by ring
      _ ≤ 16 * pC2 j b * μ' ^ 2 := by gcongr
      _ = μ' ^ 2 * (16 * pC2 j b) := by ring
  -- the edges
  have hp0' := pP0_pos (j := j) ha hb
  have hC3 := pC3_nonneg (j := j) hb
  have hedge : P.prob (fun fs => pC3' j a b * ((d : ℝ) / n) * sS ^ 2 <
      (eST G (interAll S fs) (interAll S fs) : ℝ)) ≤ pP0 j a b / 2 := by
    have hdn : (0 : ℝ) < (d : ℝ) / n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    rcases hC3.lt_or_eq with hC3' | hC3'
    · have hc : 0 < pC3' j a b * ((d : ℝ) / n) * sS ^ 2 := by
        unfold pC3'; positivity
      refine (P.markov' (fun _ _ => Nat.cast_nonneg _) hc).trans ?_
      rw [div_le_iff₀ hc]
      unfold pC3'
      have e : pP0 j a b / 2 * (2 * pC3 j b / pP0 j a b * ((d : ℝ) / n) * sS ^ 2) =
          pC3 j b * ((d : ℝ) / n) * sS ^ 2 := by field_simp
      rw [e]; unfold pC3; exact hEe
    · -- `C₃ = 0` is impossible since `b ≥ 1`
      unfold pC3 at hC3'
      have : (0 : ℝ) < b ^ (j + 1) := by positivity
      have : (0 : ℝ) ≤ j * (b + 1) ^ (j - 1) := by positivity
      linarith
  -- combine
  have hA1 : pP0 j a b ≤ P.prob fun fs => μ' / 2 ≤ X fs ∧ X fs ≤ 4 * E2 / μ' := hp0.trans hpz
  have hsplit : P.prob (fun fs => μ' / 2 ≤ X fs ∧ X fs ≤ 4 * E2 / μ') ≤
      P.prob (fun fs => a ^ (j + 1) * sS / 2 ≤ #(interAll S fs) ∧
        (#(interAll S fs) : ℝ) ≤ 4 * pC2 j b * sS / a ^ (j + 1) ∧
        (eST G (interAll S fs) (interAll S fs) : ℝ) ≤ pC3' j a b * ((d : ℝ) / n) * sS ^ 2) +
      P.prob (fun fs => pC3' j a b * ((d : ℝ) / n) * sS ^ 2 <
        (eST G (interAll S fs) (interAll S fs) : ℝ)) := by
    refine le_trans (P.prob_mono fun fs _ hfs => ?_) (P.prob_or_le _ _)
    by_cases he : (eST G (interAll S fs) (interAll S fs) : ℝ) ≤
        pC3' j a b * ((d : ℝ) / n) * sS ^ 2
    · left
      refine ⟨le_trans ?_ hfs.1, hfs.2.trans ?_, he⟩
      · linarith
      · rw [div_le_div_iff₀ hμ0 ha1]
        have h1 : E2 ≤ pC2 j b * sS ^ 2 := by unfold pC2; exact hE2
        calc 4 * E2 * a ^ (j + 1) ≤ 4 * (pC2 j b * sS ^ 2) * a ^ (j + 1) := by gcongr
          _ = 4 * pC2 j b * sS * (a ^ (j + 1) * sS) := by ring
          _ ≤ 4 * pC2 j b * sS * μ' := by gcongr
    · right; push Not at he; exact he
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma 7.4.** The distribution of `S ∩ F₁ ∩ ⋯ ∩ F_j`, conditioned on the event of
`prod_event`, is `δ`-admissible with constants `(prodC, 1/4)`, and its outcomes are of the form
`interAll S fs` for outcomes `fs` of the `j` samples (visibility is added in `product_adm`). -/
theorem product_core (_h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (S : Finset V) {j : ℕ} (hj : 1 ≤ j) (F : FDist (St V)) {τ L a b c₄ δ : ℝ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (ha : 0 < a) (hb : 1 ≤ b) (hc₄ : 1 ≤ c₄) (hδ : 0 < δ)
    (hP1 : ∀ x, incl F x ≤ L * τ) (hP1' : a * #S ≤ #(S.filter fun x => a * τ ≤ incl F x))
    (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y) (hξL : ∀ x y, ξ x y ≤ L)
    (hξ1 : ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * L / m)
    (hξ2 : ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * L / m)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y))
    (hP3a : nu G S ≤ b * ((d : ℝ) / n)) (hP3b : (n : ℝ) * L ^ j ≤ #S * m ^ ((1 : ℝ) / 4))
    (hP3c : L ^ j ≤ #S * τ ^ j) (hP4 : δ * ((n : ℝ) / d) ^ 2 ≤ c₄ * (#S * τ ^ j))
    (hP4' : #S * τ ^ j ≤ c₄ * δ * ((n : ℝ) / d) ^ 2)
    (hK : prodK j a b c₄ C₀ ≤ m ^ ((1 : ℝ) / 4)) (hlog : prodK j a b c₄ C₀ * Real.log n ≤ m)
    (hn2 : 2 ≤ n) :
    ∃ D : Distr V, AdmDistr G n d δ (prodC j a b c₄ C₀) (1 / 4) m R D ∧
      ∀ T, 0 < D.w T → ∃ fs : Fin j → St V, 0 < (F.pi j).w fs ∧ T = interAll S fs := by
  obtain ⟨hm1, hC₀1, hRd, hR2, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  set sS : ℝ := #S * τ ^ j with hsS
  have hs1 : 1 ≤ sS := le_trans (one_le_pow₀ hL) hP3c
  have hs0 : 0 < sS := by linarith
  have hS0 : (0 : ℝ) < #S := by
    by_contra hc; push Not at hc
    have : sS ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  -- `n L^j ≤ |S| m^{1/4}` squared
  have hq : (m ^ ((1 : ℝ) / 4)) ^ 2 = m ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
  have hhalf : m ^ ((1 : ℝ) / 2) ≤ m := by
    calc m ^ ((1 : ℝ) / 2) ≤ m ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      _ = m := Real.rpow_one m
  have hSq' : (n : ℝ) ^ 2 * (L ^ j) ^ 2 ≤ (#S : ℝ) ^ 2 * m ^ ((1 : ℝ) / 2) := by
    have := pow_le_pow_left₀ (by positivity) hP3b 2
    rw [mul_pow, mul_pow, hq] at this
    exact this
  have hSq : (n : ℝ) ^ 2 * L ^ (2 * j) ≤ (#S : ℝ) ^ 2 * m := by
    rw [show L ^ (2 * j) = (L ^ j) ^ 2 by rw [← pow_mul, mul_comm]]
    calc (n : ℝ) ^ 2 * (L ^ j) ^ 2 ≤ (#S : ℝ) ^ 2 * m ^ ((1 : ℝ) / 2) := hSq'
      _ ≤ (#S : ℝ) ^ 2 * m := by gcongr
  have hev := prod_event (G := G) F S hj hτ hL ha hb hm0 hn hd hP1 hP1' ξ hξ0 hξL hξ1 hξ2 hP2
    hP3a hSq hP3c
  set A : (Fin j → St V) → Prop := fun fs =>
    a ^ (j + 1) * sS / 2 ≤ #(interAll S fs) ∧
      (#(interAll S fs) : ℝ) ≤ 4 * pC2 j b * sS / a ^ (j + 1) ∧
      (eST G (interAll S fs) (interAll S fs) : ℝ) ≤ pC3' j a b * ((d : ℝ) / n) * sS ^ 2
  have hp0 := pP0_pos (j := j) ha hb
  have hα : 0 < (F.pi j).prob A := lt_of_lt_of_le (by positivity) hev
  set D₀ : FDist (St V) := ((F.pi j).cond A).map fun fs => (interAll S fs, ∅)
  have hC : 1 ≤ prodC j a b c₄ C₀ := le_max_left _ _
  have hC1 : 2 * c₄ / a ^ (j + 1) ≤ prodC j a b c₄ C₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 4 * pC2 j b * c₄ / a ^ (j + 1) ≤ prodC j a b c₄ C₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : 4 * pC3' j a b * C₀ ^ 2 / a ^ (2 * j + 2) ≤ prodC j a b c₄ C₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK1 : 2 * c₄ / pP0 j a b ≤ prodK j a b c₄ C₀ := le_max_left _ _
  have hK2 : 2 * (b + 1) ^ j * c₄ ^ 2 / pP0 j a b ≤ prodK j a b c₄ C₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 4 * pC3' j a b * C₀ / a ^ (2 * j + 2) ≤ prodK j a b c₄ C₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ha1 : 0 < a ^ (j + 1) := by positivity
  have hnd : 0 < (n : ℝ) / d := by positivity
  have hκ : ((n : ℝ) / d) ^ 2 / n = 1 / ((d : ℝ) ^ 2 / n) := by field_simp
  have hκ0 : 0 ≤ δ / ((d : ℝ) ^ 2 / n) := by positivity
  have hm14 : 1 ≤ m ^ ((1 : ℝ) / 4) := Real.one_le_rpow hm1 (by norm_num)
  refine ⟨FDist.toDistr (D₀.map Prod.fst), ⟨fun T hT => ?_, fun x => ?_, fun x y hxy => ?_⟩,
    fun T hT => ?_⟩
  · -- (A1), (A2)
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨fs, hfs, rfl⟩ := FDist.map_supp hst
    obtain ⟨hlo, hhi, he⟩ := FDist.cond_supp hα hfs
    simp only
    have hT0 : 0 < (#(interAll S fs) : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hνT : nu G (interAll S fs) ≤ 4 * pC3' j a b * ((d : ℝ) / n) / a ^ (2 * j + 2) := by
      unfold nu
      rw [div_le_iff₀ (by positivity)]
      have h2 : (a ^ (j + 1) * sS / 2) ^ 2 ≤ (#(interAll S fs) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo 2
      have e : 4 * pC3' j a b * ((d : ℝ) / n) / a ^ (2 * j + 2) * (a ^ (j + 1) * sS / 2) ^ 2 =
          pC3' j a b * ((d : ℝ) / n) * sS ^ 2 := by
        rw [show a ^ (2 * j + 2) = (a ^ (j + 1)) ^ 2 by rw [← pow_mul]; ring_nf]
        field_simp; ring
      have hc : 0 ≤ 4 * pC3' j a b * ((d : ℝ) / n) / a ^ (2 * j + 2) := by
        unfold pC3'; have := pC3_nonneg (j := j) hb; positivity
      calc (eST G (interAll S fs) (interAll S fs) : ℝ) ≤ pC3' j a b * ((d : ℝ) / n) * sS ^ 2 := he
        _ = 4 * pC3' j a b * ((d : ℝ) / n) / a ^ (2 * j + 2) * (a ^ (j + 1) * sS / 2) ^ 2 := e.symm
        _ ≤ _ := by gcongr
    have hνdef : (eST G (interAll S fs) (interAll S fs) : ℝ) / (#(interAll S fs) : ℝ) ^ 2 =
        nu G (interAll S fs) := rfl
    have hC0 : 0 < prodC j a b c₄ C₀ := by linarith
    refine ⟨card_pos.1 (by exact_mod_cast hT0), ?_, ?_, ?_, ?_⟩
    · -- lower bound on the size
      refine le_trans ?_ hlo
      rw [div_mul_eq_mul_div, div_le_iff₀ hC0]
      calc δ * ((n : ℝ) / d) ^ 2 ≤ c₄ * sS := hP4
        _ = a ^ (j + 1) * sS / 2 * (2 * c₄ / a ^ (j + 1)) := by field_simp
        _ ≤ a ^ (j + 1) * sS / 2 * prodC j a b c₄ C₀ := by gcongr
    · -- upper bound on the size
      refine hhi.trans ?_
      calc 4 * pC2 j b * sS / a ^ (j + 1) ≤ 4 * pC2 j b * (c₄ * δ * ((n : ℝ) / d) ^ 2) /
            a ^ (j + 1) := by
            have := pC2_pos (j := j) hb
            gcongr
        _ = 4 * pC2 j b * c₄ / a ^ (j + 1) * δ * ((n : ℝ) / d) ^ 2 := by ring
        _ ≤ prodC j a b c₄ C₀ * δ * ((n : ℝ) / d) ^ 2 := by gcongr
    · -- `R² ν ≤ C`
      rw [hνdef]
      calc R ^ 2 * nu G (interAll S fs) ≤ R ^ 2 * (4 * pC3' j a b * ((d : ℝ) / n) /
            a ^ (2 * j + 2)) := by gcongr
        _ = 4 * pC3' j a b * (R ^ 2 * d / n) / a ^ (2 * j + 2) := by ring
        _ ≤ 4 * pC3' j a b * C₀ ^ 2 / a ^ (2 * j + 2) := by
            have : 0 ≤ pC3' j a b := by unfold pC3'; have := pC3_nonneg (j := j) hb; positivity
            gcongr
        _ ≤ prodC j a b c₄ C₀ := hC3
    · -- `R ν ≤ 1/log n`
      rw [hνdef]
      have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      rw [le_div_iff₀ hlog0]
      have hc0 : 0 ≤ pC3' j a b := by unfold pC3'; have := pC3_nonneg (j := j) hb; positivity
      have hRd' : R * ((d : ℝ) / n) ≤ C₀ / m := by rw [← mul_div_assoc]; exact hRd
      calc R * nu G (interAll S fs) * Real.log n ≤ R * (4 * pC3' j a b * ((d : ℝ) / n) /
            a ^ (2 * j + 2)) * Real.log n := by gcongr
        _ = 4 * pC3' j a b * (R * ((d : ℝ) / n)) / a ^ (2 * j + 2) * Real.log n := by ring
        _ ≤ 4 * pC3' j a b * (C₀ / m) / a ^ (2 * j + 2) * Real.log n := by gcongr
        _ = 4 * pC3' j a b * C₀ / a ^ (2 * j + 2) * Real.log n / m := by ring
        _ ≤ prodK j a b c₄ C₀ * Real.log n / m := by gcongr
        _ ≤ m / m := by gcongr
        _ = 1 := div_self hm0.ne'
  · -- (A3), vertices
    rw [toDistr_pr, FDist.prob_map, FDist.prob_map]
    refine (FDist.prob_cond_le _ _ _ (by positivity) hev).trans ?_
    rw [prob_mem_interAll]
    have hx : (if x ∈ S then incl F x ^ j else 0) ≤ (L * τ) ^ j := by
      split_ifs
      · exact pow_le_pow_left₀ (incl_nonneg F x) (hP1 x) j
      · positivity
    have h1 : (L * τ) ^ j ≤ c₄ * m ^ ((1 : ℝ) / 4) * (δ / ((d : ℝ) ^ 2 / n)) := by
      rw [mul_pow]
      have e1 : L ^ j ≤ #S * m ^ ((1 : ℝ) / 4) / n := by rw [le_div_iff₀ hnR]; linarith
      have hS4 : sS / n ≤ c₄ * δ * (((n : ℝ) / d) ^ 2 / n) := by
        rw [div_le_iff₀ hnR]
        calc sS ≤ c₄ * δ * ((n : ℝ) / d) ^ 2 := hP4'
          _ = c₄ * δ * (((n : ℝ) / d) ^ 2 / n) * n := by field_simp
      have e2 : L ^ j * τ ^ j = L ^ j * sS / #S := by rw [hsS]; field_simp
      calc L ^ j * τ ^ j = L ^ j * sS / #S := e2
        _ ≤ #S * m ^ ((1 : ℝ) / 4) / n * sS / #S := by gcongr
        _ = m ^ ((1 : ℝ) / 4) * (sS / n) := by field_simp
        _ ≤ m ^ ((1 : ℝ) / 4) * (c₄ * δ * (((n : ℝ) / d) ^ 2 / n)) := by gcongr
        _ = c₄ * m ^ ((1 : ℝ) / 4) * (δ / ((d : ℝ) ^ 2 / n)) := by rw [hκ]; ring
    have hm34 : m ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 4) ≤ m ^ (1 - 1 / 4 : ℝ) := by
      rw [← Real.rpow_add hm0]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    calc (if x ∈ S then incl F x ^ j else 0) / (pP0 j a b / 2) ≤
          (c₄ * m ^ ((1 : ℝ) / 4) * (δ / ((d : ℝ) ^ 2 / n))) / (pP0 j a b / 2) := by
          gcongr; exact hx.trans h1
      _ = 2 * c₄ / pP0 j a b * m ^ ((1 : ℝ) / 4) * (δ / ((d : ℝ) ^ 2 / n)) := by
          field_simp
      _ ≤ m ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 4) * (δ / ((d : ℝ) ^ 2 / n)) := by
          gcongr; exact hK1.trans hK
      _ ≤ m ^ (1 - 1 / 4 : ℝ) * (δ / ((d : ℝ) ^ 2 / n)) := by gcongr
  · -- (A3), edges
    rw [toDistr_pr, FDist.prob_map, FDist.prob_map]
    refine (FDist.prob_cond_le _ _ _ (by positivity) hev).trans ?_
    rw [prob_mem₂_interAll]
    have hxy' : x ≠ y := G.ne_of_adj hxy
    have hx : (if x ∈ S ∧ y ∈ S then incl2 F x y ^ j else 0) ≤ τ ^ (2 * j) * ((b + 1) ^ j * L ^ j) := by
      split_ifs
      · calc incl2 F x y ^ j ≤ (τ ^ 2 * (b + ξ x y)) ^ j :=
              pow_le_pow_left₀ (incl2_nonneg F x y) (hP2 x y hxy') j
          _ ≤ (τ ^ 2 * ((b + 1) * L)) ^ j := by
              gcongr
              · have := hξ0 x y; positivity
              · have := hξL x y; nlinarith
          _ = τ ^ (2 * j) * ((b + 1) ^ j * L ^ j) := by rw [mul_pow, mul_pow, ← pow_mul]
      · positivity
    have h1 : τ ^ (2 * j) * L ^ j ≤ c₄ ^ 2 * m ^ ((1 : ℝ) / 2) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by
      have e2 : τ ^ (2 * j) * L ^ j = sS ^ 2 / (#S : ℝ) ^ 2 * L ^ j := by
        rw [hsS]; field_simp; ring
      have hLL : L ^ j ≤ (L ^ j) ^ 2 := by
        have : 1 ≤ L ^ j := one_le_pow₀ hL
        nlinarith
      have e1 : (L ^ j) ^ 2 ≤ (#S : ℝ) ^ 2 * m ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hS4 : sS ^ 2 / (n : ℝ) ^ 2 ≤ c₄ ^ 2 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by
        have : sS / n ≤ c₄ * (δ / ((d : ℝ) ^ 2 / n)) := by
          rw [div_le_iff₀ hnR]
          calc sS ≤ c₄ * δ * ((n : ℝ) / d) ^ 2 := hP4'
            _ = c₄ * (δ / ((d : ℝ) ^ 2 / n)) * n := by field_simp
        calc sS ^ 2 / (n : ℝ) ^ 2 = (sS / n) ^ 2 := by ring
          _ ≤ (c₄ * (δ / ((d : ℝ) ^ 2 / n))) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = c₄ ^ 2 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
      calc τ ^ (2 * j) * L ^ j = sS ^ 2 / (#S : ℝ) ^ 2 * L ^ j := e2
        _ ≤ sS ^ 2 / (#S : ℝ) ^ 2 * ((#S : ℝ) ^ 2 * m ^ ((1 : ℝ) / 2) /
            (n : ℝ) ^ 2) := by gcongr; exact hLL.trans e1
        _ = m ^ ((1 : ℝ) / 2) * (sS ^ 2 / (n : ℝ) ^ 2) := by field_simp
        _ ≤ m ^ ((1 : ℝ) / 2) * (c₄ ^ 2 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2) := by gcongr
        _ = c₄ ^ 2 * m ^ ((1 : ℝ) / 2) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
    have hm34 : m ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 2) = m ^ (1 - 1 / 4 : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    have hκ2 : 0 ≤ (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := sq_nonneg _
    calc (if x ∈ S ∧ y ∈ S then incl2 F x y ^ j else 0) / (pP0 j a b / 2) ≤
          (τ ^ (2 * j) * ((b + 1) ^ j * L ^ j)) / (pP0 j a b / 2) := by gcongr
      _ = 2 * (b + 1) ^ j / pP0 j a b * (τ ^ (2 * j) * L ^ j) := by field_simp
      _ ≤ 2 * (b + 1) ^ j / pP0 j a b *
            (c₄ ^ 2 * m ^ ((1 : ℝ) / 2) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2) := by gcongr
      _ = 2 * (b + 1) ^ j * c₄ ^ 2 / pP0 j a b * m ^ ((1 : ℝ) / 2) *
            (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
      _ ≤ m ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 2) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by
          gcongr; exact hK2.trans hK
      _ = m ^ (1 - 1 / 4 : ℝ) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by rw [hm34]
  · -- the outcomes
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨fs, hfs, rfl⟩ := FDist.map_supp hst
    exact ⟨fs, FDist.cond_supp' hfs, rfl⟩

/-- **Lemma 7.4** with colour-refinement visibility. -/
theorem product_adm (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (S : Finset V) {j : ℕ} (hj : 1 ≤ j) (F : FDist (St V)) {τ L a b c₄ δ : ℝ}
    (hτ : 0 < τ) (hL : 1 ≤ L) (ha : 0 < a) (hb : 1 ≤ b) (hc₄ : 1 ≤ c₄) (hδ : 0 < δ)
    (hP1 : ∀ x, incl F x ≤ L * τ) (hP1' : a * #S ≤ #(S.filter fun x => a * τ ≤ incl F x))
    (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y) (hξL : ∀ x y, ξ x y ≤ L)
    (hξ1 : ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * L / m)
    (hξ2 : ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * L / m)
    (hP2 : ∀ x y, x ≠ y → incl2 F x y ≤ τ ^ 2 * (b + ξ x y))
    (hP3a : nu G S ≤ b * ((d : ℝ) / n)) (hP3b : (n : ℝ) * L ^ j ≤ #S * m ^ ((1 : ℝ) / 4))
    (hP3c : L ^ j ≤ #S * τ ^ j) (hP4 : δ * ((n : ℝ) / d) ^ 2 ≤ c₄ * (#S * τ ^ j))
    (hP4' : #S * τ ^ j ≤ c₄ * δ * ((n : ℝ) / d) ^ 2)
    (hK : prodK j a b c₄ C₀ ≤ m ^ ((1 : ℝ) / 4)) (hlog : prodK j a b c₄ C₀ * Real.log n ≤ m)
    (hn2 : 2 ≤ n) {S₀ : Finset V} {bF : ℕ} (hS₀ : Vis G S₀ S)
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ bF) :
    ∃ D : Distr V, AdmDistr G n d δ (prodC j a b c₄ C₀) (1 / 4) m R D ∧
      ∀ T, 0 < D.w T → ∃ S' : Finset V, #S' ≤ #S₀ + j * bF ∧ Vis G S' T := by
  obtain ⟨D, hD, hT⟩ := product_core h hP hn hd S hj F hτ hL ha hb hc₄ hδ hP1 hP1' ξ hξ0 hξL hξ1
    hξ2 hP2 hP3a hP3b hP3c hP4 hP4' hK hlog hn2
  refine ⟨D, hD, fun T hT' => ?_⟩
  obtain ⟨fs, hfs', rfl⟩ := hT T hT'
  refine ⟨S₀ ∪ univ.biUnion fun i => (fs i).2, ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    have : #(univ.biUnion fun i => (fs i).2) ≤ j * bF := by
      refine card_biUnion_le.trans ?_
      calc ∑ i, #(fs i).2 ≤ ∑ _i : Fin j, bF :=
            sum_le_sum fun i _ => (hFvis _ (FDist.pi_supp hfs' i)).2
        _ = j * bF := by simp
    omega
  · intro v w hvw
    simp only [mem_interAll]
    have h1 := hS₀.mono subset_union_left v w hvw
    have h2 : ∀ i, (v ∈ (fs i).1 ↔ w ∈ (fs i).1) := fun i =>
      ((hFvis _ (FDist.pi_supp hfs' i)).1.mono
        (subset_union_right.trans' (subset_biUnion_of_mem (fun i => (fs i).2) (mem_univ i))))
        v w hvw
    constructor
    · rintro ⟨hv, hv'⟩; exact ⟨h1.1 hv, fun i => (h2 i).1 (hv' i)⟩
    · rintro ⟨hw, hw'⟩; exact ⟨h1.2 hw, fun i => (h2 i).2 (hw' i)⟩

end WLUpper
