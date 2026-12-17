/-
# Delsarte cliques

Let `G` be a strongly regular graph with parameters `(n, k, λ, μ)`, `G ≠ ⊤`, `μ > 0`, and
nontrivial eigenvalues `θ ≥ 0` and `-m < 0`, so that `θ - m = λ - μ` and `k - μ = θ m`
(`params_of_srgEigS`).

* `quadForm_nonneg`: for every `f : V → ℝ`,
  `Q(f) = (k + m)(θ ∑ f² - fᵀ A f) + μ (∑ f)² ≥ 0`. This is the positive semidefiniteness of
  `(k + m)(θ I - A) + μ J`, a multiple of the projection onto the `-m`-eigenspace. We prove it
  from `A² = (k - μ) I + (λ - μ) A + μ J` and the Cauchy–Schwarz inequality only: with
  `g = θ f - A f`,
  `n (θ + m) Q(f) = (k + m) (n ∑ g² - (∑ g)²)`.
* `const_of_quadForm_eq_zero`: if `Q(f) = 0`, then `θ f - A f` is constant.
* `card_clique_le` (**Delsarte bound**): every clique `C` satisfies `m (|C| - 1) ≤ k`, since
  `Q(𝟙_C) = |C| (θ + 1) (k - m (|C| - 1))`.
* `card_filter_adj_of_delsarte`: if `m (|C| - 1) = k` (a *Delsarte clique*), every vertex
  outside `C` has exactly `μ / m` neighbours in `C` (Lemma 2.1 of Koolen–Lv–Markowsky–Park,
  cited there from Brouwer–Van Maldeghem, Lemma 8.6.6).
-/
import SRG.Basic

open Finset Matrix

namespace KLMP

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

variable (G) in
/-- The quadratic form `(k + m)(θ ∑ f² - fᵀ A f) + μ (∑ f)²`. -/
noncomputable def quadForm (k μ : ℕ) (θ m : ℝ) (f : V → ℝ) : ℝ :=
  ((k : ℝ) + m) * (θ * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) + μ * (∑ i, f i) ^ 2

omit [DecidableEq V] in
/-- `A` is symmetric: `(A f) ⬝ (A f) = f ⬝ (A (A f))`. -/
theorem adj_dot_adj (f : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix, dotProduct_comm]

/-- `A f ⬝ A f = (k - μ) f ⬝ f + (λ - μ) f ⬝ A f + μ (∑ f)²`, from
`A² = (k - μ) I + (λ - μ) A + μ J`. -/
theorem adj_dot_adj_eq (h : G.IsSRGWith n k ℓ μ) (f : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      ((k : ℝ) - μ) * (f ⬝ᵥ f) + ((ℓ : ℝ) - μ) * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) +
        μ * (∑ i, f i) ^ 2 := by
  rw [adj_dot_adj, h.adjMatrix_mulVec_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have : f ⬝ᵥ (fun _ => (μ : ℝ) * ∑ i, f i) = μ * (∑ i, f i) ^ 2 := by
    simp only [dotProduct, ← Finset.sum_mul, sq]
    ring
  rw [this]

/-- The key identity: `n (θ + m) Q(f) = (k + m) (n ∑ g² - (∑ g)²)` for `g = θ f - A f`. -/
theorem quadForm_identity (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ m : ℝ}
    (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (f : V → ℝ) :
    (n : ℝ) * (θ + m) * quadForm G k μ θ m f =
      ((k : ℝ) + m) * ((n : ℝ) * ((θ • f - G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (θ • f - G.adjMatrix ℝ *ᵥ f)) -
        (∑ i, (θ • f - G.adjMatrix ℝ *ᵥ f) i) ^ 2) := by
  -- the scalars `a = f ⬝ f`, `b = f ⬝ A f`, `A f ⬝ A f`, `S = ∑ f`
  have hc := adj_dot_adj_eq h f
  have hgg : (θ • f - G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (θ • f - G.adjMatrix ℝ *ᵥ f) =
      θ ^ 2 * (f ⬝ᵥ f) - 2 * θ * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) +
        (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (G.adjMatrix ℝ *ᵥ f) f]
    ring
  have hsg : ∑ i, (θ • f - G.adjMatrix ℝ *ᵥ f) i = (θ - k) * ∑ i, f i := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h.sum_adjMatrix_mulVec]
    ring
  have hn := h.card_mul_mu hG hμ hθm hk
  rw [hgg, hsg, hc, quadForm]
  linear_combination (-((k : ℝ) + m) * n * (f ⬝ᵥ f)) * hk +
    (((k : ℝ) + m) * n * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f))) * hθm + ((∑ i, f i) ^ 2 * (θ - k)) * hn

omit [DecidableEq V] in
/-- Cauchy–Schwarz: `(∑ g)² ≤ n ∑ g²`. -/
theorem sq_sum_le_card_mul (h : G.IsSRGWith n k ℓ μ) (g : V → ℝ) :
    (∑ i, g i) ^ 2 ≤ (n : ℝ) * (g ⬝ᵥ g) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [h.card] at this
  simpa [dotProduct, sq] using this

/-- **Positive semidefiniteness**: `Q(f) ≥ 0`. -/
theorem quadForm_nonneg (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ m : ℝ}
    (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m) (f : V → ℝ) :
    0 ≤ quadForm G k μ θ m f := by
  have hid := quadForm_identity h hG hμ hθm hk f
  have hcs := sq_sum_le_card_mul h (θ • f - G.adjMatrix ℝ *ᵥ f)
  have hn : (0 : ℝ) < n := by
    have := h.add_two_le_card hG
    exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < (n : ℝ) * (θ + m) := mul_pos hn (by linarith)
  have hk0 : 0 < (k : ℝ) + m := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have : 0 ≤ (n : ℝ) * (θ + m) * quadForm G k μ θ m f := by
    rw [hid]; exact mul_nonneg hk0.le (by linarith)
  by_contra hneg
  push Not at hneg
  linarith [mul_neg_of_pos_of_neg hpos hneg]

/-- **The equality case**: if `Q(f) = 0`, then `θ f - A f` is constant. -/
theorem const_of_quadForm_eq_zero (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    {θ m : ℝ} (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {f : V → ℝ} (hf : quadForm G k μ θ m f = 0) (i j : V) :
    (θ • f - G.adjMatrix ℝ *ᵥ f) i = (θ • f - G.adjMatrix ℝ *ᵥ f) j := by
  set g := θ • f - G.adjMatrix ℝ *ᵥ f
  have hid := quadForm_identity h hG hμ hθm hk f
  rw [hf, mul_zero] at hid
  have hk0 : 0 < (k : ℝ) + m := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have heq : (n : ℝ) * (g ⬝ᵥ g) - (∑ l, g l) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hid.symm with h0 | h0
    · linarith
    · exact h0
  have hn : (0 : ℝ) < n := by
    have := h.add_two_le_card hG
    exact_mod_cast (by omega : 0 < n)
  -- `∑ (n g_l - ∑ g)² = n (n ∑ g² - (∑ g)²) = 0`
  have hsum : ∑ l, ((n : ℝ) * g l - ∑ l', g l') ^ 2 = 0 := by
    have hc : (Fintype.card V : ℝ) = n := by exact_mod_cast h.card
    have : ∑ l, ((n : ℝ) * g l - ∑ l', g l') ^ 2 =
        (n : ℝ) * ((n : ℝ) * (g ⬝ᵥ g) - (∑ l, g l) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        card_univ, nsmul_eq_mul, hc, mul_pow, dotProduct, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [sq]
      ring
    rw [this, heq, mul_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).1 hsum
  have hi := hall i (mem_univ _)
  have hj := hall j (mem_univ _)
  have hi' : (n : ℝ) * g i = ∑ l', g l' := by nlinarith [sq_nonneg ((n : ℝ) * g i - ∑ l', g l')]
  have hj' : (n : ℝ) * g j = ∑ l', g l' := by nlinarith [sq_nonneg ((n : ℝ) * g j - ∑ l', g l')]
  exact mul_left_cancel₀ hn.ne' (hi'.trans hj'.symm)

/-! ### Cliques -/

/-- `A 𝟙_C` at `x` counts the neighbours of `x` in `C`. -/
theorem adjMatrix_mulVec_indicator (C : Finset V) (x : V) :
    (G.adjMatrix ℝ *ᵥ fun y => if y ∈ C then (1 : ℝ) else 0) x = #(C.filter (G.Adj x)) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_boole, Nat.cast_inj]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset, and_comm]

omit [Fintype V] in
/-- In a clique, every vertex has all other vertices as neighbours. -/
theorem card_filter_adj_of_mem {C : Finset V} (hC : G.IsClique (C : Set V)) {x : V}
    (hx : x ∈ C) : #(C.filter (G.Adj x)) = #C - 1 := by
  rw [← card_erase_of_mem hx]
  congr 1
  ext y
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hy, hxy⟩; exact ⟨(G.ne_of_adj hxy).symm, hy⟩
  · rintro ⟨hyx, hy⟩; exact ⟨hy, hC hx hy (Ne.symm hyx)⟩

/-- `Q(𝟙_C) = |C| (θ + 1) (k - m (|C| - 1))` for a clique `C`. -/
theorem quadForm_indicator {C : Finset V} (hC : G.IsClique (C : Set V)) {θ m : ℝ}
    (hk : (k : ℝ) - μ = θ * m) :
    quadForm G k μ θ m (fun y => if y ∈ C then (1 : ℝ) else 0) =
      #C * (θ + 1) * (k - m * (#C - 1)) := by
  have ha : ((fun y => if y ∈ C then (1 : ℝ) else 0) ⬝ᵥ fun y => if y ∈ C then (1 : ℝ) else 0) =
      #C := by
    simp [dotProduct]
  have hS : ∑ i, (if i ∈ C then (1 : ℝ) else 0) = #C := by simp
  have hb : ((fun y => if y ∈ C then (1 : ℝ) else 0) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ fun y => if y ∈ C then (1 : ℝ) else 0)) = #C * ((#C : ℝ) - 1) := by
    have hx : ∀ x ∈ C, ((#(C.filter (G.Adj x)) : ℕ) : ℝ) = (#C : ℝ) - 1 := by
      intro x hx
      rw [card_filter_adj_of_mem hC hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]
    simp only [dotProduct, adjMatrix_mulVec_indicator, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, univ_inter, Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
  rw [quadForm, ha, hb, hS]
  linear_combination (-(#C : ℝ) ^ 2) * hk

/-- **The Delsarte bound**: a clique has at most `1 + k/m` vertices. -/
theorem card_clique_le (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) {θ m : ℝ}
    (hθ : 0 ≤ θ) (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {C : Finset V} (hC : G.IsClique (C : Set V)) : m * (#C - 1) ≤ k := by
  have h0 := quadForm_nonneg h hG hμ hθ hm hθm hk fun y => if y ∈ C then (1 : ℝ) else 0
  rw [quadForm_indicator hC hk] at h0
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_sub, mul_neg, mul_one]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have hc : (0 : ℝ) < #C := by exact_mod_cast hne.card_pos
  by_contra hlt
  push Not at hlt
  linarith [mul_neg_of_pos_of_neg (mul_pos hc (by linarith : (0 : ℝ) < θ + 1))
    (by linarith : (k : ℝ) - m * (#C - 1) < 0)]

/-- **Delsarte cliques** (Lemma 2.1 of Koolen–Lv–Markowsky–Park): in a clique with
`m (|C| - 1) = k`, every vertex outside `C` has exactly `μ / m` neighbours in `C`. -/
theorem card_filter_adj_of_delsarte (h : G.IsSRGWith n k ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ)
    {θ m : ℝ} (hm : 0 < m) (hθm : θ - m = ℓ - μ) (hk : (k : ℝ) - μ = θ * m)
    {C : Finset V} (hC : G.IsClique (C : Set V)) (hD : m * (#C - 1) = k) (hne : C.Nonempty)
    {y : V} (hy : y ∉ C) : m * #(C.filter (G.Adj y)) = μ := by
  have hQ : quadForm G k μ θ m (fun y => if y ∈ C then (1 : ℝ) else 0) = 0 := by
    rw [quadForm_indicator hC hk, hD, sub_self, mul_zero]
  obtain ⟨x, hx⟩ := hne
  have hxy := const_of_quadForm_eq_zero h hG hμ hm hθm hk hQ x y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_indicator, hx, hy,
    ↓reduceIte, mul_one, mul_zero, zero_sub, card_filter_adj_of_mem hC hx] at hxy
  have : 1 ≤ #C := card_pos.2 ⟨x, hx⟩
  push_cast [this] at hxy
  -- `#(N(y) ∩ C) = |C| - 1 - θ`, and `m (|C| - 1 - θ) = k - m θ = μ`
  have e : (#(C.filter (G.Adj y)) : ℝ) = #C - 1 - θ := by linarith
  rw [e]
  linear_combination hD + hk

end KLMP
