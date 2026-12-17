/-
# Random sets and Lemma 8.3 (unions of random neighbourhoods)

* `exp_card_inter`, `exp_card_inter_sq`, `exp_eST_inter`: the size, its square and the number of
  internal edges of `S ∩ X` for a random set `X`, as sums of inclusion probabilities.
* `unionNbhd G ys = N(y₁) ∪ ⋯ ∪ N(y_h)` for independent uniformly random vertices `y_j`.
* **Lemma 8.3**: `union_prob_le` (`Pr(x ∈ D) ≤ hd/n`), `union_prob_pair_le`
  (`Pr(x, y ∈ D) ≤ 2(hd/n)²(1 + RA_{xy}/h)`), `union_conc` (with `h = ⌈2nt/(d|S|)⌉`,
  `Pr(|S ∩ D| ∉ [t, 4t]) ≤ 9/t + 41Rν(S)/h`) and `union_edges`
  (`𝔼 e(S ∩ D, S ∩ D) ≤ (81/8)(1 + R/h)ν(S)t²`).
-/
import SRGLogUpperBound.Sparse.Nbhd

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Random sets -/

section RandomSet

variable {Ω : Type*} [Fintype Ω] (D : FDist Ω) (X : Ω → Finset V)

omit [Fintype V] in
theorem card_inter_eq_sum (S T : Finset V) :
    (#(S ∩ T) : ℝ) = ∑ x ∈ S, if x ∈ T then 1 else 0 := by
  rw [← filter_mem_eq_inter, card_filter]
  push_cast
  rfl

omit [Fintype V] in
theorem exp_card_inter (S : Finset V) :
    D.exp (fun ω => (#(S ∩ X ω) : ℝ)) = ∑ x ∈ S, D.prob (fun ω => x ∈ X ω) := by
  simp_rw [card_inter_eq_sum, FDist.exp_sum, FDist.prob_eq_exp]

omit [Fintype V] in
theorem card_inter_sq_eq_sum (S T : Finset V) :
    (#(S ∩ T) : ℝ) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, if x ∈ T ∧ y ∈ T then 1 else 0 := by
  rw [card_inter_eq_sum, sq, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]

omit [Fintype V] in
theorem exp_card_inter_sq (S : Finset V) :
    D.exp (fun ω => (#(S ∩ X ω) : ℝ) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, D.prob (fun ω => x ∈ X ω ∧ y ∈ X ω) := by
  simp_rw [card_inter_sq_eq_sum, FDist.exp_sum, FDist.prob_eq_exp]

omit [Fintype V] in
theorem eST_inter_eq_sum (S T : Finset V) :
    (eST G (S ∩ T) (S ∩ T) : ℝ) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), if p.1 ∈ T ∧ p.2 ∈ T then 1 else 0 := by
  unfold eST
  have : ((S ∩ T) ×ˢ (S ∩ T)).filter (fun p => G.Adj p.1 p.2) =
      ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) := by
    ext p; simp only [mem_filter, mem_product, mem_inter]; tauto
  rw [this, card_filter]
  push_cast
  rfl

omit [Fintype V] in
theorem exp_eST_inter (S : Finset V) :
    D.exp (fun ω => (eST G (S ∩ X ω) (S ∩ X ω) : ℝ)) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), D.prob (fun ω => p.1 ∈ X ω ∧ p.2 ∈ X ω) := by
  simp_rw [eST_inter_eq_sum, FDist.exp_sum, FDist.prob_eq_exp]

omit [Fintype V] [DecidableEq V] in
/-- `e(S,S)` as a double sum. -/
theorem eST_eq_sum (S : Finset V) :
    (eST G S S : ℝ) = ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  unfold eST
  rw [card_filter, ← sum_product']
  push_cast
  rfl

end RandomSet

/-! ### Elementary inequalities -/

/-- Bonferroni: `(1 - p)ʰ ≤ 1 - hp + (hp)²/2`. -/
theorem one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    (1 - p) ^ h ≤ 1 - h * p + (h * p) ^ 2 / 2 := by
  have key : ∀ k : ℕ, (1 - p) ^ k ≤ 1 - k * p + k * (k - 1) * p ^ 2 / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : (1 - p) ^ k * (1 - p) ≤ (1 - k * p + k * (k - 1) * p ^ 2 / 2) * (1 - p) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      refine h1.trans ?_
      have hk : (0 : ℝ) ≤ k * (k - 1) := by
        rcases k with _ | k
        · simp
        · push_cast; nlinarith
      have h2 : 0 ≤ (k : ℝ) * (k - 1) * p ^ 3 / 2 := by positivity
      have e : (1 - k * p + k * (k - 1) * p ^ 2 / 2) * (1 - p) =
          1 - ((k + 1 : ℕ) : ℝ) * p + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * p ^ 2 / 2 -
            k * (k - 1) * p ^ 3 / 2 := by push_cast; ring
      rw [e]; linarith
  refine (key h).trans ?_
  have : (h : ℝ) * (h - 1) * p ^ 2 / 2 ≤ (h * p) ^ 2 / 2 := by
    have : (h : ℝ) * (h - 1) * p ^ 2 ≤ (h * p) ^ 2 := by
      have e : (h * p) ^ 2 - (h : ℝ) * (h - 1) * p ^ 2 = h * p ^ 2 := by ring
      have : (0 : ℝ) ≤ h * p ^ 2 := by positivity
      linarith
    linarith
  linarith

/-- `aʰ - bʰ ≤ h(a - b)` for `0 ≤ b ≤ a ≤ 1`. -/
theorem pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) (h : ℕ) :
    a ^ h - b ^ h ≤ h * (a - b) := by
  induction h with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    have h1 : 0 ≤ a ^ k - b ^ k := sub_nonneg.2 (pow_le_pow_left₀ hb hba k)
    have h2 : a * (a ^ k - b ^ k) ≤ a ^ k - b ^ k := mul_le_of_le_one_left h1 ha
    have h3 : b ^ k * (a - b) ≤ a - b :=
      mul_le_of_le_one_left (by linarith) (pow_le_one₀ hb (hba.trans ha))
    push_cast; linarith

/-! ### One random neighbourhood -/

section Uniform

variable [Nonempty V]

theorem prob_mem_nbhd (h : G.IsSRGWith n d ℓ μ) (x : V) :
    (FDist.uniform V).prob (fun z => x ∈ nbhd G z) = (d : ℝ) / n := by
  rw [FDist.prob_uniform, h.card]
  have : univ.filter (fun z => x ∈ nbhd G z) = nbhd G x := by
    ext z; simp [mem_nbhd, G.adj_comm]
  rw [this, card_nbhd h]

theorem prob_mem_nbhd₂ (h : G.IsSRGWith n d ℓ μ) (x y : V) :
    (FDist.uniform V).prob (fun z => x ∈ nbhd G z ∧ y ∈ nbhd G z) =
      (#(nbhd G x ∩ nbhd G y) : ℝ) / n := by
  rw [FDist.prob_uniform, h.card]
  have : univ.filter (fun z => x ∈ nbhd G z ∧ y ∈ nbhd G z) = nbhd G x ∩ nbhd G y := by
    ext z; simp [mem_nbhd, G.adj_comm]
  rw [this]

omit [Nonempty V] in
/-- The codegree bound `|N(x) ∩ N(y)| ≤ κ(1 + 2RA_{xy})` for `x ≠ y`. -/
theorem codeg_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) {x y : V}
    (hxy : x ≠ y) :
    (#(nbhd G x ∩ nbhd G y) : ℝ) ≤
      (d : ℝ) ^ 2 / n * (1 + 2 * R * (if G.Adj x y then 1 else 0)) := by
  by_cases hadj : G.Adj x y
  · rw [card_inter_of_adj h hadj, ite_eq_left hadj]
    have := hP.lam_le
    have h0 : 0 ≤ (d : ℝ) ^ 2 / n := by positivity
    nlinarith
  · rw [card_inter_of_not_adj h hxy hadj, ite_eq_right hadj]
    simpa using hP.mu_hi

end Uniform

/-! ### Unions of random neighbourhoods -/

variable (G) in
/-- `N(y₁) ∪ ⋯ ∪ N(y_h)`. -/
def unionNbhd {k : ℕ} (ys : Fin k → V) : Finset V := univ.biUnion fun j => nbhd G (ys j)

theorem mem_unionNbhd {k : ℕ} {ys : Fin k → V} {x : V} :
    x ∈ unionNbhd G ys ↔ ∃ j, x ∈ nbhd G (ys j) := by
  simp [unionNbhd]

section Union

variable [Nonempty V]

/-- `Pr(x ∉ D) = (1 - d/n)ʰ`. -/
theorem union_prob_not_mem (h : G.IsSRGWith n d ℓ μ) (k : ℕ) (x : V) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∉ unionNbhd G ys) = (1 - (d : ℝ) / n) ^ k := by
  rw [FDist.prob_pi_forall _ k (fun _ z => x ∉ nbhd G z) _ (fun ys => by simp [mem_unionNbhd])]
  simp only [FDist.prob_not, prob_mem_nbhd h, prod_const, card_univ, Fintype.card_fin]

/-- `Pr(x, y ∉ D) = (1 - 2d/n + |N(x) ∩ N(y)|/n)ʰ`. -/
theorem union_prob_not_mem₂ (h : G.IsSRGWith n d ℓ μ) (k : ℕ) (x y : V) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∉ unionNbhd G ys ∧ y ∉ unionNbhd G ys) =
      (1 - 2 * ((d : ℝ) / n) + (#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ k := by
  rw [FDist.prob_pi_forall _ k (fun _ z => x ∉ nbhd G z ∧ y ∉ nbhd G z) _
    (fun ys => by simp [mem_unionNbhd, forall_and])]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  have h1 : (FDist.uniform V).prob (fun z => x ∉ nbhd G z ∧ y ∉ nbhd G z) =
      1 - (FDist.uniform V).prob (fun z => x ∈ nbhd G z ∨ y ∈ nbhd G z) := by
    rw [← FDist.prob_not]
    exact FDist.prob_congr _ fun z => by tauto
  rw [h1, FDist.prob_or, prob_mem_nbhd h, prob_mem_nbhd h, prob_mem_nbhd₂ h]
  ring

/-- **Lemma 8.3**: `Pr(x ∈ D) ≤ hd/n`. -/
theorem union_prob_le (h : G.IsSRGWith n d ℓ μ) (hdn : d ≤ n) (k : ℕ) (x : V) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∈ unionNbhd G ys) ≤ k * ((d : ℝ) / n) := by
  have h1 := union_prob_not_mem h k x
  rw [FDist.prob_not] at h1
  have hp : (d : ℝ) / n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hdn
  have h2 := one_add_mul_le_pow (a := -((d : ℝ) / n)) (by
    have : (0 : ℝ) ≤ d / n := by positivity
    linarith) k
  simp only [mul_neg, ← sub_eq_add_neg] at h2
  linarith

/-- **Lemma 8.3**: `Pr(x, y ∈ D) ≤ h|N(x) ∩ N(y)|/n + h²(d/n)²`. -/
theorem union_prob_pair_le' (h : G.IsSRGWith n d ℓ μ) (k : ℕ) (x y : V) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) ≤
      k * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) + (k : ℝ) ^ 2 * ((d : ℝ) / n) ^ 2 := by
  classical
  set D := (FDist.uniform V).pi k
  have hsub : D.prob (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) ≤
      D.prob (fun ys => ∃ p ∈ (univ : Finset (Fin k × Fin k)),
        x ∈ nbhd G (ys p.1) ∧ y ∈ nbhd G (ys p.2)) :=
    D.prob_mono fun ys _ hxy => by
      obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := And.intro (mem_unionNbhd.1 hxy.1) (mem_unionNbhd.1 hxy.2)
      exact ⟨(j, j'), mem_univ _, hj, hj'⟩
  refine hsub.trans ((D.prob_exists_le _ _).trans ?_)
  have hterm : ∀ p : Fin k × Fin k, D.prob (fun ys => x ∈ nbhd G (ys p.1) ∧ y ∈ nbhd G (ys p.2)) ≤
      (if p.1 = p.2 then (#(nbhd G x ∩ nbhd G y) : ℝ) / n else 0) + ((d : ℝ) / n) ^ 2 := by
    intro p
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp]
      have : D.prob (fun ys => x ∈ nbhd G (ys p.1) ∧ y ∈ nbhd G (ys p.2)) =
          (#(nbhd G x ∩ nbhd G y) : ℝ) / n := by
        rw [← prob_mem_nbhd₂ h x y, FDist.prob_eq_exp, FDist.prob_eq_exp, hp]
        exact FDist.exp_pi_apply _ k p.2 (fun z => if x ∈ nbhd G z ∧ y ∈ nbhd G z then 1 else 0)
      rw [this]
      have : (0 : ℝ) ≤ ((d : ℝ) / n) ^ 2 := sq_nonneg _
      linarith
    · rw [ite_eq_right hp, zero_add]
      have : D.prob (fun ys => x ∈ nbhd G (ys p.1) ∧ y ∈ nbhd G (ys p.2)) =
          ((d : ℝ) / n) ^ 2 := by
        have e : D.prob (fun ys => x ∈ nbhd G (ys p.1) ∧ y ∈ nbhd G (ys p.2)) =
            (FDist.uniform V).prob (fun z => x ∈ nbhd G z) *
              (FDist.uniform V).prob (fun z => y ∈ nbhd G z) := by
          rw [FDist.prob_eq_exp, FDist.prob_eq_exp, FDist.prob_eq_exp,
            ← FDist.exp_pi_apply₂ _ k hp]
          exact D.exp_congr fun ys _ => by
            by_cases h1 : x ∈ nbhd G (ys p.1) <;> by_cases h2 : y ∈ nbhd G (ys p.2) <;>
              simp [h1, h2]
        rw [e, prob_mem_nbhd h, prob_mem_nbhd h, sq]
      rw [this]
  refine (sum_le_sum fun p _ => hterm p).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    ← sum_filter]
  have : (univ.filter fun p : Fin k × Fin k => p.1 = p.2) = univ.image fun j => (j, j) := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hp; exact ⟨p.1, Prod.ext rfl hp⟩
    · rintro ⟨j, rfl⟩; rfl
  rw [this, sum_const, card_image_of_injective _ (fun a b hab => by simpa using hab), card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; ring

/-- **Lemma 8.3**: `Pr(x, y ∈ D) ≤ 2(hd/n)²(1 + RA_{xy}/h)` for `x ≠ y`. -/
theorem union_prob_pair_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    {k : ℕ} (hk : 1 ≤ k) {x y : V} (hxy : x ≠ y) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) ≤
      2 * (k * ((d : ℝ) / n)) ^ 2 * (1 + R * (if G.Adj x y then 1 else 0) / k) := by
  refine (union_prob_pair_le' h k x y).trans ?_
  have hc := codeg_le h hP hxy
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = if G.Adj x y then 1 else 0 := ⟨_, rfl⟩
  rw [← hA] at hc ⊢
  have hA0 : 0 ≤ A := by rw [hA]; split_ifs <;> norm_num
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (k : ℝ) * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ≤
      k * ((d : ℝ) ^ 2 / n * (1 + 2 * R * A) / n) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hnR.le) (by positivity)
  have e : (k : ℝ) * ((d : ℝ) ^ 2 / n * (1 + 2 * R * A) / n) =
      (k * ((d : ℝ) / n)) ^ 2 * ((1 + 2 * R * A) / k) := by
    field_simp
  rw [e] at h1
  have e2 : 2 * (k * ((d : ℝ) / n)) ^ 2 * (1 + R * A / k) =
      (k * ((d : ℝ) / n)) ^ 2 * ((2 + 2 * R * A / k)) := by ring
  rw [e2]
  have h2 : (1 + 2 * R * A) / k ≤ 1 + 2 * R * A / k := by
    rw [add_div]
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hkR
    linarith
  have h3 : (k : ℝ) ^ 2 * ((d : ℝ) / n) ^ 2 = (k * ((d : ℝ) / n)) ^ 2 := by ring
  have h4 : 0 ≤ (k * ((d : ℝ) / n)) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

/-- The covariance of `x ∈ D` and `y ∈ D`: at most `0` for non-edges and `hλ/n` for edges. -/
theorem union_cov_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hdn : d ≤ n) (k : ℕ) {x y : V} (hxy : x ≠ y) :
    ((FDist.uniform V).pi k).prob (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) -
      ((FDist.uniform V).pi k).prob (fun ys => x ∈ unionNbhd G ys) *
        ((FDist.uniform V).pi k).prob (fun ys => y ∈ unionNbhd G ys) ≤
      (if G.Adj x y then k * ((ℓ : ℝ) / n) else 0) := by
  set D := (FDist.uniform V).pi k
  rw [D.cov_compl, union_prob_not_mem₂ h, union_prob_not_mem h, union_prob_not_mem h, ← mul_pow]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (#(nbhd G x ∩ nbhd G y) : ℝ) / n := ⟨_, rfl⟩
  rw [← hp, ← hc]
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hnR]; exact_mod_cast hdn
  -- `a = Pr_z(x, y ∉ N(z)) ∈ [0, 1]`
  have ha0 : 0 ≤ 1 - 2 * p + c := by
    have := union_prob_not_mem₂ (G := G) h 1 x y
    rw [pow_one, ← hp, ← hc] at this
    rw [← this]; exact FDist.prob_nonneg _ _
  have hc1 : c ≤ p := by
    rw [hc, hp]
    refine div_le_div_of_nonneg_right ?_ hnR.le
    have : #(nbhd G x ∩ nbhd G y) ≤ d := (card_le_card inter_subset_left).trans (card_nbhd h x).le
    exact_mod_cast this
  have ha1 : 1 - 2 * p + c ≤ 1 := by linarith
  have hb0 : 0 ≤ (1 - p) * (1 - p) := by nlinarith
  by_cases hab : 1 - 2 * p + c ≤ (1 - p) * (1 - p)
  · have : (1 - 2 * p + c) ^ k ≤ ((1 - p) * (1 - p)) ^ k := pow_le_pow_left₀ ha0 hab k
    have h0 : (0 : ℝ) ≤ if G.Adj x y then k * ((ℓ : ℝ) / n) else 0 := by
      split_ifs <;> positivity
    linarith
  · push Not at hab
    have h1 := pow_sub_pow_le hb0 hab.le ha1 k
    by_cases hadj : G.Adj x y
    · rw [ite_eq_left hadj]
      refine h1.trans ?_
      have : c ≤ (ℓ : ℝ) / n := by rw [hc, card_inter_of_adj h hadj]
      have : 1 - 2 * p + c - (1 - p) * (1 - p) ≤ (ℓ : ℝ) / n := by nlinarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    · exfalso
      have : c ≤ p * p := by
        rw [hc, hp, card_inter_of_not_adj h hxy hadj]
        have e : (d : ℝ) / n * (d / n) = ((d : ℝ) ^ 2 / n) / n := by ring
        rw [e]
        exact div_le_div_of_nonneg_right hP.mu_hi hnR.le
      nlinarith

/-- `Var|S ∩ D| ≤ 𝔼|S ∩ D| + (hλ/n) e(S,S)`. -/
theorem union_var_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hdn : d ≤ n) (k : ℕ) (S : Finset V) :
    ((FDist.uniform V).pi k).exp (fun ys => ((#(S ∩ unionNbhd G ys) : ℝ) -
        ((FDist.uniform V).pi k).exp (fun ys => (#(S ∩ unionNbhd G ys) : ℝ))) ^ 2) ≤
      ((FDist.uniform V).pi k).exp (fun ys => (#(S ∩ unionNbhd G ys) : ℝ)) +
        k * ((ℓ : ℝ) / n) * eST G S S := by
  set D := (FDist.uniform V).pi k
  rw [FDist.var_le, exp_card_inter_sq, exp_card_inter, sq, sum_mul_sum]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  -- each term is a covariance
  have hterm : ∀ x ∈ S, ∀ y ∈ S,
      D.prob (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) -
        D.prob (fun ys => x ∈ unionNbhd G ys) * D.prob (fun ys => y ∈ unionNbhd G ys) ≤
      (if x = y then D.prob (fun ys => x ∈ unionNbhd G ys) else 0) +
        (if G.Adj x y then k * ((ℓ : ℝ) / n) else 0) := by
    intro x _ y _
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_right (G.irrefl), add_zero]
      have : D.prob (fun ys => x ∈ unionNbhd G ys ∧ x ∈ unionNbhd G ys) =
          D.prob (fun ys => x ∈ unionNbhd G ys) := D.prob_congr fun _ => and_self_iff
      rw [this]
      have := D.prob_nonneg (fun ys => x ∈ unionNbhd G ys)
      nlinarith
    · rw [ite_eq_right hxy, zero_add]
      exact union_cov_le h hP hn hdn k hxy
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => hterm x hx y hy).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  rw [eST_eq_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx]
  · refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp

/-- **Lemma 8.3**, concentration. If `t ≥ 1`, `(d/n)|S| ≤ t/4`, `|S| ≥ 8t` and
`h = ⌈2nt/(d|S|)⌉`, then `Pr(|S ∩ D| ∉ [t, 4t]) ≤ 9/t + 41Rν(S)/h`. -/
theorem union_conc (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) {t : ℝ} (ht : 1 ≤ t) (S : Finset V)
    (hS1 : (d : ℝ) / n * #S ≤ t / 4) (hS2 : 8 * t ≤ #S) {k : ℕ}
    (hk : k = ⌈2 * n * t / (d * #S)⌉₊) :
    ((FDist.uniform V).pi k).prob (fun ys => ¬ (t ≤ #(S ∩ unionNbhd G ys) ∧
      (#(S ∩ unionNbhd G ys) : ℝ) ≤ 4 * t)) ≤ 9 / t + 41 * R * nu G S / k := by
  set D := (FDist.uniform V).pi k
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hS0 : (0 : ℝ) < #S := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / n := ⟨_, rfl⟩
  rw [← hp] at hS1
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hnR]; exact_mod_cast hdn
  -- `2t ≤ hp|S| ≤ 9t/4`
  have hk1 : 2 * t ≤ k * p * #S := by
    have : 2 * n * t / (d * #S) ≤ k := hk ▸ Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at this
    have e : k * p * #S = k * (d * #S) / n := by rw [hp]; ring
    rw [e, le_div_iff₀ hnR]; linarith
  have hk2 : k * p * #S ≤ 9 * t / 4 := by
    have : (k : ℝ) < 2 * n * t / (d * #S) + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
    have e : k * p * #S = k * (d * #S) / n := by rw [hp]; ring
    rw [e, div_le_iff₀ hnR]
    have h2 : (k : ℝ) * (d * #S) < (2 * n * t / (d * #S) + 1) * (d * #S) :=
      mul_lt_mul_of_pos_right this (by positivity)
    have e2 : (2 * n * t / (d * #S) + 1) * (d * #S) = 2 * n * t + d * #S := by field_simp
    rw [e2] at h2
    have h3 : (d : ℝ) * #S ≤ t / 4 * n := by
      have := hS1; rw [hp, div_mul_eq_mul_div, div_le_iff₀ hnR] at this; linarith
    linarith
  have hk0 : (1 : ℝ) ≤ k := by
    have : 0 < k := hk ▸ Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  have hkp : k * p ≤ 9 / 32 := by
    have : k * p * #S ≤ 9 / 32 * #S := by linarith
    exact le_of_mul_le_mul_right this hS0
  -- the mean
  obtain ⟨M, hM⟩ : ∃ M, M = D.exp (fun ys => (#(S ∩ unionNbhd G ys) : ℝ)) := ⟨_, rfl⟩
  have hmean : M = ∑ x ∈ S, (1 - (1 - p) ^ k) := by
    rw [hM, exp_card_inter]
    refine sum_congr rfl fun x _ => ?_
    have := union_prob_not_mem (G := G) h k x
    rw [FDist.prob_not, ← hp] at this
    linarith
  have hM1 : 3 * t / 2 ≤ M := by
    rw [hmean, sum_const, nsmul_eq_mul]
    have h1 := one_sub_pow_le hp0.le hp1 k
    have h2 : (#S : ℝ) * (k * p - (k * p) ^ 2 / 2) ≤ #S * (1 - (1 - p) ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith) hS0.le
    have h3 : (#S : ℝ) * (k * p - (k * p) ^ 2 / 2) = k * p * #S * (1 - k * p / 2) := by ring
    have h4 : 2 * t * (55 / 64) ≤ k * p * #S * (1 - k * p / 2) :=
      mul_le_mul hk1 (by linarith) (by norm_num) (by positivity)
    linarith
  have hM2 : M ≤ 9 * t / 4 := by
    rw [hmean, sum_const, nsmul_eq_mul]
    have h1 := one_add_mul_le_pow (a := -p) (by linarith) k
    simp only [mul_neg, ← sub_eq_add_neg] at h1
    have : (#S : ℝ) * (1 - (1 - p) ^ k) ≤ #S * (k * p) :=
      mul_le_mul_of_nonneg_left (by linarith) hS0.le
    linarith
  -- the variance
  have hvar := union_var_le h hP hn hdn k S
  rw [← hM] at hvar
  have hℓ : (k : ℝ) * ((ℓ : ℝ) / n) * eST G S S ≤ (81 / 8) * R * nu G S * t ^ 2 / k := by
    have h1 : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
    have he : (eST G S S : ℝ) = nu G S * #S ^ 2 := by
      unfold nu; field_simp
    have hnu : 0 ≤ nu G S := by unfold nu; positivity
    have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
    rw [he]
    have e1 : (k : ℝ) * (2 * R * ((d : ℝ) ^ 2 / n) / n) * (nu G S * #S ^ 2) =
        2 * R * nu G S * (k * p * #S) ^ 2 / k := by
      rw [hp]; field_simp
    have h2 : (k : ℝ) * ((ℓ : ℝ) / n) * (nu G S * #S ^ 2) ≤
        (k : ℝ) * (2 * R * ((d : ℝ) ^ 2 / n) / n) * (nu G S * #S ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hnR.le) (by positivity)
    rw [e1] at h2
    refine h2.trans ?_
    have h3 : (k * p * #S) ^ 2 ≤ (9 * t / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hk2 2
    rw [div_le_div_iff_of_pos_right (by linarith)]
    have h4 : 0 ≤ 2 * R * nu G S := by positivity
    calc 2 * R * nu G S * (k * p * #S) ^ 2 ≤ 2 * R * nu G S * (9 * t / 4) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = 81 / 8 * R * nu G S * t ^ 2 := by ring
  -- Chebyshev
  have hcheb := D.chebyshev (fun ys => (#(S ∩ unionNbhd G ys) : ℝ)) (c := t / 2) (by linarith)
  rw [← hM] at hcheb
  refine (D.prob_mono fun ys _ hys => ?_).trans (hcheb.trans ?_)
  · rw [not_and_or] at hys
    rcases hys with h1 | h1
    · push Not at h1
      rw [abs_sub_comm, le_abs]; left; linarith
    · push Not at h1
      rw [le_abs]; left; linarith
  · rw [div_le_iff₀ (by positivity)]
    have e : (9 / t + 41 * R * nu G S / k) * (t / 2) ^ 2 = 9 * t / 4 + 41 / 4 * R * nu G S * t ^ 2 / k := by
      field_simp; ring
    rw [e]
    have hnu : 0 ≤ R * nu G S * t ^ 2 / k := by
      have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
      unfold nu; positivity
    have e2 : (81 / 8) * R * nu G S * t ^ 2 / k = 81 / 8 * (R * nu G S * t ^ 2 / k) := by ring
    have e3 : 41 / 4 * R * nu G S * t ^ 2 / k = 41 / 4 * (R * nu G S * t ^ 2 / k) := by ring
    rw [e2] at hℓ
    rw [e3]
    linarith

/-- **Lemma 8.3**, edges: `𝔼 e(S ∩ D, S ∩ D) ≤ (81/8)(1 + R/h) ν(S) t²` when `h(d/n)|S| ≤ 9t/4`. -/
theorem union_edges (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) {k : ℕ}
    (hk : 1 ≤ k) {t : ℝ} (S : Finset V) (hkS : k * ((d : ℝ) / n) * #S ≤ 9 * t / 4) :
    ((FDist.uniform V).pi k).exp (fun ys => (eST G (S ∩ unionNbhd G ys) (S ∩ unionNbhd G ys) : ℝ))
      ≤ (81 / 8) * (1 + R / k) * nu G S * t ^ 2 := by
  rw [exp_eST_inter]
  have hterm : ∀ q ∈ (S ×ˢ S).filter (fun q => G.Adj q.1 q.2),
      ((FDist.uniform V).pi k).prob (fun ys => q.1 ∈ unionNbhd G ys ∧ q.2 ∈ unionNbhd G ys) ≤
        2 * (k * ((d : ℝ) / n)) ^ 2 * (1 + R / k) := by
    intro q hq
    have hadj := (mem_filter.1 hq).2
    have := union_prob_pair_le h hP hk (G.ne_of_adj hadj)
    rwa [ite_eq_left hadj, mul_one] at this
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have he : (#((S ×ˢ S).filter (fun q => G.Adj q.1 q.2)) : ℝ) = nu G S * #S ^ 2 := by
    rcases (#S).eq_zero_or_pos with h0 | h0
    · rw [card_eq_zero.1 h0]; simp [nu]
    · unfold nu eST; field_simp
  rw [he]
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnu : 0 ≤ nu G S := by unfold nu; positivity
  have h1 : (k * ((d : ℝ) / n) * #S) ^ 2 ≤ (9 * t / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hkS 2
  have e : nu G S * #S ^ 2 * (2 * (k * ((d : ℝ) / n)) ^ 2 * (1 + R / k)) =
      2 * (1 + R / k) * nu G S * (k * ((d : ℝ) / n) * #S) ^ 2 := by ring
  rw [e]
  have h2 : 0 ≤ 2 * (1 + R / k) * nu G S := by positivity
  calc 2 * (1 + R / k) * nu G S * (k * ((d : ℝ) / n) * #S) ^ 2 ≤
        2 * (1 + R / k) * nu G S * (9 * t / 4) ^ 2 := mul_le_mul_of_nonneg_left h1 h2
    _ = (81 / 8) * (1 + R / k) * nu G S * t ^ 2 := by ring

end Union

end WLUpper
