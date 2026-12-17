/-
# Deterministic tools of Section 8

`(m, R)` is a sparse pair with constant `C₀` and `κ = d²/n`.

* `SparsePair.facts` — the consequences of (S1′)–(S4′) listed after Lemma 6.1:
  `Rd/n ≤ C₀/m`, `R²d/n ≤ C₀²`, `d/n ≤ C₀/m`, `n ≤ 2d²`, `(d/n)m² ≥ 1/C₀²`, `λ/d ≤ 2C₀`.
* `threewalk` — `(6.1)`: `(A³)_{xy} = e(N(x), N(y)) ≤ (3 + 4C₀²) dκ` for `x ≠ y`;
  `eST_nbhd_self`: `(A³)_{xx} = dλ`.
* **Lemma 8.1** (`nbhd_mean`, `nbhd_var`, `nbhd_fixed`): neighbourhoods of fixed sets.
* `Pop` — the walk operator `P = A/d` on functions; `Pop_iterate_le` — `(Pᵏ g)(x) ≤ (1/n + m⁻ᵏ) ∑ g`
  for `g ≥ 0`, from (S1′). With `k = 12` this is the smoothing step `(8.3)`.
* `Q2`, `smooth_core` — the deterministic core of **Lemma 8.4**: for a nonnegative matrix `B` with
  row and column sums at most `nW` and entries at most `nE`, `(P²BP²)(x,y) ≤ 2E + (3+12C₀+4C₀²)W`.
-/
import SRGLogUpperBound.Sparse.Prob
import SRGLogUpperBound.Sparse.Lemma72

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Consequences of (S1′)–(S4′) -/

omit [DecidableEq V] in
/-- The consequences of a sparse pair used throughout Sections 8–12. -/
theorem SparsePair.facts (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d) :
    1 ≤ m ∧ 1 ≤ C₀ ∧ R * d / n ≤ C₀ / m ∧ R ^ 2 * d / n ≤ C₀ ^ 2 ∧ (d : ℝ) / n ≤ C₀ / m ∧
      (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 ∧ 1 / C₀ ^ 2 ≤ (d : ℝ) / n * m ^ 2 ∧
      (ℓ : ℝ) / d ≤ 2 * C₀ ∧ (μ : ℝ) * n ≤ (d : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm1 : 1 ≤ m := (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)).trans hP.m_ge
  have hR1 := hP.R_ge
  have hx0 : 0 < (d : ℝ) / n * m * R := by positivity
  have hC₀0 : 0 < C₀ := hx0.trans_le hP.s3_hi
  have hC₀ : 1 ≤ C₀ := by
    have h := hP.s3_lo.trans hP.s3_hi
    rw [div_le_iff₀ hC₀0] at h
    nlinarith
  have hRd : R * d / n ≤ C₀ / m := by
    rw [le_div_iff₀ (by linarith)]
    have := hP.s3_hi
    calc R * d / n * m = (d : ℝ) / n * m * R := by ring
      _ ≤ C₀ := this
  have hR2 : R ^ 2 * d / n ≤ C₀ ^ 2 := by
    have h1 : R ^ 2 * d / n = R * (R * d / n) := by ring
    rw [h1]
    calc R * (R * d / n) ≤ (C₀ * m) * (C₀ / m) :=
          mul_le_mul hP.R_le hRd (by positivity) (by positivity)
      _ = C₀ ^ 2 := by field_simp
  have hdn : (d : ℝ) / n ≤ C₀ / m := by
    refine le_trans ?_ hRd
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) hR1
  have hn2 : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    have := hP.kappa_lo
    rw [le_div_iff₀ hnR] at this
    linarith
  have hm2 : 1 / C₀ ^ 2 ≤ (d : ℝ) / n * m ^ 2 := by
    have h1 : (d : ℝ) / n * m * R ≤ (d : ℝ) / n * m * (C₀ * m) :=
      mul_le_mul_of_nonneg_left hP.R_le (by positivity)
    have h2 : 1 / C₀ ≤ (d : ℝ) / n * m ^ 2 * C₀ := by
      calc 1 / C₀ ≤ (d : ℝ) / n * m * R := hP.s3_lo
        _ ≤ (d : ℝ) / n * m * (C₀ * m) := h1
        _ = (d : ℝ) / n * m ^ 2 * C₀ := by ring
    rw [div_le_iff₀ hC₀0] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hℓd : (ℓ : ℝ) / d ≤ 2 * C₀ := by
    rw [div_le_iff₀ hdR]
    have h1 := hP.lam_le
    have h2 : 2 * R * ((d : ℝ) ^ 2 / n) = 2 * (R * d / n) * d := by ring
    rw [h2] at h1
    have h3 : R * d / n ≤ C₀ := hRd.trans (div_le_self (by linarith) hm1)
    nlinarith
  have hμ : (μ : ℝ) * n ≤ (d : ℝ) ^ 2 := by
    have := hP.mu_hi
    rwa [le_div_iff₀ hnR] at this
  exact ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμ⟩

/-! ### Walks of length three -/

theorem eST_nbhd_eq (x y : V) :
    eST G (nbhd G x) (nbhd G y) = ∑ a ∈ nbhd G x, #(nbhd G a ∩ nbhd G y) := by
  unfold eST
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter]
  congr 1
  ext b; simp [and_comm]

/-- `(A³)_{xx} = dλ`. -/
theorem eST_nbhd_self (h : G.IsSRGWith n d ℓ μ) (x : V) :
    eST G (nbhd G x) (nbhd G x) = d * ℓ := by
  rw [eST_nbhd_eq, sum_congr rfl fun a ha => card_inter_of_adj h ((mem_nbhd G).1 ha).symm,
    sum_const, card_nbhd h, smul_eq_mul]

/-- **`(6.1)`**: `(A³)_{xy} ≤ (3 + 4C₀²) dκ` for `x ≠ y`. -/
theorem threewalk (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {x y : V} (hxy : x ≠ y) :
    (eST G (nbhd G x) (nbhd G y) : ℝ) ≤ (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 := eST_nbhd_le h hxy
  have h1 : (eST G (nbhd G x) (nbhd G y) : ℝ) ≤ d + ℓ * max (ℓ : ℝ) μ + d * μ := by
    have : ((max ℓ μ : ℕ) : ℝ) = max (ℓ : ℝ) μ := Nat.cast_max _ _
    rw [← this]; exact_mod_cast h0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hκ]
  have hκ2 : 1 / 2 ≤ κ := hκ ▸ hP.kappa_lo
  have hμκ : (μ : ℝ) ≤ κ := hκ ▸ hP.mu_hi
  have hℓκ : (ℓ : ℝ) ≤ 2 * R * κ := hκ ▸ hP.lam_le
  have hR1 := hP.R_ge
  have hmax : max (ℓ : ℝ) μ ≤ 2 * R * κ := max_le hℓκ (by nlinarith)
  have hRκ : R ^ 2 * κ ≤ C₀ ^ 2 * d := by
    have : R ^ 2 * κ = R ^ 2 * d / n * d := by rw [hκ]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hR2 hdR.le
  have h2 : (ℓ : ℝ) * max (ℓ : ℝ) μ ≤ 4 * C₀ ^ 2 * d * κ := by
    calc (ℓ : ℝ) * max (ℓ : ℝ) μ ≤ (2 * R * κ) * (2 * R * κ) :=
          mul_le_mul hℓκ hmax (le_max_left _ _ |>.trans' (Nat.cast_nonneg _)) (by positivity)
      _ = 4 * (R ^ 2 * κ) * κ := by ring
      _ ≤ 4 * (C₀ ^ 2 * d) * κ := by gcongr
      _ = 4 * C₀ ^ 2 * d * κ := by ring
  have h3 : (d : ℝ) * μ ≤ d * κ := mul_le_mul_of_nonneg_left hμκ hdR.le
  have h4 : (d : ℝ) ≤ 2 * d * κ := by nlinarith
  nlinarith

/-! ### Lemma 8.1: neighbourhoods of fixed sets -/

/-- `∑_z |N(z) ∩ S| = d|S|`. -/
theorem sum_card_nbhd_inter (h : G.IsSRGWith n d ℓ μ) (S : Finset V) :
    ∑ z, #(nbhd G z ∩ S) = d * #S := by
  have := sum_card_inter_comm (G := G) univ S
  rw [this]
  simp [inter_univ, card_nbhd h, mul_comm]

/-- **Lemma 8.1**, mean: `𝔼|N(z) ∩ S| = (d/n)|S|`. -/
theorem nbhd_mean [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (S : Finset V) :
    (FDist.uniform V).exp (fun z => (#(nbhd G z ∩ S) : ℝ)) = (d : ℝ) / n * #S := by
  rw [FDist.exp_uniform, h.card]
  have := sum_card_nbhd_inter h S
  have h' : (∑ z, (#(nbhd G z ∩ S) : ℝ)) = d * #S := by exact_mod_cast this
  rw [h']; ring

/-- `∑_z |N(z) ∩ S|² ≤ d|S| + κ|S|² + 2Rκ e(S,S)`. -/
theorem sum_sq_nbhd_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (S : Finset V) :
    ∑ z, (#(nbhd G z ∩ S) : ℝ) ^ 2 ≤
      d * #S + (d : ℝ) ^ 2 / n * #S ^ 2 + 2 * R * ((d : ℝ) ^ 2 / n) * eST G S S := by
  have h0 := sum_sq_le h S
  have h1 : (∑ z, (#(nbhd G z ∩ S) : ℝ) ^ 2) ≤ d * #S + μ * (#S * #S) + ℓ * eST G S S := by
    simp only [sq]; exact_mod_cast h0
  have h2 : (μ : ℝ) * (#S * #S) ≤ (d : ℝ) ^ 2 / n * #S ^ 2 := by
    rw [sq (#S : ℝ)]; exact mul_le_mul_of_nonneg_right hP.mu_hi (by positivity)
  have h3 : (ℓ : ℝ) * eST G S S ≤ 2 * R * ((d : ℝ) ^ 2 / n) * eST G S S :=
    mul_le_mul_of_nonneg_right hP.lam_le (Nat.cast_nonneg _)
  linarith

/-- **Lemma 8.1**, variance: `Var|N(z) ∩ S| ≤ (d/n)|S| + 2R(d/n)² e(S,S)`. -/
theorem nbhd_var [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (S : Finset V) :
    (FDist.uniform V).exp (fun z => ((#(nbhd G z ∩ S) : ℝ) - (d : ℝ) / n * #S) ^ 2) ≤
      (d : ℝ) / n * #S + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S := by
  have hmean := nbhd_mean h S
  have hv := FDist.var_le (FDist.uniform V) (fun z => (#(nbhd G z ∩ S) : ℝ))
  rw [hmean] at hv
  rw [hv, FDist.exp_uniform, h.card]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sum_sq_nbhd_le h hP S
  have h2 : (∑ z, (#(nbhd G z ∩ S) : ℝ) ^ 2) / n ≤ (d : ℝ) / n * #S + ((d : ℝ) / n * #S) ^ 2 +
      2 * R * ((d : ℝ) / n) ^ 2 * eST G S S := by
    rw [div_le_iff₀ hnR]
    have e : ((d : ℝ) / n * #S + ((d : ℝ) / n * #S) ^ 2 + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S)
        * n = d * #S + (d : ℝ) ^ 2 / n * #S ^ 2 + 2 * R * ((d : ℝ) ^ 2 / n) * eST G S S := by
      field_simp
    rw [e]; exact h1
  linarith

theorem card_nbhdSet_le (h : G.IsSRGWith n d ℓ μ) (S : Finset V) : #(nbhdSet G S) ≤ d * #S := by
  have hsub : nbhdSet G S ⊆ S.biUnion (nbhd G) := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := (mem_nbhdSet).1 hv
    exact mem_biUnion.2 ⟨u, hu, (mem_nbhd G).2 huv⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun u _ => card_nbhd h u, sum_const, smul_eq_mul, mul_comm]

/-- Every ordered edge of `N(S)` lies in some `N(x) × N(y)` with `x, y ∈ S`. -/
theorem eST_nbhdSet_le (S : Finset V) :
    eST G (nbhdSet G S) (nbhdSet G S) ≤ ∑ x ∈ S, ∑ y ∈ S, eST G (nbhd G x) (nbhd G y) := by
  unfold eST
  have hsub : ((nbhdSet G S ×ˢ nbhdSet G S).filter fun p => G.Adj p.1 p.2) ⊆
      S.biUnion fun x => S.biUnion fun y =>
        (nbhd G x ×ˢ nbhd G y).filter fun p => G.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨hp1, hadj⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp1
    obtain ⟨x, hx, hx1⟩ := (mem_nbhdSet).1 h1
    obtain ⟨y, hy, hy2⟩ := (mem_nbhdSet).1 h2
    refine mem_biUnion.2 ⟨x, hx, mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨?_, hadj⟩⟩⟩
    exact mem_product.2 ⟨(mem_nbhd G).2 hx1, (mem_nbhd G).2 hy2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun x _ => ?_))
  exact card_biUnion_le

/-- The edge density `ν(S) = e(S,S)/|S|²`. -/
noncomputable def nu (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  eST G S S / (#S : ℝ) ^ 2

/-- **Lemma 8.1**, second part. If `s ≤ |S| ≤ C₁s`, `e(S,S) ≤ ms` and `ds/n ≤ M`, then
`ds/K ≤ |N(S)| ≤ C₁ds` and `ν(N(S)) ≤ K'(d/n + 1/(ms))`, with `K = C₁ + C₁²M + 2C₀` and
`K' = K²(2C₁C₀ + C₁²(3 + 4C₀²))`. -/
theorem nbhd_fixed (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {C₁ M s : ℝ} (hs0 : 0 < s) (S : Finset V) (hs : s ≤ #S) (hs' : #S ≤ C₁ * s)
    (he : (eST G S S : ℝ) ≤ m * s) (hM : d * s / n ≤ M) :
    d * s / (C₁ + C₁ ^ 2 * M + 2 * C₀) ≤ #(nbhdSet G S) ∧ (#(nbhdSet G S) : ℝ) ≤ C₁ * d * s ∧
      nu G (nbhdSet G S) ≤ (C₁ + C₁ ^ 2 * M + 2 * C₀) ^ 2 *
        (2 * C₁ * C₀ + C₁ ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + 1 / (m * s)) := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hS0 : (0 : ℝ) < #S := hs0.trans_le hs
  have hC₁ : 1 ≤ C₁ := by
    by_contra hc; push Not at hc
    have : C₁ * s < 1 * s := mul_lt_mul_of_pos_right hc hs0
    linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ + C₁ ^ 2 * M + 2 * C₀ := ⟨_, rfl⟩
  rw [← hK]
  have hK0 : 0 < K := by rw [hK]; positivity
  -- `∑_z |N(z) ∩ S|² ≤ K ds`
  have hsq : ∑ z, (#(nbhd G z ∩ S) : ℝ) ^ 2 ≤ K * d * s := by
    refine (sum_sq_nbhd_le h hP S).trans ?_
    have h1 : (d : ℝ) * #S ≤ C₁ * d * s := by
      calc (d : ℝ) * #S ≤ d * (C₁ * s) := mul_le_mul_of_nonneg_left hs' hdR.le
        _ = C₁ * d * s := by ring
    have h2 : (d : ℝ) ^ 2 / n * #S ^ 2 ≤ C₁ ^ 2 * M * d * s := by
      have e : (d : ℝ) ^ 2 / n * #S ^ 2 = (d * s / n) * (d * (#S / s) ^ 2 * s) := by
        field_simp
      have h3 : (#S : ℝ) / s ≤ C₁ := by rw [div_le_iff₀ hs0]; linarith
      have h4 : ((#S : ℝ) / s) ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      rw [e]
      calc d * s / n * (d * (#S / s) ^ 2 * s) ≤ M * (d * C₁ ^ 2 * s) := by
            apply mul_le_mul hM _ (by positivity) hM0
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hdR.le) hs0.le
        _ = C₁ ^ 2 * M * d * s := by ring
    have h3 : 2 * R * ((d : ℝ) ^ 2 / n) * eST G S S ≤ 2 * C₀ * d * s := by
      have e : 2 * R * ((d : ℝ) ^ 2 / n) * eST G S S ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (m * s) :=
        mul_le_mul_of_nonneg_left he (by have := hP.R_ge; positivity)
      have e2 : 2 * R * ((d : ℝ) ^ 2 / n) * (m * s) = 2 * (R * d / n * m) * d * s := by ring
      have e3 : R * d / n * m ≤ C₀ := by
        rw [le_div_iff₀ (by linarith)] at hRd; linarith
      rw [e2] at e
      refine e.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e3 (by norm_num)) hdR.le) hs0.le
    rw [hK]; linarith
  -- Cauchy–Schwarz: `(d|S|)² ≤ |N(S)| ∑_z |N(z) ∩ S|²`
  have hcs : ((d : ℝ) * #S) ^ 2 ≤ #(nbhdSet G S) * ∑ z, (#(nbhd G z ∩ S) : ℝ) ^ 2 := by
    have e1 : (d : ℝ) * #S = ∑ z ∈ nbhdSet G S, (#(nbhd G z ∩ S) : ℝ) := by
      have := sum_card_nbhd_inter h S
      have h' : (∑ z, (#(nbhd G z ∩ S) : ℝ)) = d * #S := by exact_mod_cast this
      rw [← h', ← sum_subset (subset_univ _)]
      intro z _ hz
      have : ¬ 0 < #(nbhd G z ∩ S) := fun hpos => hz (mem_filter.2 ⟨mem_univ _, hpos⟩)
      simp only [not_lt, nonpos_iff_eq_zero] at this
      simp [this]
    rw [e1]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hN0 : 0 < (#(nbhdSet G S) : ℝ) := by
    by_contra h0; push Not at h0
    have : (#(nbhdSet G S) : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, zero_mul] at hcs
    have : 0 < ((d : ℝ) * #S) ^ 2 := by positivity
    linarith
  have hlow : d * s / K ≤ #(nbhdSet G S) := by
    rw [div_le_iff₀ hK0]
    have h1 : ((d : ℝ) * s) ^ 2 ≤ ((d : ℝ) * #S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs hdR.le) 2
    have h2 : ((d : ℝ) * s) ^ 2 ≤ #(nbhdSet G S) * (K * d * s) :=
      h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsq hN0.le))
    have h3 : (d * s) * (d * s) ≤ (#(nbhdSet G S) * K) * (d * s) := by
      have e1 : ((d : ℝ) * s) ^ 2 = (d * s) * (d * s) := sq _
      have e2 : (#(nbhdSet G S) : ℝ) * (K * d * s) = (#(nbhdSet G S) * K) * (d * s) := by ring
      rw [← e1, ← e2]; exact h2
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hup : (#(nbhdSet G S) : ℝ) ≤ C₁ * d * s := by
    have := card_nbhdSet_le h S
    have h' : (#(nbhdSet G S) : ℝ) ≤ d * #S := by exact_mod_cast this
    calc (#(nbhdSet G S) : ℝ) ≤ d * #S := h'
      _ ≤ d * (C₁ * s) := mul_le_mul_of_nonneg_left hs' hdR.le
      _ = C₁ * d * s := by ring
  refine ⟨hlow, hup, ?_⟩
  -- the edge density of `N(S)`
  have hwalk : (eST G (nbhdSet G S) (nbhdSet G S) : ℝ) ≤
      #S * (d * ℓ) + (#S : ℝ) ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) := by
    have h1 := eST_nbhdSet_le (G := G) S
    have h2 : (eST G (nbhdSet G S) (nbhdSet G S) : ℝ) ≤
        ∑ x ∈ S, ∑ y ∈ S, (eST G (nbhd G x) (nbhd G y) : ℝ) := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 : ∀ x ∈ S, ∑ y ∈ S, (eST G (nbhd G x) (nbhd G y) : ℝ) ≤
        d * ℓ + #S * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) := by
      intro x hx
      rw [← add_sum_erase S _ hx, eST_nbhd_self h x]
      push_cast
      have : ∑ y ∈ S.erase x, (eST G (nbhd G x) (nbhd G y) : ℝ) ≤
          ∑ _y ∈ S.erase x, (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) :=
        sum_le_sum fun y hy => threewalk h hP hn hd (Ne.symm (ne_of_mem_erase hy))
      rw [sum_const, nsmul_eq_mul] at this
      have h4 : (#(S.erase x) : ℝ) ≤ #S := by exact_mod_cast card_erase_le
      have h5 : 0 ≤ (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) := by positivity
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      linarith
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    ring
  -- `|N(S)|² ≥ (ds/K)²`
  have hN2 : (d * s / K) ^ 2 ≤ (#(nbhdSet G S) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  unfold nu
  rw [div_le_iff₀ (by positivity)]
  refine hwalk.trans ?_
  -- bound the walk count by `K'(d/n + 1/(ms)) (ds/K)²`
  have hℓ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
  have hA : (#S : ℝ) * (d * ℓ) ≤ 2 * C₁ * C₀ * ((d * s) ^ 2 / (m * s)) := by
    have e1 : (#S : ℝ) * (d * ℓ) ≤ C₁ * s * (d * (2 * R * ((d : ℝ) ^ 2 / n))) :=
      mul_le_mul hs' (mul_le_mul_of_nonneg_left hℓ hdR.le) (by positivity) (by positivity)
    have e2 : C₁ * s * (d * (2 * R * ((d : ℝ) ^ 2 / n))) =
        2 * C₁ * (R * d / n * m) * ((d * s) ^ 2 / (m * s)) := by
      field_simp
    have e3 : R * d / n * m ≤ C₀ := by
      rw [le_div_iff₀ (by linarith)] at hRd; linarith
    rw [e2] at e1
    refine e1.trans ?_
    have h0 : 0 ≤ (d * s) ^ 2 / (m * s) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (by linarith)) h0
  have hB : (#S : ℝ) ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) ≤
      C₁ ^ 2 * (3 + 4 * C₀ ^ 2) * ((d * s) ^ 2 * ((d : ℝ) / n)) := by
    have e1 : (#S : ℝ) ^ 2 ≤ (C₁ * s) ^ 2 := pow_le_pow_left₀ hS0.le hs' 2
    have e2 : (C₁ * s) ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) =
        C₁ ^ 2 * (3 + 4 * C₀ ^ 2) * ((d * s) ^ 2 * ((d : ℝ) / n)) := by ring
    rw [← e2]
    exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have hfin : 2 * C₁ * C₀ * ((d * s) ^ 2 / (m * s)) +
      C₁ ^ 2 * (3 + 4 * C₀ ^ 2) * ((d * s) ^ 2 * ((d : ℝ) / n)) ≤
      K ^ 2 * (2 * C₁ * C₀ + C₁ ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + 1 / (m * s)) *
        (d * s / K) ^ 2 := by
    have e : K ^ 2 * (2 * C₁ * C₀ + C₁ ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + 1 / (m * s)) *
        (d * s / K) ^ 2 = (2 * C₁ * C₀ + C₁ ^ 2 * (3 + 4 * C₀ ^ 2)) *
          ((d * s) ^ 2 * ((d : ℝ) / n) + (d * s) ^ 2 / (m * s)) := by
      field_simp
    rw [e]
    have h1 : 0 ≤ (d * s) ^ 2 * ((d : ℝ) / n) := by positivity
    have h2 : 0 ≤ (d * s) ^ 2 / (m * s) := by positivity
    have h3 : 0 ≤ 2 * C₁ * C₀ := by positivity
    have h4 : 0 ≤ C₁ ^ 2 * (3 + 4 * C₀ ^ 2) := by positivity
    linarith [mul_nonneg h3 h1, mul_nonneg h4 h2]
  have hfin' := mul_le_mul_of_nonneg_left hN2
    (show 0 ≤ K ^ 2 * (2 * C₁ * C₀ + C₁ ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + 1 / (m * s))
      by positivity)
  linarith

/-! ### The walk operator `P = A/d` -/

variable (G) in
/-- `(Pf)(x) = (1/d) ∑_{y ∈ N(x)} f(y)`. -/
noncomputable def Pop (d : ℕ) (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ nbhd G x, f y / d

omit [DecidableEq V] in
theorem Pop_add_const (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (f : V → ℝ) (c : ℝ) :
    Pop G d (fun y => f y + c) = fun x => Pop G d f x + c := by
  ext x
  simp only [Pop, add_div, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

omit [DecidableEq V] in
theorem sum_Pop (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (f : V → ℝ) :
    ∑ x, Pop G d f x = ∑ x, f x := by
  simp only [Pop]
  have e : ∀ x, ∑ y ∈ nbhd G x, f y / d = ∑ y, (if G.Adj x y then f y / d else 0) := by
    intro x; rw [← sum_filter]; rfl
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter]
  have : (univ.filter fun x => G.Adj x y) = nbhd G y := by ext x; simp [G.adj_comm]
  rw [this, sum_const, card_nbhd h, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

omit [DecidableEq V] in
theorem Pop_mono {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) : Pop G d f x ≤ Pop G d g x :=
  sum_le_sum fun y _ => div_le_div_of_nonneg_right (hfg y) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem Pop_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ Pop G d f x :=
  sum_nonneg fun y _ => div_nonneg (hf y) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem Pop_le_sup {f : V → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) (h : G.IsSRGWith n d ℓ μ)
    (hd : 0 < d) (x : V) : Pop G d f x ≤ c := by
  have := Pop_mono (G := G) (d := d) hf x
  refine this.trans (le_of_eq ?_)
  simp only [Pop, sum_const, card_nbhd h, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

omit [DecidableEq V] in
theorem Pop_smul (c : ℝ) (f : V → ℝ) (x : V) : Pop G d (fun y => c * f y) x = c * Pop G d f x := by
  simp only [Pop, mul_sum]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
/-- Iterating (S1′). -/
theorem Pop_iterate_sq (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (f : V → ℝ) (hf : ∑ x, f x = 0) (k : ℕ) :
    (∑ x, (Pop G d)^[k] f x = 0) ∧
      ∑ x, ((Pop G d)^[k] f x) ^ 2 ≤ (1 / m ^ 2) ^ k * ∑ x, f x ^ 2 := by
  induction k with
  | zero => simp [hf]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(sum_Pop h hd _).trans h0, ?_⟩
    have := hP.s1 _ h0
    refine this.trans ?_
    rw [show (1 / m ^ 2) ^ (k + 1) = 1 / m ^ 2 * (1 / m ^ 2) ^ k from pow_succ' _ _, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

omit [DecidableEq V] in
/-- **Smoothing**: `(Pᵏ g)(x) ≤ (1/n + m⁻ᵏ) ∑ g` for `g ≥ 0`. -/
theorem Pop_iterate_le (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) (k : ℕ) (x : V) :
    (Pop G d)^[k] g x ≤ (1 / n + (1 / m) ^ k) * ∑ y, g y := by
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (∑ y, g y) / n := ⟨_, rfl⟩
  set f : V → ℝ := fun y => g y - c with hfdef
  have hf : ∑ y, f y = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_univ, h.card, nsmul_eq_mul, hc]
    field_simp; ring
  -- `Pᵏ g = Pᵏ f + c`
  have hiter : ∀ k : ℕ, (Pop G d)^[k] g = fun y => (Pop G d)^[k] f y + c := by
    intro k
    induction k with
    | zero => ext y; simp [f]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Pop_add_const h hd]
  rw [hiter k]
  obtain ⟨-, hsq⟩ := Pop_iterate_sq h hd hP f hf k
  have hsum : ∑ y, f y ^ 2 ≤ (∑ y, g y) ^ 2 := by
    have e1 : ∑ y, f y ^ 2 = ∑ y, g y ^ 2 - n * c ^ 2 := by
      simp only [f, sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, h.card,
        nsmul_eq_mul, ← sum_mul, ← mul_sum, hc]
      field_simp; ring
    have e2 : ∑ y, g y ^ 2 ≤ (∑ y, g y) ^ 2 := by
      rw [sq (∑ y, g y), sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun z _ => hg z) (mem_univ y)) (hg y)
    have : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
    linarith
  have hx : ((Pop G d)^[k] f x) ^ 2 ≤ ((1 / m) ^ k * ∑ y, g y) ^ 2 := by
    have h1 : ((Pop G d)^[k] f x) ^ 2 ≤ ∑ y, ((Pop G d)^[k] f y) ^ 2 :=
      single_le_sum (f := fun y => ((Pop G d)^[k] f y) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    refine h1.trans (hsq.trans ?_)
    rw [mul_pow, ← pow_mul, show (1 / m) ^ (k * 2) = (1 / m ^ 2) ^ k by
      rw [mul_comm, pow_mul, one_div_pow]]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hS : 0 ≤ (1 / m) ^ k * ∑ y, g y := by
    have : 0 ≤ ∑ y, g y := sum_nonneg fun y _ => hg y
    positivity
  have hx' : (Pop G d)^[k] f x ≤ (1 / m) ^ k * ∑ y, g y := by
    by_contra hc'; push Not at hc'
    have : ((1 / m) ^ k * ∑ y, g y) ^ 2 < ((Pop G d)^[k] f x) ^ 2 :=
      pow_lt_pow_left₀ hc' hS (by norm_num)
    linarith
  rw [hc]
  have : (∑ y, g y) / n = 1 / n * ∑ y, g y := by ring
  linarith

/-! ### Lemma 8.4: the deterministic core -/

variable (G) in
/-- The kernel of `P²`: `P²(x, z) = |N(x) ∩ N(z)|/d²`. -/
noncomputable def Q2 (d : ℕ) (x z : V) : ℝ := (#(nbhd G x ∩ nbhd G z) : ℝ) / (d : ℝ) ^ 2

theorem Q2_nonneg (x z : V) : 0 ≤ Q2 G d x z := by unfold Q2; positivity

/-- `(P(Pf))(x) = ∑_z P²(x,z) f(z)`. -/
theorem Pop_Pop (f : V → ℝ) (x : V) : Pop G d (Pop G d f) x = ∑ z, Q2 G d x z * f z := by
  simp only [Pop, Q2]
  have e1 : ∀ y, (∑ z ∈ nbhd G y, f z / d) / d =
      ∑ z, if G.Adj y z then f z / (d : ℝ) ^ 2 else 0 := by
    intro y
    rw [sum_div, show nbhd G y = univ.filter (G.Adj y) from rfl, sum_filter]
    exact sum_congr rfl fun z _ => by split_ifs <;> [rw [div_div, sq]; simp]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (nbhd G x).filter (fun y => G.Adj y z) = nbhd G x ∩ nbhd G z := by
    ext y; simp [mem_filter, mem_inter, G.adj_comm]
  rw [this]; ring

/-- `P²(x,z) ≤ (1/d)[x = z] + (λ/d²) A_{xz} + μ/d²`. -/
theorem Q2_le (h : G.IsSRGWith n d ℓ μ) (x z : V) :
    Q2 G d x z ≤ (if x = z then 1 / (d : ℝ) else 0) + (if G.Adj x z then (ℓ : ℝ) / d ^ 2 else 0) +
      μ / (d : ℝ) ^ 2 := by
  unfold Q2
  have h1 := card_inter_le_pair h x z
  have h2 : (#(nbhd G x ∩ nbhd G z) : ℝ) ≤
      (if x = z then (d : ℝ) else 0) + (if G.Adj x z then (ℓ : ℝ) else 0) + μ := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast [apply_ite (Nat.cast (R := ℝ))] at this
    exact this
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hd2]
  refine h2.trans (le_of_eq ?_)
  have : (d : ℝ) ≠ 0 := by positivity
  split_ifs <;> field_simp <;> ring

theorem sum_ind_mul (X : Finset V) (g : V → ℝ) :
    ∑ w, (if w ∈ X then (1 : ℝ) else 0) * g w = ∑ w ∈ X, g w := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

theorem bil_ind (B : V → V → ℝ) (X Y : Finset V) (c c' : ℝ) :
    ∑ z, ∑ w, c * (if z ∈ X then (1 : ℝ) else 0) * B z w * (c' * (if w ∈ Y then (1 : ℝ) else 0)) =
      c * c' * ∑ z ∈ X, ∑ w ∈ Y, B z w := by
  have e : ∀ z w, c * (if z ∈ X then (1 : ℝ) else 0) * B z w *
      (c' * (if w ∈ Y then (1 : ℝ) else 0)) =
      c * c' * ((if z ∈ X then (1 : ℝ) else 0) * ((if w ∈ Y then (1 : ℝ) else 0) * B z w)) := by
    intro z w; ring
  simp_rw [e, ← mul_sum, sum_ind_mul]

/-- **Lemma 8.4**, deterministic core. -/
theorem smooth_core (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (B : V → V → ℝ) (hB : ∀ z w, 0 ≤ B z w) {W E : ℝ}
    (hrow : ∀ z, ∑ w, B z w ≤ n * W) (hcol : ∀ w, ∑ z, B z w ≤ n * W)
    (hent : ∀ z w, B z w ≤ n * E) (x y : V) :
    ∑ z, ∑ w, Q2 G d x z * B z w * Q2 G d y w ≤
      2 * E + (3 + 12 * C₀ + 4 * C₀ ^ 2) * W := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hW : 0 ≤ W := by
    have h1 := hrow x
    have h0 : 0 ≤ ∑ w, B x w := sum_nonneg fun w _ => hB x w
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg hnR hc
    linarith
  set a₁ : ℝ := 1 / d
  set a₂ : ℝ := (ℓ : ℝ) / d ^ 2
  set a₃ : ℝ := μ / (d : ℝ) ^ 2
  set q : V → V → ℝ := fun x z =>
    a₁ * (if z ∈ ({x} : Finset V) then 1 else 0) + a₂ * (if z ∈ nbhd G x then 1 else 0) +
      a₃ * (if z ∈ (univ : Finset V) then 1 else 0) with hq
  have hqQ : ∀ x z, Q2 G d x z ≤ q x z := by
    intro x z
    refine (Q2_le h x z).trans (le_of_eq ?_)
    simp only [q, mem_singleton, mem_nbhd, mem_univ, ite_true, mul_one, mul_ite, mul_zero]
    simp only [eq_comm (a := z)]
    rfl
  have hq0 : ∀ x z, 0 ≤ q x z := fun x z => (Q2_nonneg x z).trans (hqQ x z)
  have step1 : ∑ z, ∑ w, Q2 G d x z * B z w * Q2 G d y w ≤ ∑ z, ∑ w, q x z * B z w * q y w := by
    refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hqQ x z) (hB z w)) (hqQ y w)
      (Q2_nonneg y w) (mul_nonneg (hq0 x z) (hB z w))
  refine step1.trans ?_
  -- the nine terms
  have hrowN : ∀ z, ∑ w ∈ nbhd G y, B z w ≤ n * W := fun z =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hB z w).trans (hrow z)
  have hcolN : ∀ w, ∑ z ∈ nbhd G x, B z w ≤ n * W := fun w =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hB z w).trans (hcol w)
  have hsum_all : ∑ z, ∑ w, B z w ≤ n * (n * W) := by
    refine (sum_le_sum fun z _ => hrow z).trans ?_
    rw [sum_const, card_univ, h.card, nsmul_eq_mul]
  have hsum_NxAll : ∑ z ∈ nbhd G x, ∑ w, B z w ≤ d * (n * W) := by
    refine (sum_le_sum fun z _ => hrow z).trans ?_
    rw [sum_const, card_nbhd h, nsmul_eq_mul]
  have hsum_AllNy : ∑ z, ∑ w ∈ nbhd G y, B z w ≤ d * (n * W) := by
    rw [sum_comm]
    refine (sum_le_sum fun w _ => hcol w).trans ?_
    rw [sum_const, card_nbhd h, nsmul_eq_mul]
  have hsum_NxNy : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B z w ≤ d * (n * W) := by
    refine (sum_le_sum fun z _ => hrowN z).trans ?_
    rw [sum_const, card_nbhd h, nsmul_eq_mul]
  -- expand
  have hexp : ∑ z, ∑ w, q x z * B z w * q y w =
      a₁ * a₁ * B x y + a₁ * a₂ * ∑ w ∈ nbhd G y, B x w + a₁ * a₃ * ∑ w, B x w +
      (a₂ * a₁ * ∑ z ∈ nbhd G x, B z y + a₂ * a₂ * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B z w +
      a₂ * a₃ * ∑ z ∈ nbhd G x, ∑ w, B z w) +
      (a₃ * a₁ * ∑ z, B z y + a₃ * a₂ * ∑ z, ∑ w ∈ nbhd G y, B z w +
        a₃ * a₃ * ∑ z, ∑ w, B z w) := by
    simp only [q, add_mul, mul_add, sum_add_distrib, bil_ind, sum_singleton]
    ring
  rw [hexp]
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have ha₃ : 0 ≤ a₃ := by positivity
  have hE : 0 ≤ E := by
    have h1 := hent x x
    have h0 := hB x x
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg hnR hc
    linarith
  have hnd2 : (n : ℝ) / d ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hμnd : (μ : ℝ) * n / d ^ 2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hμnd0 : 0 ≤ (μ : ℝ) * n / d ^ 2 := by positivity
  have hℓd0 : 0 ≤ (ℓ : ℝ) / d := by positivity
  have t1 : a₁ * a₁ * B x y ≤ 2 * E := by
    have e : a₁ * a₁ * B x y = (n : ℝ) / d ^ 2 * (B x y / n) := by
      simp only [a₁]; field_simp
    rw [e]
    have h1 : B x y / n ≤ E := by rw [div_le_iff₀ hnR]; linarith [hent x y]
    exact mul_le_mul hnd2 h1 (div_nonneg (hB x y) hnR.le) (by norm_num)
  have c12 : a₁ * a₂ * n ≤ 4 * C₀ := by
    have e : a₁ * a₂ * n = (ℓ : ℝ) / d * ((n : ℝ) / d ^ 2) := by simp only [a₁, a₂]; field_simp
    rw [e]
    calc (ℓ : ℝ) / d * ((n : ℝ) / d ^ 2) ≤ 2 * C₀ * 2 :=
          mul_le_mul hℓd hnd2 (by positivity) (by positivity)
      _ = 4 * C₀ := by ring
  have c13 : a₁ * a₃ * n ≤ 1 := by
    have e : a₁ * a₃ * n = ((μ : ℝ) * n / d ^ 2) * (1 / d) := by simp only [a₁, a₃]; field_simp
    rw [e]
    have h2 : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one hdR]; exact_mod_cast hd
    calc (μ : ℝ) * n / d ^ 2 * (1 / d) ≤ 1 * 1 := mul_le_mul hμnd h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have c22 : a₂ * a₂ * (d * n) ≤ 4 * C₀ ^ 2 := by
    have e : a₂ * a₂ * (d * n) = (ℓ : ℝ) ^ 2 * n / d ^ 3 := by simp only [a₂]; field_simp
    rw [e]
    have h1 := hP.lam_le
    have h2 : (ℓ : ℝ) ^ 2 ≤ (2 * R * ((d : ℝ) ^ 2 / n)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [div_le_iff₀ (by positivity)]
    have e2 : (2 * R * ((d : ℝ) ^ 2 / n)) ^ 2 * n = 4 * (R ^ 2 * d / n) * d ^ 3 := by
      field_simp; ring
    have h3 : (ℓ : ℝ) ^ 2 * n ≤ 4 * (R ^ 2 * d / n) * d ^ 3 := by
      rw [← e2]; exact mul_le_mul_of_nonneg_right h2 hnR.le
    refine h3.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 (by norm_num)) (by positivity)
  have c23 : a₂ * a₃ * (d * n) ≤ 2 * C₀ := by
    have e : a₂ * a₃ * (d * n) = (ℓ : ℝ) / d * ((μ : ℝ) * n / d ^ 2) := by
      simp only [a₂, a₃]; field_simp
    rw [e]
    calc (ℓ : ℝ) / d * ((μ : ℝ) * n / d ^ 2) ≤ 2 * C₀ * 1 :=
          mul_le_mul hℓd hμnd hμnd0 (by positivity)
      _ = 2 * C₀ := mul_one _
  have c33 : a₃ * a₃ * (n * n) ≤ 1 := by
    have e : a₃ * a₃ * (n * n) = ((μ : ℝ) * n / d ^ 2) ^ 2 := by simp only [a₃]; field_simp
    rw [e]
    exact pow_le_one₀ hμnd0 hμnd
  have t2 : a₁ * a₂ * ∑ w ∈ nbhd G y, B x w ≤ 4 * C₀ * W := by
    calc a₁ * a₂ * ∑ w ∈ nbhd G y, B x w ≤ a₁ * a₂ * (n * W) :=
          mul_le_mul_of_nonneg_left (hrowN x) (by positivity)
      _ = (a₁ * a₂ * n) * W := by ring
      _ ≤ 4 * C₀ * W := mul_le_mul_of_nonneg_right c12 hW
  have t4 : a₂ * a₁ * ∑ z ∈ nbhd G x, B z y ≤ 4 * C₀ * W := by
    calc a₂ * a₁ * ∑ z ∈ nbhd G x, B z y ≤ a₂ * a₁ * (n * W) :=
          mul_le_mul_of_nonneg_left (hcolN y) (by positivity)
      _ = (a₁ * a₂ * n) * W := by ring
      _ ≤ 4 * C₀ * W := mul_le_mul_of_nonneg_right c12 hW
  have t3 : a₁ * a₃ * ∑ w, B x w ≤ W := by
    calc a₁ * a₃ * ∑ w, B x w ≤ a₁ * a₃ * (n * W) :=
          mul_le_mul_of_nonneg_left (hrow x) (by positivity)
      _ = (a₁ * a₃ * n) * W := by ring
      _ ≤ 1 * W := mul_le_mul_of_nonneg_right c13 hW
      _ = W := by rw [one_mul]
  have t7 : a₃ * a₁ * ∑ z, B z y ≤ W := by
    calc a₃ * a₁ * ∑ z, B z y ≤ a₃ * a₁ * (n * W) :=
          mul_le_mul_of_nonneg_left (hcol y) (by positivity)
      _ = (a₁ * a₃ * n) * W := by ring
      _ ≤ 1 * W := mul_le_mul_of_nonneg_right c13 hW
      _ = W := by rw [one_mul]
  have t5 : a₂ * a₂ * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B z w ≤ 4 * C₀ ^ 2 * W := by
    calc a₂ * a₂ * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B z w ≤ a₂ * a₂ * (d * (n * W)) :=
          mul_le_mul_of_nonneg_left hsum_NxNy (by positivity)
      _ = (a₂ * a₂ * (d * n)) * W := by ring
      _ ≤ 4 * C₀ ^ 2 * W := mul_le_mul_of_nonneg_right c22 hW
  have t6 : a₂ * a₃ * ∑ z ∈ nbhd G x, ∑ w, B z w ≤ 2 * C₀ * W := by
    calc a₂ * a₃ * ∑ z ∈ nbhd G x, ∑ w, B z w ≤ a₂ * a₃ * (d * (n * W)) :=
          mul_le_mul_of_nonneg_left hsum_NxAll (by positivity)
      _ = (a₂ * a₃ * (d * n)) * W := by ring
      _ ≤ 2 * C₀ * W := mul_le_mul_of_nonneg_right c23 hW
  have t8 : a₃ * a₂ * ∑ z, ∑ w ∈ nbhd G y, B z w ≤ 2 * C₀ * W := by
    calc a₃ * a₂ * ∑ z, ∑ w ∈ nbhd G y, B z w ≤ a₃ * a₂ * (d * (n * W)) :=
          mul_le_mul_of_nonneg_left hsum_AllNy (by positivity)
      _ = (a₂ * a₃ * (d * n)) * W := by ring
      _ ≤ 2 * C₀ * W := mul_le_mul_of_nonneg_right c23 hW
  have t9 : a₃ * a₃ * ∑ z, ∑ w, B z w ≤ W := by
    have h1 := mul_le_mul_of_nonneg_left hsum_all (show 0 ≤ a₃ * a₃ by positivity)
    have e : a₃ * a₃ * (n * (n * W)) = (a₃ * a₃ * (n * n)) * W := by ring
    have h2 := mul_le_mul_of_nonneg_right c33 hW
    linarith
  linarith [t1, t2, t3, t4, t5, t6, t7, t8, t9]

end WLUpper
