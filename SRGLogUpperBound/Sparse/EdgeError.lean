/-
# Lemma 8.8 (edge errors), in `L¹` form

For a random set `Y` with `u ≤ |Y| < 2u`, `σ = du/n`, point ratios `π(z) = n Pr(z ∈ Y)/u ≤ H`
and pair ratios `Π(z,w) = (n/u)² Pr(z,w ∈ Y) ≤ H(1 + RA_{zw})`:

`Pr(x, y ∈ N(Y)) ≤ σ² (4 + h(1 + 2R)/u + ξ(x,y))` for `x ≠ y`, where `ξ ≤ C H` and
`∑ ξ ≤ C n²H/m`, `∑_{x∼y} ξ ≤ C ndH/m`, provided the excess `(π - h)₊` has mean `O(H/m²)`.

The common witnesses give `(n/(d²u)) ∑_{z ∈ N(x)∩N(y)} π(z)`; the distinct witnesses give
`(PZP)(x,y)` with `Z = Π` off the diagonal. With `g`, `r`, `c` the mean, row and column means of
`Z` and `Z₀ = Z - r ⊗ 1 - 1 ⊗ c + g`,
`PZP = g + P(r - g) ⊗ 1 + 1 ⊗ P(c - g) + PZ₀P` (`pzp_decomp`), and (S1′) applied to the columns
and then to the rows of `Z₀` gives `‖PZ₀P‖₂ ≤ m⁻²‖Z₀‖₂` (`s1_matrix`).
-/
import SRGLogUpperBound.Sparse.OneStepFinal

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Matrices -/

variable (G) in
/-- `(PZP)(x, y) = d⁻² ∑_{z ∈ N(x)} ∑_{w ∈ N(y)} Z(z, w)`. -/
noncomputable def pzp (d : ℕ) (Z : V → V → ℝ) (x y : V) : ℝ :=
  ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Z z w / (d : ℝ) ^ 2

omit [DecidableEq V] in
theorem pzp_eq_Pop (Z : V → V → ℝ) (x y : V) :
    pzp G d Z x y = Pop G d (fun w => Pop G d (fun z => Z z w) x) y := by
  unfold pzp Pop
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  ring

omit [DecidableEq V] in
/-- **(S1′) for matrices**: `‖PZ₀P‖₂² ≤ m⁻⁴ ‖Z₀‖₂²` if all row and column sums vanish. -/
theorem s1_matrix (hP : SparsePair G n d ℓ μ m R C₀) (Z : V → V → ℝ)
    (hrow : ∀ z, ∑ w, Z z w = 0) (hcol : ∀ w, ∑ z, Z z w = 0) :
    ∑ x, ∑ y, pzp G d Z x y ^ 2 ≤ (1 / m ^ 2) ^ 2 * ∑ z, ∑ w, Z z w ^ 2 := by
  set M : V → V → ℝ := fun x w => Pop G d (fun z => Z z w) x
  have h1 : ∀ w, ∑ x, M x w ^ 2 ≤ 1 / m ^ 2 * ∑ z, Z z w ^ 2 := fun w => hP.s1 _ (hcol w)
  have hMrow : ∀ x, ∑ w, M x w = 0 := by
    intro x
    simp only [M, Pop]
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    rw [← sum_div, hrow z, zero_div]
  have h2 : ∀ x, ∑ y, Pop G d (fun w => M x w) y ^ 2 ≤ 1 / m ^ 2 * ∑ w, M x w ^ 2 :=
    fun x => hP.s1 _ (hMrow x)
  simp_rw [pzp_eq_Pop]
  calc ∑ x, ∑ y, Pop G d (fun w => M x w) y ^ 2 ≤ ∑ x, 1 / m ^ 2 * ∑ w, M x w ^ 2 :=
        sum_le_sum fun x _ => h2 x
    _ = 1 / m ^ 2 * ∑ w, ∑ x, M x w ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ 1 / m ^ 2 * ∑ w, 1 / m ^ 2 * ∑ z, Z z w ^ 2 := by
        gcongr with w; exact h1 w
    _ = (1 / m ^ 2) ^ 2 * ∑ z, ∑ w, Z z w ^ 2 := by
        rw [← mul_sum, sum_comm]; ring

/-- The row means, column means and the mean of a matrix. -/
noncomputable def rowM (n : ℕ) (Z : V → V → ℝ) (z : V) : ℝ := (∑ w, Z z w) / n
noncomputable def colM (n : ℕ) (Z : V → V → ℝ) (w : V) : ℝ := (∑ z, Z z w) / n
noncomputable def meanM (n : ℕ) (Z : V → V → ℝ) : ℝ := (∑ z, ∑ w, Z z w) / (n : ℝ) ^ 2

/-- The doubly centred matrix. -/
noncomputable def cenM (n : ℕ) (Z : V → V → ℝ) (z w : V) : ℝ :=
  Z z w - rowM n Z z - colM n Z w + meanM n Z

omit [DecidableEq V] in
theorem cenM_row (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (Z : V → V → ℝ) (z : V) :
    ∑ w, cenM n Z z w = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card V : ℝ) = n := by rw [h.card]
  simp only [cenM, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc,
    rowM, colM, meanM]
  rw [← sum_div]
  field_simp
  have := sum_comm (s := (univ : Finset V)) (t := (univ : Finset V)) (f := fun z w => Z z w)
  linarith

omit [DecidableEq V] in
theorem cenM_col (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (Z : V → V → ℝ) (w : V) :
    ∑ z, cenM n Z z w = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card V : ℝ) = n := by rw [h.card]
  simp only [cenM, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc,
    rowM, colM, meanM]
  rw [← sum_div, sum_comm]
  field_simp
  ring

omit [DecidableEq V] in
/-- **The decomposition** `PZP = g + P(r - g)(x) + P(c - g)(y) + PZ₀P`. -/
theorem pzp_decomp (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (Z : V → V → ℝ) (x y : V) :
    pzp G d Z x y = meanM n Z + (Pop G d (rowM n Z) x - meanM n Z) +
      (Pop G d (colM n Z) y - meanM n Z) + pzp G d (cenM n Z) x y := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : (#(nbhd G x) : ℝ) = d := by rw [card_nbhd h x]
  have hy : (#(nbhd G y) : ℝ) = d := by rw [card_nbhd h y]
  have hPop : ∀ (f : V → ℝ) (x : V), Pop G d f x = (∑ y ∈ nbhd G x, f y) / d := fun f x => by
    unfold Pop; rw [sum_div]
  have e : pzp G d (cenM n Z) x y = pzp G d Z x y - Pop G d (rowM n Z) x -
      Pop G d (colM n Z) y + meanM n Z := by
    rw [hPop, hPop]
    unfold pzp cenM
    simp only [← sum_div, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hx, hy]
    rw [← mul_sum]
    field_simp
  rw [e]; ring

/-! ### Elementary bounds -/

/-- `∑ |f| ≤ T` from `#s ∑ f² ≤ T²`. -/
theorem sum_abs_le_of_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (h : #s * ∑ i ∈ s, f i ^ 2 ≤ T ^ 2) : ∑ i ∈ s, |f i| ≤ T := by
  have h1 : (∑ i ∈ s, |f i|) ^ 2 ≤ #s * ∑ i ∈ s, |f i| ^ 2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at h1
  have h2 : 0 ≤ ∑ i ∈ s, |f i| := sum_nonneg fun i _ => abs_nonneg _
  have := abs_le_of_sq_le_sq (h1.trans h) hT
  rwa [abs_of_nonneg h2] at this

omit [DecidableEq V] in
/-- Sums over all ordered pairs as sums over `univ ×ˢ univ`. -/
theorem sum_sum_eq_prod (F : V → V → ℝ) :
    ∑ x, ∑ y, F x y = ∑ p ∈ (univ : Finset (V × V)), F p.1 p.2 := by
  rw [← univ_product_univ, sum_product]

omit [DecidableEq V] in
/-- Adjacent ordered pairs: `∑_x ∑_y [x ∼ y] F(x,y) = ∑_{(x,y) ∈ E} F(x,y)`, `|E| = nd`. -/
theorem sum_adj_eq (F : V → V → ℝ) :
    ∑ x, ∑ y, (if G.Adj x y then F x y else 0) =
      ∑ p ∈ (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2), F p.1 p.2 := by
  rw [sum_filter, sum_product]

omit [DecidableEq V] in
theorem card_adj_pairs (h : G.IsSRGWith n d ℓ μ) :
    #((univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)) = n * d := by
  have := eST_univ (G := G) h
  unfold eST at this
  exact this

/-- The adjacency indicator. -/
noncomputable def adjI (G : SimpleGraph V) [DecidableRel G.Adj] (z w : V) : ℝ :=
  if G.Adj z w then 1 else 0

/-! ### The error of `PZP` -/

/-- The constant of the uniform bound on `PZP`. -/
noncomputable def kW (C₀ : ℝ) : ℝ := 1 + (3 + 4 * C₀ ^ 2) * C₀ + 2 * C₀ ^ 2

/-- The constant of the `L¹` bounds. -/
noncomputable def kE (C₀ : ℝ) : ℝ := 14 + (104 + 8 * C₀ ^ 2) * C₀

set_option maxHeartbeats 2000000 in
/-- **`PZP` is its mean up to an error with small `L¹` norms.** -/
theorem pzp_error (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (Z : V → V → ℝ) {H : ℝ} (hH : 1 ≤ H) (hZ0 : ∀ z w, 0 ≤ Z z w)
    (hZH : ∀ z w, Z z w ≤ H * (1 + R * adjI G z w))
    (hrow : ∀ z, rowM n Z z ≤ 2 * H) (hcol : ∀ w, colM n Z w ≤ 2 * H) (hg : meanM n Z ≤ 4) :
    (∀ x y, pzp G d Z x y ≤ meanM n Z + max 0 (pzp G d Z x y - meanM n Z)) ∧
    (∀ x y, max 0 (pzp G d Z x y - meanM n Z) ≤ kW C₀ * H) ∧
    ∑ x, ∑ y, max 0 (pzp G d Z x y - meanM n Z) ≤ kE C₀ * ((n : ℝ) ^ 2 * H / m) ∧
    ∑ x, ∑ y, (if G.Adj x y then max 0 (pzp G d Z x y - meanM n Z) else 0) ≤
      kE C₀ * (n * d * H / m) := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  have hH0 : 0 < H := by linarith
  have hcard : (Fintype.card V : ℝ) = n := by rw [h.card]
  set g := meanM n Z with hgdef
  have hr0 : ∀ z, 0 ≤ rowM n Z z := fun z => by
    unfold rowM; exact div_nonneg (sum_nonneg fun w _ => hZ0 z w) hnR.le
  have hc0 : ∀ w, 0 ≤ colM n Z w := fun w => by
    unfold colM; exact div_nonneg (sum_nonneg fun z _ => hZ0 z w) hnR.le
  have hg0 : 0 ≤ g := by
    rw [hgdef]; unfold meanM
    exact div_nonneg (sum_nonneg fun z _ => sum_nonneg fun w _ => hZ0 z w) (by positivity)
  -- the uniform bound
  have hunif : ∀ x y, pzp G d Z x y ≤ kW C₀ * H := by
    intro x y
    have h1 : pzp G d Z x y ≤ H * (1 + R * (eST G (nbhd G x) (nbhd G y) : ℝ) / (d : ℝ) ^ 2) := by
      unfold pzp
      have e : (eST G (nbhd G x) (nbhd G y) : ℝ) =
          ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, adjI G z w := by
        unfold eST adjI
        rw [card_filter, sum_product]; push_cast; rfl
      calc ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Z z w / (d : ℝ) ^ 2 ≤
            ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, H * (1 + R * adjI G z w) / (d : ℝ) ^ 2 :=
            sum_le_sum fun z _ => sum_le_sum fun w _ => by gcongr; exact hZH z w
        _ = H * (1 + R * (eST G (nbhd G x) (nbhd G y) : ℝ) / (d : ℝ) ^ 2) := by
            rw [e]
            simp only [mul_add, mul_one, add_div, sum_add_distrib, sum_const, card_nbhd h,
              nsmul_eq_mul, ← sum_div, ← mul_sum]
            field_simp
    refine h1.trans ?_
    have hκ : (d : ℝ) ^ 2 / n * R / d = R * d / n := by field_simp
    have h2 : R * (eST G (nbhd G x) (nbhd G y) : ℝ) / (d : ℝ) ^ 2 ≤
        (3 + 4 * C₀ ^ 2) * C₀ + 2 * C₀ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      by_cases hxy : x = y
      · subst hxy
        rw [eST_nbhd_self h x]
        push_cast
        have hl := hP.lam_le
        have : R * (d * ℓ) ≤ 2 * C₀ ^ 2 * (d : ℝ) ^ 2 := by
          have h3 : R * (d * ℓ) ≤ R * (d * (2 * R * ((d : ℝ) ^ 2 / n))) := by gcongr
          have h4 : R * (d * (2 * R * ((d : ℝ) ^ 2 / n))) = 2 * (R ^ 2 * d / n) * (d : ℝ) ^ 2 := by
            field_simp
          rw [h4] at h3
          have : 2 * (R ^ 2 * d / n) * (d : ℝ) ^ 2 ≤ 2 * C₀ ^ 2 * (d : ℝ) ^ 2 := by gcongr
          linarith
        have : 0 ≤ (3 + 4 * C₀ ^ 2) * C₀ * (d : ℝ) ^ 2 := by positivity
        nlinarith
      · have h3 := threewalk h hP hn hd hxy
        have h4 : R * (eST G (nbhd G x) (nbhd G y) : ℝ) ≤
            R * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) := by gcongr
        have h5 : R * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) =
            (3 + 4 * C₀ ^ 2) * (R * d / n) * (d : ℝ) ^ 2 := by field_simp
        have h6 : R * d / n ≤ C₀ := le_trans hRd (div_le_self (by linarith) hm1)
        have : (3 + 4 * C₀ ^ 2) * (R * d / n) * (d : ℝ) ^ 2 ≤
            (3 + 4 * C₀ ^ 2) * C₀ * (d : ℝ) ^ 2 := by gcongr
        have : 0 ≤ 2 * C₀ ^ 2 * (d : ℝ) ^ 2 := by positivity
        nlinarith
    unfold kW
    nlinarith
  refine ⟨fun x y => by have := le_max_right 0 (pzp G d Z x y - g); linarith,
    fun x y => max_le (by unfold kW; positivity) (by linarith [hunif x y]), ?_⟩
  -- the decomposition
  set fr : V → ℝ := fun x => Pop G d (rowM n Z) x - g with hfr
  set fc : V → ℝ := fun y => Pop G d (colM n Z) y - g with hfc
  set F₀ : V → V → ℝ := fun x y => pzp G d (cenM n Z) x y with hF₀
  have hdec : ∀ x y, max 0 (pzp G d Z x y - g) ≤ |fr x| + |fc y| + |F₀ x y| := by
    intro x y
    have e := pzp_decomp (n := n) h hd Z x y
    refine max_le (by positivity) ?_
    have h1 := le_abs_self (fr x); have h2 := le_abs_self (fc y); have h3 := le_abs_self (F₀ x y)
    simp only [hfr, hfc, hF₀] at h1 h2 h3 ⊢
    rw [← hgdef] at e
    linarith
  -- the rank-one parts
  have hsumr : ∑ z, rowM n Z z = n * g := by
    simp only [rowM, hgdef, meanM, ← sum_div]; field_simp
  have hsumc : ∑ w, colM n Z w = n * g := by
    simp only [colM, hgdef, meanM, ← sum_div]; rw [sum_comm]; field_simp
  have hPop : ∀ (f : V → ℝ) x, Pop G d f x - g = Pop G d (fun z => f z - g) x := by
    intro f x
    have := congrFun (Pop_add_const h hd f (-g)) x
    simp only [← sub_eq_add_neg] at this
    linarith
  have hrank : ∀ f : V → ℝ, (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 2 * H) → ∑ z, f z = n * g →
      ∑ x, |Pop G d f x - g| ≤ 7 * n * H / m := by
    intro f hf0 hf hfs
    have hz : ∑ z, (f z - g) = 0 := by
      rw [sum_sub_distrib, hfs, sum_const, card_univ, nsmul_eq_mul, hcard]; ring
    have hS1 := hP.s1 _ hz
    have hsq : ∑ z, (f z - g) ^ 2 ≤ 40 * n * H ^ 2 := by
      have : ∀ z, (f z - g) ^ 2 ≤ 40 * H ^ 2 := fun z => by
        have a := hf0 z; have b := hf z
        nlinarith
      calc ∑ z, (f z - g) ^ 2 ≤ ∑ _z : V, 40 * H ^ 2 := sum_le_sum fun z _ => this z
        _ = 40 * n * H ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; ring
    simp_rw [hPop]
    refine sum_abs_le_of_sq univ _ (by positivity) ?_
    rw [card_univ, hcard]
    calc (n : ℝ) * ∑ x, Pop G d (fun z => f z - g) x ^ 2 ≤ n * (1 / m ^ 2 * (40 * n * H ^ 2)) := by
          gcongr; exact hS1.trans (by gcongr)
      _ ≤ (7 * n * H / m) ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          field_simp
          nlinarith [sq_nonneg ((n : ℝ) * H)]
  have hfr1 : ∑ x, |fr x| ≤ 7 * n * H / m := hrank _ hr0 hrow hsumr
  have hfc1 : ∑ y, |fc y| ≤ 7 * n * H / m := hrank _ hc0 hcol hsumc
  -- the centred part
  set K₁ : ℝ := 104 + 8 * C₀ ^ 2 with hK₁
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; nlinarith
  have hZ2 : ∑ z, ∑ w, Z z w ^ 2 ≤ H ^ 2 * (n : ℝ) ^ 2 * (2 + 2 * C₀ ^ 2) := by
    have hpt : ∀ z w, Z z w ^ 2 ≤ H ^ 2 * (2 + 2 * R ^ 2 * adjI G z w) := by
      intro z w
      have a := hZ0 z w; have b := hZH z w
      have hA : adjI G z w = 0 ∨ adjI G z w = 1 := by unfold adjI; split_ifs <;> simp
      rcases hA with hA | hA <;> rw [hA] at b ⊢
      · have : Z z w ^ 2 ≤ H ^ 2 := by
          have := pow_le_pow_left₀ a (by linarith : Z z w ≤ H) 2; linarith
        nlinarith
      · have h1 : Z z w ^ 2 ≤ (H * (1 + R)) ^ 2 := pow_le_pow_left₀ a (by linarith) 2
        have h2 : (1 + R) ^ 2 ≤ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
        have h3 : (H * (1 + R)) ^ 2 ≤ H ^ 2 * (2 + 2 * R ^ 2 * 1) := by
          rw [mul_pow, mul_one]; gcongr
        linarith
    have hadj : ∑ z, ∑ w, adjI G z w = n * d := by
      have := card_adj_pairs (G := G) h
      have e := sum_adj_eq (G := G) (fun _ _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at e
      rw [this] at e
      unfold adjI
      push_cast at e ⊢
      exact e
    calc ∑ z, ∑ w, Z z w ^ 2 ≤ ∑ z, ∑ w, H ^ 2 * (2 + 2 * R ^ 2 * adjI G z w) :=
          sum_le_sum fun z _ => sum_le_sum fun w _ => hpt z w
      _ = H ^ 2 * (2 * (n : ℝ) ^ 2 + 2 * R ^ 2 * (n * d)) := by
          simp only [mul_add, sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul,
            ← mul_sum, hadj]
          ring
      _ ≤ H ^ 2 * (n : ℝ) ^ 2 * (2 + 2 * C₀ ^ 2) := by
          have : R ^ 2 * (n * d) ≤ C₀ ^ 2 * (n : ℝ) ^ 2 := by
            have e : R ^ 2 * (n * d) = R ^ 2 * d / n * (n : ℝ) ^ 2 := by field_simp
            rw [e]; gcongr
          nlinarith
  have hZ₀2 : ∑ z, ∑ w, cenM n Z z w ^ 2 ≤ K₁ * H ^ 2 * (n : ℝ) ^ 2 := by
    have hpt : ∀ z w, cenM n Z z w ^ 2 ≤
        4 * (Z z w ^ 2 + rowM n Z z ^ 2 + colM n Z w ^ 2 + g ^ 2) := by
      intro z w
      unfold cenM
      rw [← hgdef]
      have := hZ0 z w; have := hr0 z; have := hc0 w
      nlinarith [sq_nonneg (Z z w - rowM n Z z), sq_nonneg (Z z w - colM n Z w),
        sq_nonneg (Z z w - g), sq_nonneg (rowM n Z z - colM n Z w), sq_nonneg (rowM n Z z - g),
        sq_nonneg (colM n Z w - g), sq_nonneg (Z z w + g - rowM n Z z - colM n Z w)]
    have hr2 : ∀ z, rowM n Z z ^ 2 ≤ 4 * H ^ 2 := fun z => by
      have := hr0 z; have := hrow z; nlinarith
    have hc2 : ∀ w, colM n Z w ^ 2 ≤ 4 * H ^ 2 := fun w => by
      have := hc0 w; have := hcol w; nlinarith
    have hg2 : g ^ 2 ≤ 16 * H ^ 2 := by nlinarith
    calc ∑ z, ∑ w, cenM n Z z w ^ 2 ≤
          ∑ z, ∑ w, 4 * (Z z w ^ 2 + 4 * H ^ 2 + 4 * H ^ 2 + 16 * H ^ 2) :=
          sum_le_sum fun z _ => sum_le_sum fun w _ => (hpt z w).trans (by
            have := hr2 z; have := hc2 w; nlinarith)
      _ = 4 * (∑ z, ∑ w, Z z w ^ 2) + 4 * (24 * H ^ 2) * (n : ℝ) ^ 2 := by
          simp only [mul_add, sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul,
            ← mul_sum]
          ring
      _ ≤ K₁ * H ^ 2 * (n : ℝ) ^ 2 := by rw [hK₁]; nlinarith
  have hF₀2 : ∑ x, ∑ y, F₀ x y ^ 2 ≤ (1 / m ^ 2) ^ 2 * (K₁ * H ^ 2 * (n : ℝ) ^ 2) :=
    (s1_matrix hP _ (cenM_row h hn Z) (cenM_col h hn Z)).trans (by gcongr)
  have hF₀1 : ∑ x, ∑ y, |F₀ x y| ≤ K₁ * ((n : ℝ) ^ 2 * H / m) := by
    rw [sum_sum_eq_prod (fun x y => |F₀ x y|)]
    refine sum_abs_le_of_sq univ (fun p : V × V => F₀ p.1 p.2) (by positivity) ?_
    rw [← sum_sum_eq_prod (fun x y => F₀ x y ^ 2), card_univ, Fintype.card_prod, h.card]
    push_cast
    calc (n : ℝ) * n * ∑ x, ∑ y, F₀ x y ^ 2 ≤
          n * n * ((1 / m ^ 2) ^ 2 * (K₁ * H ^ 2 * (n : ℝ) ^ 2)) := by gcongr
      _ ≤ (K₁ * ((n : ℝ) ^ 2 * H / m)) ^ 2 := by
          have hm4 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
          rw [show (K₁ * ((n : ℝ) ^ 2 * H / m)) ^ 2 = K₁ ^ 2 * (n : ℝ) ^ 4 * H ^ 2 / m ^ 2 by
            field_simp]
          rw [le_div_iff₀ (by positivity)]
          field_simp
          have h1 : K₁ * (n : ℝ) ^ 4 * H ^ 2 * m ^ 2 ≤ K₁ ^ 2 * (n : ℝ) ^ 4 * H ^ 2 * m ^ 4 := by
            have a : K₁ ≤ K₁ ^ 2 := by nlinarith
            have b : 0 ≤ (n : ℝ) ^ 4 * H ^ 2 := by positivity
            calc K₁ * (n : ℝ) ^ 4 * H ^ 2 * m ^ 2 = K₁ * ((n : ℝ) ^ 4 * H ^ 2) * m ^ 2 := by ring
              _ ≤ K₁ ^ 2 * ((n : ℝ) ^ 4 * H ^ 2) * m ^ 4 := by gcongr
              _ = _ := by ring
          nlinarith
  have hF₀E : ∑ x, ∑ y, (if G.Adj x y then |F₀ x y| else 0) ≤ K₁ * C₀ * (n * d * H / m) := by
    rw [sum_adj_eq (G := G) (fun x y => |F₀ x y|)]
    refine sum_abs_le_of_sq _ (fun p : V × V => F₀ p.1 p.2) (by positivity) ?_
    rw [card_adj_pairs h]
    have hsub : ∑ p ∈ (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
        F₀ p.1 p.2 ^ 2 ≤ ∑ x, ∑ y, F₀ x y ^ 2 := by
      rw [sum_sum_eq_prod (fun x y => F₀ x y ^ 2), ← univ_product_univ]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => sq_nonneg _
    push_cast
    calc (n : ℝ) * d * ∑ p ∈ (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2),
          F₀ p.1 p.2 ^ 2 ≤ n * d * ((1 / m ^ 2) ^ 2 * (K₁ * H ^ 2 * (n : ℝ) ^ 2)) := by
          gcongr; exact hsub.trans hF₀2
      _ ≤ (K₁ * C₀ * (n * d * H / m)) ^ 2 := by
          -- `n ≤ C₀² d m²`
          have hnd : (n : ℝ) ≤ C₀ ^ 2 * d * m ^ 2 := by
            have := hm2
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hnR] at this
            linarith
          have hK2 : K₁ ≤ K₁ ^ 2 := by nlinarith
          have hnK : (n : ℝ) * K₁ ≤ C₀ ^ 2 * d * m ^ 2 * K₁ ^ 2 :=
            mul_le_mul hnd hK2 (by positivity) (by positivity)
          calc (n : ℝ) * d * ((1 / m ^ 2) ^ 2 * (K₁ * H ^ 2 * (n : ℝ) ^ 2)) =
                (n * K₁) * (d * H ^ 2 * (n : ℝ) ^ 2) / m ^ 4 := by field_simp
            _ ≤ (C₀ ^ 2 * d * m ^ 2 * K₁ ^ 2) * (d * H ^ 2 * (n : ℝ) ^ 2) / m ^ 4 := by gcongr
            _ = (K₁ * C₀ * (n * d * H / m)) ^ 2 := by field_simp
  -- combine
  have hKE : 14 + K₁ ≤ kE C₀ := by
    unfold kE; rw [← hK₁]
    have : K₁ ≤ K₁ * C₀ := le_mul_of_one_le_right (by positivity) hC₀
    linarith
  have hKE' : 14 + K₁ * C₀ ≤ kE C₀ := by unfold kE; rw [← hK₁]
  refine ⟨?_, ?_⟩
  · calc ∑ x, ∑ y, max 0 (pzp G d Z x y - g) ≤ ∑ x, ∑ y, (|fr x| + |fc y| + |F₀ x y|) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hdec x y
      _ = n * ∑ x, |fr x| + n * ∑ y, |fc y| + ∑ x, ∑ y, |F₀ x y| := by
          simp only [sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, ← mul_sum]
      _ ≤ n * (7 * n * H / m) + n * (7 * n * H / m) + K₁ * ((n : ℝ) ^ 2 * H / m) := by
          gcongr
      _ = (14 + K₁) * ((n : ℝ) ^ 2 * H / m) := by ring
      _ ≤ kE C₀ * ((n : ℝ) ^ 2 * H / m) := by gcongr
  · have hA : ∀ x y, (if G.Adj x y then max 0 (pzp G d Z x y - g) else 0) ≤
        (if G.Adj x y then |fr x| else 0) + (if G.Adj x y then |fc y| else 0) +
          (if G.Adj x y then |F₀ x y| else 0) := by
      intro x y
      split_ifs
      · exact hdec x y
      · simp
    calc ∑ x, ∑ y, (if G.Adj x y then max 0 (pzp G d Z x y - g) else 0) ≤
          ∑ x, ∑ y, ((if G.Adj x y then |fr x| else 0) + (if G.Adj x y then |fc y| else 0) +
            (if G.Adj x y then |F₀ x y| else 0)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hA x y
      _ = d * ∑ x, |fr x| + d * ∑ y, |fc y| +
            ∑ x, ∑ y, (if G.Adj x y then |F₀ x y| else 0) := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun x y => if G.Adj x y then |fc y| else 0)]
          simp only [sum_adj_const h, sum_adj_const' h, ← mul_sum]
      _ ≤ d * (7 * n * H / m) + d * (7 * n * H / m) + K₁ * C₀ * (n * d * H / m) := by
          gcongr
      _ = (14 + K₁ * C₀) * (n * d * H / m) := by ring
      _ ≤ kE C₀ * (n * d * H / m) := by gcongr

end WLUpper

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Lemma 8.8 for a random set -/

/-- The pair-ratio matrix of a random set, with zero diagonal. -/
noncomputable def pairM (n : ℕ) (D : FDist (St V)) (u : ℝ) (z w : V) : ℝ :=
  if z = w then 0 else ((n : ℝ) / u) ^ 2 * incl2 D z w

/-- `∑_w Pr(z, w ∈ Y) = 𝔼[1_{z ∈ Y} |Y|]`. -/
theorem sum_incl2_eq (D : FDist (St V)) (z : V) :
    ∑ w, incl2 D z w = D.exp (fun st => (if z ∈ st.1 then (1 : ℝ) else 0) * #st.1) := by
  classical
  unfold incl2
  simp_rw [FDist.prob_eq_exp]
  rw [← FDist.exp_sum]
  refine D.exp_congr fun st _ => ?_
  by_cases hz : z ∈ st.1
  · simp only [hz, true_and, one_mul, ite_true]
    rw [sum_boole]; simp
  · simp [hz]

/-- `∑_z ∑_w Pr(z, w ∈ Y) = 𝔼|Y|²`. -/
theorem sum_sum_incl2_eq (D : FDist (St V)) :
    ∑ z, ∑ w, incl2 D z w = D.exp (fun st => (#st.1 : ℝ) ^ 2) := by
  have := exp_card_inter_sq D (fun st : St V => st.1) univ
  simp only [univ_inter] at this
  rw [this]; rfl

/-- Sums over common neighbours: `∑_x ∑_y f(x,y) ∑_{z ∈ N(x) ∩ N(y)} e(z) =
∑_z e(z) ∑_{x ∈ N(z)} ∑_{y ∈ N(z)} f(x,y)`. -/
theorem sum_common (f : V → V → ℝ) (e : V → ℝ) :
    ∑ x, ∑ y, f x y * ∑ z ∈ nbhd G x ∩ nbhd G y, e z =
      ∑ z, e z * ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G z, f x y := by
  have hz : ∀ x z : V, z ∈ nbhd G x ↔ x ∈ nbhd G z := fun x z => by
    simp [mem_nbhd, G.adj_comm]
  have h1 : ∀ x y, f x y * ∑ z ∈ nbhd G x ∩ nbhd G y, e z =
      ∑ z, (if x ∈ nbhd G z ∧ y ∈ nbhd G z then f x y * e z else 0) := by
    intro x y
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun z _ => rfl
    ext z; simp only [mem_inter, mem_filter, mem_univ, true_and, hz]
  have h3 : ∀ z, ∑ x, ∑ y, (if x ∈ nbhd G z ∧ y ∈ nbhd G z then f x y * e z else 0) =
      e z * ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G z, f x y := by
    intro z
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ nbhd G z)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ nbhd G z) fun x hx => by
      simp only [mem_filter] at hx
      exact sum_eq_zero fun y _ => by simp [hx.2], add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun y => y ∈ nbhd G z)]
    rw [sum_eq_zero (s := univ.filter fun y => y ∉ nbhd G z) fun y hy => by
      simp only [mem_filter] at hy; simp [hy.2], add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun y hy => ?_
    simp [hx, hy]; ring
  simp_rw [h1]
  calc ∑ x, ∑ y, ∑ z, (if x ∈ nbhd G z ∧ y ∈ nbhd G z then f x y * e z else 0) =
        ∑ x, ∑ z, ∑ y, (if x ∈ nbhd G z ∧ y ∈ nbhd G z then f x y * e z else 0) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ x, ∑ y, (if x ∈ nbhd G z ∧ y ∈ nbhd G z then f x y * e z else 0) := sum_comm
    _ = _ := sum_congr rfl fun z _ => h3 z

set_option maxHeartbeats 2000000 in
/-- **Lemma 8.8** (`L¹` form). -/
theorem edge_error [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (D : FDist (St V)) {u H h₀ X CR : ℝ} (hu : 1 ≤ u) (hH : 1 ≤ H) (hh₀ : 0 ≤ h₀)
    (hCR : R ≤ CR * u)
    (hsupp : D.AllSupp fun st => u ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * u)
    (hpt : ∀ z, incl D z ≤ H * (u / n))
    (hpair : ∀ z w, z ≠ w → incl2 D z w ≤ H * (1 + R * adjI G z w) * (u / n) ^ 2)
    (hexc : ∑ z, max 0 (n * incl D z / u - h₀) ≤ X) :
    ∃ ξ : V → V → ℝ, (∀ x y, 0 ≤ ξ x y) ∧ (∀ x y, ξ x y ≤ (1 + 2 * CR + kW C₀) * H) ∧
      ∑ x, ∑ y, ξ x y ≤ n / u * X + kE C₀ * ((n : ℝ) ^ 2 * H / m) ∧
      ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ 2 * CR * d * X + kE C₀ * (n * d * H / m) ∧
      ∀ x y, x ≠ y → incl2 (D.map (nbhdPair G)) x y ≤
        ((d : ℝ) * u / n) ^ 2 * (4 + h₀ * (1 + 2 * R) / u + ξ x y) := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn, hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu0 : 0 < u := by linarith
  have hR1 := hP.R_ge
  have hH0 : 0 < H := by linarith
  set π : V → ℝ := fun z => n * incl D z / u with hπ
  set e : V → ℝ := fun z => max 0 (π z - h₀) with he
  have he0 : ∀ z, 0 ≤ e z := fun z => le_max_left _ _
  have hπH : ∀ z, π z ≤ H := fun z => by
    simp only [hπ]; rw [div_le_iff₀ hu0]
    have := hpt z
    calc (n : ℝ) * incl D z ≤ n * (H * (u / n)) := by gcongr
      _ = H * u := by field_simp
  have heH : ∀ z, e z ≤ H := fun z => max_le hH0.le (by linarith [hπH z, hh₀])
  have hπe : ∀ z, π z ≤ h₀ + e z := fun z => by
    have := le_max_right 0 (π z - h₀); simp only [he]; linarith
  set ξ₁ : V → V → ℝ := fun x y =>
    if x = y then 0 else (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z with hξ₁
  set Z := pairM n D u with hZ
  -- the hypotheses of `pzp_error`
  have hZ0 : ∀ z w, 0 ≤ Z z w := fun z w => by
    simp only [hZ, pairM]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (incl2_nonneg _ _ _)
  have hZH : ∀ z w, Z z w ≤ H * (1 + R * adjI G z w) := fun z w => by
    have hA : 0 ≤ adjI G z w := by unfold adjI; split_ifs <;> norm_num
    simp only [hZ, pairM]; split_ifs with hzw
    · positivity
    · calc ((n : ℝ) / u) ^ 2 * incl2 D z w ≤
            ((n : ℝ) / u) ^ 2 * (H * (1 + R * adjI G z w) * (u / n) ^ 2) := by
            gcongr; exact hpair z w hzw
        _ = H * (1 + R * adjI G z w) := by field_simp
  have hY : ∀ z, D.exp (fun st => (if z ∈ st.1 then (1 : ℝ) else 0) * #st.1) ≤
      2 * u * incl D z := by
    intro z
    rw [incl, FDist.prob_eq_exp, ← FDist.exp_mul_left]
    refine D.exp_mono fun st hst => ?_
    have := (hsupp st hst).2
    split_ifs <;> linarith
  have hrow : ∀ z, rowM n Z z ≤ 2 * H := by
    intro z
    unfold rowM
    rw [div_le_iff₀ hnR]
    have h1 : ∑ w, Z z w ≤ ((n : ℝ) / u) ^ 2 * ∑ w, incl2 D z w := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      simp only [hZ, pairM]; split_ifs
      · exact mul_nonneg (by positivity) (incl2_nonneg _ _ _)
      · exact le_rfl
    rw [sum_incl2_eq] at h1
    calc ∑ w, Z z w ≤ ((n : ℝ) / u) ^ 2 * (2 * u * incl D z) := h1.trans (by gcongr; exact hY z)
      _ ≤ ((n : ℝ) / u) ^ 2 * (2 * u * (H * (u / n))) := by gcongr; exact hpt z
      _ = 2 * H * n := by field_simp
  have hcol : ∀ w, colM n Z w ≤ 2 * H := by
    intro w
    have e1 : colM n Z w = rowM n Z w := by
      unfold colM rowM
      congr 1
      refine sum_congr rfl fun z _ => ?_
      simp only [hZ, pairM]
      by_cases hzw : z = w
      · simp [hzw]
      · rw [ite_eq_right hzw, ite_eq_right (Ne.symm hzw), incl2_comm]
    rw [e1]; exact hrow w
  have hg : meanM n Z ≤ 4 := by
    unfold meanM
    rw [div_le_iff₀ (by positivity)]
    have h1 : ∑ z, ∑ w, Z z w ≤ ((n : ℝ) / u) ^ 2 * ∑ z, ∑ w, incl2 D z w := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      simp only [hZ, pairM]; split_ifs
      · exact mul_nonneg (by positivity) (incl2_nonneg _ _ _)
      · exact le_rfl
    rw [sum_sum_incl2_eq] at h1
    have h2 : D.exp (fun st => (#st.1 : ℝ) ^ 2) ≤ (2 * u) ^ 2 := by
      refine D.exp_le_const fun st hst => ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hsupp st hst).2.le 2
    calc ∑ z, ∑ w, Z z w ≤ ((n : ℝ) / u) ^ 2 * (2 * u) ^ 2 := h1.trans (by gcongr)
      _ = 4 * (n : ℝ) ^ 2 := by field_simp; ring
  obtain ⟨p1, p2, p3, p4⟩ := pzp_error h hP hn hd Z hH hZ0 hZH hrow hcol hg
  set ξ₂ : V → V → ℝ := fun x y => max 0 (pzp G d Z x y - meanM n Z) with hξ₂
  -- the common witnesses
  have hcodeg : ∀ x y, x ≠ y → (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by
    intro x y hxy
    refine (codeg_le h hP hxy).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    split_ifs <;> linarith
  have hξ₁0 : ∀ x y, 0 ≤ ξ₁ x y := fun x y => by
    simp only [hξ₁]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (sum_nonneg fun z _ => he0 z)
  have hξ₁H : ∀ x y, ξ₁ x y ≤ (1 + 2 * CR) * H := by
    intro x y
    simp only [hξ₁]; split_ifs with hxy
    · have : 0 ≤ CR := by
        by_contra hc; push Not at hc
        have : CR * u < 0 := mul_neg_of_neg_of_pos hc hu0
        linarith
      positivity
    · calc (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z ≤
            (n : ℝ) / ((d : ℝ) ^ 2 * u) * ((d : ℝ) ^ 2 / n * (1 + 2 * R) * H) := by
            gcongr
            calc ∑ z ∈ nbhd G x ∩ nbhd G y, e z ≤ ∑ _z ∈ nbhd G x ∩ nbhd G y, H :=
                  sum_le_sum fun z _ => heH z
              _ = #(nbhd G x ∩ nbhd G y) * H := by rw [sum_const, nsmul_eq_mul]
              _ ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) * H := by gcongr; exact hcodeg x y hxy
        _ = (1 / u + 2 * (R / u)) * H := by field_simp
        _ ≤ (1 + 2 * CR) * H := by
            gcongr
            · rw [div_le_one hu0]; exact hu
            · rw [div_le_iff₀ hu0]; exact hCR
  have hsume : ∑ z, e z ≤ X := hexc
  have hξ₁sum : ∑ x, ∑ y, ξ₁ x y ≤ n / u * X := by
    have h1 : ∀ x y, ξ₁ x y ≤ 1 * ((n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z) :=
      fun x y => by
        rw [one_mul]
        by_cases hxy : x = y
        · simp only [hξ₁, ite_eq_left hxy]
          exact mul_nonneg (by positivity) (sum_nonneg fun z _ => he0 z)
        · simp only [hξ₁, ite_eq_right hxy, le_refl]
    calc ∑ x, ∑ y, ξ₁ x y ≤ ∑ x, ∑ y, 1 * ((n : ℝ) / ((d : ℝ) ^ 2 * u) *
          ∑ z ∈ nbhd G x ∩ nbhd G y, e z) := sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
      _ = (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ x, ∑ y, 1 * ∑ z ∈ nbhd G x ∩ nbhd G y, e z := by
          simp only [one_mul, mul_sum]
      _ = (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z, e z * ((d : ℝ) * d) := by
          rw [sum_common (G := G) (fun _ _ => (1 : ℝ)) e]
          simp only [sum_const, card_nbhd h, nsmul_eq_mul, mul_one]
      _ = n / u * ∑ z, e z := by rw [← sum_mul]; field_simp
      _ ≤ n / u * X := by gcongr
  have hξ₁adj : ∑ x, ∑ y, (if G.Adj x y then ξ₁ x y else 0) ≤ 2 * CR * d * X := by
    have h1 : ∀ x y, (if G.Adj x y then ξ₁ x y else 0) ≤ adjI G x y *
        ((n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z) := fun x y => by
      unfold adjI
      by_cases ha : G.Adj x y
      · rw [ite_eq_left ha, ite_eq_left ha, one_mul]
        by_cases hxy : x = y
        · simp only [hξ₁, ite_eq_left hxy]
          exact mul_nonneg (by positivity) (sum_nonneg fun z _ => he0 z)
        · simp only [hξ₁, ite_eq_right hxy, le_refl]
      · rw [ite_eq_right ha, ite_eq_right ha, zero_mul]
    have hadj : ∀ z, ∑ x ∈ nbhd G z, ∑ y ∈ nbhd G z, adjI G x y = d * ℓ := fun z => by
      have := eST_nbhd_self h z
      unfold eST at this
      rw [card_filter, sum_product] at this
      unfold adjI
      exact_mod_cast this
    have hℓ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
    calc ∑ x, ∑ y, (if G.Adj x y then ξ₁ x y else 0) ≤ ∑ x, ∑ y, adjI G x y *
          ((n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
      _ = (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ x, ∑ y, adjI G x y *
            ∑ z ∈ nbhd G x ∩ nbhd G y, e z := by
          simp only [mul_sum]; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          refine sum_congr rfl fun z _ => ?_
          ring
      _ = (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z, e z * (d * ℓ) := by
          rw [sum_common (G := G) (fun x y => adjI G x y) e]
          simp only [hadj]
      _ = n * ℓ / (d * u) * ∑ z, e z := by rw [← sum_mul]; field_simp
      _ ≤ 2 * CR * d * ∑ z, e z := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          calc (n : ℝ) * ℓ ≤ n * (2 * R * ((d : ℝ) ^ 2 / n)) := by gcongr
            _ = 2 * R * d * d := by field_simp
            _ ≤ 2 * (CR * u) * d * d := by gcongr
            _ = 2 * CR * d * (d * u) := by ring
      _ ≤ 2 * CR * d * X := by
          have : 0 ≤ CR := by
            by_contra hc; push Not at hc
            have : CR * u < 0 := mul_neg_of_neg_of_pos hc hu0
            linarith
          gcongr
  -- the result
  refine ⟨fun x y => ξ₁ x y + ξ₂ x y, fun x y => add_nonneg (hξ₁0 x y) (le_max_left _ _),
    fun x y => ?_, ?_, ?_, fun x y hxy => ?_⟩
  · have := p2 x y
    have := hξ₁H x y
    simp only [hξ₂] at *
    linarith
  · simp only [sum_add_distrib]
    linarith [p3]
  · have e1 : ∀ x y, (if G.Adj x y then ξ₁ x y + ξ₂ x y else 0) =
        (if G.Adj x y then ξ₁ x y else 0) + (if G.Adj x y then ξ₂ x y else 0) := fun x y => by
      split_ifs <;> simp
    simp only [e1, sum_add_distrib]
    linarith [p4]
  · -- the pair bound
    have hwit : incl2 (D.map (nbhdPair G)) x y ≤
        ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w := by
      unfold incl2
      rw [FDist.prob_map, FDist.prob_eq_exp]
      have := FDist.exp_mono D (f := fun st => if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1 then
        (1 : ℝ) else 0) (g := fun st => ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
          (if z ∈ st.1 ∧ w ∈ st.1 then (1 : ℝ) else 0)) fun st _ => ind_nbhdSet₂_le x y st.1
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · rfl
      · rw [FDist.exp_sum]; refine sum_congr rfl fun z _ => ?_
        rw [FDist.exp_sum]; refine sum_congr rfl fun w _ => ?_
        rw [← FDist.prob_eq_exp]
    have hsplit : ∀ z w, incl2 D z w = (if z = w then incl D z else 0) +
        (u / n) ^ 2 * Z z w := by
      intro z w
      simp only [hZ, pairM]
      split_ifs with hzw
      · subst hzw; rw [incl2_self]; ring
      · rw [zero_add]; field_simp
    have hdiag : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then incl D z else 0) =
        ∑ z ∈ nbhd G x ∩ nbhd G y, incl D z := by
      rw [← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_ite_eq]
    have hoff : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (u / n) ^ 2 * Z z w =
        (u / n) ^ 2 * (d : ℝ) ^ 2 * pzp G d Z x y := by
      unfold pzp
      simp only [← mul_sum, ← sum_div]
      field_simp
    have hπsum : ∑ z ∈ nbhd G x ∩ nbhd G y, incl D z ≤
        u / n * (#(nbhd G x ∩ nbhd G y) * h₀ + ∑ z ∈ nbhd G x ∩ nbhd G y, e z) := by
      calc ∑ z ∈ nbhd G x ∩ nbhd G y, incl D z = ∑ z ∈ nbhd G x ∩ nbhd G y, u / n * π z :=
            sum_congr rfl fun z _ => by simp only [hπ]; field_simp
        _ ≤ ∑ z ∈ nbhd G x ∩ nbhd G y, u / n * (h₀ + e z) := by
            gcongr with z; exact hπe z
        _ = u / n * (#(nbhd G x ∩ nbhd G y) * h₀ + ∑ z ∈ nbhd G x ∩ nbhd G y, e z) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    have hsum2 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w =
        ∑ z ∈ nbhd G x ∩ nbhd G y, incl D z + (u / n) ^ 2 * (d : ℝ) ^ 2 * pzp G d Z x y := by
      rw [← hdiag, ← hoff, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ => hsplit z w
    have hc := hcodeg x y hxy
    have hξ₁xy : ξ₁ x y = (n : ℝ) / ((d : ℝ) ^ 2 * u) * ∑ z ∈ nbhd G x ∩ nbhd G y, e z := by
      simp only [hξ₁, ite_eq_right hxy]
    have hpz : pzp G d Z x y ≤ 4 + ξ₂ x y := by
      have := p1 x y
      simp only [hξ₂]
      linarith
    have hse : 0 ≤ ∑ z ∈ nbhd G x ∩ nbhd G y, e z := sum_nonneg fun z _ => he0 z
    calc incl2 (D.map (nbhdPair G)) x y ≤ ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w := hwit
      _ = ∑ z ∈ nbhd G x ∩ nbhd G y, incl D z + (u / n) ^ 2 * (d : ℝ) ^ 2 * pzp G d Z x y :=
          hsum2
      _ ≤ u / n * (#(nbhd G x ∩ nbhd G y) * h₀ + ∑ z ∈ nbhd G x ∩ nbhd G y, e z) +
            (u / n) ^ 2 * (d : ℝ) ^ 2 * (4 + ξ₂ x y) := by gcongr
      _ ≤ u / n * ((d : ℝ) ^ 2 / n * (1 + 2 * R) * h₀ + ∑ z ∈ nbhd G x ∩ nbhd G y, e z) +
            (u / n) ^ 2 * (d : ℝ) ^ 2 * (4 + ξ₂ x y) := by gcongr
      _ = ((d : ℝ) * u / n) ^ 2 * (4 + h₀ * (1 + 2 * R) / u + (ξ₁ x y + ξ₂ x y)) := by
          rw [hξ₁xy]; field_simp; ring

end WLUpper
