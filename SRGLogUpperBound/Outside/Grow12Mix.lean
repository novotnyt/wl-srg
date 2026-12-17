/-
# Growth by intersections: mixing of the edge operator (`(12.3)`)

Restricted to functions on ordered edges, the operator `𝒦` (`Kop`) is self-adjoint
(`eSum_Kop_mul`), has constant row sums `c_K` (`Kop_one_adj`), and contracts functions of mean
zero: `‖𝒦f‖² ≤ ((6 + 3C₀²R²)/m²) ‖f‖²` (`Kop_sq_le`). The proof writes `P = J/n + S` with
`‖Sv‖ ≤ ‖v‖/m` (S1) and expands `PZP` for the matrix `Z` of `f`. Iterating (`Kpow`),
`(𝒦^r g)(x,y) ≤ c_K^r ḡ + ε^r √(nd) max g` on edges (`Kpow_dev_sq`).
-/
import SRGLogUpperBound.Outside.Grow12Step

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- The sum over ordered edges. -/
noncomputable def eSum (f : V → V → ℝ) : ℝ := ∑ x, ∑ y ∈ nbhd G x, f x y

/-- The indicator of adjacency. -/
noncomputable def adjM (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℝ :=
  if G.Adj a b then 1 else 0

theorem adjM_comm (a b : V) : adjM G a b = adjM G b a := by
  unfold adjM
  by_cases hab : G.Adj a b
  · rw [ite_eq_left hab, ite_eq_left hab.symm]
  · rw [ite_eq_right hab, ite_eq_right fun h' => hab h'.symm]

theorem sum_nbhd_adjM (x : V) (F : V → ℝ) : ∑ y ∈ nbhd G x, F y = ∑ y, adjM G x y * F y := by
  rw [← sum_filter_add_sum_filter_not univ (fun y => G.Adj x y)]
  have e1 : (univ.filter fun y => G.Adj x y) = nbhd G x := by ext; simp [mem_nbhd]
  rw [e1]
  have e2 : ∑ y ∈ univ.filter (fun y => ¬ G.Adj x y), adjM G x y * F y = 0 :=
    sum_eq_zero fun y hy => by
      rw [mem_filter] at hy; simp [adjM, hy.2]
  rw [e2, add_zero]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_nbhd] at hy
  simp [adjM, hy]

theorem eSum_swap (f : V → V → ℝ) : eSum G f = ∑ y, ∑ x ∈ nbhd G y, f x y := by
  unfold eSum
  simp_rw [sum_nbhd_adjM]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [adjM_comm]

theorem eSum_add (f g : V → V → ℝ) :
    eSum G (fun x y => f x y + g x y) = eSum G f + eSum G g := by
  unfold eSum; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sum_add_distrib

theorem eSum_smul (c : ℝ) (f : V → V → ℝ) : eSum G (fun x y => c * f x y) = c * eSum G f := by
  unfold eSum; rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]

theorem eSum_const (h : G.IsSRGWith n d ℓ μ) (c : ℝ) : eSum G (fun _ _ => c) = c * (n * d) := by
  unfold eSum
  simp only [sum_const, card_nbhd h, nsmul_eq_mul, card_univ, h.card]
  ring

theorem eSum_mono {f g : V → V → ℝ} (hfg : ∀ x y, G.Adj x y → f x y ≤ g x y) :
    eSum G f ≤ eSum G g :=
  sum_le_sum fun x _ => sum_le_sum fun y hy => hfg x y ((mem_nbhd G).1 hy)

theorem eSum_nonneg {f : V → V → ℝ} (hf : ∀ x y, G.Adj x y → 0 ≤ f x y) : 0 ≤ eSum G f := by
  have := eSum_mono (G := G) (f := fun _ _ => (0 : ℝ)) (g := f) hf
  simpa [eSum] using this

/-- A single edge term is at most the sum of squares. -/
theorem sq_le_eSum {f : V → V → ℝ} {x y : V} (hxy : G.Adj x y) :
    f x y ^ 2 ≤ eSum G fun a b => f a b ^ 2 := by
  unfold eSum
  have h1 : f x y ^ 2 ≤ ∑ b ∈ nbhd G x, f x b ^ 2 :=
    single_le_sum (f := fun b => f x b ^ 2) (fun _ _ => sq_nonneg _) ((mem_nbhd G).2 hxy)
  exact h1.trans (single_le_sum (f := fun a => ∑ b ∈ nbhd G a, f a b ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x))

/-! ### Self-adjointness and the row sums -/

theorem Kop_eq_sum (f : V → V → ℝ) (x y : V) :
    Kop G n d f x y = (n : ℝ) / (d : ℝ) ^ 3 *
      ∑ z, ∑ w, adjM G x z * adjM G y w * adjM G z w * f z w := by
  unfold Kop
  congr 1
  rw [sum_nbhd_adjM]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_nbhd_adjM, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  unfold adjM
  split_ifs <;> ring

theorem sum_four_comm (F : V → V → V → V → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ z, ∑ w, ∑ x, ∑ y, F x y z w := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, F x y z w = ∑ x, ∑ z, ∑ y, ∑ w, F x y z w :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ x, ∑ y, ∑ w, F x y z w := sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, F x y z w :=
        sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ y, F x y z w := sum_congr rfl fun z _ => sum_comm

theorem eSum_Kop_mul_eq (f g : V → V → ℝ) :
    eSum G (fun x y => Kop G n d f x y * g x y) = (n : ℝ) / (d : ℝ) ^ 3 *
      ∑ x, ∑ y, ∑ z, ∑ w, adjM G x y * adjM G x z * adjM G y w * adjM G z w * f z w * g x y := by
  unfold eSum
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_nbhd_adjM, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  beta_reduce
  rw [Kop_eq_sum, mul_sum, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, sum_mul, mul_sum, mul_sum]
  exact sum_congr rfl fun w _ => by ring

/-- **Self-adjointness** of `𝒦` on edges. -/
theorem eSum_Kop_mul (f g : V → V → ℝ) :
    eSum G (fun x y => Kop G n d f x y * g x y) = eSum G (fun x y => f x y * Kop G n d g x y) := by
  have e2 : eSum G (fun x y => f x y * Kop G n d g x y) =
      eSum G (fun x y => Kop G n d g x y * f x y) := by
    unfold eSum; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e2, eSum_Kop_mul_eq, eSum_Kop_mul_eq, sum_four_comm]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => ?_
  rw [adjM_comm z x, adjM_comm w y]
  ring

/-- `|N(a) ∩ N(y)| = μ + (d - μ)[a = y] + (λ - μ)[a ~ y]`. -/
theorem card_inter_formula (h : G.IsSRGWith n d ℓ μ) (a y : V) :
    (#(nbhd G a ∩ nbhd G y) : ℝ) = μ + (if a = y then (d : ℝ) - μ else 0) +
      (if G.Adj a y then (ℓ : ℝ) - μ else 0) := by
  by_cases hay : a = y
  · subst hay
    rw [inter_self, card_nbhd h, ite_eq_left rfl, ite_eq_right (G.irrefl)]; ring
  · rw [ite_eq_right hay]
    by_cases hadj : G.Adj a y
    · rw [card_inter_of_adj h hadj, ite_eq_left hadj]; ring
    · rw [card_inter_of_not_adj h hay hadj, ite_eq_right hadj]; ring

/-- The constant row sum of `𝒦` on edges. -/
noncomputable def cK (n d ℓ μ : ℕ) : ℝ :=
  (n : ℝ) / (d : ℝ) ^ 3 * ((d : ℝ) * μ + ((d : ℝ) - μ) + ((ℓ : ℝ) - μ) * ℓ)

theorem eST_adj (h : G.IsSRGWith n d ℓ μ) {x y : V} (hxy : G.Adj x y) :
    (eST G (nbhd G x) (nbhd G y) : ℝ) = (d : ℝ) * μ + ((d : ℝ) - μ) + ((ℓ : ℝ) - μ) * ℓ := by
  rw [eST_nbhd_eq]
  push_cast
  simp_rw [card_inter_formula h]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul]
  rw [sum_ite_eq' (nbhd G x) y, ite_eq_left ((mem_nbhd G).2 hxy)]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e : (nbhd G x).filter (fun a => G.Adj a y) = nbhd G x ∩ nbhd G y := by
    ext a; simp [mem_nbhd, G.adj_comm]
  rw [e, card_inter_of_adj h hxy]
  ring

theorem Kop_one_adj (h : G.IsSRGWith n d ℓ μ) {x y : V} (hxy : G.Adj x y) :
    Kop G n d (fun _ _ => 1) x y = cK n d ℓ μ := by
  rw [Kop_const, eST_adj h hxy, one_mul, cK]

theorem eSum_Kop (h : G.IsSRGWith n d ℓ μ) (f : V → V → ℝ) :
    eSum G (Kop G n d f) = cK n d ℓ μ * eSum G f := by
  have := eSum_Kop_mul (G := G) (n := n) (d := d) f (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this, ← eSum_smul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y hy => by
    show f x y * Kop G n d (fun _ _ => 1) x y = cK n d ℓ μ * f x y
    rw [Kop_one_adj h ((mem_nbhd G).1 hy)]; ring

theorem cK_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {x y : V} (hxy : G.Adj x y) : cK n d ℓ μ ≤ 3 + 4 * C₀ ^ 2 := by
  have := Kop_le_sup (G := G) h hP hn hd (f := fun _ _ => 1) zero_le_one (fun _ _ _ => le_rfl)
    (G.ne_of_adj hxy)
  rwa [Kop_one_adj h hxy, mul_one] at this

theorem cK_nonneg (h : G.IsSRGWith n d ℓ μ) {x y : V} (hxy : G.Adj x y) : 0 ≤ cK n d ℓ μ := by
  rw [← Kop_one_adj h hxy]
  exact Kop_nonneg (fun _ _ _ => zero_le_one) x y

/-! ### The contraction -/

variable (G) in
/-- `S v = P v - v̄`. -/
noncomputable def Sop (n d : ℕ) (v : V → ℝ) (x : V) : ℝ := Pop G d v x - (∑ z, v z) / n

theorem Sop_sq_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (v : V → ℝ) : ∑ x, Sop G n d v x ^ 2 ≤ (1 / m ^ 2) * ∑ x, v x ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (∑ z, v z) / n := ⟨_, rfl⟩
  set w : V → ℝ := fun z => v z - c with hw
  have hw0 : ∑ z, w z = 0 := by
    simp only [hw, sum_sub_distrib, sum_const, card_univ, h.card, nsmul_eq_mul, hc]
    field_simp; ring
  have hPv : ∀ x, Sop G n d v x = ∑ y ∈ nbhd G x, w y / d := by
    intro x
    have e1 : v = fun z => w z + c := by ext z; simp [hw]
    have := congrFun (Pop_add_const h hd w c) x
    rw [← e1] at this
    unfold Sop
    rw [this, ← hc]
    simp [Pop]
  simp_rw [hPv]
  refine (hP.s1 w hw0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e2 : ∑ z, w z ^ 2 = ∑ z, v z ^ 2 - n * c ^ 2 := by
    simp only [hw, sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, h.card,
      nsmul_eq_mul, ← sum_mul, ← mul_sum, hc]
    field_simp; ring
  have : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
  linarith

theorem Sop_add (v w : V → ℝ) (x : V) :
    Sop G n d (fun z => v z + w z) x = Sop G n d v x + Sop G n d w x := by
  simp only [Sop, Pop, add_div, sum_add_distrib]
  ring

theorem Sop_div (v : V → ℝ) (c : ℝ) (x : V) :
    Sop G n d (fun z => v z / c) x = Sop G n d v x / c := by
  have e1 : ∑ y ∈ nbhd G x, v y / c / d = (∑ y ∈ nbhd G x, v y / d) / c := by
    rw [sum_div]; exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ z, v z / c = (∑ z, v z) / c := by rw [sum_div]
  simp only [Sop, Pop]
  rw [e1, e2]
  ring

/-- `(1/d²) ∑_{z ∈ N(x), w ∈ N(y)} Z(z,w) = (Sc)(y)/n + (Sr)(x)/n + (S(S Z)ᵀ)(x,y)` if the total
of `Z` vanishes. -/
theorem PZP_decomp (Z : V → V → ℝ) (hZ : ∑ z, ∑ w, Z z w = 0) (x y : V) :
    (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Z z w) / (d : ℝ) ^ 2 =
      Sop G n d (fun w => ∑ z, Z z w) y / n + Sop G n d (fun z => ∑ w, Z z w) x / n +
        Sop G n d (fun z => Sop G n d (Z z) y) x := by
  have e1 : (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Z z w) / (d : ℝ) ^ 2 =
      Pop G d (fun z => Pop G d (Z z) y) x := by
    unfold Pop
    rw [sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [sq, ← div_div, sum_div, sum_div]
  rw [e1]
  have e2 : Pop G d (fun z => Pop G d (Z z) y) x =
      (∑ z, Pop G d (Z z) y) / n + Sop G n d (fun z => Pop G d (Z z) y) x := by
    unfold Sop; ring
  rw [e2]
  have e3 : ∑ z, Pop G d (Z z) y = Sop G n d (fun w => ∑ z, Z z w) y := by
    unfold Sop Pop
    have : (∑ w, ∑ z, Z z w) = 0 := by rw [sum_comm]; exact hZ
    rw [this, zero_div, sub_zero, sum_comm]
    exact sum_congr rfl fun w _ => by rw [sum_div]
  rw [e3]
  have e4 : (fun z => Pop G d (Z z) y) = fun z => (∑ w, Z z w) / n + Sop G n d (Z z) y := by
    ext z; unfold Sop; ring
  rw [e4, Sop_add, Sop_div]
  ring

theorem sum_sq_nbhd_le' (h : G.IsSRGWith n d ℓ μ) (f : V → V → ℝ) :
    ∑ z, (∑ w ∈ nbhd G z, f z w) ^ 2 ≤ d * eSum G (fun a b => f a b ^ 2) := by
  unfold eSum
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have := sq_sum_le_card_mul_sum_sq (s := nbhd G z) (f := fun w => f z w)
  rwa [card_nbhd h] at this

/-- **`(12.3)`**: `‖𝒦f‖² ≤ ((6 + 3C₀²R²)/m²)‖f‖²` on edges for `f` of mean zero. -/
theorem Kop_sq_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (f : V → V → ℝ) (hf : eSum G f = 0) :
    eSum G (fun x y => Kop G n d f x y ^ 2) ≤
      (6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2 * eSum G (fun x y => f x y ^ 2) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by linarith
  set F2 := eSum G (fun a b => f a b ^ 2) with hF2
  have hF20 : 0 ≤ F2 := eSum_nonneg fun _ _ _ => sq_nonneg _
  set Z : V → V → ℝ := fun z w => if G.Adj z w then f z w else 0 with hZdef
  have hrow : ∀ z, ∑ w, Z z w = ∑ w ∈ nbhd G z, f z w := fun z => by
    rw [sum_nbhd_adjM]; exact sum_congr rfl fun w _ => by by_cases hzw : G.Adj z w <;> simp [hZdef, adjM, hzw]
  have hcol : ∀ w, ∑ z, Z z w = ∑ z ∈ nbhd G w, f z w := fun w => by
    rw [sum_nbhd_adjM]
    exact sum_congr rfl fun z _ => by
      by_cases hzw : G.Adj z w
      · simp [hZdef, adjM, hzw, hzw.symm]
      · have hwz : ¬ G.Adj w z := fun h' => hzw h'.symm
        simp [hZdef, adjM, hzw, hwz]
  have hZ0 : ∑ z, ∑ w, Z z w = 0 := by simp_rw [hrow]; exact hf
  have hZ2 : ∑ z, ∑ w, Z z w ^ 2 = F2 := by
    rw [hF2]; unfold eSum
    refine sum_congr rfl fun z _ => ?_
    rw [sum_nbhd_adjM]
    exact sum_congr rfl fun w _ => by by_cases hzw : G.Adj z w <;> simp [hZdef, adjM, hzw]
  -- the three parts
  set a : V → ℝ := fun y => Sop G n d (fun w => ∑ z, Z z w) y / n with ha
  set b : V → ℝ := fun x => Sop G n d (fun z => ∑ w, Z z w) x / n with hb
  set W : V → V → ℝ := fun x y => Sop G n d (fun z => Sop G n d (Z z) y) x with hW
  have hK : ∀ x y, Kop G n d f x y = (n : ℝ) / d * (a y + b x + W x y) := by
    intro x y
    have e1 := PZP_decomp (G := G) (n := n) (d := d) Z hZ0 x y
    have e2 : Kop G n d f x y = (n : ℝ) / d * ((∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, Z z w) /
        (d : ℝ) ^ 2) := by
      unfold Kop
      simp only [hZdef]
      field_simp
    rw [e2, e1]
  -- bounds for the parts
  have hcolsq : ∑ w, (∑ z, Z z w) ^ 2 ≤ d * F2 := by
    simp_rw [hcol]
    have := sum_sq_nbhd_le' h (fun w z => f z w)
    refine this.trans (le_of_eq ?_)
    rw [hF2, eSum_swap (G := G) (fun a b => f b a ^ 2)]
    rfl
  have hrowsq : ∑ z, (∑ w, Z z w) ^ 2 ≤ d * F2 := by
    simp_rw [hrow]; exact sum_sq_nbhd_le' h f
  have hA : eSum G (fun x y => a y ^ 2) ≤ (d : ℝ) ^ 2 / (n ^ 2 * m ^ 2) * F2 := by
    rw [eSum_swap]
    have e : ∀ y, ∑ x ∈ nbhd G y, a y ^ 2 = d * a y ^ 2 := fun y => by
      rw [sum_const, card_nbhd h, nsmul_eq_mul]
    simp_rw [e]
    rw [← mul_sum]
    have h1 := Sop_sq_le h hP hn hd (fun w => ∑ z, Z z w)
    have e2 : ∑ y, a y ^ 2 = (∑ y, Sop G n d (fun w => ∑ z, Z z w) y ^ 2) / n ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun y _ => by rw [ha]; ring
    rw [e2]
    calc (d : ℝ) * ((∑ y, Sop G n d (fun w => ∑ z, Z z w) y ^ 2) / n ^ 2) ≤
          d * ((1 / m ^ 2) * (d * F2) / n ^ 2) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hcolsq (by positivity))
      _ = (d : ℝ) ^ 2 / (n ^ 2 * m ^ 2) * F2 := by field_simp
  have hB : eSum G (fun x y => b x ^ 2) ≤ (d : ℝ) ^ 2 / (n ^ 2 * m ^ 2) * F2 := by
    unfold eSum
    have e : ∀ x, ∑ y ∈ nbhd G x, b x ^ 2 = d * b x ^ 2 := fun x => by
      rw [sum_const, card_nbhd h, nsmul_eq_mul]
    simp_rw [e]
    rw [← mul_sum]
    have h1 := Sop_sq_le h hP hn hd (fun z => ∑ w, Z z w)
    have e2 : ∑ x, b x ^ 2 = (∑ x, Sop G n d (fun z => ∑ w, Z z w) x ^ 2) / n ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun x _ => by rw [hb]; ring
    rw [e2]
    calc (d : ℝ) * ((∑ x, Sop G n d (fun z => ∑ w, Z z w) x ^ 2) / n ^ 2) ≤
          d * ((1 / m ^ 2) * (d * F2) / n ^ 2) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hrowsq (by positivity))
      _ = (d : ℝ) ^ 2 / (n ^ 2 * m ^ 2) * F2 := by field_simp
  have hWb : eSum G (fun x y => W x y ^ 2) ≤ 1 / m ^ 4 * F2 := by
    have h1 : eSum G (fun x y => W x y ^ 2) ≤ ∑ x, ∑ y, W x y ^ 2 :=
      sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sq_nonneg _
    refine h1.trans ?_
    rw [sum_comm]
    have h2 : ∀ y, ∑ x, W x y ^ 2 ≤ (1 / m ^ 2) * ∑ z, Sop G n d (Z z) y ^ 2 := fun y =>
      Sop_sq_le h hP hn hd (fun z => Sop G n d (Z z) y)
    refine (sum_le_sum fun y _ => h2 y).trans ?_
    rw [← mul_sum, sum_comm]
    have h3 : ∀ z, ∑ y, Sop G n d (Z z) y ^ 2 ≤ (1 / m ^ 2) * ∑ w, Z z w ^ 2 := fun z =>
      Sop_sq_le h hP hn hd (Z z)
    have h4 := sum_le_sum fun z (_ : z ∈ univ) => h3 z
    rw [← mul_sum, hZ2] at h4
    calc (1 / m ^ 2) * ∑ z, ∑ y, Sop G n d (Z z) y ^ 2 ≤ (1 / m ^ 2) * ((1 / m ^ 2) * F2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1 / m ^ 4 * F2 := by ring
  -- combine
  have hsq : ∀ x y, Kop G n d f x y ^ 2 ≤
      3 * ((n : ℝ) / d) ^ 2 * (a y ^ 2 + b x ^ 2 + W x y ^ 2) := by
    intro x y
    rw [hK]
    have : (a y + b x + W x y) ^ 2 ≤ 3 * (a y ^ 2 + b x ^ 2 + W x y ^ 2) := by
      nlinarith [sq_nonneg (a y - b x), sq_nonneg (a y - W x y), sq_nonneg (b x - W x y)]
    calc ((n : ℝ) / d * (a y + b x + W x y)) ^ 2 = ((n : ℝ) / d) ^ 2 * (a y + b x + W x y) ^ 2 := by
          ring
      _ ≤ ((n : ℝ) / d) ^ 2 * (3 * (a y ^ 2 + b x ^ 2 + W x y ^ 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 3 * ((n : ℝ) / d) ^ 2 * (a y ^ 2 + b x ^ 2 + W x y ^ 2) := by ring
  have h1 := eSum_mono (G := G) fun x y _ => hsq x y
  rw [eSum_smul, eSum_add, eSum_add] at h1
  refine h1.trans ?_
  have hsum : eSum G (fun x y => a y ^ 2) + eSum G (fun x y => b x ^ 2) +
      eSum G (fun x y => W x y ^ 2) ≤
      (2 * ((d : ℝ) ^ 2 / (n ^ 2 * m ^ 2)) + 1 / m ^ 4) * F2 := by
    have := add_le_add (add_le_add hA hB) hWb
    linarith
  have hnd : (n : ℝ) / (d * m) ≤ C₀ * R := by
    have h1 := hP.s3_lo
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hP.R_ge
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    have e : (d : ℝ) / n * m * R * C₀ = (C₀ * R * (d * m)) / n := by field_simp
    rw [e, le_div_iff₀ hnR] at h1
    linarith
  have hfin : 3 * ((n : ℝ) / d) ^ 2 * (2 * ((d : ℝ) ^ 2 / (n ^ 2 * m ^ 2)) + 1 / m ^ 4) ≤
      (6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2 := by
    have e : 3 * ((n : ℝ) / d) ^ 2 * (2 * ((d : ℝ) ^ 2 / (n ^ 2 * m ^ 2)) + 1 / m ^ 4) =
        (6 + 3 * ((n : ℝ) / (d * m)) ^ 2) / m ^ 2 := by
      field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 : 0 ≤ (n : ℝ) / (d * m) := by positivity
    have h1 : ((n : ℝ) / (d * m)) ^ 2 ≤ (C₀ * R) ^ 2 := pow_le_pow_left₀ h0 hnd 2
    have e2 : (C₀ * R) ^ 2 = C₀ ^ 2 * R ^ 2 := by ring
    linarith
  calc 3 * ((n : ℝ) / d) ^ 2 * (eSum G (fun x y => a y ^ 2) + eSum G (fun x y => b x ^ 2) +
        eSum G (fun x y => W x y ^ 2)) ≤
        3 * ((n : ℝ) / d) ^ 2 * ((2 * ((d : ℝ) ^ 2 / (n ^ 2 * m ^ 2)) + 1 / m ^ 4) * F2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 * ((n : ℝ) / d) ^ 2 * (2 * ((d : ℝ) ^ 2 / (n ^ 2 * m ^ 2)) + 1 / m ^ 4)) * F2 := by
        ring
    _ ≤ (6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2 * F2 := mul_le_mul_of_nonneg_right hfin hF20

/-! ### Iterating -/

variable (G) in
/-- `𝒦^k f`. -/
noncomputable def Kpow (n d : ℕ) : ℕ → (V → V → ℝ) → V → V → ℝ
  | 0, f => f
  | k + 1, f => Kop G n d (Kpow n d k f)

theorem Kpow_succ (k : ℕ) (f : V → V → ℝ) : Kpow G n d (k + 1) f = Kop G n d (Kpow G n d k f) :=
  rfl

theorem eSum_Kpow (h : G.IsSRGWith n d ℓ μ) (k : ℕ) (f : V → V → ℝ) :
    eSum G (Kpow G n d k f) = cK n d ℓ μ ^ k * eSum G f := by
  induction k with
  | zero => simp [Kpow]
  | succ k ih => rw [Kpow_succ, eSum_Kop h, ih, pow_succ]; ring

theorem Kpow_sq_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (f : V → V → ℝ) (hf : eSum G f = 0) (k : ℕ) :
    eSum G (fun x y => Kpow G n d k f x y ^ 2) ≤
      ((6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2) ^ k * eSum G (fun x y => f x y ^ 2) := by
  induction k with
  | zero => simp [Kpow]
  | succ k ih =>
    rw [Kpow_succ]
    have h0 : eSum G (Kpow G n d k f) = 0 := by rw [eSum_Kpow h, hf, mul_zero]
    calc eSum G (fun x y => Kop G n d (Kpow G n d k f) x y ^ 2) ≤
          (6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2 * eSum G (fun x y => Kpow G n d k f x y ^ 2) :=
          Kop_sq_le h hP hn hd _ h0
      _ ≤ (6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2 *
          (((6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2) ^ k * eSum G (fun x y => f x y ^ 2)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Adding a constant: `𝒦^k (f + c) = 𝒦^k f + c_K^k c` on edges. -/
theorem Kpow_add_const (h : G.IsSRGWith n d ℓ μ) (k : ℕ) (f : V → V → ℝ) (c : ℝ) {x y : V}
    (hxy : G.Adj x y) :
    Kpow G n d k (fun a b => f a b + c) x y = Kpow G n d k f x y + cK n d ℓ μ ^ k * c := by
  induction k generalizing x y with
  | zero => simp [Kpow]
  | succ k ih =>
    have hc1 : (n : ℝ) / (d : ℝ) ^ 3 * eST G (nbhd G x) (nbhd G y) = cK n d ℓ μ := by
      have := Kop_one_adj (n := n) (d := d) h hxy
      rw [Kop_const, one_mul] at this
      exact this
    rw [Kpow_succ, Kpow_succ]
    rw [Kop_congr (g := fun a b => Kpow G n d k f a b + cK n d ℓ μ ^ k * c)
      (fun a b hab => ih hab), Kop_add, Kop_const, hc1, pow_succ]
    ring

/-- **Mixing**: on edges, `(𝒦^k g - c_K^k ḡ)² ≤ ε^{2k} ‖g‖²` with `ḡ` the mean over edges. -/
theorem Kpow_dev_sq (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (g : V → V → ℝ) (k : ℕ) {x y : V} (hxy : G.Adj x y) :
    (Kpow G n d k g x y - cK n d ℓ μ ^ k * (eSum G g / (n * d))) ^ 2 ≤
      ((6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2) ^ k * eSum G (fun a b => g a b ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c := eSum G g / (n * d) with hc
  set g₀ : V → V → ℝ := fun a b => g a b - c with hg₀
  have hg0 : eSum G g₀ = 0 := by
    have : eSum G g₀ = eSum G g + eSum G (fun _ _ => -c) := by
      rw [← eSum_add]; rfl
    rw [this, eSum_const h, hc]
    field_simp; ring
  have e1 : Kpow G n d k g x y = Kpow G n d k g₀ x y + cK n d ℓ μ ^ k * c := by
    rw [← Kpow_add_const h k g₀ c hxy]
    congr 1
    ext a b; simp [hg₀]
  rw [e1, add_sub_cancel_right]
  refine (sq_le_eSum hxy).trans ((Kpow_sq_le h hP hn hd g₀ hg0 k).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- `‖g - ḡ‖² ≤ ‖g‖²`
  have e2 : eSum G (fun a b => g₀ a b ^ 2) =
      eSum G (fun a b => g a b ^ 2) - c ^ 2 * (n * d) := by
    have : eSum G (fun a b => g₀ a b ^ 2) = eSum G (fun a b => g a b ^ 2) +
        (-2 * c) * eSum G g + eSum G (fun _ _ => c ^ 2) := by
      rw [← eSum_smul, ← eSum_add, ← eSum_add]
      unfold eSum
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp [hg₀]; ring
    rw [this, eSum_const h]
    have e3 : eSum G g = c * (n * d) := by rw [hc]; field_simp
    rw [e3]; ring
  rw [e2]
  have : 0 ≤ c ^ 2 * (n * d) := by positivity
  linarith

end WLUpper
