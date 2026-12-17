/-
# The one-step construction: the final factor and the admissible distribution

`F*` is the union of `J` independent copies of `F = N(U)` (`unionCopies`), with reference
density `σ = Jτ`. For `J ≥ Q` (the pair ratio of `F`) and `JPτ ≤ 1`:

* `Pr(x ∈ F*) ≥ (c/2)σ` on `Ω` and `≤ Pσ` everywhere;
* `Pr(x, y ∈ F*) ≤ σ²(10 + ξ(x,y))`, where `ξ = P²` if `x` or `y` lies in the exceptional set
  `{Pr(x ∈ F) > 3τ}` (at most `2Pn/m²` vertices) and `ξ = 0` otherwise.

`oneFinal` combines this with the chain (`oneChain`) at the scale `v* = δ(n/d)²/(dσ²)` and
Lemma 10.9 (`finish`).
-/
import SRGLogUpperBound.Sparse.OneStepChain

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The exceptional set of a factor: `Pr(x ∈ F) > 3τ`. -/
noncomputable def excSet (F : FDist (St V)) (τ : ℝ) : Finset V :=
  univ.filter fun x => 3 * τ < incl F x

/-- The error term of the union of copies. -/
noncomputable def xiExc (E : Finset V) (P : ℝ) (x y : V) : ℝ :=
  if x ∈ E ∨ y ∈ E then P ^ 2 else 0

omit [Fintype V] in
theorem xiExc_nonneg (E : Finset V) (P : ℝ) (x y : V) : 0 ≤ xiExc E P x y := by
  unfold xiExc; split_ifs <;> positivity

theorem sum_ind_const (E : Finset V) (c : ℝ) :
    ∑ x : V, (if x ∈ E then c else 0) = #E * c := by
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
theorem sum_adj_const (h : G.IsSRGWith n d ℓ μ) (x : V) (c : ℝ) :
    ∑ y : V, (if G.Adj x y then c else 0) = d * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := card_nbhd h x
  unfold nbhd at this
  rw [this]

omit [DecidableEq V] in
theorem sum_adj_const' (h : G.IsSRGWith n d ℓ μ) (y : V) (c : ℝ) :
    ∑ x : V, (if G.Adj x y then c else 0) = d * c := by
  rw [← sum_adj_const h y c]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl

theorem sum_xiExc_le (E : Finset V) (P : ℝ) :
    ∑ x : V, ∑ y : V, xiExc E P x y ≤ 2 * #E * Fintype.card V * P ^ 2 := by
  have h : ∀ x y : V, xiExc E P x y ≤ (if x ∈ E then P ^ 2 else 0) + (if y ∈ E then P ^ 2 else 0) :=
    fun x y => by
      unfold xiExc
      by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]; positivity
  calc ∑ x : V, ∑ y : V, xiExc E P x y ≤
        ∑ x : V, ∑ y : V, ((if x ∈ E then P ^ 2 else 0) + (if y ∈ E then P ^ 2 else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
    _ = ∑ x : V, (Fintype.card V * (if x ∈ E then P ^ 2 else 0) + #E * P ^ 2) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ind_const]
    _ = 2 * #E * Fintype.card V * P ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, sum_ind_const, sum_const, card_univ, nsmul_eq_mul]
        ring

theorem sum_adj_xiExc_le (h : G.IsSRGWith n d ℓ μ) (E : Finset V) (P : ℝ) :
    ∑ x : V, ∑ y : V, (if G.Adj x y then xiExc E P x y else 0) ≤ 2 * #E * d * P ^ 2 := by
  set A : V → V → ℝ := fun x y => if x ∈ E then (if G.Adj x y then P ^ 2 else 0) else 0
  set B : V → V → ℝ := fun x y => if y ∈ E then (if G.Adj x y then P ^ 2 else 0) else 0
  have h1 : ∀ x y : V, (if G.Adj x y then xiExc E P x y else 0) ≤ A x y + B x y :=
    fun x y => by
      simp only [A, B]
      unfold xiExc
      by_cases ha : G.Adj x y <;> by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
        simp [ha, hx, hy]; positivity
  have hA : ∀ x, ∑ y : V, A x y = if x ∈ E then d * P ^ 2 else 0 := fun x => by
    simp only [A]
    by_cases hx : x ∈ E
    · simp only [hx, ite_true]; exact sum_adj_const h x _
    · simp [hx]
  have hB : ∀ y, ∑ x : V, B x y = if y ∈ E then d * P ^ 2 else 0 := fun y => by
    simp only [B]
    by_cases hy : y ∈ E
    · simp only [hy, ite_true]; exact sum_adj_const' h y _
    · simp [hy]
  calc ∑ x : V, ∑ y : V, (if G.Adj x y then xiExc E P x y else 0) ≤
        ∑ x : V, ∑ y : V, (A x y + B x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = ∑ x : V, ∑ y : V, A x y + ∑ y : V, ∑ x : V, B x y := by
        rw [← sum_comm (f := B)]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => sum_add_distrib
    _ = 2 * #E * d * P ^ 2 := by
        simp only [hA, hB, sum_ind_const]
        ring

section Final

variable [Nonempty V]

set_option maxHeartbeats 2000000 in
/-- **The one-step construction** (Section 10.5): from a factor `F = N(U)` with `O(1)` defining
vertices, the union `F*` of `J` copies and a good set at the scale `v*` give a `δ`-admissible
distribution. -/
theorem oneFinal (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (hn2 : 2 ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V}
    {c c₁ P Q δ vs : ℝ} {b J : ℕ} (hF : FactorOK G n d D u Ω c P Q b)
    (hpair : ∀ x y, x ≠ y → incl2 (D.map (nbhdPair G)) x y ≤ Q * (d * u / n) ^ 2)
    (hExc : (#(excSet (D.map (nbhdPair G)) (d * u / n)) : ℝ) ≤ 2 * P * n / m ^ 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcA : c ≤ finA c₁ C₀) (hcc : c ≤ c₁) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hP1 : 1 ≤ P) (hQk : cseq c 2 ≤ Q) (hQJ : Q ≤ J)
    (hJτ : J * P * (d * u / n) ≤ 1) (hτ1 : d * u / n ≤ 1) (hδ : 0 < δ) (hm4 : 4 ≤ m)
    (hvs : vs = δ * ((n : ℝ) / d) ^ 2 / (d * (J * (d * u / n)) ^ 2))
    (hdvs : d * vs / n ≤ 1) (hmdv : 1 ≤ m * (d * vs / n))
    (hH3 : (20 + 2 * C₀) * (n * (P ^ 3) ^ 2) ≤ d * vs * m ^ ((1 : ℝ) / 4))
    (hH4 : 1 * (20 + 2 * C₀) * (P ^ 3) ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2)
    (hK : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀ * Real.log n ≤ m)
    {f₀ : ℝ} (hf₀ : 432 ≤ f₀) (hβ : 1 < f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 2)
    (hI : Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 3 < 1)
    (hst1 : d * u / n * vs ≤ f₀ * d * (d * u / n) ^ 3) (hst2 : f₀ * d * (d * u / n) ^ 3 ≤ vs)
    (N1 : 1 ≤ d * u / n * vs)
    (N2 : 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (N3 : (2 * P / cseq c 3 ^ 2) ^ 3 *
      (4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * (d * u / n * vs) / n))) ≤ 1 / 18)
    (N4 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * u / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * (d * u / n * vs))))) + 2 * (R * ((Q / cseq c 3) ^ 3 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (N5 : 9 / (d * u / n * vs) + 41 * R * ((Q / cseq c 3) ^ 3 *
      (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))) +
      81 / 4 * (R * nuK C₀ / m) * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n * vs) +
        (Q / cseq c 3) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 3 +
          (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 / m)) ≤ 1 / 2) :
    ∃ Dd : Distr V, AdmDistr G n d δ (prodC 2 (finA (c / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀)
      (1 / 4) m R Dd ∧ ∀ T, 0 < Dd.w T → ∃ S' : Finset V,
        (#S' : ℝ) ≤ (-Real.log (d * u / n) + 2) *
          (3 * b + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊) +
          2 * (J * b) ∧ Vis G S' T := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (cseq_pos hc 2) hQk
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le hQ0 hQJ
  have hJ : (1 : ℝ) ≤ J := by
    have : 0 < J := by exact_mod_cast hJ0
    exact_mod_cast this
  set σ : ℝ := J * τ with hσdef
  have hσ0 : 0 < σ := by positivity
  set F := D.map (nbhdPair G) with hFdef
  set Fs := unionCopies F J with hFs
  set E := excSet F τ with hE
  have hP0 : 0 < P := by linarith
  have hH1 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP1
  have hvs0 : 0 < vs := by rw [hvs]; positivity
  -- the final factor
  have hlo : ∀ x ∈ Ω, c / 2 * σ ≤ incl Fs x := by
    intro x hx
    have h1 := incl_unionCopies_ge F J x
    have hp1 : c * τ ≤ incl F x := hF.lo x hx
    have hp2 : incl F x ≤ P * τ := hF.hi x
    have hJp : (J : ℝ) * incl F x ≤ 1 := by
      calc (J : ℝ) * incl F x ≤ J * (P * τ) := by gcongr
        _ = J * P * τ := by ring
        _ ≤ 1 := hJτ
    have hJp0 : 0 ≤ (J : ℝ) * incl F x := mul_nonneg hJ0.le (incl_nonneg F x)
    have h2 : (J : ℝ) * incl F x / 2 ≤ J * incl F x - (J * incl F x) ^ 2 / 2 := by nlinarith
    calc c / 2 * σ = J * (c * τ) / 2 := by rw [hσdef]; ring
      _ ≤ J * incl F x / 2 := by gcongr
      _ ≤ incl Fs x := h2.trans h1
  have hhi : ∀ x, incl Fs x ≤ P ^ 3 * σ := by
    intro x
    calc incl Fs x ≤ J * incl F x := incl_unionCopies_le F J x
      _ ≤ J * (P * τ) := by gcongr; exact hF.hi x
      _ = P * σ := by rw [hσdef]; ring
      _ ≤ P ^ 3 * σ := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have hξL : ∀ x y, xiExc E P x y ≤ P ^ 3 := fun x y => by
    unfold xiExc
    split_ifs
    · exact pow_le_pow_right₀ hP1 (by norm_num)
    · positivity
  have hcard : (Fintype.card V : ℝ) = n := by rw [h.card]
  have hξ1 : ∑ x, ∑ y, xiExc E P x y ≤ (n : ℝ) ^ 2 * P ^ 3 / m := by
    refine (sum_xiExc_le E P).trans ?_
    rw [hcard]
    calc 2 * (#E : ℝ) * n * P ^ 2 ≤ 2 * (2 * P * n / m ^ 2) * n * P ^ 2 := by gcongr
      _ = 4 / m * ((n : ℝ) ^ 2 * P ^ 3 / m) := by field_simp; ring
      _ ≤ 1 * ((n : ℝ) ^ 2 * P ^ 3 / m) := by
          gcongr
          rw [div_le_one hm0]; exact hm4
      _ = _ := one_mul _
  have hξ2 : ∑ x, ∑ y, (if G.Adj x y then xiExc E P x y else 0) ≤ n * d * P ^ 3 / m := by
    refine (sum_adj_xiExc_le h E P).trans ?_
    calc 2 * (#E : ℝ) * d * P ^ 2 ≤ 2 * (2 * P * n / m ^ 2) * d * P ^ 2 := by gcongr
      _ = 4 / m * (n * d * P ^ 3 / m) := by field_simp; ring
      _ ≤ 1 * (n * d * P ^ 3 / m) := by
          gcongr
          rw [div_le_one hm0]; exact hm4
      _ = _ := one_mul _
  have hpairF : ∀ x y, x ≠ y → incl2 Fs x y ≤ σ ^ 2 * (10 + xiExc E P x y) := by
    intro x y hxy
    have h1 := incl2_unionCopies_le F J x y
    have h2 : (J : ℝ) * incl2 F x y ≤ σ ^ 2 := by
      calc (J : ℝ) * incl2 F x y ≤ J * (Q * τ ^ 2) := by gcongr; exact hpair x y hxy
        _ ≤ J * (J * τ ^ 2) := by gcongr
        _ = σ ^ 2 := by rw [hσdef]; ring
    have hpx := hF.hi x
    have hpy := hF.hi y
    have hp0x := incl_nonneg F x
    have hp0y := incl_nonneg F y
    have h3 : incl F x * incl F y ≤ τ ^ 2 * (9 + xiExc E P x y) := by
      unfold xiExc
      by_cases hxy' : x ∈ E ∨ y ∈ E
      · rw [ite_eq_left hxy']
        calc incl F x * incl F y ≤ (P * τ) * (P * τ) := mul_le_mul hpx hpy hp0y (by positivity)
          _ = τ ^ 2 * (0 + P ^ 2) := by ring
          _ ≤ τ ^ 2 * (9 + P ^ 2) := by gcongr; norm_num
      · rw [ite_eq_right hxy']
        push Not at hxy'
        have hx3 : incl F x ≤ 3 * τ := by
          by_contra hc'; push Not at hc'
          exact hxy'.1 (mem_filter.2 ⟨mem_univ _, hc'⟩)
        have hy3 : incl F y ≤ 3 * τ := by
          by_contra hc'; push Not at hc'
          exact hxy'.2 (mem_filter.2 ⟨mem_univ _, hc'⟩)
        calc incl F x * incl F y ≤ (3 * τ) * (3 * τ) := mul_le_mul hx3 hy3 hp0y (by positivity)
          _ = τ ^ 2 * (9 + 0) := by ring
    calc incl2 Fs x y ≤ J * incl2 F x y + (J : ℝ) ^ 2 * (incl F x * incl F y) := h1
      _ ≤ σ ^ 2 + (J : ℝ) ^ 2 * (τ ^ 2 * (9 + xiExc E P x y)) := by gcongr
      _ = σ ^ 2 * (10 + xiExc E P x y) := by rw [hσdef]; ring
  -- the set `W`
  obtain ⟨W, A, ⟨hv1, hv2, he, hB⟩, hV, hA⟩ := oneChain h hP hn hd hdn D hF hc hc1 hcA hcc hc₁
    hc₁1 hΩ hP1 hQk hτ1 hdvs hf₀ hβ hI hst1 hst2 N1 N2 N3 N4 N5
  have hdvσ : d * vs * σ ^ 2 = δ * ((n : ℝ) / d) ^ 2 := by
    rw [hvs, hσdef]; field_simp
  obtain ⟨Dd, hDd, hvis⟩ := finish h hP hn hd hn2 Fs (Ω := Ω) (c₁ := c / 2) (H := P ^ 3)
    (C₁ := 10) (σ := σ) (δ := δ) (v := vs) (c₅ := 1) (by positivity) (by linarith)
    (le_trans (by gcongr; linarith) hΩ) hH1 (by norm_num) hσ0 hδ le_rfl hlo hhi (xiExc E P)
    (xiExc_nonneg E P) hξL hξ1 hξ2 hpairF hvs0 (by rw [hdvσ, one_mul]) (by rw [hdvσ, one_mul])
    hdvs hmdv hH3 hH4 W hv1 hv2 he hB hK hlog hV
    (unionCopies_supp F J (b := b) hF.visF)
  refine ⟨Dd, hDd, fun T hT => ?_⟩
  obtain ⟨S', hS', hvS⟩ := hvis T hT
  refine ⟨S', ?_, hvS⟩
  have : (#S' : ℝ) ≤ #A + 2 * (J * b) := by exact_mod_cast hS'
  linarith

end Final

end WLUpper
