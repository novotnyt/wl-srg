/-
# Lemmas 10.8 and 10.9: the final intersection in the slow-growth case

* `badSet G n d Ω` — `B_Ω`, the vertices with fewer than `d|Ω|/(2n)` neighbours in `Ω`;
  `card_badSet_le`: `|B_Ω| ≤ 4n³/(m²|Ω|²)` by (S1′);
* `expand` — **Lemma 10.8**: if `v ≤ |V| ≤ 4v`, `e(V,V) ≤ mv`, `dv/n ≤ 1` and
  `|V ∩ B_Ω| ≤ |V|/2`, then `|N(V) ∩ Ω| ≥ c₁² dv/(16(20 + 2C₀))` (with `|Ω| ≥ c₁n`);
* `finish` — **Lemma 10.9**: `N(V) ∩ F*₁ ∩ F*₂` is admissible.
-/
import SRGLogUpperBound.Sparse.Product

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- `B_Ω`: the vertices with fewer than `d|Ω|/(2n)` neighbours in `Ω`. -/
noncomputable def badSet (n d : ℕ) (Ω : Finset V) : Finset V :=
  univ.filter fun x => (#(nbhd G x ∩ Ω) : ℝ) < d * #Ω / (2 * n)

/-- **Lemma 10.8**, first part: `|B_Ω| ≤ 4n³/(m²|Ω|²)`. -/
theorem card_badSet_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) {Ω : Finset V} (hΩ : Ω.Nonempty) :
    (#(badSet G n d Ω) : ℝ) ≤ 4 * (n : ℝ) ^ 3 / (m ^ 2 * (#Ω : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hm0 : 0 < m := by linarith
  have hΩ0 : (0 : ℝ) < #Ω := by exact_mod_cast hΩ.card_pos
  set c : ℝ := (#Ω : ℝ) / n
  set f : V → ℝ := fun y => (if y ∈ Ω then 1 else 0) - c
  have hf0 : ∑ y, f y = 0 := by
    simp only [f, sum_sub_distrib, sum_boole, sum_const, card_univ, h.card, nsmul_eq_mul]
    simp only [filter_mem_eq_inter, univ_inter, c]
    field_simp
    ring
  have hs1 := hP.s1 f hf0
  -- `∑ f² ≤ n`
  have hf2 : ∑ y, f y ^ 2 ≤ n := by
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := by
      rw [div_le_one hnR]
      have := card_le_univ Ω
      rw [h.card] at this
      exact_mod_cast this
    have : ∀ y, f y ^ 2 ≤ 1 := by
      intro y
      simp only [f]
      split_ifs <;> nlinarith
    calc ∑ y, f y ^ 2 ≤ ∑ _y : V, (1 : ℝ) := sum_le_sum fun y _ => this y
      _ = n := by simp [h.card]
  -- for `x ∈ B_Ω`, `(Pf)(x) < -c/2`
  have hPf : ∀ x ∈ badSet G n d Ω, (c / 2) ^ 2 ≤ (∑ y ∈ nbhd G x, f y / d) ^ 2 := by
    intro x hx
    have hx' := (mem_filter.1 hx).2
    have e : ∑ y ∈ nbhd G x, f y / d = (#(nbhd G x ∩ Ω) : ℝ) / d - c := by
      simp only [f, ← sum_div, sum_sub_distrib, sum_const, card_nbhd h, nsmul_eq_mul]
      rw [sum_boole, filter_mem_eq_inter]
      field_simp
    rw [e]
    have h1 : (#(nbhd G x ∩ Ω) : ℝ) / d < c / 2 := by
      rw [div_lt_iff₀ hdR]
      have : (d : ℝ) * #Ω / (2 * n) = c / 2 * d := by simp only [c]; field_simp
      linarith
    have h2 : (#(nbhd G x ∩ Ω) : ℝ) / d - c ≤ -(c / 2) := by linarith
    have h3 : 0 ≤ c / 2 := by positivity
    nlinarith
  have hsum : #(badSet G n d Ω) * (c / 2) ^ 2 ≤ (n : ℝ) / m ^ 2 := by
    calc (#(badSet G n d Ω) : ℝ) * (c / 2) ^ 2 = ∑ _x ∈ badSet G n d Ω, (c / 2) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ badSet G n d Ω, (∑ y ∈ nbhd G x, f y / d) ^ 2 := sum_le_sum hPf
      _ ≤ ∑ x, (∑ y ∈ nbhd G x, f y / d) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
      _ ≤ (1 / m ^ 2) * ∑ y, f y ^ 2 := hs1
      _ ≤ (1 / m ^ 2) * n := by gcongr
      _ = (n : ℝ) / m ^ 2 := by ring
  have hc2 : 0 < (c / 2) ^ 2 := by positivity
  rw [← le_div_iff₀ hc2] at hsum
  refine hsum.trans (le_of_eq ?_)
  simp only [c]
  field_simp
  ring

/-- **Lemma 10.8**: a set avoiding `B_Ω` expands into `Ω`. -/
theorem expand (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {Ω : Finset V} {c₁ v : ℝ} (hc₁ : 0 < c₁) (hΩ : c₁ * n ≤ #Ω) (W : Finset V)
    (hv : 0 < v) (hv1 : v ≤ #W) (hv2 : (#W : ℝ) ≤ 4 * v) (he : (eST G W W : ℝ) ≤ m * v)
    (hdv : d * v / n ≤ 1) (hB : (#(W ∩ badSet G n d Ω) : ℝ) ≤ #W / 2) :
    c₁ ^ 2 * d * v / (16 * (20 + 2 * C₀)) ≤ #(Ω ∩ nbhdSet G W) := by
  obtain ⟨hm1, hC₀, hRd, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  -- the good part of `W`
  set W' := W \ badSet G n d Ω
  have hW' : v / 2 ≤ #W' := by
    have h1 : (#W' : ℝ) + #(W ∩ badSet G n d Ω) = #W := by
      have := card_sdiff_add_card_inter W (badSet G n d Ω)
      exact_mod_cast this
    linarith
  -- incidences between `W` and `Ω`
  set k : V → ℝ := fun x => (#(nbhd G x ∩ W) : ℝ)
  have hinc : c₁ * d * v / 4 ≤ ∑ x ∈ Ω, k x := by
    have h1 : ∑ x ∈ Ω, k x = ∑ z ∈ W, (#(nbhd G z ∩ Ω) : ℝ) := by
      have := sum_card_inter_comm (G := G) Ω W
      simp only [k]
      exact_mod_cast this
    rw [h1]
    have h2 : ∑ z ∈ W', (#(nbhd G z ∩ Ω) : ℝ) ≤ ∑ z ∈ W, (#(nbhd G z ∩ Ω) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun z _ _ => Nat.cast_nonneg _
    have h3 : ∀ z ∈ W', c₁ * d / 2 ≤ (#(nbhd G z ∩ Ω) : ℝ) := by
      intro z hz
      have hz' : z ∉ badSet G n d Ω := (mem_sdiff.1 hz).2
      simp only [badSet, mem_filter, mem_univ, true_and, not_lt] at hz'
      refine le_trans ?_ hz'
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : (#W' : ℝ) * (c₁ * d / 2) ≤ ∑ z ∈ W', (#(nbhd G z ∩ Ω) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h3
    have h5 : c₁ * d * v / 4 ≤ (#W' : ℝ) * (c₁ * d / 2) := by
      have : 0 ≤ c₁ * d / 2 := by positivity
      nlinarith
    linarith
  -- second moment
  have hsq : ∑ x, k x ^ 2 ≤ (20 + 2 * C₀) * d * v := by
    have h1 := sum_sq_nbhd_le h hP W
    have hκv : (d : ℝ) ^ 2 / n * (#W : ℝ) ^ 2 ≤ 16 * d * v := by
      have : (#W : ℝ) ^ 2 ≤ 16 * v ^ 2 := by nlinarith [sq_nonneg (#W : ℝ)]
      calc (d : ℝ) ^ 2 / n * (#W : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / n * (16 * v ^ 2) := by gcongr
        _ = 16 * d * v * (d * v / n) := by field_simp
        _ ≤ 16 * d * v * 1 := by gcongr
        _ = 16 * d * v := by ring
    have hRκ : 2 * R * ((d : ℝ) ^ 2 / n) * eST G W W ≤ 2 * C₀ * d * v := by
      have e : 2 * R * ((d : ℝ) ^ 2 / n) * (m * v) = 2 * (R * d / n) * m * d * v := by ring
      calc 2 * R * ((d : ℝ) ^ 2 / n) * eST G W W ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (m * v) := by
            gcongr
        _ = 2 * (R * d / n) * m * d * v := e
        _ ≤ 2 * (C₀ / m) * m * d * v := by gcongr
        _ = 2 * C₀ * d * v := by field_simp
    have hdW : (d : ℝ) * #W ≤ 4 * d * v := by nlinarith
    simp only [k]
    linarith
  -- Cauchy–Schwarz on the support
  have hsupp : ∑ x ∈ Ω, k x = ∑ x ∈ Ω ∩ nbhdSet G W, k x := by
    refine (sum_subset inter_subset_left fun x hx hx' => ?_).symm
    have : x ∉ nbhdSet G W := fun h' => hx' (mem_inter.2 ⟨hx, h'⟩)
    simp only [k]
    rw [card_eq_zero.2]; · simp
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    exact this (mem_nbhdSet.2 ⟨z, (mem_inter.1 hz).2, ((mem_nbhd G).1 (mem_inter.1 hz).1).symm⟩)
  have hcs : (∑ x ∈ Ω ∩ nbhdSet G W, k x) ^ 2 ≤ #(Ω ∩ nbhdSet G W) * ∑ x, k x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (Ω ∩ nbhdSet G W) (fun _ => (1 : ℝ)) k
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
  rw [← hsupp] at hcs
  have hK0 : 0 < (20 + 2 * C₀) * d * v := by positivity
  have h1 : (c₁ * d * v / 4) ^ 2 ≤ #(Ω ∩ nbhdSet G W) * ((20 + 2 * C₀) * d * v) := by
    calc (c₁ * d * v / 4) ^ 2 ≤ (∑ x ∈ Ω, k x) ^ 2 := pow_le_pow_left₀ (by positivity) hinc 2
      _ ≤ #(Ω ∩ nbhdSet G W) * ∑ x, k x ^ 2 := hcs
      _ ≤ #(Ω ∩ nbhdSet G W) * ((20 + 2 * C₀) * d * v) := by gcongr
  rw [div_le_iff₀ (by positivity)]
  have e : (c₁ * d * v / 4) ^ 2 = c₁ ^ 2 * d * v * ((d : ℝ) * v / 16) := by ring
  rw [e] at h1
  have e2 : (#(Ω ∩ nbhdSet G W) : ℝ) * ((20 + 2 * C₀) * d * v) =
      (#(Ω ∩ nbhdSet G W) : ℝ) * (16 * (20 + 2 * C₀)) * ((d : ℝ) * v / 16) := by ring
  rw [e2] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

/-! ### Lemma 10.9 -/

/-- The constant `a` of Lemma 7.4 in Lemma 10.9. -/
noncomputable def finA (c₁ C₀ : ℝ) : ℝ := c₁ ^ 2 / (64 * (20 + 2 * C₀))

/-- The constant `b` of Lemma 7.4 in Lemma 10.9. -/
noncomputable def finB (C₀ C₁ : ℝ) : ℝ :=
  max C₁ (2 * ((20 + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2))))

/-- The constant `c₄` of Lemma 7.4 in Lemma 10.9. -/
noncomputable def finC (c₅ C₀ : ℝ) : ℝ := 4 * c₅ * (20 + 2 * C₀)

set_option maxHeartbeats 1000000 in
/-- **Lemma 10.9**: for a fixed set `W` at scale `v` avoiding `B_Ω`, the distribution of
`N(W) ∩ F*₁ ∩ F*₂` (suitably conditioned) is `δ`-admissible. -/
theorem finish (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hn2 : 2 ≤ n) (F : FDist (St V)) {Ω : Finset V} {c₁ H C₁ σ δ v c₅ : ℝ}
    (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hH : 1 ≤ H) (hC₁ : 1 ≤ C₁) (hσ : 0 < σ)
    (hδ : 0 < δ) (hc₅ : 1 ≤ c₅) (hlo : ∀ x ∈ Ω, c₁ * σ ≤ incl F x)
    (hhi : ∀ x, incl F x ≤ H * σ) (ξ : V → V → ℝ) (hξ0 : ∀ x y, 0 ≤ ξ x y)
    (hξL : ∀ x y, ξ x y ≤ H) (hξ1 : ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * H / m)
    (hξ2 : ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * H / m)
    (hpair : ∀ x y, x ≠ y → incl2 F x y ≤ σ ^ 2 * (C₁ + ξ x y)) (hv : 0 < v)
    (ht1 : δ * ((n : ℝ) / d) ^ 2 ≤ c₅ * (d * v * σ ^ 2))
    (ht2 : d * v * σ ^ 2 ≤ c₅ * δ * ((n : ℝ) / d) ^ 2) (hdv : d * v / n ≤ 1)
    (hmdv : 1 ≤ m * (d * v / n))
    (hH3 : (20 + 2 * C₀) * (n * H ^ 2) ≤ d * v * m ^ ((1 : ℝ) / 4))
    (hH4 : c₅ * (20 + 2 * C₀) * H ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2)
    (W : Finset V) (hv1 : v ≤ #W) (hv2 : (#W : ℝ) ≤ 4 * v) (he : (eST G W W : ℝ) ≤ m * v)
    (hB : (#(W ∩ badSet G n d Ω) : ℝ) ≤ #W / 2)
    (hK : prodK 2 (finA c₁ C₀) (finB C₀ C₁) (finC c₅ C₀) C₀ ≤ m ^ ((1 : ℝ) / 4))
    (hlog : prodK 2 (finA c₁ C₀) (finB C₀ C₁) (finC c₅ C₀) C₀ * Real.log n ≤ m)
    {S₀ : Finset V} {bF : ℕ} (hS₀ : Vis G S₀ W)
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ bF) :
    ∃ D : Distr V, AdmDistr G n d δ (prodC 2 (finA c₁ C₀) (finB C₀ C₁) (finC c₅ C₀) C₀) (1 / 4)
      m R D ∧ ∀ T, 0 < D.w T → ∃ S' : Finset V, #S' ≤ #S₀ + 2 * bF ∧ Vis G S' T := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  set K₀ : ℝ := 20 + 2 * C₀ with hK₀
  have hK₀1 : 20 ≤ K₀ := by rw [hK₀]; linarith
  obtain ⟨hS1, hS2, hνS⟩ := nbhd_fixed h hP hn hd (C₁ := 4) (M := 1) hv W hv1 hv2 he hdv
  have eK : (4 : ℝ) + 4 ^ 2 * 1 + 2 * C₀ = K₀ := by rw [hK₀]; norm_num
  rw [eK] at hS1 hνS
  set S := nbhdSet G W
  have hexp := expand h hP hn hd hc₁ hΩ W hv hv1 hv2 he hdv hB
  rw [← hK₀] at hexp
  -- the constants
  set a := finA c₁ C₀ with ha
  set b := finB C₀ C₁ with hb
  set c₄ := finC c₅ C₀ with hc₄
  have ha0 : 0 < a := by rw [ha, finA]; positivity
  have hac : a ≤ c₁ := by
    rw [ha, finA, div_le_iff₀ (by positivity)]
    calc c₁ ^ 2 = c₁ * c₁ := sq c₁
      _ ≤ c₁ * (64 * (20 + 2 * C₀)) := mul_le_mul_of_nonneg_left (by linarith) hc₁.le
  have hb1 : 1 ≤ b := le_trans hC₁ (le_max_left _ _)
  have hbC : C₁ ≤ b := le_max_left _ _
  have hbK : 2 * (K₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2))) ≤ b := le_max_right _ _
  have hc₅K : 20 ≤ c₅ * K₀ := by
    have := mul_le_mul hc₅ hK₀1 (by norm_num) (by linarith)
    linarith
  have hc₄1 : 1 ≤ c₄ := by rw [hc₄, finC, ← hK₀]; linarith
  have hdv0 : 0 < (d : ℝ) * v := by positivity
  have hS0 : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS1
  refine product_adm h hP hn hd S (by norm_num : 1 ≤ 2) F hσ hH ha0 hb1 hc₄1 hδ hhi ?_ ξ hξ0 hξL hξ1 hξ2
    (fun x y hxy => (hpair x y hxy).trans (by gcongr)) ?_ ?_ ?_ ?_ ?_ hK hlog hn2 hS₀.nbhdSet
    hFvis
  · -- (P1)
    have hsub : Ω ∩ S ⊆ S.filter fun x => a * σ ≤ incl F x := by
      intro x hx
      obtain ⟨hxΩ, hxS⟩ := mem_inter.1 hx
      exact mem_filter.2 ⟨hxS, le_trans (by gcongr) (hlo x hxΩ)⟩
    have h1 : (#(Ω ∩ S) : ℝ) ≤ #(S.filter fun x => a * σ ≤ incl F x) := by
      exact_mod_cast card_le_card hsub
    refine le_trans ?_ (hexp.trans h1)
    calc a * #S ≤ a * (4 * d * v) := by gcongr
      _ = c₁ ^ 2 * d * v / (16 * K₀) := by rw [ha, finA]; field_simp; ring
  · -- (P3a)
    refine hνS.trans ?_
    have h1 : 1 / (m * v) ≤ (d : ℝ) / n := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ m * (d * v / n) := hmdv
        _ = (d : ℝ) / n * (m * v) := by ring
    have hK' : 0 ≤ K₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) := by positivity
    calc K₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + 1 / (m * v)) ≤
          K₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) * ((d : ℝ) / n + (d : ℝ) / n) := by
          gcongr
      _ = 2 * (K₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2))) * ((d : ℝ) / n) := by ring
      _ ≤ b * ((d : ℝ) / n) := by gcongr
  · -- (P3b)
    have hm14 : 0 ≤ m ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hm0.le _
    rw [div_le_iff₀ (by positivity)] at hS1
    calc (n : ℝ) * H ^ 2 = (K₀ * (n * H ^ 2)) / K₀ := by field_simp
      _ ≤ d * v * m ^ ((1 : ℝ) / 4) / K₀ := by gcongr
      _ = d * v / K₀ * m ^ ((1 : ℝ) / 4) := by ring
      _ ≤ #S * m ^ ((1 : ℝ) / 4) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith
  · -- (P3c)
    have h1 : d * v / K₀ ≤ #S := by
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)] at hS1; linarith
    have h2 : δ * ((n : ℝ) / d) ^ 2 / (c₅ * K₀) ≤ d * v / K₀ * σ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc δ * ((n : ℝ) / d) ^ 2 ≤ c₅ * (d * v * σ ^ 2) := ht1
        _ = d * v / K₀ * σ ^ 2 * (c₅ * K₀) := by field_simp
    calc H ^ 2 ≤ δ * ((n : ℝ) / d) ^ 2 / (c₅ * K₀) := by
          rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ d * v / K₀ * σ ^ 2 := h2
      _ ≤ #S * σ ^ 2 := by gcongr
  · -- (P4)
    have h1 : d * v / K₀ ≤ #S := by
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)] at hS1; linarith
    calc δ * ((n : ℝ) / d) ^ 2 ≤ c₅ * (d * v * σ ^ 2) := ht1
      _ = 4 * c₅ * K₀ * (d * v / K₀ * σ ^ 2) / 4 := by field_simp
      _ ≤ 4 * c₅ * K₀ * (#S * σ ^ 2) / 4 := by gcongr
      _ ≤ 4 * c₅ * K₀ * (#S * σ ^ 2) := by
          have : 0 ≤ 4 * c₅ * K₀ * (#S * σ ^ 2) := by positivity
          linarith
      _ = c₄ * (#S * σ ^ 2) := by rw [hc₄, finC]
  · -- (P4′)
    calc (#S : ℝ) * σ ^ 2 ≤ 4 * d * v * σ ^ 2 := by gcongr
      _ = 4 * (d * v * σ ^ 2) := by ring
      _ ≤ 4 * (c₅ * δ * ((n : ℝ) / d) ^ 2) := by gcongr
      _ ≤ c₄ * δ * ((n : ℝ) / d) ^ 2 := by
          rw [hc₄, finC, ← hK₀]
          have h0 : 0 ≤ c₅ * δ * ((n : ℝ) / d) ^ 2 := by positivity
          have : 4 * (c₅ * δ * ((n : ℝ) / d) ^ 2) ≤ 4 * K₀ * (c₅ * δ * ((n : ℝ) / d) ^ 2) := by
            have : (4 : ℝ) ≤ 4 * K₀ := by linarith
            exact mul_le_mul_of_nonneg_right this h0
          calc 4 * (c₅ * δ * ((n : ℝ) / d) ^ 2) ≤ 4 * K₀ * (c₅ * δ * ((n : ℝ) / d) ^ 2) := this
            _ = 4 * c₅ * K₀ * δ * ((n : ℝ) / d) ^ 2 := by ring

end WLUpper
