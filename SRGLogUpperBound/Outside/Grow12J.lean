/-
# Growth by intersections (Section 12.3): the random set `J`

`J` is the union of `j` independent copies of `N(z₁) ∩ ⋯ ∩ N(z_e)` for independent uniformly
random vertices `z_i`. Every vertex lies in `J` with probability `p = 1 - (1 - (d/n)^e)^j`
(`hJ_incl`), and two vertices with probability at most `j(|N(x) ∩ N(y)|/n)^e + j²(d/n)^{2e}`
(`hJ_incl2_le`). With `γ = dp` this gives the mask bound `(d²/γ) Pr(x, y ∈ J) ≤ 8γ + 4(n/d)[x ~ y]`
for `x ≠ y` (`hJ_mask`), as in `(10.2)` with edge coefficient `β_e ≤ 2`.
-/
import SRGLogUpperBound.Sparse.WeightedGen

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

section HJ

variable [Nonempty V]

/-- The distribution of `j` independent `e`-tuples of uniformly random vertices. -/
noncomputable def hZ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (e j : ℕ) :
    FDist (Fin j → Fin e → V) :=
  ((FDist.uniform V).pi e).pi j

variable (G) in
/-- `J = ⋃_k ⋂_i N(ω_{k,i})`. -/
def hJ {e j : ℕ} (ω : Fin j → Fin e → V) : Finset V :=
  univ.filter fun x => ∃ k, ∀ i, G.Adj x (ω k i)

/-- The defining vertices of `J`. -/
def hVs {e j : ℕ} (ω : Fin j → Fin e → V) : Finset V :=
  univ.image fun p : Fin j × Fin e => ω p.1 p.2

theorem mem_hJ {e j : ℕ} {ω : Fin j → Fin e → V} {x : V} :
    x ∈ hJ G ω ↔ ∃ k, ∀ i, G.Adj x (ω k i) := by
  simp [hJ]

theorem card_hVs_le {e j : ℕ} (ω : Fin j → Fin e → V) : #(hVs ω) ≤ j * e := by
  refine card_image_le.trans ?_
  simp

theorem hZ_w {e j : ℕ} (ω : Fin j → Fin e → V) :
    (hZ V e j).w ω = (1 / (Fintype.card V : ℝ)) ^ (j * e) := by
  simp only [hZ, FDist.pi, FDist.uniform, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- `Pr(x ∈ N(z₁) ∩ ⋯ ∩ N(z_e)) = (d/n)^e`. -/
theorem prob_hSet (h : G.IsSRGWith n d ℓ μ) (e : ℕ) (x : V) :
    ((FDist.uniform V).pi e).prob (fun z => ∀ i, G.Adj x (z i)) = ((d : ℝ) / n) ^ e := by
  classical
  rw [FDist.prob_pi_forall (FDist.uniform V) e (fun _ z => G.Adj x z) _ fun _ => Iff.rfl]
  have : (FDist.uniform V).prob (fun z => G.Adj x z) = (d : ℝ) / n := by
    rw [FDist.prob_uniform, h.card]
    congr 2
    have e1 : (univ.filter fun z => G.Adj x z) = nbhd G x := by ext; simp [mem_nbhd]
    rw [e1, card_nbhd h]
  simp [this, div_pow]

/-- `Pr(x, y ∈ N(z₁) ∩ ⋯ ∩ N(z_e)) = (|N(x) ∩ N(y)|/n)^e`. -/
theorem prob_hSet₂ (h : G.IsSRGWith n d ℓ μ) (e : ℕ) (x y : V) :
    ((FDist.uniform V).pi e).prob (fun z => (∀ i, G.Adj x (z i)) ∧ ∀ i, G.Adj y (z i)) =
      ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ e := by
  classical
  rw [FDist.prob_pi_forall (FDist.uniform V) e (fun _ z => G.Adj x z ∧ G.Adj y z) _
    fun z => forall_and.symm]
  have : (FDist.uniform V).prob (fun z => G.Adj x z ∧ G.Adj y z) =
      (#(nbhd G x ∩ nbhd G y) : ℝ) / n := by
    rw [FDist.prob_uniform, h.card]
    congr 2
    have e1 : (univ.filter fun z => G.Adj x z ∧ G.Adj y z) = nbhd G x ∩ nbhd G y := by
      ext; simp [mem_nbhd]
    rw [e1]
  simp [this, div_pow]

/-- `p = 1 - (1 - (d/n)^e)^j`. -/
noncomputable def pH (n d e j : ℕ) : ℝ := 1 - (1 - ((d : ℝ) / n) ^ e) ^ j

/-- `Pr(x ∈ J) = p`. -/
theorem hJ_incl (h : G.IsSRGWith n d ℓ μ) (e j : ℕ) (x : V) :
    (hZ V e j).prob (fun ω => x ∈ hJ G ω) = pH n d e j := by
  classical
  have h1 : (hZ V e j).prob (fun ω => ¬ x ∈ hJ G ω) = (1 - ((d : ℝ) / n) ^ e) ^ j := by
    rw [hZ, FDist.prob_pi_forall ((FDist.uniform V).pi e) j
      (fun _ z => ¬ ∀ i, G.Adj x (z i)) _ fun ω => by simp [mem_hJ]]
    simp only [FDist.prob_not, prob_hSet h, prod_const, card_univ, Fintype.card_fin]
  rw [FDist.prob_not] at h1
  unfold pH
  linarith

/-- `Pr(x, y ∈ J) ≤ j(|N(x) ∩ N(y)|/n)^e + j²(d/n)^{2e}`. -/
theorem hJ_incl2_le (h : G.IsSRGWith n d ℓ μ) (e j : ℕ) (x y : V) :
    (hZ V e j).prob (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) ≤
      j * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ e + (j : ℝ) ^ 2 * (((d : ℝ) / n) ^ e) ^ 2 := by
  classical
  set Z := hZ V e j
  set P₁ : Fin j → (Fin j → Fin e → V) → Prop :=
    fun k ω => (∀ i, G.Adj x (ω k i)) ∧ ∀ i, G.Adj y (ω k i)
  set P₂ : Fin j × Fin j → (Fin j → Fin e → V) → Prop :=
    fun p ω => (∀ i, G.Adj x (ω p.1 i)) ∧ ∀ i, G.Adj y (ω p.2 i)
  set S₂ := (univ.filter fun p : Fin j × Fin j => p.1 ≠ p.2)
  have hsplit := FDist.prob_le_sum₂ Z univ S₂ (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) P₁ P₂
    fun ω hz => by
      obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (show (∃ k, ∀ i, G.Adj x (ω k i)) ∧
          ∃ l, ∀ i, G.Adj y (ω l i) from ⟨mem_hJ.1 hz.1, mem_hJ.1 hz.2⟩)
      by_cases hkl : k = l
      · subst hkl; exact Or.inl ⟨k, mem_univ _, hk, hl⟩
      · exact Or.inr ⟨(k, l), mem_filter.2 ⟨mem_univ _, hkl⟩, hk, hl⟩
  refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
  · have e1 : ∀ k : Fin j, Z.prob (P₁ k) = ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ e := by
      intro k
      rw [FDist.prob_eq_exp]
      have := FDist.exp_pi_apply ((FDist.uniform V).pi e) j k
        (fun z => if (∀ i, G.Adj x (z i)) ∧ ∀ i, G.Adj y (z i) then (1 : ℝ) else 0)
      rw [← FDist.prob_eq_exp ((FDist.uniform V).pi e), prob_hSet₂ h] at this
      exact this
    rw [sum_congr rfl fun k _ => e1 k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have e2 : ∀ p ∈ S₂, Z.prob (P₂ p) = (((d : ℝ) / n) ^ e) ^ 2 := by
      intro p hp
      have hne := (mem_filter.1 hp).2
      have := FDist.exp_pi_apply₂ ((FDist.uniform V).pi e) j hne
        (fun z => if ∀ i, G.Adj x (z i) then (1 : ℝ) else 0)
        (fun z => if ∀ i, G.Adj y (z i) then (1 : ℝ) else 0)
      rw [← FDist.prob_eq_exp ((FDist.uniform V).pi e),
        ← FDist.prob_eq_exp ((FDist.uniform V).pi e), prob_hSet h, prob_hSet h] at this
      rw [FDist.prob_eq_exp]
      calc Z.exp (fun ω => if P₂ p ω then (1 : ℝ) else 0) =
            (((FDist.uniform V).pi e).pi j).exp (fun ω =>
              (if ∀ i, G.Adj x (ω p.1 i) then (1 : ℝ) else 0) *
                (if ∀ i, G.Adj y (ω p.2 i) then (1 : ℝ) else 0)) := by
            refine FDist.exp_congr _ fun ω _ => ?_
            simp only [P₂]
            by_cases h1 : ∀ i, G.Adj x (ω p.1 i) <;> by_cases h2 : ∀ i, G.Adj y (ω p.2 i) <;>
              simp [h1, h2]
        _ = ((d : ℝ) / n) ^ e * ((d : ℝ) / n) ^ e := this
        _ = (((d : ℝ) / n) ^ e) ^ 2 := by ring
    rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]
    have : (#S₂ : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : #S₂ ≤ j ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        simp [sq]
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)

end HJ

/-! ### The probability `p` -/

theorem pH_ge {e j : ℕ} (hq : (j : ℝ) * ((d : ℝ) / n) ^ e ≤ 1) (hdn : (d : ℝ) / n ≤ 1)
    (hdn0 : 0 ≤ (d : ℝ) / n) : (j : ℝ) * ((d : ℝ) / n) ^ e / 2 ≤ pH n d e j := by
  unfold pH
  have hq0 : 0 ≤ ((d : ℝ) / n) ^ e := by positivity
  have hq1 : ((d : ℝ) / n) ^ e ≤ 1 := pow_le_one₀ hdn0 hdn
  have h1 := one_sub_pow_le (p := ((d : ℝ) / n) ^ e) hq0 hq1 j
  have h2 : ((j : ℝ) * ((d : ℝ) / n) ^ e) ^ 2 ≤ (j : ℝ) * ((d : ℝ) / n) ^ e := by
    have h0 : 0 ≤ (j : ℝ) * ((d : ℝ) / n) ^ e := by positivity
    nlinarith
  linarith

theorem pH_le (e j : ℕ) (hdn : (d : ℝ) / n ≤ 1) (hdn0 : 0 ≤ (d : ℝ) / n) :
    pH n d e j ≤ (j : ℝ) * ((d : ℝ) / n) ^ e := by
  unfold pH
  have hq0 : 0 ≤ ((d : ℝ) / n) ^ e := by positivity
  have hq : ((d : ℝ) / n) ^ e ≤ 1 := pow_le_one₀ hdn0 hdn
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((d : ℝ) / n) ^ e by linarith) j
  rw [← sub_eq_add_neg] at this
  have e1 : (1 : ℝ) + j * -((d : ℝ) / n) ^ e = 1 - j * ((d : ℝ) / n) ^ e := by ring
  rw [e1] at this
  linarith

/-- **The mask bound**: `(d²/γ) Pr(x, y ∈ J) ≤ 8γ + 4(n/d)[x ~ y]` for `x ≠ y`, where `γ = dp`,
if `j(d/n)^e ≤ 1`, `μ ≤ κ` and `β_e = (λ/d)^e κ ≤ 2`. -/
theorem hJ_mask [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    {e j : ℕ} (hj : 1 ≤ j) (hq : (j : ℝ) * ((d : ℝ) / n) ^ e ≤ 1)
    (hμ : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n) (hβ : ((ℓ : ℝ) / d) ^ e * ((d : ℝ) ^ 2 / n) ≤ 2)
    {x y : V} (hxy : x ≠ y) :
    (d : ℝ) ^ 2 / (d * pH n d e j) * (hZ V e j).prob (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) ≤
      8 * (d * pH n d e j) + 4 * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn1 : (d : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hdn
  have hdn0 : (0 : ℝ) ≤ (d : ℝ) / n := by positivity
  set q : ℝ := ((d : ℝ) / n) ^ e with hqdef
  have hq0 : 0 < q := by positivity
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp := pH_ge hq hdn1 hdn0
  rw [← hqdef] at hp
  set p := pH n d e j
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h1 := hJ_incl2_le (G := G) h e j x y
  rw [← hqdef] at h1
  -- the codegree term
  have hcod : ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ e ≤
      q ^ 2 + ((ℓ : ℝ) / n) ^ e * (if G.Adj x y then 1 else 0) := by
    by_cases hadj : G.Adj x y
    · rw [card_inter_of_adj h hadj, ite_eq_left hadj, mul_one]
      have : 0 ≤ q ^ 2 := by positivity
      linarith
    · rw [card_inter_of_not_adj h hxy hadj, ite_eq_right hadj, mul_zero, add_zero]
      have e1 : q ^ 2 = ((d : ℝ) ^ 2 / n / n) ^ e := by
        rw [hqdef, ← pow_mul, mul_comm, pow_mul]; congr 1; field_simp
      rw [e1]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hμ hnR.le) e
  have hA0 : (0 : ℝ) ≤ if G.Adj x y then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (hZ V e j).prob (fun ω => x ∈ hJ G ω ∧ y ∈ hJ G ω) ≤
      ((j : ℝ) + j ^ 2) * q ^ 2 + j * ((ℓ : ℝ) / n) ^ e * (if G.Adj x y then 1 else 0) := by
    have := mul_le_mul_of_nonneg_left hcod (by positivity : (0 : ℝ) ≤ j)
    nlinarith
  -- `(λ/n)^e ≤ 2 q / d · (n/d)`
  have hlam : ((ℓ : ℝ) / n) ^ e * d ≤ 2 * (n / d) * q := by
    have e1 : ((ℓ : ℝ) / n) ^ e = ((ℓ : ℝ) / d) ^ e * q := by
      rw [hqdef, ← mul_pow]; congr 1; field_simp
    rw [e1]
    have e2 : ((ℓ : ℝ) / d) ^ e * q * d = (((ℓ : ℝ) / d) ^ e * ((d : ℝ) ^ 2 / n)) * (n / d) * q := by
      field_simp
    rw [e2]
    have : 0 ≤ (n : ℝ) / d * q := by positivity
    nlinarith
  have hγ0 : 0 < (d : ℝ) * p := by positivity
  have hfac : 0 ≤ (d : ℝ) ^ 2 / (d * p) := by positivity
  refine (mul_le_mul_of_nonneg_left h2 hfac).trans ?_
  -- the two terms
  have t1 : (d : ℝ) ^ 2 / (d * p) * (((j : ℝ) + j ^ 2) * q ^ 2) ≤ 8 * (d * p) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hγ0]
    have hjq : (j : ℝ) * q ≤ 2 * p := by linarith
    have e1 : (d : ℝ) ^ 2 * (((j : ℝ) + j ^ 2) * q ^ 2) = (d * (j * q)) * (d * q) * (1 + j) := by
      ring
    rw [e1]
    have hdq : (d : ℝ) * q * (1 + j) ≤ 2 * (d * (j * q)) := by
      have : (d : ℝ) * q * (1 + j) = d * q + d * (j * q) := by ring
      rw [this]
      have : (d : ℝ) * q ≤ d * (j * q) := by
        have := mul_le_mul_of_nonneg_left (show q ≤ j * q by nlinarith) hdR.le
        linarith
      linarith
    have h3 : (d : ℝ) * (j * q) ≤ 2 * (d * p) := by nlinarith
    have hA : 0 ≤ (d : ℝ) * (j * q) := by positivity
    have h4 : (d : ℝ) * (j * q) * (d * q) * (1 + j) ≤ (d * (j * q)) * (2 * (d * (j * q))) := by
      have := mul_le_mul_of_nonneg_left hdq hA
      calc (d : ℝ) * (j * q) * (d * q) * (1 + j) = (d * (j * q)) * ((d : ℝ) * q * (1 + j)) := by
            ring
        _ ≤ _ := this
    have h5 : (d * (j * q)) * (2 * (d * (j * q))) ≤ (2 * (d * p)) * (2 * (2 * (d * p))) :=
      mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    have e2 : (2 * ((d : ℝ) * p)) * (2 * (2 * (d * p))) = 8 * (d * p) * (d * p) := by ring
    linarith
  have t2 : (d : ℝ) ^ 2 / (d * p) * (j * ((ℓ : ℝ) / n) ^ e * (if G.Adj x y then 1 else 0)) ≤
      4 * ((n : ℝ) / d) * (if G.Adj x y then 1 else 0) := by
    have e1 : (d : ℝ) ^ 2 / (d * p) * (j * ((ℓ : ℝ) / n) ^ e * (if G.Adj x y then 1 else 0)) =
        ((j : ℝ) * (((ℓ : ℝ) / n) ^ e * d) / p) * (if G.Adj x y then 1 else 0) := by
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hA0
    rw [div_le_iff₀ hp0]
    have h3 : (j : ℝ) * (((ℓ : ℝ) / n) ^ e * d) ≤ j * (2 * (n / d) * q) :=
      mul_le_mul_of_nonneg_left hlam (by positivity)
    have h4 : (j : ℝ) * (2 * (n / d) * q) = 2 * (n / d) * (j * q) := by ring
    have h5 : 2 * ((n : ℝ) / d) * (j * q) ≤ 2 * (n / d) * (2 * p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [mul_add]
  linarith

end WLUpper
