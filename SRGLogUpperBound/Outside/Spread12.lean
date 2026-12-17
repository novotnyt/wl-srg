import SRGLogUpperBound.Sparse.Kernel
import SRGLogUpperBound.Sparse.Nbhd
import SRGLogUpperBound.Sparse.RecursionAux

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `s_z = 1_{z ∈ U}/|U|`. -/
noncomputable def sw (U : Finset V) (z : V) : ℝ := if z ∈ U then 1 / (#U : ℝ) else 0

variable (G) in
/-- `ρ_U(x) = n |N(x) ∩ U|/(d|U|)`. -/
noncomputable def rho (n d : ℕ) (U : Finset V) (x : V) : ℝ :=
  n * #(nbhd G x ∩ U) / (d * #U)

variable (G) in
/-- **The spread bound.** -/
structure Spread (n d : ℕ) (B : ℝ) (D : FDist (St V)) : Prop where
  pt : ∀ z, D.exp (fun st => sw st.1 z) ≤ B / n
  edge : ∀ z w, G.Adj z w → D.exp (fun st => sw st.1 z * sw st.1 w) ≤ B / (n * d)
  pair : ∀ z w, z ≠ w → ¬ G.Adj z w → D.exp (fun st => sw st.1 z * sw st.1 w) ≤ B / n ^ 2

omit [Fintype V] in
theorem sw_nonneg (U : Finset V) (z : V) : 0 ≤ sw U z := by
  unfold sw; split_ifs <;> positivity

theorem rho_eq (hd : 0 < d) (U : Finset V) (x : V) :
    rho G n d U x = n / d * ∑ z ∈ nbhd G x, sw U z := by
  unfold rho sw
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos #U with h0 | h0
  · rw [h0]; simp
  · have : (0 : ℝ) < #U := by exact_mod_cast h0
    have : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp

theorem sum_sw (U : Finset V) (hU : U.Nonempty) : ∑ z, sw U z = 1 := by
  unfold sw
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  field_simp

omit [Fintype V] in
theorem sw_sq_le (U : Finset V) (z : V) {u : ℝ} (hu : 0 < u) (hU : u ≤ #U) :
    sw U z * sw U z ≤ sw U z / u := by
  unfold sw
  split_ifs
  · have h0 : (0 : ℝ) < #U := lt_of_lt_of_le hu hU
    have : 1 / (#U : ℝ) ≤ 1 / u := one_div_le_one_div_of_le hu hU
    calc 1 / (#U : ℝ) * (1 / #U) ≤ 1 / #U * (1 / u) := by gcongr
      _ = 1 / #U / u := by ring
  · simp

/-- `E ρ(x)ρ(y) = (n/d)² ∑_{z ∈ N(x), w ∈ N(y)} E s_z s_w`. -/
theorem exp_rho_mul (hd : 0 < d) (D : FDist (St V)) (x y : V) :
    D.exp (fun st => rho G n d st.1 x * rho G n d st.1 y) =
      ((n : ℝ) / d) ^ 2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
        D.exp (fun st => sw st.1 z * sw st.1 w) := by
  have e : ∀ st : St V, rho G n d st.1 x * rho G n d st.1 y =
      ((n : ℝ) / d) ^ 2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, sw st.1 z * sw st.1 w := by
    intro st
    rw [rho_eq hd, rho_eq hd]
    calc (n : ℝ) / d * (∑ z ∈ nbhd G x, sw st.1 z) * ((n : ℝ) / d * ∑ w ∈ nbhd G y, sw st.1 w) =
        ((n : ℝ) / d) ^ 2 * ((∑ z ∈ nbhd G x, sw st.1 z) * ∑ w ∈ nbhd G y, sw st.1 w) := by ring
      _ = _ := by rw [sum_mul_sum]
  rw [FDist.exp_congr _ fun st _ => e st, FDist.exp_mul_left, FDist.exp_sum]
  simp_rw [FDist.exp_sum]

/-- The bound on `E s_z s_w` for all `z, w`. -/
theorem exp_sw_le (D : FDist (St V)) {B u : ℝ} (hS : Spread G n d B D) (hB : 0 ≤ B)
    (hu : 0 < u) (hsupp : D.AllSupp fun st => u ≤ #st.1) (z w : V) :
    D.exp (fun st => sw st.1 z * sw st.1 w) ≤
      (if z = w then B / (n * u) else 0) + (if G.Adj z w then B / (n * d) else 0) + B / n ^ 2 := by
  have hn2 : 0 ≤ B / (n : ℝ) ^ 2 := by positivity
  by_cases hzw : z = w
  · subst hzw
    rw [ite_eq_left rfl, ite_eq_right (G.irrefl)]
    have h1 : D.exp (fun st => sw st.1 z * sw st.1 z) ≤ D.exp (fun st => sw st.1 z / u) :=
      FDist.exp_mono _ fun st hst => sw_sq_le st.1 z hu (hsupp st hst)
    have h2 : D.exp (fun st => sw st.1 z / u) = D.exp (fun st => sw st.1 z) / u := by
      rw [show (fun st : St V => sw st.1 z / u) = fun st => sw st.1 z * u⁻¹ by
        ext; ring, FDist.exp_mul_right]; ring
    have h3 := hS.pt z
    have h4 : D.exp (fun st => sw st.1 z) / u ≤ B / n / u := by gcongr
    rw [show B / n / u = B / (n * u) by ring] at h4
    linarith
  · rw [ite_eq_right hzw]
    by_cases hadj : G.Adj z w
    · rw [ite_eq_left hadj]; have := hS.edge z w hadj; linarith
    · rw [ite_eq_right hadj]; have := hS.pair z w hzw hadj; linarith

/-- **Lemma 12.2**, pairs. -/
theorem moments_pair (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (D : FDist (St V)) {B u : ℝ} (hS : Spread G n d B D) (hB : 0 ≤ B) (hu : 0 < u)
    (hsupp : D.AllSupp fun st => u ≤ #st.1) {x y : V} (hxy : x ≠ y) :
    D.exp (fun st => rho G n d st.1 x * rho G n d st.1 y) ≤
      B * (2 * R / u + 4 + 4 * C₀ ^ 2) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [exp_rho_mul hd]
  have h1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, D.exp (fun st => sw st.1 z * sw st.1 w) ≤
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, ((if z = w then B / (n * u) else 0) +
        (if G.Adj z w then B / (n * d) else 0) + B / n ^ 2) :=
    sum_le_sum fun z _ => sum_le_sum fun w _ => exp_sw_le D hS hB hu hsupp z w
  have hcod : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := by
    by_cases hadj : G.Adj x y
    · rw [card_inter_of_adj h hadj]; exact hP.lam_le
    · rw [card_inter_of_not_adj h hxy hadj]
      have := hP.mu_hi
      have hR1 := hP.R_ge
      have hk : 0 ≤ (d : ℝ) ^ 2 / n := by positivity
      nlinarith
  have hw := threewalk h hP hn hd hxy
  have e1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then B / (n * u) else 0) =
      #(nbhd G x ∩ nbhd G y) * (B / (n * u)) := by
    have : ∀ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then B / (n * u) else (0 : ℝ)) =
        if z ∈ nbhd G y then B / (n * u) else 0 := fun z _ => by
      rw [sum_ite_eq]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  have e2 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then B / (n * d) else (0 : ℝ)) =
      eST G (nbhd G x) (nbhd G y) * (B / (n * d)) := by
    rw [eST_eq_sum₂, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun w _ => by split_ifs <;> simp
  have e3 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, B / (n : ℝ) ^ 2 = (d : ℝ) ^ 2 * (B / n ^ 2) := by
    simp only [sum_const, card_nbhd h, nsmul_eq_mul]; ring
  simp only [sum_add_distrib] at h1
  rw [e1, e2, e3] at h1
  have hB1 : (#(nbhd G x ∩ nbhd G y) : ℝ) * (B / (n * u)) ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (B / (n * u)) :=
    mul_le_mul_of_nonneg_right hcod (by positivity)
  have hB2 : (eST G (nbhd G x) (nbhd G y) : ℝ) * (B / (n * d)) ≤
      (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) * (B / (n * d)) :=
    mul_le_mul_of_nonneg_right hw (by positivity)
  have hsq : 0 ≤ ((n : ℝ) / d) ^ 2 := by positivity
  calc ((n : ℝ) / d) ^ 2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, D.exp (fun st => sw st.1 z * sw st.1 w) ≤
      ((n : ℝ) / d) ^ 2 * (2 * R * ((d : ℝ) ^ 2 / n) * (B / (n * u)) +
        (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) * (B / (n * d)) + (d : ℝ) ^ 2 * (B / n ^ 2)) := by
        gcongr; linarith
    _ = B * (2 * R / u + 4 + 4 * C₀ ^ 2) := by field_simp; ring

theorem rho_nonneg (U : Finset V) (x : V) : 0 ≤ rho G n d U x := by
  unfold rho; positivity

end WLUpper
