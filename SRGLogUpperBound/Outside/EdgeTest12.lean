import SRGLogUpperBound.Outside.EdgeBig12
import SRGLogUpperBound.Outside.Inter12

open Finset Fintype Function

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- The expectation over the tuple construction, bounded termwise (any weights). -/
theorem exp_tupleTest_le' {a : ℕ} {w : (Fin a → V) → ℝ} {hw : ∀ z, 0 ≤ w z}
    {hpos : 0 < ∑ z, w z} {U : (Fin a → V) → Finset V} (f : St V → ℝ) (g : (Fin a → V) → ℝ)
    (hfg : ∀ z, w z * f (U z, univ.image z) ≤ g z) :
    (tupleTest w hw hpos U).exp f ≤ (∑ z, g z) / ∑ z, w z := by
  unfold tupleTest
  rw [FDist.exp_map, FDist.exp_wDist]
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => hfg z) hpos.le

/-- **Spread from the pair bounds** when all outcomes have at least two elements. -/
theorem spread_of_pairs (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d) (D : FDist (St V))
    {B : ℝ} (hB : 0 ≤ B) (hsupp : D.AllSupp fun st => 2 ≤ #st.1)
    (hedge : ∀ x y, G.Adj x y → D.exp (fun st => sw st.1 x * sw st.1 y) ≤ B / (n * d))
    (hpair : ∀ x y, x ≠ y → ¬ G.Adj x y → D.exp (fun st => sw st.1 x * sw st.1 y) ≤ B / n ^ 2) :
    Spread G n d (4 * B) D := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun x => ?_, fun x y hxy => (hedge x y hxy).trans ?_,
    fun x y hxy hn' => (hpair x y hxy hn').trans ?_⟩
  · -- `s_x ≤ 2 ∑_{y ≠ x} s_x s_y`
    have h1 : D.exp (fun st => sw st.1 x) ≤
        D.exp (fun st => 2 * ∑ y ∈ univ.erase x, sw st.1 x * sw st.1 y) := by
      refine FDist.exp_mono _ fun st hst => ?_
      have h2 := hsupp st hst
      have hU : (2 : ℝ) ≤ #st.1 := by exact_mod_cast h2
      unfold sw
      by_cases hx : x ∈ st.1
      · rw [if_pos hx]
        have e : ∑ y ∈ univ.erase x, (1 / (#st.1 : ℝ)) * (if y ∈ st.1 then 1 / (#st.1 : ℝ) else 0)
            = 1 / (#st.1 : ℝ) * ((#st.1 - 1 : ℝ) * (1 / #st.1)) := by
          rw [← mul_sum, Finset.sum_ite_mem, sum_const, nsmul_eq_mul]
          congr 2
          have : (univ.erase x ∩ st.1) = st.1.erase x := by
            ext y; simp
          rw [this, card_erase_of_mem hx, Nat.cast_sub (by omega)]
          simp
        rw [e]
        have h0 : (0 : ℝ) < #st.1 := by linarith
        rw [div_le_iff₀ h0] at *
        field_simp
        linarith
      · rw [if_neg hx]
        simp
    refine h1.trans ?_
    rw [FDist.exp_mul_left, FDist.exp_sum]
    have h3 : ∀ y ∈ univ.erase x, D.exp (fun st => sw st.1 x * sw st.1 y) ≤
        (if G.Adj x y then B / (n * d) else 0) + B / n ^ 2 := by
      intro y hy
      have hxy : x ≠ y := fun e => (mem_erase.1 hy).1 e.symm
      by_cases ha : G.Adj x y
      · rw [if_pos ha]; have := hedge x y ha; have : 0 ≤ B / (n : ℝ) ^ 2 := by positivity
        linarith
      · rw [if_neg ha, zero_add]; exact hpair x y hxy ha
    have h4 := sum_le_sum h3
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h4
    have h5 : ∑ y ∈ univ.erase x, (if G.Adj x y then B / (n * d) else 0) = B / n := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have : (univ.erase x).filter (fun y => G.Adj x y) = nbhd G x := by
        ext y
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_nbhd]
        exact ⟨fun hy => hy.2, fun hy => ⟨(G.ne_of_adj hy).symm, hy⟩⟩
      rw [this, card_nbhd h]
      field_simp
    have h6 : ((univ.erase x).card : ℝ) ≤ n := by
      have : (univ.erase x).card ≤ n := by
        rw [← h.card, ← card_univ]; exact card_erase_le
      exact_mod_cast this
    have h7 : ((univ.erase x).card : ℝ) * (B / n ^ 2) ≤ B / n := by
      calc ((univ.erase x).card : ℝ) * (B / n ^ 2) ≤ n * (B / n ^ 2) := by gcongr
        _ = B / n := by field_simp
    rw [h5] at h4
    have : 2 * (B / n + B / n) = 4 * B / n := by ring
    linarith
  · gcongr; linarith
  · gcongr; linarith

/-! ### The conditioned edge weight -/

variable (G) in
/-- The edge weight conditioned on the size event `P`. -/
noncomputable def ewP {a : ℕ} (P : ℝ → Prop) [DecidablePred P] (z : Fin a → V) : ℝ :=
  ew G z * if P (#(interU G z) : ℝ) then 1 else 0

theorem ewP_nonneg {a : ℕ} (P : ℝ → Prop) [DecidablePred P] (z : Fin a → V) :
    0 ≤ ewP G P z := by
  unfold ewP; have := ew_nonneg (G := G) z; split_ifs <;> simp [this]

theorem ewP_pos {a : ℕ} {P : ℝ → Prop} [DecidablePred P] {z : Fin a → V} (hz : 0 < ewP G P z) :
    P (#(interU G z) : ℝ) := by
  unfold ewP at hz
  split_ifs at hz with h
  · exact h
  · simp at hz

/-- **The spread bound** of the conditioned edge construction. -/
theorem edge_spread (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d) (hℓ : 0 < ℓ) {a : ℕ}
    (P : ℝ → Prop) [DecidablePred P] (hP2 : ∀ s, P s → 2 ≤ s) {B : ℝ} (hB : 0 < B)
    (hpos : 0 < ∑ z : Fin a → V, ewP G P z)
    (hcount : n * d * (ℓ : ℝ) ^ a / B ≤ ∑ z : Fin a → V, ewP G P z)
    (hμℓ : (n : ℝ) * (μ : ℝ) ^ a ≤ d * (ℓ : ℝ) ^ a) :
    Spread G n d (4 * B) (tupleTest (ewP G P) (ewP_nonneg P) hpos (interU G)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set D := tupleTest (ewP G P) (ewP_nonneg P) hpos (interU G) with hD
  have hW : 0 < n * d * (ℓ : ℝ) ^ a / B := by positivity
  -- the pair bound
  have hpair : ∀ x y : V, D.exp (fun st => sw st.1 x * sw st.1 y) ≤
      ((#(nbhd G x ∩ nbhd G y) : ℕ) : ℝ) ^ a / (n * d * (ℓ : ℝ) ^ a / B) := by
    intro x y
    refine (exp_tupleTest_le' _ (fun z => if ∀ i, z i ∈ nbhd G x ∩ nbhd G y then 1 else 0)
      fun z => ?_).trans ?_
    · simp only [sw]
      by_cases hxy : x ∈ interU G z ∧ y ∈ interU G z
      · rw [if_pos hxy.1, if_pos hxy.2, if_pos ((mem_interU₂ z x y).1 hxy)]
        have hU : (0 : ℝ) < #(interU G z) := by
          have : 0 < #(interU G z) := card_pos.2 ⟨x, hxy.1⟩
          exact_mod_cast this
        have h1 : ewP G P z ≤ (#(interU G z) : ℝ) ^ 2 := by
          unfold ewP
          have := ew_le_sq (G := G) z
          have := ew_nonneg (G := G) z
          split_ifs <;> nlinarith
        rw [div_mul_div_comm, one_mul, ← sq, mul_one_div, div_le_one (by positivity)]
        exact h1
      · have : (if x ∈ interU G z then 1 / (#(interU G z) : ℝ) else 0) *
            (if y ∈ interU G z then 1 / (#(interU G z) : ℝ) else 0) = 0 := by
          by_cases h1 : x ∈ interU G z
          · rw [if_neg (fun h2 => hxy ⟨h1, h2⟩), mul_zero]
          · rw [if_neg h1, zero_mul]
        rw [this, mul_zero]; split_ifs <;> norm_num
    · rw [sum_tuples_ite, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) hW hcount
  have hsupp : D.AllSupp fun st => 2 ≤ #st.1 := by
    intro st hst
    obtain ⟨z, hz, rfl⟩ := tupleTest_supp hst
    have := hP2 _ (ewP_pos hz)
    exact_mod_cast this
  refine spread_of_pairs h hn hd D hB.le hsupp (fun x y hxy => (hpair x y).trans ?_)
    (fun x y hxy hn' => (hpair x y).trans ?_)
  · rw [card_inter_of_adj h hxy]
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf; rfl
  · rw [card_inter_of_not_adj h hxy hn']
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hμℓ (by positivity : (0 : ℝ) ≤ B * n)
    nlinarith
end WLUpper
