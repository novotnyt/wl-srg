import SRGLogUpperBound.Outside.TupleDist
import SRGLogUpperBound.Outside.Spread12

open Finset Function

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R : ℝ}

/-! ### The construction -/

variable (G) in
/-- The weight of an ordered non-edge. -/
noncomputable def neW (z : Fin 2 → V) : ℝ := if z 0 ≠ z 1 ∧ ¬ G.Adj (z 0) (z 1) then 1 else 0

variable (G) in
/-- The common neighbourhood `N(a) ∩ N(b)`. -/
def cnU (z : Fin 2 → V) : Finset V := nbhd G (z 0) ∩ nbhd G (z 1)

omit [Fintype V] in
theorem neW_nonneg (z : Fin 2 → V) : 0 ≤ neW G z := by unfold neW; split_ifs <;> norm_num

omit [Fintype V] in
theorem neW_le_one (z : Fin 2 → V) : neW G z ≤ 1 := by unfold neW; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem sum_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → V) → M) :
    ∑ z, f z = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => V).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1

theorem sum_neW (h : G.IsSRGWith n d ℓ μ) : ∑ z, neW G z = (n : ℝ) * ((n : ℝ) - 1 - d) := by
  rw [sum_fin2]
  have hrow : ∀ a : V, ∑ b, neW G ![a, b] = (n : ℝ) - 1 - d := by
    intro a
    have e : ∀ b, neW G ![a, b] = if b ∈ univ \ insert a (nbhd G a) then 1 else 0 := by
      intro b
      unfold neW
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff, mem_univ, mem_insert,
        mem_nbhd, true_and, not_or]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    simp only [e]
    rw [sum_boole, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
      card_univ, h.card, card_insert_of_notMem (by simp [mem_nbhd]), card_nbhd h]
    have : d + 1 ≤ n := by
      have := h.card ▸ (Fintype.card_pos_iff.2 ⟨a⟩ : 0 < Fintype.card V)
      have hd : d < n := by
        have := G.degree_lt_card_verts a
        rw [h.regular a, h.card] at this; exact this
      omega
    push_cast [Nat.cast_sub this]
    ring
  simp only [hrow, sum_const, card_univ, h.card, nsmul_eq_mul]

/-- `∑_{a,b} [a ∈ X ∧ b ∈ X] = |X|²`. -/
theorem sum_pair_mem (X : Finset V) :
    ∑ a : V, ∑ b : V, (if a ∈ X ∧ b ∈ X then (1 : ℝ) else 0) = (#X : ℝ) ^ 2 := by
  have e : ∀ a b : V, (if a ∈ X ∧ b ∈ X then (1 : ℝ) else 0) =
      (if a ∈ X then 1 else 0) * (if b ∈ X then 1 else 0) := fun a b => by
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha, hb]
  simp only [e, ← mul_sum, ← sum_mul, sum_boole, filter_mem_eq_inter, univ_inter]
  ring

/-- The expectation over the tuple construction, bounded termwise. -/
theorem exp_tupleTest_le {a : ℕ} {w : (Fin a → V) → ℝ} {hw : ∀ z, 0 ≤ w z}
    {hpos : 0 < ∑ z, w z} {U : (Fin a → V) → Finset V} (f : St V → ℝ) (g : (Fin a → V) → ℝ)
    (hfg : ∀ z, 0 < w z → f (U z, univ.image z) ≤ g z) (hw1 : ∀ z, w z ≤ 1)
    (hg : ∀ z, 0 ≤ g z) :
    (tupleTest w hw hpos U).exp f ≤ (∑ z, g z) / ∑ z, w z := by
  unfold tupleTest
  rw [FDist.exp_map, FDist.exp_wDist]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine sum_le_sum fun z _ => ?_
  rcases (hw z).lt_or_eq with hz | hz
  · calc w z * f (U z, univ.image z) ≤ w z * g z := mul_le_mul_of_nonneg_left (hfg z hz) hz.le
      _ ≤ 1 * g z := mul_le_mul_of_nonneg_right (hw1 z) (hg z)
      _ = g z := one_mul _
  · rw [← hz, zero_mul]; exact hg z

omit [Fintype V] in
theorem neW_pos {z : Fin 2 → V} (hz : 0 < neW G z) : z 0 ≠ z 1 ∧ ¬ G.Adj (z 0) (z 1) := by
  unfold neW at hz
  split_ifs at hz with h
  · exact h
  · exact absurd hz (lt_irrefl _)

theorem card_cnU (h : G.IsSRGWith n d ℓ μ) {z : Fin 2 → V} (hz : 0 < neW G z) :
    #(cnU G z) = μ := card_inter_of_not_adj h (neW_pos hz).1 (neW_pos hz).2

/-- `x ∈ N(a) ∩ N(b)` iff `a, b ∈ N(x)`. -/
theorem mem_cnU (x : V) (z : Fin 2 → V) : x ∈ cnU G z ↔ z 0 ∈ nbhd G x ∧ z 1 ∈ nbhd G x := by
  simp only [cnU, mem_inter, mem_nbhd]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem sum_fin2_ite_mem (X : Finset V) (c : ℝ) :
    ∑ z : Fin 2 → V, (if z 0 ∈ X ∧ z 1 ∈ X then c else 0) = (#X : ℝ) ^ 2 * c := by
  rw [sum_fin2, ← sum_pair_mem X, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases hab : a ∈ X ∧ b ∈ X <;> simp [hab]

/-- **The spread bound** of the common neighbourhood of a random non-edge. -/
theorem common_spread (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R 8) (hn : 0 < n)
    (hd : 0 < d) (h2d : 2 * d + 1 ≤ n) (hμ : 0 < μ) (hpos : 0 < ∑ z, neW G z) :
    Spread G n d 16384 (tupleTest (neW G) neW_nonneg hpos (cnU G)) := by
  obtain ⟨hm1, -, -, -, -, -, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hW : (n : ℝ) ^ 2 / 4 ≤ ∑ z, neW G z := by
    rw [sum_neW h]
    have h1 : (2 : ℝ) * d + 1 ≤ n := by exact_mod_cast h2d
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (n : ℝ) / 4 ≤ n - 1 - d := by linarith
    calc (n : ℝ) ^ 2 / 4 = n * (n / 4) := by ring
      _ ≤ n * (n - 1 - d) := mul_le_mul_of_nonneg_left h3 hnR.le
  have hW0 : 0 < (n : ℝ) ^ 2 / 4 := by positivity
  have key : ∀ (X : Finset V) (c : ℝ), 0 ≤ c → ∀ f : St V → ℝ,
      (∀ z, 0 < neW G z → f (cnU G z, univ.image z) ≤ if z 0 ∈ X ∧ z 1 ∈ X then c else 0) →
      (tupleTest (neW G) neW_nonneg hpos (cnU G)).exp f ≤ (#X : ℝ) ^ 2 * c / (n ^ 2 / 4) := by
    intro X c hc f hf
    refine (exp_tupleTest_le f _ hf neW_le_one (fun z => by split_ifs <;> linarith)).trans ?_
    rw [sum_fin2_ite_mem]
    exact div_le_div_of_nonneg_left (by positivity) hW0 hW
  have hsw : ∀ z, 0 < neW G z → ∀ x, sw (cnU G z) x =
      if z 0 ∈ nbhd G x ∧ z 1 ∈ nbhd G x then 1 / (μ : ℝ) else 0 := by
    intro z hz x
    unfold sw
    rw [card_cnU h hz]
    simp only [mem_cnU]
  have hsw2 : ∀ z, 0 < neW G z → ∀ x y, sw (cnU G z) x * sw (cnU G z) y =
      if z 0 ∈ nbhd G x ∩ nbhd G y ∧ z 1 ∈ nbhd G x ∩ nbhd G y then 1 / (μ : ℝ) ^ 2 else 0 := by
    intro z hz x y
    rw [hsw z hz, hsw z hz]
    by_cases hA : z 0 ∈ nbhd G x ∧ z 1 ∈ nbhd G x <;>
      by_cases hB : z 0 ∈ nbhd G y ∧ z 1 ∈ nbhd G y
    · rw [ite_eq_left hA, ite_eq_left hB,
        ite_eq_left ⟨mem_inter.2 ⟨hA.1, hB.1⟩, mem_inter.2 ⟨hA.2, hB.2⟩⟩]; ring
    · rw [ite_eq_right hB, mul_zero, ite_eq_right fun hC => hB ⟨(mem_inter.1 hC.1).2, (mem_inter.1 hC.2).2⟩]
    · rw [ite_eq_right hA, zero_mul, ite_eq_right fun hC => hA ⟨(mem_inter.1 hC.1).1, (mem_inter.1 hC.2).1⟩]
    · rw [ite_eq_right hA, zero_mul, ite_eq_right fun hC => hA ⟨(mem_inter.1 hC.1).1, (mem_inter.1 hC.2).1⟩]
  -- the pair bound in terms of the codegree
  have hpair : ∀ x y : V, (tupleTest (neW G) neW_nonneg hpos (cnU G)).exp
      (fun st => sw st.1 x * sw st.1 y) ≤ (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 / μ ^ 2 * (4 / n ^ 2) := by
    intro x y
    refine (key _ (1 / (μ : ℝ) ^ 2) (by positivity) _ fun z hz => (hsw2 z hz x y).le).trans
      (le_of_eq ?_)
    field_simp
  obtain ⟨-, -, -, -, -, hn2d, -⟩ := hP.facts hn hd
  have hμlo : (d : ℝ) ^ 2 / n / 4 ≤ μ := hP.mu_lo
  refine ⟨fun x => ?_, fun x y hxy => ?_, fun x y hxy hnadj => ?_⟩
  · -- points
    refine (key (nbhd G x) (1 / (μ : ℝ)) (by positivity) _ fun z hz => (hsw z hz x).le).trans ?_
    rw [card_nbhd h]
    rw [div_le_div_iff₀ hW0 hnR]
    have h1 : (d : ℝ) ^ 2 ≤ 4 * n * μ := by
      rw [div_div, div_le_iff₀ (by positivity)] at hμlo; linarith
    have h2 : (d : ℝ) ^ 2 * (1 / μ) ≤ 4 * n := by
      rw [mul_one_div, div_le_iff₀ hμR]; linarith
    nlinarith
  · -- edges
    have hne : x ≠ y := G.ne_of_adj hxy
    refine (hpair x y).trans ?_
    rw [card_inter_of_adj h hxy]
    have hR1 := hP.R_ge
    have hRm : R ≤ 8 * m := hP.R_le
    have hs3 : (d : ℝ) / n * m * R ≤ 8 := hP.s3_hi
    have hlam : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
    have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    have hl : (ℓ : ℝ) ≤ 8 * R * μ := by
      have : (d : ℝ) ^ 2 / n ≤ 4 * μ := by linarith
      nlinarith
    have hdmR : (d : ℝ) * m * R ≤ 8 * n := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hnR] at hs3; linarith
    have hR2 : R ^ 2 * d ≤ 64 * n := by nlinarith
    have h1 : (ℓ : ℝ) ^ 2 / μ ^ 2 ≤ 64 * R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hl0 hl 2
      nlinarith
    calc (ℓ : ℝ) ^ 2 / μ ^ 2 * (4 / n ^ 2) ≤ 64 * R ^ 2 * (4 / n ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 256 * R ^ 2 / n ^ 2 := by ring
      _ ≤ 16384 / (n * d) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  · -- non-edges
    refine (hpair x y).trans ?_
    rw [card_inter_of_not_adj h hxy hnadj]
    have : (μ : ℝ) ^ 2 / (μ : ℝ) ^ 2 = 1 := div_self (by positivity)
    rw [this, one_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The loss of the common-neighbourhood tests. -/
noncomputable def bcn (c₁ : ℝ) : ℝ := 16384 * (64 / c₁ + 260)
end WLUpper
