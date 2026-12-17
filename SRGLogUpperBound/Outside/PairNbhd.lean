import SRGLogUpperBound.Sparse.RecursionAux

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- The expected number of ordered witnesses for a pair, counting multiplicities. -/
noncomputable def pairCount (G : SimpleGraph V) [DecidableRel G.Adj] (D : FDist (St V))
    (x y : V) := ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w

open Classical in
/-- **Lemma 8.5, third bound.** -/
theorem pair_counts (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (U D : FDist (St V)) {s πU t πV c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hπV : 0 ≤ πV * t / n)
    (hUsz : U.AllSupp fun st => (#st.1 : ℝ) ≤ 4 * s) (hUi : ∀ z, incl U z ≤ πU * s / n)
    (hDi : ∀ z, incl D z ≤ πV * t / n)
    (hD2 : ∀ z w, z ≠ w → incl2 D z w ≤
      c * (1 + R * (if G.Adj z w then 1 else 0)) * incl2 (U.bind (nbhdK G)) z w)
    {x y : V} (hxy : x ≠ y) :
    pairCount G D x y ≤ 2 * R * ((d : ℝ) ^ 2 / n) * (πV * t / n) +
      c * ((d : ℝ) ^ 4 * (2 * (πU * s / n ^ 2) +
        (3 + 12 * C₀ + 4 * C₀ ^ 2) * (4 * πU * s ^ 2 / n ^ 2)) +
        R * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) * (d * (πU * s / n))) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hπU : 0 ≤ πU * s / n := (incl_nonneg U x).trans (hUi x)
  set NU := U.bind (nbhdK G) with hNU
  have hNUi : ∀ z, incl NU z ≤ d * (πU * s / n) := by
    intro z
    refine (incl_bind_nbhdK U z).trans ?_
    calc ∑ z' ∈ nbhd G z, incl U z' ≤ ∑ _z' ∈ nbhd G z, πU * s / n := sum_le_sum fun z' _ => hUi z'
      _ = d * (πU * s / n) := by rw [sum_const, card_nbhd h, nsmul_eq_mul]
  unfold pairCount
  -- split the witnesses
  have hsplit : ∀ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w ≤
      (if z ∈ nbhd G y then πV * t / n else 0) +
        ∑ w ∈ nbhd G y, c * (1 + R * (if G.Adj z w then 1 else 0)) * incl2 NU z w := by
    intro z _
    by_cases hz : z ∈ nbhd G y
    · rw [ite_eq_left hz, ← add_sum_erase _ _ hz, incl2_self, ← add_sum_erase _ _ hz]
      have h1 : ∑ w ∈ (nbhd G y).erase z, incl2 D z w ≤
          ∑ w ∈ (nbhd G y).erase z, c * (1 + R * (if G.Adj z w then 1 else 0)) * incl2 NU z w :=
        sum_le_sum fun w hw => hD2 z w (ne_of_mem_erase hw).symm
      have h2 : 0 ≤ c * (1 + R * (if G.Adj z z then 1 else 0)) * incl2 NU z z := by
        have : 0 ≤ 1 + R * (if G.Adj z z then (1 : ℝ) else 0) := by split_ifs <;> linarith
        exact mul_nonneg (mul_nonneg hc this) (incl2_nonneg _ _ _)
      linarith [hDi z]
    · rw [ite_eq_right hz, zero_add]
      exact sum_le_sum fun w hw => hD2 z w (fun hzw => hz (hzw ▸ hw))
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib]
  -- common witnesses
  have hA : ∑ z ∈ nbhd G x, (if z ∈ nbhd G y then πV * t / n else 0) ≤
      2 * R * ((d : ℝ) ^ 2 / n) * (πV * t / n) := by
    rw [← sum_filter]
    have hfil : (nbhd G x).filter (fun z => z ∈ nbhd G y) = nbhd G x ∩ nbhd G y := by
      ext z; simp
    rw [hfil, sum_const, nsmul_eq_mul]
    have hcod : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := by
      by_cases hadj : G.Adj x y
      · rw [card_inter_of_adj h hadj]; exact hP.lam_le
      · rw [card_inter_of_not_adj h hxy hadj]
        have := hP.mu_hi
        have hk : 0 ≤ (d : ℝ) ^ 2 / n := by positivity
        nlinarith
    exact mul_le_mul_of_nonneg_right hcod hπV
  -- distinct witnesses
  have hB : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
      c * (1 + R * (if G.Adj z w then 1 else 0)) * incl2 NU z w ≤
      c * ((d : ℝ) ^ 4 * (2 * (πU * s / n ^ 2) +
        (3 + 12 * C₀ + 4 * C₀ ^ 2) * (4 * πU * s ^ 2 / n ^ 2)) +
        R * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) * (d * (πU * s / n))) := by
    have e : ∀ z w, c * (1 + R * (if G.Adj z w then (1 : ℝ) else 0)) * incl2 NU z w =
        c * incl2 NU z w + c * R * (if G.Adj z w then incl2 NU z w else 0) := by
      intro z w; split_ifs <;> ring
    simp_rw [e, sum_add_distrib]
    have hB1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 NU z w ≤
        (d : ℝ) ^ 4 * (2 * (πU * s / n ^ 2) +
          (3 + 12 * C₀ + 4 * C₀ ^ 2) * (4 * πU * s ^ 2 / n ^ 2)) := by
      calc ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 NU z w ≤
            ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, ∑ z' ∈ nbhd G z, ∑ w' ∈ nbhd G w, incl2 U z' w' :=
            sum_le_sum fun z _ => sum_le_sum fun w _ => incl2_bind_nbhdK U z w
        _ = (d : ℝ) ^ 4 * ∑ z', ∑ w', Q2 G d x z' * incl2 U z' w' * Q2 G d y w' :=
            sum_nbhd4 hd (incl2 U) x y
        _ ≤ (d : ℝ) ^ 4 * (2 * (πU * s / n ^ 2) +
            (3 + 12 * C₀ + 4 * C₀ ^ 2) * (4 * πU * s ^ 2 / n ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hrow : ∀ z, ∑ w, incl2 U z w ≤ n * (4 * πU * s ^ 2 / n ^ 2) := by
              intro z
              refine (sum_incl2_le U hUsz z).trans ?_
              have : 4 * s * incl U z ≤ 4 * s * (πU * s / n) :=
                mul_le_mul_of_nonneg_left (hUi z) (by positivity)
              calc 4 * s * incl U z ≤ 4 * s * (πU * s / n) := this
                _ = n * (4 * πU * s ^ 2 / n ^ 2) := by field_simp
            refine smooth_core h hP hn hd (incl2 U) (fun z w => incl2_nonneg _ _ _)
              hrow (fun w => ?_) (fun z w => ?_) x y
            · calc ∑ z, incl2 U z w = ∑ z, incl2 U w z := sum_congr rfl fun z _ => incl2_comm _ _ _
                _ ≤ n * (4 * πU * s ^ 2 / n ^ 2) := hrow w
            · calc incl2 U z w ≤ incl U z := incl2_le_incl U z w
                _ ≤ πU * s / n := hUi z
                _ = n * (πU * s / n ^ 2) := by field_simp
    have hB2 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then incl2 NU z w else 0) ≤
        (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) * (d * (πU * s / n)) := by
      calc ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then incl2 NU z w else 0) ≤
            ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then d * (πU * s / n) else 0) :=
            sum_le_sum fun z _ => sum_le_sum fun w _ => by
              split_ifs
              · exact (incl2_le_incl _ _ _).trans (hNUi z)
              · exact le_rfl
        _ = (eST G (nbhd G x) (nbhd G y) : ℝ) * (d * (πU * s / n)) := by
            rw [eST_eq_sum₂, sum_mul]
            refine sum_congr rfl fun z _ => ?_
            rw [sum_mul]
            exact sum_congr rfl fun w _ => by split_ifs <;> simp
        _ ≤ (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) * (d * (πU * s / n)) :=
            mul_le_mul_of_nonneg_right (threewalk h hP hn hd hxy) (by positivity)
    have h1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, c * incl2 NU z w =
        c * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 NU z w := by
      rw [mul_sum]; simp only [mul_sum]
    have h2 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, c * R * (if G.Adj z w then incl2 NU z w else 0) =
        c * R * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then incl2 NU z w else 0) := by
      rw [mul_sum]; simp only [mul_sum]
    rw [h1, h2]
    have := mul_le_mul_of_nonneg_left hB1 hc
    have := mul_le_mul_of_nonneg_left hB2 (mul_nonneg hc (by linarith : (0 : ℝ) ≤ R))
    nlinarith
  linarith

end WLUpper
