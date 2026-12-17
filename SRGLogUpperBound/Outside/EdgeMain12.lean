import SRGLogUpperBound.Outside.EdgeNums12
import SRGLogUpperBound.Outside.EdgeTest12

/-! # Sampling around an edge. A positive fraction of the weight lies on sets of controlled size. -/

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m h : ℕ}

/-- `4096 m² ≤ λ` above the balanced range. -/
theorem above_lam_m (HA : AboveHyp G n d ℓ μ m h) : 4096 * (m : ℝ) ^ 2 ≤ ℓ := by
  have hlam := above_lam HA.range HA.pair HA.kappa_gt
  have hκ := HA.kappa_gt
  have hR1 : 1 ≤ edgeExcess d μ m := HA.pair.R_ge
  have h0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have h1 : 65536 * (m : ℝ) ^ 2 ≤ edgeExcess d μ m * ((d : ℝ) ^ 2 / n) := by
    have := mul_le_mul hR1 hκ.le (by positivity) (by linarith)
    linarith
  linarith

/-- `u = c_T n/d ≥ c_T m s^8/8` when `s^8 ≤ R`. -/
theorem above_us (HA : AboveHyp G n d ℓ μ m h) {s cT : ℝ} (hcT : 0 ≤ cT)
    (hs8 : s ^ 8 ≤ edgeExcess d μ m) : cT * m * s ^ 8 / 8 ≤ cT * n / d := by
  obtain ⟨hm2, hμ, hℓ, -, hnR, hd20, -⟩ := HA.range.basic
  have hdR : (0 : ℝ) < d := by linarith
  have hs3 : (d : ℝ) / n * m * edgeExcess d μ m ≤ 8 := HA.pair.s3_hi
  have h7 : (d : ℝ) * m * edgeExcess d μ m ≤ 8 * n := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hnR] at hs3; linarith
  have h8 : (d : ℝ) * m * s ^ 8 ≤ 8 * n := by
    have : (d : ℝ) * m * s ^ 8 ≤ d * m * edgeExcess d μ m :=
      mul_le_mul_of_nonneg_left hs8 (by positivity)
    linarith
  rw [le_div_iff₀ hdR]
  have := mul_le_mul_of_nonneg_left h8 hcT
  nlinarith

end Graph

/-- `c_T s^4 ≥ 4096016` and `u ≥ 2`. -/
theorem us_two {s cT S m us : ℝ} (hs1 : 1 ≤ s) (hcT : 0 < cT) (hS2 : 4096016 / cT ≤ S)
    (hSs : S ≤ s) (hm : 1 ≤ m) (hus : cT * m * s ^ 8 / 8 ≤ us) :
    4096016 ≤ cT * s ^ 4 ∧ 2 ≤ us := by
  have h5 : s ≤ s ^ 4 := pow_ge_self hs1 (by norm_num)
  have h1 : 4096016 / cT ≤ s := hS2.trans hSs
  rw [div_le_iff₀ hcT] at h1
  have h2 : 4096016 ≤ cT * s ^ 4 := by nlinarith
  refine ⟨h2, ?_⟩
  have h8 : s ^ 4 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
  have h3 : 4096016 ≤ cT * s ^ 8 := by nlinarith
  have h4 : 4096016 * 1 ≤ cT * s ^ 8 * m := mul_le_mul h3 hm (by norm_num) (by positivity)
  nlinarith

/-- The clique term: `n(2/s)^{1100}/(u - X) ≤ 1/40`. -/
theorem clique_term {s n us X : ℝ} (hs1 : 1 ≤ s) (hn0 : 0 ≤ n) (hn : n ≤ s ^ 1000)
    (hm : 40 * 2 ^ 1100 ≤ s ^ 100) (hX : X ≤ us / 2) (hus : 2 ≤ us) :
    n * (2 * (1 / s)) ^ 1100 / (us - X) ≤ 1 / 40 := by
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ us - X := by linarith
  have e : (2 * (1 / s)) ^ 1100 = 2 ^ 1100 / s ^ 1100 := by rw [mul_one_div, div_pow]
  rw [e]
  have h2 : n * (2 ^ 1100 / s ^ 1100) ≤ s ^ 1000 * (2 ^ 1100 / s ^ 1100) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h3 : s ^ 1000 * (2 ^ 1100 / s ^ 1100) = 2 ^ 1100 / s ^ 100 := by
    rw [show 1100 = 1000 + 100 by norm_num, pow_add]; field_simp
  have h4 : (2 : ℝ) ^ 1100 / s ^ 100 ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    generalize (2 : ℝ) ^ 1100 = P at hm ⊢
    linarith
  have h5 : n * (2 ^ 1100 / s ^ 1100) ≤ 1 / 40 := h2.trans (h3.trans_le h4)
  have h6 : 0 ≤ n * (2 ^ 1100 / s ^ 1100) := by positivity
  calc n * (2 ^ 1100 / s ^ 1100) / (us - X) ≤ n * (2 ^ 1100 / s ^ 1100) / 1 :=
        div_le_div_of_nonneg_left h6 one_pos h1
    _ ≤ 1 / 40 := by rw [div_one]; exact h5

/-- The total error of the level selection. -/
theorem edge_tot {H h : ℕ} {bs cy cT : ℝ} (hbs : 20 * (H : ℝ) + 8 ≤ bs) (hcT : 0 < cT)
    (hcT1 : cT ≤ 1) (hcy0 : 0 ≤ cy) (hcy : 300000 * ((H : ℝ) + 1) * cy ≤ cT) :
    512 * cy + 3 / 40 + ((H - h : ℕ) : ℝ) * (1 / (2 * bs) + 6144 * cy / cT) ≤ 1 / 2 := by
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hJ : ((H - h : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H h
  have hJ0 : (0 : ℝ) ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbs0 : 0 < bs := by linarith
  have a1 : (H : ℝ) * (1 / (2 * bs)) ≤ 1 / 40 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have a2 : cy / cT ≤ 1 / (300000 * ((H : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hcT (by positivity)]; linarith
  have a3 : (H : ℝ) * (6144 * cy / cT) ≤ 6144 / 300000 := by
    have e : (H : ℝ) * (6144 * cy / cT) = 6144 * (H * (cy / cT)) := by ring
    rw [e]
    have h1 : (H : ℝ) * (cy / cT) ≤ H * (1 / (300000 * ((H : ℝ) + 1))) := by gcongr
    have h2 : (H : ℝ) * (1 / (300000 * ((H : ℝ) + 1))) ≤ 1 / 300000 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have a4 : 512 * cy ≤ 512 / 300000 := by
    have : 300000 * cy ≤ 1 := by nlinarith
    linarith
  have hε : 0 ≤ 1 / (2 * bs) + 6144 * cy / cT := by positivity
  have a5 : ((H - h : ℕ) : ℝ) * (1 / (2 * bs) + 6144 * cy / cT) ≤
      (H : ℝ) * (1 / (2 * bs) + 6144 * cy / cT) := mul_le_mul_of_nonneg_right hJ hε
  have a6 : (H : ℝ) * (1 / (2 * bs) + 6144 * cy / cT) =
      (H : ℝ) * (1 / (2 * bs)) + (H : ℝ) * (6144 * cy / cT) := by ring
  linarith

section Graph2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m h : ℕ}

/-- **The counting step.** -/
theorem edge_count (HA : AboveHyp G n d ℓ μ m h) {H : ℕ} {bs : ℝ} (hbs : 20 * (H : ℝ) + 8 ≤ bs)
    (hb : bs < bH n d ℓ μ h) (hH : 1100 ≤ H) (heps : 2 * epsD H 1100 ≤ 1 / 40)
    {cT cy S : ℝ} (hcT : 0 < cT) (hcT1 : cT ≤ 1) (hcy0 : 0 ≤ cy)
    (hcy : 300000 * ((H : ℝ) + 1) * cy ≤ cT) (hS : 64000000 ≤ S) (hS2 : 4096016 / cT ≤ S)
    (hS3 : 40 * 2 ^ 1100 ≤ S) (hS4 : 16000 ≤ S) (hn : S ^ 1000 ≤ n) :
    ∃ a, h ≤ a ∧ a ≤ H ∧ n * d * (ℓ : ℝ) ^ a / (2 * ((H : ℝ) + 1)) ≤
      ∑ z : Fin a → V, ew G z * (if cy * edgeExcess d μ m ≤ (#(interU G z) : ℝ) ∧
        (#(interU G z) : ℝ) ≤ cT * n / d then 1 else 0) := by
  generalize hP : (2 : ℝ) ^ 1100 = P at hS3
  have HS := HA.range
  have hG := HS.srg
  obtain ⟨hm2, hμ, hℓ, -, hnR, hd20, -⟩ := HS.basic
  have hn' : 0 < n := by exact_mod_cast hnR
  have hdR : (0 : ℝ) < d := by linarith
  have hd' : 0 < d := by exact_mod_cast hdR
  have hℓR : (0 : ℝ) < ℓ := by linarith
  have hℓ' : 0 < ℓ := by exact_mod_cast hℓR
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set R := edgeExcess d μ m with hRdef
  have hS1 : 1 ≤ S := le_trans (by norm_num) hS
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (m : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  obtain ⟨hSs, hs100, hs8, hns⟩ := s_facts hS1 HA.pair.m_ge hn HA.R_gt
  rw [← hsdef] at hSs hs100 hs8 hns
  have hs1 : 1 ≤ s := hS1.trans hSs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hms : s ≤ m := by rw [← hs100]; exact pow_ge_self hs1 (by norm_num)
  have hms2 : s ^ 2 ≤ m := by rw [← hs100]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have hmS : S ≤ m := hSs.trans hms
  have hs64 : 64000000 ≤ s := hS.trans hSs
  have hsc : 4096016 / cT ≤ s := hS2.trans hSs
  have hmP : 40 * P ≤ m := hS3.trans hmS
  have hm16 : 16000 ≤ (m : ℝ) := hS4.trans hmS
  clear hS hS2 hS3 hS4 hn hSs hmS hS1 hsdef
  -- the basic ratios
  obtain ⟨hx1, hx2⟩ := above_ratio HS HA.pair HA.kappa_gt
  have hdℓ : (d : ℝ) ≤ 128 * m * ℓ := by
    rw [div_le_div_iff₀ (by positivity) hdR] at hx1; linarith
  have hℓd : 25 * (ℓ : ℝ) ≤ d / 40 := by
    rw [div_le_div_iff₀ hdR hm0] at hx2
    have : 16000 * (ℓ : ℝ) ≤ m * ℓ := mul_le_mul_of_nonneg_right hm16 hℓR.le
    linarith
  have hR1 : 1 ≤ R := HA.pair.R_ge
  have hℓm := above_lam_m HA
  have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm2]
  have hbs0 : 0 < bs := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith only [hbs, this]
  have hsμ := above_mu_ratio HA (by linarith) hb hs100
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := clique_nums hs64 hμ0 hsμ hℓm hms2
  -- the upper size `u = c_T n/d`
  have hus8 := above_us HA hcT.le hs8
  obtain ⟨hcs4, hus2⟩ := us_two hs1 hcT hsc le_rfl (by linarith only [hm2]) hus8
  have hX := clique_X hs1 hcT hsc hm0.le hℓR hdℓ hus8
  have hXus : (m : ℝ) + 4 / (1 / (100 * s ^ 2)) * (5 * d / (ℓ * (1 / s) ^ 2)) < cT * n / d := by
    linarith only [hX, hus2]
  -- the clique lemma, averaged
  have hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2 := by
    have := HA.pair.mu_hi; rwa [le_div_iff₀ hnR] at this
  have hbig := edge_big (k := 1100) (H := H) HS hμn (t := 1 / (100 * s ^ 2)) (q := 1 / s)
    (us := cT * n / d) (by positivity) (by positivity)
    (by rw [mul_one_div, div_le_one hs0]; linarith only [hs64]) (le_of_eq (by field_simp))
    (by norm_num) hH h1 h2 h3 h4 h5 h6 hXus (by linarith only [hℓm, hm4]) (by linarith only [hℓ, hℓm, hm4])
    (above_n2 HA)
  have hct := clique_term hs1 (Nat.cast_nonneg n) hns (by rw [hs100, hP]; exact hmP)
    hX hus2
  have hη : ∑ z : Fin H → V, ew G z * (if cT * n / d < (#(interU G z) : ℝ) then 1 else 0) ≤
      3 / 40 * (n * d * (ℓ : ℝ) ^ H) := by
    refine hbig.trans ?_
    have hnd : (0 : ℝ) ≤ n * d := by positivity
    have a1 : (n : ℝ) * d * (2 * epsD H 1100 + n * (2 * (1 / s)) ^ 1100 /
        (cT * n / d - (m + 4 / (1 / (100 * s ^ 2)) * (5 * d / (ℓ * (1 / s) ^ 2))))) ≤
        n * d * (2 / 40) :=
      mul_le_mul_of_nonneg_left ((add_le_add heps hct).trans (by norm_num)) hnd
    have a2 : 25 * (n : ℝ) * ℓ ≤ n * d / 40 := by
      have := mul_le_mul_of_nonneg_left hℓd hnR.le
      linarith only [this]
    have a3 : (0 : ℝ) ≤ (ℓ : ℝ) ^ H := by positivity
    have a4 := mul_le_mul_of_nonneg_right (add_le_add a1 a2) a3
    generalize (2 * (1 / s) : ℝ) ^ 1100 = Q at a4 ⊢
    linarith only [a4]
  -- the level selection
  have hhH : h ≤ H := by have := HA.h_le; omega
  obtain ⟨a, ha1, ha2, ha3⟩ := edge_level hG hn' hd' hℓ' hhH (y := cy * R) (us := cT * n / d)
    (ε₁ := 1 / (2 * bs)) (ε₂ := 6144 * cy / cT) (ε₃ := 512 * cy) (η := 3 / 40)
    (by positivity) (by linarith only [hus2])
    (fun a ha => by
      have := above_bad HA hbs0 hb ha
      have e : (n : ℝ) * (μ : ℝ) ^ a / (2 * d * (ℓ : ℝ) ^ a) =
          (n : ℝ) * (μ : ℝ) ^ a / (d * (ℓ : ℝ) ^ a) / 2 := by ring
      rw [e]
      have e2 : 1 / (2 * bs) = 1 / bs / 2 := by ring
      rw [e2]; linarith only [this])
    (above_jump HA hcy0 hcT hus2) (above_small HA hcy0) hη (edge_tot hbs hcT hcT1 hcy0 hcy)
  refine ⟨a, ha1, ha2, le_trans ?_ ha3⟩
  have hJ : ((H - h : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H h
  have hW : (0 : ℝ) ≤ n * d * (ℓ : ℝ) ^ a := by positivity
  exact div_le_div_of_nonneg_left hW (by positivity) (by linarith only [hJ])

end Graph2

/-- The number of draws `H`: `2 ε_D(H, 1100) ≤ 1/40`. -/
theorem exists_H : ∃ H : ℕ, 1100 ≤ H ∧ 2 * epsD H 1100 ≤ 1 / 40 := by
  generalize hC : (17 / 16 : ℝ) ^ 1100 * 16 ^ (1100 - 1) = C
  have hC0 : 0 < C := by rw [← hC]; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (80 * C))
    (by norm_num : (17 / 20 : ℝ) < 1)
  refine ⟨1100 + j, by omega, ?_⟩
  have e : epsD (1100 + j) 1100 = C * (17 / 20) ^ j := by
    unfold epsD
    rw [← hC, show 1100 + j - 1100 = j by omega, pow_add]
    have : (17 / 20 : ℝ) ^ j = (17 / 16) ^ j * (4 / 5) ^ j := by
      rw [← mul_pow]; norm_num
    rw [this]
    generalize (17 / 16 : ℝ) ^ 1100 = A
    generalize (16 : ℝ) ^ (1100 - 1) = B
    ring
  rw [e]
  have h1 : C * (17 / 20) ^ j ≤ C * (1 / (80 * C)) := mul_le_mul_of_nonneg_left hj.le hC0.le
  have h2 : C * (1 / (80 * C)) = 1 / 80 := by field_simp
  linarith

end WLUpper
