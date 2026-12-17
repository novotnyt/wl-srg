/-
# Proposition 9.3: small edge excess

The factor is the neighbourhood `N(z)` of a uniformly random vertex `z` (`nbhdFactor`), with
reference density `τ = d/n` (so `u = 1`), `I = 5`, `H = 1`, `E = 2R` and `ρ = 1/30`:

* (F1) `Pr(x ∈ N(z)) = d/n` and `Pr(x, y ∈ N(z)) = |N(x) ∩ N(y)|/n ≤ 2Rτ²`;
* (F2) by Chebyshev's inequality and Lemma 8.1 (`nbhdFactor_conc`);
* (F3) `R²L⁵ν₀ = O(R⁷/m) = O(m^{-5/12})`;
* (F4) `τ = O(1/m)` and `κτ⁵ = O(1/m)`.

Lemma 9.2 then gives outcomes of size `Θ(δ(n/d)²)` with `R²ν(T) = O(n^{-1/30})`,
`Pr(x ∈ T) = O(δ/κ)` and `Pr(x, y ∈ T) = O(R¹⁰)(δ/κ)²` for edges, which is (A1)–(A3) with
`c = 1/12`.
-/
import SRGLogUpperBound.Sparse.RecursionMain
import SRGLogUpperBound.Sparse.Regimes

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- The factor of Proposition 9.3: the neighbourhood of a uniformly random vertex, with the vertex
as its defining vertex. -/
noncomputable def nbhdFactor [Nonempty V] : FDist (St V) :=
  (FDist.uniform V).map fun z => (nbhd G z, {z})

section Factor

variable [Nonempty V]

theorem incl_nbhdFactor (h : G.IsSRGWith n d ℓ μ) (x : V) :
    incl (nbhdFactor G) x = (d : ℝ) / n := by
  rw [incl, nbhdFactor, FDist.prob_map]
  exact prob_mem_nbhd h x

theorem incl2_nbhdFactor (h : G.IsSRGWith n d ℓ μ) (x y : V) :
    incl2 (nbhdFactor G) x y = (#(nbhd G x ∩ nbhd G y) : ℝ) / n := by
  rw [incl2, nbhdFactor, FDist.prob_map]
  exact prob_mem_nbhd₂ h x y

theorem nbhdFactor_vis : (nbhdFactor G).AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ 1 :=
  FDist.allSupp_map fun z _ => ⟨vis_nbhd (mem_singleton_self z), by simp⟩

/-- **(F2)** for the factor `N(z)`. -/
theorem nbhdFactor_conc (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {ρ : ℝ} (hw : 4000 ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 2))
    (hρ : 8000 * (n : ℝ) ^ (-ρ / 2) ≤ 1) (S : Finset V)
    (hS1 : ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S)
    (hS2 : R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2)) :
    1 - 1 / (100 * ((5 : ℕ) : ℝ)) ≤ (nbhdFactor G).prob fun f =>
      (d : ℝ) / n * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * ((d : ℝ) / n) * #S := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set a : ℝ := (d : ℝ) / n * #S with ha
  have ha4 : 4000 ≤ a := hw.trans hS1
  have ha0 : 0 < a := by linarith
  have hS0 : (0 : ℝ) < #S := by
    by_contra hc; push Not at hc
    have : a ≤ 0 := by rw [ha]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  rw [nbhdFactor, FDist.prob_map]
  set U := FDist.uniform V
  have hmean := nbhd_mean h (G := G) S
  have hvar := nbhd_var h hP hn S
  rw [← ha] at hmean hvar
  have hcheb := U.chebyshev (fun z => (#(nbhd G z ∩ S) : ℝ)) (c := a / 2) (by linarith)
  rw [hmean] at hcheb
  -- the bad event
  have hbad : U.prob (fun z => ¬ (a / 2 ≤ #(S ∩ nbhd G z) ∧ (#(S ∩ nbhd G z) : ℝ) ≤ 3 * a)) ≤
      1 / (100 * ((5 : ℕ) : ℝ)) := by
    refine le_trans (U.prob_mono fun z _ hz => ?_) (hcheb.trans ?_)
    · rw [inter_comm] at hz
      rw [not_and_or] at hz
      rcases hz with h1 | h1
      · push Not at h1; rw [abs_sub_comm, le_abs]; left; linarith
      · push Not at h1; rw [le_abs]; left; linarith
    · refine (div_le_div_of_nonneg_right hvar (by positivity)).trans ?_
      have e : (a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) / (a / 2) ^ 2 =
          4 / a + 8 * (R * nu G S) := by
        unfold nu; rw [ha]; field_simp; ring
      rw [e]
      have h1 : 4 / a ≤ 1 / 1000 := by
        rw [div_le_iff₀ ha0]; linarith
      have h2 : R * nu G S ≤ (n : ℝ) ^ (-ρ / 2) := by
        have hν := nu_nonneg (G := G) S
        have : R * nu G S ≤ R ^ 2 * nu G S := by
          apply mul_le_mul_of_nonneg_right _ hν
          have := hP.R_ge; nlinarith
        linarith
      push_cast
      linarith
  rw [U.prob_not] at hbad
  have hmono : U.prob (fun z => a / 2 ≤ #(S ∩ nbhd G z) ∧ (#(S ∩ nbhd G z) : ℝ) ≤ 3 * a) ≤
      U.prob (fun z => (d : ℝ) / n * #S / 2 ≤ #(S ∩ nbhd G z) ∧
        (#(S ∩ nbhd G z) : ℝ) ≤ 3 * ((d : ℝ) / n) * #S) :=
    U.prob_mono fun z _ hz => ⟨by have := hz.1; rw [ha] at this; linarith,
      by have := hz.2; rw [ha] at this; linarith⟩
  linarith

end Factor

/-! ### Proposition 9.3 -/

/-- `A ≤ n^α` once `n ≥ ⌈A^{1/α}⌉₊`. -/
theorem le_rpow_of_ceil_le {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) {n : ℕ}
    (hn : ⌈A ^ (1 / α)⌉₊ ≤ n) : A ≤ (n : ℝ) ^ α :=
  le_rpow_of_rpow_inv_le hA hα ((Nat.le_ceil _).trans (by exact_mod_cast hn))

theorem toDistr_pr {V : Type} [Fintype V] [DecidableEq V] (F : FDist (Finset V))
    (P : Finset V → Prop) [DecidablePred P] : (FDist.toDistr F).pr P = F.prob P := rfl

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Proposition 9.3** (small edge excess). -/
theorem smallExcessAdm : SmallExcessAdm := by
  intro C₀ hC₀8
  have hC₀ : 1 ≤ C₀ := by linarith
  obtain ⟨C, K, hC1, hK0, hrec⟩ := recursion 5 (by norm_num) (ρ := 1 / 30) (by norm_num) hC₀ 1
  refine ⟨C, hC1, fun δ hδ hδ1 => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hrec δ hδ hδ1
  obtain ⟨T1, hT1⟩ : ∃ T, T = ⌈(C₀ * 4000 ^ 2) ^ (1 / (1 / 10 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = ⌈(8000 : ℝ) ^ (1 / (1 / 60 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = ⌈(4000 ^ 5 * (C₀ + 1)) ^ (1 / (1 / 120 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ T, T = ⌈(C₀ ^ 6) ^ (1 / (1 / 15 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ T, T = ⌈(60 * C) ^ (1 / (1 / 60 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ T, T = ⌈(C ^ 13) ^ (1 / (11 / 120 : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ T, T = ⌈(2 ^ 10 * C ^ 13) ^ (1 / (1 / 120 : ℝ))⌉₊ := ⟨_, rfl⟩
  refine ⟨N₁ + T1 + T2 + T3 + T4 + T5 + T6 + T7 + 2, ⌈K⌉₊, ?_⟩
  intro V _ _ G _ n d ℓ μ m m' R H hP hR hN₀
  /- ### Basic facts -/
  have hn : 0 < n := by have := H.half; omega
  have : Nonempty V := by rw [← Fintype.card_pos_iff, H.srg.card]; exact hn
  have hd : 0 < d := by have := H.mu_pos; have := H.mu_lt; omega
  have hdn : d ≤ n := by have := H.half; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hm1, -, hRd, hR2, hdn', hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hR1 := hP.R_ge
  have hm0 : 0 < m' := by linarith
  have h1 : C₀ * 4000 ^ 2 ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have h2 : (8000 : ℝ) ≤ (n : ℝ) ^ (1 / 60 : ℝ) :=
    le_rpow_of_ceil_le (by norm_num) (by norm_num) (by omega)
  have h3 : 4000 ^ 5 * (C₀ + 1) ≤ (n : ℝ) ^ (1 / 120 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have h4 : C₀ ^ 6 ≤ (n : ℝ) ^ (1 / 15 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have h5 : 60 * C ≤ (n : ℝ) ^ (1 / 60 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have h6 : C ^ 13 ≤ (n : ℝ) ^ (11 / 120 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have h7 : 2 ^ 10 * C ^ 13 ≤ (n : ℝ) ^ (1 / 120 : ℝ) :=
    le_rpow_of_ceil_le (by positivity) (by norm_num) (by omega)
  have hpow : ∀ a b : ℝ, (n : ℝ) ^ (a + b) = (n : ℝ) ^ a * (n : ℝ) ^ b :=
    fun a b => Real.rpow_add hnR a b
  have hnpos : ∀ a : ℝ, 0 < (n : ℝ) ^ a := fun a => Real.rpow_pos_of_pos hnR a
  have hm10 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ m' := hP.m_ge
  -- `n/d ≥ m'/C₀`
  have hnd : 4000 ^ 2 ≤ (n : ℝ) / d := by
    have h8 : (d : ℝ) / n * m' ≤ C₀ := by
      have := hP.s3_hi
      have : (d : ℝ) / n * m' ≤ (d : ℝ) / n * m' * R := le_mul_of_one_le_right (by positivity) hR1
      linarith
    have h9 : m' ≤ C₀ * ((n : ℝ) / d) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR] at h8
      rw [mul_div_assoc', le_div_iff₀ hdR]; linarith
    have h10 : C₀ * 4000 ^ 2 ≤ C₀ * ((n : ℝ) / d) := h1.trans (hm10.trans h9)
    exact le_of_mul_le_mul_left h10 (by linarith)
  have hw : 4000 ≤ ((n : ℝ) / d) ^ ((1 : ℝ) / 2) := by
    have := Real.rpow_le_rpow (by positivity) hnd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [sq_rpow_half (by norm_num)] at this
  have h8000 : 8000 * (n : ℝ) ^ (-(1 / 30 : ℝ) / 2) ≤ 1 := by
    rw [show -(1 / 30 : ℝ) / 2 = -(1 / 60) by norm_num, Real.rpow_neg hnR.le, ← div_eq_mul_inv,
      div_le_one (hnpos _)]
    exact h2
  /- ### (F1)–(F4) -/
  have hτ : (0 : ℝ) < d / n := by positivity
  have hu1 : (d : ℝ) / n * n / d = 1 := by field_simp
  have hu : (1 : ℝ) ≤ (d : ℝ) / n * n / d := by rw [hu1]
  have hF1 : ∀ x, incl (nbhdFactor G) x ≤ 1 * ((d : ℝ) / n) := fun x => by
    rw [incl_nbhdFactor H.srg, one_mul]
  have hF1' : ∀ x y, x ≠ y → incl2 (nbhdFactor G) x y ≤ 2 * R * ((d : ℝ) / n) ^ 2 := by
    intro x y hxy
    rw [incl2_nbhdFactor H.srg, div_le_iff₀ hnR]
    have e : 2 * R * ((d : ℝ) / n) ^ 2 * n = 2 * R * ((d : ℝ) ^ 2 / n) := by field_simp
    rw [e]
    by_cases hadj : G.Adj x y
    · rw [card_inter_of_adj H.srg hadj]; exact hP.lam_le
    · rw [card_inter_of_not_adj H.srg hxy hadj]
      have := hP.mu_hi
      have : (0 : ℝ) ≤ (d : ℝ) ^ 2 / n := by positivity
      nlinarith
  have hF2 := fun S hS1 hS2 =>
    nbhdFactor_conc H.srg hP hn hd (ρ := 1 / 30) hw h8000 S hS1 hS2
  have hF3 : R ^ 2 * (400 * ((5 : ℕ) : ℝ) * (2 * R)) ^ 5 *
      ((d : ℝ) / n + 1 / (m' * ((d : ℝ) / n * n / d))) ≤ (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    rw [hu1, mul_one]
    have hν : (d : ℝ) / n + 1 / m' ≤ (C₀ + 1) / m' := by rw [add_div]; linarith
    have e : R ^ 2 * (400 * ((5 : ℕ) : ℝ) * (2 * R)) ^ 5 = 4000 ^ 5 * R ^ 7 := by push_cast; ring
    rw [e]
    have hR7 : R ^ 7 ≤ m' ^ ((7 : ℝ) / 12) := by
      have h := pow_le_pow_left₀ (by linarith) hR 7
      have e : (m' ^ ((1 : ℝ) / 12)) ^ (7 : ℕ) = m' ^ ((7 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
      rwa [e] at h
    have hm712 : m' ^ ((7 : ℝ) / 12) / m' = m' ^ (-(5 : ℝ) / 12) := by
      rw [← Real.rpow_sub_one hm0.ne']; norm_num
    have hm512 : m' ^ (-(5 : ℝ) / 12) ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      have := Real.rpow_le_rpow_of_nonpos (hnpos _) hm10 (by norm_num : -(5 : ℝ) / 12 ≤ 0)
      rwa [← Real.rpow_mul hnR.le, show (1 / 10 : ℝ) * (-(5 : ℝ) / 12) = -(1 : ℝ) / 24 by
        norm_num] at this
    have hsplit : (n : ℝ) ^ (-(1 : ℝ) / 24) = (n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ)) := by
      rw [← hpow]; norm_num
    have hsmall : 4000 ^ 5 * (C₀ + 1) * (n : ℝ) ^ (-(1 / 120 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_le_one (hnpos _)]; exact h3
    calc 4000 ^ 5 * R ^ 7 * ((d : ℝ) / n + 1 / m') ≤ 4000 ^ 5 * R ^ 7 * ((C₀ + 1) / m') :=
          mul_le_mul_of_nonneg_left hν (by positivity)
      _ = 4000 ^ 5 * (C₀ + 1) * (R ^ 7 / m') := by ring
      _ ≤ 4000 ^ 5 * (C₀ + 1) * (m' ^ ((7 : ℝ) / 12) / m') := by gcongr
      _ = 4000 ^ 5 * (C₀ + 1) * m' ^ (-(5 : ℝ) / 12) := by rw [hm712]
      _ ≤ 4000 ^ 5 * (C₀ + 1) * (n : ℝ) ^ (-(1 : ℝ) / 24) := by gcongr
      _ = (4000 ^ 5 * (C₀ + 1) * (n : ℝ) ^ (-(1 / 120 : ℝ))) * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
          rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(1 / 30 : ℝ)) := mul_le_mul_of_nonneg_right hsmall (hnpos _).le
      _ = (n : ℝ) ^ (-(1 / 30 : ℝ)) := one_mul _
  have hm'n : 1 / m' ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [Real.rpow_neg hnR.le, ← one_div]
    exact one_div_le_one_div_of_le (hnpos _) hm10
  have hsplit2 : (n : ℝ) ^ (-(1 / 10 : ℝ)) =
      (n : ℝ) ^ (-(1 / 15 : ℝ)) * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by rw [← hpow]; norm_num
  have hC₀6 : C₀ ^ 6 * (n : ℝ) ^ (-(1 / 15 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_le_one (hnpos _)]; exact h4
  have hF4a : (d : ℝ) / n ≤ (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    have hC₀le : C₀ ≤ C₀ ^ 6 := by
      have : (1 : ℝ) ≤ C₀ ^ 5 := one_le_pow₀ hC₀
      nlinarith
    calc (d : ℝ) / n ≤ C₀ / m' := hdn'
      _ = C₀ * (1 / m') := by ring
      _ ≤ C₀ ^ 6 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := mul_le_mul hC₀le hm'n (by positivity) (by positivity)
      _ = (C₀ ^ 6 * (n : ℝ) ^ (-(1 / 15 : ℝ))) * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by rw [hsplit2]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(1 / 30 : ℝ)) := mul_le_mul_of_nonneg_right hC₀6 (hnpos _).le
      _ = (n : ℝ) ^ (-(1 / 30 : ℝ)) := one_mul _
  have hF4b : (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 5 ≤ (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    have hτ5 : ((d : ℝ) / n) ^ 5 ≤ (C₀ / m') ^ 5 := pow_le_pow_left₀ (by positivity) hdn' 5
    have e : C₀ * m' ^ 4 * (C₀ / m') ^ 5 = C₀ ^ 6 * (1 / m') := by field_simp
    calc (d : ℝ) ^ 2 / n * ((d : ℝ) / n) ^ 5 ≤ C₀ * m' ^ 4 * (C₀ / m') ^ 5 :=
          mul_le_mul hP.kappa_hi hτ5 (by positivity) (by positivity)
      _ = C₀ ^ 6 * (1 / m') := e
      _ ≤ C₀ ^ 6 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hm'n (by positivity)
      _ = (C₀ ^ 6 * (n : ℝ) ^ (-(1 / 15 : ℝ))) * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by rw [hsplit2]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(1 / 30 : ℝ)) := mul_le_mul_of_nonneg_right hC₀6 (hnpos _).le
      _ = (n : ℝ) ^ (-(1 / 30 : ℝ)) := one_mul _
  /- ### Lemma 9.2 -/
  obtain ⟨D, hDsupp, hDincl, hDincl2⟩ := hN₁ V G n d ℓ μ m' R H.srg hP hd hdn (by omega)
    (nbhdFactor G) ((d : ℝ) / n) 1 (2 * R) hτ hu le_rfl (by linarith) nbhdFactor_vis hF1 hF1'
    hF2 hF3 hF4a hF4b
  /- ### The admissible distribution -/
  have hn2 : 2 ≤ n := by omega
  have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog : Real.log n ≤ 60 * (n : ℝ) ^ (1 / 60 : ℝ) := by
    have := Real.log_le_rpow_div hnR.le (by norm_num : (0 : ℝ) < 1 / 60)
    rw [div_eq_mul_inv] at this; norm_num at this ⊢; linarith
  have hn30 : (n : ℝ) ^ (-(1 / 30 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hnR.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hsplit3 : (n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) ^ (1 / 60 : ℝ) = (n : ℝ) ^ (-(1 / 60 : ℝ)) := by
    rw [← hpow]; norm_num
  have h60 : 60 * C * (n : ℝ) ^ (-(1 / 60 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, div_le_one (hnpos _)]; exact h5
  have hm11 : (n : ℝ) ^ (11 / 120 : ℝ) ≤ m' ^ (1 - 1 / 12 : ℝ) := by
    have := Real.rpow_le_rpow (hnpos _).le hm10 (by norm_num : (0 : ℝ) ≤ 11 / 12)
    rwa [← Real.rpow_mul hnR.le, show (1 / 10 : ℝ) * (11 / 12) = 11 / 120 by norm_num,
      show (11 / 12 : ℝ) = 1 - 1 / 12 by norm_num] at this
  have hm1' : (n : ℝ) ^ (1 / 120 : ℝ) ≤ m' ^ (1 / 12 : ℝ) := by
    have := Real.rpow_le_rpow (hnpos _).le hm10 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rwa [← Real.rpow_mul hnR.le, show (1 / 10 : ℝ) * (1 / 12) = 1 / 120 by norm_num] at this
  have hκ0 : 0 ≤ δ / ((d : ℝ) ^ 2 / n) := by positivity
  refine ⟨FDist.toDistr (D.map Prod.fst), ⟨fun T hT => ?_, fun x => ?_, fun x y hxy => ?_⟩,
    fun T hT => ?_⟩
  · -- (A1), (A2)
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨-, -, hlo, hhi, hν⟩ := hDsupp st hst
    have hT0 : 0 < (#st.1 : ℝ) := lt_of_lt_of_le (by positivity) hlo
    have hνdef : (eST G st.1 st.1 : ℝ) / (#st.1 : ℝ) ^ 2 = nu G st.1 := rfl
    refine ⟨card_pos.1 (by exact_mod_cast hT0), hlo, hhi, ?_, ?_⟩
    · rw [hνdef]
      have := mul_le_mul_of_nonneg_left hn30 (by linarith : (0 : ℝ) ≤ C)
      linarith
    · rw [hνdef, le_div_iff₀ hlog0]
      have hν0 := nu_nonneg (G := G) st.1
      have hRν : R * nu G st.1 ≤ R ^ 2 * nu G st.1 := by
        apply mul_le_mul_of_nonneg_right _ hν0; nlinarith
      calc R * nu G st.1 * Real.log n ≤ C * (n : ℝ) ^ (-(1 / 30 : ℝ)) *
            (60 * (n : ℝ) ^ (1 / 60 : ℝ)) :=
            mul_le_mul (hRν.trans hν) hlog hlog0.le (by positivity)
        _ = 60 * C * ((n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) ^ (1 / 60 : ℝ)) := by ring
        _ = 60 * C * (n : ℝ) ^ (-(1 / 60 : ℝ)) := by rw [hsplit3]
        _ ≤ 1 := h60
  · -- (A3), vertices
    rw [toDistr_pr, FDist.prob_map]
    have h1 := hDincl x
    simp only [one_pow, mul_one] at h1
    refine h1.trans ?_
    have e : C * C ^ 12 = C ^ 13 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (h6.trans hm11) hκ0
  · -- (A3), edges
    rw [toDistr_pr, FDist.prob_map]
    have h1 := hDincl2 x y hxy
    simp only [one_pow, mul_one, hu1, div_one] at h1
    refine h1.trans ?_
    have hR10 : R ^ 10 ≤ m' ^ ((10 : ℝ) / 12) := by
      have h := pow_le_pow_left₀ (by linarith) hR 10
      have e : (m' ^ ((1 : ℝ) / 12)) ^ (10 : ℕ) = m' ^ ((10 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
      rwa [e] at h
    have hRR : (2 * R) ^ (2 * 5 - 1) * (1 + R) ≤ 2 ^ 10 * R ^ 10 := by
      have e : (2 * R) ^ (2 * 5 - 1) = 2 ^ 9 * R ^ 9 := by norm_num [mul_pow]
      rw [e]
      have : 1 + R ≤ 2 * R := by linarith
      have h9 : 0 ≤ 2 ^ 9 * R ^ 9 := by positivity
      calc 2 ^ 9 * R ^ 9 * (1 + R) ≤ 2 ^ 9 * R ^ 9 * (2 * R) := mul_le_mul_of_nonneg_left this h9
        _ = 2 ^ 10 * R ^ 10 := by ring
    have hm12 : m' ^ ((1 : ℝ) / 12) * m' ^ ((10 : ℝ) / 12) = m' ^ (1 - 1 / 12 : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    have hκ2 : 0 ≤ (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := sq_nonneg _
    calc C * C ^ 12 * (2 * R) ^ (2 * 5 - 1) * (1 + R) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 =
          C ^ 13 * ((2 * R) ^ (2 * 5 - 1) * (1 + R)) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
      _ ≤ C ^ 13 * (2 ^ 10 * R ^ 10) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by gcongr
      _ = (2 ^ 10 * C ^ 13) * R ^ 10 * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by ring
      _ ≤ m' ^ ((1 : ℝ) / 12) * m' ^ ((10 : ℝ) / 12) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by
          gcongr
          exact h7.trans hm1'
      _ = m' ^ (1 - 1 / 12 : ℝ) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2 := by rw [hm12]
  · -- visibility
    obtain ⟨st, hst, rfl⟩ := FDist.map_supp hT
    obtain ⟨hvis, hcard, -⟩ := hDsupp st hst
    refine ⟨st.2, ?_, hvis⟩
    have h1 : (#st.2 : ℝ) ≤ ⌈K⌉₊ * (Nat.log 2 n + 1) :=
      hcard.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity))
    exact_mod_cast h1

end WLUpper
