/-
# Admissible distributions (Section 7): definitions and the first estimates

* `SparsePair` — Definition 6.2, conditions (S1′)–(S4′) for a pair `(m, R)` with constant `C₀`;
* `Distr` — a probability distribution on the subsets of `V` (a finite family of weights), with
  `Distr.pr` the probability of an event;
* `AdmSet`, `AdmDistr` — Definition 7.1;
* `pr_fail_le` — the first step of Lemma 7.2: for `x ≠ y`, an outcome `T` fails to be *good* for
  `x, y` (`|S_x ∩ S_y| ≤ t/(8C)` and `R e(S_x, S_y) ≤ t²`, `S_x = N(x) ∩ T`, `t = δn/d`) with
  probability at most `K₁ m^{-c}`, where `K₁ = 16 C C₀ + 4C₀³ + 3C₀`.
-/
import SRGLogUpperBound.Sparse.Counting

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Definition 6.2.** `(m, R)` is a sparse pair with constant `C₀`. -/
structure SparsePair (n d ℓ μ : ℕ) (m R C₀ : ℝ) : Prop where
  s1 : ∀ f : V → ℝ, ∑ x, f x = 0 →
    ∑ x, (∑ y ∈ nbhd G x, f y / d) ^ 2 ≤ (1 / m ^ 2) * ∑ x, f x ^ 2
  mu_lo : (d : ℝ) ^ 2 / n / 4 ≤ μ
  mu_hi : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n
  lam_le : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n)
  s3_lo : 1 / C₀ ≤ (d : ℝ) / n * m * R
  s3_hi : (d : ℝ) / n * m * R ≤ C₀
  m_ge : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ m
  R_ge : 1 ≤ R
  R_le : R ≤ C₀ * m
  kappa_lo : 1 / 2 ≤ (d : ℝ) ^ 2 / n
  kappa_hi : (d : ℝ) ^ 2 / n ≤ C₀ * m ^ 4

/-- A probability distribution on the subsets of `V`. -/
structure Distr (V : Type) [Fintype V] [DecidableEq V] where
  w : Finset V → ℝ
  nonneg : ∀ T, 0 ≤ w T
  sum_one : ∑ T, w T = 1

/-- The probability of an event. -/
noncomputable def Distr.pr (D : Distr V) (P : Finset V → Prop) [DecidablePred P] : ℝ :=
  ∑ T, if P T then D.w T else 0

/-- **Definition 7.1**, (A1) and (A2). -/
structure AdmSet (n d : ℕ) (δ C R : ℝ) (T : Finset V) : Prop where
  ne : T.Nonempty
  size_lo : δ / C * ((n : ℝ) / d) ^ 2 ≤ #T
  size_hi : (#T : ℝ) ≤ C * δ * ((n : ℝ) / d) ^ 2
  dens1 : R ^ 2 * (eST G T T / (#T : ℝ) ^ 2) ≤ C
  dens2 : R * (eST G T T / (#T : ℝ) ^ 2) ≤ 1 / Real.log n

/-- **Definition 7.1**: a `δ`-admissible distribution with constants `(C, c)`. -/
structure AdmDistr (n d : ℕ) (δ C c m R : ℝ) (D : Distr V) : Prop where
  out : ∀ T, 0 < D.w T → AdmSet G n d δ C R T
  vert : ∀ x, D.pr (fun T => x ∈ T) ≤ m ^ (1 - c) * (δ / ((d : ℝ) ^ 2 / n))
  edge : ∀ x y, G.Adj x y →
    D.pr (fun T => x ∈ T ∧ y ∈ T) ≤ m ^ (1 - c) * (δ / ((d : ℝ) ^ 2 / n)) ^ 2

variable {G}

/-! ### Expectations -/

namespace Distr

variable (D : Distr V)

theorem pr_nonneg (P : Finset V → Prop) [DecidablePred P] : 0 ≤ D.pr P := by
  exact sum_nonneg fun T _ => by split_ifs; exacts [D.nonneg T, le_rfl]

/-- Markov-type bound: if `[P T] ≤ g T` on outcomes, then `Pr(P) ≤ E[g]`. -/
theorem pr_le (P : Finset V → Prop) [DecidablePred P] (g : Finset V → ℝ)
    (hg : ∀ T, 0 < D.w T → P T → 1 ≤ g T) (hg0 : ∀ T, 0 ≤ g T) :
    D.pr P ≤ ∑ T, D.w T * g T := by
  refine sum_le_sum fun T _ => ?_
  split_ifs with hP
  · rcases (D.nonneg T).lt_or_eq with hw | hw
    · have := hg T hw hP; nlinarith
    · rw [← hw]; simp
  · exact mul_nonneg (D.nonneg T) (hg0 T)

/-- `E|A ∩ T| = ∑_{z ∈ A} Pr(z ∈ T)`. -/
theorem sum_card_inter (A : Finset V) :
    ∑ T, D.w T * #(A ∩ T) = ∑ z ∈ A, D.pr fun T => z ∈ T := by
  simp only [Distr.pr]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]

/-- `E e(A ∩ T, B ∩ T) = ∑_{(a,b) ∈ A × B, ab ∈ E} Pr(a, b ∈ T)`. -/
theorem sum_eST_inter (A B : Finset V) :
    ∑ T, D.w T * eST G (A ∩ T) (B ∩ T) =
      ∑ p ∈ (A ×ˢ B).filter (fun p => G.Adj p.1 p.2), D.pr fun T => p.1 ∈ T ∧ p.2 ∈ T := by
  simp only [Distr.pr]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have e : ((A ∩ T) ×ˢ (B ∩ T)).filter (fun p => G.Adj p.1 p.2) =
      ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) := by
    ext p; simp only [mem_filter, mem_product, mem_inter]; tauto
  rw [eST, e, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

end Distr

/-! ### The first step of Lemma 7.2 -/

section Fail

variable {n d ℓ μ : ℕ} {m R C₀ δ C c : ℝ}

/-- An outcome `T` is *good* for `x, y`. -/
def Good (G : SimpleGraph V) [DecidableRel G.Adj] (t C R : ℝ) (x y : V) (T : Finset V) : Prop :=
  (#(nbhd G x ∩ T ∩ (nbhd G y ∩ T)) : ℝ) ≤ t / (8 * C) ∧
    R * eST G (nbhd G x ∩ T) (nbhd G y ∩ T) ≤ t ^ 2

omit [DecidableEq V] in
/-- Useful consequences of the sparse-pair conditions. -/
theorem SparsePair.consequences (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n) (hd : 0 < d) :
    0 < m ∧ R * m * d ≤ C₀ * n ∧ (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 ∧ R * d * m ≤ C₀ * n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hnR _) hP.m_ge
  have h1 : R * m * d ≤ C₀ * n := by
    have := hP.s3_hi
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hnR] at this
    linarith
  have h2 : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    have := hP.kappa_lo
    rw [le_div_iff₀ hnR] at this
    linarith
  exact ⟨hm, h1, h2, by linarith⟩

open Classical in
/-- **Lemma 7.2, first step.** -/
theorem pr_fail_le (h : G.IsSRGWith n d ℓ μ) (hμℓ : μ ≤ ℓ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (hC : 1 ≤ C) (hδ : 0 < δ) (D : Distr V)
    (hD : AdmDistr G n d δ C c m R D) {x y : V} (hxy : x ≠ y) :
    D.pr (fun T => ¬ Good G (δ * n / d) C R x y T) ≤
      (16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀) * m ^ (-c) := by
  classical
  obtain ⟨hm, h1, h2, -⟩ := hP.consequences hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set t := δ * n / d with ht
  have htpos : 0 < t := by positivity
  set κ := (d : ℝ) ^ 2 / n with hκ
  have hκpos : 0 < κ := by positivity
  set q := m ^ (-c) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hm _
  have hm1c : m ^ (1 - c) = m * q := by
    rw [hq, show (1 : ℝ) - c = 1 + (-c) by ring, Real.rpow_add hm, Real.rpow_one]
  have hCpos : (0 : ℝ) < C := by linarith
  set Sxy : Finset V → ℕ := fun T => #(nbhd G x ∩ T ∩ (nbhd G y ∩ T))
  set Exy : Finset V → ℕ := fun T => eST G (nbhd G x ∩ T) (nbhd G y ∩ T)
  -- Markov
  have hpt := D.pr_le (fun T => ¬ Good G t C R x y T)
    (fun T => 8 * C / t * Sxy T + R / t ^ 2 * Exy T) (fun T _ hT => ?_) (fun T => by
      have : 0 ≤ R := by linarith [hP.R_ge]
      positivity)
  rotate_left
  · simp only [Good, not_and_or, not_le] at hT
    have hS0 : (0 : ℝ) ≤ 8 * C / t * Sxy T := by positivity
    have hE0 : (0 : ℝ) ≤ R / t ^ 2 * Exy T := by
      have : 0 ≤ R := by linarith [hP.R_ge]
      positivity
    rcases hT with hT | hT
    · have : 1 ≤ 8 * C / t * Sxy T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htpos]
        rw [div_lt_iff₀ (by positivity)] at hT
        linarith
      linarith
    · have : 1 ≤ R / t ^ 2 * Exy T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
  -- the two expectations
  have hvert : ∀ z, D.pr (fun T => z ∈ T) ≤ m * q * (δ / κ) := fun z => by
    have := hD.vert z; rwa [hm1c] at this
  have hedge : ∀ a b, G.Adj a b → D.pr (fun T => a ∈ T ∧ b ∈ T) ≤ m * q * (δ / κ) ^ 2 :=
    fun a b hab => by have := hD.edge a b hab; rwa [hm1c] at this
  have hE1 : ∑ T, D.w T * Sxy T ≤ ℓ * (m * q * (δ / κ)) := by
    have e : ∀ T, Sxy T = #((nbhd G x ∩ nbhd G y) ∩ T) := fun T => by
      simp only [Sxy]; congr 1; ext; simp only [mem_inter]; tauto
    simp_rw [e]
    rw [D.sum_card_inter]
    refine (sum_le_card_nsmul _ _ _ fun z _ => hvert z).trans ?_
    rw [nsmul_eq_mul]
    have : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ ℓ := by
      have := card_inter_le h hxy
      rw [max_eq_left hμℓ] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hE2 : ∑ T, D.w T * Exy T ≤ (d + ℓ * ℓ + d * μ) * (m * q * (δ / κ) ^ 2) := by
    simp only [Exy]
    rw [D.sum_eST_inter]
    refine (sum_le_card_nsmul _ _ _ fun p hp => hedge p.1 p.2 (mem_filter.1 hp).2).trans ?_
    rw [nsmul_eq_mul]
    have : (#((nbhd G x ×ˢ nbhd G y).filter fun p => G.Adj p.1 p.2) : ℝ) ≤ d + ℓ * ℓ + d * μ := by
      have := eST_nbhd_le h hxy
      rw [max_eq_left hμℓ] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlin : ∑ T, D.w T * (8 * C / t * Sxy T + R / t ^ 2 * Exy T) =
      8 * C / t * ∑ T, D.w T * Sxy T + R / t ^ 2 * ∑ T, D.w T * Exy T := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hlin] at hpt
  have hR0 : 0 ≤ R := by linarith [hP.R_ge]
  -- the final arithmetic
  have hC₀ : 0 < C₀ := by
    have h0 : 0 < (d : ℝ) / n * m * R := by
      have : 0 < R := by linarith [hP.R_ge]
      positivity
    linarith [hP.s3_hi]
  have hlam : (ℓ : ℝ) * n ≤ 2 * R * d ^ 2 := by
    have := hP.lam_le
    rw [show (2 : ℝ) * R * ((d : ℝ) ^ 2 / n) = 2 * R * d ^ 2 / n by ring,
      le_div_iff₀ hnR] at this
    exact this
  have hmu : (μ : ℝ) * n ≤ d ^ 2 := by
    have := hP.mu_hi; rwa [le_div_iff₀ hnR] at this
  have hRd : R * d ≤ C₀ * n / m := by rw [le_div_iff₀ hm]; linarith
  have hR2 : R ^ 2 * d ≤ C₀ ^ 2 * n := by
    have := hP.R_le
    calc R ^ 2 * d = R * (R * d) := by ring
      _ ≤ (C₀ * m) * (C₀ * n / m) :=
          mul_le_mul this hRd (by positivity) (by positivity)
      _ = C₀ ^ 2 * n := by field_simp
  have ht1 : 8 * C / t * (ℓ * (m * q * (δ / κ))) = 8 * C * ℓ * m * q / d := by
    rw [ht, hκ]; field_simp
  have ht2 : R / t ^ 2 * ((d + ℓ * ℓ + d * μ) * (m * q * (δ / κ) ^ 2)) =
      R * (d + ℓ * ℓ + d * μ) * m * q / d ^ 2 := by
    rw [ht, hκ]; field_simp
  have hlm : (ℓ : ℝ) * m ≤ 2 * C₀ * d := by
    have : (ℓ : ℝ) * m * n ≤ 2 * C₀ * d * n := by
      calc (ℓ : ℝ) * m * n = m * (ℓ * n) := by ring
        _ ≤ m * (2 * R * d ^ 2) := mul_le_mul_of_nonneg_left hlam hm.le
        _ = 2 * d * (R * m * d) := by ring
        _ ≤ 2 * d * (C₀ * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * C₀ * d * n := by ring
    exact le_of_mul_le_mul_right this hnR
  have hterm1 : 8 * C * ℓ * m * q / d ≤ 16 * C * C₀ * q := by
    rw [div_le_iff₀ hdR]
    calc 8 * C * ℓ * m * q = 8 * C * q * (ℓ * m) := by ring
      _ ≤ 8 * C * q * (2 * C₀ * d) := mul_le_mul_of_nonneg_left hlm (by positivity)
      _ = 16 * C * C₀ * q * d := by ring
  have a1 : R * m * d ≤ 2 * C₀ * d ^ 2 :=
    h1.trans (by have := mul_le_mul_of_nonneg_left h2 hC₀.le; linarith)
  have a2 : R * (ℓ * ℓ) * m ≤ 4 * C₀ ^ 3 * d ^ 2 := by
    have hl0 : (0 : ℝ) ≤ ℓ * n := by positivity
    have hl2 : (ℓ * n) * (ℓ * n) ≤ (2 * R * d ^ 2) * (2 * R * d ^ 2) :=
      mul_self_le_mul_self hl0 hlam
    have : R * (ℓ * ℓ) * m * (n * n) ≤ 4 * C₀ ^ 3 * d ^ 2 * (n * n) := by
      calc R * (ℓ * ℓ) * m * (n * n) = R * m * ((ℓ * n) * (ℓ * n)) := by ring
        _ ≤ R * m * ((2 * R * d ^ 2) * (2 * R * d ^ 2)) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = 4 * (R * m * d) * (R ^ 2 * d) * d ^ 2 := by ring
        _ ≤ 4 * (C₀ * n) * (C₀ ^ 2 * n) * d ^ 2 := by
            have hRmd : 0 ≤ R * m * d := by positivity
            have hR2d : 0 ≤ R ^ 2 * d := by positivity
            gcongr
        _ = 4 * C₀ ^ 3 * d ^ 2 * (n * n) := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  have a3 : R * (d * μ) * m ≤ C₀ * d ^ 2 := by
    have : R * (d * μ) * m * n ≤ C₀ * d ^ 2 * n := by
      calc R * (d * μ) * m * n = R * m * d * (μ * n) := by ring
        _ ≤ R * m * d * d ^ 2 := mul_le_mul_of_nonneg_left hmu (by positivity)
        _ ≤ C₀ * n * d ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C₀ * d ^ 2 * n := by ring
    exact le_of_mul_le_mul_right this hnR
  have hterm2 : R * (d + ℓ * ℓ + d * μ) * m * q / d ^ 2 ≤ (4 * C₀ ^ 3 + 3 * C₀) * q := by
    rw [div_le_iff₀ (by positivity)]
    have hsum : R * (d + ℓ * ℓ + d * μ) * m ≤ (4 * C₀ ^ 3 + 3 * C₀) * d ^ 2 := by
      have : R * (d + ℓ * ℓ + d * μ) * m = R * m * d + R * (ℓ * ℓ) * m + R * (d * μ) * m := by
        ring
      rw [this]; linarith
    calc R * (d + ℓ * ℓ + d * μ) * m * q = (R * (d + ℓ * ℓ + d * μ) * m) * q := by ring
      _ ≤ ((4 * C₀ ^ 3 + 3 * C₀) * d ^ 2) * q := mul_le_mul_of_nonneg_right hsum hqpos.le
      _ = (4 * C₀ ^ 3 + 3 * C₀) * q * d ^ 2 := by ring
  calc D.pr (fun T => ¬ Good G t C R x y T)
      ≤ 8 * C / t * ∑ T, D.w T * Sxy T + R / t ^ 2 * ∑ T, D.w T * Exy T := hpt
    _ ≤ 8 * C / t * (ℓ * (m * q * (δ / κ))) +
        R / t ^ 2 * ((d + ℓ * ℓ + d * μ) * (m * q * (δ / κ) ^ 2)) := by
        gcongr
    _ = 8 * C * ℓ * m * q / d + R * (d + ℓ * ℓ + d * μ) * m * q / d ^ 2 := by rw [ht1, ht2]
    _ ≤ 16 * C * C₀ * q + (4 * C₀ ^ 3 + 3 * C₀) * q := add_le_add hterm1 hterm2
    _ = (16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀) * q := by ring

end Fail

end WLUpper
