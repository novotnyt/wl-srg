/-
# Lemma 9.2: the deterministic core

`recursion_core` assumes the numeric conditions of every step (`StepOK`) and of the final stage,
and proves the conclusions of Lemma 9.2 for the distribution of the final set
`T = N(V_N) ∩ F₁ ∩ ⋯ ∩ F_j`:

* every outcome is visible after individualising its defining vertices, of which there are at
  most `N(Ib + h_max) + Ib`;
* `Zn/(2^I K₁) ≤ |T| ≤ 4·3^I Zn` and `ν(T) ≤ L^I K'ν₀`, where `Z = τ^j d s_N/n` (`= δ/κ`);
* `Pr(x ∈ T) ≤ (2H)^I H_V Z` and, for edges, `Pr(x, y ∈ T) ≤ C_fin (2E)^{2I-1} H_V (1 + R/u) Z²`,
  with `H_V = 8 h_c¹²` and `h_c = 2 h_max (2H)^I / f₀`.

The vertex bound uses the smoothing `(8.3)`; the edge bound uses the third bound of Lemma 8.5,
i.e. Lemma 8.4 (`smooth_core`) for pairs with distinct witnesses and `(6.1)` for pairs of witnesses
joined by an edge.
-/
import SRGLogUpperBound.Sparse.RecursionAux

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable [Nonempty V]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Lemma 9.2**, deterministic core. -/
theorem recursion_core (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (F : FDist (St V)) {τ H E ρ : ℝ} {I b : ℕ}
    (hI : 1 ≤ I) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hH : 1 ≤ H) (hHE : H ≤ E)
    (hF1 : ∀ x, incl F x ≤ H * τ) (hF1' : ∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2)
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b)
    (hF2 : ∀ S : Finset V, ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S →
      R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) →
      1 - 1 / (100 * I) ≤ F.prob fun f => τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S)
    {M u f f₀ Z : ℝ} {hmax N j : ℕ} (hM : 1 ≤ M) (hu : 1 ≤ u) (hf₀ : 0 < f₀) (hff₀ : f₀ ≤ f)
    (hmaxf : f₀ ≤ hmax) (sc : ℕ → ℝ) (i : ℕ → ℕ) (hN : 2 ≤ N)
    (hsc0 : sc 0 = n / d) (hsc : ∀ r, M * u ≤ sc r ∧ sc r ≤ M * n / d) (hi : ∀ r, i r ≤ I)
    (hrel : ∀ r, sc (r + 1) = f * ((d : ℝ) ^ 2 / n) * sc r * τ ^ i r)
    (hok : ∀ r < N, StepOK n d m R τ E ρ (4 + 16 * M + 2 * C₀)
      ((4 + 16 * M + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)))
      ((d : ℝ) / n + 1 / (m * u)) I hmax (sc r) (sc (r + 1)) (i r))
    (hj : j + 1 ≤ I)
    (hfk2 : 0 < j → ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤
      (d : ℝ) / n * ((τ / 2) ^ (j - 1) * (d * sc N / (4 + 16 * M + 2 * C₀))))
    (hZ : τ ^ j * d * sc N / n = Z) :
    ∃ D : FDist (St V), D.AllSupp (fun st => Vis G st.2 st.1 ∧
        #st.2 ≤ N * (I * b + hmax) + I * b ∧
        Z * n / (2 ^ I * (4 + 16 * M + 2 * C₀)) ≤ #st.1 ∧ (#st.1 : ℝ) ≤ 4 * 3 ^ I * Z * n ∧
        nu G st.1 ≤ (400 * I * E) ^ I *
          ((4 + 16 * M + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) *
            ((d : ℝ) / n + 1 / (m * u)))) ∧
      (∀ x, incl D x ≤ (2 * H) ^ I * (8 * (2 * hmax * (2 * H) ^ I / f₀) ^ 12) * Z) ∧
      (∀ x y, G.Adj x y → incl2 D x y ≤
        (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2) + (3 + 4 * C₀ ^ 2))) *
          (2 * E) ^ (2 * I - 1) * (8 * (2 * hmax * (2 * H) ^ I / f₀) ^ 12) * (1 + R / u) *
          Z ^ 2) := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn', hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hE1 : 1 ≤ E := hH.trans hHE
  have hIR : (1 : ℝ) ≤ I := by exact_mod_cast hI
  set L : ℝ := 400 * I * E with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  set K₁ : ℝ := 4 + 16 * M + 2 * C₀ with hK₁
  set K' : ℝ := K₁ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) with hK'
  set ν₀ : ℝ := (d : ℝ) / n + 1 / (m * u) with hν₀
  have hK₁0 : 1 ≤ K₁ := by rw [hK₁]; nlinarith
  have hK'0 : 0 ≤ K' := by positivity
  have hν₀0 : 0 ≤ ν₀ := by rw [hν₀]; positivity
  have hsc_pos : ∀ r, 1 ≤ sc r := fun r => le_trans (by nlinarith) (hsc r).1
  have hsc_pos' : ∀ r, 0 < sc r := fun r => lt_of_lt_of_le one_pos (hsc_pos r)
  obtain ⟨hA, hB, hC⟩ := growDist_spec h hP hn hd hdn F hI hτ hτ1 hH hHE hF1 hF1' hFvis hF2
    hM hu sc i N hsc0 hsc hi hok
  set D := growDist G n d F τ (400 * I * E) m sc i with hD
  /- ### Smoothing -/
  set hc : ℝ := 2 * hmax * (2 * H) ^ I / f₀ with hhc
  have h2H : 1 ≤ 2 * H := by linarith
  have hc1 : 1 ≤ hc := by
    rw [hhc, le_div_iff₀ hf₀]
    have h1 : (1 : ℝ) ≤ (2 * H) ^ I := one_le_pow₀ h2H
    have hmax0 : (0 : ℝ) ≤ hmax := Nat.cast_nonneg _
    calc 1 * f₀ ≤ 2 * hmax * 1 := by linarith
      _ ≤ 2 * hmax * (2 * H) ^ I := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hκ : (d : ℝ) ^ 2 / n * n = (d : ℝ) ^ 2 := by field_simp
  -- the ratio of one step
  have hratio : ∀ r, (n / sc (r + 1)) * (2 * (hmax * ((d : ℝ) / n)) * (2 * H * τ) ^ i r) *
      (sc r / n) * d ≤ hc := by
    intro r
    have e : (n / sc (r + 1)) * (2 * (hmax * ((d : ℝ) / n)) * (2 * H * τ) ^ i r) *
        (sc r / n) * d = 2 * hmax * (2 * H) ^ i r / f := by
      have hs := hsc_pos' r
      have hf : 0 < f := lt_of_lt_of_le hf₀ hff₀
      rw [hrel r, mul_pow]
      field_simp
    rw [e, hhc]
    have hf : 0 < f := lt_of_lt_of_le hf₀ hff₀
    calc 2 * hmax * (2 * H) ^ i r / f ≤ 2 * hmax * (2 * H) ^ I / f :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h2H (hi r)) (by positivity)) hf.le
      _ ≤ 2 * hmax * (2 * H) ^ I / f₀ := div_le_div_of_nonneg_left (by positivity) hf₀ hff₀
  set g : ℕ → V → ℝ := fun r x => n / sc r * incl (D r) x with hg
  have hg0 : ∀ r x, 0 ≤ g r x := fun r x => mul_nonneg (div_nonneg hnR.le (hsc_pos' r).le)
    (incl_nonneg _ _)
  have hg1 : ∀ x, g 1 x ≤ hc := by
    intro x
    have h1 := hB 0 (by omega) x
    rw [ite_eq_left rfl, mul_one] at h1
    refine le_trans ?_ (hratio 0)
    simp only [hg]
    rw [hsc0]
    have e : (n : ℝ) / sc (0 + 1) * (2 * (hmax * ((d : ℝ) / n)) * (2 * H * τ) ^ i 0) *
        ((n : ℝ) / d / n) * d = n / sc (0 + 1) * (2 * (hmax * ((d : ℝ) / n)) * (2 * H * τ) ^ i 0) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg hnR.le (hsc_pos' _).le)
  have hrecg : ∀ r, 1 ≤ r → r < N → ∀ x, g (r + 1) x ≤ hc * Pop G d (g r) x := by
    intro r hr1 hrN x
    have h1 := hB r hrN x
    rw [ite_eq_right (by omega)] at h1
    have hsum : ∑ z ∈ nbhd G x, incl (D r) z = sc r / n * d * Pop G d (g r) x := by
      simp only [Pop, hg]
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have : (d : ℝ) ≠ 0 := hdR.ne'
      have : sc r ≠ 0 := (hsc_pos' r).ne'
      field_simp
    rw [hsum] at h1
    simp only [hg]
    have hP0 : 0 ≤ Pop G d (g r) x := Pop_nonneg (hg0 r) x
    calc (n : ℝ) / sc (r + 1) * incl (D (r + 1)) x ≤ n / sc (r + 1) *
          (2 * (hmax * ((d : ℝ) / n)) * ((2 * H * τ) ^ i r * (sc r / n * d * Pop G d (g r) x))) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hnR.le (hsc_pos' _).le)
      _ = ((n / sc (r + 1)) * (2 * (hmax * ((d : ℝ) / n)) * (2 * H * τ) ^ i r) *
          (sc r / n) * d) * Pop G d (g r) x := by ring
      _ ≤ hc * Pop G d (g r) x := mul_le_mul_of_nonneg_right (hratio r) hP0
  have hsumg : ∀ r, 1 ≤ r → r ≤ N → ∑ x, g r x ≤ 4 * n := by
    intro r hr1 hrN
    simp only [hg, ← mul_sum, sum_incl]
    have h1 : (D r).exp (fun st => (#st.1 : ℝ)) ≤ 4 * sc r :=
      (D r).exp_le_const fun st hst => (hA r hr1 hrN st hst).2.1
    calc (n : ℝ) / sc r * (D r).exp (fun st => (#st.1 : ℝ)) ≤ n / sc r * (4 * sc r) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hnR.le (hsc_pos' r).le)
      _ = 4 * n := by field_simp [(hsc_pos' r).ne']
  have hsm := smoothing h hn hd hP g hc1 N hg0 hg1 hrecg hsumg
  set HV : ℝ := 8 * hc ^ 12 with hHV
  have hHV0 : 0 ≤ HV := by positivity
  have hinclV : ∀ r, 1 ≤ r → r ≤ N → ∀ x, incl (D r) x ≤ HV * sc r / n := by
    intro r hr1 hrN x
    have := hsm r hr1 hrN x
    simp only [hg] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (hsc_pos' r)] at this
    rw [le_div_iff₀ hnR]
    linarith
  /- ### The final stage -/
  have hstartN := nbhd_start h hP hn hd hM hu (hsc N).1 (hsc N).2 (D N) (hA N (by omega) le_rfl)
  have hk3 := (hok 0 (by omega)).2.1
  have hgoodF : ∀ S : Finset V, 0 < j → (τ / 2) ^ (j - 1) * (d * sc N / K₁) ≤ #S →
      nu G S ≤ L ^ (j - 1) * (K' * ν₀) → 1 / 2 ≤ F.prob fun f => goodF G τ L S (S ∩ f.1) := by
    intro S hj0 hS hν
    have h1 : ((n : ℝ) / d) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) / n * #S :=
      (hfk2 hj0).trans (mul_le_mul_of_nonneg_left hS (by positivity))
    have h2 : R ^ 2 * nu G S ≤ (n : ℝ) ^ (-ρ / 2) := by
      refine le_trans ?_ hk3
      refine mul_le_mul_of_nonneg_left (hν.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
    have := prob_goodF (G := G) F hI (by positivity) (by linarith) hF1' S (hF2 S h1 h2)
    have h3 : 2 / (100 * (I : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hK₁pos : 0 < K₁ := by linarith
  have hscN := hsc_pos' N
  obtain ⟨hT, hTincl, hTincl2⟩ := interSeq_spec F hτ hτ1 hL1 hF1 hF1' hFvis
    ((D N).bind (nbhdK G)) (div_nonneg (mul_nonneg hdR.le hscN.le) hK₁pos.le)
    (mul_nonneg hK'0 hν₀0) (N * (I * b + hmax)) hstartN j hgoodF
  have hZn : τ ^ j * (d * sc N) = Z * n := by rw [← hZ]; field_simp
  have hZ0 : 0 ≤ Z := by
    rw [← hZ]; exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hτ.le _) hdR.le) hscN.le) hnR.le
  refine ⟨interSeq F (goodF G τ L) ((D N).bind (nbhdK G)) j, ?_, fun x => ?_, fun x y hxy => ?_⟩
  · /- sizes, densities, visibility -/
    refine hT.mono fun st hst => ⟨hst.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · have := hst.2.2.2.2
      have : j * b ≤ I * b := Nat.mul_le_mul_right _ (by omega)
      omega
    · refine le_trans ?_ hst.1
      have e : (τ / 2) ^ j * (d * sc N / K₁) = Z * n / (2 ^ j * K₁) := by
        rw [div_pow, ← hZn]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (mul_nonneg hZ0 hnR.le) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hK₁pos.le)
    · refine hst.2.1.trans ?_
      have e : (3 * τ) ^ j * (4 * d * sc N) = 4 * 3 ^ j * (Z * n) := by
        rw [mul_pow, ← hZn]; ring
      rw [e]
      have h3 : (3 : ℝ) ^ j ≤ 3 ^ I := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : 0 ≤ Z * n := mul_nonneg hZ0 hnR.le
      have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 4)) h4
      linarith
    · refine hst.2.2.1.trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega))
        (mul_nonneg hK'0 hν₀0)
  · /- the vertex bound -/
    refine (hTincl x).trans ?_
    have h1 := incl_bind_nbhdK (D N) x (G := G)
    have h2 : ∑ z ∈ nbhd G x, incl (D N) z ≤ d * (HV * sc N / n) := by
      refine (sum_le_sum fun z _ => hinclV N (by omega) le_rfl z).trans (le_of_eq ?_)
      rw [sum_const, card_nbhd h, nsmul_eq_mul]
    have hHτ : 0 ≤ (2 * H * τ) ^ j := pow_nonneg (by positivity) _
    calc (2 * H * τ) ^ j * incl ((D N).bind (nbhdK G)) x ≤ (2 * H * τ) ^ j * (d * (HV * sc N / n)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hHτ
      _ = (2 * H) ^ j * HV * (τ ^ j * d * sc N / n) := by rw [mul_pow]; ring
      _ = (2 * H) ^ j * HV * Z := by rw [hZ]
      _ ≤ (2 * H) ^ I * HV * Z := by
          have : (2 * H) ^ j ≤ (2 * H) ^ I := pow_le_pow_right₀ h2H (by omega)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hHV0) hZ0
  · /- the edge bound -/
    have hne : x ≠ y := G.ne_of_adj hxy
    obtain ⟨N', hN'⟩ : ∃ N', N' = N - 1 := ⟨_, rfl⟩
    have hN'1 : 1 ≤ N' := by omega
    have hN'N : N' + 1 = N := by omega
    obtain ⟨s', hs'⟩ : ∃ s', s' = sc N' := ⟨_, rfl⟩
    obtain ⟨sN, hsN⟩ : ∃ sN, sN = sc N := ⟨_, rfl⟩
    have hrelN : sN = f * ((d : ℝ) ^ 2 / n) * s' * τ ^ i N' := by
      rw [hsN, hs', ← hrel N', hN'N]
    have hf : 0 < f := lt_of_lt_of_le hf₀ hff₀
    have hs'0 : 0 < s' := hs' ▸ hsc_pos' N'
    have hsN0 : 0 < sN := hsN ▸ hsc_pos' N
    have hs'1 : 1 ≤ s' := hs' ▸ hsc_pos N'
    have hMu : u ≤ M * u := le_mul_of_one_le_left (by linarith) hM
    have hsNu : u ≤ sN := hsN ▸ hMu.trans (hsc N).1
    have hs'u : u ≤ s' := hs' ▸ hMu.trans (hsc N').1
    have hZ' : τ ^ j * d * sN / n = Z := hsN ▸ hZ
    have hR0 : 0 ≤ R := by linarith
    have hEτ : 0 ≤ 2 * E * τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg τ)
    set cstep : ℝ := 4 * (hmax * ((d : ℝ) / n)) ^ 2 * (2 * E * τ ^ 2) ^ i N' with hcstep
    have hcstep0 : 0 ≤ cstep := by
      rw [hcstep]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hEτ _)
    set Dn := (D N').bind (nbhdK G) with hDn
    -- the pointwise bound on `Pr(z, w ∈ V_N)`
    have hpt : ∀ z w, incl2 (D N) z w ≤ (if z = w then HV * sN / n else 0) +
        cstep * (incl2 Dn z w + R * ((if G.Adj z w then 1 else 0) * incl2 Dn z w)) := by
      intro z w
      by_cases hzw : z = w
      · subst hzw
        rw [ite_eq_left rfl, incl2_self, hsN]
        have h1 := hinclV N (by omega) le_rfl z
        have h2 : 0 ≤ cstep * (incl2 Dn z z + R * ((if G.Adj z z then 1 else 0) * incl2 Dn z z)) := by
          have h3 := incl2_nonneg Dn z z
          have h4 : (0 : ℝ) ≤ if G.Adj z z then 1 else 0 := by split_ifs <;> norm_num
          exact mul_nonneg hcstep0 (add_nonneg h3 (mul_nonneg hR0 (mul_nonneg h4 h3)))
        linarith
      · rw [ite_eq_right hzw, zero_add]
        have h1 := hC N' (by omega) hN'1 z w hzw
        rw [hN'N] at h1
        refine h1.trans (le_of_eq ?_)
        rw [hcstep]; ring
    -- the sum over witnesses
    have hsum1 : incl2 (interSeq F (goodF G τ L) ((D N).bind (nbhdK G)) j) x y ≤
        (2 * E * τ ^ 2) ^ j * (ℓ * (HV * sN / n) + cstep * (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
          incl2 Dn z w + R * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
            (if G.Adj z w then 1 else 0) * incl2 Dn z w)) := by
      refine (hTincl2 x y hne).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hEτ _))
      refine (incl2_bind_nbhdK (D N) x y).trans ?_
      refine (sum_le_sum fun z _ => sum_le_sum fun w _ => hpt z w).trans (le_of_eq ?_)
      simp only [sum_add_distrib, ← mul_sum]
      congr 1
      rw [show (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, if z = w then HV * sN / n else 0) =
          ∑ z ∈ nbhd G x, if z ∈ nbhd G y then HV * sN / n else 0 from
        sum_congr rfl fun z _ => sum_ite_eq _ _ _]
      rw [sum_ite_mem, sum_const, nsmul_eq_mul, card_inter_of_adj h hxy]
    -- distinct witnesses: Lemma 8.4
    have hB1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 Dn z w ≤
        (d : ℝ) ^ 4 * ((2 + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2)) * HV * s' ^ 2 / n ^ 2) := by
      have h1 : ∀ z w, incl2 Dn z w ≤ ∑ z' ∈ nbhd G z, ∑ w' ∈ nbhd G w, incl2 (D N') z' w' :=
        fun z w => incl2_bind_nbhdK (D N') z w
      refine (sum_le_sum fun z _ => sum_le_sum fun w _ => h1 z w).trans ?_
      rw [sum_nbhd4 hd]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsize : (D N').AllSupp fun st => (#st.1 : ℝ) ≤ 4 * s' :=
        (hA N' hN'1 (by omega)).mono fun st h => hs' ▸ h.2.1
      have hinclU : ∀ z, incl (D N') z ≤ HV * s' / n := fun z =>
        hs' ▸ hinclV N' hN'1 (by omega) z
      have hrow : ∀ z, ∑ w, incl2 (D N') z w ≤ n * (4 * HV * s' ^ 2 / n ^ 2) := by
        intro z
        refine (sum_incl2_le (D N') hsize z).trans ?_
        have e : (n : ℝ) * (4 * HV * s' ^ 2 / n ^ 2) = 4 * s' * (HV * s' / n) := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (hinclU z) (by positivity)
      have hcol : ∀ w, ∑ z, incl2 (D N') z w ≤ n * (4 * HV * s' ^ 2 / n ^ 2) := by
        intro w
        simp_rw [incl2_comm (D N') _ w]
        exact hrow w
      have hent : ∀ z w, incl2 (D N') z w ≤ n * (HV * s' / n ^ 2) := by
        intro z w
        refine (incl2_le_incl _ z w).trans ((hinclU z).trans (le_of_eq ?_))
        field_simp
      have hsc := smooth_core h hP hn hd (incl2 (D N')) (fun z w => incl2_nonneg _ z w) hrow hcol
        hent x y
      refine hsc.trans ?_
      have e1 : 2 * (HV * s' / n ^ 2) ≤ 2 * (HV * s' ^ 2 / n ^ 2) := by
        have : HV * s' ≤ HV * s' ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hHV0
        have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
        linarith
      have e2 : (3 + 12 * C₀ + 4 * C₀ ^ 2) * (4 * HV * s' ^ 2 / n ^ 2) =
          4 * (3 + 12 * C₀ + 4 * C₀ ^ 2) * (HV * s' ^ 2 / n ^ 2) := by ring
      have e3 : (2 + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2)) * HV * s' ^ 2 / n ^ 2 =
          2 * (HV * s' ^ 2 / n ^ 2) + 4 * (3 + 12 * C₀ + 4 * C₀ ^ 2) * (HV * s' ^ 2 / n ^ 2) := by
        ring
      rw [e2, e3]; linarith
    -- witnesses joined by an edge: `(6.1)`
    have hB2 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then 1 else 0) * incl2 Dn z w ≤
        (3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n) * (d * (HV * s' / n)) := by
      have h1 : ∀ z w, (if G.Adj z w then (1 : ℝ) else 0) * incl2 Dn z w ≤
          (if G.Adj z w then 1 else 0) * (d * (HV * s' / n)) := by
        intro z w
        refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        refine (incl2_le_incl _ z w).trans ((incl_bind_nbhdK (D N') z).trans ?_)
        refine (sum_le_sum fun z' _ => hs' ▸ hinclV N' hN'1 (by omega) z').trans (le_of_eq ?_)
        rw [sum_const, card_nbhd h, nsmul_eq_mul]
      refine (sum_le_sum fun z _ => sum_le_sum fun w _ => h1 z w).trans ?_
      have e : (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
          (if G.Adj z w then (1 : ℝ) else 0) * (d * (HV * s' / n))) =
          (eST G (nbhd G x) (nbhd G y) : ℝ) * (d * (HV * s' / n)) := by
        rw [eST_eq_sum₂, sum_mul]; simp only [sum_mul]
      rw [e]
      have hdHV : 0 ≤ (d : ℝ) * (HV * s' / n) :=
        mul_nonneg hdR.le (div_nonneg (mul_nonneg hHV0 hs'0.le) hnR.le)
      exact mul_le_mul_of_nonneg_right (threewalk h hP hn hd hne) hdHV
    -- the algebra
    have IA : (τ ^ j) ^ 2 * ((d : ℝ) ^ 2 / n) * sN / n = Z ^ 2 / sN := by
      rw [← hZ']; field_simp
    have IB1 : (τ ^ j) ^ 2 * (τ ^ i N') ^ 2 * ((d : ℝ) / n) ^ 2 * (d : ℝ) ^ 4 * s' ^ 2 / n ^ 2 =
        Z ^ 2 / f ^ 2 := by
      rw [← hZ', hrelN]; field_simp
    have IB2 : (τ ^ j) ^ 2 * (τ ^ i N') ^ 2 * ((d : ℝ) / n) ^ 2 *
        ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 / n) * s' / n) = Z ^ 2 / (f ^ 2 * s') := by
      rw [← hZ', hrelN]; field_simp
    -- the three terms
    have hE2 : (1 : ℝ) ≤ 2 * E := by linarith
    obtain ⟨A', hA'⟩ : ∃ A', A' = (2 * E) ^ j := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' = (2 * E) ^ i N' := ⟨_, rfl⟩
    have hA'0 : 0 ≤ A' := hA' ▸ pow_nonneg (by linarith) _
    have hB'1 : 1 ≤ B' := hB' ▸ one_le_pow₀ hE2
    have hAB : A' * B' ≤ (2 * E) ^ (2 * I - 1) := by
      rw [hA', hB', ← pow_add]
      exact pow_le_pow_right₀ hE2 (by have := hi N'; omega)
    have hpowj : (2 * E * τ ^ 2) ^ j = A' * (τ ^ j) ^ 2 := by
      rw [hA', mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]
    have hcst : cstep = 4 * hmax ^ 2 * B' * ((τ ^ i N') ^ 2 * ((d : ℝ) / n) ^ 2) := by
      rw [hcstep, hB', mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (i N')]; ring
    have hZ2 : 0 ≤ Z ^ 2 := sq_nonneg Z
    have hX : 0 ≤ HV * Z ^ 2 := mul_nonneg hHV0 hZ2
    have hu0 : 0 < u := by linarith
    have hκ0 : 0 ≤ (d : ℝ) ^ 2 / n := by positivity
    have hℓκ : (ℓ : ℝ) ≤ 2 * R * ((d : ℝ) ^ 2 / n) := hP.lam_le
    -- term A
    have tA : (2 * E * τ ^ 2) ^ j * (ℓ * (HV * sN / n)) ≤ 2 * (A' * B') * (HV * Z ^ 2) * (R / u) := by
      rw [hpowj]
      have h1 : A' * (τ ^ j) ^ 2 * (ℓ * (HV * sN / n)) ≤
          A' * (τ ^ j) ^ 2 * (2 * R * ((d : ℝ) ^ 2 / n) * (HV * sN / n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓκ
          (div_nonneg (mul_nonneg hHV0 hsN0.le) hnR.le)) (mul_nonneg hA'0 (sq_nonneg _))
      have e : A' * (τ ^ j) ^ 2 * (2 * R * ((d : ℝ) ^ 2 / n) * (HV * sN / n)) =
          2 * A' * R * HV * ((τ ^ j) ^ 2 * ((d : ℝ) ^ 2 / n) * sN / n) := by ring
      rw [e, IA] at h1
      refine h1.trans ?_
      have h2 : Z ^ 2 / sN ≤ Z ^ 2 / u := div_le_div_of_nonneg_left hZ2 hu0 hsNu
      have h3 : 2 * A' * R * HV * (Z ^ 2 / sN) ≤ 2 * A' * R * HV * (Z ^ 2 / u) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      refine h3.trans ?_
      have h4 : 0 ≤ HV * Z ^ 2 * (R / u) := mul_nonneg hX (div_nonneg hR0 hu0.le)
      have h5 : A' ≤ A' * B' := le_mul_of_one_le_right hA'0 hB'1
      calc 2 * A' * R * HV * (Z ^ 2 / u) = 2 * A' * (HV * Z ^ 2 * (R / u)) := by ring
        _ ≤ 2 * (A' * B') * (HV * Z ^ 2 * (R / u)) :=
            mul_le_mul_of_nonneg_right (by linarith) h4
        _ = 2 * (A' * B') * (HV * Z ^ 2) * (R / u) := by ring
    -- terms B1 and B2
    set Cs : ℝ := 3 + 12 * C₀ + 4 * C₀ ^ 2 with hCs
    set C3 : ℝ := 3 + 4 * C₀ ^ 2 with hC3
    have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
    have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
    have hq : (hmax : ℝ) ^ 2 / f ^ 2 ≤ (hmax / f₀) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hf₀.le hff₀ 2)
    have hq0 : 0 ≤ (hmax / f₀ : ℝ) ^ 2 := sq_nonneg _
    have tB : (2 * E * τ ^ 2) ^ j * (cstep * (∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 Dn z w +
        R * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then 1 else 0) * incl2 Dn z w)) ≤
        4 * (hmax / f₀) ^ 2 * (A' * B') * (HV * Z ^ 2) * ((2 + 4 * Cs) + C3 * (R / u)) := by
      have hS : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 Dn z w +
          R * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if G.Adj z w then 1 else 0) * incl2 Dn z w ≤
          (d : ℝ) ^ 4 * ((2 + 4 * Cs) * HV * s' ^ 2 / n ^ 2) +
            R * (C3 * d * ((d : ℝ) ^ 2 / n) * (d * (HV * s' / n))) :=
        add_le_add hB1 (mul_le_mul_of_nonneg_left hB2 hR0)
      have hpre : 0 ≤ (2 * E * τ ^ 2) ^ j * cstep := mul_nonneg (pow_nonneg hEτ _) hcstep0
      have h1 := mul_le_mul_of_nonneg_left hS hpre
      rw [← mul_assoc]
      refine h1.trans ?_
      have e : (2 * E * τ ^ 2) ^ j * cstep * ((d : ℝ) ^ 4 * ((2 + 4 * Cs) * HV * s' ^ 2 / n ^ 2) +
          R * (C3 * d * ((d : ℝ) ^ 2 / n) * (d * (HV * s' / n)))) =
          4 * hmax ^ 2 * (A' * B') * HV * ((2 + 4 * Cs) * (Z ^ 2 / f ^ 2) +
            C3 * R * (Z ^ 2 / (f ^ 2 * s'))) := by
        rw [hpowj, hcst, ← IB1, ← IB2]; ring
      rw [e]
      · have h2 : Z ^ 2 / f ^ 2 = (hmax : ℝ) ^ 2 / f ^ 2 * Z ^ 2 / hmax ^ 2 := by
          rcases (Nat.cast_nonneg hmax : (0 : ℝ) ≤ hmax).lt_or_eq with hm | hm
          · field_simp
          · exfalso; rw [← hm] at hmaxf; linarith
        have hmaxR : (0 : ℝ) < hmax := lt_of_lt_of_le hf₀ hmaxf
        have h3 : (hmax : ℝ) ^ 2 * (Z ^ 2 / f ^ 2) ≤ (hmax / f₀) ^ 2 * Z ^ 2 := by
          have : (hmax : ℝ) ^ 2 * (Z ^ 2 / f ^ 2) = (hmax : ℝ) ^ 2 / f ^ 2 * Z ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hq hZ2
        have h4 : (hmax : ℝ) ^ 2 * (Z ^ 2 / (f ^ 2 * s')) ≤ (hmax / f₀) ^ 2 * Z ^ 2 / u := by
          have : (hmax : ℝ) ^ 2 * (Z ^ 2 / (f ^ 2 * s')) = (hmax : ℝ) ^ 2 / f ^ 2 * Z ^ 2 / s' := by
            field_simp
          rw [this]
          calc (hmax : ℝ) ^ 2 / f ^ 2 * Z ^ 2 / s' ≤ (hmax / f₀) ^ 2 * Z ^ 2 / s' :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hZ2) hs'0.le
            _ ≤ (hmax / f₀) ^ 2 * Z ^ 2 / u :=
                div_le_div_of_nonneg_left (mul_nonneg hq0 hZ2) hu0 hs'u
        have hAB0 : 0 ≤ A' * B' := mul_nonneg hA'0 (by linarith)
        calc 4 * hmax ^ 2 * (A' * B') * HV * ((2 + 4 * Cs) * (Z ^ 2 / f ^ 2) +
              C3 * R * (Z ^ 2 / (f ^ 2 * s'))) =
              4 * (A' * B') * HV * ((2 + 4 * Cs) * ((hmax : ℝ) ^ 2 * (Z ^ 2 / f ^ 2)) +
                C3 * R * ((hmax : ℝ) ^ 2 * (Z ^ 2 / (f ^ 2 * s')))) := by ring
          _ ≤ 4 * (A' * B') * HV * ((2 + 4 * Cs) * ((hmax / f₀) ^ 2 * Z ^ 2) +
                C3 * R * ((hmax / f₀) ^ 2 * Z ^ 2 / u)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
                (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC30 hR0))
          _ = 4 * (hmax / f₀) ^ 2 * (A' * B') * (HV * Z ^ 2) * ((2 + 4 * Cs) + C3 * (R / u)) := by
              ring
    -- combine
    refine hsum1.trans ?_
    rw [mul_add]
    refine (add_le_add tA tB).trans ?_
    have hRu : 0 ≤ R / u := div_nonneg hR0 hu0.le
    have hAB0 : 0 ≤ A' * B' := mul_nonneg hA'0 (by linarith)
    have hfin : 2 * (A' * B') * (HV * Z ^ 2) * (R / u) +
        4 * (hmax / f₀) ^ 2 * (A' * B') * (HV * Z ^ 2) * ((2 + 4 * Cs) + C3 * (R / u)) ≤
        (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (A' * B') * (HV * Z ^ 2) *
          (1 + R / u) := by
      have hY : 0 ≤ (A' * B') * (HV * Z ^ 2) := mul_nonneg hAB0 hX
      have e1 : 2 * (A' * B') * (HV * Z ^ 2) * (R / u) +
          4 * (hmax / f₀) ^ 2 * (A' * B') * (HV * Z ^ 2) * ((2 + 4 * Cs) + C3 * (R / u)) =
          ((A' * B') * (HV * Z ^ 2)) * (2 * (R / u) + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs) +
            4 * (hmax / f₀) ^ 2 * C3 * (R / u)) := by ring
      have e2 : (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (A' * B') * (HV * Z ^ 2) *
          (1 + R / u) = ((A' * B') * (HV * Z ^ 2)) *
            ((2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (1 + R / u)) := by ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ hY
      have : 0 ≤ (hmax / f₀) ^ 2 * (2 + 4 * Cs) := mul_nonneg hq0 (by positivity)
      have : 0 ≤ (hmax / f₀) ^ 2 * C3 * (R / u) := mul_nonneg (mul_nonneg hq0 hC30) hRu
      have : 0 ≤ (hmax / f₀) ^ 2 * (2 + 4 * Cs) * (R / u) :=
        mul_nonneg (mul_nonneg hq0 (by positivity)) hRu
      have : 0 ≤ (hmax / f₀) ^ 2 * C3 := mul_nonneg hq0 hC30
      nlinarith
    refine hfin.trans ?_
    have hC0 : 0 ≤ 2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3) := by positivity
    have h1 : (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (A' * B') * (HV * Z ^ 2) *
        (1 + R / u) ≤ (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (2 * E) ^ (2 * I - 1) *
          (HV * Z ^ 2) * (1 + R / u) := by
      have : 0 ≤ (HV * Z ^ 2) * (1 + R / u) := mul_nonneg hX (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hAB hC0
      calc (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (A' * B') * (HV * Z ^ 2) *
            (1 + R / u) = ((2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (A' * B')) *
              ((HV * Z ^ 2) * (1 + R / u)) := by ring
        _ ≤ ((2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (2 * E) ^ (2 * I - 1)) *
              ((HV * Z ^ 2) * (1 + R / u)) := mul_le_mul_of_nonneg_right h2 this
        _ = (2 + 4 * (hmax / f₀) ^ 2 * (2 + 4 * Cs + C3)) * (2 * E) ^ (2 * I - 1) *
              (HV * Z ^ 2) * (1 + R / u) := by ring
    refine h1.trans (le_of_eq ?_)
    rw [hCs, hC3]; ring

end WLUpper
