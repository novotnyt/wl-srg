/-
# The slow balanced regime: the choice of the constants and the stopping time

The constants of the slow constructions as functions of `C₀, b₀`: the number `j` of random
neighbourhoods per step (`γ/40 ≥ Λ¹⁰⁰⁰`), the conditioning constant `C_j`, the threshold `s_H = d₀m`
(`d₀ = 1/(30C₀)`), the small threshold `s_L = c₂R/(1+g)²`, `t = e₀R`, and the constants of the two
finishing constructions. The stopping time is `k₀ = ⌈log m / log(γ/40)⌉`.
-/
import SRGLogUpperBound.Sparse.SlowNumOne

open Finset

namespace WLUpper

/-! ### The constants -/

noncomputable def sj (C₀ b₀ : ℝ) : ℕ := ⌈160 * b₀ * C₀ ^ 2 * (1 + slowΛ C₀ b₀ ^ 1000)⌉₊
noncomputable def sCj (C₀ b₀ : ℝ) : ℝ := 10 * (cEJ C₀ b₀ + cEdge C₀ b₀ (sj C₀ b₀))
noncomputable def sd₀ (C₀ : ℝ) : ℝ := 1 / (30 * C₀)
noncomputable def scφ : ℝ := 1 / (8 * slowA₀)
noncomputable def scq (C₀ b₀ : ℝ) : ℝ := cN C₀ (sCj C₀ b₀)
noncomputable def sc (C₀ b₀ : ℝ) : ℝ := finA (scq C₀ b₀ ^ 2 / 40) C₀
noncomputable def sk (C₀ b₀ : ℝ) : ℝ := cseq (sc C₀ b₀) 3
noncomputable def sJ (C₀ b₀ : ℝ) : ℕ := ⌈162 / sk C₀ b₀ ^ 3⌉₊ + 1
noncomputable def sf₀ (C₀ b₀ : ℝ) : ℝ := 324 + 2 * b₀ * C₀ ^ 6 / sd₀ C₀ ^ 4
noncomputable def sCR (C₀ b₀ : ℝ) : ℝ := 2 * (b₀ * C₀ ^ 5) / (sk C₀ b₀ ^ 3 * sd₀ C₀ ^ 3)
noncomputable def se₀ (C₀ b₀ : ℝ) : ℝ :=
  min (1 / (60 * C₀ ^ 2)) (min (1 / (6 * sf₀ C₀ b₀ * b₀ * C₀ ^ 4)) (scq C₀ b₀ ^ 2 / (3840 * C₀ ^ 2)))
noncomputable def sc₂ (C₀ b₀ : ℝ) : ℝ :=
  se₀ C₀ b₀ / (32 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀))
noncomputable def ocq (C₀ b₀ : ℝ) : ℝ := cN C₀ (2 * sCj C₀ b₀)
noncomputable def oc (C₀ b₀ : ℝ) : ℝ := min (ocq C₀ b₀ / 2) (finA (ocq C₀ b₀ ^ 2 / 20) C₀)
noncomputable def oLlo (C₀ b₀ : ℝ) : ℝ := se₀ C₀ b₀ ^ 2 / (4 * b₀ * C₀ ^ 2)
noncomputable def of₀ (C₀ b₀ : ℝ) : ℝ := 2 / oLlo C₀ b₀ + 432

/-- The constant of the one-step construction. -/
noncomputable def oC (C₀ b₀ : ℝ) : ℝ := prodC 2 (finA (oc C₀ b₀ / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀
/-- The constant of the small/large construction. -/
noncomputable def sC (C₀ b₀ : ℝ) : ℝ :=
  prodC 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ (sCR C₀ b₀) (sc C₀ b₀) (sJ C₀ b₀))) (finC 1 C₀) C₀

section Consts

variable {C₀ b₀ : ℝ} (hC₀ : 8 ≤ C₀) (hb₀ : 1 ≤ b₀)
include hC₀ hb₀

omit hC₀ in
theorem sΛ_ge : 1 ≤ slowΛ C₀ b₀ := slowΛ_ge_one (by linarith)

omit hC₀ hb₀ in
theorem sj_ge : 160 * b₀ * C₀ ^ 2 * (1 + slowΛ C₀ b₀ ^ 1000) ≤ (sj C₀ b₀ : ℝ) := Nat.le_ceil _

theorem sj_pos : 1 ≤ sj C₀ b₀ := by
  have h := sj_ge (C₀ := C₀) (b₀ := b₀)
  have h1 : (1 : ℝ) ≤ 160 * b₀ * C₀ ^ 2 * (1 + slowΛ C₀ b₀ ^ 1000) := by
    have h0 : 0 ≤ slowΛ C₀ b₀ ^ 1000 := by have := sΛ_ge (C₀ := C₀) hb₀; positivity
    have hC2 : 1 ≤ C₀ ^ 2 := by nlinarith
    have h160 : 1 ≤ 160 * b₀ := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h160 hC2) (by linarith)
  exact_mod_cast h1.trans h

theorem sCj_pos : 0 < sCj C₀ b₀ := by
  unfold sCj cEJ cEdge
  have : 0 ≤ C₀ := by linarith
  have : 0 ≤ b₀ := by linarith
  positivity

theorem scq_pos : 0 < scq C₀ b₀ := cN_pos (by linarith) (sCj_pos hC₀ hb₀).le
theorem scq_le : scq C₀ b₀ ≤ 1 := cN_le_one (by linarith) (sCj_pos hC₀ hb₀).le
theorem sc_pos : 0 < sc C₀ b₀ := finA_pos (by have := scq_pos hC₀ hb₀; positivity) (by linarith)
theorem sc_le : sc C₀ b₀ ≤ 1 := by
  have h1 := scq_le hC₀ hb₀; have h0 := scq_pos hC₀ hb₀
  have : scq C₀ b₀ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  exact (finA_le (by positivity) (by linarith) (by linarith)).trans (by linarith)
theorem sk_pos : 0 < sk C₀ b₀ := cseq_pos (sc_pos hC₀ hb₀) 3
theorem sk_le : sk C₀ b₀ ≤ 1 := (cseq_le (sc_pos hC₀ hb₀) (sc_le hC₀ hb₀) 3).trans (sc_le hC₀ hb₀)
omit hC₀ hb₀ in
theorem sJ_pos : 1 ≤ sJ C₀ b₀ := by unfold sJ; omega
theorem sJ_spec : 162 < sk C₀ b₀ ^ 3 * 2 ^ sJ C₀ b₀ := by
  have hk := sk_pos hC₀ hb₀
  have h1 : 162 / sk C₀ b₀ ^ 3 ≤ (⌈162 / sk C₀ b₀ ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((sJ C₀ b₀ : ℕ) : ℝ) < 2 ^ sJ C₀ b₀ := by
    exact_mod_cast Nat.lt_two_pow_self
  have h3 : (sJ C₀ b₀ : ℝ) = ⌈162 / sk C₀ b₀ ^ 3⌉₊ + 1 := by unfold sJ; push_cast; ring
  have h4 : 162 / sk C₀ b₀ ^ 3 < 2 ^ sJ C₀ b₀ := by linarith
  rw [div_lt_iff₀ (by positivity)] at h4
  linarith
omit hb₀ in
theorem sd₀_pos : 0 < sd₀ C₀ := by
  unfold sd₀
  have : 0 < C₀ := by linarith
  positivity
theorem sf₀_ge : 324 ≤ sf₀ C₀ b₀ := by
  unfold sf₀; have := sd₀_pos hC₀; have : 0 ≤ b₀ := by linarith
  have : 0 ≤ 2 * b₀ * C₀ ^ 6 / sd₀ C₀ ^ 4 := by positivity
  linarith
theorem sf₀_spec : b₀ * C₀ ^ 6 < sf₀ C₀ b₀ * sd₀ C₀ ^ 4 := by
  have hd := sd₀_pos hC₀
  unfold sf₀
  have e : (324 + 2 * b₀ * C₀ ^ 6 / sd₀ C₀ ^ 4) * sd₀ C₀ ^ 4 =
      324 * sd₀ C₀ ^ 4 + 2 * (b₀ * C₀ ^ 6) := by field_simp
  rw [e]
  have hb0 : 0 < b₀ := by linarith
  have : 0 < b₀ * C₀ ^ 6 := by positivity
  have : 0 < 324 * sd₀ C₀ ^ 4 := by positivity
  linarith
theorem sCR_nonneg : 0 ≤ sCR C₀ b₀ := by
  unfold sCR; have := sk_pos hC₀ hb₀; have := sd₀_pos hC₀; have : 0 ≤ b₀ := by linarith
  positivity
theorem sCR_spec : 2 * (b₀ * C₀ ^ 5) ≤ sCR C₀ b₀ * sk C₀ b₀ ^ 3 * sd₀ C₀ ^ 3 := by
  have := sk_pos hC₀ hb₀; have := sd₀_pos hC₀
  unfold sCR; rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
theorem se₀_pos : 0 < se₀ C₀ b₀ := by
  unfold se₀
  have := sf₀_ge hC₀ hb₀; have := scq_pos hC₀ hb₀; have : 0 < b₀ := by linarith
  have : 0 < C₀ := by linarith
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
omit hC₀ hb₀ in
theorem se₀_le1 : se₀ C₀ b₀ ≤ 1 / (60 * C₀ ^ 2) := min_le_left _ _
omit hC₀ hb₀ in
theorem se₀_le2 : se₀ C₀ b₀ ≤ 1 / (6 * sf₀ C₀ b₀ * b₀ * C₀ ^ 4) :=
  (min_le_right _ _).trans (min_le_left _ _)
omit hC₀ hb₀ in
theorem se₀_le3 : se₀ C₀ b₀ ≤ scq C₀ b₀ ^ 2 / (3840 * C₀ ^ 2) :=
  (min_le_right _ _).trans (min_le_right _ _)
omit hb₀ in
theorem se₀_le_one : se₀ C₀ b₀ ≤ 1 := by
  have h := se₀_le1 (C₀ := C₀) (b₀ := b₀)
  have : 1 / (60 * C₀ ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  linarith

theorem cO_pos : 0 < cO C₀ b₀ := by
  unfold cO; have : 0 ≤ C₀ := by linarith
  have : 0 ≤ b₀ := by linarith
  positivity

theorem sc₂_pos : 0 < sc₂ C₀ b₀ := by
  unfold sc₂
  have := se₀_pos hC₀ hb₀; have := cO_pos hC₀ hb₀; have := sj_pos hC₀ hb₀
  have : (1 : ℝ) ≤ sj C₀ b₀ := by exact_mod_cast this
  have : 0 < b₀ := by linarith
  have : 0 < C₀ := by linarith
  positivity

theorem sc₂_spec : 8 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀) * sc₂ C₀ b₀ / se₀ C₀ b₀ = 1 / 4 := by
  unfold sc₂
  have := se₀_pos hC₀ hb₀; have := cO_pos hC₀ hb₀
  have : (1 : ℝ) ≤ sj C₀ b₀ := by exact_mod_cast sj_pos hC₀ hb₀
  have : 0 < b₀ := by linarith
  have : 0 < C₀ := by linarith
  field_simp; ring

theorem sc₂_le : sc₂ C₀ b₀ ≤ se₀ C₀ b₀ := by
  unfold sc₂
  have := se₀_pos hC₀ hb₀; have := cO_pos hC₀ hb₀
  have : (1 : ℝ) ≤ sj C₀ b₀ := by exact_mod_cast sj_pos hC₀ hb₀
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ cO C₀ b₀ := by
    unfold cO
    have hb0 : 0 ≤ b₀ := by linarith
    have : 0 ≤ (3 + 4 * C₀ ^ 2) * C₀ ^ 2 * b₀ := by positivity
    linarith
  have h2 : 1 ≤ (sj C₀ b₀ : ℝ) * b₀ * C₀ := by
    have : 1 ≤ b₀ * C₀ := by nlinarith
    nlinarith
  have : 1 ≤ 32 * cO C₀ b₀ * (sj C₀ b₀ * b₀ * C₀) := by nlinarith
  nlinarith

end Consts

/-! ### The stopping time -/

/-- `k₀ = ⌈log m / log γ'⌉` for `γ' ≥ max(2, Λ¹⁰⁰⁰)`. -/
theorem k0_facts {m γ' Λ : ℝ} (hm : 1 < m) (hγ : 2 ≤ γ') (hΛ : 1 ≤ Λ) (hγΛ : Λ ^ 1000 ≤ γ') :
    1 ≤ ⌈Real.log m / Real.log γ'⌉₊ ∧ m ≤ γ' ^ ⌈Real.log m / Real.log γ'⌉₊ ∧
    Λ ^ ⌈Real.log m / Real.log γ'⌉₊ ≤ Λ * m ^ ((1 : ℝ) / 1000) ∧
    (⌈Real.log m / Real.log γ'⌉₊ : ℝ) ≤ Real.log m / Real.log γ' + 1 ∧
    (⌈Real.log m / Real.log γ'⌉₊ : ℝ) ≤ Real.log m / Real.log 2 + 1 := by
  set r := Real.log m / Real.log γ' with hr
  have hlm : 0 < Real.log m := Real.log_pos hm
  have hlγ : Real.log 2 ≤ Real.log γ' := Real.log_le_log (by norm_num) hγ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlγ0 : 0 < Real.log γ' := lt_of_lt_of_le hl2 hlγ
  have hr0 : 0 < r := div_pos hlm hlγ0
  have hk1 : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0.le).le
  have hkr : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hγ0 : 0 < γ' := by linarith
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith), ?_, ?_, hk1, ?_⟩
  · rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
    calc Real.log m = r * Real.log γ' := by rw [hr]; field_simp
      _ ≤ ⌈r⌉₊ * Real.log γ' := mul_le_mul_of_nonneg_right hkr hlγ0.le
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hΛ0.ne' (by positivity), Real.log_rpow (by linarith)]
    have hlΛ : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
    have h1000 : 1000 * Real.log Λ ≤ Real.log γ' := by
      have := Real.log_le_log (by positivity) hγΛ
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h2 : r * Real.log Λ ≤ 1 / 1000 * Real.log m := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ hlγ0]
      have := mul_le_mul_of_nonneg_left h1000 hlm.le
      nlinarith
    calc (⌈r⌉₊ : ℝ) * Real.log Λ ≤ (r + 1) * Real.log Λ := mul_le_mul_of_nonneg_right hk1 hlΛ
      _ ≤ Real.log Λ + 1 / 1000 * Real.log m := by nlinarith
  · have : r ≤ Real.log m / Real.log 2 := div_le_div_of_nonneg_left hlm.le hl2 hlγ
    linarith

/-! ### `γ` -/

section Gam

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ b₀ ε : ℝ}

omit [DecidableEq V] in
theorem slow_gam (H : SlowReg G n d ℓ μ m R C₀ b₀ ε) {j : ℕ}
    (hjq : (j : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1) :
    (j : ℝ) * (m / R) / (2 * (b₀ * C₀)) ≤ gamJ n d j ∧ gamJ n d j ≤ j * (b₀ * C₀ * (m / R)) := by
  obtain ⟨g1, g2⟩ := H.gam_bounds hjq
  have hl := H.kdn_lo; have hh := H.kdn_hi
  have hb := H.b₀0; have hC := H.C₀1
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  constructor
  · refine le_trans ?_ g1
    calc (j : ℝ) * (m / R) / (2 * (b₀ * C₀)) = (j : ℝ) * (m / R / (b₀ * C₀)) / 2 := by
          field_simp
      _ ≤ (j : ℝ) * ((d : ℝ) ^ 2 / n * ((d : ℝ) / n)) / 2 := by gcongr
  · exact g2.trans (mul_le_mul_of_nonneg_left hh hj)

omit [DecidableEq V] in
/-- The consequences of the choice `j = sj C₀ b₀`. -/
theorem slow_gam_sj (H : SlowReg G n d ℓ μ m R C₀ b₀ ε) (hC₀ : 8 ≤ C₀)
    (hjq : (sj C₀ b₀ : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1) :
    80 ≤ gamJ n d (sj C₀ b₀) ∧ 2 ≤ gamJ n d (sj C₀ b₀) / 40 ∧
    slowΛ C₀ b₀ ^ 1000 ≤ gamJ n d (sj C₀ b₀) / 40 ∧ m / R ≤ gamJ n d (sj C₀ b₀) / 40 ∧
    gamJ n d (sj C₀ b₀) ≤ sj C₀ b₀ * (b₀ * C₀ * (m / R)) := by
  have hb₀ := H.b₀_ge
  obtain ⟨g1, g2⟩ := slow_gam H hjq
  have hj := sj_ge (C₀ := C₀) (b₀ := b₀)
  have hΛ := sΛ_ge (C₀ := C₀) hb₀
  have hg := H.g_ge
  have hg0 := H.g0
  have hb := H.b₀0
  have hC0 : 0 < C₀ := by linarith
  have hL0 : 0 ≤ slowΛ C₀ b₀ ^ 1000 := by positivity
  -- `γ ≥ j g/(2b₀C₀) ≥ 80 C₀ g (1 + Λ¹⁰⁰⁰)`
  have h1 : 80 * C₀ * (m / R) * (1 + slowΛ C₀ b₀ ^ 1000) ≤ gamJ n d (sj C₀ b₀) := by
    refine le_trans ?_ g1
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hj hg0.le
    nlinarith
  have h2 : 80 * (1 + slowΛ C₀ b₀ ^ 1000) ≤ 80 * C₀ * (m / R) * (1 + slowΛ C₀ b₀ ^ 1000) := by
    have : 1 ≤ C₀ * (m / R) := by
      have := mul_le_mul_of_nonneg_left hg hC0.le
      rwa [mul_one_div_cancel hC0.ne'] at this
    nlinarith
  have h3 : m / R * (1 + slowΛ C₀ b₀ ^ 1000) ≤ 80 * C₀ * (m / R) * (1 + slowΛ C₀ b₀ ^ 1000) / 40 := by
    have : m / R * (1 + slowΛ C₀ b₀ ^ 1000) ≥ 0 := by positivity
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, g2⟩
  have : m / R ≤ m / R * (1 + slowΛ C₀ b₀ ^ 1000) := le_mul_of_one_le_right hg0.le (by linarith)
  linarith

omit [DecidableEq V] in
/-- The empty-outcome condition `10 s κ(1 + 2R) ≤ d` for `s ≤ m/(30C₀)`. -/
theorem slow_s_empty (H : SlowReg G n d ℓ μ m R C₀ b₀ ε) {s : ℝ} (_hs0 : 0 ≤ s)
    (hs : s ≤ m / (30 * C₀)) : 10 * (s * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) ≤ d := by
  have hn := H.nR; have hd := H.dR; have hm := H.m0; have hR := H.R1; have hC := H.C₀1
  have hdn := H.dn_hi
  have e : 10 * (s * ((d : ℝ) ^ 2 / n * (1 + 2 * R))) = d * (10 * s * ((d : ℝ) / n * (1 + 2 * R))) := by
    field_simp
  rw [e]
  refine mul_le_of_le_one_right hd.le ?_
  have h1 : (d : ℝ) / n * (1 + 2 * R) ≤ 3 * C₀ / m := by
    have : (d : ℝ) / n * (1 + 2 * R) ≤ C₀ / (m * R) * (3 * R) := by
      gcongr; linarith
    calc (d : ℝ) / n * (1 + 2 * R) ≤ C₀ / (m * R) * (3 * R) := this
      _ = 3 * C₀ / m := by field_simp
  calc 10 * s * ((d : ℝ) / n * (1 + 2 * R)) ≤ 10 * (m / (30 * C₀)) * (3 * C₀ / m) := by gcongr
    _ = 1 := by field_simp; ring

omit [DecidableEq V] in
/-- The standing assumptions of the slow process. -/
theorem slow_hyp (H : SlowReg G n d ℓ μ m R C₀ b₀ ε) {j : ℕ} {Cj s : ℝ} (hj : 1 ≤ j)
    (hjq : (j : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1) (hγ : 80 ≤ gamJ n d j) (hCj : 10 * cEJ C₀ b₀ ≤ Cj)
    (hCj' : 10 * cEdge C₀ b₀ j ≤ Cj) (hs1 : 1 < s) (hsm : s ≤ m / (30 * C₀)) :
    SlowHyp G n d ℓ μ m R C₀ b₀ j Cj s := by
  have hm := H.m0; have hC := H.C₀1
  have hsm' : s ≤ m := hsm.trans (div_le_self hm.le (by linarith))
  exact ⟨H.srg, H.pair, H.n_pos, H.d_pos, H.d_le, H.kap_hi, hj, hjq, hγ, hCj, hCj', hs1, hsm',
    slow_s_empty H (by linarith) hsm⟩

end Gam

/-! ### The levels and the sample bounds -/

/-- The number of dyadic levels `k₁ = ⌈C_j(γs + R)/s⌉ + 1`. -/
theorem lev_facts {Cj γ s R : ℝ} (hs : 0 < s) (h0 : 0 ≤ Cj * (γ * s + R)) :
    1 ≤ ⌈Cj * (γ * s + R) / s⌉₊ + 1 ∧
    Cj * (γ * s + R) < 2 ^ (⌈Cj * (γ * s + R) / s⌉₊ + 1) * s ∧
    ((⌈Cj * (γ * s + R) / s⌉₊ + 1 : ℕ) : ℝ) ≤ Cj * (γ * s + R) / s + 2 := by
  set x := Cj * (γ * s + R) / s with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨by omega, ?_, by push_cast; linarith⟩
  have h3 : ((⌈x⌉₊ + 1 : ℕ) : ℝ) < 2 ^ (⌈x⌉₊ + 1) := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at h3
  have : x < 2 ^ (⌈x⌉₊ + 1) := by linarith
  rw [hx, div_lt_iff₀ hs] at this
  exact this

namespace YReg

variable {Y m R C₀ : ℝ} (H : YReg Y m R C₀)
include H

/-- `c₂R/(4Y⁸) ≤ s_L ≤ c₂R` for `s_L = c₂R/(1 + m/R)²`. -/
theorem sL_bounds {c₂ : ℝ} (hc₂ : 0 < c₂) :
    c₂ * R / (4 * Y ^ 8) ≤ c₂ * R / (1 + m / R) ^ 2 ∧ c₂ * R / (1 + m / R) ^ 2 ≤ c₂ * R ∧
    0 < c₂ * R / (1 + m / R) ^ 2 := by
  have hm := H.m0; have hR := H.R0; have hY := H.Y0
  have hg : m / R ≤ Y ^ 4 := by rw [div_le_iff₀ hR]; exact H.g
  have hg0 : 0 ≤ m / R := by positivity
  have hY4 : 1 ≤ Y ^ 4 := one_le_pow₀ H.Y1
  refine ⟨?_, ?_, by positivity⟩
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 1 + m / R ≤ 2 * Y ^ 4 := by linarith
    calc (1 + m / R) ^ 2 ≤ (2 * Y ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 4 * Y ^ 8 := by ring
  · apply div_le_self (by positivity)
    have : 1 ≤ 1 + m / R := by linarith
    nlinarith

end YReg

/-! ### The constants of the bounds in the small/large alternative -/

noncomputable def sKG (C₀ b₀ : ℝ) : ℝ := sj C₀ b₀ * b₀ * C₀
noncomputable def sK1H (C₀ b₀ : ℝ) : ℝ := sCj C₀ b₀ * (sKG C₀ b₀ + 30 * C₀ ^ 2) + 2
noncomputable def sK1L (C₀ b₀ : ℝ) : ℝ := sCj C₀ b₀ * (sKG C₀ b₀ + 4 / sc₂ C₀ b₀) + 2
noncomputable def sKP (C₀ b₀ : ℝ) : ℝ := 4 * slowA₀ * 8001 * (sK1H C₀ b₀ + sK1L C₀ b₀)
noncomputable def sK2 (C₀ : ℝ) : ℝ := 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2))
noncomputable def sKBH (C₀ b₀ : ℝ) : ℝ :=
  3 * C₀ * slowA₀ + sK2 C₀ * sKG C₀ b₀ * sd₀ C₀ * slowA₀
noncomputable def sKQH (C₀ b₀ : ℝ) : ℝ :=
  2 * 8002 * slowΛ C₀ b₀ * sKBH C₀ b₀ * 8001 * sK1H C₀ b₀ / sd₀ C₀
noncomputable def sKBL (C₀ b₀ : ℝ) : ℝ := 3 * slowA₀ + sK2 C₀ * sKG C₀ b₀ * sc₂ C₀ b₀ * slowA₀
noncomputable def sKQL (C₀ b₀ : ℝ) : ℝ :=
  2 * 8002 * slowΛ C₀ b₀ * sKBL C₀ b₀ * 2 * 8001 * sK1L C₀ b₀ * 4 / sc₂ C₀ b₀
noncomputable def sKQ (C₀ b₀ : ℝ) : ℝ := sKQH C₀ b₀ + sKQL C₀ b₀ + 1
noncomputable def sKU (C₀ b₀ : ℝ) : ℝ := sCj C₀ b₀ * (sKG C₀ b₀ * sd₀ C₀ + C₀)
noncomputable def sKX (C₀ b₀ : ℝ) : ℝ := 81 ^ 2 * (b₀ * C₀ ^ 2 * sKU C₀ b₀ ^ 2) ^ 3
noncomputable def sKS (C₀ b₀ : ℝ) : ℝ :=
  slH C₀ (sCR C₀ b₀) (sc C₀ b₀) (sKP C₀ b₀) (sKQ C₀ b₀) (sJ C₀ b₀)
noncomputable def sKAc (C₀ b₀ : ℝ) : ℝ :=
  kAdj (sc C₀ b₀) (sKP C₀ b₀) (sKQ C₀ b₀) (Real.exp 1 * sf₀ C₀ b₀) (1 / (20 + 2 * C₀))
noncomputable def sPK (C₀ b₀ : ℝ) : ℝ :=
  prodK 2 (finA (slc C₀) C₀) (finB C₀ (slC₁ (sCR C₀ b₀) (sc C₀ b₀) (sJ C₀ b₀))) (finC 1 C₀) C₀

/-- The threshold for `Y` in the small/large alternative. -/
noncomputable def sY₀ (C₀ b₀ δ : ℝ) : ℝ :=
  let k := sk C₀ b₀; let d₀ := sd₀ C₀; let KP := sKP C₀ b₀; let KQ := sKQ C₀ b₀
  let KU := sKU C₀ b₀; let KX := sKX C₀ b₀; let KS := sKS C₀ b₀; let f₀ := sf₀ C₀ b₀
  let c₂ := sc₂ C₀ b₀; let K₀ := 20 + 2 * C₀; let K' := nuK C₀; let cq := scq C₀ b₀
  let J := sJ C₀ b₀
  max (32 * KP / (cq ^ 2 / 80)) <| max (8 * J * KP ^ 3 / k ^ 6) <| max (C₀ * KU) <|
  max (KP ^ 2 * (b₀ * C₀ ^ 2 / (k ^ 2 * d₀ ^ 2) + 2 * (C₀ * KQ ^ 2 / k ^ 2)) / (k ^ 2 / 12) ^ 2) <|
  max ((4 * b₀ * C₀ ^ 4 / (k ^ 3 * d₀ ^ 3) + 8 * C₀ * KQ ^ 3 / k ^ 3 +
      162 * b₀ * C₀ ^ 3 * KQ ^ 3 * KU ^ 3 / k ^ 3) / (1 / 2)) <|
  max (2 / (k ^ 3 * (d₀ ^ 3 / (b₀ * C₀ ^ 4)))) <| max (81 * b₀ * C₀ ^ 3 * KU ^ 3) <|
  max (KX / δ) <|
  max (KP ^ 2 * (64 * C₀ * b₀ * KX * KU * K₀ / (k ^ 2 * c₂ ^ 3 * δ) +
      2 * (KQ ^ 2 / k ^ 2 * (K' * (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ))))) / (k ^ 2 / 12) ^ 2) <|
  max (4 * (Real.exp 1 * f₀) * (C₀ * KU) / (k ^ 4 * (1 / K₀))) <|
  max (KP ^ 2 * (512 * C₀ ^ 2 * b₀ * KX * KU * K₀ / (k ^ 3 * c₂ ^ 4 * δ) +
      8 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ ^ 2 + 4 * C₀ * KU * KX / (c₂ * δ))))) /
        ((k / 2) ^ 2 / 12) ^ 2) <|
  max (128 * KP ^ 4 * (1 / (cq ^ 2 / 40) ^ 2 + 1 / slc C₀ ^ 2) * K₀ * (4 * KU * KX / (c₂ * δ)) /
      (k ^ 6 * keepC (k / 2) ^ 2) / (1 / 2)) <|
  max (sKAc C₀ b₀ * (KQ ^ 3 / k ^ 3) * (K' * (1 + Real.exp 1 * f₀ * (b₀ * C₀ ^ 3 * KU ^ 4))) / 9) <|
  max (K₀ * KS ^ 2 * KX / δ) <| max (K₀ * KS ^ 2 * C₀ ^ 2 / δ) <| max (sPK C₀ b₀) <|
  max (40000 * sPK C₀ b₀) <| max (sj C₀ b₀ * C₀ ^ 2) <| max (4 / c₂ + 1) <|
  max (30 * C₀ + 1) 4

end WLUpper
