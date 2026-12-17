/-
# The slow balanced regime: the one-step case

`one_case_core`: the one-step alternative (`φ̄ ≥ c_φ/k₀`) with all numeric conditions of
`oneBranch` verified for `Y = m^{1/4000}` above an explicit threshold.
-/
import SRGLogUpperBound.Sparse.SlowFinal

open Finset

namespace WLUpper

/-! ### The constants of the one-step bounds -/

noncomputable def ok (C₀ b₀ : ℝ) : ℝ := cseq (oc C₀ b₀) 3
noncomputable def oKY (C₀ b₀ : ℝ) : ℝ :=
  3 * slowA₀ + sK2 C₀ * sKG C₀ b₀ * 2 * slowA₀ + 3 * (slowΛ C₀ b₀ - 1)
noncomputable def oKU (C₀ b₀ : ℝ) : ℝ := 8 * cEJ C₀ b₀ * (sKG C₀ b₀ + 1) * 8001 / scφ
noncomputable def oKP (C₀ b₀ : ℝ) : ℝ := 32 * 8001 * oKU C₀ b₀ / (scφ * se₀ C₀ b₀)
noncomputable def oKQ (C₀ b₀ : ℝ) : ℝ := 16 * 8001 * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) + 1
noncomputable def oKJ (C₀ b₀ : ℝ) : ℝ := oKQ C₀ b₀ + 1
noncomputable def oPK (C₀ b₀ : ℝ) : ℝ :=
  prodK 2 (finA (oc C₀ b₀ / 2) C₀) (finB C₀ 10) (finC 1 C₀) C₀

/-- The threshold for `Y` in the one-step alternative. -/
noncomputable def oY₀ (C₀ b₀ δ : ℝ) : ℝ :=
  let k := ok C₀ b₀; let KU := oKU C₀ b₀; let KP := oKP C₀ b₀; let KQ := oKQ C₀ b₀
  let KJ := oKJ C₀ b₀; let f₀ := of₀ C₀ b₀; let e₀ := se₀ C₀ b₀; let K₀ := 20 + 2 * C₀
  let K' := nuK C₀; let c₁ := ocq C₀ b₀ ^ 2 / 20
  max (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) / (e₀ * δ / 2)) <|
  max (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) / δ) <|
  max (K₀ * KP ^ 6 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / δ) <|
  max (K₀ * KP ^ 6 * C₀ ^ 2 / δ) <|
  max (f₀ * KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2) ^ 2 * (C₀ * KU) / δ) <|
  max (Real.exp 1 * f₀ * (b₀ * C₀ ^ 2 * KU ^ 2) * (C₀ * KU) / (1 / 2)) <|
  max (KJ * KP * (C₀ * KU)) <| max (C₀ * KU) <|
  max (8 * (Real.exp 1 * f₀) * C₀ / (k ^ 3 * (1 / K₀))) <|
  max ((2 * KP / k ^ 2) ^ 3 * (4 * K₀ * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) /
      (c₁ ^ 2 * (e₀ / (2 * C₀)) * δ)) / (1 / 18)) <|
  max (KP ^ 2 * (K₀ * KJ ^ 2 * C₀ * 2 / (k ^ 2 * e₀ * δ) +
      2 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ))))) /
        (k ^ 2 / 12) ^ 2) <|
  max ((9 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) * C₀ * 2 / (e₀ * δ) +
      41 * (KQ ^ 3 / k ^ 3 * (K' * (C₀ + 2 * (KJ ^ 2 * (b₀ * C₀ ^ 2 * KU ^ 2)) / (e₀ * δ)))) +
      81 / 4 * (C₀ * K') * (KQ ^ 3 / k ^ 3 * (Real.exp 1 * f₀) *
        (b₀ * C₀ ^ 2 * KU ^ 2 * (C₀ * KU) + b₀ * C₀ ^ 2 * KU ^ 2))) / (1 / 4)) <|
  max (2 * KP) <| max (oPK C₀ b₀) <| max (40000 * oPK C₀ b₀) <| max (sj C₀ b₀ * C₀ ^ 2) <|
  max (60 * C₀ + 1) 4

section Consts

variable {C₀ b₀ : ℝ} (hC₀ : 8 ≤ C₀) (hb₀ : 1 ≤ b₀)
include hC₀ hb₀

theorem ocq_pos : 0 < ocq C₀ b₀ := cN_pos (by linarith) (by have := sCj_pos hC₀ hb₀; linarith)
theorem oc_pos : 0 < oc C₀ b₀ := by
  have := ocq_pos hC₀ hb₀
  exact lt_min (by positivity) (finA_pos (by positivity) (by linarith))
theorem ok_pos : 0 < ok C₀ b₀ := cseq_pos (oc_pos hC₀ hb₀) 3
theorem oLlo_pos : 0 < oLlo C₀ b₀ := by
  unfold oLlo; have := se₀_pos hC₀ hb₀; have : 0 < b₀ := by linarith
  have : 0 < C₀ := by linarith
  positivity
theorem of₀_ge : 432 ≤ of₀ C₀ b₀ := by
  unfold of₀; have := oLlo_pos hC₀ hb₀
  have : 0 ≤ 2 / oLlo C₀ b₀ := by positivity
  linarith
theorem of₀_spec : 1 < of₀ C₀ b₀ * oLlo C₀ b₀ := by
  unfold of₀; have := oLlo_pos hC₀ hb₀
  rw [add_mul, div_mul_cancel₀ _ this.ne']
  have : 0 < 432 * oLlo C₀ b₀ := by positivity
  linarith

end Consts

section OneCase

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ b₀ : ℝ} [Nonempty V]

set_option maxHeartbeats 16000000 in
/-- **The one-step case** with all numeric conditions verified. -/
theorem one_case_core (H : SlowReg G n d ℓ μ m R C₀ b₀ (1 / 1000)) (hC₀ : 8 ≤ C₀) (hn2 : 2 ≤ n)
    {Y δ : ℝ} (hYR : YReg Y m R C₀) (hm4 : m ^ ((1 : ℝ) / 4) = Y ^ 1000)
    (hlogn : Real.log n ≤ 40000 * Y) (hδ : 0 < δ) (hδL : δ ≤ oLlo C₀ b₀)
    (hδK : 81 / 4 * (C₀ * nuK C₀) * (δ / (ok C₀ b₀ ^ 2 * oLlo C₀ b₀)) ≤ 1 / 4)
    (hjq : (sj C₀ b₀ : ℝ) * ((d : ℝ) / n) ^ 2 ≤ 1)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀Y : (k₀ : ℝ) ≤ 8001 * Y)
    (hφ : scφ / k₀ ≤ (∑ z, phiO G n d (sj C₀ b₀) (sCj C₀ b₀) m (se₀ C₀ b₀ * R) z) / n)
    (hY : oY₀ C₀ b₀ δ ≤ Y) :
    ∃ D : Distr V, AdmDistr G n d δ (oC C₀ b₀) (1 / 4) m R D ∧ ∀ T, 0 < D.w T →
      ∃ S' : Finset V, (#S' : ℝ) ≤ (-Real.log ((d : ℝ) / n * (se₀ C₀ b₀ * R / 2)) + 2) *
          (3 * (1 + 2 * (sj C₀ b₀ : ℝ)) + ⌈2 * (Real.exp 1 * of₀ C₀ b₀) /
            (ok C₀ b₀ ^ 3 * (1 / (20 + 2 * C₀)))⌉₊) +
          2 * ((16 * (k₀ : ℝ) * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) + 1 + 1 + 1) *
            (1 + 2 * (sj C₀ b₀ : ℝ))) ∧ Vis G S' T := by
  have hb₀ := H.b₀_ge
  simp only [oY₀, max_le_iff] at hY
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18⟩ := hY
  have hY1 := hYR.Y1; have hY0 := hYR.Y0; have hm0 := hYR.m0; have hR0 := hYR.R0
  have hR1 := hYR.R1'
  have hC0 : 0 < C₀ := by linarith
  have hb0 : 0 < b₀ := by linarith
  have hmY : Y ≤ m := by
    rw [hYR.mY]; calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 4000 := pow_le_pow_right₀ hY1 (by norm_num)
  have he₀ := se₀_pos hC₀ hb₀
  have he₀1 := se₀_le_one (b₀ := b₀) hC₀
  have hCj := sCj_pos hC₀ hb₀
  have hΛ1 := sΛ_ge (C₀ := C₀) hb₀
  have hjpos := sj_pos hC₀ hb₀
  have hA₀ : 0 < slowA₀ := by unfold slowA₀; norm_num
  have hk₀R : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hcφ : 0 < scφ := by unfold scφ slowA₀; norm_num
  have hok := ok_pos hC₀ hb₀
  have hLlo := oLlo_pos hC₀ hb₀
  have hf₀0 : 0 ≤ of₀ C₀ b₀ := by linarith [of₀_ge hC₀ hb₀]
  have hK' : 0 ≤ nuK C₀ := by unfold nuK; positivity
  have hKG : 0 ≤ sKG C₀ b₀ := by unfold sKG; positivity
  have hcJ : 0 ≤ cEJ C₀ b₀ := by unfold cEJ; positivity
  -- `γ` and the slow process with `s = 2`
  obtain ⟨hγ80, hγ2, hγΛ, hγg, hγhi⟩ := slow_gam_sj H hC₀ hjq
  set γ := gamJ n d (sj C₀ b₀) with hγdef
  have hγ0 : 0 ≤ γ := by linarith
  have hγR : γ ≤ sKG C₀ b₀ * R := by
    have hmR : m / R ≤ R := by rw [div_le_iff₀ hR0]; nlinarith [hYR.mRR]
    unfold sKG
    calc γ ≤ sj C₀ b₀ * (b₀ * C₀ * (m / R)) := hγhi
      _ ≤ sj C₀ b₀ * (b₀ * C₀ * R) := by gcongr
      _ = sj C₀ b₀ * b₀ * C₀ * R := by ring
  have hcE : 0 ≤ cEdge C₀ b₀ (sj C₀ b₀) := by unfold cEdge; positivity
  have hCjE : 10 * cEJ C₀ b₀ ≤ sCj C₀ b₀ := by unfold sCj; linarith
  have hCjE' : 10 * cEdge C₀ b₀ (sj C₀ b₀) ≤ sCj C₀ b₀ := by unfold sCj; linarith
  have hs2 : (2 : ℝ) ≤ m / (30 * C₀) := by rw [le_div_iff₀ (by positivity)]; linarith
  have Ho := slow_hyp H hjpos hjq hγ80 hCjE hCjE' (by norm_num : (1 : ℝ) < 2) hs2
  -- the bounds
  set UB : ℝ := 8 * cEJ C₀ b₀ * (sKG C₀ b₀ + 1) * k₀ / scφ with hUBdef
  have hUB0 : 0 ≤ UB := by positivity
  have hUB : 8 * (cEJ C₀ b₀ * (γ + R)) * k₀ / scφ ≤ UB * R := by
    rw [hUBdef, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hcφ.le
    have : γ + R ≤ (sKG C₀ b₀ + 1) * R := by linarith
    have h1 : 0 ≤ 8 * cEJ C₀ b₀ * k₀ := by positivity
    nlinarith
  have hKY : slowB R C₀ γ 2 + (slowΛ C₀ b₀ - 1) * (1 + 2 * R) ≤ oKY C₀ b₀ * R := by
    unfold slowB oKY
    have hK2 : 0 ≤ sK2 C₀ := by unfold sK2; positivity
    have e : 16 * (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * γ * 2 * slowA₀ = sK2 C₀ * γ * 2 * slowA₀ := by
      unfold sK2; ring
    rw [e]
    have h1 : (1 + 2 * R) * slowA₀ ≤ 3 * slowA₀ * R := by nlinarith
    have h2 : sK2 C₀ * γ * 2 * slowA₀ ≤ sK2 C₀ * sKG C₀ b₀ * 2 * slowA₀ * R := by
      have := mul_le_mul_of_nonneg_left hγR (by positivity : 0 ≤ sK2 C₀ * 2 * slowA₀)
      nlinarith
    have h3 : (slowΛ C₀ b₀ - 1) * (1 + 2 * R) ≤ 3 * (slowΛ C₀ b₀ - 1) * R := by nlinarith
    nlinarith
  have hUBY : UB ≤ oKU C₀ b₀ * Y := by
    calc UB = 8 * cEJ C₀ b₀ * (sKG C₀ b₀ + 1) * k₀ / scφ := rfl
      _ ≤ 8 * cEJ C₀ b₀ * (sKG C₀ b₀ + 1) * (8001 * Y) / scφ := by gcongr
      _ = oKU C₀ b₀ * Y := by unfold oKU; ring
  set PB : ℝ := 32 * k₀ * UB / (scφ * se₀ C₀ b₀) with hPBdef
  have hPB0 : 0 ≤ PB := by positivity
  have hPBY : PB ≤ oKP C₀ b₀ * Y ^ 2 := by
    calc PB = 32 * k₀ * UB / (scφ * se₀ C₀ b₀) := rfl
      _ ≤ 32 * (8001 * Y) * (oKU C₀ b₀ * Y) / (scφ * se₀ C₀ b₀) := by gcongr
      _ = oKP C₀ b₀ * Y ^ 2 := by unfold oKP; ring
  have hKY0 : 0 ≤ oKY C₀ b₀ := by
    unfold oKY
    have : 0 ≤ sK2 C₀ := by unfold sK2; positivity
    have : 0 ≤ slowΛ C₀ b₀ - 1 := by linarith
    positivity
  set QB : ℝ := 16 * k₀ * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) + 1 with hQBdef
  have hQB0 : 0 ≤ QB := by positivity
  have hQBY : QB ≤ oKQ C₀ b₀ * Y := by
    have h1 : 16 * (k₀ : ℝ) * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) ≤
        16 * 8001 * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) * Y := by
      have h2 : 16 * (k₀ : ℝ) * oKY C₀ b₀ ≤ 16 * 8001 * oKY C₀ b₀ * Y := by
        have := mul_le_mul_of_nonneg_left hk₀Y (by positivity : (0 : ℝ) ≤ 16 * oKY C₀ b₀)
        linarith
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h2 (by positivity)
    calc QB = 16 * k₀ * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) + 1 := rfl
      _ ≤ 16 * 8001 * oKY C₀ b₀ / (scφ * se₀ C₀ b₀) * Y + 1 * Y := by linarith
      _ = oKQ C₀ b₀ * Y := by unfold oKQ; ring
  set JB : ℝ := QB + 1 with hJBdef
  have hJB0 : 0 ≤ JB := by positivity
  have hJBY : JB ≤ oKJ C₀ b₀ * Y := by
    calc JB = QB + 1 := rfl
      _ ≤ oKQ C₀ b₀ * Y + 1 * Y := by linarith
      _ = oKJ C₀ b₀ * Y := by unfold oKJ; ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hm4' : (4 : ℝ) ≤ m := le_trans y18 hmY
  have hc₁ : 0 < ocq C₀ b₀ ^ 2 / 20 := by have := ocq_pos hC₀ hb₀; positivity
  obtain ⟨Dd, hDd, hvis⟩ := oneBranch H.srg H.pair H.n_pos H.d_pos H.d_le hn2 Ho H.kap_lo
    (e₀ := se₀ C₀ b₀) (c₁ := scφ) (k₀ := (k₀ : ℝ)) (UB := UB) (KY := oKY C₀ b₀) (δ := δ)
    (c := oc C₀ b₀) (cq := ocq C₀ b₀) (Llo := oLlo C₀ b₀) (Lhi := b₀ * C₀ ^ 2 * UB ^ 2)
    (τhi := C₀ * UB / m) (ulo := se₀ C₀ b₀ * R / 2) (PB := PB) (QB := QB) (JB := JB)
    (f₀ := of₀ C₀ b₀) he₀ he₀1 hcφ hk₀R hδ hm4' hφ hUB hKY rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (of₀_ge hC₀ hb₀) hδL (of₀_spec hC₀ hb₀)
    (hYR.oneSB1 hb0 he₀ hδ hUB0 hUBY hJB0 hJBY y1)
    (hYR.oneSB2 hb0 hδ hUB0 hUBY hJB0 hJBY y2)
    (hYR.oneSB3 hb0 hδ hUB0 hUBY hJB0 hJBY hPB0 hPBY hm4 y3)
    (hYR.oneSB4 hδ hPB0 hPBY y4)
    (hYR.oneSB5 hb0 hδ hf₀0 hUB0 hUBY hJB0 hJBY y5)
    (hYR.oneSB5' hb0 hf₀0 hUB0 hUBY y6)
    (hYR.oneSB6 hUB0 hUBY hJB0 hJBY hPB0 hPBY y7)
    (hYR.oneSB6' hUB0 hUBY y8)
    (hYR.oneSB7 hf₀0 hok y9)
    (hYR.oneSB8 hb0 he₀ hδ hc₁ hok hUB0 hUBY hJB0 hJBY hPB0 hPBY y10)
    (hYR.oneSB9 hb0 he₀ hδ hok hK' hUB0 hUBY hJB0 hJBY hPB0 hPBY hQB0 hQBY y11)
    (hYR.oneSB10 hb0 he₀ hδ hok hK' hf₀0 hLlo hUB0 hUBY hJB0 hJBY hQB0 hQBY hδK y12)
    (hYR.oneSB11 hPBY y13) (hYR.slK hm4 y14) (hYR.slLog hlogn0 hlogn y15)
  exact ⟨Dd, hDd, hvis⟩

end OneCase

end WLUpper
