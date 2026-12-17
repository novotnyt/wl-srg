import SRGLogUpperBound.Trials.Growth
import SRGLogUpperBound.Outside.Grow12Input

/-! # Choosing the parameters above the balanced range

Here the intersection probability is large enough to give a fixed minimum
growth factor by increasing the number of copies. All thresholds and the
number of copies depend only on the two cutoffs, independently of the graph.
-/
namespace WLUpper.Trial

private theorem scale {n d u R g T J q w : ℝ} (hn : 0 < n) (hd : 0 < d) (hu : 0 < u)
    (hr : 1 ≤ R) (hq : 1 ≤ q) (hw : 1 ≤ w) (hg : 8 ≤ g)
    (h1 : R^2 ≤ T*u) (h2 : g*R^2 ≤ J*u) (h3 : d/n*u*R ≤ 8)
    (ht : 384*w*T ≤ R) (ht' : 384*w*T ≤ g) (hj : 2048*q*w*(J+2*T) ≤ R) :
    96 * (w * (g*R + 2*R^2)) ≤ u*g ∧ 256*q*d*(w*(g*R + 2*R^2)) ≤ n := by
  have hr0 : 0 < R := by linarith
  have hg0 : 0 < g := by linarith
  have a : 384*w*R ≤ u := by
    apply le_of_mul_le_mul_right _ hr0
    linarith only [mul_le_mul_of_nonneg_right ht hu.le,
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 384*w)]
  have b : 384*w*R^2 ≤ u*g := by
    linarith only [mul_le_mul_of_nonneg_right ht' hu.le,
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 384*w)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a hg0.le,b, mul_pos hu hg0]
  have c : 2048*q*w*(g+2*R) ≤ u := by
    apply le_of_mul_le_mul_right _ hr0
    have hc : (g+2*R)*R ≤ (J+2*T)*u := by
      linarith only [h1,h2,mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)) hg0.le]
    linarith only [mul_le_mul_of_nonneg_right hj hu.le,
      mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2048*q*w)]
  have hd' : d*u*R ≤ 8*n := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hn] at h3
    exact h3
  linarith only [hd',mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ d*R)]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ}

theorem growth {h : ℕ} (HA : AboveHyp G n d ℓ μ m h) {bs d₀ : ℝ} (hbs : 0 < bs)
    (hd₀ : 0 < d₀) (hb : bH n d ℓ μ h ≤ bs) (hγh : d₀ < gammaH n d h)
    {A : ℝ} (ha : 8 ≤ A) (ha' : 384*W KG*(32768*bs) ≤ A)
    {j : ℕ} (hj : 2 * KG * A / d₀ ≤ j) {S : ℝ} (hS : S ^ 1000 ≤ n)
    (hS1 : 16 ≤ S) (hS2 : 8 * j ≤ S) (hS3 : 6 + 192 * 32768 * bs ≤ S)
    (hS4 : A ≤ S) (hS5 : 2048*Q KG*W KG*(j*2^26+2*(32768*bs)) ≤ S) :
    Bound G n (growC KG j) := by
  classical
  obtain ⟨hm2, hμ1, hℓ, -, hn0, hd20, -⟩ := HA.range.basic
  have hsrg := HA.range.srg
  have hP := HA.pair
  have hnN : 0 < n := by exact_mod_cast hn0
  have hdR : (0 : ℝ) < d := by linarith
  have hdN : 0 < d := by exact_mod_cast hdR
  obtain ⟨hm1, -, hRdn, -, hdnm, -, -, -, -⟩ := hP.facts hnN hdN
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hsrg.card]; exact hnN)
  have hnR : (0 : ℝ) < n := hn0
  have hm0 : (0 : ℝ) < m := by linarith
  have hR1 : 1 ≤ edgeExcess d μ m := hP.R_ge
  have hRle : edgeExcess d μ m ≤ 8 * m := hP.R_le
  -- the scale `w = m^{1/100}`
  have hS0 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨hSw, hw100, hw8, hnw⟩ := s_facts hS0 hP.m_ge hS HA.R_gt
  set R := edgeExcess d μ m with hRdef
  set w : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100) with hw
  have hw2 : 2 ≤ w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hwm : w ≤ m := by rw [← hw100]; exact le_self_pow₀ hw1 (by norm_num)
  have hR16 : 16 ≤ R := by
    have h1 : (2 : ℝ) ^ 8 ≤ w ^ 8 := pow_le_pow_left₀ (by norm_num) hw2 8
    have h2 : (2 : ℝ) ^ 8 = 256 := by norm_num
    linarith
  obtain ⟨hRb, hγb⟩ := grow_facts HA hR16
  have hγh0 : 0 ≤ gammaH n d h := by unfold gammaH; positivity
  have hR2 : R ^ 2 ≤ 32768 * bs * m := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 32768 * m)
    linarith
  have hγR : gammaH n d h * R ^ 2 ≤ 2 ^ 26 * m := by
    have h1 := mul_le_mul_of_nonneg_left hRb hγh0
    have h3 := mul_le_mul_of_nonneg_left hγb (by positivity : (0 : ℝ) ≤ 32768 * m)
    have e : gammaH n d h * (32768 * m * bH n d ℓ μ h) =
        32768 * m * (gammaH n d h * bH n d ℓ μ h) := by ring
    have e2 : (2 : ℝ) ^ 26 = 32768 * 2048 := by norm_num
    linarith
  -- `j ≥ 1` and `j(d/n)^h ≤ 1`
  have hK4 := KG_ge
  have hK0 : 0 < KG := by linarith
  have ha0 : 0 < A := by linarith
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hj0)
  have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm8j : 8 * (j : ℝ) ≤ m := hS2.trans (hSw.trans hwm)
  have hy0 : 0 < (d : ℝ) / n := by positivity
  have hy1 : (d : ℝ) / n ≤ 1 := by
    refine hdnm.trans ?_
    rw [div_le_one hm0]; linarith
  have hdn : d ≤ n := by
    have : (d : ℝ) ≤ n := by rwa [div_le_one hnR] at hy1
    exact_mod_cast this
  have hh1 : 1 ≤ h := by have := HA.h_ge; omega
  have hq : (j : ℝ) * ((d : ℝ) / n) ^ h ≤ 1 := by
    have h1 : ((d : ℝ) / n) ^ h ≤ (d : ℝ) / n := pow_le_of_le_one hy0.le hy1 (by omega)
    have h2 : (j : ℝ) * ((d : ℝ) / n) ≤ j * (8 / m) := mul_le_mul_of_nonneg_left hdnm hj0.le
    have h3 : (j : ℝ) * (8 / m) ≤ 1 := by rw [mul_div_assoc', div_le_one hm0]; linarith
    calc (j : ℝ) * ((d : ℝ) / n) ^ h ≤ j * ((d : ℝ) / n) := mul_le_mul_of_nonneg_left h1 hj0.le
      _ ≤ 1 := h2.trans h3
  have hβ : ((ℓ : ℝ) / d) ^ h * ((d : ℝ) ^ 2 / n) ≤ 2 := HA.beta_le
  -- the growth factor `γ`
  have hpge := pH_ge (n := n) (d := d) hq hy1 hy0.le
  have hple := pH_le (n := n) (d := d) h j hy1 hy0.le
  have hγlo : (j : ℝ) * gammaH n d h / 2 ≤ gH n d h j := by
    unfold gH gammaH
    have := mul_le_mul_of_nonneg_left hpge hdR.le
    calc (j : ℝ) * (d * ((d : ℝ) / n) ^ h) / 2 = d * ((j : ℝ) * ((d : ℝ) / n) ^ h / 2) := by ring
      _ ≤ _ := this
  have hγhi : gH n d h j ≤ j * gammaH n d h := by
    unfold gH gammaH
    have := mul_le_mul_of_nonneg_left hple hdR.le
    calc (d : ℝ) * pH n d h j ≤ d * ((j : ℝ) * ((d : ℝ) / n) ^ h) := this
      _ = _ := by ring
  have hjγ : 2 * KG * A ≤ j * gammaH n d h := by
    have h1 : 2 * KG * A / d₀ * d₀ ≤ j * gammaH n d h := mul_le_mul hj hγh.le hd₀.le hj0.le
    rwa [div_mul_cancel₀ _ hd₀.ne'] at h1
  let g := gH n d h j / KG
  have hag : A ≤ g := (le_div_iff₀ hK0).mpr (by linarith only [hjγ,hγlo])
  have hg := ha.trans hag
  have hK : 1 ≤ KG := by linarith
  have hgR : g*R^2 ≤ (j*2^26)*m := by
    have h1 : g ≤ j * gammaH n d h :=
      (div_le_self (by linarith only [hγlo,hjγ, show 0 < 2*KG*A by positivity]) hK).trans hγhi
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg R),
      mul_le_mul_of_nonneg_left hγR hj0.le]
  have hSR : S ≤ R := hSw.trans ((le_self_pow₀ hw1 (by decide : (8:ℕ) ≠ 0)).trans hw8)
  obtain ⟨hpre,hend⟩ := scale hnR hdR hm0 hR1 (show 1 ≤ Q KG from le_max_left _ _)
    (W_ge hK) hg hR2 hgR hP.s3_hi (ha'.trans (hS4.trans hSR)) (ha'.trans hag) (hS5.trans hSR)
  have H : Growth G n d ℓ μ h j m KG R g :=
    ⟨hsrg,hP,hnN,hdN,hdn,hj1,hq,hβ,hK,by linarith,rfl,KG_div⟩
  exact H.bound HA.range HA.h_le hg (by linarith) hpre hend (gn_m12 hm0 hw1 hw100 hnw)
    (gn_mix hnR (by exact_mod_cast hdN) hm0 hm1 hw1 hw100 hnw hR2 hbs (hS3.trans hSw))

theorem growth_constants {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ (c : ℝ) (N : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ m h : ℕ), AboveHyp G n d ℓ μ m h →
      bH n d ℓ μ h ≤ b → δ < gammaH n d h → N ≤ n → Bound G n c := by
  let A := max 8 (384*W KG*(32768*b))
  let j := ⌈2*KG*A/δ⌉₊
  let S := max (max 16 (8*(j:ℝ))) (max (6+192*32768*b)
    (max A (2048*Q KG*W KG*(j*2^26+2*(32768*b)))))
  refine ⟨growC KG j,⌈S^1000⌉₊,fun V _ _ G _ n d ℓ μ m h HA hbh hγ hn => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := show (16 ≤ S ∧ 8*(j:ℝ) ≤ S) ∧ 6+192*32768*b ≤ S ∧ A ≤ S ∧
      2048*Q KG*W KG*(j*2^26+2*(32768*b)) ≤ S from by
    have hs : S ≤ S := le_rfl
    conv at hs => lhs; unfold S
    simpa only [max_le_iff] using hs
  exact growth HA hb hδ hbh hγ (le_max_left _ _) (le_max_right _ _) (Nat.le_ceil _)
    ((Nat.le_ceil _).trans (by exact_mod_cast hn)) h₁ h₂ h₃ h₄ h₅

end WLUpper.Trial
