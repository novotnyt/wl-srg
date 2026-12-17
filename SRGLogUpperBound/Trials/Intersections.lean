import SRGLogUpperBound.Trials.Sets
import SRGLogUpperBound.Outside.EdgeMain12

/-! # Common neighbourhood trials in the upper sparse range

The sets themselves are intersections of neighbourhoods of the entries. Their
probabilities need not be visible. We use the set lemma of Section 6.1 of
`wl-srg-version5.tex` directly on these intersections.
-/
open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m h : ℕ}

theorem visible_inter {a k : ℕ} (hk : a ≤ k) {w : (Fin a → V) → ℝ} {hw : ∀ z, 0 ≤ w z}
    {hpos : 0 < ∑ z, w z} : Visible G ∅ k (tupleTest w hw hpos (interU G)) := by
  intro st hst
  obtain ⟨z, _, rfl⟩ := tupleTest_supp hst
  simp only [empty_union, sdiff_empty]
  refine ⟨?_, card_image_le.trans (by simpa using hk)⟩
  intro x y he
  simp only [interU, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => by
    simpa only [mem_nbhd] using vis_nbhd (mem_image_of_mem z (mem_univ i)) x y he

noncomputable def interQ (b : ℝ) := bW b * (2048 * b + 260)

theorem inter_one {b : ℝ} (hb : 0 < b) : 1 ≤ interQ b := by
  have := bW_ge hb.le
  unfold interQ
  nlinarith

noncomputable def cutoff (b : ℝ) := 1 / (256 * interQ b * (8 * (2 + b)))

theorem cutoff_pos {b : ℝ} (hb : 0 < b) : 0 < cutoff b := by
  have := inter_one hb
  unfold cutoff
  positivity

theorem intersection (HA : AboveHyp G n d ℓ μ m h) {b : ℝ} (hb0 : 0 < b)
    (hbh : bH n d ℓ μ h ≤ b) (hR : 512 * b ≤ edgeExcess d μ m)
    (hγ : gammaH n d h ≤ cutoff b) : Bound G n (cost 5 (interQ b)) := by
  classical
  have hG := HA.range.srg
  have hP := HA.pair
  have hd := HA.range.mu_pos.trans HA.range.mu_lt
  have hn : 0 < n := by have := HA.range.half; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; exact hn)
  have hJ0 := jW_pos hb0.le
  obtain ⟨hb, hu0R⟩ := inter_hyps HA hb0 hbh
  have hu01 : 1 ≤ (n : ℝ) * ((d : ℝ) / n) ^ h := by
    refine le_trans ?_ hu0R
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  set u₀ : ℝ := n * ((d : ℝ) / n) ^ h with hu₀
  obtain ⟨E1, E2, E3⟩ := pow_div_identities hn hd h
  -- the window
  have hcard : (Fintype.card (Fin h → V) : ℝ) = (n : ℝ) ^ h := by
    rw [Fintype.card_fun, Fintype.card_fin, hG.card]; push_cast; ring
  have hsum : ∑ z : Fin h → V, (#(interU G z) : ℝ) = Fintype.card (Fin h → V) * u₀ := by
    rw [sum_card_interU hG, hcard, E1]
  have hsq : ∑ z : Fin h → V, (#(interU G z) : ℝ) ^ 2 ≤
      Fintype.card (Fin h → V) * ((2 + b) * u₀ ^ 2) := by
    refine (sum_card_interU_sq_le hG h).trans ?_
    rw [hcard]
    have h1 : (n : ℝ) * (d : ℝ) ^ h ≤ (n : ℝ) ^ h * u₀ ^ 2 := by
      rw [← E1]
      have : (0 : ℝ) ≤ (n : ℝ) ^ h * u₀ := by positivity
      nlinarith
    have h2 : (n : ℝ) * d * (ℓ : ℝ) ^ h ≤ b * ((n : ℝ) ^ h * u₀ ^ 2) := by
      rw [E2, E3 ℓ]
      have hQ : 0 ≤ ((d : ℝ) ^ 2 / n) ^ h := by positivity
      have := mul_le_mul_of_nonneg_right hb hQ
      have e : (n : ℝ) * d * (((n : ℝ) * ℓ / (d : ℝ) ^ 2) ^ h * ((d : ℝ) ^ 2 / n) ^ h) =
          n * d * (((n : ℝ) * ℓ / (d : ℝ) ^ 2) ^ h * ((d : ℝ) ^ 2 / n) ^ h) := rfl
      have e2 : (n : ℝ) * d * (b * (n / d) * ((d : ℝ) ^ 2 / n) ^ h) =
          b * ((n : ℝ) ^ 2 * ((d : ℝ) ^ 2 / n) ^ h) := by field_simp
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ n * d)
      nlinarith
    have h3 : (n : ℝ) ^ 2 * (μ : ℝ) ^ h ≤ (n : ℝ) ^ h * u₀ ^ 2 := by
      rw [E2]
      have : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n := hP.mu_hi
      have : (μ : ℝ) ^ h ≤ ((d : ℝ) ^ 2 / n) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) this h
      gcongr
    nlinarith
  obtain ⟨u, hu1, hu2, hu3⟩ := window_exists (fun z : Fin h → V => (#(interU G z) : ℝ))
    (fun z => Nat.cast_nonneg _) hu01 hb0.le hsum hsq
  rw [hcard] at hu3
  have hu0 : 0 < u := by linarith
  have hpos : 0 < ∑ z : Fin h → V, winW G u z := by
    rw [sum_winW]
    refine lt_of_lt_of_le ?_ hu3
    have : 0 < u₀ := by linarith
    positivity
  have hcount : (n : ℝ) ^ h * u₀ / (8 * (jW b : ℝ) * u) ≤ ∑ z : Fin h → V, winW G u z := by
    rw [sum_winW]; exact hu3
  have hS := inter_spread hG hn hd hb0.le hJ0 hb hP.mu_hi hu1 hcount hpos
  rw [show (16 : ℝ) * jW b * (1 + b) = bW b from rfl] at hS
  set D := tupleTest (winW G u) (winW_nonneg u) hpos (interU G) with hD
  have hsz : ∀ z : Fin h → V, 0 < winW G u z → u ≤ #(interU G z) ∧ (#(interU G z) : ℝ) ≤ 2 * u :=
    fun z hz => ⟨(winW_pos hz).1, (winW_pos hz).2.le⟩
  have hQ := inter_one hb0
  refine of_spread HA.range hP (visible_inter HA.h_le) (by linarith [bW_ge hb0.le])
    hS hu0 hQ ?_ ?_
  · unfold interQ
    apply mul_le_mul_of_nonneg_left _ (by linarith [bW_ge hb0.le])
    rw [add_le_add_iff_right, div_le_iff₀ hu0]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hu0R
    linarith [mul_le_mul_of_nonneg_left hu1 hb0.le]
  · intro st hst
    obtain ⟨z, hz, rfl⟩ := tupleTest_supp hst
    refine ⟨(hsz z hz).1, ?_⟩
    have hu : (#(interU G z) : ℝ) ≤ 8 * (2 + b) * u₀ := by linarith [(hsz z hz).2]
    have e : (d : ℝ) * u₀ / n = gammaH n d h := by unfold u₀ gammaH; field_simp
    rw [← e, cutoff, div_le_div_iff₀ hnR (by positivity)] at hγ
    change 256 * interQ b * d * (#(interU G z) : ℝ) ≤ n
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 256 * interQ b * d)).trans ?_
    linarith only [hγ]

noncomputable def edgeQ (H : ℕ) (u : ℝ) := 4 * (4 * ((H : ℝ) + 1)) * (2 / u + 260)

theorem edge_one (H : ℕ) {u : ℝ} (hu : 0 < u) : 1 ≤ edgeQ H u := by
  unfold edgeQ
  have h : 0 ≤ 2 / u := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) H]

theorem edge_window (HA : AboveHyp G n d ℓ μ m h) {a H : ℕ} (ha : a ≤ H)
    (hμℓ : (n : ℝ) * (μ : ℝ) ^ a ≤ d * (ℓ : ℝ) ^ a) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 ≤ u * edgeExcess d μ m) (P : ℝ → Prop) [DecidablePred P]
    (hp : ∀ s, P s → u * edgeExcess d μ m ≤ s ∧ 256 * edgeQ H u * d * s ≤ n)
    (hcount : n * d * (ℓ : ℝ)^a / (4 * ((H : ℝ) + 1)) ≤ ∑ z : Fin a → V, ewP G P z) :
    Bound G n (cost H (edgeQ H u)) := by
  have hd := HA.range.mu_pos.trans HA.range.mu_lt
  have hn : 0 < n := by have := HA.range.half; omega
  have hl : 0 < ℓ := by have := HA.range.lam_gt; omega
  have hr := HA.pair.R_ge
  have hsp := edge_spread HA.range.srg hn hd hl P (fun s hs => hu2.trans (hp s hs).1)
    (by positivity : 0 < 4 * ((H : ℝ) + 1)) (lt_of_lt_of_le (by positivity) hcount)
    hcount hμℓ
  refine of_spread HA.range HA.pair (visible_inter ha) (by positivity) hsp
    (by positivity : 0 < u * edgeExcess d μ m) (edge_one H hu) ?_ ?_
  · unfold edgeQ
    have hr' : 0 < edgeExcess d μ m := by linarith
    rw [show 2 * edgeExcess d μ m / (u * edgeExcess d μ m) = 2 / u by field_simp]
  · intro st hs
    obtain ⟨z, hz, rfl⟩ := tupleTest_supp hs
    exact hp _ (ewP_pos hz)

set_option maxHeartbeats 1000000 in
theorem edge (HA : AboveHyp G n d ℓ μ m h) {H : ℕ} {bs : ℝ} (hbs : 20 * (H : ℝ) + 8 ≤ bs)
    (hb : bs < bH n d ℓ μ h) (hH : 1100 ≤ H) (heps : 2 * epsD H 1100 ≤ 1 / 40)
    {cT cy S : ℝ} (hcT : 0 < cT) (hcT1 : cT ≤ 1) (hcy0 : 0 < cy)
    (hcy : 300000 * ((H : ℝ) + 1) * cy ≤ cT) (hS : 64000000 ≤ S) (hS2 : 4096016 / cT ≤ S)
    (hS3 : 40 * 2 ^ 1100 ≤ S) (hS4 : 16000 ≤ S) (hn : S ^ 1000 ≤ n)
    (hTc : 256 * edgeQ H 1 * cT ≤ 1) (hSc : 2 / cy ≤ S)
    (hSq : 2048 * edgeQ H cy ≤ S) :
    Bound G n (max (cost H (edgeQ H 1)) (cost H (edgeQ H cy))) := by
  classical
  obtain ⟨a, ha1, ha2, hcount⟩ := edge_count HA hbs hb hH heps hcT hcT1 hcy0.le hcy hS hS2 hS3 hS4
    hn
  have HS := HA.range
  have hG := HS.srg
  obtain ⟨hm2, hμ, hℓ, -, hnR, hd20, -⟩ := HS.basic
  have hn' : 0 < n := by exact_mod_cast hnR
  have hdR : (0 : ℝ) < d := by linarith
  have hd' : 0 < d := by exact_mod_cast hdR
  have hℓR : (0 : ℝ) < ℓ := by linarith
  have hℓ' : 0 < ℓ := by exact_mod_cast hℓR
  have hS1 : 1 ≤ S := le_trans (by norm_num) hS
  obtain ⟨hSs, hs100, hs8, -⟩ := s_facts hS1 HA.pair.m_ge hn HA.R_gt
  set s : ℝ := (m : ℝ) ^ ((1 : ℝ) / 100) with hsdef
  have hs1 : 1 ≤ s := hS1.trans hSs
  have hms : s ≤ m := by rw [← hs100]; exact pow_ge_self hs1 (by norm_num)
  have hs8' : s ≤ s ^ 8 := pow_ge_self hs1 (by norm_num)
  set R := edgeExcess d μ m with hRdef
  have hSR : S ≤ R := hSs.trans (hs8'.trans hs8)
  have hmS : S ≤ m := hSs.trans hms
  clear hsdef hs100 hs8 hs8' hms hSs hn hS2 hS3
  have hR2 : 2 ≤ R := by linarith only [hS, hSR]
  have hR0 : 0 < R := by linarith only [hR2]
  have hbs1 : 1 ≤ bs := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith only [hbs, this]
  have hμℓ : (n : ℝ) * (μ : ℝ) ^ a ≤ d * (ℓ : ℝ) ^ a := by
    have h1 := above_bad HA (by linarith only [hbs1]) hb ha1
    have h2 : 1 / bs ≤ 1 := by rw [div_le_one (by linarith only [hbs1])]; exact hbs1
    rw [div_le_iff₀ (by positivity)] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) h2)
  set W : ℝ := n * d * (ℓ : ℝ) ^ a with hW
  have hW0 : 0 < W := by positivity
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  -- split at `R`
  set us : ℝ := cT * n / d with hus
  set A : ℝ := ∑ z : Fin a → V, ewP G (fun s => R ≤ s ∧ s ≤ us) z with hA
  set Bs : ℝ := ∑ z : Fin a → V, ew G z * (if cy * R ≤ (#(interU G z) : ℝ) ∧
    (#(interU G z) : ℝ) < R then 1 else 0) with hBs
  have hsplit : W / (2 * ((H : ℝ) + 1)) ≤ A + Bs := by
    refine hcount.trans ?_
    rw [hA, hBs, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    simp only [ewP]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (ew_nonneg z)
    set x : ℝ := (#(interU G z) : ℝ)
    by_cases h1 : cy * R ≤ x ∧ x ≤ us
    · by_cases h2 : x < R
      · rw [ite_eq_left h1, ite_eq_left (show cy * R ≤ x ∧ x < R from ⟨h1.1, h2⟩)]
        split_ifs <;> norm_num
      · rw [ite_eq_left h1, ite_eq_left (show R ≤ x ∧ x ≤ us from ⟨le_of_not_gt h2, h1.2⟩)]
        split_ifs <;> norm_num
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  by_cases hAc : W / (4 * ((H : ℝ) + 1)) ≤ A
  · refine Bound.mono (edge_window HA ha2 hμℓ one_pos (by simpa using hR2)
      (fun s => R ≤ s ∧ s ≤ us) ?_ hAc) (le_max_left _ _)
    intro z hz
    refine ⟨by simpa using hz.1, ?_⟩
    have := edge_one H one_pos
    have hz' := (le_div_iff₀ hdR).mp hz.2
    linarith only [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ 256 * edgeQ H 1),
      mul_le_mul_of_nonneg_right hTc hnR.le]
  have hBc : W / (4 * ((H : ℝ) + 1)) ≤ Bs := by
    rw [show W / (2 * ((H : ℝ) + 1)) = 2 * (W / (4 * ((H : ℝ) + 1))) by field_simp; norm_num] at hsplit
    linarith only [hsplit, hAc]
  have hc : 2 ≤ cy * R := by rw [div_le_iff₀ hcy0] at hSc; nlinarith only [hcy0,hSc,hSR]
  refine Bound.mono (edge_window HA ha2 hμℓ hcy0 hc (fun z => cy * R ≤ z ∧ z < R)
    ?_ hBc) (le_max_right _ _)
  intro z hz
  refine ⟨hz.1, ?_⟩
  have hq := edge_one H hcy0
  have hk := HA.pair.s3_hi
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hnR] at hk
  refine (mul_le_mul_of_nonneg_left hz.2.le (show 0 ≤ 256 * edgeQ H cy * d by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 8 by norm_num)
  linarith only [hk, mul_le_mul_of_nonneg_right (hSq.trans hmS)
    (show 0 ≤ (d : ℝ) * R by positivity)]

/-- A fixed cutoff for the edge construction. -/
theorem edge_constants :
    ∃ (b C : ℝ) (N : ℕ), 0 < b ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ m h : ℕ), AboveHyp G n d ℓ μ m h →
      b < bH n d ℓ μ h → N ≤ n → Bound G n C := by
  obtain ⟨H, hH, he⟩ := exists_H
  have hQ := edge_one H one_pos
  let cT := 1 / (256 * edgeQ H 1)
  have hcT : 0 < cT := by unfold cT; positivity
  have ht1 : cT ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hTc : 256 * edgeQ H 1 * cT ≤ 1 := by unfold cT; field_simp; exact le_rfl
  let cy := cT / (300000 * ((H : ℝ) + 1))
  have hcy : 0 < cy := by unfold cy; positivity
  have hcy' : 300000 * ((H : ℝ) + 1) * cy ≤ cT := by unfold cy; field_simp; exact le_rfl
  let S := max (max (max 64000000 (4096016 / cT)) (max (40 * 2^1100) 16000))
    (max (2 / cy) (2048 * edgeQ H cy))
  refine ⟨20 * H + 8, max (cost H (edgeQ H 1)) (cost H (edgeQ H cy)), ⌈S^1000⌉₊,
    by positivity, fun V _ _ G _ n d ℓ μ m h HA hb hn => ?_⟩
  have h1 : max 64000000 (4096016 / cT) ≤ S := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : max (40 * 2^1100) 16000 ≤ S := le_trans (le_max_right _ _) (le_max_left _ _)
  exact edge HA le_rfl hb hH he hcT ht1 hcy hcy' (le_trans (le_max_left _ _) h1)
    (le_trans (le_max_right _ _) h1) (le_trans (le_max_left _ _) h2)
    (le_trans (le_max_right _ _) h2) ((Nat.le_ceil _).trans (by exact_mod_cast hn)) hTc
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))

end WLUpper.Trial
