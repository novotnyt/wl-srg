import SRGLogUpperBound.PairCriterion
import SRGLogUpperBound.Outside.Common12
import SRGLogUpperBound.Sparse.Pair
import SRGLogUpperBound.Geometric

/-! # Visible sets for the pair criterion, Section 6.1 of `wl-srg-version5.tex` -/
open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ} {u R B Q C : ℝ} {k : ℕ} {D : FDist (St V)}

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (C : ℝ) :=
  ∃ S : Finset V, (#S : ℝ) ≤ C * (Real.logb 2 n + 1) ∧ Discrete G S

theorem Bound.mono {C' : ℝ} (h : Bound G n C) (hc : C ≤ C') : Bound G n C' := by
  obtain ⟨S, hs, hd⟩ := h
  exact ⟨S, hs.trans (mul_le_mul_of_nonneg_right hc (by linarith [logb_nonneg_nat n])), hd⟩

noncomputable def cost (k : ℕ) (Q : ℝ) := ProgressHyp.coeff (256 * Q) k

theorem cost_mono {k' : ℕ} {Q' : ℝ} (hk : k ≤ k') (hq : 0 ≤ Q) (h : Q ≤ Q') :
    cost k Q ≤ cost k' Q' := by
  unfold cost ProgressHyp.coeff
  gcongr

def Visible (G : SimpleGraph V) [DecidableRel G.Adj] (S₀ : Finset V) (k : ℕ) (D : FDist (St V)) :=
  D.AllSupp fun st => Vis G (S₀ ∪ st.2) st.1 ∧ #(st.2 \ S₀) ≤ k

theorem of_moments (H : SparseRange G n d ℓ μ m) (hQ : 1 ≤ Q)
    {S₀ : Finset V} (hc : (#S₀ : ℝ) ≤ C * (Real.logb 2 n + 1)) (hv : Visible G S₀ k D)
    (hs : D.AllSupp fun st => st.1.Nonempty ∧ 256 * Q * d * #st.1 ≤ n)
    (hp : ∀ x y, x ≠ y → D.exp (fun st => rho G n d st.1 x * rho G n d st.1 y) ≤ Q) :
    Bound G n (C + cost k Q) := by
  let f (st : St V) (v : V) := (n : ℝ) * sw st.1 v
  have hsup : Supplies G D (fun st => S₀ ∪ (st.2 \ S₀)) f := by
    intro st hst v w hvw
    change crp G (S₀ ∪ (st.2 \ S₀)) v w at hvw
    rw [show S₀ ∪ (st.2 \ S₀) = S₀ ∪ st.2 by ext; simp] at hvw
    simp only [f, sw, (hv st hst).1 v w hvw]
  have hd := H.mu_pos.trans H.mu_lt
  have hf : PairCrit.Dens G n d Q D f := by
    refine ⟨fun st v => mul_nonneg (by positivity) (sw_nonneg _ _), ?_, ?_, ?_⟩
    · intro st hst
      unfold f
      rw [← mul_sum, sum_sw _ (hs st hst).1, mul_one]
    · intro st hst x hx
      have hk : (0 : ℝ) < #st.1 := by exact_mod_cast card_pos.mpr (hs st hst).1
      unfold f sw at hx ⊢
      split_ifs at * with h
      · rw [← mul_div_assoc, mul_one, le_div_iff₀ hk]
        exact (hs st hst).2
      · simp at hx
    · intro x y hxy
      have he (st : St V) (x : V) : nbAvg G d (f st) x = rho G n d st.1 x := by
        unfold f nbAvg
        rw [← mul_sum, rho_eq hd]
        ring
      simp_rw [he]
      exact hp x y hxy
  obtain ⟨S, hS, hD⟩ := pair_criterion H.srg H.ne_top H.mu_pos H.mu_lt H.half hQ
    (ent := fun st => st.2 \ S₀) S₀ (k := k) (fun st h => (hv st h).2) hsup hf
  exact ⟨S, hS.trans (by rw [add_mul]; exact add_le_add hc le_rfl), hD⟩

/-- Set lemma. The factor 260 comes from the walk bound for a sparse pair with constant 8. -/
theorem of_spread (H : SparseRange G n d ℓ μ m) (hP : SparsePair G n d ℓ μ u R 8)
    (hv : Visible G ∅ k D) (hB : 0 ≤ B) (hsp : Spread G n d B D)
    {s : ℝ} (hs : 0 < s) (hQ : 1 ≤ Q) (h : B * (2 * R / s + 260) ≤ Q)
    (ht : D.AllSupp fun st => s ≤ #st.1 ∧ 256 * Q * d * #st.1 ≤ n) :
    Bound G n (cost k Q) := by
  have hd := H.mu_pos.trans H.mu_lt
  have hn := H.half
  rw [← zero_add (cost k Q)]
  refine of_moments H hQ (by simp) hv (fun st hst => ⟨?_, (ht st hst).2⟩) ?_
  · exact card_pos.mp (by exact_mod_cast hs.trans_le (ht st hst).1)
  · intro x y hxy
    refine (moments_pair H.srg hP (by omega) hd D hsp hB hs (fun st hst => (ht st hst).1)
      hxy).trans ?_
    linarith

theorem common (H : SparseRange G n d ℓ μ m) (hP : SparsePair G n d ℓ μ u R 8)
    {c : ℝ} (hc : 0 < c) (hκ : c * u ≤ (d : ℝ)^2 / n)
    (he : (d : ℝ) * μ / n < 1 / (256 * bcn c)) : Bound G n (cost 2 (bcn c)) := by
  have hd := H.mu_pos.trans H.mu_lt
  have hh := H.half
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : (0 : ℝ) < μ := by exact_mod_cast H.mu_pos
  have hQ : 1 ≤ bcn c := by unfold bcn; have : 0 ≤ 64 / c := (by positivity); linarith
  have hpos : 0 < ∑ z, neW G z := by
    rw [sum_neW H.srg]
    have : (2 : ℝ) * d + 1 ≤ n := by exact_mod_cast hh
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    apply mul_pos hnR; linarith
  apply of_spread H hP _ (by norm_num : (0 : ℝ) ≤ 16384)
    (common_spread H.srg hP hn hd hh H.mu_pos hpos) hμ hQ
  · have h : 2 * R / μ ≤ 64 / c := by
      rw [div_le_div_iff₀ hμ hc]
      linarith [hP.mu_lo, mul_le_mul_of_nonneg_right hP.R_le hc.le]
    unfold bcn
    linarith
  · intro st hst
    obtain ⟨z, hz, rfl⟩ := tupleTest_supp hst
    simp only [card_cnU H.srg hz, le_refl, true_and]
    rw [div_lt_div_iff₀ hnR (by positivity)] at he
    linarith
  · intro st hst
    obtain ⟨z, _, rfl⟩ := tupleTest_supp hst
    refine ⟨(vis_nbhd (mem_union_right _ (mem_image_of_mem z (mem_univ 0)))).inter
      (vis_nbhd (mem_union_right _ (mem_image_of_mem z (mem_univ 1)))), ?_⟩
    rw [sdiff_empty]
    exact card_image_le.trans (by simp)

end WLUpper.Trial
