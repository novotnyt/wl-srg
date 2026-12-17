import SRGLogUpperBound.Trials.Chain
import SRGLogUpperBound.Trials.Counts

/-! # Visible trials and their probability of survival

The initial set of individualised vertices is shared across trials. One step
needs at most `j * e` fresh vertices, independently of the size of that set.
-/
open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n d ℓ μ e j m : ℕ} {u K R g : ℝ} {D : FDist (St V)}
theorem vis_hJ {S : Finset V} (ω : Fin j → Fin e → V) (hs : hVs ω ⊆ S) :
    Vis G S (hJ G ω) := by
  intro x y hxy
  have ha (k : Fin j) (i : Fin e) : G.Adj x (ω k i) ↔ G.Adj y (ω k i) := by
    have hu : ω k i ∈ S := hs (mem_image_of_mem _ (mem_univ (k,i)))
    have h := vis_nbhd hu x y hxy
    rw [mem_nbhd,mem_nbhd] at h
    exact ⟨fun hx => (h.mp hx.symm).symm,fun hy => (h.mpr hy.symm).symm⟩
  simp_rw [mem_hJ, ha]

theorem vis_step {S : Finset V} {k : ℕ} {st st' : St V} (hv : Vis G (S ∪ st.2) st.1)
    (hc : #(st.2 \ S) ≤ k) (hst : 0 < (step G n d e j K R st).w st') :
    Vis G (S ∪ st'.2) st'.1 ∧ #(st'.2 \ S) ≤ k + j * e := by
  obtain ⟨a, ha, rfl⟩ := FDist.map_supp hst
  have hv' : Vis G (S ∪ a.2) a.1 ∧ #(a.2 \ S) ≤ k + j*e := by
    rcases hStep_supp ha with rfl | ⟨ω, rfl⟩
    · exact ⟨vis_empty, hc.trans (Nat.le_add_right _ _)⟩
    refine ⟨(hv.nbhdSet.mono (union_subset_union subset_rfl subset_union_left)).inter
      (vis_hJ ω (subset_union_right.trans subset_union_right)), ?_⟩
    have h : (st.2 ∪ hVs ω) \ S ⊆ (st.2 \ S) ∪ hVs ω := by
      intro v
      simp only [mem_sdiff, mem_union]
      tauto
    have hh := card_hVs_le ω
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add hc hh))
  unfold killS
  split_ifs
  · exact hv'
  · exact ⟨vis_empty,hv'.2⟩

theorem vis_run {S : Finset V} {k : ℕ} (hv : Visible G S k D) (i : ℕ) :
    Visible G S (k + i * (j * e)) (run G n d e j K R D i) := by
  induction i with
  | zero => simpa [run, FDist.chain] using hv
  | succ i ih =>
    intro st hst
    obtain ⟨a, ha, hb⟩ := FDist.bind_supp hst
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact vis_step (ih a ha).1 (ih a ha).2 hb

noncomputable def Q (K : ℝ) := max 1 (cap K / (1/2)^75)

namespace Growth
variable (H : Growth G n d ℓ μ e j u K R g)
include H

theorem survival {st : St V} (hs : st.1.Nonempty) (hu : 96 * (#st.1 : ℝ) ≤ u) :
    1/2 ≤ (step G n d e j K R st).prob fun a => a.1.Nonempty := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast H.hd
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hr : 1 ≤ R := H.pair.R_ge
  have he : (#st.1 : ℝ)*((d : ℝ)^2/n*(1+2*R))/d ≤ 1/4 := by
    calc
      _ = (#st.1 : ℝ) * ((d : ℝ)/n) * (1+2*R) := by field_simp
      _ ≤ (#st.1 : ℝ) * ((d : ℝ)/n) * (3*R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1/4 := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (d:ℝ)/n)) (by linarith : 0 ≤ R)
        linarith only [h, H.pair.s3_hi]
  unfold step kStep
  rw [FDist.prob_map]
  refine le_trans ?_ ((hStep_win H.graph H.pair H.hn H.hd H.hdn H.hj H.hq H.hβ H.gamma
    H.Kpos hs).trans (FDist.prob_mono _ ?_))
  · linarith only [he, H.hk]
  · intro a _ ha
    simpa [killS,ha] using win_ne H.pos H.Kpos hs ha

theorem finish {k i : ℕ} {S : Finset V} {c : ℝ} (HR : SparseRange G n d ℓ μ m)
    (hi : i ≤ 75) (hc : (#S : ℝ) ≤ c*(Real.logb 2 n + 1)) (hv : Visible G S k D)
    (hp : D.prob (fun st => st.1.Nonempty) = 1)
    (hpre : ∀ t < i, (run G n d e j K R D t).AllSupp fun st =>
      st.1.Nonempty → 96 * (#st.1 : ℝ) ≤ u)
    (hend : (run G n d e j K R D i).AllSupp fun st =>
      st.1.Nonempty → 256 * Q K * d * #st.1 ≤ n)
    (hm : ∀ x y, x ≠ y → M G n d (run G n d e j K R D i) x y ≤ cap K) :
    Bound G n (c + cost (k + i*(j*e)) (Q K)) := by
  let T := run G n d e j K R D i
  let E (st : St V) := st.1.Nonempty
  have h0 : (0 : ℝ) < (1/2)^75 := by positivity
  have hs : (1/2)^75 ≤ T.prob E := by
    refine le_trans ?_ (chain_prob_ge (D₀ := D) (K := fun _ => step G n d e j K R) E i
      (fun t ht a ha h => H.survival h (hpre t ht a ha h)))
    rw [show D.prob E = 1 from hp, mul_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  have ht : Visible G S (k + i*(j*e)) T := vis_run hv i
  refine of_moments HR (le_max_left _ _) hc (D := T.cond E)
    (fun st h => ht st (FDist.cond_supp' h)) (fun st h => ?_) ?_
  · have hh := FDist.cond_supp (h0.trans_le hs) h
    exact ⟨hh,hend st (FDist.cond_supp' h) hh⟩
  intro x y hxy
  refine (T.exp_cond_le E (fun st => mul_nonneg (rho_nonneg _ _) (rho_nonneg _ _))
    h0 hs).trans ?_
  exact (div_le_div_of_nonneg_right (hm x y hxy) h0.le).trans (le_max_right _ _)

end Growth
end WLUpper.Trial
