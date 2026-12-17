import SRGLogUpperBound.Trials.Sets
import SRGLogUpperBound.Outside.Single12Case2
import SRGLogUpperBound.Outside.EdgeNums12

/-! # From witness counts to ordinary colour refinement

The neighbourhood construction can count witnesses with multiplicity. This
gives the pair bound on the actual neighbour averages required in Section 5.
-/
open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ m : ℕ} {u R B Q C : ℝ} {k : ℕ} {D : FDist (St V)}

theorem of_counts (H : SparseRange G n d ℓ μ m)
    {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (hQ : 1 ≤ Q) (hB : B / p ≤ Q)
    {S₀ : Finset V} (hc : (#S₀ : ℝ) ≤ C * (Real.logb 2 n + 1)) (hv : Visible G S₀ k D)
    (hs : D.AllSupp fun st => st.1 = ∅ ∨ sgGood G t u st.1)
    (hpr : p ≤ D.prob (fun st => st.1.Nonempty)) (hsmall : 1024 * Q * (d * t / n) ≤ 1)
    (hcount : ∀ x y, x ≠ y → pairCount G D x y ≤ B * (d * t / n) ^ 2) :
    Bound G n (C + cost k Q) := by
  classical
  have hd := H.mu_pos.trans H.mu_lt
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := H.half; omega)
  let E (st : St V) := st.1.Nonempty
  have hgood (st) (hst : 0 < (D.cond E).w st) : sgGood G t u st.1 :=
    (hs st (FDist.cond_supp' hst)).resolve_left (FDist.cond_supp (hp.trans_le hpr) hst).ne_empty
  refine of_moments H hQ hc (D := D.cond E) (fun st hst => hv st (FDist.cond_supp' hst))
    (fun st hst => ⟨FDist.cond_supp (hp.trans_le hpr) hst, ?_⟩) ?_
  · rw [← mul_div_assoc, div_le_iff₀ hn] at hsmall
    linarith [mul_le_mul_of_nonneg_left (hgood st hst).2.1
      (show 0 ≤ 256 * Q * d by positivity)]
  intro x y hxy
  rw [exp_rho_mul hd]
  have h (z w : V) : (D.cond E).exp (fun st => sw st.1 z * sw st.1 w) ≤
      (1 / t ^ 2 / p) * incl2 D z w := by
    let A (st : St V) := z ∈ st.1 ∧ w ∈ st.1
    have h1 : (D.cond E).exp (fun st => sw st.1 z * sw st.1 w) ≤
        (1 / t^2) * (D.cond E).prob A := by
      rw [FDist.prob_eq_exp, ← FDist.exp_mul_left]
      refine FDist.exp_mono _ fun st hst => ?_
      have hc := (hgood st hst).1
      by_cases hz : z ∈ st.1
      · by_cases hw : w ∈ st.1
        · simp only [A, sw, hz, hw, ite_true, and_self, mul_one]
          rw [← sq, div_pow, one_pow]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le hc 2)
        · simp [A, sw, hw]
      · simp [A, sw, hz]
    exact h1.trans ((mul_le_mul_of_nonneg_left (D.prob_cond_le E A hp hpr)
      (by positivity : 0 ≤ 1 / t^2)).trans (le_of_eq (by change _ = _ * D.prob A; ring)))
  have hh := sum_le_sum (s := nbhd G x) fun z _ => sum_le_sum (s := nbhd G y) fun w _ => h z w
  simp_rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hcount x y hxy) (by positivity : 0 ≤ 1 / t^2 / p))
      (sq_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) hB
  field_simp

theorem vis_union {S : Finset V} {hmax : ℕ} (h : ℕ) (ω : Fin hmax → V)
    (hs : univ.image ω ⊆ S) : Vis G S (unionF G h ω) := by
  unfold unionF unionNbhd
  exact Vis.biUnion fun i _ => vis_nbhd (hs (mem_image_of_mem _ (mem_univ _)))

theorem vis_chain [Nonempty V] {S : Finset V} (hv : Visible G S k D)
    (n d hmax : ℕ) (u : ℝ) (sc : ℕ → ℝ) (i : ℕ) :
    Visible G S (k + i * hmax) (sgChain G n d hmax u sc D i) := by
  induction i with
  | zero => simpa [sgChain] using hv
  | succ i ih =>
    rw [sgChain_succ]
    intro st hst
    obtain ⟨a, ha, hs⟩ := FDist.bind_supp hst
    obtain ⟨ω, _, rfl⟩ := FDist.map_supp hs
    obtain ⟨ha', hcard⟩ := ih a ha
    constructor
    · simp only
      rcases sgSet_cases (G := G) (n := n) (d := d) u (sc (i+1)) a.1 ω with h | ⟨-, h⟩
      · rw [h]; exact vis_empty
      rw [h]
      exact (ha'.nbhdSet.mono (union_subset_union subset_rfl subset_union_left)).inter
        (vis_union _ _ (subset_union_right.trans subset_union_right))
    · have h : (a.2 ∪ univ.image ω) \ S ⊆ (a.2 \ S) ∪ univ.image ω := by
        intro v
        simp only [mem_sdiff, mem_union]
        tauto
      have hh : #(univ.image ω) ≤ hmax := card_image_le.trans (by simp)
      refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
      rw [Nat.succ_mul]
      omega

theorem vis_singD [Nonempty V] : Visible G ∅ 1 (singD V) := by
  intro st h
  obtain ⟨v, _, rfl⟩ := FDist.map_supp h
  exact ⟨vis_singleton (by simp), by simp⟩

end WLUpper.Trial
