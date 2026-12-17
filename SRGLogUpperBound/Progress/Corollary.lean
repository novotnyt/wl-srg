import SRGLogUpperBound.Progress.Lemma
import SRGLogUpperBound.Iteration

/-! # Iterating the progress lemma, Corollary 3.4 of `wl-srg-version5.tex` -/

open Finset
namespace WLUpper
namespace ProgressHyp

variable {V O Ω : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {tests : Setoid V → Finset O → Prop} {D : FDist Ω} {ent : Ω → Finset V}
    {ρ : Ω → O → ℝ} {Γ : Ω → O → Finset O} {Dn : ℕ} {R : Finset O} {B η : ℝ}
    (p : ProgressHyp G tests D ent ρ Γ Dn R B η)

open Classical in
private noncomputable def cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (tests : Setoid V → Finset O → Prop) (R : Finset O) (S : Finset V) (x y : V) : ℝ :=
  if x ≠ y ∧ crp G S x y then 1 / tieWt G tests R S x y else 0

include p

private theorem decay (S : Finset V) (x y : V) :
    D.exp (fun ω => cost G tests R (S ∪ ent ω) x y) ≤
      (1 - 1 / (64 * B^4)) * cost G tests R S x y := by
  classical
  by_cases ht : x ≠ y ∧ crp G S x y
  · have := p.Bpos
    have hw := (show 0 < 1 / B by positivity).trans_le (p.tie S x y ht.1 ht.2)
    have h := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (p.progress_lemma ht.1 ht.2) 1) (one_div_nonneg.mpr hw.le)
    rw [← D.exp_const 1, ← D.exp_sub, ← D.exp_mul_right] at h
    simp only [D.exp_const] at h
    conv_rhs => rw [cost, ite_eq_left ht]
    refine le_trans (le_of_eq (D.exp_congr ?_)) h
    intro ω _
    unfold cost decr
    simp only [ne_eq, ht.1, not_false_eq_true, true_and]
    split_ifs <;> field_simp <;> ring
  · conv_rhs => rw [cost, ite_eq_right ht, mul_zero]
    apply D.exp_le_const
    intro ω _
    unfold cost
    split_ifs with h
    · exact (ht ⟨h.1, crp_mono subset_union_left h.2⟩).elim
    · exact le_rfl

/-- The factor in front of `log₂ n + 1` for a trial with at most `k` new entries. -/
noncomputable def coeff (B : ℝ) (k : ℕ) := (k : ℝ) * (64 * B^4 * (2 * B + 3) + 1)

/-- Corollary 3.4. The fixed set `S₀` may occur in every trial and is only charged once. -/
theorem discrete {n k : ℕ} (hcard : Fintype.card V = n) (ho : #R ≤ n) (hn : 1 ≤ n)
    (S₀ : Finset V) (hk : ∀ ω, 0 < D.w ω → ∀ S, S₀ ⊆ S → #(S ∪ ent ω) ≤ #S + k) :
    ∃ S : Finset V, (#S : ℝ) ≤ #S₀ + coeff B k * (Real.logb 2 n + 1) ∧ Discrete G S := by
  classical
  have hb := p.Bpos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let c := 1 / (64 * B^4)
  have hc : c ≤ 1 := by
    have := one_le_pow₀ (show 1 ≤ B by linarith [p.two_le_B]) (n := 4)
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let Φ (S : Finset V) := ∑ x : V, ∑ y : V, cost G tests R S x y
  have hstep (S : Finset V) : ∃ ω, 0 < D.w ω ∧ Φ (S ∪ ent ω) ≤ (1 - c) * Φ S := by
    obtain ⟨ω, hω⟩ := D.exists_supp
    obtain ⟨a, ha, hmin⟩ := exists_min_image (univ.filter fun a => 0 < D.w a)
      (fun a => Φ (S ∪ ent a)) ⟨ω, mem_filter.mpr ⟨mem_univ _, hω⟩⟩
    refine ⟨a, (mem_filter.mp ha).2, le_trans (D.const_le_exp
      (f := fun ω => Φ (S ∪ ent ω)) (fun ω h => hmin ω (mem_filter.mpr ⟨mem_univ _, h⟩))) ?_⟩
    unfold Φ
    simp_rw [D.exp_sum, mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => p.decay S x y
  have iter (j : ℕ) : ∃ S, S₀ ⊆ S ∧ #S ≤ #S₀ + k * j ∧ Φ S ≤ (1 - c)^j * (B * n^2) := by
    induction j with
    | zero =>
      refine ⟨S₀, subset_rfl, by simp, ?_⟩
      have h (x y : V) : cost G tests R S₀ x y ≤ B := by
        unfold cost
        split_ifs with h
        · have hw := p.tie S₀ x y h.1 h.2
          rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hw)]
          rwa [div_le_iff₀ hb, mul_comm] at hw
        · exact hb.le
      refine (sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => h x y))).trans ?_
      simp [hcard]
      exact le_of_eq (by ring)
    | succ j ih =>
      obtain ⟨S, hS, hsz, hΦ⟩ := ih
      obtain ⟨ω, hω, hh⟩ := hstep S
      refine ⟨_, hS.trans subset_union_left, (hk ω hω S hS).trans (by rw [Nat.mul_succ]; omega),
        hh.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hΦ (sub_nonneg.mpr hc)
  let K := 64 * B^4 * (2 * B + 3)
  let t := ⌈K * (Real.logb 2 n + 1)⌉₊
  obtain ⟨S, -, hsz, hΦ⟩ := iter t
  have hl := Real.log_nonneg hn'
  have hl' : Real.log n ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl0 : 0 ≤ Real.logb 2 n := by linarith
  refine ⟨S, ?_, ?_⟩
  · have hK : 0 < K := by unfold K; positivity
    have ht : (t : ℝ) ≤ (K + 1) * (Real.logb 2 n + 1) := by
      unfold t
      linarith [Nat.ceil_lt_add_one (show 0 ≤ K * (Real.logb 2 n + 1) by positivity)]
    refine (Nat.cast_le (α := ℝ) |>.mpr hsz).trans ?_
    push_cast
    rw [coeff, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity))
  · have ht : Real.log (B * (n : ℝ)^3) < c * t := by
      rw [Real.log_mul hb.ne' (by positivity), Real.log_pow]
      push_cast
      have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (K * (Real.logb 2 n + 1)))
        (show 0 ≤ c by unfold c; positivity)
      rw [← mul_assoc, show c * K = 2 * B + 3 by unfold c K; field_simp] at hh
      refine lt_of_lt_of_le ?_ hh
      nlinarith [Real.log_le_sub_one_of_pos hb]
    have hφ : Φ S * n < 1 := by
      calc
        _ ≤ Real.exp (-(c * t)) * (B * n^2) * n :=
          mul_le_mul_of_nonneg_right (hΦ.trans
            (mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hc t) (by positivity))) hn0.le
        _ = Real.exp (-(c * t)) * (B * n^3) := by ring
        _ < Real.exp (-Real.log (B * (n : ℝ)^3)) * (B * n^3) :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg ht)) (by positivity)
        _ = 1 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity)]
    intro x y he
    by_contra hne
    have hw := (show 0 < 1 / B by positivity).trans_le (p.tie S x y hne he)
    have hnn (a b : V) : 0 ≤ cost G tests R S a b := by
      unfold cost
      split_ifs
      · exact one_div_nonneg.mpr tieWt_nonneg
      · exact le_rfl
    have hle : cost G tests R S x y ≤ Φ S :=
      (single_le_sum (f := cost G tests R S x) (fun b _ => hnn x b) (mem_univ y)).trans
        (single_le_sum (f := fun a => ∑ b, cost G tests R S a b)
          (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ x))
    rw [cost, ite_eq_left (And.intro hne he)] at hle
    have hlow := (one_div_le_one_div_of_le hw
      (tieWt_le_card.trans (Nat.cast_le.mpr ho : (#R : ℝ) ≤ n))).trans hle
    rw [div_le_iff₀ hn0] at hlow
    exact hφ.not_ge hlow

end ProgressHyp
end WLUpper
