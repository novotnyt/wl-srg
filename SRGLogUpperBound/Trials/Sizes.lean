import SRGLogUpperBound.Sparse.SlowTools
import SRGLogUpperBound.Trials.Survival

/-! # Controlling sizes during growth

Before the last step the sets must be small enough for survival. At the end
they need only satisfy the size bound of the pair criterion. We use a single
upper bound on the final size and divide it by the growth factor for all
earlier stages.
-/
open Finset
namespace WLUpper.Trial

noncomputable def L (K : ℝ) := 2*K^2
noncomputable def W (K : ℝ) := L K ^ 76

theorem L_ge {K : ℝ} (hk : 1 ≤ K) : 1 ≤ L K := by unfold L; nlinarith
theorem W_ge {K : ℝ} (hk : 1 ≤ K) : 1 ≤ W K := one_le_pow₀ (L_ge hk)

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n d ℓ μ e j m : ℕ} {u K R g : ℝ} {D : FDist (St V)}

namespace Growth
variable (H : Growth G n d ℓ μ e j u K R g)
include H

theorem max_run {s : ℝ} (hs : 0 ≤ s)
    (hD : D.AllSupp fun st => (#st.1 : ℝ) ≤ s) (i : ℕ) :
    (run G n d e j K R D i).AllSupp fun st => st.1.Nonempty →
      (#st.1 : ℝ) ≤ L K ^ i * (g^i*(s + R/g)) := by
  have hg := H.gpos
  have hK := H.Kpos
  have hr : 0 < R := by linarith [H.pair.R_ge]
  induction i with
  | zero =>
    intro st hst _
    rw [pow_zero, pow_zero, one_mul, one_mul]
    exact (hD st hst).trans (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    intro st hst hn
    obtain ⟨a, ha, hb⟩ := FDist.bind_supp hst
    have hu := ih a ha (alive hb hn)
    have h1 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*g)
    have h2 : R ≤ K*g*(L K^i*(g^i*(s+R/g))) := by
      calc
        R = 1*g*(1*(1*(R/g))) := by field_simp
        _ ≤ _ := by
          have hL := L_ge H.hK
          gcongr
          · exact H.hK
          · exact one_le_pow₀ hL
          · exact one_le_pow₀ (by linarith [H.hg])
          · exact le_add_of_nonneg_left hs
    refine (H.size hb hn).2.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK.le).trans ?_)
    rw [pow_succ, pow_succ g]
    exact le_of_eq (by unfold L; ring)

theorem sizes {s : ℝ} (hs : 0 ≤ s) (hD : D.AllSupp fun st => (#st.1 : ℝ) ≤ s)
    {i : ℕ} (hi : i ≤ 75) (hsz : g^i * (s + R/g) ≤ L K * (g*R + 2*R^2))
    (hsmall : 96 * (W K * (g*R + 2*R^2)) ≤ u*g)
    (hfinal : 256 * Q K * d * (W K * (g*R + 2*R^2)) ≤ n) :
    (∀ t < i, (run G n d e j K R D t).AllSupp fun st =>
      st.1.Nonempty → 96 * (#st.1 : ℝ) ≤ u) ∧
    (run G n d e j K R D i).AllSupp fun st =>
      st.1.Nonempty → 256 * Q K * d * #st.1 ≤ n := by
  have hg := H.gpos
  have hr : 0 < R := by linarith [H.pair.R_ge]
  have hL := L_ge H.hK
  have hL0 : 0 < L K := by linarith
  have bound : L K^75*(g^i*(s+R/g)) ≤ W K * (g*R+2*R^2) := by
    refine (mul_le_mul_of_nonneg_left hsz (by positivity : 0 ≤ L K^75)).trans ?_
    rw [← mul_assoc, ← pow_succ]
    exact le_rfl
  constructor
  · intro t ht st hst h
    apply le_of_mul_le_mul_right _ hg
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ bound) (by norm_num)) hsmall
    refine (mul_le_mul_of_nonneg_right (H.max_run hs hD t st hst h) hg.le).trans ?_
    rw [mul_assoc, mul_right_comm (g^t), ← pow_succ]
    exact mul_le_mul (pow_le_pow_right₀ hL (by omega))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [H.hg]) ht) (by positivity))
      (by positivity) (by positivity)
  · intro st hst h
    have hq : 1 ≤ Q K := le_max_left _ _
    exact (mul_le_mul_of_nonneg_left ((H.max_run hs hD i st hst h).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hi) (by positivity)).trans bound))
      (by positivity)).trans hfinal

/-- Fix one visible prefix, stopping as soon as the set reaches size R. -/
theorem prefix_exists (hsmall : 96*R ≤ u) {N : ℕ} (hN : R ≤ g^N) :
    ∃ st : St V, Vis G st.2 st.1 ∧ #st.2 ≤ 1 + N*(j*e) ∧
      R ≤ (#st.1 : ℝ) ∧ (#st.1 : ℝ) ≤ L K*g*R := by
  have hr := H.pair.R_ge
  have hg := H.gpos
  have hk := H.Kpos
  have hk1 := H.hK
  have aux (i : ℕ) : ∃ st : St V, Vis G st.2 st.1 ∧ #st.2 ≤ 1+i*(j*e) ∧
      min R (g^i) ≤ (#st.1 : ℝ) ∧ (#st.1 : ℝ) ≤ L K*g*R := by
    induction i with
    | zero =>
      let v := Classical.arbitrary V
      refine ⟨({v},{v}), vis_singleton (by simp), by simp, ?_, ?_⟩
      · simp [min_eq_right hr]
      · simp only [card_singleton, Nat.cast_one]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (L_ge hk1) (by linarith [H.hg])) hr
    | succ i ih =>
      obtain ⟨a,hv,hc,hl,hh⟩ := ih
      by_cases h : R ≤ (#a.1 : ℝ)
      · exact ⟨a,hv,by rw [Nat.succ_mul]; omega,(min_le_left _ _).trans h,hh⟩
      rw [min_eq_right (show g^i ≤ R by
        by_contra! h'
        rw [min_eq_left h'.le] at hl
        contradiction)] at hl
      have ha : a.1.Nonempty := card_pos.mp (by exact_mod_cast
        (show (0:ℝ) < #a.1 from lt_of_lt_of_le (by positivity) hl))
      have hp := H.survival ha (by linarith)
      obtain ⟨st,hst,hs⟩ := FDist.exists_of_prob_pos _ (lt_of_lt_of_le (by norm_num) hp)
      have hva : Vis G (∅ ∪ a.2) a.1 := by simpa
      have hca : #(a.2 \ ∅) ≤ 1+i*(j*e) := by simpa
      obtain ⟨hv',hc'⟩ := vis_step hva hca hst
      obtain ⟨hl',hh'⟩ := H.size hst hs
      refine ⟨st,by simpa using hv',by simpa [Nat.succ_mul, Nat.add_assoc] using hc',?_,?_⟩
      · rw [pow_succ']
        exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hl hg.le).trans hl')
      · have hkg : 1 ≤ K*g := one_le_mul_of_one_le_of_one_le hk1 (by linarith [H.hg])
        have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity : 0 ≤ K*g)
        have h2 := le_mul_of_one_le_left (by linarith : 0 ≤ R) hkg
        exact hh'.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk.le).trans
          (le_of_eq (by unfold L; ring)))
  simpa [min_eq_left hN] using aux N

end Growth
end WLUpper.Trial
