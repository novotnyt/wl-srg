import SRGLogUpperBound.Trials.Step

/-! # Iterating the pair estimate

A uniform singleton has bounded one-point density from the start. For a fixed
initial set we first allow twelve steps for vertex mixing. We then apply the
edge mixing estimate for sixty-one steps and take one last step for all pairs.
-/

open Finset
namespace WLUpper.Trial

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n d ℓ μ e j : ℕ} {u K R g : ℝ} (D : FDist (St V))

variable (G) in
noncomputable def run (n d e j : ℕ) (K R : ℝ) (D : FDist (St V)) :=
  FDist.chain D (fun _ => step G n d e j K R)

noncomputable def C (K : ℝ) := 10000 * K

noncomputable def F (K : ℝ) :=
  (4 : ℝ)^61 * ((3 + 4 * 8^2)^61 * 261 + 1) + C K * (4 * (3 + 4 * 8^2) + 1)^61

noncomputable def cap (K : ℝ) := max (2 * C K ^ 76) (C K + 4 * ((3 + 4 * 8^2) * F K))

namespace Growth

variable (H : Growth G n d ℓ μ e j u K R g)
include H
local notation "Dₙ" => run G n d e j K R
local notation "Dₛ" => run G n d e j K R (singD V)

theorem min_run {s : ℝ} (hD : MinSize s D) (i : ℕ) :
    MinSize (g^i * s) (Dₙ D i) := by
  induction i with
  | zero => simpa [run, FDist.chain] using hD
  | succ i ih =>
    intro st hst h
    obtain ⟨a, ha, hb⟩ := FDist.bind_supp hst
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih a ha (alive hb h)) H.gpos.le).trans (H.size hb h).1

theorem min_R (hD : MinSize R D) (i : ℕ) : MinSize R (Dₙ D i) := by
  have hr : 0 < R := by linarith [H.pair.R_ge]
  intro st hst h
  exact (le_mul_of_one_le_left hr.le (one_le_pow₀ (by linarith [H.hg] : 1 ≤ g))).trans
    (H.min_run D hD i st hst h)

theorem point_run (i : ℕ) (x : V) :
    A n (Dₙ D i) x ≤ (Pop G d)^[i] (A n D) x := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (H.point (Dₙ D i) x).trans (Pop_mono ih x)

theorem point_sing (i : ℕ) (z : V) : A n (Dₛ i) z ≤ 2 :=
  (H.point_run _ i z).trans ((Pop_iter_le_sup H.graph H.hd
    (aV_singD_le H.graph Finset.Nonempty) i z).trans (by norm_num))

theorem point_fixed (hm : (n : ℝ)*(1/u)^12 ≤ 1) (i : ℕ) (hi : 12 ≤ i) (x : V) :
    A n (Dₙ D i) x ≤ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  obtain ⟨hu, -⟩ := H.pair.facts H.hn H.hd
  have h0 : 0 < u := by linarith
  refine (H.point_run D i x).trans ((Pop_iterate_le H.graph H.hn H.hd H.pair _
    (fun z => aV_nonneg _ _ z) i x).trans ?_)
  refine (mul_le_mul_of_nonneg_left (sum_aV_le_n (n := n) D Finset.Nonempty)
    (by positivity : 0 ≤ 1/(n:ℝ) + (1/u)^i)).trans ?_
  rw [add_mul, one_div_mul_cancel hn.ne', mul_comm _ (n:ℝ)]
  have h1 := pow_le_pow_of_le_one (by positivity : 0 ≤ 1/u) ((div_le_one h0).mpr hu) hi
  linarith only [(mul_le_mul_of_nonneg_left h1 hn.le).trans hm]

omit H [DecidableEq V] [Nonempty V] in
private theorem induction_num (hg : 2 ≤ g) (hk : 1 ≤ K) (hr : 1 ≤ R) (i : ℕ) :
    6*R/g^(i+1) + 5712*K + 4/g*((3+4*8^2)*(C K^(i+1)*(1+R/g^i))) ≤
      C K^(i+1+1)*(1+R/g^(i+1)) := by
  have hg0 : 0 < g := by linarith
  have hr0 : 0 < R := by linarith
  have hpow : 1 ≤ C K^(i+1) := one_le_pow₀ (by unfold C; linarith)
  have hc : 0 ≤ C K^(i+1) := by linarith
  have ha : 1/g * (1+R/g^i) ≤ 1+R/g^(i+1) := by
    rw [mul_add, mul_one, pow_succ, one_div_mul_eq_div, div_div]
    exact add_le_add ((div_le_one hg0).mpr (by linarith)) le_rfl
  set t := 1+R/g^(i+1)
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have h1 : t ≤ C K^(i+1)*t := le_mul_of_one_le_left (by linarith) hpow
  have h2 := mul_le_mul_of_nonneg_left (ht.trans h1) (by linarith : 0 ≤ K)
  have h3 := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ C K^(i+1)*t)
  have h4 := mul_le_mul_of_nonneg_left ha hc
  rw [pow_succ (C K) (i+1)]
  have he : C K = 10000*K := rfl
  have h5 : C K^(i+1)*C K*t = 10000*K*(C K^(i+1)*t) := by
    conv => lhs; lhs; rhs; rw [he]
    ring
  rw [h5]
  have h6 : 6*R/g^(i+1) = 6*(t-1) := by unfold t; ring
  have h7 : 4/g*((3+4*8^2)*(C K^(i+1)*(1+R/g^i))) = 1036*(C K^(i+1)*(1/g*(1+R/g^i))) := by ring
  rw [h6,h7]
  linarith only [ht,h1,h2,h3,h4]

theorem sing_loop (i : ℕ) {x y : V} (hne : x ≠ y) :
    M G n d (Dₛ (i+1)) x y ≤ C K^(i+1+1)*(1+R/g^(i+1)) := by
  induction i using Nat.strong_induction_on generalizing x y with
  | h i ih =>
    have hg := H.gpos
    have hr : 0 < R := by linarith [H.pair.R_ge]
    have hK := H.Kpos
    have hs : MinSize (g^(i+1)) (Dₛ (i+1)) := by
      rw [← mul_one (g ^ _)]
      refine H.min_run _ ?_ _
      intro st hst _
      obtain ⟨z, -, rfl⟩ := FDist.map_supp hst
      simp
    have hy (z w : V) (hzw : G.Adj z w) :
        Y G n d (Dₛ i) z w ≤ C K^(i+1)*(1+R/g^i) := by
      cases i with
      | zero =>
        refine (Y_sing H.graph H.pair H.hd (G.ne_of_adj hzw)).trans ?_
        simp only [zero_add, pow_zero, pow_one, div_one, C]
        nlinarith [H.hK]
      | succ i =>
        exact (Y_le _ H.hd z w).trans (ih i (by omega) (G.ne_of_adj hzw))
    exact (H.recursion (Dₛ i) (by positivity) hs (H.point_sing i) (H.point_sing (i+1)) hne).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Kop_le_sup H.graph H.pair H.hn H.hd (by unfold C; positivity) hy hne)
        (by positivity))).trans (induction_num H.hg H.hK H.pair.R_ge i))

theorem sing_final {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 75) (hs : R ≤ g^i) {x y : V}
    (hne : x ≠ y) : M G n d (Dₛ i) x y ≤ cap K := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hc : 1 ≤ C K := by unfold C; linarith [H.hK]
  have hg := H.gpos
  refine (H.sing_loop i hne).trans (le_trans ?_ (le_max_left _ _))
  rw [mul_comm 2]
  have hr : 0 < R := by linarith [H.pair.R_ge]
  exact mul_le_mul (pow_le_pow_right₀ hc (by omega))
    (by linarith [(div_le_one (by positivity : 0 < g^(i+1))).mpr hs]) (by positivity) (by positivity)

theorem fixed_step (hm : (n : ℝ)*(1/u)^12 ≤ 1) (hs : MinSize R D)
    (i : ℕ) (hi : 12 ≤ i) {x y : V} (hne : x ≠ y) :
    M G n d (Dₙ D (i+1)) x y ≤ C K + 4 * Kop G n d (Y G n d (Dₙ D i)) x y := by
  have hr : 0 < R := by linarith [H.pair.R_ge]
  refine (H.recursion (Dₙ D i) hr (H.min_R D hs (i+1)) (H.point_fixed D hm i hi)
    (H.point_fixed D hm (i+1) (by omega)) hne).trans (add_le_add ?_ ?_)
  · rw [mul_div_cancel_right₀ _ hr.ne']
    unfold C
    linarith [H.hK]
  · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ H.gpos).mpr (by linarith [H.hg]))
      (Kop_nonneg (fun z w _ => Y_nn _ z w) x y)

theorem fixed_final (hm : (n : ℝ)*(1/u)^12 ≤ 1) (hs : MinSize R D)
    (hmix : ((6+3*8^2*R^2)/u^2)^61 * (((n:ℝ)/d)^4*(n*d)) ≤ 1)
    {x y : V} (hne : x ≠ y) : M G n d (Dₙ D 74) x y ≤ cap K := by
  let f (i : ℕ) := Y G n d (Dₙ D (12+i))
  have hf (a b : V) (hab : G.Adj a b) : f 61 a b ≤ F K := by
    have hm' : ((6+3*8^2*R^2)/u^2)^61 * eSum G (fun a b => f 0 a b ^ 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hmix
      rw [← eSum_const H.graph]
      apply eSum_mono
      intro z w _
      refine (pow_le_pow_left₀ (Y_nn (G := G) (n := n) (d := d) (Dₙ D (12+0)) z w)
        (Y_bound _ z w) 2).trans (le_of_eq ?_)
      ring
    have hK := H.Kpos
    have hb := edge_iter H.graph H.pair H.hn H.hd f (by unfold C; positivity : 0 ≤ C K)
      61 (fun z w => Y_nn _ z w)
      (fun i _ z w hzw => (Y_le _ H.hd z w).trans
        (H.fixed_step D hm hs (12+i) (by omega) (G.ne_of_adj hzw))) hm' hab
    refine hb.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) (by positivity)) le_rfl)
    exact mean (Dₙ D (12+0)) H.graph H.pair H.hn H.hd (H.min_R D hs _)
  have hk := H.Kpos
  refine (H.fixed_step D hm hs 73 (by omega) hne).trans (le_trans ?_ (le_max_right _ _))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Kop_le_sup H.graph H.pair H.hn H.hd (by unfold F C; positivity) hf hne) (by norm_num))

end Growth
end WLUpper.Trial
