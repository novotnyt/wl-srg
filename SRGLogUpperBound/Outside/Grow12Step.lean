/- The edge operator and the point estimate for one size-weighted step. -/
import SRGLogUpperBound.Outside.Grow12J

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- **The edge operator** `(𝒦f)(x,y) = (n/d³) ∑_{z ∈ N(x), w ∈ N(y), z ~ w} f(z,w)`. -/
noncomputable def Kop (n d : ℕ) (f : V → V → ℝ) (x y : V) : ℝ :=
  (n : ℝ) / (d : ℝ) ^ 3 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, if G.Adj z w then f z w else 0

theorem Kop_mono {f g : V → V → ℝ} (hfg : ∀ z w, G.Adj z w → f z w ≤ g z w) (x y : V) :
    Kop G n d f x y ≤ Kop G n d g x y := by
  unfold Kop
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun w _ => ?_)
    (by positivity)
  split_ifs with h
  · exact hfg z w h
  · exact le_rfl

theorem Kop_nonneg {f : V → V → ℝ} (hf : ∀ z w, G.Adj z w → 0 ≤ f z w) (x y : V) :
    0 ≤ Kop G n d f x y := by
  have := Kop_mono (n := n) (d := d) (f := fun _ _ => (0 : ℝ)) (g := f) hf x y
  refine le_trans (le_of_eq ?_) this
  simp [Kop]

theorem Kop_const (c : ℝ) (x y : V) :
    Kop G n d (fun _ _ => c) x y = c * ((n : ℝ) / (d : ℝ) ^ 3 * eST G (nbhd G x) (nbhd G y)) := by
  unfold Kop
  rw [eST_eq_sum₂]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem Kop_add (f g : V → V → ℝ) (x y : V) :
    Kop G n d (fun z w => f z w + g z w) x y = Kop G n d f x y + Kop G n d g x y := by
  unfold Kop
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem Kop_smul (c : ℝ) (f : V → V → ℝ) (x y : V) :
    Kop G n d (fun z w => c * f z w) x y = c * Kop G n d f x y := by
  unfold Kop
  rw [mul_sum, mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

/-- `𝒦` depends only on the values on edges. -/
theorem Kop_congr {f g : V → V → ℝ} (hfg : ∀ z w, G.Adj z w → f z w = g z w) (x y : V) :
    Kop G n d f x y = Kop G n d g x y :=
  le_antisymm (Kop_mono (fun z w h => (hfg z w h).le) x y)
    (Kop_mono (fun z w h => (hfg z w h).ge) x y)

/-- `𝒦` of a function bounded by `c` on edges is at most `(3 + 4C₀²) c` at distinct vertices. -/
theorem Kop_le_sup (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {f : V → V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ z w, G.Adj z w → f z w ≤ c)
    {x y : V} (hxy : x ≠ y) : Kop G n d f x y ≤ (3 + 4 * C₀ ^ 2) * c := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine (Kop_mono (g := fun _ _ => c) hf x y).trans ?_
  rw [Kop_const]
  have h3 := threewalk h hP hn hd hxy
  have e : (n : ℝ) / (d : ℝ) ^ 3 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n)) = 3 + 4 * C₀ ^ 2 := by
    field_simp
  have : (n : ℝ) / (d : ℝ) ^ 3 * eST G (nbhd G x) (nbhd G y) ≤ 3 + 4 * C₀ ^ 2 := by
    rw [← e]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

section Gen

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A step of a process that, from a state in `E`, satisfies `(10.3)` up to the factor `1/α₀`
for all `f ≥ 0` with `f(∅) = 0`, and cannot produce `E'` from outside `E`. -/
structure GStepLE (G : SimpleGraph V) [DecidableRel G.Adj] (Z : FDist Ω) (J : Ω → Finset V)
    (γ : ℝ) (D : FDist (St V)) (K : St V → FDist (St V)) (E E' : Finset V → Prop) (α₀ : ℝ) :
    Prop where
  pos : 0 < α₀
  mono : ∀ st, ¬ E st.1 → (K st).AllSupp fun st' => ¬ E' st'.1
  ne : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty
  exp_le : ∀ st, 0 < D.w st → E st.1 → ∀ f : Finset V → ℝ, (∀ U, 0 ≤ f U) → f ∅ = 0 →
    (K st).exp (fun st' => f st'.1 / #st'.1) ≤
      Z.exp (fun ω => f (nbhdSet G st.1 ∩ J ω)) / (γ * #st.1) / α₀

/-- **Lemma 10.3**, `a' ≤ (1/α₀) P a`, for steps with `Pr(x ∈ J) = γ/d`. -/
theorem aV_le (hd : 0 < d) {Z : FDist Ω} {J : Ω → Finset V} {γ : ℝ} (hγ : 0 < γ)
    (hp : ∀ x, Z.prob (fun ω => x ∈ J ω) = γ / d) {D : FDist (St V)}
    {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : GStepLE G Z J γ D K E E' α₀) (x : V) :
    aV n (D.bind K) E' x ≤ (1 / α₀) * Pop G d (aV n D E) x := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hα := hK.pos
  have h1 := wexp_bind_le D K E E' hK.mono (fun U => if x ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
    (fun U => (if x ∈ nbhdSet G U then 1 else 0) / (d * #U) / α₀) fun st hst hE => by
      have := hK.exp_le st hst hE (fun U => if x ∈ U then (1 : ℝ) else 0)
        (fun U => by split_ifs <;> norm_num) (by simp)
      refine this.trans (le_of_eq ?_)
      have hU0 : (0 : ℝ) < #st.1 := by exact_mod_cast (hK.ne st hst hE).card_pos
      have e : Z.exp (fun ω => if x ∈ nbhdSet G st.1 ∩ J ω then (1 : ℝ) else 0) =
          (if x ∈ nbhdSet G st.1 then 1 else 0) * (γ / d) := by
        rw [← hp x, FDist.prob_eq_exp, ← FDist.exp_mul_left]
        refine Z.exp_congr fun ω _ => ?_
        by_cases hx : x ∈ nbhdSet G st.1 <;> by_cases hj : x ∈ J ω <;> simp [hx, hj]
      rw [e]
      split_ifs <;> field_simp
  have h2 : D.exp (fun st => if E st.1 then
      (if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) / (d * #st.1) / α₀ else 0) ≤
      (1 / α₀) * (1 / d) * ∑ z ∈ nbhd G x, wexp D E fun U => if z ∈ U then 1 else 0 := by
    rw [← wexp_sum, ← wexp_mul_left]
    unfold wexp
    refine D.exp_mono fun st _ => ?_
    by_cases hE : E st.1
    · rw [ite_eq_left hE, ite_eq_left hE]
      have e : (if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) / (d * #st.1) / α₀ =
          1 / α₀ * (1 / d) * (if x ∈ nbhdSet G st.1 then (1 : ℝ) else 0) / #st.1 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ind_nbhdSet_le x st.1) (by positivity)) (Nat.cast_nonneg _)
    · rw [ite_eq_right hE, ite_eq_right hE]
  have h3 := h1.trans h2
  unfold aV Pop
  have e : ∑ y ∈ nbhd G x, (n : ℝ) * (wexp D E fun U => if y ∈ U then 1 else 0) / d =
      (n : ℝ) * (1 / d) * ∑ y ∈ nbhd G x, (wexp D E fun U => if y ∈ U then 1 else 0) := by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (n : ℝ) * wexp (D.bind K) E' (fun U => if x ∈ U then 1 else 0) ≤
        n * ((1 / α₀) * (1 / d) * ∑ z ∈ nbhd G x, wexp D E fun U => if z ∈ U then 1 else 0) :=
        mul_le_mul_of_nonneg_left h3 hn
    _ = 1 / α₀ * ((n : ℝ) * (1 / d) *
        ∑ y ∈ nbhd G x, wexp D E fun U => if y ∈ U then 1 else 0) := by ring

end Gen

end WLUpper
