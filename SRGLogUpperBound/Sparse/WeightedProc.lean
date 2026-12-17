/-
# Processes of size-weighted steps: Lemma 10.3

For a distribution `D` of states and an event `E` on the current set, the weighted expectation is
`wexp D E f = 𝔼[1_E f(U)/|U|]`, and

* `aV D E x = n 𝔼[1_E 1_{x ∈ U}/|U|]`,
* `bV D E x y = n² 𝔼[1_E 1_{x,y ∈ U}/|U|]`,
* `yV D E x y = (n/d)² 𝔼[1_E 1_{x,y ∈ N(U)}/|U|]`.

`wexp_bind_le` passes a weighted expectation through one step of a process (the events decrease
along the step), and `wStepC_exp_le` bounds one conditioned size-weighted step by `(10.3)`.
Together they give Lemma 10.3: `a_{i+1} ≤ ℓ P a_i` (`aV_step`),
`B_{i+1}(x,y) ≤ ℓ |N(x) ∩ N(y)|²/d · Y_i(x,y)` (`bV_step`), the witness bound
`Y ≤ P B P` (`yV_le_bV`) and, through Lemma 8.4, `P(PBP)P ≤ (2 + C)b‖a‖` (`yV_smooth`).
-/
import SRGLogUpperBound.Sparse.Weighted

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Weighted expectations -/

open Classical in
/-- `𝔼[1_E f(U)/|U|]`. -/
noncomputable def wexp (D : FDist (St V)) (E : Finset V → Prop) (f : Finset V → ℝ) : ℝ :=
  D.exp fun st => if E st.1 then f st.1 / #st.1 else 0

/-- `a(x) = n 𝔼[1_E 1_{x ∈ U}/|U|]`. -/
noncomputable def aV (n : ℕ) (D : FDist (St V)) (E : Finset V → Prop) (x : V) : ℝ :=
  n * wexp D E fun U => if x ∈ U then 1 else 0

/-- `B(x,y) = n² 𝔼[1_E 1_{x,y ∈ U}/|U|]`. -/
noncomputable def bV (n : ℕ) (D : FDist (St V)) (E : Finset V → Prop) (x y : V) : ℝ :=
  (n : ℝ) ^ 2 * wexp D E fun U => if x ∈ U ∧ y ∈ U then 1 else 0

variable (G) in
/-- `Y(x,y) = (n/d)² 𝔼[1_E 1_{x,y ∈ N(U)}/|U|]`. -/
noncomputable def yV (n d : ℕ) (D : FDist (St V)) (E : Finset V → Prop) (x y : V) : ℝ :=
  ((n : ℝ) / d) ^ 2 * wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0

omit [DecidableEq V] in
theorem wexp_nonneg (D : FDist (St V)) (E : Finset V → Prop) {f : Finset V → ℝ}
    (hf : ∀ U, 0 ≤ f U) : 0 ≤ wexp D E f := by
  classical
  refine D.exp_nonneg fun st _ => ?_
  split_ifs
  · exact div_nonneg (hf _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
theorem wexp_mono (D : FDist (St V)) (E : Finset V → Prop) {f g : Finset V → ℝ}
    (hfg : ∀ U, f U ≤ g U) : wexp D E f ≤ wexp D E g := by
  classical
  unfold wexp
  refine D.exp_mono fun st _ => ?_
  split_ifs
  · exact div_le_div_of_nonneg_right (hfg _) (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
theorem wexp_sum {ι : Type*} (s : Finset ι) (D : FDist (St V)) (E : Finset V → Prop)
    (f : ι → Finset V → ℝ) : wexp D E (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, wexp D E (f i) := by
  classical
  unfold wexp
  rw [← FDist.exp_sum]
  refine D.exp_congr fun st _ => ?_
  split_ifs
  · rw [sum_div]
  · simp

omit [DecidableEq V] in
theorem wexp_mul_left (c : ℝ) (D : FDist (St V)) (E : Finset V → Prop) (f : Finset V → ℝ) :
    wexp D E (fun U => c * f U) = c * wexp D E f := by
  classical
  unfold wexp
  rw [← FDist.exp_mul_left]
  refine D.exp_congr fun st _ => ?_
  split_ifs
  · ring
  · simp

open Classical in
omit [DecidableEq V] in
/-- **One step of a process.** If the kernel cannot produce `E'` from outside `E`, then the
weighted expectation after the step is bounded through the states in `E`. -/
theorem wexp_bind_le (D : FDist (St V)) (K : St V → FDist (St V)) (E E' : Finset V → Prop)
    (hmono : ∀ st, ¬ E st.1 → (K st).AllSupp fun st' => ¬ E' st'.1)
    (f : Finset V → ℝ) (hf : ∀ U, 0 ≤ f U) (Φ : Finset V → ℝ)
    (hK : ∀ st, 0 < D.w st → E st.1 → (K st).exp (fun st' => f st'.1 / #st'.1) ≤ Φ st.1) :
    wexp (D.bind K) E' f ≤ D.exp (fun st => if E st.1 then Φ st.1 else 0) := by
  classical
  unfold wexp
  rw [FDist.exp_bind]
  refine D.exp_mono fun st hst => ?_
  by_cases hE : E st.1
  · rw [ite_eq_left hE]
    refine le_trans ((K st).exp_mono fun st' _ => ?_) (hK st hst hE)
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hf _) (Nat.cast_nonneg _)
  · rw [ite_eq_right hE]
    have : (K st).exp (fun st' => if E' st'.1 then f st'.1 / #st'.1 else 0) =
        (K st).exp (fun _ => 0) :=
      (K st).exp_congr fun st' h' => by rw [ite_eq_right (hmono st hE st' h')]
    rw [this, FDist.exp_const]

/-! ### One conditioned size-weighted step -/

open Classical in
/-- A conditioned size-weighted step costs at most `1/α₀` on top of `(10.3)`. -/
theorem wStepC_exp_le {st : St V} (hs : wMass G d st.1 ≤ 1) (good : Finset V → Prop) {α₀ : ℝ}
    (hα0 : 0 < α₀) (hα : α₀ ≤ (wStep G d st).prob fun st' => good st'.1)
    (f : Finset V → ℝ) (hf : ∀ U, 0 ≤ f U) (hf0 : f ∅ = 0) :
    ((wStep G d st).cond fun st' => good st'.1).exp (fun st' => f st'.1 / #st'.1) ≤
      (∑ z : V × V, f (nbhdSet G st.1 ∩ jSet G z)) / ((d : ℝ) ^ 3 * #st.1) / α₀ := by
  rw [← wStep_tilt hs f hf0]
  exact FDist.exp_cond_le _ _ (fun st' => div_nonneg (hf _) (Nat.cast_nonneg _)) hα0 hα

theorem tilt_one (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) {U : Finset V} (hU : U.Nonempty)
    (x : V) :
    (∑ z : V × V, (if x ∈ nbhdSet G U ∩ jSet G z then (1 : ℝ) else 0)) / ((d : ℝ) ^ 3 * #U) =
      (if x ∈ nbhdSet G U then 1 else 0) / (d * #U) := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_ind_jSet h]
  split_ifs
  · field_simp
  · simp

theorem tilt_two {U : Finset V} (x y : V) :
    (∑ z : V × V,
        (if x ∈ nbhdSet G U ∩ jSet G z ∧ y ∈ nbhdSet G U ∩ jSet G z then (1 : ℝ) else 0)) /
        ((d : ℝ) ^ 3 * #U) =
      (if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 else 0) /
        ((d : ℝ) ^ 3 * #U) := by
  rw [sum_ind_jSet₂]

/-! ### Lemma 10.3 -/

/-- A vertex of `N(U)` has a witness in `U`: `[x ∈ N(U)] ≤ ∑_{z ∈ N(x)} [z ∈ U]`. -/
theorem ind_nbhdSet_le (x : V) (U : Finset V) :
    (if x ∈ nbhdSet G U then (1 : ℝ) else 0) ≤ ∑ z ∈ nbhd G x, (if z ∈ U then (1 : ℝ) else 0) := by
  split_ifs with hx
  · obtain ⟨u, hu, hux⟩ := mem_nbhdSet.1 hx
    have hu' : u ∈ nbhd G x := (mem_nbhd G).2 hux.symm
    refine le_trans (le_of_eq (ite_eq_left hu).symm) (single_le_sum
      (f := fun z => if z ∈ U then (1 : ℝ) else 0) (fun z _ => by split_ifs <;> norm_num) hu')
  · exact sum_nonneg fun z _ => by split_ifs <;> norm_num

/-- Two vertices of `N(U)` have witnesses in `U`. -/
theorem ind_nbhdSet₂_le (x y : V) (U : Finset V) :
    (if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0) ≤
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) := by
  have e : ∀ z w, (if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) =
      (if z ∈ U then (1 : ℝ) else 0) * (if w ∈ U then (1 : ℝ) else 0) := by
    intro z w; by_cases hz : z ∈ U <;> by_cases hw : w ∈ U <;> simp [hz, hw]
  simp_rw [e, ← mul_sum, ← sum_mul]
  have e' : (if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then (1 : ℝ) else 0) =
      (if x ∈ nbhdSet G U then (1 : ℝ) else 0) * (if y ∈ nbhdSet G U then (1 : ℝ) else 0) := by
    by_cases hx : x ∈ nbhdSet G U <;> by_cases hy : y ∈ nbhdSet G U <;> simp [hx, hy]
  rw [e']
  exact mul_le_mul (ind_nbhdSet_le x U) (ind_nbhdSet_le y U) (by split_ifs <;> norm_num)
    (sum_nonneg fun z _ => by split_ifs <;> norm_num)

/-- The hypotheses on a step of the process: from a state in `E` the kernel is a size-weighted
step conditioned on an event of probability at least `α₀`, and it cannot produce `E'` from
outside `E`. -/
structure WStepOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (D : FDist (St V))
    (K : St V → FDist (St V)) (E E' : Finset V → Prop) (α₀ : ℝ) : Prop where
  pos : 0 < α₀
  mono : ∀ st, ¬ E st.1 → (K st).AllSupp fun st' => ¬ E' st'.1
  ne : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty
  step : ∀ st, 0 < D.w st → E st.1 → ∃ good : Finset V → Prop,
    wMass G d st.1 ≤ 1 ∧ (open Classical in K st = (wStep G d st).cond fun st' => good st'.1) ∧
      α₀ ≤ (open Classical in (wStep G d st).prob fun st' => good st'.1)

/-- `𝔼[f(U')/|U'|] ≤ (10.3)/α₀` for a state in `E`. -/
theorem WStepOK.exp_le {D : FDist (St V)} {K : St V → FDist (St V)} {E E' : Finset V → Prop}
    {α₀ : ℝ} (hK : WStepOK G d D K E E' α₀) {st : St V} (hst : 0 < D.w st) (hE : E st.1)
    (f : Finset V → ℝ) (hf : ∀ U, 0 ≤ f U) (hf0 : f ∅ = 0) :
    (K st).exp (fun st' => f st'.1 / #st'.1) ≤
      (∑ z : V × V, f (nbhdSet G st.1 ∩ jSet G z)) / ((d : ℝ) ^ 3 * #st.1) / α₀ := by
  classical
  obtain ⟨good, hs, hKe, hα⟩ := hK.step st hst hE
  rw [hKe]
  convert wStepC_exp_le hs good hK.pos hα f hf hf0

/-- **Lemma 10.3**, `a_{i+1} ≤ (1/α₀) P a_i`. -/
theorem aV_step (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) {D : FDist (St V)}
    {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ} (hK : WStepOK G d D K E E' α₀)
    (x : V) : aV n (D.bind K) E' x ≤ (1 / α₀) * Pop G d (aV n D E) x := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := wexp_bind_le D K E E' hK.mono (fun U => if x ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
    (fun U => (if x ∈ nbhdSet G U then 1 else 0) / (d * #U) / α₀) fun st hst hE => by
      have := hK.exp_le hst hE (fun U => if x ∈ U then (1 : ℝ) else 0)
        (fun U => by split_ifs <;> norm_num) (by simp)
      rwa [tilt_one h hd (hK.ne st hst hE)] at this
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
      have := hK.pos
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
/-- **Lemma 10.3**, `B_{i+1}(x,y) ≤ (1/α₀) |N(x) ∩ N(y)|²/d · Y_i(x,y)`. -/
theorem bV_step (hn : 0 < n) (hd : 0 < d) {D : FDist (St V)}
    {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ} (hK : WStepOK G d D K E E' α₀)
    (x y : V) :
    bV n (D.bind K) E' x y ≤
      (1 / α₀) * ((#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 / d) * yV G n d D E x y := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2
  have h1 := wexp_bind_le D K E E' hK.mono (fun U => if x ∈ U ∧ y ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
    (fun U => (if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then c else 0) / ((d : ℝ) ^ 3 * #U) / α₀)
    fun st hst hE => by
      have := hK.exp_le hst hE (fun U => if x ∈ U ∧ y ∈ U then (1 : ℝ) else 0)
        (fun U => by split_ifs <;> norm_num) (by simp)
      rwa [tilt_two] at this
  have h2 : D.exp (fun st => if E st.1 then
      (if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1 then c else 0) / ((d : ℝ) ^ 3 * #st.1) / α₀
        else 0) = c / ((d : ℝ) ^ 3 * α₀) *
      wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0 := by
    rw [← wexp_mul_left]
    unfold wexp
    refine D.exp_congr fun st _ => ?_
    by_cases hE : E st.1
    · by_cases hxy : x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1
      · simp only [ite_eq_left hE, ite_eq_left hxy]; ring
      · simp only [ite_eq_left hE, ite_eq_right hxy]; ring
    · simp only [ite_eq_right hE]
  rw [h2] at h1
  unfold bV yV
  calc (n : ℝ) ^ 2 * wexp (D.bind K) E' (fun U => if x ∈ U ∧ y ∈ U then 1 else 0) ≤
        (n : ℝ) ^ 2 * (c / ((d : ℝ) ^ 3 * α₀) *
          wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / α₀ * (c / d) * (((n : ℝ) / d) ^ 2 *
          wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) := by
        field_simp

/-- The witness bound `Y ≤ P B P` (with the diagonal of `B` included). -/
theorem yV_le_bV (hd : 0 < d) (D : FDist (St V)) (E : Finset V → Prop) (x y : V) :
    yV G n d D E x y ≤ (1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, bV n D E z w := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold yV bV
  have h1 := wexp_mono D E (ind_nbhdSet₂_le (G := G) x y)
  simp only [wexp_sum] at h1
  have e : (1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (n : ℝ) ^ 2 *
      wexp D E (fun U => if z ∈ U ∧ w ∈ U then 1 else 0) =
      ((n : ℝ) / d) ^ 2 * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
        wexp D E (fun U => if z ∈ U ∧ w ∈ U then 1 else 0) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem bV_diag (D : FDist (St V)) (E : Finset V → Prop) (z : V) :
    bV n D E z z = n * aV n D E z := by
  unfold bV aV
  simp only [and_self]
  ring

theorem bV_nonneg (D : FDist (St V)) (E : Finset V → Prop) (z w : V) : 0 ≤ bV n D E z w :=
  mul_nonneg (by positivity) (wexp_nonneg D E fun U => by split_ifs <;> norm_num)

theorem aV_nonneg (D : FDist (St V)) (E : Finset V → Prop) (z : V) : 0 ≤ aV n D E z :=
  mul_nonneg (by positivity) (wexp_nonneg D E fun U => by split_ifs <;> norm_num)

theorem yV_nonneg (D : FDist (St V)) (E : Finset V → Prop) (z w : V) :
    0 ≤ yV G n d D E z w :=
  mul_nonneg (by positivity) (wexp_nonneg D E fun U => by split_ifs <;> norm_num)

/-- Entries of `B`: `B(z,w) ≤ n b a(z)` if `1 ≤ |U| ≤ b` on `E`. -/
theorem bV_le (D : FDist (St V)) (E : Finset V → Prop) {b : ℝ}
    (hb : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty ∧ (#st.1 : ℝ) ≤ b) (z w : V) :
    bV n D E z w ≤ n * b * aV n D E z := by
  classical
  unfold bV aV
  have h : wexp D E (fun U => if z ∈ U ∧ w ∈ U then 1 else 0) ≤
      b * wexp D E (fun U => if z ∈ U then 1 else 0) := by
    rw [← wexp_mul_left]
    unfold wexp
    refine D.exp_mono fun st hst => ?_
    beta_reduce
    by_cases hE : E st.1
    · rw [ite_eq_left hE, ite_eq_left hE]
      obtain ⟨hne, hbd⟩ := hb st hst hE
      have h1' : (1 : ℝ) ≤ #st.1 := by exact_mod_cast hne.card_pos
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      by_cases hz : z ∈ st.1 <;> by_cases hw : w ∈ st.1 <;> simp [hz, hw] <;> linarith
    · rw [ite_eq_right hE, ite_eq_right hE]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 * wexp D E (fun U => if z ∈ U ∧ w ∈ U then 1 else 0) ≤
        (n : ℝ) ^ 2 * (b * wexp D E (fun U => if z ∈ U then 1 else 0)) :=
        mul_le_mul_of_nonneg_left h hn
    _ = n * b * (n * wexp D E fun U => if z ∈ U then 1 else 0) := by ring

/-- Row sums of `B`: `∑_w B(z,w) ≤ n b a(z)`. -/
theorem sum_bV_le (D : FDist (St V)) (E : Finset V → Prop) {b : ℝ}
    (hb : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty ∧ (#st.1 : ℝ) ≤ b) (z : V) :
    ∑ w, bV n D E z w ≤ n * b * aV n D E z := by
  classical
  unfold bV aV
  rw [← mul_sum, ← wexp_sum]
  have h : wexp D E (fun U => ∑ w, if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) ≤
      b * wexp D E (fun U => if z ∈ U then 1 else 0) := by
    rw [← wexp_mul_left]
    unfold wexp
    refine D.exp_mono fun st hst => ?_
    beta_reduce
    by_cases hE : E st.1
    · rw [ite_eq_left hE, ite_eq_left hE]
      obtain ⟨hne, hbd⟩ := hb st hst hE
      have h1' : (1 : ℝ) ≤ #st.1 := by exact_mod_cast hne.card_pos
      by_cases hz : z ∈ st.1
      · have e : ∑ w, (if z ∈ st.1 ∧ w ∈ st.1 then (1 : ℝ) else 0) = #st.1 := by
          simp only [hz, true_and]; rw [sum_boole]; simp
        rw [e, div_self (by linarith), ite_eq_left hz, mul_one, le_div_iff₀ (by linarith)]
        linarith
      · simp [hz]
    · rw [ite_eq_right hE, ite_eq_right hE]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 * wexp D E (fun U => ∑ w, if z ∈ U ∧ w ∈ U then (1 : ℝ) else 0) ≤
        (n : ℝ) ^ 2 * (b * wexp D E (fun U => if z ∈ U then 1 else 0)) :=
        mul_le_mul_of_nonneg_left h hn
    _ = n * b * (n * wexp D E fun U => if z ∈ U then 1 else 0) := by ring

theorem bV_comm (D : FDist (St V)) (E : Finset V → Prop) (z w : V) :
    bV n D E z w = bV n D E w z := by
  unfold bV; simp only [and_comm]

/-- **Lemma 8.4** for the process: `P(P B P)P ≤ (2 + C)b A` if `1 ≤ |U| ≤ b` on `E` and
`a ≤ A`. -/
theorem yV_smooth (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (D : FDist (St V)) (E : Finset V → Prop) {b A : ℝ}
    (hb : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty ∧ (#st.1 : ℝ) ≤ b) (hb0 : 0 ≤ b)
    (hA : ∀ z, aV n D E z ≤ A) (x y : V) :
    (1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w ≤
      (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w ≤
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
        (1 / (d : ℝ) ^ 2) * ∑ z' ∈ nbhd G z, ∑ w' ∈ nbhd G w, bV n D E z' w' :=
    sum_le_sum fun z _ => sum_le_sum fun w _ => yV_le_bV hd D E z w
  simp_rw [← mul_sum] at h1
  rw [sum_nbhd4 hd] at h1
  have hcore := smooth_core h hP hn hd (bV n D E) (bV_nonneg D E) (W := b * A) (E := b * A)
    (fun z => (sum_bV_le D E hb z).trans (by
      have := hA z; have := aV_nonneg (n := n) D E z
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA z) hb0)
        hnR.le))
    (fun w => by
      rw [show ∑ z, bV n D E z w = ∑ z, bV n D E w z from sum_congr rfl fun z _ => bV_comm D E z w]
      refine (sum_bV_le D E hb w).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA w) hb0)
        hnR.le)
    (fun z w => (bV_le D E hb z w).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA z) hb0)
        hnR.le)) x y
  have hd4 : (1 / (d : ℝ) ^ 2) * ((1 / (d : ℝ) ^ 2) * ((d : ℝ) ^ 4 *
      ∑ z', ∑ w', Q2 G d x z' * bV n D E z' w' * Q2 G d y w')) =
      ∑ z', ∑ w', Q2 G d x z' * bV n D E z' w' * Q2 G d y w' := by
    field_simp
  calc (1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w ≤
        (1 / (d : ℝ) ^ 2) * ((1 / (d : ℝ) ^ 2) * ((d : ℝ) ^ 4 *
          ∑ z', ∑ w', Q2 G d x z' * bV n D E z' w' * Q2 G d y w')) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ z', ∑ w', Q2 G d x z' * bV n D E z' w' * Q2 G d y w' := hd4
    _ ≤ 2 * (b * A) + (3 + 12 * C₀ + 4 * C₀ ^ 2) * (b * A) := hcore
    _ = (2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A) := by ring

/-- `|N(z) ∩ N(w)|² ≤ κ² + 4R²κ²[z ~ w]` for `z ≠ w`. -/
theorem codeg_sq_le' (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) {z w : V}
    (hzw : z ≠ w) :
    (#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 ≤
      ((d : ℝ) ^ 2 / n) ^ 2 + 4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 2 * (if G.Adj z w then 1 else 0) := by
  have hκ0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 / n := by positivity
  by_cases hadj : G.Adj z w
  · rw [card_inter_of_adj h hadj, ite_eq_left hadj]
    have h1 := hP.lam_le
    have h2 : (ℓ : ℝ) ^ 2 ≤ (2 * R * ((d : ℝ) ^ 2 / n)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    nlinarith [sq_nonneg ((d : ℝ) ^ 2 / n)]
  · rw [card_inter_of_not_adj h hzw hadj, ite_eq_right hadj]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hP.mu_hi 2
    linarith

/-- **Lemma 10.3**, the recursion for `Y`:
`Y_{i+1}(x,y) ≤ (1 + 2R)‖a_{i+1}‖ + (γ/α₀)(2 + C)b‖a_i‖ + (4R²κ³/(α₀d²))(3 + 4C₀²)‖Y_i‖`,
with `γ = κ²/d`. -/
theorem yV_step (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {D : FDist (St V)} {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : WStepOK G d D K E E' α₀) {A A' b ŷ : ℝ}
    (hb : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty ∧ (#st.1 : ℝ) ≤ b) (hb0 : 0 ≤ b)
    (hA : ∀ z, aV n D E z ≤ A) (hA' : ∀ z, aV n (D.bind K) E' z ≤ A') (hŷ : 0 ≤ ŷ)
    (hy : ∀ z w, z ≠ w → yV G n d D E z w ≤ ŷ) {x y : V} (hxy : x ≠ y) :
    yV G n d (D.bind K) E' x y ≤ (1 + 2 * R) * A' +
      (1 / α₀) * (((d : ℝ) ^ 2 / n) ^ 2 / d) * ((2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A)) +
      (1 / α₀) * (4 * R ^ 2 * ((d : ℝ) ^ 2 / n) ^ 3 / (d : ℝ) ^ 2) * (3 + 4 * C₀ ^ 2) * ŷ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := hK.pos
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hR1 := hP.R_ge
  have hA'0 : 0 ≤ A' := (aV_nonneg (n := n) (D.bind K) E' x).trans (hA' x)
  -- the termwise bound
  have hterm : ∀ z w, bV n (D.bind K) E' z w ≤ (if z = w then n * A' else 0) +
      (1 / α₀) * (κ ^ 2 / d) * yV G n d D E z w +
      (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * (if G.Adj z w then ŷ else 0) := by
    intro z w
    have hy0 := yV_nonneg (G := G) (n := n) (d := d) D E z w
    have hc0 : 0 ≤ (1 / α₀) * (κ ^ 2 / d) := by positivity
    by_cases hzw : z = w
    · subst hzw
      rw [ite_eq_left rfl, bV_diag, ite_eq_right (G.irrefl)]
      have := mul_le_mul_of_nonneg_left (hA' z) hnR.le
      have : 0 ≤ (1 / α₀) * (κ ^ 2 / d) * yV G n d D E z z := mul_nonneg hc0 hy0
      linarith
    · rw [ite_eq_right hzw]
      refine (bV_step hn hd hK z w).trans ?_
      have hcs := codeg_sq_le' h hP hzw
      rw [← hκ] at hcs
      have h1 : (1 / α₀) * ((#(nbhd G z ∩ nbhd G w) : ℝ) ^ 2 / d) * yV G n d D E z w ≤
          (1 / α₀) * ((κ ^ 2 + 4 * R ^ 2 * κ ^ 2 * (if G.Adj z w then 1 else 0)) / d) *
            yV G n d D E z w := by
        gcongr
      refine h1.trans ?_
      have e : (1 / α₀) * ((κ ^ 2 + 4 * R ^ 2 * κ ^ 2 * (if G.Adj z w then 1 else 0)) / d) *
          yV G n d D E z w = (1 / α₀) * (κ ^ 2 / d) * yV G n d D E z w +
          (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) *
            ((if G.Adj z w then (1 : ℝ) else 0) * yV G n d D E z w) := by ring
      rw [e, zero_add]
      have hc1 : 0 ≤ (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) := by positivity
      have hyy : (if G.Adj z w then (1 : ℝ) else 0) * yV G n d D E z w ≤
          (if G.Adj z w then ŷ else 0) := by
        split_ifs
        · rw [one_mul]; exact hy z w hzw
        · simp
      nlinarith [mul_le_mul_of_nonneg_left hyy hc1]
  -- sum the termwise bound
  have hsum := sum_le_sum fun z (_ : z ∈ nbhd G x) => sum_le_sum fun w (_ : w ∈ nbhd G y) =>
    hterm z w
  simp only [sum_add_distrib] at hsum
  have hdiag : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then (n : ℝ) * A' else 0) =
      #(nbhd G x ∩ nbhd G y) * (n * A') := by
    rw [sum_congr rfl fun z _ => sum_ite_eq (nbhd G y) z (fun _ => (n : ℝ) * A')]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  have hsm := yV_smooth h hP hn hd D E hb hb0 hA x y
  have hedge : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
      (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * (if G.Adj z w then ŷ else 0) =
      (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ * eST G (nbhd G x) (nbhd G y) := by
    rw [eST_eq_sum₂]
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hfac : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (1 / α₀) * (κ ^ 2 / d) * yV G n d D E z w =
      (1 / α₀) * (κ ^ 2 / d) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by rw [mul_sum]
  rw [hdiag, hedge, hfac] at hsum
  have hthree := threewalk h hP hn hd hxy
  rw [← hκ] at hthree
  have : Nonempty V := ⟨x⟩
  have hcod := codeg_le h hP hxy
  rw [← hκ] at hcod
  have hwit := yV_le_bV (G := G) (n := n) hd (D.bind K) E' x y
  -- assemble
  have hcodR : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ κ * (1 + 2 * R) := by
    refine hcod.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    have : (if G.Adj x y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have : 2 * R * (if G.Adj x y then (1 : ℝ) else 0) ≤ 2 * R * 1 :=
      mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  have hκn : κ * n = (d : ℝ) ^ 2 := by rw [hκ]; field_simp
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  -- the three parts
  have p1 : (1 / (d : ℝ) ^ 2) * (#(nbhd G x ∩ nbhd G y) * (n * A')) ≤ (1 + 2 * R) * A' := by
    have : (#(nbhd G x ∩ nbhd G y) : ℝ) * (n * A') ≤ κ * (1 + 2 * R) * (n * A') :=
      mul_le_mul_of_nonneg_right hcodR (by positivity)
    calc (1 / (d : ℝ) ^ 2) * (#(nbhd G x ∩ nbhd G y) * (n * A')) ≤
          (1 / (d : ℝ) ^ 2) * (κ * (1 + 2 * R) * (n * A')) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 + 2 * R) * A' * ((κ * n) / (d : ℝ) ^ 2) := by ring
      _ = (1 + 2 * R) * A' := by rw [hκn, div_self hd2.ne', mul_one]
  have p2 : (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) *
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) ≤
      (1 / α₀) * (κ ^ 2 / d) * ((2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A)) := by
    have hc : 0 ≤ (1 / α₀) * (κ ^ 2 / d) := by positivity
    calc (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) *
          ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) =
          (1 / α₀) * (κ ^ 2 / d) *
            ((1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm hc
  have p3 : (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ *
      eST G (nbhd G x) (nbhd G y)) ≤
      (1 / α₀) * (4 * R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (3 + 4 * C₀ ^ 2) * ŷ := by
    have hc : 0 ≤ (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ) := by positivity
    calc (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ *
          eST G (nbhd G x) (nbhd G y)) =
          (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ) *
            eST G (nbhd G x) (nbhd G y) := by ring
      _ ≤ (1 / (d : ℝ) ^ 2) * ((1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ) *
            ((3 + 4 * C₀ ^ 2) * d * κ) := mul_le_mul_of_nonneg_left hthree hc
      _ = (1 / α₀) * (4 * R ^ 2 * κ ^ 3 / (d : ℝ) ^ 2) * (3 + 4 * C₀ ^ 2) * ŷ := by
          field_simp
  have hb' : yV G n d (D.bind K) E' x y ≤ (1 / (d : ℝ) ^ 2) *
      (#(nbhd G x ∩ nbhd G y) * (n * A') + (1 / α₀) * (κ ^ 2 / d) *
        ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w +
        (1 / α₀) * (κ ^ 2 / d) * (4 * R ^ 2) * ŷ * eST G (nbhd G x) (nbhd G y)) :=
    hwit.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [mul_add, mul_add] at hb'
  linarith

end WLUpper
