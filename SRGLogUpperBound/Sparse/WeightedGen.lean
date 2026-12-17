/-
# Size-weighted steps for a general random set `J` (Definition 10.2)

For a random set `J = J(ω)`, `ω ∼ Z`, with `Pr(x ∈ J) = p` for all `x`, and `γ = dp`, the
size-weighted step from `U` gives the outcome `N(U) ∩ J(ω)` the weight
`Z(ω) |N(U) ∩ J(ω)|/(γ|U|)` and the empty set the remaining mass (`wGen`). The defining vertices
`vs ω` are added.

* `wGen_tilt` — `(10.3)`: `𝔼[f(U')/|U'|] = 𝔼_Z f(N(U) ∩ J)/(γ|U|)` for `f(∅) = 0`;
* `GStepOK` — a process step that is such a step conditioned on an event of probability `≥ α₀`;
* `aV_gstep`, `bV_gstep`, `yV_gstep` — Lemma 10.3 for such steps: `a' ≤ (1/α₀) P a`,
  `B'(x,y) ≤ (1/α₀)(d²/γ) Pr(x, y ∈ J) Y(x,y)`, and the recursion for `Y`.

`J = jJ zs` for `zs ∼ jZ V j` (defining vertices `jVs zs`) is the case of `j` independent copies
of `N(z₁) ∩ N(z₂)` used in Section 10.3:
`Pr(x ∈ J) = 1 - (1 - (d/n)²)ʲ` (`jDist_incl`) and
`Pr(x, y ∈ J) ≤ j(|N(x) ∩ N(y)|/n)² + j²(d/n)⁴` (`jDist_incl2_le`).
-/
import SRGLogUpperBound.Sparse.Keep

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

section Gen

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

variable (G) in
/-- The total weight of the nonempty outcomes. -/
noncomputable def wMassG (Z : FDist Ω) (J : Ω → Finset V) (γ : ℝ) (U : Finset V) : ℝ :=
  ∑ ω, Z.w ω * ((#(nbhdSet G U ∩ J ω) : ℝ) / (γ * #U))

variable (G) in
/-- The raw size-weighted step on the level of `ω`. -/
noncomputable def wRawG (Z : FDist Ω) (J : Ω → Finset V) (γ : ℝ) (U : Finset V) :
    FDist (Option Ω) :=
  if hs : wMassG G Z J γ U ≤ 1 ∧ 0 ≤ γ then
    { w := fun o => o.elim (1 - wMassG G Z J γ U)
        fun ω => Z.w ω * ((#(nbhdSet G U ∩ J ω) : ℝ) / (γ * #U))
      nonneg := fun o => by
        cases o with
        | none => simp only [Option.elim]; linarith [hs.1]
        | some ω =>
          simp only [Option.elim]
          have := hs.2
          exact mul_nonneg (Z.nonneg ω) (by positivity)
      sum_one := by
        rw [Fintype.sum_option]
        simp only [Option.elim, wMassG]
        ring }
  else FDist.pure none

variable (G) in
/-- **Definition 10.2** for a general random set `J`. -/
noncomputable def wGen (Z : FDist Ω) (J : Ω → Finset V) (vs : Ω → Finset V) (γ : ℝ)
    (st : St V) : FDist (St V) :=
  (wRawG G Z J γ st.1).map fun o => o.elim (∅, st.2) fun ω => (nbhdSet G st.1 ∩ J ω, st.2 ∪ vs ω)

theorem wRawG_exp {Z : FDist Ω} {J : Ω → Finset V} {γ : ℝ} {U : Finset V}
    (hs : wMassG G Z J γ U ≤ 1 ∧ 0 ≤ γ) (f : Option Ω → ℝ) :
    (wRawG G Z J γ U).exp f = (1 - wMassG G Z J γ U) * f none +
      ∑ ω, Z.w ω * ((#(nbhdSet G U ∩ J ω) : ℝ) / (γ * #U)) * f (some ω) := by
  rw [FDist.exp, Fintype.sum_option]
  simp [wRawG, hs]

/-- **`(10.3)`**: `𝔼[f(U')/|U'|] = 𝔼_Z f(N(U) ∩ J)/(γ|U|)` for `f(∅) = 0`. -/
theorem wGen_tilt {Z : FDist Ω} {J : Ω → Finset V} {vs : Ω → Finset V} {γ : ℝ} {st : St V}
    (hs : wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) (f : Finset V → ℝ) (hf : f ∅ = 0) :
    (wGen G Z J vs γ st).exp (fun st' => f st'.1 / #st'.1) =
      Z.exp (fun ω => f (nbhdSet G st.1 ∩ J ω)) / (γ * #st.1) := by
  rw [wGen, FDist.exp_map, wRawG_exp hs, FDist.exp, sum_div]
  simp only [Option.elim, hf, zero_div, mul_zero, zero_add]
  refine sum_congr rfl fun ω _ => ?_
  set Y := nbhdSet G st.1 ∩ J ω
  rcases Nat.eq_zero_or_pos #Y with h0 | h0
  · rw [card_eq_zero.1 h0, hf]; simp
  · have : (0 : ℝ) < #Y := by exact_mod_cast h0
    field_simp

omit [DecidableEq Ω] in
/-- The mass of the nonempty outcomes is `|N(U)|/(d|U|)` if `Pr(x ∈ J) = γ/d` for all `x`. -/
theorem wMassG_eq {Z : FDist Ω} {J : Ω → Finset V} {γ : ℝ} (hd : 0 < d) (hγ : 0 < γ)
    (hp : ∀ x, Z.prob (fun ω => x ∈ J ω) = γ / d) (U : Finset V) (hU : U.Nonempty) :
    wMassG G Z J γ U = (#(nbhdSet G U) : ℝ) / (d * #U) := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ ω, Z.w ω * ((#(nbhdSet G U ∩ J ω) : ℝ) / (γ * #U)) =
      Z.exp (fun ω => (#(nbhdSet G U ∩ J ω) : ℝ)) / (γ * #U) := by
    rw [FDist.exp, sum_div]; exact sum_congr rfl fun ω _ => by ring
  rw [wMassG, h1, exp_card_inter Z J]
  simp_rw [hp]
  rw [sum_const, nsmul_eq_mul]
  field_simp

/-! ### Probabilities of the general step -/

theorem wGen_prob_ne {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} {st : St V}
    (hs : wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) :
    (wGen G Z J vs γ st).prob (fun st' => st'.1.Nonempty) = wMassG G Z J γ st.1 := by
  have h1 := wGen_tilt (vs := vs) hs (fun S => (#S : ℝ)) (by simp)
  have e : (wGen G Z J vs γ st).exp (fun st' => (#st'.1 : ℝ) / #st'.1) =
      (wGen G Z J vs γ st).prob (fun st' => st'.1.Nonempty) := by
    rw [FDist.prob_eq_exp]
    refine FDist.exp_congr _ fun st' _ => ?_
    by_cases hne : st'.1.Nonempty
    · rw [ite_eq_left hne]; exact div_self (by exact_mod_cast hne.card_pos.ne')
    · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.1 hne]; simp
  rw [← e, h1, wMassG, FDist.exp, sum_div]
  exact sum_congr rfl fun ω _ => by ring

theorem wGen_prob_small {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} {st : St V}
    (hs : wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) :
    (wGen G Z J vs γ st).prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < t) ≤
      t / (γ * #st.1) := by
  set f : Finset V → ℝ := fun S => if S.Nonempty ∧ (#S : ℝ) < t then (#S : ℝ) else 0
  have h1 := wGen_tilt (vs := vs) hs f (by simp [f])
  have e : (wGen G Z J vs γ st).exp (fun st' => f st'.1 / #st'.1) =
      (wGen G Z J vs γ st).prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < t) := by
    rw [FDist.prob_eq_exp]
    refine FDist.exp_congr _ fun st' _ => ?_
    simp only [f]
    split_ifs with hne
    · exact div_self (by exact_mod_cast hne.1.card_pos.ne')
    · simp
  rw [← e, h1]
  refine div_le_div_of_nonneg_right (Z.exp_le_const fun ω _ => ?_) (by
    have := hs.2; positivity)
  simp only [f]; split_ifs with h' <;> [exact h'.2.le; exact ht]

/-- The mean of the size: `𝔼|U'| = 𝔼_Z |N(U) ∩ J|²/(γ|U|)`. -/
theorem wGen_exp_card {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} {st : St V}
    (hs : wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) :
    (wGen G Z J vs γ st).exp (fun st' => (#st'.1 : ℝ)) =
      Z.exp (fun ω => (#(nbhdSet G st.1 ∩ J ω) : ℝ) ^ 2) / (γ * #st.1) := by
  rw [← wGen_tilt (vs := vs) hs (fun S => (#S : ℝ) ^ 2) (by simp)]
  refine FDist.exp_congr _ fun st' _ => ?_
  rcases Nat.eq_zero_or_pos #st'.1 with h0 | h0
  · rw [h0]; simp
  · have : (0 : ℝ) < #st'.1 := by exact_mod_cast h0
    field_simp

/-- The edges: `𝔼[e(U',U')/|U'|] = 𝔼_Z e(N(U) ∩ J)/(γ|U|)`. -/
theorem wGen_exp_edges {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} {st : St V}
    (hs : wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) :
    (wGen G Z J vs γ st).exp (fun st' => (eST G st'.1 st'.1 : ℝ) / #st'.1) =
      Z.exp (fun ω => (eST G (nbhdSet G st.1 ∩ J ω) (nbhdSet G st.1 ∩ J ω) : ℝ)) /
        (γ * #st.1) :=
  wGen_tilt (vs := vs) hs (fun S => (eST G S S : ℝ)) (by simp [eST])

/-! ### Lemma 10.3 for general steps -/

/-- A step of a process that, from a state in `E`, is a size-weighted step for `J`, conditioned
on an event of probability at least `α₀`, and cannot produce `E'` from outside `E`. -/
structure GStepOK (G : SimpleGraph V) [DecidableRel G.Adj] (Z : FDist Ω) (J vs : Ω → Finset V)
    (γ : ℝ) (D : FDist (St V)) (K : St V → FDist (St V)) (E E' : Finset V → Prop) (α₀ : ℝ) :
    Prop where
  pos : 0 < α₀
  mono : ∀ st, ¬ E st.1 → (K st).AllSupp fun st' => ¬ E' st'.1
  ne : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty
  step : ∀ st, 0 < D.w st → E st.1 → ∃ good : Finset V → Prop,
    (wMassG G Z J γ st.1 ≤ 1 ∧ 0 ≤ γ) ∧
      (open Classical in K st = (wGen G Z J vs γ st).cond fun st' => good st'.1) ∧
      α₀ ≤ (open Classical in (wGen G Z J vs γ st).prob fun st' => good st'.1)

theorem GStepOK.exp_le {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} {D : FDist (St V)}
    {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : GStepOK G Z J vs γ D K E E' α₀) {st : St V} (hst : 0 < D.w st) (hE : E st.1)
    (f : Finset V → ℝ) (hf : ∀ U, 0 ≤ f U) (hf0 : f ∅ = 0) :
    (K st).exp (fun st' => f st'.1 / #st'.1) ≤
      Z.exp (fun ω => f (nbhdSet G st.1 ∩ J ω)) / (γ * #st.1) / α₀ := by
  classical
  obtain ⟨good, hs, hKe, hα⟩ := hK.step st hst hE
  rw [hKe, ← wGen_tilt (vs := vs) hs f hf0]
  exact FDist.exp_cond_le _ _ (fun st' => div_nonneg (hf st'.1) (Nat.cast_nonneg _)) hK.pos hα

/-- **Lemma 10.3**, `a' ≤ (1/α₀) P a`, for steps with `Pr(x ∈ J) = γ/d`. -/
theorem aV_gstep (hd : 0 < d) {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} (hγ : 0 < γ)
    (hp : ∀ x, Z.prob (fun ω => x ∈ J ω) = γ / d) {D : FDist (St V)}
    {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : GStepOK G Z J vs γ D K E E' α₀) (x : V) :
    aV n (D.bind K) E' x ≤ (1 / α₀) * Pop G d (aV n D E) x := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hα := hK.pos
  have h1 := wexp_bind_le D K E E' hK.mono (fun U => if x ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
    (fun U => (if x ∈ nbhdSet G U then 1 else 0) / (d * #U) / α₀) fun st hst hE => by
      have := hK.exp_le hst hE (fun U => if x ∈ U then (1 : ℝ) else 0)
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

/-- **Lemma 10.3**, `B'(x,y) ≤ (1/α₀)(d²/γ) Pr(x, y ∈ J) Y(x,y)`. -/
theorem bV_gstep (hn : 0 < n) (hd : 0 < d) {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ}
    (hγ : 0 < γ) {D : FDist (St V)} {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : GStepOK G Z J vs γ D K E E' α₀) (x y : V) :
    bV n (D.bind K) E' x y ≤
      (1 / α₀) * ((d : ℝ) ^ 2 / γ * Z.prob (fun ω => x ∈ J ω ∧ y ∈ J ω)) *
        yV G n d D E x y := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := hK.pos
  obtain ⟨q, hq⟩ : ∃ q, q = Z.prob (fun ω => x ∈ J ω ∧ y ∈ J ω) := ⟨_, rfl⟩
  rw [← hq]
  have h1 := wexp_bind_le D K E E' hK.mono (fun U => if x ∈ U ∧ y ∈ U then (1 : ℝ) else 0)
    (fun U => by split_ifs <;> norm_num)
    (fun U => (if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then q else 0) / (γ * #U) / α₀)
    fun st hst hE => by
      have := hK.exp_le hst hE (fun U => if x ∈ U ∧ y ∈ U then (1 : ℝ) else 0)
        (fun U => by split_ifs <;> norm_num) (by simp)
      refine this.trans (le_of_eq ?_)
      congr 2
      rw [hq, FDist.prob_eq_exp]
      by_cases hxy : x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1
      · rw [ite_eq_left hxy]
        refine Z.exp_congr fun ω _ => ?_
        simp only [mem_inter, hxy.1, hxy.2, true_and]
      · rw [ite_eq_right hxy]
        refine (Z.exp_congr fun ω _ => ?_).trans (Z.exp_const 0)
        rw [ite_eq_right]
        intro h'
        exact hxy ⟨(mem_inter.1 h'.1).1, (mem_inter.1 h'.2).1⟩
  have h2 : D.exp (fun st => if E st.1 then
      (if x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1 then q else 0) / (γ * #st.1) / α₀
        else 0) = q / (γ * α₀) *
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
  have hq0 : 0 ≤ q := hq ▸ Z.prob_nonneg _
  calc (n : ℝ) ^ 2 * wexp (D.bind K) E' (fun U => if x ∈ U ∧ y ∈ U then 1 else 0) ≤
        (n : ℝ) ^ 2 * (q / (γ * α₀) *
          wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / α₀ * ((d : ℝ) ^ 2 / γ * q) * (((n : ℝ) / d) ^ 2 *
          wexp D E fun U => if x ∈ nbhdSet G U ∧ y ∈ nbhdSet G U then 1 else 0) := by
        field_simp

/-- **Lemma 10.3**, the recursion for `Y`, for general steps with
`(d²/γ) Pr(z, w ∈ J) ≤ c₁ + c₂[z ~ w]` for `z ≠ w`. -/
theorem yV_gstep (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {Z : FDist Ω} {J vs : Ω → Finset V} {γ : ℝ} (hγ : 0 < γ)
    {D : FDist (St V)} {K : St V → FDist (St V)} {E E' : Finset V → Prop} {α₀ : ℝ}
    (hK : GStepOK G Z J vs γ D K E E' α₀) {A A' b ŷ c₁ c₂ : ℝ}
    (hb : ∀ st, 0 < D.w st → E st.1 → st.1.Nonempty ∧ (#st.1 : ℝ) ≤ b) (hb0 : 0 ≤ b)
    (hA : ∀ z, aV n D E z ≤ A) (hA' : ∀ z, aV n (D.bind K) E' z ≤ A') (hŷ : 0 ≤ ŷ)
    (hy : ∀ z w, z ≠ w → yV G n d D E z w ≤ ŷ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hq : ∀ z w, z ≠ w → (d : ℝ) ^ 2 / γ * Z.prob (fun ω => z ∈ J ω ∧ w ∈ J ω) ≤
      c₁ + c₂ * (if G.Adj z w then 1 else 0)) {x y : V} (hxy : x ≠ y) :
    yV G n d (D.bind K) E' x y ≤ (1 + 2 * R) * A' +
      (1 / α₀) * c₁ * ((2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A)) +
      (1 / α₀) * c₂ * ((3 + 4 * C₀ ^ 2) * ((d : ℝ) ^ 2 / n) / d) * ŷ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := hK.pos
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hR1 := hP.R_ge
  have hA'0 : 0 ≤ A' := (aV_nonneg (n := n) (D.bind K) E' x).trans (hA' x)
  have hterm : ∀ z w, bV n (D.bind K) E' z w ≤ (if z = w then n * A' else 0) +
      (1 / α₀) * c₁ * yV G n d D E z w +
      (1 / α₀) * c₂ * (if G.Adj z w then ŷ else 0) := by
    intro z w
    have hy0 := yV_nonneg (G := G) (n := n) (d := d) D E z w
    by_cases hzw : z = w
    · subst hzw
      rw [ite_eq_left rfl, bV_diag, ite_eq_right (G.irrefl)]
      have := mul_le_mul_of_nonneg_left (hA' z) hnR.le
      have : 0 ≤ (1 / α₀) * c₁ * yV G n d D E z z := by positivity
      linarith
    · rw [ite_eq_right hzw, zero_add]
      refine (bV_gstep hn hd hγ hK z w).trans ?_
      have h1 : (1 / α₀) * ((d : ℝ) ^ 2 / γ * Z.prob (fun ω => z ∈ J ω ∧ w ∈ J ω)) *
          yV G n d D E z w ≤ (1 / α₀) * (c₁ + c₂ * (if G.Adj z w then 1 else 0)) *
            yV G n d D E z w := by
        gcongr; exact hq z w hzw
      refine h1.trans ?_
      have e : (1 / α₀) * (c₁ + c₂ * (if G.Adj z w then 1 else 0)) * yV G n d D E z w =
          (1 / α₀) * c₁ * yV G n d D E z w +
            (1 / α₀) * c₂ * ((if G.Adj z w then (1 : ℝ) else 0) * yV G n d D E z w) := by ring
      rw [e]
      have hc : 0 ≤ (1 / α₀) * c₂ := by positivity
      have hyy : (if G.Adj z w then (1 : ℝ) else 0) * yV G n d D E z w ≤
          (if G.Adj z w then ŷ else 0) := by
        split_ifs
        · rw [one_mul]; exact hy z w hzw
        · simp
      nlinarith [mul_le_mul_of_nonneg_left hyy hc]
  have hsum := sum_le_sum fun z (_ : z ∈ nbhd G x) => sum_le_sum fun w (_ : w ∈ nbhd G y) =>
    hterm z w
  simp only [sum_add_distrib] at hsum
  have hdiag : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (if z = w then (n : ℝ) * A' else 0) =
      #(nbhd G x ∩ nbhd G y) * (n * A') := by
    rw [sum_congr rfl fun z _ => sum_ite_eq (nbhd G y) z (fun _ => (n : ℝ) * A')]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  have hsm := yV_smooth h hP hn hd D E hb hb0 hA x y
  have hedge : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y,
      (1 / α₀) * c₂ * (if G.Adj z w then ŷ else 0) =
      (1 / α₀) * c₂ * ŷ * eST G (nbhd G x) (nbhd G y) := by
    rw [eST_eq_sum₂]
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hfac : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, (1 / α₀) * c₁ * yV G n d D E z w =
      (1 / α₀) * c₁ * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by rw [mul_sum]
  rw [hdiag, hedge, hfac] at hsum
  have hthree := threewalk h hP hn hd hxy
  rw [← hκ] at hthree
  have : Nonempty V := ⟨x⟩
  have hcod := codeg_le h hP hxy
  rw [← hκ] at hcod
  have hwit := yV_le_bV (G := G) (n := n) hd (D.bind K) E' x y
  have hcodR : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ κ * (1 + 2 * R) := by
    refine hcod.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
    have : (if G.Adj x y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have : 2 * R * (if G.Adj x y then (1 : ℝ) else 0) ≤ 2 * R * 1 :=
      mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  have hκn : κ * n = (d : ℝ) ^ 2 := by rw [hκ]; field_simp
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have p1 : (1 / (d : ℝ) ^ 2) * (#(nbhd G x ∩ nbhd G y) * (n * A')) ≤ (1 + 2 * R) * A' := by
    have : (#(nbhd G x ∩ nbhd G y) : ℝ) * (n * A') ≤ κ * (1 + 2 * R) * (n * A') :=
      mul_le_mul_of_nonneg_right hcodR (by positivity)
    calc (1 / (d : ℝ) ^ 2) * (#(nbhd G x ∩ nbhd G y) * (n * A')) ≤
          (1 / (d : ℝ) ^ 2) * (κ * (1 + 2 * R) * (n * A')) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 + 2 * R) * A' * ((κ * n) / (d : ℝ) ^ 2) := by ring
      _ = (1 + 2 * R) * A' := by rw [hκn, div_self hd2.ne', mul_one]
  have p2 : (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₁ *
      ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) ≤
      (1 / α₀) * c₁ * ((2 + (3 + 12 * C₀ + 4 * C₀ ^ 2)) * (b * A)) := by
    have hc : 0 ≤ (1 / α₀) * c₁ := by positivity
    calc (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₁ *
          ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) =
          (1 / α₀) * c₁ *
            ((1 / (d : ℝ) ^ 2) * ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm hc
  have p3 : (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₂ * ŷ * eST G (nbhd G x) (nbhd G y)) ≤
      (1 / α₀) * c₂ * ((3 + 4 * C₀ ^ 2) * κ / d) * ŷ := by
    have hc : 0 ≤ (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₂ * ŷ) := by positivity
    calc (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₂ * ŷ * eST G (nbhd G x) (nbhd G y)) =
          (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₂ * ŷ) * eST G (nbhd G x) (nbhd G y) := by ring
      _ ≤ (1 / (d : ℝ) ^ 2) * ((1 / α₀) * c₂ * ŷ) * ((3 + 4 * C₀ ^ 2) * d * κ) :=
          mul_le_mul_of_nonneg_left hthree hc
      _ = (1 / α₀) * c₂ * ((3 + 4 * C₀ ^ 2) * κ / d) * ŷ := by field_simp
  have hb' : yV G n d (D.bind K) E' x y ≤ (1 / (d : ℝ) ^ 2) *
      (#(nbhd G x ∩ nbhd G y) * (n * A') + (1 / α₀) * c₁ *
        ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, yV G n d D E z w +
        (1 / α₀) * c₂ * ŷ * eST G (nbhd G x) (nbhd G y)) :=
    hwit.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [mul_add, mul_add] at hb'
  linarith

end Gen

/-- The union bound for two families of events. -/
theorem FDist.prob_le_sum₂ {α ι κ : Type*} [Fintype α] (D : FDist α) (s : Finset ι) (t : Finset κ)
    (P : α → Prop) [DecidablePred P] (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)]
    (Q' : κ → α → Prop) [∀ i, DecidablePred (Q' i)]
    (h : ∀ a, P a → (∃ i ∈ s, Q i a) ∨ ∃ i ∈ t, Q' i a) :
    D.prob P ≤ ∑ i ∈ s, D.prob (Q i) + ∑ i ∈ t, D.prob (Q' i) := by
  classical
  calc D.prob P ≤ D.prob (fun a => (∃ i ∈ s, Q i a) ∨ ∃ i ∈ t, Q' i a) :=
        D.prob_mono fun a _ ha => h a ha
    _ ≤ D.prob (fun a => ∃ i ∈ s, Q i a) + D.prob (fun a => ∃ i ∈ t, Q' i a) :=
        D.prob_or_le _ _
    _ ≤ ∑ i ∈ s, D.prob (Q i) + ∑ i ∈ t, D.prob (Q' i) := by
        gcongr
        · convert D.prob_exists_le s Q
        · convert D.prob_exists_le t Q'

/-! ### `j` independent copies of `N(z₁) ∩ N(z₂)` -/

section JDist

variable [Nonempty V]

/-- The distribution of the random pairs. -/
noncomputable def jZ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (j : ℕ) :
    FDist (Fin j → V × V) :=
  (FDist.uniform (V × V)).pi j

variable (G) in
/-- `J = ⋃_k N(z_{k,1}) ∩ N(z_{k,2})`. -/
def jJ {j : ℕ} (zs : Fin j → V × V) : Finset V := univ.biUnion fun k => jSet G (zs k)

/-- The defining vertices of `J`. -/
def jVs {j : ℕ} (zs : Fin j → V × V) : Finset V := univ.biUnion fun k => {(zs k).1, (zs k).2}

omit [Nonempty V] in
theorem mem_jJ {j : ℕ} {zs : Fin j → V × V} {x : V} : x ∈ jJ G zs ↔ ∃ k, x ∈ jSet G (zs k) := by
  simp [jJ]

omit [Fintype V] [Nonempty V] in
theorem card_jVs_le {j : ℕ} (zs : Fin j → V × V) : #(jVs zs) ≤ 2 * j := by
  refine card_biUnion_le.trans ?_
  calc ∑ k, #({(zs k).1, (zs k).2} : Finset V) ≤ ∑ _k : Fin j, 2 := sum_le_sum fun k _ => card_le_two
    _ = 2 * j := by simp [mul_comm]

theorem prob_mem_jSet (h : G.IsSRGWith n d ℓ μ) (x : V) :
    (FDist.uniform (V × V)).prob (fun z => x ∈ jSet G z) = ((d : ℝ) / n) ^ 2 := by
  rw [FDist.prob_uniform, card_filter_jSet h, Fintype.card_prod, h.card]
  push_cast; ring

theorem prob_mem₂_jSet (h : G.IsSRGWith n d ℓ μ) (x y : V) :
    (FDist.uniform (V × V)).prob (fun z => x ∈ jSet G z ∧ y ∈ jSet G z) =
      ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ 2 := by
  rw [FDist.prob_uniform, card_filter_jSet₂, Fintype.card_prod, h.card]
  push_cast; ring

/-- `Pr(x ∈ J) = 1 - (1 - (d/n)²)ʲ`. -/
theorem jDist_incl (h : G.IsSRGWith n d ℓ μ) (j : ℕ) (x : V) :
    (jZ V j).prob (fun zs => x ∈ jJ G zs) = 1 - (1 - ((d : ℝ) / n) ^ 2) ^ j := by
  classical
  have h1 : (jZ V j).prob (fun zs => ¬ x ∈ jJ G zs) = (1 - ((d : ℝ) / n) ^ 2) ^ j := by
    rw [jZ, FDist.prob_pi_forall (FDist.uniform (V × V)) j (fun _ z => ¬ x ∈ jSet G z) _
      fun zs => by simp [mem_jJ]]
    simp only [FDist.prob_not, prob_mem_jSet h, prod_const, card_univ, Fintype.card_fin]
  rw [FDist.prob_not] at h1
  linarith

/-- `Pr(x, y ∈ J) ≤ j(|N(x) ∩ N(y)|/n)² + j²(d/n)⁴`. -/
theorem jDist_incl2_le (h : G.IsSRGWith n d ℓ μ) (j : ℕ) (x y : V) :
    (jZ V j).prob (fun zs => x ∈ jJ G zs ∧ y ∈ jJ G zs) ≤
      j * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ 2 + (j : ℝ) ^ 2 * ((d : ℝ) / n) ^ 4 := by
  classical
  set Z := jZ V j
  set P₁ : Fin j → (Fin j → V × V) → Prop := fun k zs => x ∈ jSet G (zs k) ∧ y ∈ jSet G (zs k)
  set P₂ : Fin j × Fin j → (Fin j → V × V) → Prop :=
    fun p zs => x ∈ jSet G (zs p.1) ∧ y ∈ jSet G (zs p.2)
  set S₂ := (univ.filter fun p : Fin j × Fin j => p.1 ≠ p.2)
  have hsplit := FDist.prob_le_sum₂ Z univ S₂ (fun zs => x ∈ jJ G zs ∧ y ∈ jJ G zs) P₁ P₂
    fun zs hz => by
      obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (show (∃ k, x ∈ jSet G (zs k)) ∧ ∃ l, y ∈ jSet G (zs l) from
        ⟨mem_jJ.1 hz.1, mem_jJ.1 hz.2⟩)
      by_cases hkl : k = l
      · subst hkl; exact Or.inl ⟨k, mem_univ _, hk, hl⟩
      · exact Or.inr ⟨(k, l), mem_filter.2 ⟨mem_univ _, hkl⟩, hk, hl⟩
  refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
  · have e : ∀ k : Fin j, Z.prob (P₁ k) = ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) ^ 2 := by
      intro k
      rw [FDist.prob_eq_exp]
      have := FDist.exp_pi_apply (FDist.uniform (V × V)) j k
        (fun z => if x ∈ jSet G z ∧ y ∈ jSet G z then (1 : ℝ) else 0)
      rw [← FDist.prob_eq_exp (FDist.uniform (V × V)), prob_mem₂_jSet h] at this
      exact this
    rw [sum_congr rfl fun k _ => e k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine le_of_eq_of_le rfl ?_
    have e : ∀ p ∈ S₂, Z.prob (P₂ p) = ((d : ℝ) / n) ^ 4 := by
      intro p hp
      have hne := (mem_filter.1 hp).2
      have := FDist.exp_pi_apply₂ (FDist.uniform (V × V)) j hne
        (fun z => if x ∈ jSet G z then (1 : ℝ) else 0) (fun z => if y ∈ jSet G z then (1 : ℝ) else 0)
      rw [← FDist.prob_eq_exp (FDist.uniform (V × V)), ← FDist.prob_eq_exp (FDist.uniform (V × V)),
        prob_mem_jSet h, prob_mem_jSet h] at this
      rw [FDist.prob_eq_exp]
      calc Z.exp (fun zs => if P₂ p zs then (1 : ℝ) else 0) =
            ((FDist.uniform (V × V)).pi j).exp (fun zs =>
              (if x ∈ jSet G (zs p.1) then (1 : ℝ) else 0) *
                (if y ∈ jSet G (zs p.2) then (1 : ℝ) else 0)) := by
            refine FDist.exp_congr _ fun zs _ => ?_
            simp only [P₂]
            by_cases h1 : x ∈ jSet G (zs p.1) <;> by_cases h2 : y ∈ jSet G (zs p.2) <;>
              simp [h1, h2]
        _ = ((d : ℝ) / n) ^ 2 * ((d : ℝ) / n) ^ 2 := this
        _ = ((d : ℝ) / n) ^ 4 := by ring
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    have : (#S₂ : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : #S₂ ≤ j ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        simp [sq]
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((d : ℝ) / n) ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_right this h0

end JDist

end WLUpper
