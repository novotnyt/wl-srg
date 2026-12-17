/-
# Size-weighted steps (Definition 10.2) with `h = 2`, `j = 1`

`J_z = N(z₁) ∩ N(z₂)` for a uniformly random pair `z = (z₁, z₂)`; every vertex lies in `J_z` with
probability `p_J = (d/n)²`, and `γ = d p_J = d³/n²`.

The *size-weighted step* from a nonempty set `U` gives the outcome `N(U) ∩ J_z` the weight
`|N(U) ∩ J_z| / (n² γ |U|) = |N(U) ∩ J_z| / (d³|U|)` and assigns the remaining mass to the empty
set (`wRaw`, `wStep`). The defining vertices `z₁, z₂` are added to the defining set.

* `wStep_tilt` — equation `(10.3)`: `𝔼[f(U')/|U'|] = ∑_z f(N(U) ∩ J_z) / (d³|U|)` for `f(∅) = 0`;
* `wStep_prob_ne`, `wStep_prob_small`, `wStep_exp_card` — the mass of the nonempty outcomes,
  the lower tail and the mean of Lemma 10.3;
* `sum_codeg_sq_le` — `∑_{x,y ∈ Y} |N(x) ∩ N(y)|² ≤ d²|Y| + μ²|Y|² + λ² e(Y,Y)`;
* `card_sub_le_pairs` — Bonferroni: `e(T,U) - |T ∩ N(U)| ≤ ∑_{x ∈ T} k_x(k_x - 1)`,
  `k_x = |N(x) ∩ U|` (used in Lemma 8.2 and for `|N(U)| ≥ (1 - 2Rκ|U|/d) d|U|`).
-/
import SRGLogUpperBound.Sparse.RecursionAux

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### The random set `J` -/

variable (G) in
/-- `J_z = N(z₁) ∩ N(z₂)`. -/
def jSet (z : V × V) : Finset V := nbhd G z.1 ∩ nbhd G z.2

theorem mem_jSet {z : V × V} {x : V} : x ∈ jSet G z ↔ z.1 ∈ nbhd G x ∧ z.2 ∈ nbhd G x := by
  simp only [jSet, mem_inter, mem_nbhd, G.adj_comm]

theorem filter_mem_jSet₂ (x y : V) :
    (univ.filter fun z : V × V => x ∈ jSet G z ∧ y ∈ jSet G z) =
      (nbhd G x ∩ nbhd G y) ×ˢ (nbhd G x ∩ nbhd G y) := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_jSet, mem_product, mem_inter]
  tauto

theorem card_filter_jSet₂ (x y : V) :
    #(univ.filter fun z : V × V => x ∈ jSet G z ∧ y ∈ jSet G z) = #(nbhd G x ∩ nbhd G y) ^ 2 := by
  rw [filter_mem_jSet₂, card_product, sq]

theorem card_filter_jSet (h : G.IsSRGWith n d ℓ μ) (x : V) :
    #(univ.filter fun z : V × V => x ∈ jSet G z) = d ^ 2 := by
  have : (univ.filter fun z : V × V => x ∈ jSet G z) =
      univ.filter fun z : V × V => x ∈ jSet G z ∧ x ∈ jSet G z := by simp
  rw [this, card_filter_jSet₂, inter_self, card_nbhd h]

/-- `∑_z [x ∈ Y ∩ J_z] = [x ∈ Y] d²`. -/
theorem sum_ind_jSet (h : G.IsSRGWith n d ℓ μ) (Y : Finset V) (x : V) :
    ∑ z : V × V, (if x ∈ Y ∩ jSet G z then (1 : ℝ) else 0) =
      (if x ∈ Y then (d : ℝ) ^ 2 else 0) := by
  by_cases hx : x ∈ Y
  · simp only [mem_inter, hx, true_and, ite_true]
    rw [sum_boole, card_filter_jSet h]; push_cast; ring
  · simp [hx]

/-- `∑_z [x, y ∈ Y ∩ J_z] = [x, y ∈ Y] |N(x) ∩ N(y)|²`. -/
theorem sum_ind_jSet₂ (Y : Finset V) (x y : V) :
    ∑ z : V × V, (if x ∈ Y ∩ jSet G z ∧ y ∈ Y ∩ jSet G z then (1 : ℝ) else 0) =
      (if x ∈ Y ∧ y ∈ Y then (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 else 0) := by
  by_cases hxy : x ∈ Y ∧ y ∈ Y
  · simp only [mem_inter, hxy, true_and, ite_true]
    rw [sum_boole, card_filter_jSet₂]; push_cast; ring
  · rw [ite_eq_right hxy]
    refine sum_eq_zero fun z _ => ite_eq_right fun h' => hxy ⟨(mem_inter.1 h'.1).1, (mem_inter.1 h'.2).1⟩

/-- `∑_z |Y ∩ J_z| = d²|Y|`. -/
theorem sum_card_inter_jSet (h : G.IsSRGWith n d ℓ μ) (Y : Finset V) :
    ∑ z : V × V, (#(Y ∩ jSet G z) : ℝ) = (d : ℝ) ^ 2 * #Y := by
  simp_rw [card_inter_eq_sum]
  rw [sum_comm]
  have e : ∀ x ∈ Y, ∑ z : V × V, (if x ∈ jSet G z then (1 : ℝ) else 0) = (d : ℝ) ^ 2 := by
    intro x _
    rw [sum_boole, card_filter_jSet h]; push_cast; ring
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]; ring

/-- `∑_z |Y ∩ J_z|² = ∑_{x, y ∈ Y} |N(x) ∩ N(y)|²`. -/
theorem sum_card_inter_jSet_sq (Y : Finset V) :
    ∑ z : V × V, (#(Y ∩ jSet G z) : ℝ) ^ 2 =
      ∑ x ∈ Y, ∑ y ∈ Y, (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 := by
  rw [sum_congr rfl fun z _ => card_inter_sq_eq_sum Y (jSet G z), sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_boole, card_filter_jSet₂]; push_cast; ring

/-! ### The raw size-weighted step -/

variable (G) in
/-- The total weight of the nonempty outcomes. -/
noncomputable def wMass (d : ℕ) (U : Finset V) : ℝ :=
  ∑ z : V × V, (#(nbhdSet G U ∩ jSet G z) : ℝ) / ((d : ℝ) ^ 3 * #U)

theorem wMass_eq (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) {U : Finset V} (hU : U.Nonempty) :
    wMass G d U = (#(nbhdSet G U) : ℝ) / (d * #U) := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [wMass, ← sum_div, sum_card_inter_jSet h]
  field_simp

theorem wMass_le_one (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) {U : Finset V} (hU : U.Nonempty) :
    wMass G d U ≤ 1 := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [wMass_eq h hd hU, div_le_one (by positivity)]
  exact_mod_cast card_nbhdSet_le h U

variable (G) in
/-- The size-weighted step on the level of the random pair `z`: `some z` has weight
`|N(U) ∩ J_z|/(d³|U|)`, `none` (the empty outcome) the rest. -/
noncomputable def wRaw (d : ℕ) (U : Finset V) : FDist (Option (V × V)) :=
  if hs : wMass G d U ≤ 1 then
    { w := fun o => o.elim (1 - wMass G d U)
        fun z => (#(nbhdSet G U ∩ jSet G z) : ℝ) / ((d : ℝ) ^ 3 * #U)
      nonneg := fun o => by
        cases o with
        | none => simp only [Option.elim]; linarith
        | some z => simp only [Option.elim]; positivity
      sum_one := by
        rw [Fintype.sum_option]
        simp only [Option.elim, wMass]
        ring }
  else FDist.pure none

theorem wRaw_w_some {U : Finset V} (hs : wMass G d U ≤ 1) (z : V × V) :
    (wRaw G d U).w (some z) = (#(nbhdSet G U ∩ jSet G z) : ℝ) / ((d : ℝ) ^ 3 * #U) := by
  simp [wRaw, hs]

theorem wRaw_w_none {U : Finset V} (hs : wMass G d U ≤ 1) :
    (wRaw G d U).w none = 1 - wMass G d U := by
  simp [wRaw, hs]

theorem wRaw_exp {U : Finset V} (hs : wMass G d U ≤ 1) (f : Option (V × V) → ℝ) :
    (wRaw G d U).exp f = (1 - wMass G d U) * f none +
      ∑ z, (#(nbhdSet G U ∩ jSet G z) : ℝ) / ((d : ℝ) ^ 3 * #U) * f (some z) := by
  rw [FDist.exp, Fintype.sum_option, wRaw_w_none hs]
  simp_rw [wRaw_w_some hs]

/-- The outcome of the step for a given value of the random pair. -/
def wOut (st : St V) (o : Option (V × V)) : St V :=
  o.elim (∅, st.2) fun z => (nbhdSet G st.1 ∩ jSet G z, st.2 ∪ {z.1, z.2})

variable (G) in
/-- **Definition 10.2**: the size-weighted step, `h = 2`, `j = 1`. -/
noncomputable def wStep (d : ℕ) (st : St V) : FDist (St V) :=
  (wRaw G d st.1).map (wOut (G := G) st)

/-- **`(10.3)`**: `𝔼[f(U')/|U'|] = ∑_z f(N(U) ∩ J_z)/(d³|U|)` whenever `f(∅) = 0`. -/
theorem wStep_tilt {st : St V} (hs : wMass G d st.1 ≤ 1) (f : Finset V → ℝ) (hf : f ∅ = 0) :
    (wStep G d st).exp (fun st' => f st'.1 / #st'.1) =
      (∑ z : V × V, f (nbhdSet G st.1 ∩ jSet G z)) / ((d : ℝ) ^ 3 * #st.1) := by
  rw [wStep, FDist.exp_map, wRaw_exp hs, sum_div]
  simp only [wOut, Option.elim, hf, zero_div, mul_zero, zero_add]
  refine sum_congr rfl fun z _ => ?_
  set Y := nbhdSet G st.1 ∩ jSet G z
  rcases Nat.eq_zero_or_pos #Y with h0 | h0
  · rw [card_eq_zero.1 h0, hf]; simp
  · have : (0 : ℝ) < #Y := by exact_mod_cast h0
    field_simp

/-! ### Probabilities of the size-weighted step -/

/-- The nonempty outcomes have total mass `wMass = |N(U)|/(d|U|)`. -/
theorem wStep_prob_ne {st : St V} (hs : wMass G d st.1 ≤ 1) :
    (wStep G d st).prob (fun st' => st'.1.Nonempty) = wMass G d st.1 := by
  have h1 := wStep_tilt hs (fun S => (#S : ℝ)) (by simp)
  have e : (wStep G d st).exp (fun st' => (#st'.1 : ℝ) / #st'.1) =
      (wStep G d st).prob (fun st' => st'.1.Nonempty) := by
    rw [FDist.prob_eq_exp]
    refine (wStep G d st).exp_congr fun st' _ => ?_
    by_cases hne : st'.1.Nonempty
    · rw [ite_eq_left hne]; exact div_self (by exact_mod_cast hne.card_pos.ne')
    · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.1 hne]; simp
  rw [← e, h1, wMass, sum_div]

/-- The lower tail: `Pr(0 < |U'| < t) ≤ n² t/(d³|U|)`. -/
theorem wStep_prob_small {st : St V} (hs : wMass G d st.1 ≤ 1) (hd : 0 < d)
    (hU : st.1.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (wStep G d st).prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < t) ≤
      (Fintype.card V : ℝ) ^ 2 * t / ((d : ℝ) ^ 3 * #st.1) := by
  have hU0 : (0 : ℝ) < #st.1 := by exact_mod_cast hU.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set f : Finset V → ℝ := fun S => if S.Nonempty ∧ (#S : ℝ) < t then (#S : ℝ) else 0
  have h1 := wStep_tilt hs f (by simp [f])
  have e : (wStep G d st).exp (fun st' => f st'.1 / #st'.1) =
      (wStep G d st).prob (fun st' => st'.1.Nonempty ∧ (#st'.1 : ℝ) < t) := by
    rw [FDist.prob_eq_exp]
    refine (wStep G d st).exp_congr fun st' _ => ?_
    simp only [f]
    split_ifs with hne
    · exact div_self (by exact_mod_cast hne.1.card_pos.ne')
    · simp
  rw [← e, h1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hf : ∀ z : V × V, f (nbhdSet G st.1 ∩ jSet G z) ≤ t := by
    intro z; simp only [f]; split_ifs with h' <;> [exact h'.2.le; exact ht]
  refine (sum_le_sum fun z _ => hf z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring

/-- The mean: `𝔼|U'| = ∑_{x,y ∈ N(U)} |N(x) ∩ N(y)|² / (d³|U|)`. -/
theorem wStep_exp_card {st : St V} (hs : wMass G d st.1 ≤ 1) :
    (wStep G d st).exp (fun st' => (#st'.1 : ℝ)) =
      (∑ x ∈ nbhdSet G st.1, ∑ y ∈ nbhdSet G st.1, (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2) /
        ((d : ℝ) ^ 3 * #st.1) := by
  have h1 := wStep_tilt hs (fun S => (#S : ℝ) ^ 2) (by simp)
  have e : (wStep G d st).exp (fun st' => (#st'.1 : ℝ) ^ 2 / #st'.1) =
      (wStep G d st).exp (fun st' => (#st'.1 : ℝ)) := by
    refine (wStep G d st).exp_congr fun st' _ => ?_
    rcases Nat.eq_zero_or_pos #st'.1 with h0 | h0
    · rw [h0]; simp
    · have : (0 : ℝ) < #st'.1 := by exact_mod_cast h0
      field_simp
  rw [← e, h1, sum_card_inter_jSet_sq]

/-! ### Codegree sums -/

/-- `|N(x) ∩ N(y)|² ≤ d²[x = y] + λ²[x ~ y] + μ²`. -/
theorem codeg_sq_le (h : G.IsSRGWith n d ℓ μ) (x y : V) :
    (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 ≤
      (if x = y then (d : ℝ) ^ 2 else 0) + (if G.Adj x y then (ℓ : ℝ) ^ 2 else 0) + (μ : ℝ) ^ 2 := by
  by_cases hxy : x = y
  · subst hxy
    rw [inter_self, card_nbhd h, ite_eq_left rfl, ite_eq_right (G.irrefl)]
    have : (0 : ℝ) ≤ (μ : ℝ) ^ 2 := sq_nonneg _
    linarith
  by_cases hadj : G.Adj x y
  · rw [card_inter_of_adj h hadj, ite_eq_right hxy, ite_eq_left hadj]
    have : (0 : ℝ) ≤ (μ : ℝ) ^ 2 := sq_nonneg _
    linarith
  · rw [card_inter_of_not_adj h hxy hadj, ite_eq_right hxy, ite_eq_right hadj]
    simp

/-- `∑_{x,y ∈ Y} |N(x) ∩ N(y)|² ≤ d²|Y| + μ²|Y|² + λ² e(Y,Y)`. -/
theorem sum_codeg_sq_le (h : G.IsSRGWith n d ℓ μ) (Y : Finset V) :
    ∑ x ∈ Y, ∑ y ∈ Y, (#(nbhd G x ∩ nbhd G y) : ℝ) ^ 2 ≤
      (d : ℝ) ^ 2 * #Y + (μ : ℝ) ^ 2 * (#Y : ℝ) ^ 2 + (ℓ : ℝ) ^ 2 * eST G Y Y := by
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => codeg_sq_le h x y).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  rw [eST_eq_sum, mul_sum]
  have h1 : ∑ x ∈ Y, ∑ y ∈ Y, (if x = y then (d : ℝ) ^ 2 else 0) = (d : ℝ) ^ 2 * #Y := by
    rw [sum_congr rfl fun x hx => by rw [sum_ite_eq, ite_eq_left hx], sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ x ∈ Y, ∑ y ∈ Y, (if G.Adj x y then (ℓ : ℝ) ^ 2 else 0) =
      ∑ x ∈ Y, (ℓ : ℝ) ^ 2 * ∑ y ∈ Y, (if G.Adj x y then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [h1, h2]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-! ### Repeated incidences -/

/-- `k - [k ≥ 1] ≤ k(k - 1)`. -/
theorem sub_ind_le (k : ℕ) :
    (k : ℝ) - (if 0 < k then 1 else 0) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · rw [ite_eq_left h0]
    have : (1 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith

/-- **Bonferroni**: `∑_{x ∈ T} k_x - |T ∩ N(U)| ≤ ∑_{x ∈ T} k_x(k_x - 1)`, `k_x = |N(x) ∩ U|`. -/
theorem card_sub_le_pairs (T U : Finset V) :
    ∑ x ∈ T, (#(nbhd G x ∩ U) : ℝ) - #(T ∩ nbhdSet G U) ≤
      ∑ x ∈ T, (#(nbhd G x ∩ U) : ℝ) * ((#(nbhd G x ∩ U) : ℝ) - 1) := by
  have e : (#(T ∩ nbhdSet G U) : ℝ) = ∑ x ∈ T, if 0 < #(nbhd G x ∩ U) then (1 : ℝ) else 0 := by
    rw [card_inter_eq_sum]
    refine sum_congr rfl fun x _ => ?_
    have : x ∈ nbhdSet G U ↔ 0 < #(nbhd G x ∩ U) := by
      rw [mem_nbhdSet, card_pos]
      constructor
      · rintro ⟨u, hu, hux⟩; exact ⟨u, mem_inter.2 ⟨(mem_nbhd G).2 hux.symm, hu⟩⟩
      · rintro ⟨u, hu⟩
        obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
        exact ⟨u, hu2, ((mem_nbhd G).1 hu1).symm⟩
    simp only [this]
  rw [e, ← sum_sub_distrib]
  exact sum_le_sum fun x _ => sub_ind_le _

/-- `∑_x k_x(k_x - 1) = ∑_{z ≠ w ∈ U} |N(z) ∩ N(w)|` (summing over all vertices `x`). -/
theorem sum_pairs_eq (h : G.IsSRGWith n d ℓ μ) (U : Finset V) :
    ∑ x, (#(nbhd G x ∩ U) : ℝ) * ((#(nbhd G x ∩ U) : ℝ) - 1) =
      ∑ z ∈ U, ∑ w ∈ U, (#(nbhd G z ∩ nbhd G w) : ℝ) - d * #U := by
  have h1 : ∑ x, (#(nbhd G x ∩ U) : ℝ) * (#(nbhd G x ∩ U) : ℝ) =
      ∑ z ∈ U, ∑ w ∈ U, (#(nbhd G z ∩ nbhd G w) : ℝ) := by
    have := sum_mul_card_inter (G := G) U U
    rw [sum_product] at this
    exact_mod_cast this
  have h2 : ∑ x, (#(nbhd G x ∩ U) : ℝ) = d * #U := by
    have := sum_card_nbhd_inter h U
    exact_mod_cast this
  simp only [mul_sub, mul_one, sum_sub_distrib, h1, h2]

/-- `d|U| - |N(U)| ≤ ∑_{z ≠ w ∈ U} |N(z) ∩ N(w)|`. -/
theorem card_nbhdSet_ge (h : G.IsSRGWith n d ℓ μ) (U : Finset V) :
    (d : ℝ) * #U - #(nbhdSet G U) ≤ ∑ z ∈ U, ∑ w ∈ U, (#(nbhd G z ∩ nbhd G w) : ℝ) - d * #U := by
  have h1 := card_sub_le_pairs (G := G) univ U
  rw [univ_inter, sum_pairs_eq h] at h1
  have h2 : ∑ x, (#(nbhd G x ∩ U) : ℝ) = d * #U := by
    have := sum_card_nbhd_inter h U
    exact_mod_cast this
  linarith

end WLUpper
