/-
# Growth from a singleton (Section 12.2): the recursions along the chain

* `sg_chain_inv` — the states of the chain are killed or at their scale, visible, and carry at
  most `c + i hmax` defining vertices;
* `sg_survive` — the chain survives `s` steps with probability at least `2⁻ˢ`;
* `sg_chain_incl_unif`, `sg_chain_incl_pop` — point bounds (uniform, and through the averaging
  operator `P` for the twelve smoothing steps);
* `sg_pair_step`, `sg_pairs_unif` — the pair recursion `G_{i+1} = 2B_{i+1} + 2(h/f)² C_w G_i`
  for the pairs of `N(U_i)`, from the uniform singleton.
-/
import SRGLogUpperBound.Outside.Single12Proc

open Finset Function

set_option linter.unusedSectionVars false

namespace WLUpper


theorem FDist.ext_w {α : Type*} [Fintype α] {D E : FDist α} (h : D.w = E.w) : D = E := by
  cases D; cases E; cases h; rfl

theorem FDist.map_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [DecidableEq β]
    (b : β) : (FDist.uniform α).map (fun _ => b) = FDist.pure b := by
  refine FDist.ext_w (funext fun c => ?_)
  simp only [FDist.map, FDist.pure]
  by_cases hc : c = b
  · subst hc; simp only [ite_true]; exact (FDist.uniform α).sum_one
  · rw [ite_eq_right hc]; simp [Ne.symm hc]
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}
section Bridge

variable [Nonempty V] {hmax : ℕ} {mm : ℝ} {sc : ℕ → ℝ}

variable (G) in
/-- The chain of killed steps, step `i` at scale `sc (i + 1)`. -/
noncomputable def sgChain (n d hmax : ℕ) (mm : ℝ) (sc : ℕ → ℝ) (D₀ : FDist (St V)) (s : ℕ) :
    FDist (St V) :=
  FDist.chain D₀ (fun i => sgK G n d hmax mm (sc (i + 1))) s

theorem sgChain_succ (D₀ : FDist (St V)) (s : ℕ) :
    sgChain G n d hmax mm sc D₀ (s + 1) =
      (sgChain G n d hmax mm sc D₀ s).bind (sgK G n d hmax mm (sc (s + 1))) := rfl

/-- The start of the chain: `(U₀(v), W₀(v))` for a uniformly random `v`. -/
noncomputable def sgStart (U₀f W₀f : V → Finset V) : FDist (St V) :=
  (FDist.uniform V).map fun v => (U₀f v, W₀f v)


end Bridge

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Invariants and survival -/

section Inv

variable [Nonempty V] {hmax : ℕ} {mm : ℝ} {sc : ℕ → ℝ}

variable (G) in
/-- The invariant of the chain at time `i`. -/
def sgInv (hmax : ℕ) (mm : ℝ) (sc : ℕ → ℝ) (c i : ℕ) (st : St V) : Prop :=
  (st.1 = ∅ ∨ sgGood G (sc i) mm st.1) ∧ (Vis G st.2 st.1) ∧
    #st.2 ≤ c + i * hmax

theorem sg_chain_inv (D₀ : FDist (St V)) (c : ℕ) (h0 : D₀.AllSupp (sgInv G hmax mm sc c 0)) :
    ∀ i, (sgChain G n d hmax mm sc D₀ i).AllSupp (sgInv G hmax mm sc c i) :=
  FDist.chain_allSupp (K := fun i => sgK G n d hmax mm (sc (i + 1))) h0 fun i st hst =>
    (sg_allSupp (n := n) (d := d) mm (sc (i + 1)) st hst.2.1 hst.2.2).mono fun st' h' =>
      ⟨h'.1, h'.2.2.1, by
        have := h'.2.2.2
        calc #st'.2 ≤ c + i * hmax + hmax := this
          _ = c + (i + 1) * hmax := by ring⟩

open Classical in
/-- **Survival**: `s` steps keep a nonempty set with probability at least `2⁻ˢ`. -/
theorem sg_survive (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) {f c₁ : ℝ} (hf : 16 ≤ f) (hc₁ : 0 ≤ c₁)
    (hNd : 8 * f * KN C₀ * d ≤ n) (hh : 2 * f * KN C₀ ≤ hmax) (hκ : (d : ℝ) ^ 2 / n ≤ c₁ * m)
    (hfail : sgFail C₀ f c₁ m ≤ 1 / 2) (D₀ : FDist (St V)) (c : ℕ)
    (h0 : D₀.AllSupp (sgInv G hmax m sc c 0)) (s : ℕ)
    (hsc : ∀ i < s, sc (i + 1) = f * ((d : ℝ) ^ 2 / n) * sc i) (hsc1 : ∀ i < s, 1 ≤ sc i)
    (hdsc : ∀ i ≤ s, (d : ℝ) * sc i / n ≤ 1) :
    (1 / 2) ^ s * D₀.prob (fun st => st.1.Nonempty) ≤
      (sgChain G n d hmax m sc D₀ s).prob (fun st => st.1.Nonempty) := by
  refine chain_prob_ge (K := fun i => sgK G n d hmax m (sc (i + 1)))
    (fun st : St V => st.1.Nonempty) s fun i hi x hx hne => ?_
  have hinv := sg_chain_inv (n := n) (d := d) D₀ c h0 i x hx
  rcases hinv.1 with h0' | hg
  · exact absurd (h0' ▸ hne) Finset.not_nonempty_empty
  have e : sc (i + 1) = f * ((d : ℝ) ^ 2 / n) * sc i := hsc i hi
  have hdt : (d : ℝ) / n * (f * ((d : ℝ) ^ 2 / n) * sc i) ≤ 1 := by
    have := hdsc (i + 1) hi
    rw [e] at this
    rw [div_mul_eq_mul_div]
    exact this
  show 1 / 2 ≤ (sgK G n d hmax m (sc (i + 1)) x).prob _
  rw [e]
  exact sg_step_good h hP hn hd hdn hf hc₁ (hsc1 i hi) (hdsc i hi.le) hdt hNd hh hκ hfail
    x.1 x.2 hg

end Inv

/-! ### Point bounds -/

section Point

variable [Nonempty V] {hmax : ℕ} {mm : ℝ} {sc : ℕ → ℝ}

theorem sg_incl_unif (h : G.IsSRGWith n d ℓ μ) (hdn : d ≤ n) (mm t : ℝ) (D : FDist (St V))
    {b : ℝ} (hb : ∀ z, incl D z ≤ b) (x : V) :
    incl (D.bind (sgK G n d hmax mm t)) x ≤ hmax * ((d : ℝ) ^ 2 / n) * b := by
  refine (sg_incl h hdn mm t D x).trans ?_
  have h1 : ∑ z ∈ nbhd G x, incl D z ≤ d * b := by
    calc ∑ z ∈ nbhd G x, incl D z ≤ ∑ _z ∈ nbhd G x, b := sum_le_sum fun z _ => hb z
      _ = d * b := by rw [sum_const, card_nbhd h, nsmul_eq_mul]
  calc (hmax : ℝ) * ((d : ℝ) / n) * ∑ z ∈ nbhd G x, incl D z ≤
        hmax * ((d : ℝ) / n) * (d * b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = hmax * ((d : ℝ) ^ 2 / n) * b := by ring

theorem sg_chain_incl_unif (h : G.IsSRGWith n d ℓ μ) (hdn : d ≤ n) (D₀ : FDist (St V))
    {b₀ : ℝ} (hb₀ : ∀ z, incl D₀ z ≤ b₀) :
    ∀ i z, incl (sgChain G n d hmax mm sc D₀ i) z ≤ ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ i * b₀
  | 0, z => by simpa [sgChain] using hb₀ z
  | i + 1, z => by
    rw [sgChain_succ]
    refine (sg_incl_unif h hdn mm _ _ (sg_chain_incl_unif h hdn D₀ hb₀ i) z).trans (le_of_eq ?_)
    ring

theorem incl_singD (h : G.IsSRGWith n d ℓ μ) (z : V) : incl (singD V) z = 1 / n := by
  classical
  unfold incl singD
  rw [FDist.prob_map, FDist.prob_uniform, h.card]
  congr 1
  have : (univ.filter fun v : V => z ∈ (({v} : Finset V), ({v} : Finset V)).1) = {z} := by
    ext v; simp [eq_comm]
  rw [this, card_singleton, Nat.cast_one]

theorem sg_incl_pop (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hdn : d ≤ n) (mm t : ℝ)
    (D : FDist (St V)) (x : V) :
    incl (D.bind (sgK G n d hmax mm t)) x ≤ hmax * ((d : ℝ) ^ 2 / n) * Pop G d (incl D) x := by
  refine (sg_incl h hdn mm t D x).trans (le_of_eq ?_)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold Pop
  rw [← sum_div]
  field_simp

theorem sg_chain_incl_pop (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hdn : d ≤ n)
    (D₀ : FDist (St V)) :
    ∀ i x, incl (sgChain G n d hmax mm sc D₀ i) x ≤
      ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ i * (Pop G d)^[i] (incl D₀) x
  | 0, x => by simp [sgChain]
  | i + 1, x => by
    rw [sgChain_succ, Function.iterate_succ_apply']
    refine (sg_incl_pop h hd hdn mm _ _ x).trans ?_
    have h1 := Pop_mono (G := G) (d := d) (sg_chain_incl_pop h hd hdn D₀ i) x
    rw [Pop_smul] at h1
    have hc : (0 : ℝ) ≤ hmax * ((d : ℝ) ^ 2 / n) := by positivity
    calc (hmax : ℝ) * ((d : ℝ) ^ 2 / n) * Pop G d (incl (sgChain G n d hmax mm sc D₀ i)) x ≤
        hmax * ((d : ℝ) ^ 2 / n) * (((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ i *
          Pop G d ((Pop G d)^[i] (incl D₀)) x) := mul_le_mul_of_nonneg_left h1 hc
      _ = _ := by ring

/-- **Twelve smoothing steps** from any start: `Pr(z ∈ U_j) ≤ (h κ)^j (1/n + m^{-j}) E|U_0|`. -/
theorem sg_chain_incl_smooth (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (D₀ : FDist (St V)) (j : ℕ) (x : V) :
    incl (sgChain G n d hmax mm sc D₀ j) x ≤
      ((hmax : ℝ) * ((d : ℝ) ^ 2 / n)) ^ j * ((1 / n + (1 / m) ^ j) *
        D₀.exp fun st => (#st.1 : ℝ)) := by
  refine (sg_chain_incl_pop h hd hdn D₀ j x).trans ?_
  have h1 := Pop_iterate_le h hn hd hP (incl D₀) (fun z => incl_nonneg D₀ z) j x
  rw [sum_incl] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Point

/-! ### The pair recursion -/

section Pair

variable [Nonempty V] {hmax : ℕ}

theorem adjI_nonneg (z w : V) : 0 ≤ adjI G z w := by unfold adjI; split_ifs <;> norm_num

/-- `(1 + Ra)(1 + Ra/v) ≤ 1 + 3R²a` for `a ∈ {0, 1}`. -/
theorem adj_factor_le {v : ℝ} (hR : 1 ≤ R) (hv : 1 ≤ v) (z w : V) :
    (1 + R * adjI G z w) * (1 + R * adjI G z w / v) ≤ 1 + 3 * R ^ 2 * adjI G z w := by
  unfold adjI
  split_ifs
  · simp only [mul_one]
    have h1 : R / v ≤ R := div_le_self (by linarith) hv
    have h2 : 0 ≤ R / v := div_nonneg (by linarith) (by linarith)
    nlinarith
  · simp

/-- The constant of the distinct witnesses. -/
noncomputable def sgCw (C₀ : ℝ) : ℝ := 1 + 3 * (3 + 4 * C₀ ^ 2) * C₀ ^ 2

theorem sgCw_ge (C₀ : ℝ) : 1 ≤ sgCw C₀ := by unfold sgCw; nlinarith [sq_nonneg C₀]

open Classical in
/-- **One step of the pair recursion**: from `Pr(z, w ∈ N(U)) ≤ G (dv/n)² (1 + RA/v)` and
`Pr(z ∈ U') ≤ Bt/n` for the next set `U'` at scale `t = fκv`. -/
theorem sg_pair_step (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (mm : ℝ) {f v t B Gv : ℝ} (hf : 0 < f) (hv : 1 ≤ v)
    (ht : t = f * ((d : ℝ) ^ 2 / n) * v) (ht1 : 1 ≤ t) (hB : 0 ≤ B) (hG : 0 ≤ Gv)
    (D : FDist (St V))
    (hDi : ∀ z, incl (D.bind (sgK G n d hmax mm t)) z ≤ B * t / n)
    (hP2 : ∀ z w, z ≠ w → incl2 (D.bind (nbhdK G)) z w ≤
      Gv * ((d : ℝ) * v / n) ^ 2 * (1 + R * adjI G z w / v))
    {x y : V} (hxy : x ≠ y) :
    pairCount G (D.bind (sgK G n d hmax mm t)) x y ≤
      (2 * B + 2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv) *
        ((d : ℝ) * t / n) ^ 2 * (1 + R * adjI G x y / t) := by
  obtain ⟨hm1, hC₀, hRd, hR2, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have ht0 : 0 < t := by linarith
  obtain ⟨D', hD'⟩ : ∃ D', D' = D.bind (sgK G n d hmax mm t) := ⟨_, rfl⟩
  rw [← hD'] at hDi ⊢
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (Gv * ((d : ℝ) * v / n) ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact mul_nonneg (by positivity) (mul_nonneg hG (by positivity))
  -- distinct pairs
  have hdist : ∀ z w, z ≠ w → incl2 D' z w ≤ E * (1 + 3 * R ^ 2 * adjI G z w) := by
    intro z w hzw
    rw [hD']
    refine (sg_incl2 h hP mm t D hzw).trans ?_
    have h1 := hP2 z w hzw
    have h2 := adj_factor_le (G := G) hR1 hv z w
    have hA := adjI_nonneg (G := G) z w
    have hc0 : 0 ≤ 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (1 + R * adjI G z w) :=
      mul_nonneg (by positivity) (by nlinarith)
    have hGv0 : 0 ≤ 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (Gv * ((d : ℝ) * v / n) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg hG (by positivity))
    calc 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (1 + R * adjI G z w) *
          incl2 (D.bind (nbhdK G)) z w ≤
        2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (1 + R * adjI G z w) *
          (Gv * ((d : ℝ) * v / n) ^ 2 * (1 + R * adjI G z w / v)) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ = 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (Gv * ((d : ℝ) * v / n) ^ 2) *
          ((1 + R * adjI G z w) * (1 + R * adjI G z w / v)) := by ring
      _ ≤ 2 * ((hmax : ℝ) * ((d : ℝ) / n)) ^ 2 * (Gv * ((d : ℝ) * v / n) ^ 2) *
          (1 + 3 * R ^ 2 * adjI G z w) := mul_le_mul_of_nonneg_left h2 hGv0
      _ = E * (1 + 3 * R ^ 2 * adjI G z w) := by rw [hE]
  have hsplit : ∀ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D' z w ≤
      (if z ∈ nbhd G y then B * t / n else 0) +
        ∑ w ∈ nbhd G y, E * (1 + 3 * R ^ 2 * adjI G z w) := by
    intro z _
    by_cases hz : z ∈ nbhd G y
    · rw [ite_eq_left hz, ← add_sum_erase _ _ hz, incl2_self, ← add_sum_erase _ _ hz]
      have h1 : ∑ w ∈ (nbhd G y).erase z, incl2 D' z w ≤
          ∑ w ∈ (nbhd G y).erase z, E * (1 + 3 * R ^ 2 * adjI G z w) :=
        sum_le_sum fun w hw => hdist z w (ne_of_mem_erase hw).symm
      have h2 : 0 ≤ E * (1 + 3 * R ^ 2 * adjI G z z) := by
        have := adjI_nonneg (G := G) z z
        exact mul_nonneg hE0 (by positivity)
      linarith [hDi z]
    · rw [ite_eq_right hz, zero_add]
      exact sum_le_sum fun w hw => hdist z w (fun hzw => hz (hzw ▸ hw))
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib]
  have hA := adjI_nonneg (G := G) x y
  -- common witnesses
  have hcom : ∑ z ∈ nbhd G x, (if z ∈ nbhd G y then B * t / n else 0) ≤
      2 * B * ((d : ℝ) * t / n) ^ 2 * (1 + R * adjI G x y / t) := by
    rw [← sum_filter]
    have hfil : (nbhd G x).filter (fun z => z ∈ nbhd G y) = nbhd G x ∩ nbhd G y := by
      ext z; simp
    rw [hfil, sum_const, nsmul_eq_mul]
    have hcod := codeg_le h hP hxy
    have e1 : (if G.Adj x y then (1 : ℝ) else 0) = adjI G x y := rfl
    rw [e1] at hcod
    have e2 : 2 * B * ((d : ℝ) * t / n) ^ 2 * (1 + R * adjI G x y / t) =
        ((d : ℝ) ^ 2 / n) * (B * t / n) * (2 * t + 2 * R * adjI G x y) := by
      field_simp
    rw [e2]
    have hBt : 0 ≤ B * t / n := by positivity
    have hκ' : 0 ≤ (d : ℝ) ^ 2 / n := by positivity
    have h1 : (#(nbhd G x ∩ nbhd G y) : ℝ) * (B * t / n) ≤
        (d : ℝ) ^ 2 / n * (1 + 2 * R * adjI G x y) * (B * t / n) :=
      mul_le_mul_of_nonneg_right hcod hBt
    have h2 : (1 + 2 * R * adjI G x y) ≤ (2 * t + 2 * R * adjI G x y) := by linarith
    have h3 : (d : ℝ) ^ 2 / n * (1 + 2 * R * adjI G x y) * (B * t / n) ≤
        ((d : ℝ) ^ 2 / n) * (B * t / n) * (2 * t + 2 * R * adjI G x y) := by
      calc (d : ℝ) ^ 2 / n * (1 + 2 * R * adjI G x y) * (B * t / n) =
          ((d : ℝ) ^ 2 / n) * (B * t / n) * (1 + 2 * R * adjI G x y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ' hBt)
    linarith
  -- distinct witnesses
  have hdis : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, E * (1 + 3 * R ^ 2 * adjI G z w) ≤
      2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 := by
    have e1 : ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, E * (1 + 3 * R ^ 2 * adjI G z w) =
        E * ((d : ℝ) ^ 2 + 3 * R ^ 2 * eST G (nbhd G x) (nbhd G y)) := by
      have e2 : ∀ z, ∑ w ∈ nbhd G y, E * (1 + 3 * R ^ 2 * adjI G z w) =
          E * d + E * (3 * R ^ 2) * ∑ w ∈ nbhd G y, (if G.Adj z w then (1 : ℝ) else 0) := by
        intro z
        have e3 : ∀ w, E * (1 + 3 * R ^ 2 * adjI G z w) =
            E + E * (3 * R ^ 2) * (if G.Adj z w then (1 : ℝ) else 0) := fun w => by
          unfold adjI; ring
        rw [sum_congr rfl fun w _ => e3 w, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul,
          ← mul_sum]
        ring
      rw [sum_congr rfl fun z _ => e2 z, sum_add_distrib, sum_const, card_nbhd h, nsmul_eq_mul,
        ← mul_sum, eST_eq_sum₂]
      ring
    rw [e1]
    have h3 := threewalk h hP hn hd hxy
    have h4 : E * ((d : ℝ) ^ 2 + 3 * R ^ 2 * eST G (nbhd G x) (nbhd G y)) ≤
        E * ((d : ℝ) ^ 2 + 3 * R ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n))) := by
      refine mul_le_mul_of_nonneg_left ?_ hE0
      have : 0 ≤ 3 * R ^ 2 := by positivity
      nlinarith
    have e3 : E * ((d : ℝ) ^ 2 + 3 * R ^ 2 * ((3 + 4 * C₀ ^ 2) * d * ((d : ℝ) ^ 2 / n))) =
        (2 * (hmax : ℝ) ^ 2 * Gv * v ^ 2 * ((d : ℝ) ^ 2 / n) ^ 2 * ((d : ℝ) / n) ^ 2) *
          (1 + 3 * (3 + 4 * C₀ ^ 2) * (R ^ 2 * d / n)) := by
      rw [hE]; field_simp
    have e4 : 2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 =
        (2 * (hmax : ℝ) ^ 2 * Gv * v ^ 2 * ((d : ℝ) ^ 2 / n) ^ 2 * ((d : ℝ) / n) ^ 2) *
          sgCw C₀ := by
      rw [ht]; unfold sgCw; field_simp
    rw [e4]
    refine h4.trans (le_of_eq e3 |>.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) hG) (by positivity)) (by positivity)) (by positivity))
    unfold sgCw
    have : 0 ≤ 3 * (3 + 4 * C₀ ^ 2) := by positivity
    nlinarith
  have hX0 : 0 ≤ 2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith [sgCw_ge C₀])) hG)
      (by positivity)
  have hRA : 0 ≤ R * adjI G x y / t := by positivity
  have h5 : 2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 ≤
      2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 *
        (1 + R * adjI G x y / t) := le_mul_of_one_le_right hX0 (by linarith)
  have e5 : (2 * B + 2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv) * ((d : ℝ) * t / n) ^ 2 *
      (1 + R * adjI G x y / t) = 2 * B * ((d : ℝ) * t / n) ^ 2 * (1 + R * adjI G x y / t) +
        2 * ((hmax : ℝ) / f) ^ 2 * sgCw C₀ * Gv * ((d : ℝ) * t / n) ^ 2 *
          (1 + R * adjI G x y / t) := by ring
  rw [e5]
  linarith

open Classical in
/-- The pairs of `N(v)` for a uniform vertex `v`. -/
theorem sg_pair_base (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    {x y : V} (hxy : x ≠ y) :
    incl2 ((singD V).bind (nbhdK G)) x y ≤ 2 * ((d : ℝ) * 1 / n) ^ 2 * (1 + R * adjI G x y / 1) := by
  have hn : (0 : ℝ) < n := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos
    rw [h.card] at h1; exact_mod_cast h1
  have hR := hP.R_ge
  rw [incl2, FDist.prob_bind]
  simp only [nbhdK, FDist.prob_pure]
  unfold singD
  rw [FDist.exp_map, FDist.exp_uniform, h.card]
  have hs : ∑ v : V, (if x ∈ nbhdSet G ({v} : Finset V) ∧ y ∈ nbhdSet G ({v} : Finset V)
      then (1 : ℝ) else 0) ≤ #(nbhd G x ∩ nbhd G y) := by
    calc _ ≤ ∑ v : V, (if v ∈ nbhd G x ∩ nbhd G y then (1 : ℝ) else 0) :=
          sum_le_sum fun v _ => by
            simp only [mem_nbhdSet, mem_singleton, exists_eq_left, mem_inter, mem_nbhd]
            simp only [G.adj_comm v x, G.adj_comm v y]
            split_ifs <;> norm_num
      _ = _ := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h1 := codeg_le h hP hxy
  have e1 : (if G.Adj x y then (1 : ℝ) else 0) = adjI G x y := rfl
  rw [e1] at h1
  have hA := adjI_nonneg (G := G) x y
  have e2 : 2 * ((d : ℝ) * 1 / n) ^ 2 * (1 + R * adjI G x y / 1) =
      (d : ℝ) ^ 2 / n * (2 + 2 * R * adjI G x y) / n := by field_simp
  rw [e2]
  refine div_le_div_of_nonneg_right ((hs.trans h1).trans ?_) hn.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The constants of the pair recursion. -/
noncomputable def sgGs (r Cw : ℝ) : ℕ → ℝ
  | 0 => 2
  | i + 1 => 2 * r ^ (i + 1) + 2 * r ^ 2 * Cw * sgGs r Cw i

theorem sgGs_nonneg {r Cw : ℝ} (hr : 0 ≤ r) (hCw : 0 ≤ Cw) : ∀ i, 0 ≤ sgGs r Cw i
  | 0 => by simp [sgGs]
  | i + 1 => by
    have := sgGs_nonneg hr hCw i
    simp only [sgGs]; positivity

theorem sgGs_mono {r Cw : ℝ} (hr : 1 ≤ r) (hCw : 1 ≤ Cw) : Monotone (sgGs r Cw) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h0 := sgGs_nonneg (by linarith) (by linarith) i (r := r) (Cw := Cw)
  simp only [sgGs]
  have h1 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h2 : 0 ≤ 2 * r ^ (i + 1) := by positivity
  have h3 : 1 ≤ 2 * r ^ 2 * Cw := by nlinarith
  have h4 : sgGs r Cw i ≤ 2 * r ^ 2 * Cw * sgGs r Cw i := le_mul_of_one_le_left h0 h3
  linarith

open Classical in
/-- **The pair recursion from the uniform singleton** at scales `(fκ)^i`. -/
theorem sg_pairs_unif (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) (mm : ℝ) {f : ℝ} (hf : 0 < f)
    (hfκ : 1 ≤ f * ((d : ℝ) ^ 2 / n)) :
    ∀ i (x y : V), x ≠ y →
      pairCount G (sgChain G n d hmax mm (fun i => (f * ((d : ℝ) ^ 2 / n)) ^ i) (singD V) i) x y ≤ sgGs ((hmax : ℝ) / f) (sgCw C₀) i *
          ((d : ℝ) * (f * ((d : ℝ) ^ 2 / n)) ^ i / n) ^ 2 *
            (1 + R * adjI G x y / (f * ((d : ℝ) ^ 2 / n)) ^ i)
  | 0, x, y, hxy => by
    have he : pairCount G (singD V) x y = incl2 ((singD V).bind (nbhdK G)) x y := by
      unfold pairCount incl2
      rw [FDist.prob_bind]
      simp only [nbhdK, FDist.prob_eq_exp]
      simp_rw [← FDist.exp_sum]
      unfold singD
      rw [FDist.exp_map, FDist.exp_map]
      refine FDist.exp_congr _ fun v _ => ?_
      simp only [FDist.exp_pure, mem_singleton, mem_nbhdSet, exists_eq_left]
      simp only [show ∀ z w : V, (if z = v ∧ w = v then (1:ℝ) else 0) =
        if z = v then (if w = v then 1 else 0) else 0 by intros; split_ifs <;> tauto,
        sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_nbhd]
      simp only [G.adj_comm v x, G.adj_comm v y]
      split_ifs <;> tauto
    simpa [sgChain, sgGs, ← he] using sg_pair_base h hP hxy
  | i + 1, x, y, hxy => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hfne : f ≠ 0 := hf.ne'
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    have IH := fun z w hzw => (incl2_bind_nbhdK (G := G) _ z w).trans
      (sg_pairs_unif h hP hn hd hdn mm hf hfκ i z w hzw)
    rw [← hκ] at hfκ IH ⊢
    rw [sgChain_succ]
    have hpt : ∀ z, incl ((sgChain G n d hmax mm (fun i => (f * κ) ^ i) (singD V) i).bind
        (sgK G n d hmax mm ((f * κ) ^ (i + 1)))) z ≤
          ((hmax : ℝ) / f) ^ (i + 1) * (f * κ) ^ (i + 1) / n := by
      intro z
      have h1 := sg_chain_incl_unif (hmax := hmax) (mm := mm) (sc := fun i => (f * κ) ^ i) h hdn
        (singD V) (b₀ := 1 / n) (fun z => (incl_singD h z).le) (i + 1) z
      rw [sgChain_succ, ← hκ] at h1
      refine h1.trans (le_of_eq ?_)
      rw [div_pow, mul_pow, mul_pow]
      field_simp
    have hstep := sg_pair_step h hP hn hd mm (hmax := hmax) hf (v := (f * κ) ^ i)
      (one_le_pow₀ hfκ) (t := (f * κ) ^ (i + 1)) (by rw [← hκ, pow_succ]; ring) (one_le_pow₀ hfκ)
      (by positivity : (0 : ℝ) ≤ ((hmax : ℝ) / f) ^ (i + 1))
      (sgGs_nonneg (r := (hmax : ℝ) / f) (Cw := sgCw C₀) (by positivity)
        (by linarith [sgCw_ge C₀]) i) _ hpt IH hxy
    refine hstep.trans (le_of_eq ?_)
    simp only [sgGs]

end Pair

end WLUpper
