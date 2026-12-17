/-
# Chains of intersections in the slow case

`FactorOK` describes a factor `F = N(U)` for a random set `U` at level `u` (`|U| < 2u`), with
reference density `τ = du/n`: inclusion ratios of `U` at most `P`, inclusion probabilities of `F`
at least `cτ` on a set `Ω` and at most `Pτ` everywhere, pair probabilities at most `Qτ²` on
edges, and at most `b` defining vertices.

`keepChain` intersects a fixed set `S₀` successively with `i` factors, each time choosing an
outcome with the conclusions of Lemma 10.6 and with control of a bad set `B` (`keepB`). The
fraction in `Ω` degrades from `c` to `cseq c i = keepCⁱ(c)`.
-/
import SRGLogUpperBound.Sparse.SlowTools

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- The neighbourhood of the current set, keeping the defining vertices. -/
def nbhdPair (st : St V) : St V := (nbhdSet G st.1, st.2)

variable (G) in
/-- A factor `F = N(U)` for a random set `U` at level `u`. -/
structure FactorOK (n d : ℕ) (D : FDist (St V)) (u : ℝ) (Ω : Finset V) (c P Q : ℝ) (b : ℕ) :
    Prop where
  u_pos : 0 < u
  lt : D.AllSupp fun st => (#st.1 : ℝ) < 2 * u
  vis : D.AllSupp fun st => Vis G st.2 st.1 ∧ #st.2 ≤ b
  inclU : ∀ z, incl D z ≤ P * u / n
  lo : ∀ x ∈ Ω, c * (d * u / n) ≤ incl (D.map (nbhdPair G)) x
  hi : ∀ x, incl (D.map (nbhdPair G)) x ≤ P * (d * u / n)
  edge : ∀ x y, G.Adj x y → incl2 (D.map (nbhdPair G)) x y ≤ Q * (d * u / n) ^ 2

theorem FactorOK.visF {D : FDist (St V)} {u : ℝ} {Ω : Finset V} {c P Q : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) :
    (D.map (nbhdPair G)).AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b :=
  FDist.allSupp_map fun st hst => ⟨(hF.vis st hst).1.nbhdSet, (hF.vis st hst).2⟩

/-- A sample in the sense of `SampleOK` gives a factor. -/
theorem SampleOK.factorOK [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) {D : FDist (St V)} {u Pt Pp Cm : ℝ} {b : ℕ}
    (hD : SampleOK G n d m D u Pt Pp Cm b) (hu : 0 < u) (hCm : 0 ≤ Cm) (hdu : d * u / n ≤ 1)
    (hPt : 0 ≤ Pt) (hPm : 2 * Pt ≤ m ^ 2) {Ω : Finset V} {c : ℝ}
    (hΩ : ∀ x ∈ Ω, c * (d * u / n) ≤ WLUpper.incl (D.map (nbhdPair G)) x) :
    FactorOK G n d D u Ω c Pt Pp b where
  u_pos := hu
  lt := fun st hst => (hD.supp st hst).2.1
  vis := fun st hst => ⟨(hD.supp st hst).2.2.2.1, (hD.supp st hst).2.2.2.2⟩
  inclU := hD.incl
  lo := hΩ
  hi := (sample_points h hP hn hd D hu hCm hdu hPt hPm
    (fun st hst => ⟨(hD.supp st hst).1, (hD.supp st hst).2.1, (hD.supp st hst).2.2.1⟩)
    hD.incl).1
  edge := fun x y hxy => by
    have := hD.pair x y (G.ne_of_adj hxy)
    unfold incl2; rw [FDist.prob_map]
    exact this

/-! ### The constants of a chain -/

/-- `keepCⁱ(c)`. -/
noncomputable def cseq (c : ℝ) (i : ℕ) : ℝ := keepC^[i] c

theorem keepC_pos {c : ℝ} (hc : 0 < c) : 0 < keepC c := by unfold keepC; positivity

theorem keepC_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : keepC c ≤ c := by
  unfold keepC
  have : c ^ 6 ≤ c := by
    calc c ^ 6 ≤ c ^ 1 := pow_le_pow_of_le_one hc hc1 (by norm_num)
      _ = c := pow_one c
  have : 0 ≤ c ^ 6 := by positivity
  linarith

theorem cseq_succ (c : ℝ) (i : ℕ) : cseq c (i + 1) = keepC (cseq c i) := by
  unfold cseq; rw [Function.iterate_succ_apply']

theorem cseq_pos {c : ℝ} (hc : 0 < c) (i : ℕ) : 0 < cseq c i := by
  induction i with
  | zero => exact hc
  | succ i ih => rw [cseq_succ]; exact keepC_pos ih

theorem cseq_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (i : ℕ) : cseq c i ≤ c := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [cseq_succ]
    exact (keepC_le (cseq_pos hc i).le (ih.trans hc1)).trans ih

theorem cseq_anti {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {i i' : ℕ} (hii : i ≤ i') :
    cseq c i' ≤ cseq c i := by
  induction hii with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i k _
    rw [cseq_succ]
    exact (keepC_le (cseq_pos hc k).le ((cseq_le hc hc1 k).trans hc1)).trans ih

/-! ### The chain -/

set_option maxHeartbeats 1000000 in
/-- **A chain of `i` intersections** with factors `N(U_l)`, `U_l ∼ D_l` at level `u_l`, each
outcome chosen with the conclusions of Lemma 10.6 and with control of the bad set `B`.
Here `k = cseq c i`. -/
theorem keepChain [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (Ds : ℕ → FDist (St V)) (us : ℕ → ℝ) {Ω B : Finset V}
    {c P Q X Y η₀ : ℝ} {b : ℕ} (hF : ∀ q, FactorOK G n d (Ds q) (us q) Ω c P Q b) (hc : 0 < c)
    (hc1 : c ≤ 1) (hP0 : 0 < P) (hQ : 0 ≤ Q) (hη₀ : 0 < η₀) (hX : 0 < X) (hY : 0 ≤ Y)
    (i : ℕ) (S₀ A₀ : Finset V) (hS₀ : 0 < #S₀) (hS₀Ω : c * #S₀ ≤ #(S₀ ∩ Ω))
    (hS₀B : (#(S₀ ∩ B) : ℝ) ≤ η₀ * #S₀) (hA₀ : Vis G A₀ S₀)
    (hXq : ∀ q < i, X ≤ (d : ℝ) / n * ((∏ l ∈ range q, cseq c i * (d * us l / n)) * #S₀))
    (hYq : ∀ q < i, R * ((Q / cseq c i) ^ q * nu G S₀) ≤ Y)
    (hover : P ^ 2 * (1 / X + 2 * Y) ≤ (cseq c i ^ 2 / 12) ^ 2) :
    ∃ S A : Finset V, S ⊆ S₀ ∧ Vis G A S ∧ #A ≤ #A₀ + i * b ∧
      (∏ l ∈ range i, cseq c i * (d * us l / n)) * #S₀ ≤ #S ∧
      (#S : ℝ) ≤ (∏ l ∈ range i, 3 * (d * us l / n)) * #S₀ ∧
      nu G S ≤ (Q / cseq c i) ^ i * nu G S₀ ∧
      (#(S ∩ B) : ℝ) ≤ (2 * P / cseq c i ^ 2) ^ i * η₀ * #S ∧
      cseq c i * #S ≤ #(S ∩ Ω) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  set k := cseq c i with hk
  have hk0 : 0 < k := cseq_pos hc i
  have hu : ∀ l, 0 < us l := fun l => (hF l).u_pos
  have hτ : ∀ l, 0 < (d : ℝ) * us l / n := fun l => by have := hu l; positivity
  have hS₀R : (0 : ℝ) < #S₀ := by exact_mod_cast hS₀
  have hnu0 : ∀ S : Finset V, 0 ≤ nu G S := fun S => by unfold nu; positivity
  -- the invariant after `q ≤ i` steps
  suffices H : ∀ q ≤ i, ∃ S A : Finset V, S ⊆ S₀ ∧ Vis G A S ∧ #A ≤ #A₀ + q * b ∧
      (∏ l ∈ range q, k * (d * us l / n)) * #S₀ ≤ #S ∧
      (#S : ℝ) ≤ (∏ l ∈ range q, 3 * (d * us l / n)) * #S₀ ∧
      nu G S ≤ (Q / k) ^ q * nu G S₀ ∧
      (#(S ∩ B) : ℝ) ≤ (2 * P / k ^ 2) ^ q * η₀ * #S ∧ cseq c q * #S ≤ #(S ∩ Ω) by
    obtain ⟨S, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H i le_rfl
    exact ⟨S, A, h1, h2, h3, h4, h5, h6, h7, h8⟩
  intro q hq
  induction q with
  | zero =>
    refine ⟨S₀, A₀, subset_rfl, hA₀, by simp, by simp, by simp, by simp, by simpa using hS₀B,
      by simpa [cseq] using hS₀Ω⟩
  | succ q ih =>
    obtain ⟨S, A, hSS, hvis, hA, hlo, hhi, hnu, hB, hΩ⟩ := ih (by omega)
    have hqi : q < i := by omega
    set τ : ℝ := d * us q / n with hτdef
    have hτ0 : 0 < τ := hτ q
    set cq := cseq c q with hcqdef
    have hcq0 : 0 < cq := cseq_pos hc q
    have hcq1 : cq ≤ c := cseq_le hc hc1 q
    have hkq : k ≤ keepC cq := by rw [hcqdef, ← cseq_succ]; exact cseq_anti hc hc1 (by omega)
    have hkc0 : 0 < keepC cq := keepC_pos hcq0
    have hprod : 0 < (∏ l ∈ range q, k * (d * us l / n)) :=
      prod_pos fun l _ => mul_pos hk0 (hτ l)
    have hS0 : (0 : ℝ) < #S := lt_of_lt_of_le (mul_pos hprod hS₀R) hlo
    have hSpos : 0 < #S := by exact_mod_cast hS0
    set η : ℝ := (2 * P / k ^ 2) ^ q * η₀ with hη
    have hη0 : 0 < η := by positivity
    set F := (Ds q).map (nbhdPair G)
    -- the hypotheses of `keepB`
    have hK1 : ∀ x ∈ Ω, cq * τ ≤ incl F x := fun x hx =>
      le_trans (by gcongr) ((hF q).lo x hx)
    have hnuS : R * nu G S ≤ Y := by
      refine le_trans ?_ (hYq q hqi)
      exact mul_le_mul_of_nonneg_left hnu hR
    have hXS : X ≤ (d : ℝ) / n * #S := by
      refine (hXq q hqi).trans ?_
      gcongr
    have hcov : P ^ 2 * (1 / X + 2 * Y) ≤ (cq ^ 2 / 12) ^ 2 := by
      refine hover.trans ?_
      have : k ≤ cq := hkq.trans (keepC_le hcq0.le (hcq1.trans hc1))
      gcongr
    have hK2 := overshoot_ok h hP hn (Ds q) (hF q).u_pos (hF q).lt (hF q).inclU hP0.le S hX hXS
      hY hnuS hcov
    have hK3 : F.exp (fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) ≤ Q * τ ^ 2 * eST G S S :=
      keep_edges F (hF q).edge S
    have hkeep := keepB F S Ω B hτ0 hcq0 (hcq1.trans hc1) hΩ hSpos hK1
      (by rw [mul_assoc] at hK2 ⊢; exact hK2) hQ hK3 (hF q).hi hP0 hη0 hB
    obtain ⟨f, hf, ⟨h1, h2, h3, h4⟩, h5⟩ := F.exists_of_prob_pos
      (lt_of_lt_of_le (by positivity) hkeep)
    obtain ⟨hfv, hfb⟩ := (hF q).visF f hf
    refine ⟨S ∩ f.1, A ∪ f.2, inter_subset_left.trans hSS,
      (hvis.mono subset_union_left).inter (hfv.mono subset_union_right), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      have : #A₀ + q * b + b = #A₀ + (q + 1) * b := by ring
      omega
    · rw [prod_range_succ]
      calc (∏ l ∈ range q, k * (d * us l / n)) * (k * τ) * #S₀ =
            k * τ * ((∏ l ∈ range q, k * (d * us l / n)) * #S₀) := by ring
        _ ≤ keepC cq * τ * #S := by gcongr
        _ ≤ #(S ∩ f.1) := h1
    · rw [prod_range_succ]
      calc (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S := h2
        _ ≤ 3 * τ * ((∏ l ∈ range q, 3 * (d * us l / n)) * #S₀) := by gcongr
        _ = (∏ l ∈ range q, 3 * (d * us l / n)) * (3 * τ) * #S₀ := by ring
    · calc nu G (S ∩ f.1) ≤ Q / keepC cq * nu G S := h4
        _ ≤ Q / k * nu G S :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hQ hk0 hkq) (hnu0 S)
        _ ≤ Q / k * ((Q / k) ^ q * nu G S₀) := mul_le_mul_of_nonneg_left hnu (div_nonneg hQ hk0.le)
        _ = (Q / k) ^ (q + 1) * nu G S₀ := by ring
    · refine h5.trans ?_
      have : 2 * P * η / keepC cq ^ 2 ≤ 2 * P * η / k ^ 2 := by gcongr
      calc 2 * P * η / keepC cq ^ 2 * #(S ∩ f.1) ≤ 2 * P * η / k ^ 2 * #(S ∩ f.1) := by gcongr
        _ = (2 * P / k ^ 2) ^ (q + 1) * η₀ * #(S ∩ f.1) := by rw [hη]; ring
    · rw [cseq_succ]; exact h3

end WLUpper
