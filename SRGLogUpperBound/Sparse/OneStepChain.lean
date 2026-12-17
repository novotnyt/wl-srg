/-
# The set `V` for the one-step sample: the chain

`GoodV B v W`: `v ≤ |W| ≤ 4v`, `e(W,W) ≤ mv` and `|W ∩ B| ≤ |W|/2` (the hypotheses of Lemma 10.9
on the fixed set).

`oneVStep` passes from a good set at scale `v` to one at scale `t = fκτⁱv`, `i ∈ {2, 3}`;
`oneChain` combines the first step from `V(G)` with the schedule (Lemma 8.6, window
`[τv*, v*]`, gain `f₀κτ²`, one extra intersection costing `1/τ`).
-/
import SRGLogUpperBound.Sparse.OneStepV

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- A good set at scale `v` for Lemma 10.9. -/
def GoodV (m : ℝ) (B : Finset V) (v : ℝ) (W : Finset V) : Prop :=
  v ≤ #W ∧ (#W : ℝ) ≤ 4 * v ∧ (eST G W W : ℝ) ≤ m * v ∧ (#(W ∩ B) : ℝ) ≤ #W / 2

/-- The constant in the density bound of `N(W)`. -/
noncomputable def nuK (C₀ : ℝ) : ℝ := (20 + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2))

section Step

variable [Nonempty V]

set_option maxHeartbeats 1000000 in
/-- **One step** from a good set at scale `v` to a good set at scale `t = f κ τⁱ v`. -/
theorem oneVStep (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V} {c c₁ P Q : ℝ}
    {b i : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcA : c ≤ finA c₁ C₀) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hP0 : 0 < P)
    (hQk : cseq c i ≤ Q) (hτ1 : d * u / n ≤ 1) (hi : 1 ≤ i)
    (W A₀ : Finset V) {v f t : ℝ} (hv : 0 < v) (hdv : d * v / n ≤ 1)
    (hW : GoodV G m (badSet G n d Ω) v W) (hA₀ : Vis G A₀ W)
    (ht : t = f * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ i * v)
    (hf : 16 * 3 ^ i ≤ f) (ht1 : 1 ≤ t)
    (h8 : 8 * f * ((d : ℝ) / n) ≤ cseq c i ^ i * (1 / (20 + 2 * C₀)))
    (hη : (2 * P / cseq c i ^ 2) ^ i * (4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * v / n))) ≤
      1 / 18)
    (hover : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c i * (d * u / n)) ^ (i - 1) *
      (1 / (20 + 2 * C₀) * (d * v)))) + 2 * (R * ((Q / cseq c i) ^ i *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))))) ≤ (cseq c i ^ 2 / 12) ^ 2)
    (hfail : 9 / t + 41 * R * ((Q / cseq c i) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) +
      81 / 4 * R * ((Q / cseq c i) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) * t / m ≤
        1 / 2) :
    ∃ W' A : Finset V, GoodV G m (badSet G n d Ω) t W' ∧ Vis G A W' ∧
      #A ≤ #A₀ + i * b + ⌈2 * f / (cseq c i ^ i * (1 / (20 + 2 * C₀)))⌉₊ := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  obtain ⟨hv1, hv2, he, hB⟩ := hW
  obtain ⟨g1, g2, g3, g4, g5⟩ := nbhdStart h hP hn hd hc₁ hc₁1 hΩ W hv hv1 hv2 he hdv hB
  have hK : (0 : ℝ) < 20 + 2 * C₀ := by linarith
  obtain ⟨W', A, w1, w2, w3, w4, w5, w6⟩ := unionVStep h hP hn hd hdn D hF hc hc1 hP0 hQk hτ1 hi
    (nbhdSet G W) A₀ (s₀ := d * v) (a₀ := 1 / (20 + 2 * C₀))
    (ν₀ := nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))
    (η₀ := 4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * v / n))) (f := f) (t := t)
    (by positivity) (by positivity) (by positivity) g1 g2 (le_trans (by gcongr) g3)
    g4 (by rw [nuK]; exact g5) hA₀.nbhdSet
    (by rw [ht]; field_simp) hf ht1 h8 hη hover hfail
  exact ⟨W', A, ⟨w1, w2, w3, w4⟩, w5, w6⟩

set_option maxHeartbeats 1000000 in
/-- **The first step** from `V(G)` (formal scale `n/d`) to a good set at scale `t = f d τⁱ`. -/
theorem oneVStart (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V} {c c₁ P Q : ℝ}
    {b i : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcc : c ≤ c₁) (hc₁ : 0 < c₁) (hΩ : c₁ * n ≤ #Ω) (hP0 : 0 < P)
    (hQk : cseq c i ≤ Q) (hτ1 : d * u / n ≤ 1) (hi : 1 ≤ i) {f t : ℝ}
    (ht : t = f * d * (d * u / n) ^ i)
    (hf : 16 * 3 ^ i ≤ f) (ht1 : 1 ≤ t)
    (h8 : 8 * f * ((d : ℝ) / n) ≤ cseq c i ^ i)
    (hη : (2 * P / cseq c i ^ 2) ^ i * (4 / (c₁ ^ 2 * m ^ 2)) ≤ 1 / 18)
    (hover : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c i * (d * u / n)) ^ (i - 1) * (1 * n))) +
      2 * (R * ((Q / cseq c i) ^ i * ((d : ℝ) / n)))) ≤ (cseq c i ^ 2 / 12) ^ 2)
    (hfail : 9 / t + 41 * R * ((Q / cseq c i) ^ i * ((d : ℝ) / n)) +
      81 / 4 * R * ((Q / cseq c i) ^ i * ((d : ℝ) / n)) * t / m ≤ 1 / 2) :
    ∃ W' A : Finset V, GoodV G m (badSet G n d Ω) t W' ∧ Vis G A W' ∧
      #A ≤ i * b + ⌈2 * f / (cseq c i ^ i * 1)⌉₊ := by
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨g1, g2, g3, g4⟩ := univStart (G := G) h hP hn hd hc₁ hΩ
  have hm0 : 0 < m := by linarith
  obtain ⟨W', A, w1, w2, w3, w4, w5, w6⟩ := unionVStep h hP hn hd hdn D hF hc hc1 hP0 hQk hτ1 hi
    univ ∅ (s₀ := n) (a₀ := 1) (ν₀ := (d : ℝ) / n) (η₀ := 4 / (c₁ ^ 2 * m ^ 2)) (f := f) (t := t)
    one_pos hnR (by positivity) (by rw [g1]; ring_nf; rfl) (by rw [g1]; linarith)
    (le_trans (by gcongr) g2) g3 (le_of_eq g4) vis_univ
    (by rw [ht]; field_simp) hf ht1 (by rw [mul_one]; exact h8) hη hover hfail
  refine ⟨W', A, ⟨w1, w2, w3, w4⟩, w5, ?_⟩
  simpa using w6

end Step

end WLUpper

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

section Chain

variable [Nonempty V]

set_option maxHeartbeats 2000000 in
/-- **One step inside the window `[τv*, v*]`**, with the numeric conditions in their worst
case (`N1`–`N5`). -/
theorem oneVStep' (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V} {c c₁ P Q vs : ℝ}
    {b i : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcA : c ≤ finA c₁ C₀) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω) (hP1 : 1 ≤ P)
    (hQk : cseq c 2 ≤ Q) (hτ1 : d * u / n ≤ 1) (hi : 2 ≤ i) (hi3 : i ≤ 3)
    (W A₀ : Finset V) {v f t : ℝ} (hv : d * u / n * vs ≤ v) (hvs : v ≤ vs)
    (hdvs : d * vs / n ≤ 1)
    (hW : GoodV G m (badSet G n d Ω) v W) (hA₀ : Vis G A₀ W)
    (ht : t = f * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ i * v) (htlo : d * u / n * vs ≤ t)
    (htvs : t ≤ vs) {f₀ : ℝ} (hf₀ : 432 ≤ f₀) (hf : f₀ ≤ f) (hf' : f ≤ Real.exp 1 * f₀)
    (N1 : 1 ≤ d * u / n * vs)
    (N2 : 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (N3 : (2 * P / cseq c 3 ^ 2) ^ 3 *
      (4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * (d * u / n * vs) / n))) ≤ 1 / 18)
    (N4 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * u / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * (d * u / n * vs))))) + 2 * (R * ((Q / cseq c 3) ^ 3 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (N5 : 9 / (d * u / n * vs) + 41 * R * ((Q / cseq c 3) ^ 3 *
      (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))) +
      81 / 4 * (R * nuK C₀ / m) * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n * vs) +
        (Q / cseq c 3) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 3 +
          (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 / m)) ≤ 1 / 2) :
    ∃ W' A : Finset V, GoodV G m (badSet G n d Ω) t W' ∧ Vis G A W' ∧
      #A ≤ #A₀ + 3 * b + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set k := cseq c 3 with hk
  set ki := cseq c i with hki
  have hk0 : 0 < k := cseq_pos hc 3
  have hkki : k ≤ ki := cseq_anti hc hc1 hi3
  have hki1 : ki ≤ 1 := (cseq_le hc hc1 i).trans hc1
  have hk1 : k ≤ 1 := hkki.trans hki1
  have hki0 : 0 < ki := cseq_pos hc i
  have hki2 : ki ≤ cseq c 2 := cseq_anti hc hc1 hi
  have hQki : ki ≤ Q := hki2.trans hQk
  have hQ0 : 0 < Q := lt_of_lt_of_le hki0 hQki
  have hQk1 : 1 ≤ Q / k := by rw [le_div_iff₀ hk0]; linarith
  have hQki1 : Q / ki ≤ Q / k := div_le_div_of_nonneg_left hQ0.le hk0 hkki
  set K₀ : ℝ := 20 + 2 * C₀ with hK₀
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; linarith
  have hK' : 1 ≤ nuK C₀ := by
    unfold nuK
    have : (1 : ℝ) ≤ (20 + 2 * C₀) ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
    nlinarith
  have hτvs0 : 0 < τ * vs := by linarith
  have hv0 : 0 < v := by linarith
  have hdv : d * v / n ≤ 1 := le_trans (by gcongr) hdvs
  have hdvlo : d * (τ * vs) / n ≤ d * v / n := by gcongr
  have hf0 : 0 < f := by linarith
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hτi : τ ^ i ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0.le hτ1 hi
  -- the conditions of `oneVStep`
  have c8 : 8 * f * ((d : ℝ) / n) ≤ ki ^ i * (1 / K₀) := by
    have h1 : k ^ 3 ≤ ki ^ i := by
      calc k ^ 3 ≤ k ^ i := pow_le_pow_of_le_one hk0.le hk1 hi3
        _ ≤ ki ^ i := by gcongr
    calc 8 * f * ((d : ℝ) / n) ≤ 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) := by gcongr
      _ ≤ k ^ 3 * (1 / K₀) := N2
      _ ≤ ki ^ i * (1 / K₀) := by gcongr
  have cη : (2 * P / ki ^ 2) ^ i * (4 * K₀ / (c₁ ^ 2 * m ^ 2 * (d * v / n))) ≤ 1 / 18 := by
    have hb1 : 1 ≤ 2 * P / ki ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ki ^ 2 ≤ 1 := pow_le_one₀ hki0.le hki1
      linarith
    have h1 : (2 * P / ki ^ 2) ^ i ≤ (2 * P / k ^ 2) ^ 3 := by
      calc (2 * P / ki ^ 2) ^ i ≤ (2 * P / ki ^ 2) ^ 3 := pow_le_pow_right₀ hb1 hi3
        _ ≤ (2 * P / k ^ 2) ^ 3 := by gcongr
    have h2 : 4 * K₀ / (c₁ ^ 2 * m ^ 2 * (d * v / n)) ≤
        4 * K₀ / (c₁ ^ 2 * m ^ 2 * (d * (τ * vs) / n)) := by gcongr
    refine le_trans ?_ N3
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have cover : P ^ 2 * (1 / ((d : ℝ) / n * ((ki * τ) ^ (i - 1) * (1 / K₀ * (d * v)))) +
      2 * (R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))))) ≤ (ki ^ 2 / 12) ^ 2 := by
    have h1 : (k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))) ≤
        (ki * τ) ^ (i - 1) * (1 / K₀ * (d * v)) := by
      have hkτ : k * τ ≤ 1 := by nlinarith
      have a1 : (k * τ) ^ 2 ≤ (k * τ) ^ (i - 1) :=
        pow_le_pow_of_le_one (by positivity) hkτ (by omega)
      have a2 : (k * τ) ^ (i - 1) ≤ (ki * τ) ^ (i - 1) := by gcongr
      have a3 : 1 / K₀ * (d * (τ * vs)) ≤ 1 / K₀ * (d * v) := by gcongr
      exact mul_le_mul (a1.trans a2) a3 (by positivity) (by positivity)
    have h2 : 1 / ((d : ℝ) / n * ((ki * τ) ^ (i - 1) * (1 / K₀ * (d * v)))) ≤
        1 / ((d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))))) := by
      gcongr
    have h3 : (Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v))) ≤
        (Q / k) ^ 3 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs)))) := by
      have a1 : (Q / ki) ^ i ≤ (Q / k) ^ 3 := by
        calc (Q / ki) ^ i ≤ (Q / k) ^ i := by gcongr
          _ ≤ (Q / k) ^ 3 := pow_le_pow_right₀ hQk1 hi3
      have a2 : nuK C₀ * ((d : ℝ) / n + 1 / (m * v)) ≤
          nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))) := by gcongr
      exact mul_le_mul a1 a2 (by positivity) (by positivity)
    have h4 : (k ^ 2 / 12) ^ 2 ≤ (ki ^ 2 / 12) ^ 2 := by gcongr
    refine le_trans ?_ (N4.trans h4)
    gcongr
  have cfail : 9 / t + 41 * R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) +
      81 / 4 * R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) * t / m ≤ 1 / 2 := by
    have a1 : 9 / t ≤ 9 / (τ * vs) := by gcongr
    have hQi : (Q / ki) ^ i ≤ (Q / k) ^ 3 := by
      calc (Q / ki) ^ i ≤ (Q / k) ^ i := by gcongr
        _ ≤ (Q / k) ^ 3 := pow_le_pow_right₀ hQk1 hi3
    have a2 : 41 * R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) ≤
        41 * R * ((Q / k) ^ 3 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))))) := by
      gcongr
    -- the last term
    have htmv : t / (m * v) ≤ Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 2 / m) := by
      rw [ht, div_le_iff₀ (by positivity)]
      calc f * ((d : ℝ) ^ 2 / n) * τ ^ i * v ≤ (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n) * τ ^ 2 * v := by
            gcongr
        _ = Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 2 / m) * (m * v) := by field_simp
    have hlast : (Q / ki) ^ i * ((d : ℝ) / n * t + t / (m * v)) ≤
        (Q / k) ^ 2 * ((d : ℝ) / n * vs) + (Q / k) ^ 3 * (Real.exp 1 * f₀) *
          ((d : ℝ) ^ 2 / n * τ ^ 3 + (d : ℝ) ^ 2 / n * τ ^ 2 / m) := by
      have hA : 0 ≤ (d : ℝ) ^ 2 / n * τ ^ 3 := by positivity
      have hB : 0 ≤ (d : ℝ) ^ 2 / n * τ ^ 2 / m := by positivity
      have ht0 : 0 ≤ t := by linarith
      have hdt : 0 ≤ (d : ℝ) / n * t := by positivity
      rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
      · have b1 : (Q / ki) ^ 2 ≤ (Q / k) ^ 2 := by gcongr
        have b2 : (Q / k) ^ 2 ≤ (Q / k) ^ 3 := pow_le_pow_right₀ hQk1 (by norm_num)
        have b3 : (d : ℝ) / n * t ≤ (d : ℝ) / n * vs := by gcongr
        calc (Q / ki) ^ 2 * ((d : ℝ) / n * t + t / (m * v)) ≤
              (Q / k) ^ 2 * ((d : ℝ) / n * vs + Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 2 / m)) := by
              gcongr
          _ = (Q / k) ^ 2 * ((d : ℝ) / n * vs) +
                (Q / k) ^ 2 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * τ ^ 2 / m) := by ring
          _ ≤ (Q / k) ^ 2 * ((d : ℝ) / n * vs) + (Q / k) ^ 3 * (Real.exp 1 * f₀) *
                ((d : ℝ) ^ 2 / n * τ ^ 3 + (d : ℝ) ^ 2 / n * τ ^ 2 / m) := by
              gcongr
              linarith
      · have b1 : (Q / ki) ^ 3 ≤ (Q / k) ^ 3 := by gcongr
        have b3 : (d : ℝ) / n * t ≤ Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 3) := by
          rw [ht]
          calc (d : ℝ) / n * (f * ((d : ℝ) ^ 2 / n) * τ ^ 3 * v) =
                f * ((d : ℝ) ^ 2 / n * τ ^ 3) * (d * v / n) := by ring
            _ ≤ Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 3) * 1 := by gcongr
            _ = _ := mul_one _
        have hvs0 : 0 < vs := by linarith
        have hQ2 : 0 ≤ (Q / k) ^ 2 * ((d : ℝ) / n * vs) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) hvs0.le)
        calc (Q / ki) ^ 3 * ((d : ℝ) / n * t + t / (m * v)) ≤
              (Q / k) ^ 3 * (Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 3) +
                Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n * τ ^ 2 / m)) := by
              gcongr
          _ = (Q / k) ^ 3 * (Real.exp 1 * f₀) *
                ((d : ℝ) ^ 2 / n * τ ^ 3 + (d : ℝ) ^ 2 / n * τ ^ 2 / m) := by ring
          _ ≤ _ := by linarith
    have a3 : 81 / 4 * R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) * t / m ≤
        81 / 4 * (R * nuK C₀ / m) * ((Q / k) ^ 2 * ((d : ℝ) / n * vs) +
          (Q / k) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * τ ^ 3 +
            (d : ℝ) ^ 2 / n * τ ^ 2 / m)) := by
      have e : 81 / 4 * R * ((Q / ki) ^ i * (nuK C₀ * ((d : ℝ) / n + 1 / (m * v)))) * t / m =
          81 / 4 * (R * nuK C₀ / m) * ((Q / ki) ^ i * ((d : ℝ) / n * t + t / (m * v))) := by
        field_simp
      rw [e]
      gcongr
    linarith
  obtain ⟨W', A, hg, hvis, hA⟩ := oneVStep h hP hn hd hdn D hF hc hc1 hcA hc₁ hc₁1 hΩ
    (by linarith) hQki hτ1 (by omega) W A₀ hv0 hdv hW hA₀ ht (by
      have : (16 : ℝ) * 3 ^ i ≤ 16 * 3 ^ 3 := by gcongr; norm_num
      linarith) (by linarith) c8 cη cover cfail
  refine ⟨W', A, hg, hvis, ?_⟩
  have h1 : ⌈2 * f / (ki ^ i * (1 / K₀))⌉₊ ≤
      ⌈2 * (Real.exp 1 * f₀) / (k ^ 3 * (1 / K₀))⌉₊ := by
    refine Nat.ceil_mono ?_
    have h1 : k ^ 3 ≤ ki ^ i := by
      calc k ^ 3 ≤ k ^ i := pow_le_pow_of_le_one hk0.le hk1 hi3
        _ ≤ ki ^ i := by gcongr
    gcongr
  have h2 : i * b ≤ 3 * b := Nat.mul_le_mul_right _ hi3
  calc #A ≤ #A₀ + i * b + ⌈2 * f / (ki ^ i * (1 / K₀))⌉₊ := hA
    _ ≤ #A₀ + 3 * b + ⌈2 * (Real.exp 1 * f₀) / (k ^ 3 * (1 / K₀))⌉₊ := by omega

set_option maxHeartbeats 2000000 in
/-- The first step of the chain, from `V(G)` to the scale `f₀ d τ³`. -/
theorem oneChain_start (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V} {c c₁ P Q vs : ℝ}
    {b : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (_hcA : c ≤ finA c₁ C₀) (hcc : c ≤ c₁) (hc₁ : 0 < c₁) (_hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω)
    (hP1 : 1 ≤ P) (hQk : cseq c 2 ≤ Q) (hτ1 : d * u / n ≤ 1) (hdvs : d * vs / n ≤ 1)
    {f₀ : ℝ} (hf₀ : 432 ≤ f₀) (_hβ : 1 < f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 2)
    (_hI : Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 3 < 1)
    (hst1 : d * u / n * vs ≤ f₀ * d * (d * u / n) ^ 3) (hst2 : f₀ * d * (d * u / n) ^ 3 ≤ vs)
    (N1 : 1 ≤ d * u / n * vs)
    (N2 : 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (N3 : (2 * P / cseq c 3 ^ 2) ^ 3 *
      (4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * (d * u / n * vs) / n))) ≤ 1 / 18)
    (N4 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * u / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * (d * u / n * vs))))) + 2 * (R * ((Q / cseq c 3) ^ 3 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (N5 : 9 / (d * u / n * vs) + 41 * R * ((Q / cseq c 3) ^ 3 *
      (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))) +
      81 / 4 * (R * nuK C₀ / m) * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n * vs) +
        (Q / cseq c 3) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 3 +
          (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 / m)) ≤ 1 / 2) :
    ∃ W A : Finset V, GoodV G m (badSet G n d Ω) (f₀ * d * (d * u / n) ^ 3) W ∧ Vis G A W ∧
      #A ≤ 3 * b + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set κ : ℝ := (d : ℝ) ^ 2 / n with hκ
  have hκ0 : 0 < κ := by positivity
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  set K₀ : ℝ := 20 + 2 * C₀ with hK₀
  have hK₀1 : 1 ≤ K₀ := by rw [hK₀]; linarith
  have hK' : 1 ≤ nuK C₀ := by
    unfold nuK
    have : (1 : ℝ) ≤ (20 + 2 * C₀) ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ 2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2) := by nlinarith
    nlinarith
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hvs0 : 0 < vs := by
    by_contra hc'; push Not at hc'
    have : τ * vs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ0.le hc'
    linarith
  have hQk3 : k ≤ Q := (cseq_anti hc hc1 (by norm_num : 2 ≤ 3)).trans hQk
  have hQ0 : 0 < Q := lt_of_lt_of_le hk0 hQk3
  have hQ3 : 0 ≤ (Q / k) ^ 3 := pow_nonneg (div_nonneg hQ0.le hk0.le) 3
  set t₁ : ℝ := f₀ * d * τ ^ 3 with ht₁
  have hdτvs : d * (τ * vs) / n ≤ 1 := by
    calc d * (τ * vs) / n = τ * (d * vs / n) := by ring
      _ ≤ 1 * 1 := mul_le_mul hτ1 hdvs (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hdτvs0 : 0 < d * (τ * vs) / n := div_pos (mul_pos hdR (mul_pos hτ0 hvs0)) hnR
  have hK1 : 1 / K₀ ≤ 1 := by rw [div_le_one (by linarith)]; exact hK₀1
  have hdn1 : (d : ℝ) / n ≤ nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))) := by
    have : 0 ≤ 1 / (m * (τ * vs)) := div_nonneg zero_le_one (mul_nonneg hm0.le (by positivity))
    calc (d : ℝ) / n = 1 * ((d : ℝ) / n + 0) := by ring
      _ ≤ nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))) := by gcongr
  have hf₀0 : 0 ≤ f₀ := by linarith
  have hef : f₀ ≤ Real.exp 1 * f₀ := le_mul_of_one_le_left hf₀0 he1
  obtain ⟨W₁, A₁, hW₁, hV₁, hA₁⟩ := oneVStart h hP hn hd hdn D hF hc hc1 hcc hc₁ hΩ
    (by linarith) hQk3 hτ1 (by norm_num : 1 ≤ 3) (f := f₀) (t := t₁) ht₁
    (by norm_num; linarith) (by linarith)
    (by
      calc 8 * f₀ * ((d : ℝ) / n) ≤ 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) := by
            gcongr
        _ ≤ k ^ 3 * (1 / K₀) := N2
        _ ≤ k ^ 3 := by
            have : 0 ≤ k ^ 3 := by positivity
            nlinarith)
    (by
      refine le_trans ?_ N3
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
      calc c₁ ^ 2 * m ^ 2 * (d * (τ * vs) / n) ≤ c₁ ^ 2 * m ^ 2 * 1 := by gcongr
        _ = c₁ ^ 2 * m ^ 2 := mul_one _)
    (by
      refine le_trans ?_ N4
      have e1 : (d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs)))) ≤
          (d : ℝ) / n * ((k * τ) ^ (3 - 1) * (1 * n)) := by
        have : 1 / K₀ * (d * (τ * vs)) ≤ 1 * n := by
          rw [div_le_one hnR] at hdτvs
          have : 0 ≤ d * (τ * vs) := by positivity
          nlinarith
        simp only [show 3 - 1 = 2 from rfl]
        gcongr
      have e0 : 0 < (d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs)))) := by
        have : 0 < d * (τ * vs) := mul_pos hdR (mul_pos hτ0 hvs0)
        positivity
      have e2 : 1 / ((d : ℝ) / n * ((k * τ) ^ (3 - 1) * (1 * n))) ≤
          1 / ((d : ℝ) / n * ((k * τ) ^ 2 * (1 / K₀ * (d * (τ * vs))))) :=
        one_div_le_one_div_of_le e0 e1
      have e3 : R * ((Q / k) ^ 3 * ((d : ℝ) / n)) ≤
          R * ((Q / k) ^ 3 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn1 hQ3) hR
      gcongr)
    (by
      refine le_trans ?_ N5
      have a1 : 9 / t₁ ≤ 9 / (τ * vs) := by gcongr
      have a2 : 41 * R * ((Q / k) ^ 3 * ((d : ℝ) / n)) ≤
          41 * R * ((Q / k) ^ 3 * (nuK C₀ * ((d : ℝ) / n + 1 / (m * (τ * vs))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdn1 hQ3) (by positivity)
      have a3 : 81 / 4 * R * ((Q / k) ^ 3 * ((d : ℝ) / n)) * t₁ / m ≤
          81 / 4 * (R * nuK C₀ / m) * ((Q / k) ^ 2 * ((d : ℝ) / n * vs) +
            (Q / k) ^ 3 * (Real.exp 1 * f₀) * (κ * τ ^ 3 + κ * τ ^ 2 / m)) := by
        have e : 81 / 4 * R * ((Q / k) ^ 3 * ((d : ℝ) / n)) * t₁ / m =
            81 / 4 * (R / m) * ((Q / k) ^ 3 * (f₀ * (κ * τ ^ 3))) := by
          rw [ht₁, hκ]; field_simp
        rw [e]
        have b1 : R / m ≤ R * nuK C₀ / m := by
          gcongr; nlinarith
        have c1 : 0 ≤ (Q / k) ^ 2 * ((d : ℝ) / n * vs) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity) hvs0.le)
        have c3 : f₀ * (κ * τ ^ 3) ≤ Real.exp 1 * f₀ * (κ * τ ^ 3 + κ * τ ^ 2 / m) := by
          have h1 : 0 ≤ κ * τ ^ 2 / m := by positivity
          have h2 : 0 ≤ κ * τ ^ 3 := by positivity
          calc f₀ * (κ * τ ^ 3) ≤ Real.exp 1 * f₀ * (κ * τ ^ 3) :=
                mul_le_mul_of_nonneg_right hef h2
            _ ≤ Real.exp 1 * f₀ * (κ * τ ^ 3 + κ * τ ^ 2 / m) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have c2 : (Q / k) ^ 3 * (f₀ * (κ * τ ^ 3)) ≤
            (Q / k) ^ 3 * (Real.exp 1 * f₀) * (κ * τ ^ 3 + κ * τ ^ 2 / m) := by
          calc (Q / k) ^ 3 * (f₀ * (κ * τ ^ 3)) ≤
                (Q / k) ^ 3 * (Real.exp 1 * f₀ * (κ * τ ^ 3 + κ * τ ^ 2 / m)) :=
                mul_le_mul_of_nonneg_left c3 hQ3
            _ = _ := by ring
        have b2 : (Q / k) ^ 3 * (f₀ * (κ * τ ^ 3)) ≤ (Q / k) ^ 2 * ((d : ℝ) / n * vs) +
            (Q / k) ^ 3 * (Real.exp 1 * f₀) * (κ * τ ^ 3 + κ * τ ^ 2 / m) := by linarith
        have b0 : 0 ≤ (Q / k) ^ 3 * (f₀ * (κ * τ ^ 3)) := mul_nonneg hQ3 (by positivity)
        calc 81 / 4 * (R / m) * ((Q / k) ^ 3 * (f₀ * (κ * τ ^ 3))) ≤
              81 / 4 * (R * nuK C₀ / m) * ((Q / k) ^ 3 * (f₀ * (κ * τ ^ 3))) := by gcongr
          _ ≤ _ := by gcongr
      linarith)
  refine ⟨W₁, A₁, hW₁, hV₁, hA₁.trans (Nat.add_le_add_left (Nat.ceil_mono ?_) _)⟩
  rw [mul_one]
  show 2 * f₀ / k ^ 3 ≤ 2 * (Real.exp 1 * f₀) / (k ^ 3 * (1 / K₀))
  have hkK : k ^ 3 * (1 / K₀) ≤ k ^ 3 := by
    have : 0 ≤ k ^ 3 := by positivity
    nlinarith
  calc 2 * f₀ / k ^ 3 ≤ 2 * (Real.exp 1 * f₀) / k ^ 3 := by gcongr
    _ ≤ 2 * (Real.exp 1 * f₀) / (k ^ 3 * (1 / K₀)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hkK

set_option maxHeartbeats 2000000 in
/-- **The chain** for the one-step sample: a good set at the target scale `v*` with
`O(log(1/τ))` steps of `O(1)` defining vertices each. -/
theorem oneChain (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω : Finset V} {c c₁ P Q vs : ℝ}
    {b : ℕ} (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcA : c ≤ finA c₁ C₀) (hcc : c ≤ c₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω)
    (hP1 : 1 ≤ P) (hQk : cseq c 2 ≤ Q) (hτ1 : d * u / n ≤ 1) (hdvs : d * vs / n ≤ 1)
    {f₀ : ℝ} (hf₀ : 432 ≤ f₀) (hβ : 1 < f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 2)
    (hI : Real.exp 1 * f₀ * ((d : ℝ) ^ 2 / n) * (d * u / n) ^ 3 < 1)
    (hst1 : d * u / n * vs ≤ f₀ * d * (d * u / n) ^ 3) (hst2 : f₀ * d * (d * u / n) ^ 3 ≤ vs)
    (N1 : 1 ≤ d * u / n * vs)
    (N2 : 8 * (Real.exp 1 * f₀) * ((d : ℝ) / n) ≤ cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))
    (N3 : (2 * P / cseq c 3 ^ 2) ^ 3 *
      (4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * (d * u / n * vs) / n))) ≤ 1 / 18)
    (N4 : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c 3 * (d * u / n)) ^ 2 *
      (1 / (20 + 2 * C₀) * (d * (d * u / n * vs))))) + 2 * (R * ((Q / cseq c 3) ^ 3 *
        (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))))) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (N5 : 9 / (d * u / n * vs) + 41 * R * ((Q / cseq c 3) ^ 3 *
      (nuK C₀ * ((d : ℝ) / n + 1 / (m * (d * u / n * vs))))) +
      81 / 4 * (R * nuK C₀ / m) * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n * vs) +
        (Q / cseq c 3) ^ 3 * (Real.exp 1 * f₀) * ((d : ℝ) ^ 2 / n * (d * u / n) ^ 3 +
          (d : ℝ) ^ 2 / n * (d * u / n) ^ 2 / m)) ≤ 1 / 2) :
    ∃ W A : Finset V, GoodV G m (badSet G n d Ω) vs W ∧ Vis G A W ∧
      (#A : ℝ) ≤ (-Real.log (d * u / n) + 2) *
        (3 * b + ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊) := by
  obtain ⟨W₁, A₁, hW₁, hV₁, hA₁⟩ := oneChain_start h hP hn hd hdn D hF hc hc1 hcA hcc hc₁ hc₁1 hΩ
    hP1 hQk hτ1 hdvs hf₀ hβ hI hst1 hst2 N1 N2 N3 N4 N5
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu := hF.u_pos
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = d * u / n := ⟨_, rfl⟩
  rw [← hτdef] at hτ1 hβ hI hst1 hst2 N1 N3 N4 N5 hW₁ ⊢
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hκ] at hβ hI N5
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨hm, hhm⟩ : ∃ hm : ℕ,
      hm = ⌈2 * (Real.exp 1 * f₀) / (cseq c 3 ^ 3 * (1 / (20 + 2 * C₀)))⌉₊ := ⟨_, rfl⟩
  rw [← hhm] at hA₁ ⊢
  have hvs0 : 0 < vs := by
    by_contra hc'; push Not at hc'
    have : τ * vs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ0.le hc'
    linarith
  -- `τ < 1`
  have hτlt : τ < 1 := by
    by_contra hc'; push Not at hc'
    have : τ ^ 2 ≤ τ ^ 3 := pow_le_pow_right₀ hc' (by norm_num)
    have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h1 : f₀ * κ * τ ^ 2 ≤ Real.exp 1 * f₀ * κ * τ ^ 3 := by
      have a : f₀ * κ * τ ^ 2 ≤ f₀ * κ * τ ^ 3 := by gcongr
      have b : 0 ≤ f₀ * κ * τ ^ 3 := by positivity
      nlinarith
    linarith
  -- the schedule
  obtain ⟨Ls, hLs⟩ : ∃ Ls : ℝ, Ls = -Real.log τ := ⟨_, rfl⟩
  have hℓ : 0 < Ls := by rw [hLs]; have := Real.log_neg hτ0 hτlt; linarith
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = Real.log (f₀ * κ * τ ^ 2) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; exact Real.log_pos hβ
  have hβI : β + 1 < (1 : ℕ) * Ls := by
    rw [Nat.cast_one, one_mul, hβdef, hLs]
    have h1 : Real.log (f₀ * κ * τ ^ 2) + 1 = Real.log (Real.exp 1 * f₀ * κ * τ ^ 2) := by
      rw [show Real.exp 1 * f₀ * κ * τ ^ 2 = Real.exp 1 * (f₀ * κ * τ ^ 2) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
    have h2 : Real.exp 1 * f₀ * κ * τ ^ 2 < τ⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hτ0]
      calc Real.exp 1 * f₀ * κ * τ ^ 2 * τ = Real.exp 1 * f₀ * κ * τ ^ 3 := by ring
        _ < 1 := hI
    rw [h1, ← Real.log_inv]
    exact Real.log_lt_log (by positivity) h2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.log (τ * vs) := ⟨_, rfl⟩
  have haℓ : a + Ls = Real.log vs := by
    rw [ha, hLs, Real.log_mul hτ0.ne' hvs0.ne']; ring
  have hx₀ : a ≤ Real.log (f₀ * d * τ ^ 3) := by
    rw [ha]; exact Real.log_le_log (by positivity) hst1
  have hx₀' : Real.log (f₀ * d * τ ^ 3) ≤ a + Ls := by
    rw [haℓ]; exact Real.log_le_log (by positivity) hst2
  have hy : a ≤ Real.log vs := by linarith
  obtain ⟨N, φ, is, x, -, hN1, hNle, hφ0, hφ1, hx0, hxN, his, hstep, hwin⟩ :=
    schedule 0 hβ0 hℓ hβI hx₀ hx₀' hy haℓ.symm.le
  -- the window in multiplicative form
  have hwin' : ∀ r, τ * vs ≤ Real.exp (x r) ∧ Real.exp (x r) ≤ vs := by
    intro r
    obtain ⟨w1, w2⟩ := hwin r
    constructor
    · calc τ * vs = Real.exp a := by rw [ha, Real.exp_log (by positivity)]
        _ ≤ Real.exp (x r) := Real.exp_le_exp.2 w1
    · calc Real.exp (x r) ≤ Real.exp (a + Ls) := Real.exp_le_exp.2 w2
        _ = vs := by rw [haℓ, Real.exp_log hvs0]
  have hmult : ∀ r, Real.exp (x (r + 1)) =
      (f₀ * Real.exp φ) * κ * τ ^ (2 + is r) * Real.exp (x r) := by
    intro r
    rw [hstep r, Real.exp_sub, Real.exp_add, Real.exp_add, hβdef, Real.exp_log (by positivity)]
    have : Real.exp ((is r : ℝ) * Ls) = (τ ^ (is r))⁻¹ := by
      rw [Real.exp_nat_mul, hLs, Real.exp_neg, Real.exp_log hτ0, inv_pow]
    rw [this, pow_add]
    field_simp
  have hf1 : f₀ ≤ f₀ * Real.exp φ :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp hφ0)
  have hf2 : f₀ * Real.exp φ ≤ Real.exp 1 * f₀ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hφ1) (by linarith)
  -- the induction
  have key : ∀ r, r ≤ N → ∃ W A : Finset V, GoodV G m (badSet G n d Ω) (Real.exp (x r)) W ∧
      Vis G A W ∧ #A ≤ (r + 1) * (3 * b + hm) := by
    intro r hr
    induction r with
    | zero =>
      rw [hx0, Real.exp_log (by positivity)]
      exact ⟨W₁, A₁, hW₁, hV₁, by simpa using hA₁⟩
    | succ r ih =>
      obtain ⟨W, A, hW, hV, hA⟩ := ih (by omega)
      have hir : is r ≤ 1 := his r
      have ht := hmult r
      rw [hκ, hτdef] at ht
      obtain ⟨W', A', hW', hV', hA'⟩ := oneVStep' h hP hn hd hdn D hF hc hc1 hcA hc₁ hc₁1 hΩ
        hP1 hQk (by rw [← hτdef]; exact hτ1) (i := 2 + is r) (by omega) (by omega) W A
        (by rw [← hτdef]; exact (hwin' r).1) (hwin' r).2 hdvs hW hV
        (f := f₀ * Real.exp φ) ht (by rw [← hτdef]; exact (hwin' (r + 1)).1)
        (hwin' (r + 1)).2 hf₀ hf1 hf2 (by rw [← hτdef]; exact N1) N2 (by rw [← hτdef]; exact N3)
        (by rw [← hτdef]; exact N4) (by rw [← hτdef, ← hκ]; exact N5)
      refine ⟨W', A', hW', hV', ?_⟩
      rw [← hhm] at hA'
      have : (r + 1 + 1) * (3 * b + hm) = (r + 1) * (3 * b + hm) + (3 * b + hm) := by ring
      omega
  obtain ⟨W, A, hW, hV, hA⟩ := key N le_rfl
  rw [hxN, Real.exp_log hvs0] at hW
  refine ⟨W, A, hW, hV, ?_⟩
  have h1 : (#A : ℝ) ≤ (N + 1) * (3 * b + hm) := by exact_mod_cast hA
  refine h1.trans ?_
  have h2 : (N : ℝ) + 1 ≤ -Real.log τ + 2 := by
    have : (N : ℝ) ≤ Ls + 1 + (0 : ℕ) := hNle
    rw [hLs] at this; push_cast at this; linarith
  gcongr

end Chain

end WLUpper
