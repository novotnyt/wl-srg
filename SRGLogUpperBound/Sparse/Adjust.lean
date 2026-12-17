/-
# Lemma 10.7 (adjusting sizes), by existence

From a fixed set `S` and a factor `F = N(U)` with `τ|S| ≤ v'/3`, pieces `S' ∩ F` (`S'` the part
of `S` not covered so far) are added until the union `W` has at least `2v'` vertices. Each piece
is chosen with the conclusions of Lemma 10.6, the control of the bad set, and two Markov bounds
on its edges to `S` and to the pieces so far. After at most `R₀ = ⌈2v'/δ₀⌉` rounds
(`δ₀ = k'τ|S|/2`, `k' = keepC(c/2)`): `2v' ≤ |W| ≤ 3v'`, `|W ∩ B| ≤ η'|W|` and
`e(W,W) ≤ (R₀²M²P² + 36R₀Q/k') τ² e(S,S)` with `M = 8/k'`.
-/
import SRGLogUpperBound.Sparse.FinalFactor

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- A nonnegative variable with mean at most `A` exceeds `MA` with probability at most `1/M`. -/
theorem FDist.prob_gt_mul_le {α : Type*} [Fintype α] (D : FDist α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {A M : ℝ} (hM : 0 < M) (hA : D.exp f ≤ A) :
    D.prob (fun a => M * A < f a) ≤ 1 / M := by
  classical
  by_cases hA0 : 0 < A
  · refine (D.markov' (fun a _ => hf a) (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hM]
    nlinarith
  · push Not at hA0
    have hE0 : 0 ≤ D.exp f := D.exp_nonneg fun a _ => hf a
    have hA00 : A = 0 := le_antisymm hA0 (hE0.trans hA)
    have hz : D.prob (fun a => M * A < f a) = 0 := by
      refine FDist.prob_eq_zero_of_allSupp fun a ha hlt => ?_
      have hpos : 0 < D.exp f := by
        have h1 : D.w a * f a ≤ D.exp f := by
          unfold FDist.exp
          exact single_le_sum (f := fun b => D.w b * f b)
            (fun b _ => mul_nonneg (D.nonneg b) (hf b)) (mem_univ a)
        have h2 : 0 < f a := by rw [hA00, mul_zero] at hlt; exact hlt
        nlinarith
      linarith
    rw [hz]; positivity

omit [Fintype V] in
/-- `𝔼 e(S ∩ X, T) ≤ p e(S, T)` if `Pr(x ∈ X) ≤ p` for all `x`. -/
theorem exp_eST_left_le {Ω : Type*} [Fintype Ω] (D : FDist Ω) (X : Ω → Finset V) {p : ℝ}
    (hp : ∀ x, D.prob (fun ω => x ∈ X ω) ≤ p) (S T : Finset V) :
    D.exp (fun ω => (eST G (S ∩ X ω) T : ℝ)) ≤ p * eST G S T := by
  classical
  have e1 : ∀ ω, (eST G (S ∩ X ω) T : ℝ) =
      ∑ z ∈ S, (if z ∈ X ω then (1 : ℝ) else 0) * ∑ w ∈ T, (if G.Adj z w then 1 else 0) := by
    intro ω
    rw [eST_eq_sum₂, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  simp_rw [e1]
  rw [FDist.exp_sum]
  simp_rw [FDist.exp_mul_right, ← FDist.prob_eq_exp]
  rw [eST_eq_sum₂, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h0 : 0 ≤ ∑ w ∈ T, (if G.Adj z w then (1 : ℝ) else 0) :=
    sum_nonneg fun w _ => by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right (hp z) h0

omit [Fintype V] in
theorem eST_union_right_le (S A B : Finset V) : eST G S (A ∪ B) ≤ eST G S A + eST G S B := by
  unfold eST
  rw [product_union, filter_union]
  exact card_union_le _ _

omit [Fintype V] in
theorem card_inter_union_disj {A B C : Finset V} (h : Disjoint A B) :
    #((A ∪ B) ∩ C) = #(A ∩ C) + #(B ∩ C) := by
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left h)

section Round

variable [Nonempty V]

open Classical in
set_option maxHeartbeats 4000000 in
/-- **One round of the adjustment**: a piece `p = (S \ W) ∩ F` with
`k'τ|S|/2 ≤ |p| ≤ 3τ|S|`, `|p ∩ B| ≤ (4Pη/k'²)|p|`, `e(p,p) ≤ 36(Q/k')τ²e(S,S)`,
`e(p,S) ≤ MPτ e(S,S)` and `e(p,W) ≤ MPτ e(S,W)`, `M = 8/k'`, `k' = keepC(c/2)`. -/
theorem adjustRound (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {D : FDist (St V)} {u : ℝ} {Ω B : Finset V} {c P Q η X Y v' : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1) (hP0 : 0 < P) (hQ : 0 ≤ Q)
    (hη : 0 < η) (S W : Finset V) (hWS : W ⊆ S) (hW2 : (#W : ℝ) < 2 * v')
    (hS : 0 < #S) (hSΩ : c * #S ≤ #(S ∩ Ω)) (hSB : (#(S ∩ B) : ℝ) ≤ η * #S)
    (hv4 : 4 * v' ≤ c * #S) (hX : 0 < X) (hSX : 2 * X ≤ (d : ℝ) / n * #S) (hY0 : 0 ≤ Y)
    (hSY : 4 * (R * nu G S) ≤ Y) (hover : P ^ 2 * (1 / X + 2 * Y) ≤ ((c / 2) ^ 2 / 12) ^ 2) :
    ∃ f : St V, Vis G f.2 f.1 ∧ #f.2 ≤ b ∧
      keepC (c / 2) * (d * u / n) * #S / 2 ≤ #((S \ W) ∩ f.1) ∧
      (#((S \ W) ∩ f.1) : ℝ) ≤ 3 * (d * u / n) * #S ∧
      (#((S \ W) ∩ f.1 ∩ B) : ℝ) ≤ 2 * P * (2 * η) / keepC (c / 2) ^ 2 * #((S \ W) ∩ f.1) ∧
      (eST G ((S \ W) ∩ f.1) ((S \ W) ∩ f.1) : ℝ) ≤
        36 * (Q / keepC (c / 2)) * (d * u / n) ^ 2 * eST G S S ∧
      (eST G ((S \ W) ∩ f.1) S : ℝ) ≤ 8 / keepC (c / 2) * P * (d * u / n) * eST G S S ∧
      (eST G ((S \ W) ∩ f.1) W : ℝ) ≤ 8 / keepC (c / 2) * P * (d * u / n) * eST G S W := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set F := D.map (nbhdPair G) with hFdef
  set k' := keepC (c / 2) with hk'
  have hk'0 : 0 < k' := keepC_pos (by linarith)
  set M : ℝ := 8 / k' with hM
  have hM0 : 0 < M := by positivity
  have hSR : (0 : ℝ) < #S := by exact_mod_cast hS
  set S' := S \ W with hS'
  have hcardS' : (#S' : ℝ) = #S - #W := by
    rw [hS', card_sdiff_of_subset hWS]; push_cast [card_le_card hWS]; ring
  have hv0 : 0 ≤ v' := by
    have : 0 ≤ (#W : ℝ) := Nat.cast_nonneg _
    by_contra hc'; push Not at hc'; linarith
  have hS'half : (#S : ℝ) / 2 ≤ #S' := by
    rw [hcardS']
    have : c * #S ≤ #S := by nlinarith
    linarith
  have hS'pos : 0 < #S' := by
    have : (0 : ℝ) < #S' := lt_of_lt_of_le (by positivity) hS'half
    exact_mod_cast this
  have hS'Ω : c / 2 * #S' ≤ #(S' ∩ Ω) := by
    have h1 : S ∩ Ω ⊆ (S' ∩ Ω) ∪ W := by
      intro x hx
      simp only [mem_inter, mem_union, hS', mem_sdiff] at hx ⊢
      tauto
    have h2 : (#(S ∩ Ω) : ℝ) ≤ #(S' ∩ Ω) + #W := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    have h3 : (#S' : ℝ) ≤ #S := by exact_mod_cast card_le_card sdiff_subset
    nlinarith
  have hS'B : (#(S' ∩ B) : ℝ) ≤ 2 * η * #S' := by
    have : (#(S' ∩ B) : ℝ) ≤ #(S ∩ B) := by
      exact_mod_cast card_le_card (inter_subset_inter_right sdiff_subset)
    nlinarith
  have hS'X : X ≤ (d : ℝ) / n * #S' := by
    have : (d : ℝ) / n * (#S / 2) ≤ (d : ℝ) / n * #S' := by gcongr
    nlinarith
  have hνS' : nu G S' ≤ 4 * nu G S := by
    unfold nu
    have he : (eST G S' S' : ℝ) ≤ eST G S S := by exact_mod_cast eST_mono sdiff_subset sdiff_subset
    have hS'0 : (0 : ℝ) < #S' := by exact_mod_cast hS'pos
    rw [div_le_iff₀ (by positivity)]
    calc (eST G S' S' : ℝ) ≤ eST G S S := he
      _ = 4 * (eST G S S / (#S : ℝ) ^ 2) * ((#S : ℝ) / 2) ^ 2 := by field_simp; ring
      _ ≤ 4 * (eST G S S / (#S : ℝ) ^ 2) * (#S' : ℝ) ^ 2 := by gcongr
  have hS'Y : R * nu G S' ≤ Y := by
    have hR := le_trans zero_le_one hP.R_ge
    calc R * nu G S' ≤ R * (4 * nu G S) := by gcongr
      _ ≤ Y := by linarith
  -- Lemma 10.6 with the bad set on `S'`
  have hK2 := overshoot_ok h hP hn D hu hF.lt hF.inclU hP0.le S' hX hS'X hY0 hS'Y hover
  have hK3 := keep_edges F hF.edge S'
  have hkb := keepB F S' Ω B hτ0 (by linarith : 0 < c / 2) (by linarith) hS'Ω hS'pos
    (fun x hx => le_trans (by gcongr; linarith) (hF.lo x hx)) (by rw [mul_assoc] at hK2 ⊢; exact hK2)
    hQ hK3 hF.hi hP0 (by positivity) hS'B
  -- the two Markov bounds
  have hp : ∀ x, F.prob (fun f => x ∈ f.1) ≤ P * τ := fun x => hF.hi x
  have hE1 := exp_eST_left_le (G := G) F (fun f => f.1) hp S S
  have hE2 := exp_eST_left_le (G := G) F (fun f => f.1) hp S' W
  have hm1 := FDist.prob_gt_mul_le F (fun f => Nat.cast_nonneg (eST G (S ∩ f.1) S)) hM0 hE1
  have hm2 := FDist.prob_gt_mul_le F (fun f => Nat.cast_nonneg (eST G (S' ∩ f.1) W)) hM0 hE2
  have hSW : (eST G S' W : ℝ) ≤ eST G S W := by exact_mod_cast eST_mono sdiff_subset subset_rfl
  have hpos : 0 < F.prob (fun f => ((keepC (c / 2) * τ * #S' ≤ #(S' ∩ f.1) ∧
      (#(S' ∩ f.1) : ℝ) ≤ 3 * τ * #S' ∧ keepC (c / 2) * #(S' ∩ f.1) ≤ #(S' ∩ f.1 ∩ Ω) ∧
      nu G (S' ∩ f.1) ≤ Q / keepC (c / 2) * nu G S') ∧
      (#(S' ∩ f.1 ∩ B) : ℝ) ≤ 2 * P * (2 * η) / keepC (c / 2) ^ 2 * #(S' ∩ f.1)) ∧
      ((eST G (S ∩ f.1) S : ℝ) ≤ M * (P * τ * eST G S S) ∧
        (eST G (S' ∩ f.1) W : ℝ) ≤ M * (P * τ * eST G S' W))) := by
    have h1 := FDist.prob_and_ge F (fun f => (keepC (c / 2) * τ * #S' ≤ #(S' ∩ f.1) ∧
      (#(S' ∩ f.1) : ℝ) ≤ 3 * τ * #S' ∧ keepC (c / 2) * #(S' ∩ f.1) ≤ #(S' ∩ f.1 ∩ Ω) ∧
      nu G (S' ∩ f.1) ≤ Q / keepC (c / 2) * nu G S') ∧
      (#(S' ∩ f.1 ∩ B) : ℝ) ≤ 2 * P * (2 * η) / keepC (c / 2) ^ 2 * #(S' ∩ f.1))
      (fun f => (eST G (S ∩ f.1) S : ℝ) ≤ M * (P * τ * eST G S S) ∧
      (eST G (S' ∩ f.1) W : ℝ) ≤ M * (P * τ * eST G S' W))
    have h2 : F.prob (fun f => ¬ ((eST G (S ∩ f.1) S : ℝ) ≤ M * (P * τ * eST G S S) ∧
        (eST G (S' ∩ f.1) W : ℝ) ≤ M * (P * τ * eST G S' W))) ≤ 1 / M + 1 / M := by
      refine le_trans (F.prob_mono fun f _ hf => ?_) ((F.prob_or_le _ _).trans (add_le_add hm1 hm2))
      by_contra hc'
      push Not at hc'
      exact hf ⟨hc'.1, hc'.2⟩
    have h3 : 1 / M + 1 / M = k' / 4 := by rw [hM]; field_simp; ring
    have := keepC_pos (by linarith : (0 : ℝ) < c / 2)
    linarith
  obtain ⟨f, hf, ⟨⟨a1, a2, -, a4⟩, a5⟩, b1, b2⟩ := F.exists_of_prob_pos hpos
  obtain ⟨hfv, hfb⟩ := hF.visF f hf
  have hS'S : (#S' : ℝ) ≤ #S := by exact_mod_cast card_le_card sdiff_subset
  refine ⟨f, hfv, hfb, ?_, ?_, a5, ?_, ?_, ?_⟩
  · calc keepC (c / 2) * τ * #S / 2 = keepC (c / 2) * τ * (#S / 2) := by ring
      _ ≤ keepC (c / 2) * τ * #S' := by gcongr
      _ ≤ _ := a1
  · exact a2.trans (by gcongr)
  · -- `e(p,p) = ν(p)|p|²`
    have hp0 : (0 : ℝ) ≤ #(S' ∩ f.1) := Nat.cast_nonneg _
    have hep : (eST G (S' ∩ f.1) (S' ∩ f.1) : ℝ) = nu G (S' ∩ f.1) * (#(S' ∩ f.1) : ℝ) ^ 2 := by
      unfold nu
      rcases Nat.eq_zero_or_pos #(S' ∩ f.1) with h0 | h0
      · rw [card_eq_zero.1 h0]; simp [eST]
      · have : (0 : ℝ) < #(S' ∩ f.1) := by exact_mod_cast h0
        field_simp
    have heS : (eST G S S : ℝ) = nu G S * (#S : ℝ) ^ 2 := by unfold nu; field_simp
    rw [hep, heS]
    have hνS : 0 ≤ nu G S := nu_nonneg S
    have hQk : 0 ≤ Q / k' := by positivity
    calc nu G (S' ∩ f.1) * (#(S' ∩ f.1) : ℝ) ^ 2 ≤ (Q / k' * (4 * nu G S)) * (3 * τ * #S) ^ 2 := by
          have c1 : nu G (S' ∩ f.1) ≤ Q / k' * (4 * nu G S) := a4.trans (by gcongr)
          have c2 : (#(S' ∩ f.1) : ℝ) ≤ 3 * τ * #S := a2.trans (by gcongr)
          exact mul_le_mul c1 (pow_le_pow_left₀ hp0 c2 2) (sq_nonneg _) (by positivity)
      _ = 36 * (Q / k') * τ ^ 2 * (nu G S * (#S : ℝ) ^ 2) := by ring
  · have : (eST G (S' ∩ f.1) S : ℝ) ≤ eST G (S ∩ f.1) S := by
      exact_mod_cast eST_mono (inter_subset_inter_right sdiff_subset) subset_rfl
    rw [hM] at b1
    linarith
  · rw [hM] at b2
    have : 8 / k' * (P * τ * eST G S' W) ≤ 8 / k' * (P * τ * eST G S W) := by gcongr
    linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma 10.7** (adjusting sizes, by existence). -/
theorem adjust (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {D : FDist (St V)} {u : ℝ} {Ω B : Finset V} {c P Q η X Y v' : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1) (hP0 : 0 < P) (hQ : 0 ≤ Q)
    (hη : 0 < η) (S A : Finset V) (hA : Vis G A S)
    (hS : 0 < #S) (hSΩ : c * #S ≤ #(S ∩ Ω)) (hSB : (#(S ∩ B) : ℝ) ≤ η * #S)
    (hv4 : 4 * v' ≤ c * #S) (hv3 : 3 * (d * u / n) * #S ≤ v') (hX : 0 < X)
    (hSX : 2 * X ≤ (d : ℝ) / n * #S) (hY0 : 0 ≤ Y)
    (hSY : 4 * (R * nu G S) ≤ Y) (hover : P ^ 2 * (1 / X + 2 * Y) ≤ ((c / 2) ^ 2 / 12) ^ 2) :
    ∃ W A' : Finset V, W ⊆ S ∧ 2 * v' ≤ #W ∧ (#W : ℝ) ≤ 3 * v' ∧
      (#(W ∩ B) : ℝ) ≤ 2 * P * (2 * η) / keepC (c / 2) ^ 2 * #W ∧
      (eST G W W : ℝ) ≤ ((⌈2 * v' / (keepC (c / 2) * (d * u / n) * #S / 2)⌉₊ : ℝ) ^ 2 *
          (8 / keepC (c / 2)) ^ 2 * P ^ 2 +
        36 * ⌈2 * v' / (keepC (c / 2) * (d * u / n) * #S / 2)⌉₊ * (Q / keepC (c / 2))) *
          (d * u / n) ^ 2 * eST G S S ∧
      Vis G A' W ∧ #A' ≤ #A + ⌈2 * v' / (keepC (c / 2) * (d * u / n) * #S / 2)⌉₊ * b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set k' := keepC (c / 2) with hk'
  have hk'0 : 0 < k' := keepC_pos (by linarith)
  set M : ℝ := 8 / k' with hM
  have hSR : (0 : ℝ) < #S := by exact_mod_cast hS
  set δ₀ : ℝ := k' * τ * #S / 2 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  set R₀ := ⌈2 * v' / δ₀⌉₊ with hR₀
  set η' : ℝ := 2 * P * (2 * η) / k' ^ 2 with hη'
  set E₀ : ℝ := (eST G S S : ℝ) with hE₀
  have hE₀0 : 0 ≤ E₀ := Nat.cast_nonneg _
  have hMPτ : 0 ≤ M * P * τ := by positivity
  -- the invariant
  let Inv : ℕ → Finset V → Finset V → Prop := fun r W AW =>
    W ⊆ S ∧ A ⊆ AW ∧ Vis G AW W ∧ #AW ≤ #A + r * b ∧ r * δ₀ ≤ #W ∧ (#W : ℝ) ≤ 3 * v' ∧
      (#(W ∩ B) : ℝ) ≤ η' * #W ∧ (eST G S W : ℝ) ≤ r * (M * P * τ) * E₀ ∧
      (eST G W W : ℝ) ≤ ((r : ℝ) ^ 2 * M ^ 2 * P ^ 2 + 36 * r * (Q / k')) * τ ^ 2 * E₀
  have hcoef : ∀ r : ℕ, r ≤ R₀ → ((r : ℝ) ^ 2 * M ^ 2 * P ^ 2 + 36 * r * (Q / k')) ≤
      ((R₀ : ℝ) ^ 2 * M ^ 2 * P ^ 2 + 36 * R₀ * (Q / k')) := by
    intro r hr
    have : (r : ℝ) ≤ R₀ := by exact_mod_cast hr
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hQk : 0 ≤ Q / k' := by positivity
    gcongr
  have key : ∀ j r W AW, r + j = R₀ → Inv r W AW →
      ∃ W A' : Finset V, W ⊆ S ∧ 2 * v' ≤ #W ∧ (#W : ℝ) ≤ 3 * v' ∧ (#(W ∩ B) : ℝ) ≤ η' * #W ∧
        (eST G W W : ℝ) ≤ ((R₀ : ℝ) ^ 2 * M ^ 2 * P ^ 2 + 36 * R₀ * (Q / k')) * τ ^ 2 * E₀ ∧
        Vis G A' W ∧ #A' ≤ #A + R₀ * b := by
    intro j
    induction j with
    | zero =>
      intro r W AW hr hinv
      obtain ⟨i1, -, i2, i3, i4, i5, i6, -, i8⟩ := hinv
      have hr' : r = R₀ := by omega
      subst hr'
      refine ⟨W, AW, i1, ?_, i5, i6, i8, i2, i3⟩
      calc 2 * v' = 2 * v' / δ₀ * δ₀ := by field_simp
        _ ≤ R₀ * δ₀ := by gcongr; exact Nat.le_ceil _
        _ ≤ #W := i4
    | succ j ih =>
      intro r W AW hr hinv
      obtain ⟨i1, i0, i2, i3, i4, i5, i6, i7, i8⟩ := hinv
      have hrR : r ≤ R₀ := by omega
      by_cases hW2 : 2 * v' ≤ #W
      · refine ⟨W, AW, i1, hW2, i5, i6, i8.trans ?_, i2, i3.trans ?_⟩
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoef r hrR)
            (sq_nonneg τ)) hE₀0
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hrR) _
      · push Not at hW2
        obtain ⟨f, hfv, hfb, p1, p2, p3, p4, p5, p6⟩ := adjustRound h hP hn hd hF hc hc1 hP0 hQ
          hη S W i1 hW2 hS hSΩ hSB hv4 hX hSX hY0 hSY hover
        set p := (S \ W) ∩ f.1 with hp
        have hdisj : Disjoint W p :=
          disjoint_of_subset_right inter_subset_left disjoint_sdiff
        have hpS : p ⊆ S := inter_subset_left.trans sdiff_subset
        have p5' : (eST G p S : ℝ) ≤ M * P * τ * E₀ := p5
        have p6' : (eST G p W : ℝ) ≤ M * P * τ * eST G S W := p6
        refine ih (r + 1) (W ∪ p) (AW ∪ f.2) (by omega) ⟨union_subset i1 hpS,
          i0.trans subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine (i2.mono subset_union_left).union ?_
          exact (((hA.mono (i0.trans subset_union_left)).sdiff
            (i2.mono subset_union_left))).inter (hfv.mono subset_union_right)
        · refine (card_union_le _ _).trans ?_
          have : #A + r * b + b = #A + (r + 1) * b := by ring
          omega
        · rw [card_union_of_disjoint hdisj]
          push_cast
          have : δ₀ ≤ #p := by rw [hδ₀]; exact p1
          linarith
        · rw [card_union_of_disjoint hdisj]
          push_cast
          have : (#p : ℝ) ≤ v' := p2.trans hv3
          linarith
        · rw [card_inter_union_disj hdisj, card_union_of_disjoint hdisj]
          push_cast
          rw [mul_add]
          exact add_le_add i6 p3
        · have h1 : (eST G S (W ∪ p) : ℝ) ≤ eST G S W + eST G S p := by
            exact_mod_cast eST_union_right_le S W p
          have h2 : (eST G S p : ℝ) = eST G p S := by exact_mod_cast eST_comm S p
          push_cast
          linarith
        · have h1 : (eST G (W ∪ p) (W ∪ p) : ℝ) ≤ eST G W W + eST G p p + 2 * eST G W p := by
            exact_mod_cast eST_union_le W p
          have h2 : (eST G W p : ℝ) = eST G p W := by exact_mod_cast eST_comm W p
          have h3 : (eST G p W : ℝ) ≤ M * P * τ * (r * (M * P * τ) * E₀) :=
            p6'.trans (mul_le_mul_of_nonneg_left i7 hMPτ)
          push_cast
          have e : (((r : ℝ) + 1) ^ 2 * M ^ 2 * P ^ 2 + 36 * (r + 1) * (Q / k')) * τ ^ 2 * E₀ =
              ((r : ℝ) ^ 2 * M ^ 2 * P ^ 2 + 36 * r * (Q / k')) * τ ^ 2 * E₀ +
                36 * (Q / k') * τ ^ 2 * E₀ + 2 * (M * P * τ * (r * (M * P * τ) * E₀)) +
                M ^ 2 * P ^ 2 * τ ^ 2 * E₀ := by ring
          rw [e]
          have : 0 ≤ M ^ 2 * P ^ 2 * τ ^ 2 * E₀ := by positivity
          linarith
  obtain ⟨W, A', w1, w2, w3, w4, w5, w6, w7⟩ := key R₀ 0 ∅ A (by omega)
    ⟨empty_subset _, subset_rfl, vis_empty, by simp, by simp, by
      have : 0 < 3 * τ * #S := by positivity
      simp only [card_empty, Nat.cast_zero]; linarith, by simp, by simp [eST],
      by simp [eST]⟩
  exact ⟨W, A', w1, w2, w3, w4, w5, w6, w7⟩

end Round

end WLUpper
