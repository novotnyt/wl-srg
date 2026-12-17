/-
# The clique lemma for a fixed edge (Lemma 12.4)

Fix an edge `vw` that lies in no maximal clique with `4λ/5` or more vertices, and draw `H`
vertices independently and uniformly from `Λ = N(v) ∩ N(w)`. Split `Λ` into the closures `Q_i`
of at most `4/t` large cliques and a sparse remainder `S₀` (`dense_extract`); the exceptional
vertices are those with `qλ/2` neighbours in `S₀` (at most `m`, `exc_Z`) and the members of some
`Q_i` adjacent to more than a `2q`-proportion of `Λ \ Q_i` (at most `5d/(λq²)` per clique,
`exc_clique`). Then (`clique_edge`) the common neighbourhood `U` of the draws satisfies
`Pr(|U| > u) ≤ 2ε₁ + n(2q)^k/(u - |E|)`, with `ε₁ = (17/16)^H 16^{k-1} (4/5)^{H-k}`.
-/
import SRGLogUpperBound.Outside.Draws12

open Finset Fintype

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- The constant `ε₁`. -/
noncomputable def epsD (H k : ℕ) : ℝ := (17 / 16) ^ H * 16 ^ (k - 1) * (4 / 5) ^ (H - k)

theorem epsD_nonneg (H k : ℕ) : 0 ≤ epsD H k := by unfold epsD; positivity

theorem mem_interU' {a : ℕ} (z : Fin a → V) (x : V) : x ∈ interU G z ↔ ∀ j, G.Adj (z j) x := by
  simp [interU]

/-! ### Overlaps of the cliques -/

/-- `∑_{Q} |Λ ∩ Q| ≤ |Λ| + |𝒬|² μ` for maximal cliques. -/
theorem sum_inter_le (h : G.IsSRGWith n d ℓ μ) (Λ : Finset V) (𝒬 : Finset (Finset V))
    (h𝒬 : ∀ Q ∈ 𝒬, IsMaxCl G Q) :
    ∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ) ≤ #Λ + (#𝒬 : ℝ) ^ 2 * μ := by
  set deg : V → ℝ := fun x => (#(𝒬.filter (x ∈ ·)) : ℝ) with hdeg
  have e1 : ∑ x ∈ Λ, deg x = ∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ) := by
    have : ∀ x, deg x = ∑ Q ∈ 𝒬, if x ∈ Q then (1 : ℝ) else 0 := by
      intro x; rw [hdeg]; simp only; rw [card_filter]; push_cast; rfl
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_boole, filter_mem_eq_inter]
  have e2 : ∑ x ∈ Λ, deg x ^ 2 = ∑ Q ∈ 𝒬, ∑ Q' ∈ 𝒬, (#(Λ ∩ (Q ∩ Q')) : ℝ) := by
    have : ∀ x, deg x ^ 2 = ∑ Q ∈ 𝒬, ∑ Q' ∈ 𝒬, if x ∈ Q ∩ Q' then (1 : ℝ) else 0 := by
      intro x
      have : deg x = ∑ Q ∈ 𝒬, if x ∈ Q then (1 : ℝ) else 0 := by
        rw [hdeg]; simp only; rw [card_filter]; push_cast; rfl
      rw [this, sq, Finset.sum_mul_sum]
      refine sum_congr rfl fun Q _ => sum_congr rfl fun Q' _ => ?_
      simp only [mem_inter]
      split_ifs <;> simp_all
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Q' _ => ?_
    rw [sum_boole, filter_mem_eq_inter]
  have e3 : ∑ Q ∈ 𝒬, ∑ Q' ∈ 𝒬, (#(Λ ∩ (Q ∩ Q')) : ℝ) ≤
      ∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ) + (#𝒬 : ℝ) ^ 2 * μ := by
    have hrow : ∀ Q ∈ 𝒬, ∑ Q' ∈ 𝒬, (#(Λ ∩ (Q ∩ Q')) : ℝ) ≤ #(Λ ∩ Q) + #𝒬 * μ := by
      intro Q hQ
      have hpt : ∀ Q' ∈ 𝒬, (#(Λ ∩ (Q ∩ Q')) : ℝ) ≤
          (if Q' = Q then (#(Λ ∩ Q) : ℝ) else 0) + μ := by
        intro Q' hQ'
        by_cases e : Q' = Q
        · rw [if_pos e, e, inter_self]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith
        · rw [if_neg e, zero_add]
          have h1 : #(Λ ∩ (Q ∩ Q')) ≤ #(Q ∩ Q') := card_le_card inter_subset_right
          have h2 := card_maxcl_inter h (h𝒬 Q hQ) (h𝒬 Q' hQ') (Ne.symm e)
          exact_mod_cast h1.trans h2
      refine (sum_le_sum hpt).trans ?_
      rw [sum_add_distrib, Finset.sum_ite_eq' 𝒬 Q, if_pos hQ, sum_const, nsmul_eq_mul]
    refine (sum_le_sum hrow).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    ring_nf
    rfl
  have e4 : ∀ x ∈ Λ, 2 * deg x ≤ 1 + deg x ^ 2 := fun x _ => by nlinarith [sq_nonneg (deg x - 1)]
  have e5 : 2 * ∑ x ∈ Λ, deg x ≤ #Λ + ∑ x ∈ Λ, deg x ^ 2 := by
    rw [mul_sum]
    calc ∑ x ∈ Λ, 2 * deg x ≤ ∑ x ∈ Λ, (1 + deg x ^ 2) := sum_le_sum e4
      _ = #Λ + ∑ x ∈ Λ, deg x ^ 2 := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [e1, e2] at e5
  linarith

/-! ### The counting step -/

/-- **Counting large common neighbourhoods**, given the bad events of the cliques and the bound
for vertices outside the exceptional set `E`. -/
theorem count_large {H k : ℕ} (hn : Fintype.card V = n) (Λ : Finset V) (𝒬 : Finset (Finset V))
    (E : Finset V) {L q ε us : ℝ} (hL : 0 < L) (hq : 0 < q) (hε : 0 ≤ ε)
    (hbad : ∀ Q ∈ 𝒬, (#((piFinset fun _ : Fin H => Λ).filter fun z => nOut Q z < k) : ℝ) ≤
      #(Λ ∩ Q) / L * ε * L ^ H)
    (hsum : ∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ) ≤ 2 * L)
    (hx : ∀ x ∉ E, (#((piFinset fun _ : Fin H => Λ).filter fun z =>
      (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x) : ℝ) ≤ (2 * q) ^ k * L ^ H)
    (hE : (#E : ℝ) < us) :
    (#((piFinset fun _ : Fin H => Λ).filter fun z => us < #(interU G z)) : ℝ) ≤
      (2 * ε + n * (2 * q) ^ k / (us - #E)) * L ^ H := by
  set P := piFinset fun _ : Fin H => Λ with hP
  set G' := P.filter fun z => ∀ Q ∈ 𝒬, k ≤ nOut Q z with hG'
  have hsub : P.filter (fun z => us < #(interU G z)) ⊆
      𝒬.biUnion (fun Q => P.filter fun z => nOut Q z < k) ∪
        G'.filter (fun z => us < #(interU G z)) := by
    intro z hz
    obtain ⟨hzP, hzu⟩ := mem_filter.1 hz
    by_cases hb : ∃ Q ∈ 𝒬, nOut Q z < k
    · obtain ⟨Q, hQ, hQz⟩ := hb
      exact mem_union_left _ (mem_biUnion.2 ⟨Q, hQ, mem_filter.2 ⟨hzP, hQz⟩⟩)
    · push Not at hb
      exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hzP, hb⟩, hzu⟩)
  have h1 : (#(P.filter fun z => us < #(interU G z)) : ℝ) ≤
      ∑ Q ∈ 𝒬, (#(P.filter fun z => nOut Q z < k) : ℝ) +
        #(G'.filter fun z => us < #(interU G z)) := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := (card_biUnion_le (s := 𝒬) (t := fun Q => P.filter fun z => nOut Q z < k))
    have : #(P.filter fun z => us < #(interU G z)) ≤
        ∑ Q ∈ 𝒬, #(P.filter fun z => nOut Q z < k) + #(G'.filter fun z => us < #(interU G z)) :=
      this.trans (by omega)
    exact_mod_cast this
  -- the bad events
  have h2 : ∑ Q ∈ 𝒬, (#(P.filter fun z => nOut Q z < k) : ℝ) ≤ 2 * ε * L ^ H := by
    calc ∑ Q ∈ 𝒬, (#(P.filter fun z => nOut Q z < k) : ℝ) ≤
          ∑ Q ∈ 𝒬, #(Λ ∩ Q) / L * ε * L ^ H := sum_le_sum hbad
      _ = (∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ)) / L * ε * L ^ H := by
          rw [sum_div, sum_mul, sum_mul]
      _ ≤ (2 * L) / L * ε * L ^ H := by gcongr
      _ = 2 * ε * L ^ H := by field_simp
  -- the good draws
  have hgap : 0 < us - #E := by linarith
  have h3 : (#(G'.filter fun z => us < #(interU G z)) : ℝ) * (us - #E) ≤
      n * (2 * q) ^ k * L ^ H := by
    have hA : (#(G'.filter fun z => us < #(interU G z)) : ℝ) * (us - #E) ≤
        ∑ z ∈ G', (#(interU G z \ E) : ℝ) := by
      calc (#(G'.filter fun z => us < #(interU G z)) : ℝ) * (us - #E) =
            ∑ z ∈ G'.filter (fun z => us < #(interU G z)), (us - #E) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ G'.filter (fun z => us < #(interU G z)), (#(interU G z \ E) : ℝ) :=
            sum_le_sum fun z hz => by
              have hu := (mem_filter.1 hz).2
              have e := card_sdiff_add_card_inter (interU G z) E
              have hi : #(interU G z ∩ E) ≤ #E := card_le_card inter_subset_right
              have eR : (#(interU G z \ E) : ℝ) + #(interU G z ∩ E) = #(interU G z) := by
                exact_mod_cast e
              have hiR : (#(interU G z ∩ E) : ℝ) ≤ #E := by exact_mod_cast hi
              linarith
        _ ≤ ∑ z ∈ G', (#(interU G z \ E) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hB : ∑ z ∈ G', (#(interU G z \ E) : ℝ) =
        ∑ x ∈ Eᶜ, (#(G'.filter fun z => x ∈ interU G z) : ℝ) := by
      have : ∀ z : Fin H → V, (#(interU G z \ E) : ℝ) = ∑ x ∈ Eᶜ, if x ∈ interU G z then 1 else 0 := by
        intro z
        rw [sum_boole, filter_mem_eq_inter, sdiff_eq_inter_compl, inter_comm]
      simp only [this]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_boole]
    have hC : ∀ x ∈ Eᶜ, (#(G'.filter fun z => x ∈ interU G z) : ℝ) ≤ (2 * q) ^ k * L ^ H := by
      intro x hx'
      have e : G'.filter (fun z => x ∈ interU G z) = P.filter fun z =>
          (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x := by
        rw [hG', filter_filter]
        simp only [mem_interU']
      rw [e]
      exact hx x (mem_compl.1 hx')
    have hD : ∑ x ∈ Eᶜ, (#(G'.filter fun z => x ∈ interU G z) : ℝ) ≤ n * ((2 * q) ^ k * L ^ H) := by
      refine (sum_le_sum hC).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : (#Eᶜ : ℝ) ≤ n := by
        rw [← hn]; exact_mod_cast card_le_univ _
      exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [← mul_assoc] at hD
    linarith
  have h4 : (#(G'.filter fun z => us < #(interU G z)) : ℝ) ≤ n * (2 * q) ^ k / (us - #E) * L ^ H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
    linarith
  calc (#(P.filter fun z => us < #(interU G z)) : ℝ)
      ≤ 2 * ε * L ^ H + n * (2 * q) ^ k / (us - #E) * L ^ H := by linarith
    _ = (2 * ε + n * (2 * q) ^ k / (us - #E)) * L ^ H := by ring

/-! ### The clique lemma for one edge -/

/-- **Lemma 12.4 for a fixed edge** outside all maximal cliques with `4λ/5` or more vertices. -/
theorem clique_edge {m : ℕ} (HS : SparseRange G n d ℓ μ m) (hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2)
    {v w : V} (hvw : G.Adj v w)
    (hgood : ∀ Q, IsMaxCl G Q → v ∈ Q → w ∈ Q → 5 * (#Q : ℝ) < 4 * ℓ)
    {t q us : ℝ} {k H : ℕ} (ht : 0 < t) (hq : 0 < q) (hq1 : 2 * q ≤ 1) (htq : 100 * t ≤ q ^ 2)
    (hk : 1 ≤ k) (hkH : k ≤ H)
    (h1 : 64 * (μ : ℝ) ≤ t ^ 3 * ℓ) (h2 : 4 * (μ : ℝ) + 8 < t * ℓ) (h3 : 9 * (m : ℝ) ≤ q ^ 2 * ℓ)
    (h4 : 4 / t * μ ≤ q * ℓ / 2) (h5 : (μ : ℝ) ≤ q * (t * ℓ / 4)) (h6 : (4 / t) ^ 2 * μ ≤ ℓ)
    (hus : (m : ℝ) + 4 / t * (5 * d / (ℓ * q ^ 2)) < us) :
    (#((piFinset fun _ : Fin H => nbhd G v ∩ nbhd G w).filter fun z => us < #(interU G z)) : ℝ) ≤
      (2 * epsD H k + n * (2 * q) ^ k / (us - (m + 4 / t * (5 * d / (ℓ * q ^ 2))))) *
        (ℓ : ℝ) ^ H := by
  have h := HS.srg
  obtain ⟨hm2, -, hℓ8, -, -, -⟩ := HS.basic
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  set Λ := nbhd G v ∩ nbhd G w with hΛ
  have hΛc : #Λ = ℓ := card_inter_of_adj h hvw
  have hΛR : (#Λ : ℝ) = ℓ := by exact_mod_cast hΛc
  have hΛL : (#Λ : ℝ) ≤ ℓ := hΛR.le
  obtain ⟨𝒬, h𝒬1, h𝒬2, h𝒬3⟩ := dense_extract h hΛL ht h1 h2 Λ subset_rfl
  set S₀ := Λ \ 𝒬.biUnion id with hS₀
  -- the cliques
  have hQ : ∀ Q ∈ 𝒬, IsMaxCl G Q ∧ v ∈ Q ∧ w ∈ Q ∧ t * ℓ / 4 ≤ #(Λ ∩ Q) ∧
      t * ℓ / 4 ≤ #Q := by
    intro Q hQ𝒬
    obtain ⟨Y, hYΛ, hY, hYc, rfl⟩ := h𝒬1 Q hQ𝒬
    have hμY : μ < #Y := by
      have : (μ : ℝ) < #Y := by linarith
      exact_mod_cast this
    have hmax := clo_isMaxCl h hY hμY
    have hv : v ∈ clo G Y := mem_clo_of_adj fun y hy => (mem_nbhd G).1 (mem_inter.1 (hYΛ hy)).1
    have hw : w ∈ clo G Y := mem_clo_of_adj fun y hy => (mem_nbhd G).1 (mem_inter.1 (hYΛ hy)).2
    have hYsub : Y ⊆ Λ ∩ clo G Y := subset_inter hYΛ (subset_clo hY)
    have hc1 : (#Y : ℝ) ≤ #(Λ ∩ clo G Y) := by exact_mod_cast card_le_card hYsub
    have hc2 : (#(Λ ∩ clo G Y) : ℝ) ≤ #(clo G Y) := by
      exact_mod_cast card_le_card inter_subset_right
    exact ⟨hmax, hv, hw, hYc.trans hc1, (hYc.trans hc1).trans hc2⟩
  have hsmall : ∀ Q ∈ 𝒬, 5 * (#Q : ℝ) < 4 * ℓ := fun Q hQ' =>
    hgood Q (hQ Q hQ').1 (hQ Q hQ').2.1 (hQ Q hQ').2.2.1
  have h𝒬card : (#𝒬 : ℝ) ≤ 4 / t := by
    rw [le_div_iff₀ ht]
    have e : (#𝒬 : ℝ) * (t * ℓ / 4) = (#𝒬 * t) * ℓ / 4 := by ring
    rw [e, hΛR] at h𝒬2
    have : (#𝒬 : ℝ) * t * ℓ ≤ 4 * ℓ := by linarith
    exact le_of_mul_le_mul_right this hℓ0
  have h𝒬0 : (0 : ℝ) ≤ #𝒬 := Nat.cast_nonneg _
  -- overlaps
  have hsumα : ∑ Q ∈ 𝒬, (#(Λ ∩ Q) : ℝ) ≤ 2 * ℓ := by
    refine (sum_inter_le h Λ 𝒬 fun Q hQ' => (hQ Q hQ').1).trans ?_
    have : (#𝒬 : ℝ) ^ 2 * μ ≤ (4 / t) ^ 2 * μ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h𝒬0 h𝒬card 2) hμ0
    linarith
  -- the vertices with many neighbours in the remainder
  set Z := univ.filter fun x => q * ℓ / 2 ≤ (#(nbhd G x ∩ S₀) : ℝ) with hZdef
  have hS₀L : (#S₀ : ℝ) ≤ ℓ := by
    rw [← hΛR]; exact_mod_cast card_le_card sdiff_subset
  have hZ : (#Z : ℝ) ≤ m :=
    exc_Z HS hμn hℓ0 hq hS₀L h𝒬3 htq h3 fun x hx => (mem_filter.1 hx).2
  -- the exceptional members of the cliques
  set Exc : Finset V → Finset V := fun Q =>
    Q.filter fun x => 2 * q * #(Λ \ Q) < (#(nbhd G x ∩ (Λ \ Q)) : ℝ) with hExcdef
  have hExc : ∀ Q ∈ 𝒬, (#(Exc Q) : ℝ) ≤ 5 * d / (ℓ * q ^ 2) := by
    intro Q hQ'
    obtain ⟨hmax, -, -, -, hQc⟩ := hQ Q hQ'
    have hsd : (#(Λ \ Q) : ℝ) + #(Λ ∩ Q) = ℓ := by
      rw [← hΛR]; exact_mod_cast card_sdiff_add_card_inter Λ Q
    have hiQ : (#(Λ ∩ Q) : ℝ) ≤ #Q := by exact_mod_cast card_le_card inter_subset_right
    have hT : ℓ / 5 < (#(Λ \ Q) : ℝ) := by linarith [hsmall Q hQ']
    have hT0 : 0 < #(Λ \ Q) := by
      have : (0 : ℝ) < #(Λ \ Q) := lt_trans (by positivity) hT
      exact_mod_cast this
    have hmean : (μ : ℝ) ≤ q * #Q := h5.trans (mul_le_mul_of_nonneg_left hQc hq.le)
    have hex := exc_clique h hmax.1 disjoint_sdiff_self_left hT0 hq hmean
      fun y hy => card_nbhd_inter_maxcl h hmax (mem_sdiff.1 hy).2
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h7 : (d : ℝ) / #(Λ \ Q) ≤ 5 * d / ℓ := by
      rw [div_le_div_iff₀ (lt_trans (by positivity) hT) hℓ0]
      nlinarith
    have h8 : (#(Exc Q) : ℝ) * q ^ 2 ≤ 5 * d / ℓ := hex.trans h7
    rw [div_mul_eq_div_div, le_div_iff₀ (by positivity)]
    exact h8
  set E := Z ∪ 𝒬.biUnion Exc with hEdef
  have hEcard : (#E : ℝ) ≤ m + 4 / t * (5 * d / (ℓ * q ^ 2)) := by
    have hc1 : #E ≤ #Z + ∑ Q ∈ 𝒬, #(Exc Q) :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have hc1R : (#E : ℝ) ≤ #Z + ∑ Q ∈ 𝒬, (#(Exc Q) : ℝ) := by exact_mod_cast hc1
    have hc2 : ∑ Q ∈ 𝒬, (#(Exc Q) : ℝ) ≤ #𝒬 * (5 * d / (ℓ * q ^ 2)) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hExc
    have hc3 : (#𝒬 : ℝ) * (5 * d / (ℓ * q ^ 2)) ≤ 4 / t * (5 * d / (ℓ * q ^ 2)) :=
      mul_le_mul_of_nonneg_right h𝒬card (by positivity)
    linarith
  -- vertices outside the exceptional set
  have hx : ∀ x ∉ E, (#((piFinset fun _ : Fin H => Λ).filter fun z =>
      (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x) : ℝ) ≤ (2 * q) ^ k * (ℓ : ℝ) ^ H := by
    intro x hxE
    have hxZ : x ∉ Z := fun hc => hxE (mem_union_left _ hc)
    have hxExc : ∀ Q ∈ 𝒬, x ∉ Exc Q := fun Q hQ' hc =>
      hxE (mem_union_right _ (mem_biUnion.2 ⟨Q, hQ', hc⟩))
    by_cases hxQ : ∃ Q ∈ 𝒬, x ∈ Q
    · obtain ⟨Q, hQ', hxQ⟩ := hxQ
      have hxn : (#(nbhd G x ∩ (Λ \ Q)) : ℝ) ≤ 2 * q * #(Λ \ Q) :=
        not_lt.1 fun hc => hxExc Q hQ' (mem_filter.2 ⟨hxQ, hc⟩)
      have hsub : (piFinset fun _ : Fin H => Λ).filter (fun z =>
          (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x) ⊆
          (piFinset fun _ : Fin H => Λ).filter (fun z => (∀ j, G.Adj (z j) x) ∧ k ≤ nOut Q z) :=
        fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.2,
          (mem_filter.1 hz).2.1 Q hQ'⟩
      have := member_draws (H := H) (k := k) Λ Q x hq hq1 hxn
      rw [hΛR] at this
      exact le_trans (by exact_mod_cast card_le_card hsub) this
    · push Not at hxQ
      have hdeg : (#(nbhd G x ∩ Λ) : ℝ) ≤ q * ℓ := by
        have hsub : nbhd G x ∩ Λ ⊆ (nbhd G x ∩ S₀) ∪ 𝒬.biUnion (fun Q => nbhd G x ∩ Q) := by
          intro y hy
          by_cases hyQ : y ∈ 𝒬.biUnion id
          · obtain ⟨Q, hQ', hyQ'⟩ := mem_biUnion.1 hyQ
            exact mem_union_right _ (mem_biUnion.2 ⟨Q, hQ', mem_inter.2 ⟨(mem_inter.1 hy).1, hyQ'⟩⟩)
          · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hy).1,
              mem_sdiff.2 ⟨(mem_inter.1 hy).2, hyQ⟩⟩)
        have hc1 : #(nbhd G x ∩ Λ) ≤ #(nbhd G x ∩ S₀) + ∑ Q ∈ 𝒬, #(nbhd G x ∩ Q) :=
          (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
        have hc1R : (#(nbhd G x ∩ Λ) : ℝ) ≤ #(nbhd G x ∩ S₀) + ∑ Q ∈ 𝒬, (#(nbhd G x ∩ Q) : ℝ) := by
          exact_mod_cast hc1
        have hc2 : (#(nbhd G x ∩ S₀) : ℝ) < q * ℓ / 2 := by
          by_contra hc; push Not at hc
          exact hxZ (mem_filter.2 ⟨mem_univ _, hc⟩)
        have hc3 : ∑ Q ∈ 𝒬, (#(nbhd G x ∩ Q) : ℝ) ≤ #𝒬 * μ := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun Q hQ' => by
            exact_mod_cast card_nbhd_inter_maxcl h (hQ Q hQ').1 (hxQ Q hQ')
        have hc4 : (#𝒬 : ℝ) * μ ≤ 4 / t * μ := mul_le_mul_of_nonneg_right h𝒬card hμ0
        linarith
      have hsub : (piFinset fun _ : Fin H => Λ).filter (fun z =>
          (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x) ⊆
          (piFinset fun _ : Fin H => Λ).filter (fun z => ∀ j, G.Adj (z j) x) :=
        fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.2⟩
      have hfew := few_draws (G := G) (H := H) Λ x
      have hq1' : q ≤ 1 := by linarith
      have hp1 : (#(nbhd G x ∩ Λ) : ℝ) ^ H ≤ (q * ℓ) ^ H :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg H
      have hp2 : q ^ H ≤ q ^ k := pow_le_pow_of_le_one hq.le hq1' hkH
      have hp3 : q ^ k ≤ (2 * q) ^ k := pow_le_pow_left₀ hq.le (by linarith) k
      calc (#((piFinset fun _ : Fin H => Λ).filter fun z =>
            (∀ Q ∈ 𝒬, k ≤ nOut Q z) ∧ ∀ j, G.Adj (z j) x) : ℝ)
          ≤ #((piFinset fun _ : Fin H => Λ).filter fun z => ∀ j, G.Adj (z j) x) := by
            exact_mod_cast card_le_card hsub
        _ ≤ (q * ℓ) ^ H := hfew.trans hp1
        _ = q ^ H * (ℓ : ℝ) ^ H := mul_pow _ _ _
        _ ≤ (2 * q) ^ k * (ℓ : ℝ) ^ H :=
            mul_le_mul_of_nonneg_right (hp2.trans hp3) (by positivity)
  -- the bad events
  have hbad : ∀ Q ∈ 𝒬, (#((piFinset fun _ : Fin H => Λ).filter fun z => nOut Q z < k) : ℝ) ≤
      #(Λ ∩ Q) / ℓ * epsD H k * (ℓ : ℝ) ^ H := by
    intro Q hQ'
    obtain ⟨-, -, -, hΛQ, -⟩ := hQ Q hQ'
    have hα0 : 0 < #(Λ ∩ Q) := by
      have : (0 : ℝ) < #(Λ ∩ Q) := lt_of_lt_of_le (by positivity) hΛQ
      exact_mod_cast this
    have hiQ : (#(Λ ∩ Q) : ℝ) ≤ #Q := by exact_mod_cast card_le_card inter_subset_right
    have hα : 5 * (#(Λ ∩ Q) : ℝ) ≤ 4 * #Λ := by rw [hΛR]; linarith [hsmall Q hQ']
    have := bad_draws (H := H) Λ Q hk hkH hα0 hα
    rw [hΛR] at this
    unfold epsD
    exact this
  have hEus : (#E : ℝ) < us := lt_of_le_of_lt hEcard hus
  have hmain := count_large h.card Λ 𝒬 E hℓ0 hq (epsD_nonneg H k) hbad hsumα hx hEus
  refine hmain.trans ?_
  have hgap : 0 < us - (m + 4 / t * (5 * d / (ℓ * q ^ 2))) := by linarith
  have hdiv : (n : ℝ) * (2 * q) ^ k / (us - #E) ≤
      n * (2 * q) ^ k / (us - (m + 4 / t * (5 * d / (ℓ * q ^ 2)))) :=
    div_le_div_of_nonneg_left (by positivity) hgap (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end WLUpper
