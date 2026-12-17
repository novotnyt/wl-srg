/-
# Separating vertices by counting (Section 3)

* `greedy` — **Lemma 3.2** (Babai's averaging argument), in a generic form: if every pair of
  distinct vertices of `W` has a set `A v w` of at least `η n` vertices, each of which separates
  the pair when individualised (now or after further individualisations), then `2 L/η + 1` further
  vertices separate all pairs, where `L = ⌊log₂ n⌋ + 1`. The paper's version is
  `greedy_visible`, with `A v w = N₁((N(v) △ N(w)) ∩ T_vw)` for visible sets `T_vw`.
* `discrete_of_sing` — **Lemma 3.3** (Wilmes): a stable colouring of a strongly regular graph with
  more than `L (1 + 2d/μ)` singletons, `L = max(λ, μ)`, is discrete.
-/
import SRGLogUpperBound.Iteration
import SRGLogUpperBound.Params

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `⌊log₂ n⌋ + 1`. -/
abbrev lg (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) n

theorem sq_lt_two_pow_lg (n : ℕ) : n * n < 2 ^ (2 * lg n) := by
  have h := lt_two_pow_lg n
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' h h

/-- **Lemma 3.2**, generic form. -/
theorem greedy {S₀ W : Finset V} (A : V → V → Finset V) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hA : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → η * Fintype.card V ≤ #(A v w))
    (hsep : ∀ v w (S : Finset V) z, S₀ ⊆ S → z ∈ A v w → Sep G (insert z S) v w) :
    ∃ S, S₀ ⊆ S ∧ (#(S \ S₀) : ℝ) ≤ 2 * lg (Fintype.card V) / η + 1 ∧
      ∀ v ∈ W, ∀ w ∈ W, v ≠ w → Sep G S v w := by
  classical
  let U : Finset V → Finset (V × V) := fun S =>
    (W ×ˢ W).filter fun p => p.1 ≠ p.2 ∧ ¬ Sep G S p.1 p.2
  have hM : #(U S₀) < 2 ^ (2 * lg (Fintype.card V)) := by
    refine lt_of_le_of_lt ?_ (sq_lt_two_pow_lg _)
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (card_le_univ W) (card_le_univ W)
  have hstep : ∀ S, S₀ ⊆ S → 0 < #(U S) → ∃ z, (#(U (insert z S)) : ℝ) ≤ (1 - η) * #(U S) := by
    intro S hS hpos
    -- averaging over the individualised vertex
    have hsum : ∑ z, #((U S).filter fun p => z ∈ A p.1 p.2) = ∑ p ∈ U S, #(A p.1 p.2) := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have hlow : (#(U S) : ℝ) * (η * Fintype.card V) ≤ ∑ p ∈ U S, (#(A p.1 p.2) : ℝ) := by
      calc (#(U S) : ℝ) * (η * Fintype.card V) = ∑ _p ∈ U S, η * (Fintype.card V : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun p hp => ?_
      simp only [U, mem_filter, mem_product] at hp
      exact hA p.1 hp.1.1 p.2 hp.1.2 hp.2.1
    have hne : (univ : Finset V).Nonempty := by
      obtain ⟨p, -⟩ := card_pos.1 hpos
      exact ⟨p.1, mem_univ _⟩
    obtain ⟨z, -, hz⟩ := exists_le_of_sum_le hne (f := fun _ => η * (#(U S) : ℝ))
      (g := fun z => (#((U S).filter fun p => z ∈ A p.1 p.2) : ℝ)) (by
        rw [sum_const, card_univ, nsmul_eq_mul]
        calc (Fintype.card V : ℝ) * (η * #(U S)) = #(U S) * (η * Fintype.card V) := by ring
          _ ≤ ∑ p ∈ U S, (#(A p.1 p.2) : ℝ) := hlow
          _ = _ := by exact_mod_cast hsum.symm)
    refine ⟨z, ?_⟩
    have hsub : U (insert z S) ⊆ (U S).filter fun p => z ∉ A p.1 p.2 := by
      intro p hp
      simp only [U, mem_filter] at hp ⊢
      refine ⟨⟨hp.1, hp.2.1, fun h => hp.2.2 (h.mono (subset_insert z S))⟩, fun hzA => ?_⟩
      exact hp.2.2 (hsep p.1 p.2 S z hS hzA)
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := U S) (fun p => z ∈ A p.1 p.2)
    have h3 : (#(U (insert z S)) : ℝ) ≤ #(U S) - #((U S).filter fun p => z ∈ A p.1 p.2) := by
      have : #(U (insert z S)) + #((U S).filter fun p => z ∈ A p.1 p.2) ≤ #(U S) := by omega
      have : ((#(U (insert z S)) + #((U S).filter fun p => z ∈ A p.1 p.2) : ℕ) : ℝ) ≤
          (#(U S) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    show (#(U (insert z S)) : ℝ) ≤ (1 - η) * #(U S)
    linarith
  obtain ⟨S, hS, hcard, hU⟩ := exists_decay (Φ := fun S => #(U S)) hη hη1 hM hstep
  refine ⟨S, hS, by exact_mod_cast hcard, fun v hv w hw hvw => ?_⟩
  by_contra hns
  have : (v, w) ∈ U S := mem_filter.2 ⟨mem_product.2 ⟨hv, hw⟩, hvw, hns⟩
  rw [card_eq_zero.1 hU] at this
  exact absurd this (notMem_empty _)

/-- **Lemma 3.2.** If for all distinct `v, w ∈ W` there is a visible set `T_vw` with
`|N₁((N(v) △ N(w)) ∩ T_vw)| ≥ η n`, then `2L/η + 1` further individualisations separate all
pairs of `W`. -/
theorem greedy_visible {S₀ W : Finset V} (T : V → V → Finset V) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hT : ∀ v w, Vis G S₀ (T v w))
    (hA : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → η * Fintype.card V ≤
      #(N1 G ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ T v w))) :
    ∃ S, S₀ ⊆ S ∧ (#(S \ S₀) : ℝ) ≤ 2 * lg (Fintype.card V) / η + 1 ∧
      ∀ v ∈ W, ∀ w ∈ W, v ≠ w → Sep G S v w :=
  greedy _ hη hη1 hA fun v w S z hS hz => by
    refine sep_insert_of_N1 ((hT v w).mono hS) ?_
    simpa [N1] using hz

/-- **Lemma 3.3** (Wilmes). If a colouring of a strongly regular graph has more than
`L (1 + 2d/μ)` singletons, `L = max(λ, μ)`, it is discrete. -/
theorem discrete_of_sing {n d ℓ μ : ℕ} (h : G.IsSRGWith n d ℓ μ) (_hμ : 0 < μ) {S : Finset V}
    (hS : max ℓ μ * (μ + 2 * d) < μ * #(sing G S)) : ∀ v w, crp G S v w → v = w := by
  set L := max ℓ μ
  set Sg := sing G S
  -- vertices outside `Sg` have at most `L` neighbours in `Sg`
  have hout : ∀ y, y ∉ Sg → #(nbhd G y ∩ Sg) ≤ L := by
    intro y hy
    obtain ⟨y', hyy', hne⟩ : ∃ y', crp G S y y' ∧ y' ≠ y := by
      by_contra hc
      push Not at hc
      exact hy (mem_sing.2 hc)
    refine (card_le_card fun s hs => ?_).trans (card_inter_le h (Ne.symm hne))
    obtain ⟨hsy, hsS⟩ := mem_inter.1 hs
    have hc := card_inter_eq (vis_singleton_of_sing hsS) hyy'
    rw [inter_singleton_of_mem hsy] at hc
    have hsy' : s ∈ nbhd G y' := by
      by_contra hn
      rw [inter_singleton_of_notMem hn] at hc
      simp at hc
    exact mem_inter.2 ⟨hsy, hsy'⟩
  intro x x' hxx'
  by_contra hne
  have hx : x ∉ Sg := fun hx => hne (mem_sing.1 hx x' hxx').symm
  set B := Sg \ nbhd G x
  -- `μ |B|` paths `x - y - s` with `s ∈ B`
  have hLHS : ∑ s ∈ B, #(nbhd G s ∩ nbhd G x) = μ * #B := by
    rw [sum_congr rfl fun s hs => ?_, sum_const, smul_eq_mul, mul_comm]
    obtain ⟨hsS, hsx⟩ := mem_sdiff.1 hs
    have hsx' : s ≠ x := fun h => hx (h ▸ hsS)
    exact card_inter_of_not_adj h hsx' fun hadj => hsx ((mem_nbhd G).2 hadj.symm)
  have hB : #Sg ≤ #B + L := by
    have h1 : #B + #(Sg ∩ nbhd G x) = #Sg := card_sdiff_add_card_inter Sg (nbhd G x)
    have h2 := hout x hx
    rw [inter_comm] at h2
    omega
  have hdc := sum_card_inter_comm (G := G) B (nbhd G x)
  rw [hLHS, ← sum_filter_add_sum_filter_not (nbhd G x) (· ∈ Sg)] at hdc
  have hA : ∑ y ∈ (nbhd G x).filter (· ∈ Sg), #(nbhd G y ∩ B) ≤ L * d := by
    refine (sum_le_card_nsmul _ _ d fun y _ =>
      (card_le_card inter_subset_left).trans (card_nbhd h y).le).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [filter_mem_eq_inter]
    exact hout x hx
  have hA' : ∑ y ∈ (nbhd G x).filter (· ∉ Sg), #(nbhd G y ∩ B) ≤ d * L := by
    refine (sum_le_card_nsmul _ _ L fun y hy => ?_).trans ?_
    · exact (card_le_card (inter_subset_inter_left sdiff_subset)).trans
        (hout y (mem_filter.1 hy).2)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_nbhd h x).le)
  have hpaths : μ * #B ≤ L * d + d * L := by rw [hdc]; exact Nat.add_le_add hA hA'
  have : μ * #Sg ≤ L * (μ + 2 * d) := by
    calc μ * #Sg ≤ μ * (#B + L) := Nat.mul_le_mul_left _ hB
      _ = μ * #B + μ * L := by ring
      _ ≤ L * d + d * L + μ * L := Nat.add_le_add_right hpaths _
      _ = L * (μ + 2 * d) := by ring
  omega

end WLUpper
