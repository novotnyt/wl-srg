/-
# Dense parts (proof of Lemma 12.4, second part)

Let `S` be a set of at most `L` vertices spanning more than `tL²` ordered edges, where `μ` is
small compared with `t³L`. Then `S` contains a clique of size at least `tL/4` (`dense_clique`):
at least `tL/2` vertices have more than `tL/2` neighbours in `S`, one of them has few non-edges
in its neighbourhood (each non-edge has only `μ` common neighbours), and the members of this
neighbourhood adjacent to three quarters of it are pairwise adjacent.

Repeating this (`dense_extract`), a set of at most `L` vertices splits into the closures of at
most `4/t` such cliques and a remainder spanning at most `tL²` ordered edges.
-/
import SRGLogUpperBound.Outside.Clique12

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

theorem card_nbhd_inter_eq_sum (S : Finset V) (x : V) :
    (#(nbhd G x ∩ S) : ℝ) = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  rw [sum_boole, inter_comm, ← filter_mem_eq_inter]
  simp only [mem_nbhd]

theorem eST_self_eq_sum (S : Finset V) :
    (eST G S S : ℝ) = ∑ x ∈ S, (#(nbhd G x ∩ S) : ℝ) := by
  unfold eST
  rw [card_filter, sum_product]
  push_cast
  exact sum_congr rfl fun x _ => (card_nbhd_inter_eq_sum S x).symm

/-- Many vertices of high degree in a set with many edges. -/
theorem many_high {S : Finset V} {L t : ℝ} (hSL : (#S : ℝ) ≤ L) (hL : 0 < L) (ht : 0 < t)
    (he : t * L ^ 2 < eST G S S) :
    t * L / 2 < #(S.filter fun x => t * L / 2 < #(nbhd G x ∩ S)) := by
  set Hi := S.filter fun x => t * L / 2 < (#(nbhd G x ∩ S) : ℝ)
  rw [eST_self_eq_sum, ← sum_filter_add_sum_filter_not S
    (fun x => t * L / 2 < (#(nbhd G x ∩ S) : ℝ))] at he
  have h1 : ∑ x ∈ Hi, (#(nbhd G x ∩ S) : ℝ) ≤ #Hi * L := by
    calc ∑ x ∈ Hi, (#(nbhd G x ∩ S) : ℝ) ≤ ∑ x ∈ Hi, L := sum_le_sum fun x _ => by
          have : #(nbhd G x ∩ S) ≤ #S := card_le_card inter_subset_right
          have : (#(nbhd G x ∩ S) : ℝ) ≤ #S := by exact_mod_cast this
          linarith
      _ = #Hi * L := by rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ S.filter (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ)),
      (#(nbhd G x ∩ S) : ℝ) ≤ L * (t * L / 2) := by
    calc _ ≤ ∑ x ∈ S.filter (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ)), t * L / 2 :=
          sum_le_sum fun x hx => le_of_not_gt (mem_filter.1 hx).2
      _ = #(S.filter (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ))) * (t * L / 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ L * (t * L / 2) := by
          have h3 : (#(S.filter (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ))) : ℝ) ≤ L := by
            have := card_filter_le S (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ))
            have : (#(S.filter (fun x => ¬ t * L / 2 < (#(nbhd G x ∩ S) : ℝ))) : ℝ) ≤ #S := by
              exact_mod_cast this
            linarith
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have : t * L ^ 2 / 2 < #Hi * L := by nlinarith
  rw [show t * L ^ 2 / 2 = t * L / 2 * L by ring] at this
  exact lt_of_mul_lt_mul_right this hL.le

theorem nbhd_inter_eq_filter (S : Finset V) (x : V) : nbhd G x ∩ S = S.filter (G.Adj x) := by
  ext y; simp [and_comm]

variable (G) in
/-- The non-neighbours of `y` among the neighbours of `x` in `S`. -/
noncomputable def nnS (S : Finset V) (x y : V) : ℝ :=
  #((nbhd G x ∩ S).filter fun z => z ≠ y ∧ ¬ G.Adj y z)

theorem nnS_nonneg (S : Finset V) (x y : V) : 0 ≤ nnS G S x y := Nat.cast_nonneg _

/-- Each non-edge has at most `μ` common neighbours, so the neighbourhoods in `S` contain at most
`|S|²μ` non-edges in total. -/
theorem sum_nnS_le (h : G.IsSRGWith n d ℓ μ) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ nbhd G x ∩ S, nnS G S x y ≤ (#S : ℝ) ^ 2 * μ := by
  have e : ∀ x, ∑ y ∈ nbhd G x ∩ S, nnS G S x y = ∑ y ∈ S, ∑ z ∈ S,
      if G.Adj x y ∧ G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z then (1 : ℝ) else 0 := by
    intro x
    rw [nbhd_inter_eq_filter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold nnS
    rw [nbhd_inter_eq_filter, filter_filter, card_filter]
    push_cast
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy]
      exact sum_congr rfl fun z _ => by simp only [hxy, true_and]
    · rw [if_neg hxy]
      exact (sum_eq_zero fun z _ => by simp only [hxy, false_and, if_false]).symm
  simp only [e]
  rw [sum_comm]
  calc ∑ y ∈ S, ∑ x ∈ S, ∑ z ∈ S,
        (if G.Adj x y ∧ G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z then (1 : ℝ) else 0)
      = ∑ y ∈ S, ∑ z ∈ S, ∑ x ∈ S,
        (if G.Adj x y ∧ G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z then (1 : ℝ) else 0) :=
        sum_congr rfl fun y _ => sum_comm
    _ ≤ ∑ y ∈ S, ∑ z ∈ S, (μ : ℝ) := by
        refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
        by_cases hyz : z ≠ y ∧ ¬ G.Adj y z
        · rw [sum_boole]
          have : #(S.filter fun x => G.Adj x y ∧ G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z) ≤ μ := by
            rw [← card_inter_of_not_adj h (Ne.symm hyz.1) hyz.2]
            refine card_le_card fun x hx => ?_
            have hx' := (mem_filter.1 hx).2
            exact mem_inter.2 ⟨(mem_nbhd G).2 (G.adj_symm hx'.1), (mem_nbhd G).2 (G.adj_symm hx'.2.1)⟩
          exact_mod_cast this
        · rw [sum_eq_zero fun x _ => if_neg fun hc => hyz hc.2.2]
          exact Nat.cast_nonneg _
    _ = (#S : ℝ) ^ 2 * μ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- **Dense parts contain large cliques.** -/
theorem dense_clique (h : G.IsSRGWith n d ℓ μ) {S : Finset V} {L t : ℝ} (hSL : (#S : ℝ) ≤ L)
    (ht : 0 < t) (hμ1 : 64 * (μ : ℝ) ≤ t ^ 3 * L) (hμ2 : 4 * (μ : ℝ) + 8 < t * L)
    (he : t * L ^ 2 < eST G S S) :
    ∃ Y ⊆ S, IsCl G Y ∧ t * L / 4 ≤ #Y := by
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hL : 0 < L := by
    by_contra hc
    push Not at hc
    have : t * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hc
    linarith
  have hHi := many_high hSL hL ht he
  set Hi := S.filter fun x => t * L / 2 < (#(nbhd G x ∩ S) : ℝ) with hHidef
  have hHine : Hi.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #Hi := lt_trans (by positivity) hHi
    exact_mod_cast this
  set ne : V → ℝ := fun x => ∑ y ∈ nbhd G x ∩ S, nnS G S x y with hnedef
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image Hi ne hHine
  have hne0 : ∀ x, 0 ≤ ne x := fun x => sum_nonneg fun y _ => nnS_nonneg S x y
  have hsum : (#Hi : ℝ) * ne x₀ ≤ (#S : ℝ) ^ 2 * μ := by
    calc (#Hi : ℝ) * ne x₀ = ∑ x ∈ Hi, ne x₀ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Hi, ne x := sum_le_sum fun x hx => hmin x hx
      _ ≤ ∑ x ∈ S, ne x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hne0 x
      _ ≤ _ := sum_nnS_le h S
  set X := nbhd G x₀ ∩ S with hXdef
  have hX : t * L / 2 < #X := (mem_filter.1 hx₀).2
  have hne : ne x₀ * (t * L / 2) ≤ L ^ 2 * μ := by
    have h1 : ne x₀ * (t * L / 2) ≤ ne x₀ * #Hi := mul_le_mul_of_nonneg_left hHi.le (hne0 x₀)
    have h2 : (#S : ℝ) ^ 2 * μ ≤ L ^ 2 * μ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSL 2) hμ0
    have h3 : ne x₀ * #Hi = #Hi * ne x₀ := mul_comm _ _
    linarith
  set Y := X.filter fun y => 4 * nnS G S x₀ y ≤ #X with hYdef
  set Bd := X.filter fun y => ¬ (4 * nnS G S x₀ y ≤ #X) with hBd
  have hbad : (#Bd : ℝ) * #X ≤ 4 * ne x₀ := by
    have h1 : ∑ y ∈ Bd, (#X : ℝ) ≤ ∑ y ∈ Bd, 4 * nnS G S x₀ y :=
      sum_le_sum fun y hy => le_of_lt (not_le.1 (mem_filter.1 hy).2)
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 : ∑ y ∈ Bd, nnS G S x₀ y ≤ ne x₀ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => nnS_nonneg S x₀ y
    linarith
  have hcardY : (#Y : ℝ) + #Bd = #X := by
    exact_mod_cast card_filter_add_card_filter_not _
  refine ⟨Y, (filter_subset _ _).trans inter_subset_right, ?_, ?_⟩
  · intro y hy y' hy' hyy'
    by_contra hna
    have hyX := (mem_filter.1 hy).1
    have hy'X := (mem_filter.1 hy').1
    set A := X.filter fun z => z ≠ y ∧ ¬ G.Adj y z with hA
    set B := X.filter fun z => z ≠ y' ∧ ¬ G.Adj y' z with hB
    have hsub : X ⊆ insert y (insert y' (A ∪ B ∪ (nbhd G y ∩ nbhd G y'))) := by
      intro z hz
      by_cases e1 : z = y
      · rw [e1]; exact mem_insert_self _ _
      by_cases e2 : z = y'
      · rw [e2]; exact mem_insert_of_mem (mem_insert_self _ _)
      refine mem_insert_of_mem (mem_insert_of_mem ?_)
      by_cases a1 : G.Adj y z
      · by_cases a2 : G.Adj y' z
        · exact mem_union_right _ (mem_inter.2 ⟨(mem_nbhd G).2 a1, (mem_nbhd G).2 a2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hz, e2, a2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hz, e1, a1⟩))
    have hc := card_le_card hsub
    have h1 := card_insert_le y (insert y' (A ∪ B ∪ (nbhd G y ∩ nbhd G y')))
    have h2 := card_insert_le y' (A ∪ B ∪ (nbhd G y ∩ nbhd G y'))
    have h3 := card_union_le (A ∪ B) (nbhd G y ∩ nbhd G y')
    have h4 := card_union_le A B
    have h5 := card_inter_of_not_adj h hyy' hna
    have hN : #X ≤ 2 + #A + #B + μ := by omega
    have hNR : (#X : ℝ) ≤ 2 + #A + #B + μ := by exact_mod_cast hN
    have hAy : 4 * (#A : ℝ) ≤ #X := (mem_filter.1 hy).2
    have hBy : 4 * (#B : ℝ) ≤ #X := (mem_filter.1 hy').2
    linarith
  · have h1 : (#Bd : ℝ) * #X * (t * L / 2) ≤ 4 * ne x₀ * (t * L / 2) :=
      mul_le_mul_of_nonneg_right hbad (by positivity)
    have h3 : 64 * (μ : ℝ) * L ^ 2 ≤ t ^ 3 * L * L ^ 2 := mul_le_mul_of_nonneg_right hμ1 (sq_nonneg L)
    have h4 : (#Bd : ℝ) * #X * (t * L / 2) ≤ (t * L / 4) * (t * L / 2) * (t * L / 2) := by
      have e : (t * L / 4) * (t * L / 2) * (t * L / 2) = t ^ 3 * L * L ^ 2 / 16 := by ring
      rw [e]; linarith
    have h5 : (#Bd : ℝ) * #X ≤ (t * L / 4) * (t * L / 2) :=
      le_of_mul_le_mul_right h4 (by positivity)
    have h6 : (t * L / 4) * (t * L / 2) < (t * L / 4) * #X :=
      mul_lt_mul_of_pos_left hX (by positivity)
    have hX0 : (0 : ℝ) < #X := lt_trans (by positivity) hX
    have h7 : (#Bd : ℝ) < t * L / 4 := by
      have : (#Bd : ℝ) * #X < (t * L / 4) * #X := lt_of_le_of_lt h5 h6
      exact lt_of_mul_lt_mul_right this hX0.le
    linarith

/-- **Extraction of dense parts.** -/
theorem dense_extract (h : G.IsSRGWith n d ℓ μ) {Λ : Finset V} {L t : ℝ} (hΛL : (#Λ : ℝ) ≤ L)
    (ht : 0 < t) (hμ1 : 64 * (μ : ℝ) ≤ t ^ 3 * L) (hμ2 : 4 * (μ : ℝ) + 8 < t * L) :
    ∀ S ⊆ Λ, ∃ 𝒬 : Finset (Finset V),
      (∀ Q ∈ 𝒬, ∃ Y ⊆ Λ, IsCl G Y ∧ t * L / 4 ≤ #Y ∧ Q = clo G Y) ∧
      (#𝒬 : ℝ) * (t * L / 4) ≤ #S ∧
      (eST G (S \ 𝒬.biUnion id) (S \ 𝒬.biUnion id) : ℝ) ≤ t * L ^ 2 := by
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have htL : 0 < t * L / 4 := by linarith
  suffices H : ∀ N : ℕ, ∀ S : Finset V, #S = N → S ⊆ Λ → ∃ 𝒬 : Finset (Finset V),
      (∀ Q ∈ 𝒬, ∃ Y ⊆ Λ, IsCl G Y ∧ t * L / 4 ≤ #Y ∧ Q = clo G Y) ∧
      (#𝒬 : ℝ) * (t * L / 4) ≤ #S ∧
      (eST G (S \ 𝒬.biUnion id) (S \ 𝒬.biUnion id) : ℝ) ≤ t * L ^ 2 from
    fun S hS => H _ S rfl hS
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hN hS
  by_cases he : (eST G S S : ℝ) ≤ t * L ^ 2
  · exact ⟨∅, by simp, by simp, by simpa using he⟩
  push Not at he
  have hSL : (#S : ℝ) ≤ L := le_trans (by exact_mod_cast card_le_card hS) hΛL
  obtain ⟨Y, hYS, hY, hYc⟩ := dense_clique h hSL ht hμ1 hμ2 he
  set S' := S \ clo G Y with hS'
  have hYsub : Y ⊆ clo G Y := subset_clo hY
  have hcard : (#S' : ℝ) + #Y ≤ #S := by
    have hdis : Disjoint S' Y := disjoint_left.2 fun x hx hxY => (mem_sdiff.1 hx).2 (hYsub hxY)
    have h1 : #(S' ∪ Y) = #S' + #Y := card_union_of_disjoint hdis
    have h2 : #(S' ∪ Y) ≤ #S := card_le_card (union_subset sdiff_subset hYS)
    have : #S' + #Y ≤ #S := by omega
    exact_mod_cast this
  have hlt : #S' < N := by
    have : (#S' : ℝ) < #S := by linarith
    have : #S' < #S := by exact_mod_cast this
    omega
  obtain ⟨𝒬', h1, h2, h3⟩ := ih #S' hlt S' rfl (sdiff_subset.trans hS)
  refine ⟨insert (clo G Y) 𝒬', ?_, ?_, ?_⟩
  · intro Q hQ
    rcases mem_insert.1 hQ with rfl | hQ
    · exact ⟨Y, hYS.trans hS, hY, hYc, rfl⟩
    · exact h1 Q hQ
  · have hc : (#(insert (clo G Y) 𝒬') : ℝ) ≤ #𝒬' + 1 := by exact_mod_cast card_insert_le _ _
    calc (#(insert (clo G Y) 𝒬') : ℝ) * (t * L / 4) ≤ (#𝒬' + 1) * (t * L / 4) :=
          mul_le_mul_of_nonneg_right hc htL.le
      _ = #𝒬' * (t * L / 4) + t * L / 4 := by ring
      _ ≤ #S' + #Y := by linarith
      _ ≤ #S := hcard
  · have e : S \ (insert (clo G Y) 𝒬').biUnion id = S' \ 𝒬'.biUnion id := by
      rw [biUnion_insert, hS', sdiff_sdiff_left]
      rfl
    rw [e]
    exact h3

end WLUpper
