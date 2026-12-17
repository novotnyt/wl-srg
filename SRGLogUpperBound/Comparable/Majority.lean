/-
# Proposition 5.1: the majority set `W` and the marked classes

Let `Σ` be a set of `4b` singletons and `Y = N(Σ)`. The set
`W = {v ∉ Σ ∪ Y : |N(v) ∩ Y| ≥ 2bμ}` is visible and has more than `n/2` vertices
(`two_mul_card_W`). For distinct `v, w ∈ W`, at least `b` classes inside `Y` meet
`N(v) \ N(w)` (`exists_marks`).
-/
import SRGLogUpperBound.Comparable.Lemma52

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- A Bonferroni inequality: `∑ |A_i| ≤ |⋃ A_i| + ∑_{i ≠ j} |A_i ∩ A_j|`. -/
theorem sum_card_le_card_biUnion_add {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A : ι → Finset V) :
    ∑ i ∈ I, #(A i) ≤ #(I.biUnion A) + ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) := by
  classical
  set U := I.biUnion A
  set k : V → ℕ := fun u => #(I.filter fun i => u ∈ A i)
  have h1 : ∑ i ∈ I, #(A i) = ∑ u ∈ U, k u := by
    have : ∀ i ∈ I, #(A i) = ∑ u ∈ U, if u ∈ A i then 1 else 0 := by
      intro i hi
      rw [← card_filter]
      congr 1
      ext u
      simp only [mem_filter, U, mem_biUnion]
      exact ⟨fun h => ⟨⟨i, hi, h⟩, h⟩, fun h => h.2⟩
    rw [sum_congr rfl this, sum_comm]
    simp only [k, card_filter]
  have h2 : ∑ p ∈ I.offDiag, #(A p.1 ∩ A p.2) = ∑ u ∈ U, #((I.filter fun i => u ∈ A i).offDiag) := by
    have : ∀ p ∈ I.offDiag, #(A p.1 ∩ A p.2) =
        ∑ u ∈ U, if u ∈ A p.1 ∧ u ∈ A p.2 then 1 else 0 := by
      intro p hp
      rw [← card_filter]
      congr 1
      ext u
      simp only [mem_filter, mem_inter, U, mem_biUnion]
      exact ⟨fun h => ⟨⟨p.1, (mem_offDiag.1 hp).1, h.1⟩, h⟩, fun h => h.2⟩
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag]
    tauto
  have hx : ∀ x : ℕ, x ≤ 1 + (x * x - x) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h1 : x ≤ x * x := Nat.le_mul_self x
      have h2 : 2 * x ≤ x * x + 1 := by nlinarith
      omega
  rw [h1, h2, card_eq_sum_ones U, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [offDiag_card]
  exact hx (k u)

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

omit H in
theorem vis_of_subset_sing {S Sg : Finset V} (hSg : Sg ⊆ sing G S) : Vis G S Sg := by
  have : Sg = Sg.biUnion fun s => {s} := by ext; simp
  rw [this]
  exact Vis.biUnion fun s hs => vis_singleton_of_sing (hSg hs)

omit H in
theorem vis_nbhd_of_sing {S : Finset V} {s : V} (hs : s ∈ sing G S) : Vis G S (nbhd G s) := by
  rw [nbhd_eq_nbhdSet (G := G)]; exact (vis_singleton_of_sing hs).nbhdSet

/-- `Y = N(Σ)`. -/
def Yset (G : SimpleGraph V) [DecidableRel G.Adj] (Sg : Finset V) : Finset V :=
  Sg.biUnion (nbhd G)

/-- `W = {v ∉ Σ ∪ Y : |N(v) ∩ Y| ≥ 2bμ}`. -/
noncomputable def Wset (Sg : Finset V) : Finset V :=
  (univ.filter fun v => 2 * H.b * μ ≤ #(nbhd G v ∩ Yset G Sg)) \ (Sg ∪ Yset G Sg)

omit H in
theorem vis_Yset {S Sg : Finset V} (hSg : Sg ⊆ sing G S) : Vis G S (Yset G Sg) :=
  Vis.biUnion fun _s hs => vis_nbhd_of_sing (hSg hs)

theorem vis_Wset {S Sg : Finset V} (hSg : Sg ⊆ sing G S) : Vis G S (H.Wset Sg) :=
  ((vis_Yset hSg).filter_card _).sdiff ((vis_of_subset_sing hSg).union (vis_Yset hSg))

theorem mem_Wset {Sg : Finset V} {v : V} :
    v ∈ H.Wset Sg ↔ 2 * H.b * μ ≤ #(nbhd G v ∩ Yset G Sg) ∧ v ∉ Sg ∧ v ∉ Yset G Sg := by
  simp [Wset]

omit H in
theorem not_adj_of_not_mem_Y {Sg : Finset V} {v s : V} (hs : s ∈ Sg) (hv : v ∉ Yset G Sg) :
    ¬ G.Adj s v := fun h => hv (mem_biUnion.2 ⟨s, hs, (mem_nbhd G).2 h⟩)

/-- **`|W| > n/2`.** -/
theorem two_mul_card_W {Sg : Finset V} (hcard : #Sg = 4 * H.b) : n < 2 * #(H.Wset Sg) := by
  classical
  set Y := Yset G Sg
  set loss : V → ℕ := fun v => ∑ p ∈ Sg.offDiag, #(nbhd G v ∩ (nbhd G p.1 ∩ nbhd G p.2))
  -- vertices outside `Σ ∪ Y` lose at most `loss v`
  have hlow : ∀ v, v ∉ Sg → v ∉ Y → 4 * H.b * μ ≤ #(nbhd G v ∩ Y) + loss v := by
    intro v hvS hvY
    have h1 : ∑ s ∈ Sg, #(nbhd G v ∩ nbhd G s) = 4 * H.b * μ := by
      rw [sum_congr rfl fun s hs => card_inter_of_not_adj H.srg (fun h => hvS (by rw [h]; exact hs))
        fun h => not_adj_of_not_mem_Y hs hvY h.symm, sum_const, smul_eq_mul, hcard]
    have h2 := sum_card_le_card_biUnion_add Sg fun s => nbhd G v ∩ nbhd G s
    have h3 : Sg.biUnion (fun s => nbhd G v ∩ nbhd G s) = nbhd G v ∩ Y := by
      ext x
      simp only [mem_biUnion, mem_inter, Y, Yset]
      constructor
      · rintro ⟨s, hs, h1, h2⟩; exact ⟨h1, s, hs, h2⟩
      · rintro ⟨h1, s, hs, h2⟩; exact ⟨s, hs, h1, h2⟩
    have h4 : ∀ p ∈ Sg.offDiag, (nbhd G v ∩ nbhd G p.1) ∩ (nbhd G v ∩ nbhd G p.2) =
        nbhd G v ∩ (nbhd G p.1 ∩ nbhd G p.2) := fun p _ => by
      ext; simp only [mem_inter]; tauto
    have h5 : ∑ p ∈ Sg.offDiag, #((nbhd G v ∩ nbhd G p.1) ∩ (nbhd G v ∩ nbhd G p.2)) = loss v :=
      sum_congr rfl fun p hp => by rw [h4 p hp]
    rw [h3, h5] at h2
    omega
  -- the total loss is small
  have hloss : 4 * ∑ v, loss v ≤ H.b * μ * n := by
    have h1 : ∑ v, loss v = ∑ p ∈ Sg.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) * d := by
      simp only [loss]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_card_inter_comm (G := G) univ (nbhd G p.1 ∩ nbhd G p.2),
        sum_congr rfl fun u _ => by rw [inter_univ, card_nbhd H.srg u], sum_const, smul_eq_mul]
    have h2 : ∑ p ∈ Sg.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) * d ≤
        #Sg.offDiag * (8 * μ * d) := by
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      exact Nat.mul_le_mul_right _ (H.codeg_le (mem_offDiag.1 hp).2.2)
    have h3 : #Sg.offDiag ≤ 16 * (H.b * H.b) := by
      rw [offDiag_card, hcard]
      have : 4 * H.b * (4 * H.b) = 16 * (H.b * H.b) := by ring
      omega
    have h4 := H.b_mul_le
    calc 4 * ∑ v, loss v ≤ 4 * (16 * (H.b * H.b) * (8 * μ * d)) := by
          rw [h1]; exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ h3))
      _ = H.b * μ * (512 * d * H.b) := by ring
      _ ≤ H.b * μ * n := Nat.mul_le_mul_left _ h4
  set Bad := univ.filter fun v => 2 * H.b * μ ≤ loss v
  have hBad : 8 * #Bad ≤ n := by
    have h1 : #Bad * (2 * H.b * μ) ≤ ∑ v, loss v := by
      rw [← smul_eq_mul, ← sum_const]
      exact (sum_le_sum fun v hv => (mem_filter.1 hv).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    have hbμ : 0 < H.b * μ := Nat.mul_pos (by have := H.b_ge; omega) H.mu_pos
    have : H.b * μ * (8 * #Bad) ≤ H.b * μ * n := by
      calc H.b * μ * (8 * #Bad) = 4 * (#Bad * (2 * H.b * μ)) := by ring
        _ ≤ 4 * ∑ v, loss v := Nat.mul_le_mul_left _ h1
        _ ≤ _ := hloss
    exact Nat.le_of_mul_le_mul_left this hbμ
  have hSY : 64 * #(Sg ∪ Y) ≤ n := by
    have h1 : #Y ≤ #Sg * d := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun s _ => card_nbhd H.srg s, sum_const, smul_eq_mul]
    have h2 := card_union_le Sg Y
    have h3 := H.b_mul_le
    have hd := H.d_pos
    have : 4 * H.b ≤ 4 * H.b * d := Nat.le_mul_of_pos_right _ hd
    rw [hcard] at h1
    nlinarith
  have hcover : (univ : Finset V) ⊆ H.Wset Sg ∪ Bad ∪ (Sg ∪ Y) := by
    intro v _
    by_cases hv : v ∈ Sg ∪ Y
    · exact mem_union_right _ hv
    by_cases hb : v ∈ Bad
    · exact mem_union_left _ (mem_union_right _ hb)
    refine mem_union_left _ (mem_union_left _ ?_)
    rw [mem_union, not_or] at hv
    have hl := hlow v hv.1 hv.2
    have : loss v < 2 * H.b * μ := by
      by_contra h; push Not at h; exact hb (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [mem_Wset]
    exact ⟨by nlinarith, hv.1, hv.2⟩
  have h := card_le_card hcover
  rw [card_univ, H.card_eq] at h
  have h1 := card_union_le (H.Wset Sg ∪ Bad) (Sg ∪ Y)
  have h2 := card_union_le (H.Wset Sg) Bad
  have hn : 0 < n := by have := H.half; omega
  omega

/-- **The marks.** For distinct `v, w ∈ W`, at least `b` classes inside `Y` meet `N(v) \ N(w)`;
each contains at most `μ` neighbours of `v`. -/
theorem exists_marks {S Sg : Finset V} (hSg : Sg ⊆ sing G S) {v w : V}
    (hv : v ∈ H.Wset Sg) (_hw : w ∈ H.Wset Sg) (hvw : v ≠ w) :
    ∃ M ⊆ classes G S, #M = H.b ∧ ∀ K ∈ M, (K ∩ (nbhd G v \ nbhd G w)).Nonempty := by
  classical
  set Y := Yset G Sg
  obtain ⟨hvY2, hvS, hvY⟩ := (H.mem_Wset).1 hv
  have hvY2' : 2 * H.b * μ ≤ #(nbhd G v ∩ Y) := hvY2
  set M₀ := (classes G S).filter fun K => K ⊆ Y ∧ (K ∩ (nbhd G v \ nbhd G w)).Nonempty
  set T := (nbhd G v ∩ Y) \ nbhd G w
  have hT : H.b * μ ≤ #T := by
    have h1 : #T + #((nbhd G v ∩ Y) ∩ nbhd G w) = #(nbhd G v ∩ Y) :=
      card_sdiff_add_card_inter _ _
    have h2 : #((nbhd G v ∩ Y) ∩ nbhd G w) ≤ 8 * μ :=
      (card_le_card fun x hx => by
        simp only [mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩).trans (H.codeg_le hvw)
    have h3 := H.b_ge
    have : 8 * μ ≤ H.b * μ := Nat.mul_le_mul_right _ (by omega)
    have : 2 * H.b * μ = H.b * μ + H.b * μ := by ring
    omega
  have hcover : T ⊆ M₀.biUnion fun K => K ∩ nbhd G v := by
    intro y hy
    obtain ⟨⟨hyv, hyY⟩, hyw⟩ := by simpa [T] using hy
    refine mem_biUnion.2 ⟨cls G S y, mem_filter.2 ⟨mem_classes.2 ⟨y, rfl⟩,
      cls_subset_of_vis (vis_Yset hSg) hyY, ⟨y, mem_inter.2 ⟨mem_cls_self, ?_⟩⟩⟩,
      mem_inter.2 ⟨mem_cls_self, (mem_nbhd G).2 hyv⟩⟩
    exact mem_sdiff.2 ⟨(mem_nbhd G).2 hyv, by simpa using hyw⟩
  have hK : ∀ K ∈ M₀, #(K ∩ nbhd G v) ≤ μ := by
    intro K hK
    obtain ⟨hKcls, hKY, ⟨x, hx⟩⟩ := by simpa [M₀] using hK
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.1 (hKY (mem_inter.1 hx).1)
    have hKs : K ⊆ nbhd G s := by
      rw [← cls_eq_of_mem hKcls (mem_inter.1 hx).1]
      exact cls_subset_of_vis (vis_nbhd_of_sing (hSg hs)) hxs
    calc #(K ∩ nbhd G v) ≤ #(nbhd G s ∩ nbhd G v) := card_le_card (inter_subset_inter_right hKs)
      _ = μ := card_inter_of_not_adj H.srg (fun h => hvS (h ▸ hs))
          (not_adj_of_not_mem_Y hs hvY)
  have hM₀ : H.b ≤ #M₀ := by
    have h1 : H.b * μ ≤ #M₀ * μ := by
      calc H.b * μ ≤ #T := hT
        _ ≤ #(M₀.biUnion fun K => K ∩ nbhd G v) := card_le_card hcover
        _ ≤ ∑ K ∈ M₀, #(K ∩ nbhd G v) := card_biUnion_le
        _ ≤ #M₀ * μ := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hK
    exact Nat.le_of_mul_le_mul_right h1 H.mu_pos
  obtain ⟨M, hM, hMcard⟩ := exists_subset_card_eq hM₀
  refine ⟨M, hM.trans (filter_subset _ _), hMcard, fun K hK => ?_⟩
  exact (mem_filter.1 (hM hK)).2.2

end CmpSetting

end WLUpper
