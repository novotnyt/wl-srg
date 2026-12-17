import SRGLogUpperBound.GeometricCase.Spread
import SRGLogUpperBound.Progress.Corollary

/-! # The geometric trial, Section 4 of `wl-srg-version5.tex`

We sample a block and a point independently and also individualise two blocks
through that point. This uses at most three entries. The two marginals are the
same as in the random edge trial and suffice for the progress lemma.
-/

open Finset
namespace WLUpper.Geo.Geom

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {G : SimpleGraph V} [DecidableRel G.Adj] {m t : ℕ} (g : Geom G P m t)

noncomputable def label (b : V) (u : P) : ℝ := if u ∈ g.blk b then t else 0

def entries (a b : P → V) (ω : V × P) : Finset V := {ω.1, a ω.2, b ω.2}

omit [DecidableEq V] [Fintype P] [DecidableRel G.Adj] in
theorem choose_blocks (ht : 2 ≤ t) (z : P) :
    ∃ a b, a ≠ b ∧ z ∈ g.blk a ∩ g.blk b := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < #(g.star z) by rw [g.card_star]; omega)
  exact ⟨a, b, hab, mem_inter.mpr ⟨g.mem_star.mp ha, g.mem_star.mp hb⟩⟩

theorem rules (hm : 3 ≤ m) (ht : (m - 1)^2 + m^2 + 2 < t)
    {a b : P → V} (hab : ∀ z, a z ≠ b z ∧ z ∈ g.blk (a z) ∩ g.blk (b z))
    (D : FDist (V × P)) :
    ListRules G g.Test D (entries a b) (fun ω => g.label ω.1) (fun ω => g.gamma ω.2) (m-1) := by
  classical
  have hsing {S : Finset V} {ω} {x y : V} {ψ : Setoid V}
      (h : IsCont G (S ∪ entries a b ω) x y ψ) {v} (hv : v ∈ entries a b ω) :
      IsSing ψ v := fun w hw => crp_indiv (mem_union_right _ hv) (h.2.1 _ _ (ψ.symm' hw))
  refine ⟨fun ω u => by unfold label; split <;> positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω u v h
    obtain ⟨hu, hv, c, hc, huc, hvc⟩ := g.mem_gamma.mp h
    exact g.mem_gamma.mpr ⟨hv, hu, c, hc, hvc, huc⟩
  · rintro ω u ⟨v, h⟩
    obtain ⟨hu, -, c, hc, huc, -⟩ := g.mem_gamma.mp h
    exact g.mem_gamma.mpr ⟨hu, hu, c, hc, huc, huc⟩
  · intro ω u
    rcases (g.gamma ω.2 u).eq_empty_or_nonempty with h | h
    · simp [h]
    · exact (g.gamma_size _ _ h).le
  · intro ω _ S x y _ _ u L hL hu
    have hub : u ∈ g.blk ω.1 := by
      by_contra h
      simp [label, h] at hu
    refine ⟨fun h => hL.1 (mem_filter.mp h).1, fun ψ hψ T hT huT => ?_⟩
    have h := g.restrict ht (by omega) hT (hsing hψ (v := ω.1) (by simp [entries]))
    obtain ⟨w, hw⟩ := hL.2 ψ (hψ.mono subset_union_left) _ h (mem_inter.mpr ⟨huT, hub⟩)
    obtain ⟨hwL, hw'⟩ := mem_inter.mp hw
    obtain ⟨hwT, hwb⟩ := mem_inter.mp hw'
    exact ⟨w, mem_inter.mpr ⟨mem_filter.mpr ⟨hwL, by simp [label, hwb, hub]⟩, hwT⟩⟩
  · intro ω _ S x y _ _ u L hL w hw hn
    refine ⟨hn, fun ψ hψ T hT hwT => ?_⟩
    have hz := g.readable_point hψ.1 (hsing hψ (v := a ω.2) (by simp [entries]))
      (hsing hψ (v := b ω.2) (by simp [entries])) (hab ω.2).1 (hab ω.2).2 (by omega) ht
    have symm (u v) (h : v ∈ g.gamma ω.2 u) : u ∈ g.gamma ω.2 v := by
      obtain ⟨hu, hv, c, hc, huc, hvc⟩ := g.mem_gamma.mp h
      exact g.mem_gamma.mpr ⟨hv, hu, c, hc, hvc, huc⟩
    obtain ⟨v, hv⟩ := hL.2 ψ (hψ.mono subset_union_left) _ (g.spread ht hz hT)
      (mem_biUnion.mpr ⟨w, hwT, symm _ _ hw⟩)
    obtain ⟨hvL, hv'⟩ := mem_inter.mp hv
    obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp hv'
    exact ⟨q, mem_inter.mpr ⟨mem_biUnion.mpr ⟨v, hvL, symm _ _ hvq⟩, hq⟩⟩

theorem weight (hm : 3 ≤ m) (S : Finset V) (x y : V) (hne : x ≠ y) (hs : crp G S x y) :
    1 / 3 ≤ tieWt G g.Test univ S x y := by
  let A := g.blk x \ g.blk y
  have hA : m ≤ #A + 1 := by
    have h := card_sdiff_add_card_inter (g.blk x) (g.blk y)
    rw [g.card_blk] at h
    unfold A
    have := g.card_inter_le_one hne
    omega
  have h (u) (hu : u ∈ A) : 1 / (m : ℝ) ≤ listWeight G g.Test S x y u := by
    obtain ⟨hx, hy⟩ := mem_sdiff.mp hu
    have hl : IsList G g.Test S x y u (g.blk y) := by
      refine ⟨hy, fun ψ hψ T hT hut => ?_⟩
      rw [← card_pos, ← (hT hψ.1).1 x y hψ.2.2]
      exact card_pos.mpr ⟨u, mem_inter.mpr ⟨hx, hut⟩⟩
    simpa [g.card_blk] using one_div_card_le_wt g.test_univ hs hl
  refine le_trans ?_ ((sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ A) (fun _ _ _ => wt_nonneg)))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by norm_num)
    (by exact_mod_cast (show 0 < m by omega))]
  norm_cast
  omega

omit [DecidableRel G.Adj] in
theorem reach (hm : 3 ≤ m) (hp : Fintype.card P ≤ t * m) (u : P) :
    (m - 1) * Fintype.card P ≤ 3 * ∑ z : P, #((g.gamma z u).erase u) := by
  let A := (g.star u).biUnion fun b => (g.blk b).erase u
  have hc : #A = t * (m-1) := by
    have hd : Set.PairwiseDisjoint (↑(g.star u)) (fun b => (g.blk b).erase u) := by
      intro b hb c hc hbc
      apply disjoint_left.mpr
      intro z hz hz'
      exact hbc (g.uniq (mem_erase.mp hz).1 (mem_erase.mp hz).2 (g.mem_star.mp hb)
        (mem_erase.mp hz').2 (g.mem_star.mp hc))
    unfold A
    rw [card_biUnion hd]
    refine Eq.trans ?_ (congrArg (fun k => k * (m-1)) (g.card_star u))
    exact sum_const_nat fun b hb => by
      rw [card_erase_of_mem (g.mem_star.mp hb), g.card_blk]
  have h : #A * (m - 2) ≤ ∑ z : P, #((g.gamma z u).erase u) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => Nat.zero_le _))
    apply le_of_eq
    symm
    apply sum_const_nat
    intro z hz
    obtain ⟨b, hb, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hzb⟩ := mem_erase.mp hz
    have hu := g.mem_star.mp hb
    rw [g.gamma_eq hne.symm hzb hu, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hu⟩),
      card_erase_of_mem hzb, g.card_blk]
    omega
  rw [hc] at h
  calc
    _ ≤ (m - 1) * (t * m) := Nat.mul_le_mul_left _ hp
    _ = t * (m - 1) * m := by ring
    _ ≤ t * (m - 1) * (3 * (m - 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (t * (m - 1) * (m - 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

omit [DecidableRel G.Adj] in
theorem overlap (hp : t * (m - 1) ≤ Fintype.card P) {u v : P} (hne : v ≠ u) :
    t * (∑ z : P, #(g.gamma z u ∩ g.gamma z v)) ≤ Fintype.card P * (m - 1) := by
  let A := univ.filter fun z => (g.gamma z u ∩ g.gamma z v).Nonempty
  have h (z) (hz : z ∈ A) : ∃ b, u ∈ g.blk b ∧ v ∈ g.blk b ∧ z ∈ (g.blk b).erase u := by
    obtain ⟨w, hw⟩ := (mem_filter.mp hz).2
    obtain ⟨hu, hwz, b, hzb, hub, hwb⟩ := g.mem_gamma.mp (mem_inter.mp hw).1
    obtain ⟨-, -, c, hzc, hvc, hwc⟩ := g.mem_gamma.mp (mem_inter.mp hw).2
    have he := g.uniq hwz hwc hzc hwb hzb
    subst c
    exact ⟨b, hub, hvc, mem_erase.mpr ⟨hu.symm, hzb⟩⟩
  have hc : #A ≤ m - 1 := by
    rcases A.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · simp [h0]
    obtain ⟨b, hu, hv, -⟩ := h z hz
    have hs : A ⊆ (g.blk b).erase u := by
      intro w hw
      obtain ⟨c, hu', hv', hw'⟩ := h w hw
      rwa [g.uniq hne hv' hu' hv hu] at hw'
    simpa [card_erase_of_mem hu, g.card_blk] using card_le_card hs
  have hs : (∑ z : P, #(g.gamma z u ∩ g.gamma z v)) ≤ #A * (m - 1) := by
    rw [← sum_subset (subset_univ A) (f := fun z => #(g.gamma z u ∩ g.gamma z v))
      (by intro z _ hz; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
        (fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩))))]
    refine (sum_le_sum (g := fun _ => m - 1) ?_).trans (by simp)
    intro z hz
    have hne' := (mem_filter.mp hz).2
    exact (card_le_card inter_subset_left).trans
      (g.gamma_size z u (hne'.mono inter_subset_left)).le
  refine (Nat.mul_le_mul_left t hs).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left t hc).trans hp)

include g in
theorem discrete (hm : 3 ≤ m) (ht : 2*m^2 + 3 ≤ t)
    (hp : Fintype.card P ≤ t * m) (hp' : t * (m - 1) ≤ Fintype.card P)
    (hn : Fintype.card V * m = Fintype.card P * t) :
    ∃ S : Finset V, (#S : ℝ) ≤ ProgressHyp.coeff 3 3 * (Real.logb 2 (Fintype.card V) + 1) ∧
      Discrete G S := by
  have ht0 : 12 ≤ t := by nlinarith
  have hat : (m - 1)^2 + m^2 + 2 < t := by
    have := Nat.pow_le_pow_left (Nat.sub_le m 1) 2
    omega
  have hmt : m ≤ t := by nlinarith
  have hp0 : 0 < Fintype.card P := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hp'
  have hn₁ : Fintype.card P ≤ Fintype.card V := Nat.le_of_mul_le_mul_right
    (by rw [hn]; exact Nat.mul_le_mul_left _ hmt) (by omega : 0 < m)
  have hn₀ : 0 < Fintype.card V := hp0.trans_le hn₁
  have := Fintype.card_pos_iff.mp hn₀
  have := Fintype.card_pos_iff.mp hp0
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn₀
  have hp'' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hp0
  have h1 : Fintype.card V ≤ t*t := Nat.le_of_mul_le_mul_right (by
    rw [hn]; nlinarith [Nat.mul_le_mul_right t hp]) (by omega : 0 < m)
  have h2 : t*t ≤ 3 * Fintype.card V := Nat.le_of_mul_le_mul_right (by
    rw [mul_assoc 3, hn]
    nlinarith [Nat.mul_le_mul_right t ((Nat.mul_le_mul_left t
      (show m ≤ 3*(m-1) by omega)).trans (by nlinarith : t * (3*(m-1)) ≤ 3 * Fintype.card P))])
    (by omega : 0 < m)
  have h2' : (t : ℝ) * t ≤ 3 * (Fintype.card V : ℝ) := by exact_mod_cast h2
  choose a b hab using g.choose_blocks (by omega)
  let D := (FDist.uniform V).prod (FDist.uniform P)
  have marg (f : V → ℝ) : D.exp (fun ω => f ω.1) = (∑ a, f a) / Fintype.card V := by
    rw [FDist.exp_prod]
    simp only [FDist.exp_const]
    exact FDist.exp_uniform f
  have H : ProgressHyp G g.Test D (entries a b) (fun ω => g.label ω.1)
      (fun ω => g.gamma ω.2) (m-1) univ 3 (1 / t) := by
    refine ⟨g.test_univ, g.rules hm hat hab D, by omega, by norm_num, by positivity, g.weight hm,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω _ u h
      unfold label at *
      split_ifs at * <;> norm_num at *
      exact_mod_cast ht0
    · intro u _
      rw [marg (fun c => g.label c u)]
      simp only [label, ← sum_filter,
        sum_const, nsmul_eq_mul]
      rw [show #(univ.filter fun b => u ∈ g.blk b) = t from g.card_star u,
        le_div_iff₀ hn', one_mul]
      exact_mod_cast h1
    · intro u _ v hv
      have he (c : V) : g.label c u * g.label c v =
          if u ∈ g.blk c ∧ v ∈ g.blk c then (t : ℝ)*t else 0 := by
        unfold label
        split_ifs <;> simp_all only [zero_mul, mul_zero] <;> tauto
      rw [marg (fun c => g.label c u * g.label c v)]
      simp only [he, ← sum_filter,
        sum_const, nsmul_eq_mul]
      rw [div_le_iff₀ hn']
      have hc : (#(univ.filter fun c => u ∈ g.blk c ∧ v ∈ g.blk c) : ℝ) ≤ 1 :=
        by exact_mod_cast g.card_through_le_one hv.symm
      exact (mul_le_of_le_one_left (by positivity) hc).trans h2'
    · intro u _
      have he (c : V) : g.label c u ^ 2 = if u ∈ g.blk c then (t : ℝ)*t else 0 := by
        unfold label
        split <;> simp [sq]
      rw [marg (fun c => g.label c u ^ 2)]
      simp only [he, ← sum_filter,
        sum_const, nsmul_eq_mul]
      rw [show #(univ.filter fun b => u ∈ g.blk b) = t from g.card_star u]
      field_simp
      nlinarith
    · intro u _
      rw [FDist.exp_prod]
      simp only [FDist.exp_uniform (α := P), FDist.exp_const, inter_univ]
      rw [div_le_div_iff₀ (by norm_num) hp'', mul_comm _ (3 : ℝ)]
      exact_mod_cast g.reach hm hp u
    · intro u _ v hv
      rw [FDist.exp_prod]
      simp only [FDist.exp_uniform (α := P), FDist.exp_const]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hp'' ht', mul_comm _ (t : ℝ),
        mul_comm _ (Fintype.card P : ℝ)]
      exact_mod_cast g.overlap hp' hv
  obtain ⟨S, hS, hD⟩ := H.discrete rfl (by simpa using hn₁) hn₀ ∅ (k := 3)
    (fun ω _ T _ => (card_union_le _ _).trans (Nat.add_le_add_left (by
      unfold entries
      exact (card_insert_le _ _).trans (by
        have := card_insert_le (a ω.2) {b ω.2}
        simp only [card_singleton] at this
        omega)) _))
  exact ⟨S, by simpa using hS, hD⟩

end WLUpper.Geo.Geom
