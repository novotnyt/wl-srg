/-
# Tools for counting colour classes

* `exists_ge_of_avg`, `exists_le_of_avg`: a uniformly random vertex is at least (at most) as
  good as the average, phrased with sums.
* `card_eq_sum_classes`: the classes partition the vertex set.
* `ncls_add_card_le`: separating one pair inside each of `p` distinct classes creates `p` new
  classes.
* `exists_paired_subset`: inside a union `U` of non-singleton classes there is a set `Z` of size
  `m` or `m + 1` in which every vertex has a classmate (Claim 5.2.1 uses pairs; this is the
  form we need).
-/
import SRGLogUpperBound.Comparable.Estimates

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S S' : Finset V}

omit [DecidableEq V] in
theorem exists_ge_of_avg [Nonempty V] {f : V → ℝ} {X : ℝ}
    (h : Fintype.card V * X ≤ ∑ z, f z) : ∃ z, X ≤ f z := by
  obtain ⟨z, -, hz⟩ := exists_le_of_sum_le (f := fun _ => X) (g := f) univ_nonempty
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact h)
  exact ⟨z, hz⟩

omit [DecidableEq V] in
theorem exists_le_of_avg [Nonempty V] {f : V → ℝ} {X : ℝ}
    (h : ∑ z, f z ≤ Fintype.card V * X) : ∃ z, f z ≤ X := by
  obtain ⟨z, -, hz⟩ := exists_le_of_sum_le (f := f) (g := fun _ => X) univ_nonempty
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact h)
  exact ⟨z, hz⟩

theorem cls_eq_of_mem {A : Finset V} (hA : A ∈ classes G S) {x : V} (hx : x ∈ A) :
    cls G S x = A := by
  obtain ⟨v, rfl⟩ := mem_classes.1 hA
  rw [cls_eq_iff]
  exact (crp G S).symm' (mem_cls.1 hx)

theorem classes_disjoint {A A' : Finset V} (hA : A ∈ classes G S) (hA' : A' ∈ classes G S)
    (hne : A ≠ A') : Disjoint A A' := by
  rw [disjoint_left]
  intro x hx hx'
  exact hne ((cls_eq_of_mem hA hx).symm.trans (cls_eq_of_mem hA' hx'))

theorem vis_of_mem_classes {A : Finset V} (hA : A ∈ classes G S) : Vis G S A := by
  obtain ⟨v, rfl⟩ := mem_classes.1 hA
  exact vis_cls

/-- The classes partition the vertex set. -/
theorem card_eq_sum_classes (T : Finset V) : #T = ∑ A ∈ classes G S, #(A ∩ T) := by
  have hT : T = (classes G S).biUnion fun A => A ∩ T := by
    ext x
    simp only [mem_biUnion, mem_inter]
    exact ⟨fun hx => ⟨cls G S x, mem_classes.2 ⟨x, rfl⟩, mem_cls_self, hx⟩,
      fun ⟨_, _, _, hx⟩ => hx⟩
  conv_lhs => rw [hT]
  rw [card_biUnion]
  intro A hA A' hA' hne
  exact (classes_disjoint hA hA' hne).mono inter_subset_left inter_subset_left

/-- **New classes from separated pairs.** -/
theorem ncls_add_card_le (hSS' : S ⊆ S') (P : Finset (V × V))
    (hP : ∀ p ∈ P, crp G S p.1 p.2 ∧ Sep G S' p.1 p.2)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, crp G S p.1 q.1 → p = q) : ncls G S + #P ≤ ncls G S' := by
  classical
  let f : Finset V → Finset V := fun K =>
    (P.filter fun p => cls G S p.1 = K).biUnion fun p => {p.1, p.2}
  have hfp : ∀ p ∈ P, f (cls G S p.1) = {p.1, p.2} := by
    intro p hp
    ext x
    simp only [f, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hqp⟩, hx⟩
      obtain rfl := hinj q hq p hp (cls_eq_iff.1 hqp)
      exact hx
    · intro hx; exact ⟨p, ⟨hp, rfl⟩, hx⟩
  have hne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp h =>
    (hP p hp).2 (h ▸ (crp G S').refl' p.1)
  refine (Nat.add_le_add_left ?_ _).trans (ncls_add_le hSS' f ?_ ?_)
  · calc #P = ∑ p ∈ P, (#(f (cls G S p.1)) - 1) := by
          rw [card_eq_sum_ones]
          refine sum_congr rfl fun p hp => ?_
          rw [hfp p hp, card_pair (hne p hp)]
      _ = ∑ K ∈ P.image fun p => cls G S p.1, (#(f K) - 1) := by
          rw [sum_image]
          intro p hp q hq h
          exact hinj p hp q hq (cls_eq_iff.1 h)
      _ ≤ ∑ K ∈ classes G S, (#(f K) - 1) := by
          refine sum_le_sum_of_subset fun K hK => ?_
          obtain ⟨p, -, rfl⟩ := mem_image.1 hK
          exact mem_classes.2 ⟨_, rfl⟩
  · intro K hK x hx
    simp only [f, mem_biUnion, mem_filter, mem_insert, mem_singleton] at hx
    obtain ⟨p, ⟨hp, rfl⟩, rfl | rfl⟩ := hx
    · exact mem_cls_self
    · exact mem_cls.2 (hP p hp).1
  · intro K hK x hx y hy hxy
    simp only [f, mem_biUnion, mem_filter, mem_insert, mem_singleton] at hx hy
    obtain ⟨p, ⟨hp, hpK⟩, hx⟩ := hx
    obtain ⟨q, ⟨hq, hqK⟩, hy⟩ := hy
    obtain rfl := hinj q hq p hp (cls_eq_iff.1 (hqK.trans hpK.symm))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact (hP q hq).2
    · exact (hP q hq).2.symm
    · exact absurd rfl hxy

/-- A non-singleton has a classmate. -/
theorem exists_classmate {u : V} (hu : u ∉ sing G S) : ∃ w, crp G S u w ∧ w ≠ u := by
  by_contra h
  push Not at h
  exact hu (mem_sing.2 h)

theorem two_le_card_cls {u : V} (hu : u ∉ sing G S) : 2 ≤ #(cls G S u) := by
  obtain ⟨w, hw, hne⟩ := exists_classmate hu
  have : ({u, w} : Finset V) ⊆ cls G S u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_cls_self
    · exact mem_cls.2 hw
  simpa [card_pair (Ne.symm hne)] using card_le_card this

/-- Inside a union of non-singleton classes, a set of size `m` or `m + 1` in which every vertex has
a classmate. -/
theorem exists_paired_subset : ∀ (k : ℕ) (U : Finset V), #U ≤ k → (∀ u ∈ U, cls G S u ⊆ U) →
    (∀ u ∈ U, u ∉ sing G S) → ∀ m, 2 ≤ m → m ≤ #U →
    ∃ Z ⊆ U, m ≤ #Z ∧ #Z ≤ m + 1 ∧ ∀ a ∈ Z, ∃ a' ∈ Z, a' ≠ a ∧ crp G S a a' := by
  intro k
  induction k with
  | zero => intro U hU _ _ m hm hmU; omega
  | succ k ih =>
    intro U hUk hU hns m hm hmU
    obtain ⟨u, hu⟩ : U.Nonempty := card_pos.1 (by omega)
    set C := cls G S u
    have hCU : C ⊆ U := hU u hu
    have hC2 : 2 ≤ #C := two_le_card_cls (hns u hu)
    have hpairC : ∀ Z ⊆ C, 2 ≤ #Z → ∀ a ∈ Z, ∃ a' ∈ Z, a' ≠ a ∧ crp G S a a' := by
      intro Z hZ hZ2 a ha
      obtain ⟨a', ha', hne⟩ := exists_mem_ne (by omega : 1 < #Z) a
      refine ⟨a', ha', hne, ?_⟩
      exact (crp G S).trans' ((crp G S).symm' (mem_cls.1 (hZ ha))) (mem_cls.1 (hZ ha'))
    by_cases hCm : m ≤ #C
    · obtain ⟨Z, hZC, hZ⟩ := exists_subset_card_eq hCm
      exact ⟨Z, hZC.trans hCU, hZ.ge, by omega, hpairC Z hZC (by omega)⟩
    push Not at hCm
    -- remove the class `C`
    set U' := U \ C
    have hU'card : #U' = #U - #C := card_sdiff_of_subset hCU
    have hU' : ∀ x ∈ U', cls G S x ⊆ U' := by
      intro x hx y hy
      obtain ⟨hxU, hxC⟩ := mem_sdiff.1 hx
      refine mem_sdiff.2 ⟨hU x hxU hy, fun hyC => hxC ?_⟩
      exact mem_cls.2 ((crp G S).trans' (mem_cls.1 hyC) ((crp G S).symm' (mem_cls.1 hy)))
    have hns' : ∀ x ∈ U', x ∉ sing G S := fun x hx => hns x (mem_sdiff.1 hx).1
    have hdisj : Disjoint U' C := sdiff_disjoint
    have hpairU : ∀ Z' ⊆ U', (∀ a ∈ Z', ∃ a' ∈ Z', a' ≠ a ∧ crp G S a a') →
        ∀ a ∈ Z' ∪ C, ∃ a' ∈ Z' ∪ C, a' ≠ a ∧ crp G S a a' := by
      intro Z' _ hZ' a ha
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨a', ha', h⟩ := hZ' a ha; exact ⟨a', mem_union_left _ ha', h⟩
      · obtain ⟨a', ha', h⟩ := hpairC C subset_rfl hC2 a ha
        exact ⟨a', mem_union_right _ ha', h⟩
    by_cases hm' : 2 ≤ m - #C
    · obtain ⟨Z', hZ'U', hZ'1, hZ'2, hZ'⟩ :=
        ih U' (by omega) hU' hns' (m - #C) hm' (by omega)
      refine ⟨Z' ∪ C, union_subset (hZ'U'.trans sdiff_subset) hCU, ?_, ?_,
        hpairU Z' hZ'U' hZ'⟩
      · rw [card_union_of_disjoint (hdisj.mono_left hZ'U')]; omega
      · rw [card_union_of_disjoint (hdisj.mono_left hZ'U')]; omega
    · -- `m = |C| + 1`: add two vertices of another class
      obtain ⟨x, hx⟩ : U'.Nonempty := card_pos.1 (by omega)
      obtain ⟨x', hx', hne⟩ := exists_classmate (hns' x hx)
      have hx'U : x' ∈ U' := hU' x hx (mem_cls.2 hx')
      have hsub : ({x, x'} : Finset V) ⊆ U' := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      refine ⟨{x, x'} ∪ C, union_subset (hsub.trans sdiff_subset) hCU, ?_, ?_,
        hpairU {x, x'} hsub ?_⟩
      · rw [card_union_of_disjoint (hdisj.mono_left hsub), card_pair (Ne.symm hne)]; omega
      · rw [card_union_of_disjoint (hdisj.mono_left hsub), card_pair (Ne.symm hne)]; omega
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact ⟨x', by simp, hne, hx'⟩
        · exact ⟨x, by simp, Ne.symm hne, (crp G S).symm' hx'⟩

end WLUpper
