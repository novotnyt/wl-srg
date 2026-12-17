/-
# Lemma 5.2: seeding singletons

In the setting `CmpSetting` of Section 5, `O(log n)` individualisations produce at least `4b`
singletons. One step either produces `4b` singletons or multiplies the number of colour classes
by `1 + 1/24576` (`step`); `exists_growth` turns this into Lemma 5.2 (`seed`), both in
`Lemma52.lean`.

The step follows the paper:
* `card_classes_le`: at least half of the classes are non-singletons (the sets `D_s`);
* the non-singleton classes split into `𝒢₁` (size `> b`), `𝒢₂`, `𝒢₃` (listed classes of size
  `≤ b`, ordered by size, with `D_C = N(C) \ ⋃_{C' before C} N(C')` large or small);
* `claim_pairs` — **Claim 5.2.1** — handles `𝒢₁` and `𝒢₂`;
* `step_G3` handles `𝒢₃`.
-/
import SRGLogUpperBound.Comparable.Classes

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Listing classes by size -/

/-- An injective numbering of finsets (a tiebreak). -/
noncomputable def idx (C : Finset V) : ℕ := ((Fintype.equivFin (Finset V)) C : ℕ)

omit [DecidableEq V] in
theorem idx_injective : Function.Injective (idx (V := V)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

/-- `C'` is listed before `C`: smaller, or of the same size and earlier in the tiebreak. -/
def Before (C' C : Finset V) : Prop := #C' < #C ∨ (#C' = #C ∧ idx C' < idx C)

noncomputable instance : DecidableRel (Before (V := V)) := fun _ _ => by unfold Before; infer_instance

omit [DecidableEq V] in
theorem Before.card_le {C' C : Finset V} (h : Before C' C) : #C' ≤ #C := by
  rcases h with h | h <;> omega

omit [DecidableEq V] in
theorem Before.ne {C' C : Finset V} (h : Before C' C) : C' ≠ C := by
  rintro rfl; rcases h with h | h <;> omega

omit [DecidableEq V] in
theorem before_total {C C' : Finset V} (hne : C ≠ C') : Before C C' ∨ Before C' C := by
  unfold Before
  have : idx C ≠ idx C' := fun h => hne (idx_injective h)
  omega

variable (G) in
/-- The listed classes: non-singleton classes of size at most `b`. -/
noncomputable def Lst (S : Finset V) (b : ℕ) : Finset (Finset V) :=
  (classes G S).filter fun C => 2 ≤ #C ∧ #C ≤ b

variable (G) in
/-- `D_C = N(C) \ ⋃_{C' listed before C} N(C')`. -/
noncomputable def Dset (S : Finset V) (b : ℕ) (C : Finset V) : Finset V :=
  nbhdSet G C \ ((Lst G S b).filter fun C' => Before C' C).biUnion (nbhdSet G)

variable {S : Finset V} {b : ℕ}

theorem vis_Dset {C : Finset V} (hC : C ∈ classes G S) : Vis G S (Dset G S b C) := by
  refine (vis_of_mem_classes hC).nbhdSet.sdiff (Vis.biUnion fun C' hC' => ?_)
  exact (vis_of_mem_classes (mem_filter.1 (mem_filter.1 hC').1).1).nbhdSet

theorem Dset_subset (C : Finset V) : Dset G S b C ⊆ nbhdSet G C := sdiff_subset

theorem Dset_disjoint {C C' : Finset V} (hC : C ∈ Lst G S b) (hC' : C' ∈ Lst G S b)
    (hne : C ≠ C') : Disjoint (Dset G S b C) (Dset G S b C') := by
  rcases before_total hne with h | h
  · rw [disjoint_left]
    intro x hx hx'
    refine (mem_sdiff.1 hx').2 (mem_biUnion.2 ⟨C, mem_filter.2 ⟨hC, h⟩, ?_⟩)
    exact Dset_subset C hx
  · rw [disjoint_left]
    intro x hx hx'
    refine (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨C', mem_filter.2 ⟨hC', h⟩, ?_⟩)
    exact Dset_subset C' hx'

/-! ### Non-singleton classes are at least half of all classes -/

theorem mem_sing_iff_card_cls {u : V} : u ∈ sing G S ↔ #(cls G S u) = 1 := by
  constructor
  · intro hu; rw [cls_of_sing hu, card_singleton]
  · intro h
    by_contra hu
    have := two_le_card_cls hu
    omega

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

/-- At least half of the classes are non-singletons: the sets
`D_s = N(s) \ (Σ ∪ ⋃_{s' ≠ s} N(s'))`, `s` a singleton, are disjoint, visible and nonempty. -/
theorem card_classes_le (hS : #(sing G S) < 4 * H.b) :
    #(classes G S) ≤ 2 * #((classes G S).filter fun C => 2 ≤ #C) := by
  classical
  set Sg := sing G S
  set NS := (classes G S).filter fun C => 2 ≤ #C
  -- the classes of size one are the singletons
  have h1 : #((classes G S).filter fun C => ¬ 2 ≤ #C) ≤ #Sg := by
    refine (card_le_card ?_).trans (card_image_le (s := Sg) (f := fun u => ({u} : Finset V)))
    intro C hC
    obtain ⟨hC, hC2⟩ := mem_filter.1 hC
    obtain ⟨u, rfl⟩ := mem_classes.1 hC
    have hu : u ∈ Sg := by
      rw [mem_sing_iff_card_cls]
      have := card_pos.2 ⟨u, mem_cls_self (G := G) (S := S) (v := u)⟩
      omega
    exact mem_image.2 ⟨u, hu, (cls_of_sing hu).symm⟩
  -- the sets `D_s`
  let D : V → Finset V := fun s => nbhd G s \ (Sg ∪ (Sg.erase s).biUnion (nbhd G))
  have hDvis : ∀ s ∈ Sg, Vis G S (D s) := by
    intro s hs
    refine ?_
    have hN : ∀ t ∈ Sg, Vis G S (nbhd G t) := fun t ht => by
      rw [nbhd_eq_nbhdSet (G := G)]; exact (vis_singleton_of_sing ht).nbhdSet
    exact (hN s hs).sdiff (vis_sing.union (Vis.biUnion fun t ht => hN t (mem_of_mem_erase ht)))
  have hDne : ∀ s ∈ Sg, (D s).Nonempty := by
    intro s hs
    have hX : #(nbhd G s ∩ (Sg ∪ (Sg.erase s).biUnion (nbhd G))) ≤ #Sg + #Sg * (8 * μ) := by
      rw [inter_union_distrib_left]
      refine (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_right) ?_)
      rw [inter_biUnion]
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (8 * μ) fun t ht =>
        H.codeg_le (Ne.symm (ne_of_mem_erase ht))).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_erase_le)
    have h2 := card_sdiff_add_card_inter (nbhd G s) (Sg ∪ (Sg.erase s).biUnion (nbhd G))
    rw [card_nbhd H.srg] at h2
    have h3 := H.codeg_b
    have h4 := H.b_le
    have h5 : #Sg * (8 * μ) ≤ 4 * H.b * (8 * μ) := Nat.mul_le_mul_right _ hS.le
    refine card_pos.1 ?_
    show 0 < #(nbhd G s \ (Sg ∪ (Sg.erase s).biUnion (nbhd G)))
    nlinarith
  choose u hu using fun s (hs : s ∈ Sg) => hDne s hs
  have h2 : #Sg ≤ #NS := by
    refine card_le_card_of_injOn (fun s => if hs : s ∈ Sg then cls G S (u s hs) else ∅)
      (fun s hs => ?_) (fun s hs t ht hst => ?_)
    · simp only [mem_coe] at hs
      simp only [hs, dite_true, NS, mem_filter, mem_coe]
      refine ⟨mem_classes.2 ⟨_, rfl⟩, two_le_card_cls fun h => ?_⟩
      exact (mem_sdiff.1 (hu s hs)).2 (mem_union_left _ h)
    · simp only [mem_coe] at hs ht
      simp only [hs, ht, dite_true] at hst
      have hut : u t ht ∈ D s :=
        cls_subset_of_vis (hDvis s hs) (hu s hs) (hst ▸ mem_cls_self)
      by_contra hne
      have h1 := (mem_sdiff.1 hut).2
      refine h1 (mem_union_right _ (mem_biUnion.2 ⟨t, mem_erase.2 ⟨hne ∘ Eq.symm, ht⟩, ?_⟩))
      exact (mem_sdiff.1 (hu t ht)).1
  have h3 : #NS + #((classes G S).filter fun C => ¬ 2 ≤ #C) = #(classes G S) :=
    card_filter_add_card_filter_not _
  omega

/-- **Claim 5.2.1.** If `U_i` (`i ∈ I`) are disjoint unions of non-singleton classes with
`|U_i| > b`, individualising some vertex creates at least `|I|/4096` new classes. -/
theorem claim_pairs {ι : Type*} {I : Finset ι} (U : ι → Finset V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (U j))
    (hU : ∀ i ∈ I, ∀ u ∈ U i, cls G S u ⊆ U i) (hns : ∀ i ∈ I, ∀ u ∈ U i, u ∉ sing G S)
    (hbig : ∀ i ∈ I, H.b < #(U i)) :
    ∃ z, (ncls G S : ℝ) + #I / 4096 ≤ ncls G (insert z S) := by
  classical
  have hb := H.b_ge
  set m := H.b / 2 + 1
  have hZ : ∀ i, ∃ Z : Finset V, i ∈ I → Z ⊆ U i ∧ m ≤ #Z ∧ #Z ≤ m + 1 ∧
      ∀ a ∈ Z, ∃ a' ∈ Z, a' ≠ a ∧ crp G S a a' := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨Z, h1, h2, h3, h4⟩ := exists_paired_subset (#(U i)) (U i) le_rfl (hU i hi)
        (hns i hi) m (by omega) (by have := hbig i hi; omega)
      exact ⟨Z, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose Z hZ using hZ
  -- each hit set gives a new class
  have hgain : ∀ z, ncls G S + #(I.filter fun i => z ∈ N1 G (Z i)) ≤ ncls G (insert z S) := by
    intro z
    set hit := I.filter fun i => z ∈ N1 G (Z i)
    have hpair : ∀ i, ∃ p : V × V, i ∈ hit → p.1 ∈ Z i ∧ p.2 ∈ Z i ∧ crp G S p.1 p.2 ∧
        G.Adj z p.1 ∧ ¬ G.Adj z p.2 := by
      intro i
      by_cases hi : i ∈ hit
      · obtain ⟨hiI, hz⟩ := mem_filter.1 hi
        simp only [N1, mem_filter, mem_univ, true_and] at hz
        obtain ⟨a, ha⟩ := card_eq_one.1 hz
        have haZ : a ∈ nbhd G z ∩ Z i := by rw [ha]; exact mem_singleton_self a
        obtain ⟨a', ha'Z, hne, hcrp⟩ := (hZ i hiI).2.2.2 a (mem_inter.1 haZ).2
        refine ⟨(a, a'), fun _ => ⟨(mem_inter.1 haZ).2, ha'Z, hcrp,
          (mem_nbhd G).1 (mem_inter.1 haZ).1, fun hadj => hne ?_⟩⟩
        have : a' ∈ nbhd G z ∩ Z i := mem_inter.2 ⟨(mem_nbhd G).2 hadj, ha'Z⟩
        rw [ha] at this
        exact mem_singleton.1 this
      · exact ⟨(z, z), fun h => absurd h hi⟩
    choose p hp using hpair
    have hpU : ∀ i ∈ hit, (p i).1 ∈ U i := fun i hi =>
      (hZ i (mem_filter.1 hi).1).1 (hp i hi).1
    have hinj : ∀ i ∈ hit, ∀ j ∈ hit, crp G S (p i).1 (p j).1 → i = j := by
      intro i hi j hj h
      by_contra hij
      have : (p j).1 ∈ U i := hU i (mem_filter.1 hi).1 _ (hpU i hi) (mem_cls.2 h)
      exact disjoint_left.1 (hdisj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij) this
        (hpU j hj)
    have hcard : #(hit.image p) = #hit := by
      refine card_image_of_injOn fun i hi j hj h => hinj i hi j hj ?_
      rw [show (p j).1 = (p i).1 from congrArg Prod.fst h.symm]
    rw [← hcard]
    refine ncls_add_card_le (subset_insert z S) _ (fun q hq => ?_) (fun q hq r hr h => ?_)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
      obtain ⟨-, -, hcrp, hadj, hnadj⟩ := hp i hi
      refine ⟨hcrp, sep_insert_of_mem ?_⟩
      simp only [mem_union, mem_sdiff, mem_nbhd]
      exact Or.inl ⟨hadj.symm, fun h => hnadj h.symm⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
      rw [hinj i hi j hj h]
  -- the hit sets are large on average
  have hN1 : ∀ i ∈ I, d * H.b ≤ 4 * #(N1 G (Z i)) := by
    intro i hi
    obtain ⟨-, h2, h3, -⟩ := hZ i hi
    have := H.card_N1_ge' (Z := Z i) (by omega)
    have : d * H.b ≤ 2 * (d * #(Z i)) := by
      calc d * H.b ≤ d * (2 * m) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ d * (2 * #(Z i)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (d * #(Z i)) := by ring
    omega
  have hsum : ∑ z, #(I.filter fun i => z ∈ N1 G (Z i)) = ∑ i ∈ I, #(N1 G (Z i)) := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, H.card_eq]; have := H.half; omega
  have h3 : ∀ z, ((#(I.filter fun i => z ∈ N1 G (Z i)) : ℕ) : ℝ) ≤
      (ncls G (insert z S) : ℝ) - ncls G S := by
    intro z
    have := hgain z
    have : ((ncls G S + #(I.filter fun i => z ∈ N1 G (Z i)) : ℕ) : ℝ) ≤
        (ncls G (insert z S) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  obtain ⟨z, hz⟩ := exists_ge_of_avg (f := fun z => (ncls G (insert z S) : ℝ) - ncls G S)
    (X := (#I : ℝ) / 4096) (by
      have h1 : ((#I : ℕ) : ℝ) * (d * H.b) ≤
          4 * ∑ z, (#(I.filter fun i => z ∈ N1 G (Z i)) : ℝ) := by
        have : #I * (d * H.b) ≤ 4 * ∑ z, #(I.filter fun i => z ∈ N1 G (Z i)) := by
          rw [hsum, mul_sum]
          calc #I * (d * H.b) = ∑ _i ∈ I, d * H.b := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ I, 4 * #(N1 G (Z i)) := sum_le_sum hN1
        exact_mod_cast this
      have h2 : (n : ℝ) ≤ 1024 * (d * H.b) := by exact_mod_cast H.n_le_db
      have h4 := sum_le_sum fun z (_ : z ∈ univ) => h3 z
      rw [H.card_eq]
      have hI : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
      nlinarith)
  exact ⟨z, by linarith⟩

end CmpSetting

end WLUpper
