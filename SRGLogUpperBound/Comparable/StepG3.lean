/-
# Lemma 5.2: the group `𝒢₃`

`𝒢₃` consists of the listed classes `C` (non-singleton, `|C| ≤ b`) with `|D_C| < d|C|/4`. For
`C ∈ 𝒢₃` put `U_C = N₁(C) \ D_C`. For a vertex `z`, let `𝒢₃(z)` be the classes `C ∈ 𝒢₃` with
`z ∈ N₁(C)` and `a_C` the unique neighbour of `z` in `C`.

* If `|𝒢₃(z)| ≥ 4b`, individualising `z` makes all `a_C` singletons.
* Otherwise the sets `R_C = (U_C ∩ N(a_C)) \ ⋃_{C' ≠ C} N(a_{C'})` are disjoint, visible after
  individualising `z`, of size at least `d/8`, and meet at least `4b/|C|` old classes, none of
  which they contain. Each old class meeting `j` of them splits into at least `max(j, 2)` parts.
  Averaging over `z` gives `|𝒢₃|/1024` new classes (`step_G3`).
-/
import SRGLogUpperBound.Comparable.Seed

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V}

variable (G) in
/-- The group `𝒢₃`. -/
noncomputable def G3 (S : Finset V) (b d : ℕ) : Finset (Finset V) :=
  (Lst G S b).filter fun C => ¬ d * #C ≤ 4 * #(Dset G S b C)

/-- If every vertex of a visible set `T` has exactly one neighbour in the class `C`, then each
vertex of `C` has `|T|/|C|` neighbours in `T`. -/
theorem card_mul_card_inter_eq {C T : Finset V} (hC : C ∈ classes G S) (hT : Vis G S T)
    (hTC : ∀ t ∈ T, #(nbhd G t ∩ C) = 1) {c : V} (hc : c ∈ C) :
    #C * #(nbhd G c ∩ T) = #T := by
  have h1 : ∑ c' ∈ C, #(nbhd G c' ∩ T) = ∑ t ∈ T, #(nbhd G t ∩ C) := sum_card_inter_comm C T
  rw [sum_congr rfl hTC, sum_const, smul_eq_mul, mul_one] at h1
  have hcc : ∀ c' ∈ C, crp G S c c' := fun c' hc' =>
    mem_cls.1 (by rw [cls_eq_of_mem hC hc]; exact hc')
  rw [← h1, sum_congr rfl fun c' hc' => (card_inter_eq hT (hcc c' hc')).symm, sum_const,
    smul_eq_mul]

/-- The unique neighbour of `z` in a class becomes a singleton after individualising `z`. -/
theorem exists_unique_nbr_sing {C : Finset V} (hC : C ∈ classes G S) {z : V}
    (hz : #(nbhd G z ∩ C) = 1) : ∃ a, nbhd G z ∩ C = {a} ∧ a ∈ sing G (insert z S) := by
  obtain ⟨a, ha⟩ := card_eq_one.1 hz
  have haC : a ∈ nbhd G z ∩ C := by rw [ha]; exact mem_singleton_self a
  refine ⟨a, ha, mem_sing.2 fun x hx => ?_⟩
  have hxC : x ∈ C := ((vis_of_mem_classes hC).mono (subset_insert z S) a x hx).1
    (mem_inter.1 haC).2
  have hxN : x ∈ nbhd G z :=
    ((vis_nbhd (mem_insert_self z S)) a x hx).1 (mem_inter.1 haC).1
  have : x ∈ nbhd G z ∩ C := mem_inter.2 ⟨hxN, hxC⟩
  rw [ha] at this
  exact mem_singleton.1 this

/-- A choice of an element of a nonempty finset. -/
noncomputable def pick (z : V) (T : Finset V) : V := if h : T.Nonempty then h.choose else z

omit [Fintype V] [DecidableEq V] in
theorem pick_mem {z : V} {T : Finset V} (h : T.Nonempty) : pick z T ∈ T := by
  simp only [pick, h, dite_true]; exact h.choose_spec

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

/-- A class `A ⊆ U_C` has `32 b |A| ≤ d |C|²`: it lies in `N(B)` for a class `B` listed before `C`,
and every vertex of `A` has a neighbour in `B` and one in `C`. -/
theorem card_A_le {C A : Finset V} (hC : C ∈ Lst G S H.b) (hA : A ∈ classes G S)
    (hAU : A ⊆ N1 G C \ Dset G S H.b C) (hne : A.Nonempty) :
    32 * H.b * #A ≤ d * (#C * #C) := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hxU := hAU hx
  obtain ⟨hxN1, hxD⟩ := mem_sdiff.1 hxU
  have hx1 : #(nbhd G x ∩ C) = 1 := by simpa [N1] using hxN1
  have hxC : x ∈ nbhdSet G C := by
    simp only [nbhdSet, mem_filter, mem_univ, true_and]; omega
  obtain ⟨B, hB, hxB⟩ : ∃ B ∈ (Lst G S H.b).filter fun C' => Before C' C, x ∈ nbhdSet G B := by
    by_contra h
    push Not at h
    exact hxD (mem_sdiff.2 ⟨hxC, fun hx' => by
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 hx'
      exact h B hB hxB⟩)
  obtain ⟨hBL, hBC⟩ := mem_filter.1 hB
  have hBcls : B ∈ classes G S := (mem_filter.1 hBL).1
  have hCcls : C ∈ classes G S := (mem_filter.1 hC).1
  have hAB : A ⊆ nbhdSet G B := by
    rw [← cls_eq_of_mem hA hx]
    exact cls_subset_of_vis (vis_of_mem_classes hBcls).nbhdSet hxB
  have hcover : A ⊆ (B ×ˢ C).biUnion fun p => nbhd G p.1 ∩ nbhd G p.2 := by
    intro a ha
    obtain ⟨u, hu, hua⟩ := mem_nbhdSet.1 (hAB ha)
    have ha1 : #(nbhd G a ∩ C) = 1 := by simpa [N1] using (mem_sdiff.1 (hAU ha)).1
    obtain ⟨c, hc⟩ : (nbhd G a ∩ C).Nonempty := card_pos.1 (by omega)
    obtain ⟨hac, hcC⟩ := mem_inter.1 hc
    exact mem_biUnion.2 ⟨(u, c), mem_product.2 ⟨hu, hcC⟩,
      mem_inter.2 ⟨(mem_nbhd G).2 hua, (mem_nbhd G).2 ((mem_nbhd G).1 hac).symm⟩⟩
  have hdisj : Disjoint B C := classes_disjoint hBcls hCcls hBC.ne
  have h1 : #A ≤ #B * #C * (8 * μ) := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ (8 * μ) fun p hp => H.codeg_le ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact fun h => disjoint_left.1 hdisj h1 (h ▸ h2)
    · rw [card_product, smul_eq_mul]
  have h2 : #B * #C * (8 * μ) ≤ #C * #C * (8 * μ) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBC.card_le)
  have h3 := H.codeg_b
  calc 32 * H.b * #A ≤ 32 * H.b * (#C * #C * (8 * μ)) := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (32 * H.b * (8 * μ)) * (#C * #C) := by ring
    _ ≤ d * (#C * #C) := Nat.mul_le_mul_right _ h3


/-- **The gain for one vertex `z` with `|𝒢₃(z)| < 4b`.** Individualising `z` creates at least
`∑_{C ∈ 𝒢₃(z)} 2b/|C|` new classes. -/
theorem gain_G3 (z : V)
    (hz : #((G3 G S H.b d).filter fun C => z ∈ N1 G C) < 4 * H.b) :
    ∑ C ∈ (G3 G S H.b d).filter (fun C => z ∈ N1 G C), (2 * H.b / #C : ℝ) ≤
      (ncls G (insert z S) : ℝ) - ncls G S := by
  classical
  set Gz := (G3 G S H.b d).filter fun C => z ∈ N1 G C
  set S' := insert z S
  have hGz : ∀ C ∈ Gz, C ∈ Lst G S H.b ∧ C ∈ classes G S ∧ 2 ≤ #C ∧ #C ≤ H.b ∧
      ¬ d * #C ≤ 4 * #(Dset G S H.b C) ∧ #(nbhd G z ∩ C) = 1 := by
    intro C hC
    obtain ⟨hC3, hzC⟩ := mem_filter.1 hC
    obtain ⟨hCL, hCD⟩ := mem_filter.1 hC3
    obtain ⟨hCcls, hC2, hCb⟩ := mem_filter.1 hCL
    exact ⟨hCL, hCcls, hC2, hCb, hCD, by simpa [N1] using hzC⟩
  -- the neighbours `a_C`
  have ha : ∀ C, ∃ x, C ∈ Gz → nbhd G z ∩ C = {x} ∧ x ∈ sing G S' := by
    intro C
    by_cases hC : C ∈ Gz
    · obtain ⟨x, hx⟩ := exists_unique_nbr_sing (hGz C hC).2.1 (hGz C hC).2.2.2.2.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨z, fun h => absurd h hC⟩
  choose a ha using ha
  have haC : ∀ C ∈ Gz, a C ∈ C := fun C hC => by
    have : a C ∈ nbhd G z ∩ C := by rw [(ha C hC).1]; exact mem_singleton_self _
    exact (mem_inter.1 this).2
  have ha_ne : ∀ C ∈ Gz, ∀ C' ∈ Gz, C ≠ C' → a C ≠ a C' := by
    intro C hC C' hC' hne h
    exact disjoint_left.1 (classes_disjoint (hGz C hC).2.1 (hGz C' hC').2.1 hne) (haC C hC)
      (h ▸ haC C' hC')
  -- the sets `U_C` and `R_C`
  set U : Finset V → Finset V := fun C => N1 G C \ Dset G S H.b C
  have hUvis : ∀ C ∈ Gz, Vis G S (U C) := fun C hC =>
    (vis_of_mem_classes (hGz C hC).2.1).N1.sdiff (vis_Dset (hGz C hC).2.1)
  have hU1 : ∀ C, ∀ t ∈ U C, #(nbhd G t ∩ C) = 1 := fun C t ht => by
    simpa [N1] using (mem_sdiff.1 ht).1
  set Y : Finset V → Finset V := fun C => (Gz.erase C).biUnion fun C' => nbhd G (a C')
  set R : Finset V → Finset V := fun C => (U C ∩ nbhd G (a C)) \ Y C
  have hNvis : ∀ C ∈ Gz, Vis G S' (nbhd G (a C)) := fun C hC => by
    rw [nbhd_eq_nbhdSet (G := G)]; exact (vis_singleton_of_sing (ha C hC).2).nbhdSet
  have hRvis : ∀ C ∈ Gz, Vis G S' (R C) := fun C hC =>
    (((hUvis C hC).mono (subset_insert z S)).inter (hNvis C hC)).sdiff
      (Vis.biUnion fun C' hC' => hNvis C' (mem_of_mem_erase hC'))
  have hRN : ∀ C, R C ⊆ nbhd G (a C) := fun C x hx => (mem_inter.1 (mem_sdiff.1 hx).1).2
  have hRU : ∀ C, R C ⊆ U C := fun C x hx => (mem_inter.1 (mem_sdiff.1 hx).1).1
  have hRdisj : ∀ C ∈ Gz, ∀ C' ∈ Gz, C ≠ C' → Disjoint (R C) (R C') := by
    intro C hC C' hC' hne
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.1 hx').2 (mem_biUnion.2 ⟨C, mem_erase.2 ⟨hne, hC⟩, hRN C hx⟩)
  have hP := H.codeg_b
  have hd := H.d_pos
  -- `|R_C| ≥ d/8`
  have hR8 : ∀ C ∈ Gz, d ≤ 8 * #(R C) := by
    intro C hC
    obtain ⟨hCL, hCcls, hC2, hCb, hCD, -⟩ := hGz C hC
    have hstab := card_mul_card_inter_eq hCcls (hUvis C hC) (hU1 C) (haC C hC)
    have h51 := H.card_N1_ge' (Z := C) (by omega)
    have hUs := card_sdiff_add_card_inter (N1 G C) (Dset G S H.b C)
    have hUs' := card_le_card (inter_subset_right (s₁ := N1 G C) (s₂ := Dset G S H.b C))
    have hU4 : d * #C < 4 * #(U C) := by
      show d * #C < 4 * #(N1 G C \ Dset G S H.b C)
      omega
    rw [← hstab] at hU4
    have hk : d < 4 * #(nbhd G (a C) ∩ U C) := by
      have : #C * d < #C * (4 * #(nbhd G (a C) ∩ U C)) := by
        calc #C * d = d * #C := by ring
          _ < 4 * (#C * #(nbhd G (a C) ∩ U C)) := hU4
          _ = #C * (4 * #(nbhd G (a C) ∩ U C)) := by ring
      exact Nat.lt_of_mul_lt_mul_left this
    have hX := card_sdiff_add_card_inter (U C ∩ nbhd G (a C)) (Y C)
    have hY : #((U C ∩ nbhd G (a C)) ∩ Y C) ≤ 4 * (H.b * (8 * μ)) := by
      refine (card_le_card (inter_subset_inter_right inter_subset_right)).trans ?_
      rw [inter_biUnion]
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (8 * μ) fun C' hC' =>
        H.codeg_le (ha_ne C hC C' (mem_of_mem_erase hC') (ne_of_mem_erase hC').symm)).trans ?_)
      rw [smul_eq_mul]
      have : #(Gz.erase C) ≤ 4 * H.b := (card_erase_le).trans hz.le
      calc #(Gz.erase C) * (8 * μ) ≤ 4 * H.b * (8 * μ) := Nat.mul_le_mul_right _ this
        _ = 4 * (H.b * (8 * μ)) := by ring
    have hP' : 32 * (H.b * (8 * μ)) ≤ d := by linarith
    rw [inter_comm] at hk
    show d ≤ 8 * #((U C ∩ nbhd G (a C)) \ Y C)
    omega
  -- every old class meeting `R_C` lies in `U_C` and meets it in at most `d|C|/(32b)` vertices
  have hAU : ∀ C ∈ Gz, ∀ A ∈ classes G S, (A ∩ R C).Nonempty → A ⊆ U C := by
    intro C hC A hA ⟨x, hx⟩
    rw [← cls_eq_of_mem hA (mem_inter.1 hx).1]
    exact cls_subset_of_vis (hUvis C hC) (hRU C (mem_inter.1 hx).2)
  have hAR : ∀ C ∈ Gz, ∀ A ∈ classes G S, (A ∩ R C).Nonempty →
      32 * H.b * #(A ∩ R C) ≤ d * #C ∧ #(A ∩ R C) < #A := by
    intro C hC A hA hne
    obtain ⟨hCL, hCcls, hC2, hCb, -, -⟩ := hGz C hC
    have hAUC := hAU C hC A hA hne
    have hstab := card_mul_card_inter_eq hCcls (vis_of_mem_classes hA)
      (fun t ht => hU1 C t (hAUC ht)) (haC C hC)
    have hAle := H.card_A_le hCL hA hAUC (hne.mono inter_subset_left)
    have hsub : #(A ∩ R C) ≤ #(nbhd G (a C) ∩ A) :=
      card_le_card fun x hx => mem_inter.2 ⟨hRN C (mem_inter.1 hx).2, (mem_inter.1 hx).1⟩
    have hApos : 0 < #A := card_pos.2 (hne.mono inter_subset_left)
    refine ⟨?_, ?_⟩
    · have : 32 * H.b * #(nbhd G (a C) ∩ A) * #C ≤ d * #C * #C := by
        calc 32 * H.b * #(nbhd G (a C) ∩ A) * #C = 32 * H.b * (#C * #(nbhd G (a C) ∩ A)) := by
              ring
          _ = 32 * H.b * #A := by rw [hstab]
          _ ≤ d * (#C * #C) := hAle
          _ = d * #C * #C := by ring
      have := Nat.le_of_mul_le_mul_right this (by omega)
      exact (Nat.mul_le_mul_left _ hsub).trans this
    · have : 2 * #(nbhd G (a C) ∩ A) ≤ #A := by
        rw [← hstab]; exact Nat.mul_le_mul_right _ hC2
      omega
  -- `R_C` meets at least `4b/|C|` old classes
  set m : Finset V → ℕ := fun C => #((classes G S).filter fun A => (A ∩ R C).Nonempty)
  have hm : ∀ C ∈ Gz, 4 * H.b ≤ m C * #C := by
    intro C hC
    have hsum : #(R C) = ∑ A ∈ (classes G S).filter (fun A => (A ∩ R C).Nonempty), #(A ∩ R C) := by
      rw [card_eq_sum_classes (G := G) (S := S) (R C)]
      refine (sum_filter_of_ne fun A _ h => ?_).symm
      exact card_pos.1 (Nat.pos_of_ne_zero h)
    have h1 : 32 * H.b * #(R C) ≤ m C * (d * #C) := by
      rw [hsum, mul_sum]
      refine (sum_le_card_nsmul _ _ (d * #C) fun A hA =>
        (hAR C hC A (mem_filter.1 hA).1 (mem_filter.1 hA).2).1).trans ?_
      rw [smul_eq_mul]
    have h2 := hR8 C hC
    have h3 : 8 * d * (4 * H.b) ≤ 8 * d * (m C * #C) := by
      calc 8 * d * (4 * H.b) = 32 * H.b * d := by ring
        _ ≤ 32 * H.b * (8 * #(R C)) := Nat.mul_le_mul_left _ h2
        _ = 8 * (32 * H.b * #(R C)) := by ring
        _ ≤ 8 * (m C * (d * #C)) := Nat.mul_le_mul_left _ h1
        _ = 8 * d * (m C * #C) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- the gain
  set j : Finset V → ℕ := fun A => #(Gz.filter fun C => (A ∩ R C).Nonempty)
  set Rall := Gz.biUnion R
  let f : Finset V → Finset V := fun A =>
    (Gz.filter fun C => (A ∩ R C).Nonempty).image (fun C => pick z (A ∩ R C)) ∪
      (if j A = 1 then {pick z (A \ Rall)} else ∅)
  have himg_mem : ∀ A, ∀ x ∈ (Gz.filter fun C => (A ∩ R C).Nonempty).image
      (fun C => pick z (A ∩ R C)), ∃ C ∈ Gz, x ∈ A ∩ R C := by
    intro A x hx
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hx
    exact ⟨C, (mem_filter.1 hC).1, pick_mem (mem_filter.1 hC).2⟩
  have hextra : ∀ A ∈ classes G S, j A = 1 → (A \ Rall).Nonempty := by
    intro A hA hj
    obtain ⟨C, hC⟩ := card_eq_one.1 hj
    have hCmem : C ∈ Gz.filter fun C => (A ∩ R C).Nonempty := by rw [hC]; exact mem_singleton_self C
    obtain ⟨hCGz, hCne⟩ := mem_filter.1 hCmem
    obtain ⟨y, hyA, hyR⟩ := exists_mem_notMem_of_card_lt_card (hAR C hCGz A hA hCne).2
    refine ⟨y, mem_sdiff.2 ⟨hyA, fun hy => ?_⟩⟩
    obtain ⟨C', hC', hyC'⟩ := mem_biUnion.1 hy
    by_cases hCC' : C' = C
    · subst hCC'; exact hyR (mem_inter.2 ⟨hyA, hyC'⟩)
    · have : C' ∈ Gz.filter fun C => (A ∩ R C).Nonempty :=
        mem_filter.2 ⟨hC', ⟨y, mem_inter.2 ⟨hyA, hyC'⟩⟩⟩
      rw [hC] at this
      exact hCC' (mem_singleton.1 this)
  have hfsub : ∀ A ∈ classes G S, f A ⊆ A := by
    intro A hA x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨C, -, hxC⟩ := himg_mem A x hx
      exact (mem_inter.1 hxC).1
    · split_ifs at hx with hj
      · rw [mem_singleton.1 hx]; exact (mem_sdiff.1 (pick_mem (hextra A hA hj))).1
      · simp at hx
  have hfsep : ∀ A ∈ classes G S, ∀ x ∈ f A, ∀ y ∈ f A, x ≠ y → Sep G S' x y := by
    have key : ∀ A ∈ classes G S, ∀ x ∈ f A, ∀ y ∈ f A, x ≠ y →
        ∀ C ∈ Gz, x ∈ A ∩ R C → Sep G S' x y := by
      intro A hA x hx y hy hxy C hC hxC
      refine sep_of_vis (hRvis C hC) (mem_inter.1 hxC).2 fun hyR => hxy ?_
      rcases mem_union.1 hy with hy | hy
      · obtain ⟨C', hC', hyC'⟩ := himg_mem A y hy
        by_cases hCC' : C = C'
        · subst hCC'
          obtain ⟨C₁, hC₁, rfl⟩ := mem_image.1 (show x ∈ _ from by
            rcases mem_union.1 hx with hx | hx
            · exact hx
            · exfalso
              split_ifs at hx with hj
              · rw [mem_singleton.1 hx] at hxC
                exact (mem_sdiff.1 (pick_mem (hextra A hA hj))).2
                  (mem_biUnion.2 ⟨C, hC, (mem_inter.1 hxC).2⟩)
              · simp at hx)
          obtain ⟨C₂, hC₂, rfl⟩ := mem_image.1 hy
          have h1 := pick_mem (z := z) (mem_filter.1 hC₁).2
          have h2 := pick_mem (z := z) (mem_filter.1 hC₂).2
          by_cases h12 : C₁ = C₂
          · rw [h12]
          · exfalso
            by_cases hC1 : C₁ = C
            · subst hC1
              exact disjoint_left.1 (hRdisj C₁ (mem_filter.1 hC₁).1 C₂ (mem_filter.1 hC₂).1 h12)
                hyR (mem_inter.1 h2).2
            · exact disjoint_left.1 (hRdisj C₁ (mem_filter.1 hC₁).1 C hC hC1)
                (mem_inter.1 h1).2 (mem_inter.1 hxC).2
        · exact absurd hyR (disjoint_left.1 (hRdisj C' hC' C hC (Ne.symm hCC'))
            (mem_inter.1 hyC').2)
      · split_ifs at hy with hj
        · rw [mem_singleton.1 hy] at hyR
          exact absurd (mem_biUnion.2 ⟨C, hC, hyR⟩) (mem_sdiff.1 (pick_mem (hextra A hA hj))).2
        · simp at hy
    intro A hA x hx y hy hxy
    rcases mem_union.1 hx with hx' | hx'
    · obtain ⟨C, hC, hxC⟩ := himg_mem A x hx'
      exact key A hA x hx y hy hxy C hC hxC
    rcases mem_union.1 hy with hy' | hy'
    · obtain ⟨C, hC, hyC⟩ := himg_mem A y hy'
      exact (key A hA y hy x hx (Ne.symm hxy) C hC hyC).symm
    · split_ifs at hx' hy' with hj
      · exact absurd ((mem_singleton.1 hx').trans (mem_singleton.1 hy').symm) hxy
      · simp at hx'
  have hfcard : ∀ A ∈ classes G S, j A ≤ 2 * (#(f A) - 1) := by
    intro A hA
    have himg : #((Gz.filter fun C => (A ∩ R C).Nonempty).image (fun C => pick z (A ∩ R C))) =
        j A := by
      refine card_image_of_injOn fun C₁ hC₁ C₂ hC₂ h => ?_
      by_contra h12
      have h1 := pick_mem (z := z) (mem_filter.1 hC₁).2
      have h2 := pick_mem (z := z) (mem_filter.1 hC₂).2
      exact disjoint_left.1 (hRdisj C₁ (mem_filter.1 hC₁).1 C₂ (mem_filter.1 hC₂).1 h12)
        (mem_inter.1 h1).2 (h ▸ (mem_inter.1 h2).2)
    have hge : j A ≤ #(f A) := himg ▸ card_le_card subset_union_left
    by_cases hj : j A = 1
    · have h2 : 2 ≤ #(f A) := by
        have hnot : pick z (A \ Rall) ∉ (Gz.filter fun C => (A ∩ R C).Nonempty).image
            (fun C => pick z (A ∩ R C)) := by
          intro hmem
          obtain ⟨C, hC, hxC⟩ := himg_mem A _ hmem
          exact (mem_sdiff.1 (pick_mem (hextra A hA hj))).2
            (mem_biUnion.2 ⟨C, hC, (mem_inter.1 hxC).2⟩)
        have : #(f A) = j A + 1 := by
          simp only [f, hj, ite_true]
          rw [card_union_of_disjoint (disjoint_singleton_right.2 hnot), card_singleton, himg, hj]
        omega
      omega
    · omega
  have hadd : ncls G S + ∑ A ∈ classes G S, (#(f A) - 1) ≤ ncls G S' :=
    ncls_add_le (subset_insert z S) f hfsub hfsep
  have hjsum : ∑ A ∈ classes G S, j A = ∑ C ∈ Gz, m C := by
    simp only [j, m, card_filter]
    exact sum_comm
  have hgainN : ∑ C ∈ Gz, m C + 2 * ncls G S ≤ 2 * ncls G S' := by
    rw [← hjsum]
    have : ∑ A ∈ classes G S, j A ≤ 2 * ∑ A ∈ classes G S, (#(f A) - 1) := by
      rw [mul_sum]; exact sum_le_sum hfcard
    omega
  -- conclusion in `ℝ`
  have hterm : ∀ C ∈ Gz, (2 * H.b / #C : ℝ) ≤ m C / 2 := by
    intro C hC
    have hC0 : (0 : ℝ) < #C := by exact_mod_cast (show 0 < #C by have := (hGz C hC).2.2.1; omega)
    rw [div_le_div_iff₀ hC0 (by norm_num)]
    have : ((4 * H.b : ℕ) : ℝ) ≤ ((m C * #C : ℕ) : ℝ) := by exact_mod_cast hm C hC
    push_cast at this
    linarith
  have h1 : ∑ C ∈ Gz, (2 * H.b / #C : ℝ) ≤ ∑ C ∈ Gz, (m C : ℝ) / 2 := sum_le_sum hterm
  have h2 : ((∑ C ∈ Gz, m C + 2 * ncls G S : ℕ) : ℝ) ≤ ((2 * ncls G S' : ℕ) : ℝ) := by
    exact_mod_cast hgainN
  push_cast at h2
  rw [← sum_div] at h1
  linarith

/-- **The group `𝒢₃`.** Some vertex either creates `4b` singletons or `|𝒢₃|/1024` new
classes. -/
theorem step_G3 (_hS : #(sing G S) < 4 * H.b) :
    ∃ z, 4 * H.b ≤ #(sing G (insert z S)) ∨
      (ncls G S : ℝ) + #(G3 G S H.b d) / 1024 ≤ ncls G (insert z S) := by
  classical
  set G3s := G3 G S H.b d
  have hmem : ∀ C ∈ G3s, C ∈ classes G S ∧ 2 ≤ #C ∧ #C ≤ H.b := fun C hC =>
    (mem_filter.1 (mem_filter.1 hC).1).2 |> fun h => ⟨(mem_filter.1 (mem_filter.1 hC).1).1, h⟩
  by_cases hbig : ∃ z, 4 * H.b ≤ #(G3s.filter fun C => z ∈ N1 G C)
  · obtain ⟨z, hz⟩ := hbig
    refine ⟨z, Or.inl ?_⟩
    set Gz := G3s.filter fun C => z ∈ N1 G C
    have ha : ∀ C, ∃ x, C ∈ Gz → nbhd G z ∩ C = {x} ∧ x ∈ sing G (insert z S) := by
      intro C
      by_cases hC : C ∈ Gz
      · obtain ⟨hC3, hzC⟩ := mem_filter.1 hC
        obtain ⟨x, hx⟩ := exists_unique_nbr_sing (hmem C hC3).1 (by simpa [N1] using hzC)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨z, fun h => absurd h hC⟩
    choose a ha using ha
    have haC : ∀ C ∈ Gz, a C ∈ C := fun C hC => by
      have : a C ∈ nbhd G z ∩ C := by rw [(ha C hC).1]; exact mem_singleton_self _
      exact (mem_inter.1 this).2
    have hinj : Set.InjOn a Gz := by
      intro C hC C' hC' h
      by_contra hne
      exact disjoint_left.1 (classes_disjoint (hmem C (mem_filter.1 hC).1).1
        (hmem C' (mem_filter.1 hC').1).1 hne) (haC C hC) (h ▸ haC C' hC')
    calc 4 * H.b ≤ #Gz := hz
      _ = #(Gz.image a) := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card fun x hx => by
          obtain ⟨C, hC, rfl⟩ := mem_image.1 hx
          exact (ha C hC).2
  · push Not at hbig
    have hne : Nonempty V := by
      rw [← Fintype.card_pos_iff, H.card_eq]; have := H.half; omega
    have hgain := fun z => H.gain_G3 (S := S) z (hbig z)
    obtain ⟨z, hz⟩ := exists_ge_of_avg (f := fun z => (ncls G (insert z S) : ℝ) - ncls G S)
      (X := (#G3s : ℝ) / 1024) (by
        have hswap : ∑ z, ∑ C ∈ G3s.filter (fun C => z ∈ N1 G C), (2 * H.b / #C : ℝ) =
            ∑ C ∈ G3s, (#(N1 G C) : ℝ) * (2 * H.b / #C) := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        have hterm : ∀ C ∈ G3s, (d * H.b : ℝ) ≤ (#(N1 G C) : ℝ) * (2 * H.b / #C) := by
          intro C hC
          obtain ⟨-, hC2, hCb⟩ := hmem C hC
          have h51 := H.card_N1_ge' (Z := C) (by omega)
          have hC0 : (0 : ℝ) < #C := by exact_mod_cast (show 0 < #C by omega)
          rw [mul_div_assoc', le_div_iff₀ hC0]
          have : ((d * #C : ℕ) : ℝ) ≤ ((2 * #(N1 G C) : ℕ) : ℝ) := by exact_mod_cast h51
          push_cast at this
          have hb0 : (0 : ℝ) ≤ H.b := Nat.cast_nonneg _
          nlinarith
        have h1 : (#G3s : ℝ) * (d * H.b) ≤ ∑ C ∈ G3s, (#(N1 G C) : ℝ) * (2 * H.b / #C) := by
          calc (#G3s : ℝ) * (d * H.b) = ∑ _C ∈ G3s, (d * H.b : ℝ) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := sum_le_sum hterm
        have h2 : (n : ℝ) ≤ 1024 * (d * H.b) := by exact_mod_cast H.n_le_db
        have h3 := sum_le_sum fun z (_ : z ∈ univ) => hgain z
        rw [H.card_eq]
        have hG : (0 : ℝ) ≤ #G3s := Nat.cast_nonneg _
        nlinarith)
    exact ⟨z, Or.inr (by linarith)⟩

end CmpSetting

end WLUpper
