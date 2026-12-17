/-
# Colour refinement with individualised vertices (Sections 2 and 3)

We work with the coarsest equitable partition of `G` in which the vertices of a set `S` are
individualised; it is the partition computed by colour refinement on `(G, S)` (`crp G S`, built
from `CR.part` of `WL.ColourRefinement`).

* `Equit G S ψ`: `ψ` is *equitable* (stable) with `S` individualised: the vertices of `S` are
  singletons, and equally coloured vertices have equal multisets of neighbour colours.
* `crp_of_equit`: every equitable colouring refines `crp G S`, which is itself equitable
  (`equit_crp`). So `crp G S` is the coarsest equitable partition.
* `Vis G S T`: `T` is *visible*, i.e. a union of classes of `crp G S` (Definition 2.1), with the
  closure properties of Remark 2.2.
* `Sep G S v w`: `v` and `w` are in different classes. `sep_insert_of_N1` is the observation at
  the start of Section 3: if `T` is visible and `z` has exactly one neighbour in
  `(N(v) △ N(w)) ∩ T`, then individualising `z` separates `v` and `w`.
* `classes`, `ncls`, `ncls_add_le`: counting colour classes, for the growth arguments of
  Section 5.
* `irDiscrete_of_crp`: if `crp G S` is discrete, then `k`-WL (the shared definition `WL.col`,
  `k ≥ 2`) with the vertices of `S` individualised is discrete (`WL.IRDiscrete`), since the
  vertex colouring of a stable `k`-tuple colouring is equitable.
-/
import WL.Individualisation
import WL.ColourRefinement

open Finset Function

namespace WLUpper

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbourhood `N(v)`. -/
def nbhd (v : V) : Finset V := univ.filter (G.Adj v)

omit [DecidableEq V] in
@[simp] theorem mem_nbhd {v w : V} : w ∈ nbhd G v ↔ G.Adj v w := by simp [nbhd]

/-- A colouring is *equitable* (stable) with `S` individualised. -/
structure Equit (S : Finset V) {C : Type*} (ψ : V → C) : Prop where
  indiv : ∀ u ∈ S, ∀ v, ψ v = ψ u → v = u
  nbr : ∀ v w, ψ v = ψ w → (nbhd G v).val.map ψ = (nbhd G w).val.map ψ

variable {G}

omit [DecidableEq V] in
theorem Equit.mono {S S' : Finset V} {C : Type*} {ψ : V → C} (hSS' : S ⊆ S')
    (h : Equit G S' ψ) : Equit G S ψ :=
  ⟨fun u hu => h.indiv u (hSS' hu), h.nbr⟩

variable (G)

/-- The initial colouring with `S` individualised. -/
def indivCol (S : Finset V) (v : V) : Option V := if v ∈ S then some v else none

theorem part_antitone (S : Finset V) : Antitone (CR.part G (indivCol S)) := by
  refine antitone_nat_of_succ_le fun t x y h => ?_
  exact ((CR.part_succ_iff G _ t x y).1 h).1

theorem exists_stable (S : Finset V) :
    ∃ R, CR.part G (indivCol S) (R + 1) = CR.part G (indivCol S) R := by
  have : Finite (Setoid V) :=
    Finite.of_injective (fun s : Setoid V => s.r) fun a b h => Setoid.ext fun x y => by
      simp only at h; rw [h]
  obtain ⟨R, hR⟩ := WellFoundedLT.antitone_chain_condition (part_antitone G S)
  exact ⟨R, (hR (R + 1) (Nat.le_succ R)).symm⟩

/-- The coarsest equitable partition with `S` individualised (colour refinement on `(G, S)`). -/
noncomputable def crp (S : Finset V) : Setoid V :=
  CR.part G (indivCol S) (exists_stable G S).choose

theorem crp_refine (S : Finset V) : CR.refine G (crp G S) = crp G S :=
  (exists_stable G S).choose_spec

variable {G}

theorem crp_nbr {S : Finset V} {v w : V} (h : crp G S v w) :
    (nbhd G v).val.map (Quotient.mk (crp G S)) = (nbhd G w).val.map (Quotient.mk (crp G S)) := by
  have h' : CR.refine G (crp G S) v w := by rw [crp_refine]; exact h
  exact ((CR.refine_iff G _ v w).1 h').2

theorem crp_part_zero {S : Finset V} {v w : V} (h : crp G S v w) :
    CR.part G (indivCol S) 0 v w :=
  part_antitone G S (Nat.zero_le _) h

theorem crp_indiv {S : Finset V} {u v : V} (hu : u ∈ S) (h : crp G S u v) : v = u := by
  have h0 := (CR.part_zero_iff G _ u v).1 (crp_part_zero h)
  unfold indivCol at h0
  rw [ite_eq_left hu] at h0
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv] at h0
    exact (Option.some.inj h0).symm
  · rw [ite_eq_right hv] at h0
    exact absurd h0 (by simp)

variable (G) in
theorem equit_crp (S : Finset V) : Equit G S (Quotient.mk (crp G S)) where
  indiv _u hu _v h := crp_indiv hu ((crp G _).symm' (Quotient.exact h))
  nbr _ _ h := crp_nbr (Quotient.exact h)

/-- If `g` factors through `f`, equal `f`-images of multisets have equal `g`-images. -/
theorem map_eq_map_of_factors {α β γ : Type*} {f : α → β} {g : α → γ}
    (hfg : ∀ a b, f a = f b → g a = g b) {M M' : Multiset α} (h : M.map f = M'.map f) :
    M.map g = M'.map g := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · have hM : ∀ M : Multiset α, M = 0 := fun M =>
      Multiset.eq_zero_of_forall_notMem fun a _ => hα.false a
    rw [hM M, hM M']
  · have hg : g = extend f g (fun _ => g a₀) ∘ f :=
      funext fun a => ((show FactorsThrough g f from fun a b h => hfg a b h).extend_apply _ a).symm
    rw [hg, ← Multiset.map_map, ← Multiset.map_map, h]

theorem part_of_equit {S : Finset V} {C : Type*} {ψ : V → C} (hψ : Equit G S ψ) :
    ∀ t v w, ψ v = ψ w → CR.part G (indivCol S) t v w
  | 0, v, w, h => by
    rw [CR.part_zero_iff]
    unfold indivCol
    by_cases hv : v ∈ S
    · obtain rfl := hψ.indiv v hv w h.symm
      rfl
    · by_cases hw : w ∈ S
      · obtain rfl := hψ.indiv w hw v h
        exact absurd hw hv
      · simp [hv, hw]
  | t + 1, v, w, h => by
    rw [CR.part_succ_iff]
    exact ⟨part_of_equit hψ t v w h, map_eq_map_of_factors
      (fun a b hab => Quotient.sound (part_of_equit hψ t a b hab)) (hψ.nbr v w h)⟩

/-- Every equitable colouring refines `crp G S`. -/
theorem crp_of_equit {S : Finset V} {C : Type*} {ψ : V → C} (hψ : Equit G S ψ) {v w : V}
    (h : ψ v = ψ w) : crp G S v w :=
  part_of_equit hψ _ v w h

/-- Individualising more vertices refines the partition. -/
theorem crp_mono {S S' : Finset V} (hSS' : S ⊆ S') {v w : V} (h : crp G S' v w) : crp G S v w :=
  crp_of_equit ((equit_crp G S').mono hSS') (Quotient.sound h)

/-! ### Visible sets and separation -/

variable (G) in
/-- `T` is *visible*: a union of classes of `crp G S`. -/
def Vis (S T : Finset V) : Prop := ∀ v w, crp G S v w → (v ∈ T ↔ w ∈ T)

variable (G) in
/-- `v` and `w` have different colours. -/
def Sep (S : Finset V) (v w : V) : Prop := ¬ crp G S v w

variable {S S' T T' : Finset V} {u v w z : V}

theorem Vis.mono (hSS' : S ⊆ S') (h : Vis G S T) : Vis G S' T :=
  fun v w hvw => h v w (crp_mono hSS' hvw)

theorem Sep.mono (hSS' : S ⊆ S') (h : Sep G S v w) : Sep G S' v w :=
  fun h' => h (crp_mono hSS' h')

theorem Sep.symm (h : Sep G S v w) : Sep G S w v := fun h' => h ((crp G _).symm' h')

/-- Equally coloured vertices have equally many neighbours in a visible set. -/
theorem card_inter_eq (hT : Vis G S T) (h : crp G S v w) :
    #(nbhd G v ∩ T) = #(nbhd G w ∩ T) := by
  classical
  have hm := crp_nbr h
  let P : Quotient (crp G S) → Prop := Quotient.lift (· ∈ T) fun a b hab => propext (hT a b hab)
  have key : ∀ x, #(nbhd G x ∩ T) =
      Multiset.card (((nbhd G x).val.map (Quotient.mk (crp G S))).filter P) := by
    intro x
    rw [Multiset.filter_map, Multiset.card_map, ← filter_mem_eq_inter, card_def, filter_val]
    congr 1
  rw [key, key, hm]

theorem vis_univ : Vis G S univ := fun _ _ _ => by simp

theorem vis_empty : Vis G S ∅ := fun _ _ _ => by simp

theorem Vis.union (h : Vis G S T) (h' : Vis G S T') : Vis G S (T ∪ T') := fun v w hvw => by
  simp only [mem_union, h v w hvw, h' v w hvw]

theorem Vis.inter (h : Vis G S T) (h' : Vis G S T') : Vis G S (T ∩ T') := fun v w hvw => by
  simp only [mem_inter, h v w hvw, h' v w hvw]

theorem Vis.sdiff (h : Vis G S T) (h' : Vis G S T') : Vis G S (T \ T') := fun v w hvw => by
  simp only [mem_sdiff, h v w hvw, h' v w hvw]

theorem Vis.biUnion {ι : Type*} {I : Finset ι} {F : ι → Finset V} (h : ∀ i ∈ I, Vis G S (F i)) :
    Vis G S (I.biUnion F) := fun v w hvw => by
  simp only [mem_biUnion]
  exact exists_congr fun i => and_congr_right fun hi => h i hi v w hvw

/-- `{v : P(|N(v) ∩ T|)}` is visible if `T` is. -/
theorem Vis.filter_card (hT : Vis G S T) (P : ℕ → Prop) [DecidablePred P] :
    Vis G S (univ.filter fun v => P #(nbhd G v ∩ T)) := fun v w hvw => by
  simp only [mem_filter, mem_univ, true_and, card_inter_eq hT hvw]

theorem vis_singleton (hu : u ∈ S) : Vis G S {u} := fun v w hvw => by
  simp only [mem_singleton]
  constructor
  · rintro rfl; exact crp_indiv hu hvw
  · rintro rfl; exact crp_indiv hu ((crp G _).symm' hvw)

/-- `N(T)`, the vertices with a neighbour in `T`. -/
def nbhdSet (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  univ.filter fun v => 0 < #(nbhd G v ∩ T)

/-- `N₁(T)`, the vertices with exactly one neighbour in `T`. -/
def N1 (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  univ.filter fun v => #(nbhd G v ∩ T) = 1

theorem Vis.nbhdSet (hT : Vis G S T) : Vis G S (nbhdSet G T) := hT.filter_card (0 < ·)

theorem Vis.N1 (hT : Vis G S T) : Vis G S (N1 G T) := hT.filter_card (· = 1)

theorem mem_nbhdSet : v ∈ nbhdSet G T ↔ ∃ u ∈ T, G.Adj u v := by
  simp only [nbhdSet, mem_filter, mem_univ, true_and, card_pos]
  constructor
  · rintro ⟨u, hu⟩
    rw [mem_inter, mem_nbhd] at hu
    exact ⟨u, hu.2, hu.1.symm⟩
  · rintro ⟨u, hu, huv⟩
    exact ⟨u, mem_inter.2 ⟨(mem_nbhd G).2 huv.symm, hu⟩⟩

theorem nbhd_eq_nbhdSet (u : V) : nbhd G u = nbhdSet G {u} := by
  ext v
  simp [mem_nbhdSet, G.adj_comm]

theorem vis_nbhd (hu : u ∈ S) : Vis G S (nbhd G u) := by
  rw [nbhd_eq_nbhdSet]
  exact (vis_singleton hu).nbhdSet

theorem sep_of_vis (hT : Vis G S T) (hv : v ∈ T) (hw : w ∉ T) : Sep G S v w :=
  fun h => hw ((hT v w h).1 hv)

theorem sep_of_card (hT : Vis G S T) (h : #(nbhd G v ∩ T) ≠ #(nbhd G w ∩ T)) : Sep G S v w :=
  fun h' => h (card_inter_eq hT h')

/-- **Separation by one individualised vertex** (start of Section 3). If `T` is visible and `z` has
exactly one neighbour in `(N(v) △ N(w)) ∩ T`, then individualising `z` separates `v` and `w`. -/
theorem sep_insert_of_N1 (hT : Vis G S T)
    (hz : #(nbhd G z ∩ ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ T)) = 1) :
    Sep G (insert z S) v w := by
  set T' := T ∩ nbhd G z
  have hT' : Vis G (insert z S) T' :=
    (hT.mono (subset_insert z S)).inter (vis_nbhd (mem_insert_self z S))
  refine sep_of_card hT' ?_
  set X := nbhd G v ∩ T'
  set Y := nbhd G w ∩ T'
  have hX := card_sdiff_add_card_inter X Y
  have hY := card_sdiff_add_card_inter Y X
  have hXY : X ∩ Y = Y ∩ X := inter_comm X Y
  have hdisj : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  have hU : X \ Y ∪ Y \ X = nbhd G z ∩ ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ T) := by
    ext a
    simp only [X, Y, T', mem_union, mem_sdiff, mem_inter, mem_nbhd]
    tauto
  have h1 := card_union_of_disjoint hdisj
  rw [hU, hz] at h1
  rw [hXY] at hX
  omega

/-- **Separation by a vertex of the symmetric difference** (Babai). -/
theorem sep_insert_of_mem (hz : z ∈ nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) :
    Sep G (insert z S) v w := by
  have hT : Vis G (insert z S) {z} := vis_singleton (mem_insert_self z S)
  refine sep_of_card hT ?_
  simp only [mem_union, mem_sdiff] at hz
  rcases hz with ⟨hv, hw⟩ | ⟨hw, hv⟩
  · rw [inter_singleton_of_mem hv, inter_singleton_of_notMem hw]
    simp
  · rw [inter_singleton_of_mem hw, inter_singleton_of_notMem hv]
    simp

/-! ### Classes and singletons -/

open Classical in
variable (G) in
/-- The class of `v`. -/
noncomputable def cls (S : Finset V) (v : V) : Finset V := univ.filter (crp G S v)

variable (G) in
/-- The colour classes. -/
noncomputable def classes (S : Finset V) : Finset (Finset V) := univ.image (cls G S)

variable (G) in
/-- The number of colour classes. -/
noncomputable def ncls (S : Finset V) : ℕ := #(classes G S)

theorem mem_cls : w ∈ cls G S v ↔ crp G S v w := by simp [cls]

theorem mem_cls_self : v ∈ cls G S v := mem_cls.2 ((crp G _).refl' v)

theorem cls_eq_iff : cls G S v = cls G S w ↔ crp G S v w := by
  constructor
  · intro h
    have : w ∈ cls G S v := h ▸ mem_cls_self
    exact mem_cls.1 this
  · intro h
    ext u
    rw [mem_cls, mem_cls]
    exact ⟨fun h' => (crp G _).trans' ((crp G _).symm' h) h', fun h' => (crp G _).trans' h h'⟩

theorem mem_classes {K : Finset V} : K ∈ classes G S ↔ ∃ v, cls G S v = K := by
  simp [classes]

theorem vis_cls : Vis G S (cls G S v) := fun a b hab => by
  rw [mem_cls, mem_cls]
  exact ⟨fun h => (crp G _).trans' h hab, fun h => (crp G _).trans' h ((crp G _).symm' hab)⟩

theorem ncls_le : ncls G S ≤ Fintype.card V := card_image_le

/-- A visible set is the union of the classes it contains. -/
theorem cls_subset_of_vis (hT : Vis G S T) (hv : v ∈ T) : cls G S v ⊆ T := fun w hw =>
  (hT v w (mem_cls.1 hw)).1 hv

/-- **Counting new classes.** If `S ⊆ S'` and every class `K` of `S` contains a set `f K` of
vertices that are pairwise separated by `S'`, then `S'` has at least
`ncls S + ∑_K (|f K| - 1)` classes. -/
theorem ncls_add_le (hSS' : S ⊆ S') (f : Finset V → Finset V)
    (hf : ∀ K ∈ classes G S, f K ⊆ K)
    (hsep : ∀ K ∈ classes G S, ∀ v ∈ f K, ∀ w ∈ f K, v ≠ w → Sep G S' v w) :
    ncls G S + ∑ K ∈ classes G S, (#(f K) - 1) ≤ ncls G S' := by
  classical
  -- the class of `S` containing a class of `S'`
  let g : Finset V → Finset V := fun K' => univ.filter fun u => ∃ x ∈ K', crp G S x u
  have hg : ∀ v, g (cls G S' v) = cls G S v := by
    intro v
    ext u
    simp only [g, mem_filter, mem_univ, true_and, mem_cls]
    constructor
    · rintro ⟨x, hx, hxu⟩; exact (crp G _).trans' (crp_mono hSS' hx) hxu
    · intro h; exact ⟨v, (crp G _).refl' v, h⟩
  have hmaps : ∀ K' ∈ classes G S', g K' ∈ classes G S := by
    intro K' hK'
    obtain ⟨v, rfl⟩ := mem_classes.1 hK'
    rw [hg]; exact mem_classes.2 ⟨v, rfl⟩
  rw [ncls, ncls, card_eq_sum_card_fiberwise hmaps, card_eq_sum_ones (classes G S),
    ← sum_add_distrib]
  refine sum_le_sum fun K hK => ?_
  obtain ⟨v₀, rfl⟩ := mem_classes.1 hK
  -- the fibre contains the class of `v₀` and the classes of the vertices of `f K`
  have hfib1 : cls G S' v₀ ∈ (classes G S').filter fun K' => g K' = cls G S v₀ :=
    mem_filter.2 ⟨mem_classes.2 ⟨v₀, rfl⟩, hg v₀⟩
  have hfib2 : (f (cls G S v₀)).image (cls G S') ⊆
      (classes G S').filter fun K' => g K' = cls G S v₀ := by
    intro K' hK'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hK'
    refine mem_filter.2 ⟨mem_classes.2 ⟨w, rfl⟩, ?_⟩
    rw [hg, cls_eq_iff]
    exact (crp G _).symm' (mem_cls.1 (hf _ hK hw))
  have hinj : #((f (cls G S v₀)).image (cls G S')) = #(f (cls G S v₀)) := by
    refine card_image_of_injOn fun a ha b hb hab => ?_
    by_contra hne
    exact hsep _ hK a ha b hb hne (cls_eq_iff.1 hab)
  have h1 := card_pos.2 ⟨_, hfib1⟩
  have h2 := card_le_card hfib2
  omega

open Classical in
variable (G) in
/-- The singletons. -/
noncomputable def sing (S : Finset V) : Finset V := univ.filter fun v => ∀ w, crp G S v w → w = v

theorem mem_sing : v ∈ sing G S ↔ ∀ w, crp G S v w → w = v := by simp [sing]

theorem vis_singleton_of_sing (hu : u ∈ sing G S) : Vis G S {u} := fun v w hvw => by
  simp only [mem_singleton]
  constructor
  · rintro rfl; exact mem_sing.1 hu w hvw
  · rintro rfl; exact (mem_sing.1 hu v ((crp G _).symm' hvw))

theorem vis_sing : Vis G S (sing G S) := fun v w hvw => by
  constructor
  · intro hv
    obtain rfl := mem_sing.1 hv w hvw
    exact hv
  · intro hw
    obtain rfl := mem_sing.1 hw v ((crp G _).symm' hvw)
    exact hw

theorem cls_of_sing (hu : u ∈ sing G S) : cls G S u = {u} := by
  ext w
  rw [mem_cls, mem_singleton]
  exact ⟨fun h => mem_sing.1 hu w h, fun h => h ▸ (crp G _).refl' u⟩

/-! ### From colour refinement to `k`-WL -/

section Bridge

variable {t k : ℕ} {s : Fin t → V} {C : Type*} {χ : (Fin k → V) → C}

/-- Copying one entry of a tuple into all positions. -/
theorem IsStableRel.const_eq (hχ : WL.IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y)
    (i : Fin k) : χ (fun _ => x i) = χ (fun _ => y i) := by
  classical
  have key : ∀ J : Finset (Fin k), χ (fun j => if j ∈ J then x i else x j) =
      χ (fun j => if j ∈ J then y i else y j) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using h
    | insert j J hj ih =>
      have hc := WL.IsStableRel.copy hχ ih i j
      have e : ∀ z : Fin k → V, update (fun l => if l ∈ J then z i else z l) j
          ((fun l => if l ∈ J then z i else z l) i) =
          fun l => if l ∈ insert j J then z i else z l := by
        intro z
        funext l
        by_cases hl : l = j
        · subst hl; simp only [update_self]; split_ifs <;> simp_all
        · simp only [update_of_ne hl, mem_insert, hl, false_or]
      rwa [e, e] at hc
  simpa using key univ

/-- **Bridge to `k`-WL.** If colour refinement with the entries of `s` individualised is discrete,
then so is `k`-WL for every `k ≥ 2`. -/
theorem irDiscrete_of_crp (hk : 2 ≤ k) (s : Fin t → V)
    (h : ∀ v w, crp G (univ.image s) v w → v = w) : WL.IRDiscrete G s k := by
  intro C χ hχ v w hvw
  let ψ : V → C := fun u => χ fun _ => u
  have hψ : Equit G (univ.image s) ψ := by
    refine ⟨fun u hu v' h' => ?_, fun v' w' h' => ?_⟩
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hu
      exact WL.IsStableRel.const_eq_of_eq_const hχ (by omega) l rfl h'.symm
    · obtain ⟨σ, hσ1, hσ2, -⟩ := WL.IsStableRel.exists_equiv_full hχ hk h'
      have hadj : ∀ u, G.Adj v' u ↔ G.Adj w' (σ u) := fun u => by
        have := (hσ2 u ⟨0, by omega⟩).1
        simpa [G.adj_comm] using this
      have hcol : ∀ u, ψ u = ψ (σ u) := fun u => by
        have := IsStableRel.const_eq hχ (hσ1 u ⟨0, by omega⟩) ⟨0, by omega⟩
        simpa [ψ] using this
      have hN : nbhd G w' = (nbhd G v').map σ.toEmbedding := by
        ext u
        simp only [mem_nbhd, mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hu; exact ⟨σ.symm u, by rw [hadj, Equiv.apply_symm_apply]; exact hu, by simp⟩
        · rintro ⟨a, ha, rfl⟩; exact (hadj a).1 ha
      rw [hN, map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ => hcol u
  exact h v w (crp_of_equit hψ hvw)

end Bridge

end WLUpper
