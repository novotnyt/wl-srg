import SRGLogUpperBound.Refinement
import SRGLogUpperBound.Exceptional

/-! # Individualisation, bases and automorphisms

A discrete equitable partition has trivial pointwise stabiliser. Ordinary
colour refinement commutes with complementation.
-/

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every vertex has a distinct colour after individualising `S` and refining. -/
def Discrete (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v w, crp G S v w → v = w

/-- A base has trivial pointwise stabiliser. -/
def IsBase (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ σ : G ≃g G, (∀ u ∈ S, σ u = u) → σ = RelIso.refl _

/-! ### Complements -/

/-- Every vertex is itself, a neighbour, or a non-neighbour. -/
theorem nbhd_compl_map {C : Type*} (ψ : V → C) (v : V) :
    (nbhd Gᶜ v).val.map ψ + (nbhd G v).val.map ψ + {ψ v} = (univ : Finset V).val.map ψ := by
  have h1 : Disjoint (nbhd Gᶜ v) (nbhd G v) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_nbhd, SimpleGraph.compl_adj] at hu
    exact hu.2 ((mem_nbhd G).1 hu')
  have h2 : Disjoint ((nbhd Gᶜ v).disjUnion (nbhd G v) h1) {v} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_disjUnion, mem_nbhd, mem_nbhd]
    simp
  have h3 : ((nbhd Gᶜ v).disjUnion (nbhd G v) h1).disjUnion {v} h2 = univ := by
    ext u
    simp only [Finset.mem_disjUnion, mem_nbhd, SimpleGraph.compl_adj, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    by_cases huv : u = v
    · exact Or.inr huv
    · by_cases hadj : G.Adj v u
      · exact Or.inl (Or.inr hadj)
      · exact Or.inl (Or.inl ⟨Ne.symm huv, hadj⟩)
  rw [← h3]
  simp only [Finset.disjUnion_val, Multiset.map_add, Finset.singleton_val,
    Multiset.map_singleton]

/-- A colouring is equitable for `G` if and only if it is equitable for `Gᶜ`. -/
theorem equit_compl_iff {S : Finset V} {C : Type*} {ψ : V → C} :
    Equit Gᶜ S ψ ↔ Equit G S ψ := by
  constructor
  · intro h
    refine ⟨h.indiv, fun v w hvw => ?_⟩
    have hv := nbhd_compl_map (G := G) ψ v
    have hw := nbhd_compl_map (G := G) ψ w
    rw [h.nbr v w hvw, hvw, ← hw] at hv
    exact add_left_cancel (add_right_cancel hv)
  · intro h
    refine ⟨h.indiv, fun v w hvw => ?_⟩
    have hv := nbhd_compl_map (G := G) ψ v
    have hw := nbhd_compl_map (G := G) ψ w
    rw [h.nbr v w hvw, hvw, ← hw] at hv
    exact add_right_cancel (add_right_cancel hv)

/-- Colour refinement computes the same partition on `G` and on `Gᶜ`. -/
theorem crp_compl (S : Finset V) (v w : V) : crp Gᶜ S v w ↔ crp G S v w :=
  ⟨fun h => crp_of_equit (equit_compl_iff.1 (equit_crp Gᶜ S)) (Quotient.sound h),
    fun h => crp_of_equit (equit_compl_iff.2 (equit_crp G S)) (Quotient.sound h)⟩

theorem discrete_compl {S : Finset V} : Discrete Gᶜ S ↔ Discrete G S := by
  simp only [Discrete, crp_compl]

/-! ### Bases and automorphisms -/

/-- Colour refinement with `S` individualised is invariant under automorphisms fixing `S`
pointwise: every vertex has the colour of its image. -/
theorem crp_aut {S : Finset V} (σ : G ≃g G) (hσ : ∀ u ∈ S, σ u = u) (v : V) :
    crp G S v (σ v) := by
  suffices h : ∀ t v, CR.part G (indivCol S) t v (σ v) from h _ v
  intro t
  induction t with
  | zero =>
    intro v
    rw [CR.part_zero_iff]
    unfold indivCol
    by_cases hv : v ∈ S
    · rw [hσ v hv]
    · have hv' : σ v ∉ S := fun h => hv (σ.injective (hσ _ h) ▸ h)
      simp [hv, hv']
  | succ t ih =>
    intro v
    rw [CR.part_succ_iff]
    refine ⟨ih v, ?_⟩
    have hN : univ.filter (G.Adj (σ v)) = (univ.filter (G.Adj v)).map σ.toEquiv.toEmbedding := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hu
        refine ⟨σ.symm u, ?_, by simp⟩
        rw [← σ.map_adj_iff]
        simpa using hu
      · rintro ⟨a, ha, rfl⟩
        exact σ.map_adj_iff.2 ha
    rw [hN, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun u _ => Quotient.sound (ih u)

/-- If colour refinement with `S` individualised is discrete, then `S` is a base: an automorphism
fixing `S` pointwise is the identity. -/
theorem Discrete.eq_refl {S : Finset V} (hS : Discrete G S) (σ : G ≃g G)
    (hσ : ∀ u ∈ S, σ u = u) : σ = RelIso.refl _ :=
  RelIso.ext fun v => (hS v (σ v) (crp_aut σ hσ v)).symm

omit [DecidableRel G.Adj] [DecidableEq V] in
/-- An automorphism is determined by its restriction to a base. -/
theorem IsBase.card_aut_le {S : Finset V} (hS : IsBase G S) :
    Nat.card (G ≃g G) ≤ Fintype.card V ^ S.card := by
  let f : (G ≃g G) → (S → V) := fun σ u => σ u
  have hf : Function.Injective f := by
    intro σ τ h
    have h' := hS (σ.trans τ.symm) fun u hu => by
      have := congrFun h ⟨u, hu⟩
      simp only [f] at this
      simp [this]
    refine RelIso.ext fun v => ?_
    have := congrArg (fun ρ : G ≃g G => ρ v) h'
    simp only [RelIso.trans_apply, RelIso.refl_apply] at this
    rw [RelIso.symm_apply_eq] at this
    exact this
  calc Nat.card (G ≃g G) ≤ Nat.card (S → V) := Nat.card_le_card_of_injective f hf
    _ = Fintype.card V ^ S.card := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `Discrete G S` is the discreteness of colour refinement (`CR.Discrete`, from
`WL.ColourRefinement`) on `G` with the vertices of `S` individualised. -/
theorem Discrete.cr {S : Finset V} (hS : Discrete G S) : CR.Discrete G (indivCol S) :=
  ⟨(exists_stable G S).choose, hS⟩

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem IsBase.card_aut_le_rpow {S : Finset V} (hb : IsBase G S) {n : ℕ}
    (h : Fintype.card V = n) (hn : 1 ≤ n) {b : ℝ} (hs : (S.card : ℝ) ≤ b) :
    (Nat.card (G ≃g G) : ℝ) ≤ (n : ℝ) ^ b := by
  have haut := hb.card_aut_le
  rw [h] at haut
  calc (Nat.card (G ≃g G) : ℝ) ≤ ((n ^ S.card : ℕ) : ℝ) := by exact_mod_cast haut
    _ = (n : ℝ) ^ (S.card : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs

end WLUpper
