import WL.Individualisation

/-!
# Trivial strongly regular graphs

Disjoint unions of equal cliques (`μ = 0`, including the complete graph) and their complements
(complete multipartite graphs with equal parts, `μ = k`) are identified by `2`-WL.

The proofs use two general facts:
* `k`-WL indistinguishability and identification are preserved under complementation
  (`WL.Indist.compl`, `WL.Identifies.compl`);
* if `2`-WL does not distinguish `G` and `H`, then every pair of vertices of `H` has a "twin"
  pair in `G` together with a bijection preserving adjacency to both entries
  (`WL.exists_pair_of_indist`). In particular, `2`-WL indistinguishability transfers the strongly
  regular parameters (`SimpleGraph.IsSRGWith.of_indist`).
-/

open Function

namespace WL

/-! ### Complements -/

/-- The map on colours induced by complementing the graph. -/
def complCol (k : ℕ) : (r : ℕ) → Col k r → Col k r
  | 0 => fun a i j => ((a i j).1, !(a i j).1 && !(a i j).2)
  | r + 1 => fun c =>
    let c' : Col k r × Multiset (Fin k → Col k r) := c
    ((complCol k r c'.1, c'.2.map fun f => complCol k r ∘ f) :
      Col k r × Multiset (Fin k → Col k r))

section Compl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem col_compl (k : ℕ) : ∀ (r : ℕ) (x : Fin k → V), col Gᶜ k r x = complCol k r (col G k r x)
  | 0, x => by
    funext i j
    simp only [col, atp, complCol, SimpleGraph.compl_adj, Prod.mk.injEq, true_and]
    by_cases h : x i = x j <;> simp [h]
  | r + 1, x => by
    rw [col_succ, col_succ]
    simp only [complCol, col_compl k r, Multiset.map_map]
    rfl

theorem hist_compl (k r : ℕ) : hist Gᶜ k r = (hist G k r).map (complCol k r) := by
  simp only [hist, Multiset.map_map, comp_def, col_compl]

end Compl

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `k`-WL indistinguishability is preserved by taking complements. -/
theorem Indist.compl {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {k : ℕ} (h : Indist k G H) (hk : 2 ≤ k) : Indist k Gᶜ Hᶜ := by
  rw [indist_iff_hist hk] at h ⊢
  intro r
  rw [hist_compl, hist_compl, h r]

theorem Identifies.compl {k : ℕ} (h : Identifies k G) (hk : 2 ≤ k) : Identifies k Gᶜ := by
  intro W _ _ H _ hGH
  have h' : Indist k G Hᶜ := by
    have := hGH.compl hk
    rw [indist_iff_hist hk] at this ⊢
    intro r
    rw [← this r]
    simp only [hist, col_compl]
    congr 1
    funext x
    rw [← col_compl, ← col_compl]
    congr 1
    exact (compl_compl G).symm
  obtain ⟨e⟩ := h W Hᶜ h'
  refine ⟨⟨e.toEquiv, fun {a b} => ?_⟩⟩
  show H.Adj (e a) (e b) ↔ Gᶜ.Adj a b
  have hc := e.map_adj_iff (v := a) (w := b)
  rw [SimpleGraph.compl_adj] at hc ⊢
  by_cases hab : a = b
  · subst hab; simp
  · have hne : e a ≠ e b := fun h => hab (e.injective h)
    simp only [ne_eq, hab, not_false_eq_true, true_and]
    rw [← hc]
    exact ⟨fun hH ⟨_, hn⟩ => hn hH, fun h => by by_contra hH; exact h ⟨hne, hH⟩⟩

/-! ### Transfer of pair invariants by `2`-WL -/

/-- Every pair of vertices of a graph `H` that is `2`-WL indistinguishable from `G` has a twin pair
in `G`: same equality and adjacency type, and a bijection `σ` preserving adjacency to both
entries. -/
theorem exists_pair_of_indist {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h : Indist 2 G H) (w₁ w₂ : W) :
    ∃ v₁ v₂ : V, (v₁ = v₂ ↔ w₁ = w₂) ∧ (G.Adj v₁ v₂ ↔ H.Adj w₁ w₂) ∧
      ∃ σ : V ≃ W, ∀ u, (G.Adj u v₁ ↔ H.Adj (σ u) w₁) ∧ (G.Adj u v₂ ↔ H.Adj (σ u) w₂) := by
  classical
  have hmem : col H 2 1 ![w₁, w₂] ∈ hist G 2 1 := by
    rw [h 1]; exact Multiset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩
  obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 hmem
  have ha := atp_eq_iff.1 (atp_of_col hx) 0 1
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq (multiset_of_col_succ hx)
  refine ⟨x 0, x 1, by simpa using ha.1, by simpa using ha.2, σ, fun u => ⟨?_, ?_⟩⟩
  · have := (atp_eq_iff.1 (congrFun (hσ u) 1) 1 0).2
    simpa [col] using this
  · have := (atp_eq_iff.1 (congrFun (hσ u) 0) 0 1).2
    simpa [col] using this

omit [DecidableEq V] in
theorem card_neighbors_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {v : V} {w : W} (σ : V ≃ W) (hσ : ∀ u, G.Adj u v ↔ H.Adj (σ u) w) :
    G.degree v = H.degree w := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (σ.subtypeEquiv fun u => by
    simp only [SimpleGraph.mem_neighborSet]; rw [G.adj_comm, H.adj_comm]; exact hσ u)

omit [DecidableEq V] in
theorem card_commonNeighbors_eq {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {v₁ v₂ : V} {w₁ w₂ : W} (σ : V ≃ W)
    (hσ : ∀ u, (G.Adj u v₁ ↔ H.Adj (σ u) w₁) ∧ (G.Adj u v₂ ↔ H.Adj (σ u) w₂)) :
    Fintype.card (G.commonNeighbors v₁ v₂) = Fintype.card (H.commonNeighbors w₁ w₂) :=
  Fintype.card_congr (σ.subtypeEquiv fun u => by
    simp only [SimpleGraph.mem_commonNeighbors]
    rw [G.adj_comm, H.adj_comm, G.adj_comm v₂, H.adj_comm w₂, (hσ u).1, (hσ u).2])

end WL

namespace SimpleGraph

open WL

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- `2`-WL indistinguishable graphs are strongly regular with the same parameters. -/
theorem IsSRGWith.of_indist {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hG : G.IsSRGWith n k ℓ μ) (h : Indist 2 G H) : H.IsSRGWith n k ℓ μ where
  card := (card_eq_of_indist (by norm_num) h).symm.trans hG.card
  regular w := by
    obtain ⟨v₁, v₂, -, -, σ, hσ⟩ := exists_pair_of_indist h w w
    rw [← card_neighbors_eq σ fun u => (hσ u).2]
    exact hG.regular v₂
  of_adj w₁ w₂ hw := by
    obtain ⟨v₁, v₂, -, ha, σ, hσ⟩ := exists_pair_of_indist h w₁ w₂
    rw [← card_commonNeighbors_eq σ hσ]
    exact hG.of_adj v₁ v₂ (ha.2 hw)
  of_not_adj w₁ w₂ hne hw := by
    obtain ⟨v₁, v₂, he, ha, σ, hσ⟩ := exists_pair_of_indist h w₁ w₂
    rw [← card_commonNeighbors_eq σ hσ]
    exact hG.of_not_adj (fun h' => hne (he.1 h')) fun h' => hw (ha.1 h')

/-! ### Disjoint unions of equal cliques -/

/-- Two graphs whose adjacency is "distinct and equivalent" for equivalence relations with all
classes of the same size `c` are isomorphic, provided they have the same number of vertices. -/
theorem nonempty_iso_of_setoid {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (sV : Setoid V) (sW : Setoid W)
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ sV x y) (hH : ∀ x y, H.Adj x y ↔ x ≠ y ∧ sW x y) (c : ℕ)
    (hcV : ∀ x, Nat.card {y // sV x y} = c) (hcW : ∀ x, Nat.card {y // sW x y} = c)
    (hcard : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) := by
  classical
  have hfib : ∀ {X : Type} [Fintype X] (s : Setoid X), (∀ x, Nat.card {y // s x y} = c) →
      ∀ q : Quotient s, Fintype.card {x // Quotient.mk s x = q} = c := by
    intro X _ s hc q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [← hc x, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
        rw [Quotient.eq]; exact ⟨Setoid.symm, Setoid.symm⟩)
  have hcardq : ∀ {X : Type} [Fintype X] (s : Setoid X), (∀ x, Nat.card {y // s x y} = c) →
      Fintype.card X = Fintype.card (Quotient s) * c := by
    intro X _ s hc
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)), Fintype.card_sigma]
    simp [hfib s hc]
  have hpos : ∀ {X : Type} [Fintype X] (s : Setoid X), (∀ x, Nat.card {y // s x y} = c) →
      X → 0 < c := by
    intro X _ s hc x
    have : Nonempty {y // s x y} := ⟨⟨x, Setoid.refl x⟩⟩
    rw [← hc x]
    exact Nat.card_pos
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · -- then both types are empty
    have hV : IsEmpty V := ⟨fun x => (hpos sV hcV x).ne' hc0⟩
    have hW : IsEmpty W := ⟨fun x => (hpos sW hcW x).ne' hc0⟩
    exact ⟨⟨Equiv.equivOfIsEmpty V W, fun {a} => isEmptyElim a⟩⟩
  have hq : Fintype.card (Quotient sV) = Fintype.card (Quotient sW) := by
    have h1 := hcardq sV hcV
    have h2 := hcardq sW hcW
    rw [hcard] at h1
    exact Nat.eq_of_mul_eq_mul_right hc0 (h1.symm.trans h2)
  let e₀ : Quotient sV ≃ Quotient sW := Fintype.equivOfCardEq hq
  let ef : ∀ q, {x // Quotient.mk sV x = q} ≃ {y // Quotient.mk sW y = e₀ q} := fun q =>
    Fintype.equivOfCardEq (by rw [hfib sV hcV, hfib sW hcW])
  let e : V ≃ W := (Equiv.sigmaFiberEquiv (Quotient.mk sV)).symm.trans
    ((Equiv.sigmaCongr e₀ ef).trans (Equiv.sigmaFiberEquiv (Quotient.mk sW)))
  have he : ∀ x, Quotient.mk sW (e x) = e₀ (Quotient.mk sV x) := fun x =>
    (ef (Quotient.mk sV x) ⟨x, rfl⟩).2
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  show H.Adj (e x) (e y) ↔ G.Adj x y
  rw [hG, hH, ← Quotient.eq (r := sW), ← Quotient.eq (r := sV), he, he, e₀.apply_eq_iff_eq]
  exact and_congr e.injective.ne_iff Iff.rfl

/-- A graph in which adjacency together with equality is transitive, i.e. a disjoint union of
cliques. -/
def IsCliqueUnion (G : SimpleGraph V) : Prop :=
  ∀ x y z, x ≠ y → ¬ G.Adj x y → G.Adj x z → G.Adj z y → False

/-- The equivalence relation "equal or adjacent" of a disjoint union of cliques. -/
def cliqueSetoid (G : SimpleGraph V) (hG : IsCliqueUnion G) : Setoid V where
  r x y := x = y ∨ G.Adj x y
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun {x y} h => h.imp Eq.symm fun h => h.symm, ?_⟩
    rintro x y z (rfl | hxy) (rfl | hyz)
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · by_cases hxz : x = z
      · exact Or.inl hxz
      · by_contra hc
        exact hG x z y hxz (fun h => hc (Or.inr h)) hxy hyz

theorem card_cliqueSetoid_class (hG : IsCliqueUnion G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (x : V) : Nat.card {y // cliqueSetoid G hG x y} = k + 1 := by
  classical
  have : {y // cliqueSetoid G hG x y} ≃ (insert x (G.neighborFinset x) : Finset V) :=
    Equiv.subtypeEquivRight fun y => by
      show (x = y ∨ G.Adj x y) ↔ _
      simp [eq_comm]
  rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hreg x]

/-- Two `k`-regular disjoint unions of cliques of the same order are isomorphic. -/
theorem nonempty_iso_of_isCliqueUnion {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {k : ℕ} (hG : IsCliqueUnion G) (hH : IsCliqueUnion H)
    (hGr : G.IsRegularOfDegree k) (hHr : H.IsRegularOfDegree k)
    (hcard : Fintype.card V = Fintype.card W) : Nonempty (G ≃g H) :=
  nonempty_iso_of_setoid (cliqueSetoid G hG) (cliqueSetoid H hH)
    (fun _ _ => ⟨fun h => ⟨G.ne_of_adj h, Or.inr h⟩, fun ⟨hne, h⟩ => h.resolve_left hne⟩)
    (fun _ _ => ⟨fun h => ⟨H.ne_of_adj h, Or.inr h⟩, fun ⟨hne, h⟩ => h.resolve_left hne⟩)
    (k + 1) (card_cliqueSetoid_class hG hGr) (card_cliqueSetoid_class hH hHr) hcard

/-- A regular disjoint union of cliques is identified by `2`-WL. -/
theorem identifies_two_of_isCliqueUnion {k : ℕ} (hG : IsCliqueUnion G)
    (hreg : G.IsRegularOfDegree k) : Identifies 2 G := by
  intro W _ _ H _ h
  have hHr : H.IsRegularOfDegree k := fun w => by
    obtain ⟨v₁, v₂, -, -, σ, hσ⟩ := exists_pair_of_indist h w w
    rw [← card_neighbors_eq σ fun u => (hσ u).2]
    exact hreg v₂
  have hH : IsCliqueUnion H := by
    intro x y z hxy hnxy hxz hzy
    obtain ⟨v₁, v₂, he, ha, σ, hσ⟩ := exists_pair_of_indist h x y
    exact hG v₁ v₂ (σ.symm z) (fun h' => hxy (he.1 h')) (fun h' => hnxy (ha.1 h'))
      (by rw [G.adj_comm, (hσ _).1, σ.apply_symm_apply, H.adj_comm]; exact hxz)
      ((hσ _).2.2 (by rw [σ.apply_symm_apply]; exact hzy))
  exact nonempty_iso_of_isCliqueUnion hG hH hreg hHr (card_eq_of_indist (by norm_num) h)

namespace IsSRGWith

omit [DecidableEq V] in
theorem cliqueUnion_of_mu_eq_zero (h : G.IsSRGWith n k ℓ μ) (hμ : μ = 0) :
    IsCliqueUnion G := by
  intro x y z hxy hnxy hxz hzy
  have := h.of_not_adj hxy hnxy
  rw [hμ, Fintype.card_eq_zero_iff] at this
  exact this.false ⟨z, (G.mem_commonNeighbors).2 ⟨hxz, hzy.symm⟩⟩

/-- A disjoint union of equal cliques is identified by `2`-WL. -/
theorem identifies_two_of_mu_eq_zero (h : G.IsSRGWith n k ℓ μ) (hμ : μ = 0) :
    WL.Identifies 2 G :=
  identifies_two_of_isCliqueUnion (h.cliqueUnion_of_mu_eq_zero hμ) h.regular

/-- The complete graph is identified by `2`-WL. -/
theorem identifies_two_of_top (h : G.IsSRGWith n k ℓ μ) (hG : G = ⊤) : WL.Identifies 2 G :=
  identifies_two_of_isCliqueUnion (fun x y _ hxy hnxy _ _ => hnxy (by rw [hG]; exact hxy))
    h.regular

omit [DecidableEq V] in
theorem cliqueUnion_compl_of_mu_eq_k (h : G.IsSRGWith n k ℓ μ) (hμ : μ = k) :
    IsCliqueUnion Gᶜ := by
  intro x y z hxy hnxy hxz hzy
  rw [compl_adj, not_and, not_not] at hnxy
  have hadj := hnxy hxy
  rw [compl_adj] at hxz hzy
  -- `x` and `z` are distinct and non-adjacent in `G`, so `N(x) ⊆ N(z)`
  have hcn := h.of_not_adj hxz.1 hxz.2
  rw [hμ] at hcn
  have hsub : G.neighborFinset x ⊆ G.neighborFinset z := by
    have h1 : (G.commonNeighbors x z).toFinset ⊆ G.neighborFinset x := fun u hu => by
      simp only [Set.mem_toFinset, mem_commonNeighbors] at hu
      simpa using hu.1
    have h2 : (G.commonNeighbors x z).toFinset = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le h1 (by
        rw [Set.toFinset_card, hcn, card_neighborFinset_eq_degree, h.regular x])
    intro u hu
    rw [← h2] at hu
    simp only [Set.mem_toFinset, mem_commonNeighbors] at hu
    simpa using hu.2
  have : y ∈ G.neighborFinset z := hsub (by simpa using hadj)
  exact hzy.2 (by simpa using this)

/-- A complete multipartite graph with equal parts is identified by `2`-WL. -/
theorem identifies_two_of_mu_eq_k (h : G.IsSRGWith n k ℓ μ) (hμ : μ = k) :
    WL.Identifies 2 G := by
  have hc := h.cliqueUnion_compl_of_mu_eq_k hμ
  have h' := (identifies_two_of_isCliqueUnion hc h.regular.compl).compl le_rfl
  exact h'.of_iso ⟨Equiv.refl V, by simp⟩

end IsSRGWith

end SimpleGraph
