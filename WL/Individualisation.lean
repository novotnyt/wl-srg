import WL.Basic

/-!
# Individualisation and refinement

We prove the standard fact used throughout the paper (Lemma 2.4): if individualising the `t`
entries of a tuple `s` and running `k`-WL discretises `G` (for `k ≥ 2`), then `(t + k)`-WL
identifies `G` (`WL.identifies_of_irDiscrete`). As a special case, `(n + 2)`-WL identifies every graph on `n`
vertices (`WL.identifies_card_add_two`), the trivial upper bound used in the paper.

We also develop the basic API for stable colourings relative to individualised vertices, which is
what all discretisation proofs of the paper use.
-/

open Function

namespace WL

/-- Two maps from finite types induce the same multiset on `univ` iff they differ by a bijection. -/
theorem exists_equiv_of_map_univ_eq {α γ β : Type*} [Fintype α] [Fintype γ] [DecidableEq β]
    {f : α → β} {g : γ → β} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ γ, ∀ a, f a = g (e a) := by
  classical
  have hc : ∀ b, Fintype.card {a // f a = b} = Fintype.card {c // g c = b} := by
    intro b
    have := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    convert this using 2 <;> exact Multiset.filter_congr fun _ _ => eq_comm
  let e : ∀ b, {a // f a = b} ≃ {c // g c = b} := fun b => Fintype.equivOfCardEq (hc b)
  refine ⟨Equiv.ofFiberEquiv e, fun a => ?_⟩
  exact (Equiv.ofFiberEquiv_map e a).symm

section StableAPI

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {t k : ℕ} {s : Fin t → V} {C : Type*} {χ : (Fin k → V) → C}

namespace IsStableRel

/-- The bijective form of stability (a Duplicator move in the bijective pebble game). -/
theorem exists_equiv (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) :
    ∃ σ : V ≃ V, ∀ w i, χ (update x i w) = χ (update y i (σ w)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq (hχ.refine x y h)
  exact ⟨σ, fun w i => congrFun (hσ w) i⟩

theorem atp_iff (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i j : Fin (t + k)) :
    (Fin.append s x i = Fin.append s x j ↔ Fin.append s y i = Fin.append s y j) ∧
      (G.Adj (Fin.append s x i) (Fin.append s x j) ↔ G.Adj (Fin.append s y i) (Fin.append s y j)) :=
  atp_eq_iff.1 (hχ.atp_eq x y h) i j

theorem eq_iff (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i j : Fin k) :
    x i = x j ↔ y i = y j := by
  simpa using (hχ.atp_iff h (Fin.natAdd t i) (Fin.natAdd t j)).1

theorem adj_iff (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i j : Fin k) :
    G.Adj (x i) (x j) ↔ G.Adj (y i) (y j) := by
  simpa using (hχ.atp_iff h (Fin.natAdd t i) (Fin.natAdd t j)).2

theorem eq_const_iff (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i : Fin k)
    (l : Fin t) : x i = s l ↔ y i = s l := by
  simpa using (hχ.atp_iff h (Fin.natAdd t i) (Fin.castAdd k l)).1

theorem adj_const_iff (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i : Fin k)
    (l : Fin t) : G.Adj (x i) (s l) ↔ G.Adj (y i) (s l) := by
  simpa using (hχ.atp_iff h (Fin.natAdd t i) (Fin.castAdd k l)).2

/-- Copying the `i`-th entry into position `j`. -/
theorem copy (hχ : IsStableRel G s χ) {x y : Fin k → V} (h : χ x = χ y) (i j : Fin k) :
    χ (update x j (x i)) = χ (update y j (y i)) := by
  by_cases hij : i = j
  · subst hij; simpa using h
  obtain ⟨σ, hσ⟩ := hχ.exists_equiv h
  have h1 := hσ (x i) j
  have h2 := (hχ.eq_iff h1 i j).1
  simp only [ne_eq, hij, not_false_eq_true, update_of_ne, update_self, true_implies] at h2
  rw [h1, ← h2]

/-- The full bijective form of stability (for `k ≥ 2`): a single bijection `σ` works for all
positions simultaneously, and it preserves adjacency and equality to *every* entry of the tuple and
to every individualised vertex. This is what makes counts such as the number of common neighbours
of all entries of a tuple invariant. -/
theorem exists_equiv_full (hχ : IsStableRel G s χ) (hk : 2 ≤ k) {x y : Fin k → V}
    (h : χ x = χ y) :
    ∃ σ : V ≃ V, (∀ w i, χ (update x i w) = χ (update y i (σ w))) ∧
      (∀ w j, (G.Adj w (x j) ↔ G.Adj (σ w) (y j)) ∧ (w = x j ↔ σ w = y j)) ∧
      (∀ w l, (G.Adj w (s l) ↔ G.Adj (σ w) (s l)) ∧ (w = s l ↔ σ w = s l)) := by
  obtain ⟨σ, hσ⟩ := hχ.exists_equiv h
  refine ⟨σ, hσ, fun w j => ?_, fun w l => ?_⟩
  · obtain ⟨i, hij⟩ : ∃ i : Fin k, i ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    have ha := hχ.adj_iff (hσ w i) i j
    have he := hχ.eq_iff (hσ w i) i j
    simp only [update_self, ne_eq, Ne.symm hij, not_false_eq_true, update_of_ne] at ha he
    exact ⟨ha, he⟩
  · have ha := hχ.adj_const_iff (hσ w ⟨0, by omega⟩) ⟨0, by omega⟩ l
    have he := hχ.eq_const_iff (hσ w ⟨0, by omega⟩) ⟨0, by omega⟩ l
    simp only [update_self] at ha he
    exact ⟨ha, he⟩

end IsStableRel

omit [DecidableEq V] in
/-- Transporting a count along a bijection. -/
theorem card_filter_eq_of_equiv {p q : V → Prop} [DecidablePred p] [DecidablePred q] (σ : V ≃ V)
    (h : ∀ w, p w ↔ q (σ w)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv σ _ _ fun w => by simp [h w]

/-- Vertices of the individualised tuple are discrete. -/
theorem IsStableRel.const_eq_of_eq_const (hχ : IsStableRel G s χ) (hk : 0 < k) {v w : V}
    (l : Fin t) (hv : v = s l) (h : χ (fun _ => v) = χ (fun _ => w)) : w = s l :=
  (hχ.eq_const_iff h ⟨0, hk⟩ l).1 hv

end StableAPI

/-! ### From individualisation-refinement to identification -/

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The colouring computed by `(t + k)`-WL, restricted to tuples starting with `s`, is stable
relative to `s` (once the `(t + k)`-WL colouring has stabilised). -/
theorem isStableRel_of_stable_round {t k R : ℕ} (s : Fin t → V)
    (hR : ∀ x y : Fin (t + k) → V,
      col G (t + k) (R + 1) x = col G (t + k) (R + 1) y ↔ col G (t + k) R x = col G (t + k) R y) :
    IsStableRel G s fun x : Fin k → V => col G (t + k) R (Fin.append s x) where
  atp_eq x y h := atp_of_col h
  refine x y h := by
    have h1 := multiset_of_col_succ ((hR _ _).2 h)
    have h2 := congrArg (Multiset.map fun f : Fin (t + k) → Col (t + k) R => f ∘ Fin.natAdd t) h1
    simp only [Multiset.map_map, comp_def] at h2
    simpa only [append_update_natAdd] using h2

/-- **Individualisation-refinement bound** (Lemma 2.4). If individualising the `t`
entries of `s` and running `k`-WL (`k ≥ 2`) discretises `G`, then `(t + k)`-WL identifies `G`. -/
theorem identifies_of_irDiscrete {t k : ℕ} (hk : 2 ≤ k) (s : Fin t → V) (h : IRDiscrete G s k) :
    Identifies (t + k) G := by
  intro W _ _ H _ hGH
  have hcard : Fintype.card V = Fintype.card W := card_eq_of_indist (by omega) hGH
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · have : IsEmpty W := Fintype.card_eq_zero_iff.1 (hcard ▸ Fintype.card_eq_zero)
    exact ⟨⟨Equiv.equivOfIsEmpty V W, fun {a} => isEmptyElim a⟩⟩
  obtain ⟨R, hR⟩ := exists_stable_round G (t + k)
  have hstab := isStableRel_of_stable_round (k := k) s hR
  have hinj := h _ _ hstab
  -- positions of the first two free coordinates
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  -- a tuple of `H` with the same colour as `s ++ (v₀, …, v₀)` in a late round
  have hmem : col G (t + k) (R + (k + 1) + (k + 1)) (Fin.append s fun _ => v0) ∈
      hist H (t + k) (R + (k + 1) + (k + 1)) := by
    rw [← (indist_iff_hist (by omega : 2 ≤ t + k)).mp hGH]
    exact Multiset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩
  obtain ⟨y0, -, hy0⟩ := Multiset.mem_map.1 hmem
  set s' : Fin t → W := fun i => y0 (Fin.castAdd k i) with hs'
  set x0 : Fin k → W := fun i => y0 (Fin.natAdd t i) with hx0
  have hy0' : y0 = Fin.append s' x0 := (Fin.append_castAdd_natAdd).symm
  rw [hy0'] at hy0
  -- the bijection `φ`
  have hφ : ∀ v : V, ∃ w : W, col G (t + k) (R + (k + 1)) (Fin.append s fun _ => v) =
      col H (t + k) (R + (k + 1)) (Fin.append s' fun _ => w) := by
    intro v
    have h1 : col G (t + k) (R + (k + 1) + k + 1) (Fin.append s fun _ => v0) =
        col H (t + k) (R + (k + 1) + k + 1) (Fin.append s' x0) := hy0.symm
    obtain ⟨u, hu⟩ := exists_col_update h1 (Fin.natAdd t p0) v
    rw [append_update_natAdd, append_update_natAdd] at hu
    have := col_append_const hu p0
    simp only [update_self] at this
    exact ⟨_, this⟩
  choose φ hφ using hφ
  have hR' : ∀ v v', col G (t + k) R (Fin.append s fun _ => v) =
      col G (t + k) R (Fin.append s fun _ => v') → v = v' := fun v v' hvv' => hinj hvv'
  have hφinj : Injective φ := by
    intro v v' hvv'
    apply hR'
    have h1 := hφ v
    have h2 := hφ v'
    rw [hvv'] at h1
    exact col_of_col_le (Nat.le_add_right _ _) (h1.trans h2.symm)
  have hφbij : Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφinj, hcard⟩
  refine ⟨⟨Equiv.ofBijective φ hφbij, fun {v1 v2} => ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  -- replace the second free coordinate of `s ++ (v₁, …, v₁)` by `v₂`
  have h1 : col G (t + k) (R + k + 1) (Fin.append s fun _ => v1) =
      col H (t + k) (R + k + 1) (Fin.append s' fun _ => φ v1) := hφ v1
  obtain ⟨u, hu⟩ := exists_col_update h1 (Fin.natAdd t p1) v2
  rw [append_update_natAdd, append_update_natAdd] at hu
  have hadj := (atp_eq_iff.1 (atp_of_col hu) (Fin.natAdd t p0) (Fin.natAdd t p1)).2
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  simp only [Fin.append_right, update_self, ne_eq, hp01, not_false_eq_true, update_of_ne]
    at hadj
  -- `u = φ v₂`
  have hc := col_append_const hu p1
  simp only [update_self] at hc
  obtain ⟨v3, rfl⟩ := hφbij.2 u
  have h3 := col_of_col_le (Nat.le_add_right R (k + 1)) (hφ v3)
  have : v2 = v3 := hR' _ _ (hc.trans h3.symm)
  subst this
  exact hadj.symm

/-- Individualising all vertices discretises the graph. -/
theorem irDiscrete_of_surjective {t k : ℕ} (hk : 0 < k) (s : Fin t → V) (hs : Surjective s) :
    IRDiscrete G s k := by
  intro C χ hχ v w h
  obtain ⟨l, rfl⟩ := hs v
  exact (hχ.const_eq_of_eq_const hk l rfl h).symm

/-- The trivial bound: `(n + 2)`-WL identifies every graph on `n` vertices. -/
theorem identifies_card_add_two : Identifies (Fintype.card V + 2) G := by
  let e := Fintype.equivFin V
  exact identifies_of_irDiscrete le_rfl (fun i => e.symm i)
    (irDiscrete_of_surjective (by norm_num) _ e.symm.surjective)

theorem dim_le_card_add_two : dim G ≤ Fintype.card V + 2 :=
  dim_le identifies_card_add_two

end Bridge

/-! ### Invariance under isomorphism -/

section Iso

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph V'} [DecidableRel G'.Adj]

theorem col_iso (e : G ≃g G') (k : ℕ) : ∀ (r : ℕ) (x : Fin k → V),
    col G' k r (e ∘ x) = col G k r x
  | 0, x => by
    refine atp_eq_iff.2 fun i j => ⟨?_, ?_⟩
    · simp
    · exact e.map_adj_iff
  | r + 1, x => by
    rw [col_succ, col_succ, col_iso e k r x]
    congr 1
    rw [← Finset.map_univ_equiv e.toEquiv, Finset.map_val, Multiset.map_map]
    congr 1
    funext w i
    show col G' k r (update (e ∘ x) i (e w)) = col G k r (update x i w)
    rw [← comp_update, col_iso e k r]

theorem hist_iso (e : G ≃g G') (k r : ℕ) : hist G' k r = hist G k r := by
  unfold hist
  have : (Finset.univ : Finset (Fin k → V')) =
      Finset.univ.map (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).toEmbedding :=
    (Finset.map_univ_equiv _).symm
  rw [this, Finset.map_val, Multiset.map_map]
  congr 1
  funext x
  exact col_iso e k r x

theorem Identifies.of_iso {k : ℕ} (h : Identifies k G) (e : G ≃g G') : Identifies k G' := by
  intro W _ _ H _ hGH
  have hind : Indist k G H := by
    match k with
    | 0 => trivial
    | 1 =>
      have hc : ∀ r x, CR.colour G r x = CR.colour G' r (e x) := by
        intro r
        induction r with
        | zero => intro x; rfl
        | succ r ih =>
          intro x
          exact Prod.ext (ih x)
            (CR.map_neighbors G G' x (e x) e.toEquiv (fun _ => e.map_adj_iff.symm) r ih)
      intro r
      rw [← hGH r, CR.hist, CR.hist, ← Finset.map_univ_equiv e.toEquiv,
        Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => hc r x
    | j + 2 => exact fun r => (hist_iso e _ r).symm.trans (hGH r)
  obtain ⟨f⟩ := h W H hind
  exact ⟨e.symm.trans f⟩

end Iso

end WL
