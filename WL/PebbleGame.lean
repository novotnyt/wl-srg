import WL.Individualisation

/-!
# The bijective pebble game and `k`-WL

`DuplicatorWins k G H` formalises "Duplicator has a winning strategy in the bijective `k`-pebble
game on `G` and `H`" (Hella): there is a family `S` of positions containing the empty position,
consisting of partial isomorphisms, and closed under rounds — for every position in `S` and every
pebble pair `i` that Spoiler picks up, Duplicator has a bijection `f` such that wherever Spoiler
puts pebble `i` (on `x` and `f x`), the new position is again in `S`.

We prove the direction of the Cai–Fürer–Immerman/Hella correspondence that lower bounds use: if
Duplicator has a winning strategy in the bijective `(k+1)`-pebble game on `G` and `H`, then `k`-WL
(`WL.col` of `WL.Basic`) does not distinguish `G` and `H` (`indist_of_duplicatorWins`).

* `PebbleGame.col_eq_of_pebbled`: if the entries of `x` and `y` are pebbled in a position of the
  winning strategy (several entries may share a pebble), then `x` and `y` have the same colour in
  every round. In the refinement step Spoiler picks up a pebble that carries no entry; there is
  one, since only `k` of the `k + 1` pebbles carry entries.
* `PebbleGame.ms_eq_of_pebbled`: the same for the multisets of colours of all tuples that agree
  with `x` on the coordinates `≥ t`; the coordinates `< t` are summed over one at a time, using
  Duplicator's bijection for the pebble with the same index.
* `indist_of_duplicatorWins`: the case `t = k` from the empty position.
* `le_dim_of_indist`: a graph that is not isomorphic to a graph which `j`-WL does not distinguish
  from it for any `j ≤ k` has Weisfeiler–Leman dimension at least `k + 1`.
-/

open Function

namespace WL

/-! ### The game -/

/-- A position of the `k`-pebble game: each of the `k` pebble pairs is either off the board or
on a pair of vertices. -/
abbrev Position (k : ℕ) (V W : Type*) := Fin k → Option (V × W)

/-- The pebbled vertices induce a partial isomorphism. -/
def IsPartialIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ}
    (p : Position k V W) : Prop :=
  ∀ i j x y, p i = some x → p j = some y →
    ((x.1 = y.1 ↔ x.2 = y.2) ∧ (G.Adj x.1 y.1 ↔ H.Adj x.2 y.2))

/-- Duplicator has a winning strategy in the bijective `k`-pebble game on `G` and `H`. -/
def DuplicatorWins (k : ℕ) {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set (Position k V W), (fun _ => none) ∈ S ∧ (∀ p ∈ S, IsPartialIso G H p) ∧
    ∀ p ∈ S, ∀ i : Fin k, ∃ f : V ≃ W, ∀ x, Function.update p i (some (x, f x)) ∈ S

/-! ### Winning strategies and `k`-WL -/

section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}

namespace PebbleGame


/-- Some pebble carries no entry of a `k`-tuple. -/
theorem exists_forall_ne (σ : Fin k → Fin (k + 1)) : ∃ m, ∀ j, σ j ≠ m := by
  by_contra h
  push Not at h
  have := Fintype.card_le_of_surjective σ fun m => (h m).imp fun _ hj => hj
  simp at this

omit [DecidableEq V] [DecidableEq W] in
/-- Reindexing a multiset over `univ` along a bijection. -/
theorem map_univ_equiv {β : Type*} (f : V ≃ W) (g : W → β) :
    (Finset.univ : Finset V).val.map (fun v => g (f v)) = (Finset.univ : Finset W).val.map g := by
  have h : (Finset.univ : Finset V).val.map f = (Finset.univ : Finset W).val := by
    have := congrArg Finset.val (Finset.map_univ_equiv f)
    rwa [Finset.map_val, Equiv.coe_toEmbedding] at this
  rw [← h, Multiset.map_map]
  rfl

/-- The tuples agreeing with `x` on all coordinates `≥ t`. -/
def agreeAbove {X : Type*} [Fintype X] [DecidableEq X] (t : ℕ) (x : Fin k → X) :
    Finset (Fin k → X) :=
  Finset.univ.filter fun z => ∀ j : Fin k, t ≤ j.val → z j = x j

theorem agreeAbove_zero (x : Fin k → V) : agreeAbove 0 x = {x} := by
  ext z
  simp only [agreeAbove, Finset.mem_filter, Finset.mem_univ, true_and, zero_le, forall_const,
    Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h => by simp [h]⟩

theorem agreeAbove_of_le {t : ℕ} (ht : k ≤ t) (x : Fin k → V) : agreeAbove t x = Finset.univ := by
  ext z
  simp only [agreeAbove, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro j hj
  exact absurd j.2 (by omega)

theorem agreeAbove_succ {t : ℕ} (ht : t < k) (x : Fin k → V) :
    agreeAbove (t + 1) x = Finset.univ.biUnion fun v => agreeAbove t (update x ⟨t, ht⟩ v) := by
  ext z
  simp only [agreeAbove, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro h
    refine ⟨z ⟨t, ht⟩, fun j hj => ?_⟩
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt; simp
    · rw [update_of_ne hjt]
      exact h j (by rw [Fin.ext_iff] at hjt; simp at hjt; omega)
  · rintro ⟨v, h⟩ j hj
    have hjt : j ≠ ⟨t, ht⟩ := by rw [Ne, Fin.ext_iff]; simp; omega
    rw [h j (by omega), update_of_ne hjt]

theorem pairwiseDisjoint_agreeAbove {t : ℕ} (ht : t < k) (x : Fin k → V) :
    ((Finset.univ : Finset V) : Set V).PairwiseDisjoint fun v => agreeAbove t (update x ⟨t, ht⟩ v) := by
  intro v _ v' _ hvv'
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz hz'
  simp only [agreeAbove, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  have h1 := hz ⟨t, ht⟩ le_rfl
  have h2 := hz' ⟨t, ht⟩ le_rfl
  simp only [update_self] at h1 h2
  exact hvv' (h1.symm.trans h2)

/-- The multiset of colours of a set of tuples. -/
def ms {X : Type*} [Fintype X] [DecidableEq X] (Γ : SimpleGraph X) [DecidableRel Γ.Adj] (r : ℕ)
    (A : Finset (Fin k → X)) : Multiset (WL.Col k r) :=
  ∑ z ∈ A, {WL.col Γ k r z}

section Strategy

variable {S : Set (Position (k + 1) V W)} (hS : ∀ p ∈ S, IsPartialIso G H p)
  (hstep : ∀ p ∈ S, ∀ i, ∃ f : V ≃ W, ∀ x, update p i (some (x, f x)) ∈ S)
include hS hstep

/-- Tuples whose entries are pebbled in a position of a winning strategy have the same colour in
every round of `k`-WL. -/
theorem col_eq_of_pebbled (r : ℕ) : ∀ p ∈ S, ∀ (σ : Fin k → Fin (k + 1)) (x : Fin k → V)
    (y : Fin k → W), (∀ j, p (σ j) = some (x j, y j)) → WL.col G k r x = WL.col H k r y := by
  induction r with
  | zero =>
    intro p hp σ x y hxy
    show WL.atp G x = WL.atp H y
    rw [WL.atp_eq_iff]
    intro i j
    exact hS p hp (σ i) (σ j) _ _ (hxy i) (hxy j)
  | succ r ih =>
    intro p hp σ x y hxy
    obtain ⟨m, hm⟩ := exists_forall_ne σ
    obtain ⟨f, hf⟩ := hstep p hp m
    have hpt : ∀ v, (fun i => WL.col G k r (update x i v)) =
        fun i => WL.col H k r (update y i (f v)) := by
      intro v
      funext i
      refine ih _ (hf v) (update σ i m) _ _ fun j => ?_
      by_cases hji : j = i
      · subst hji
        simp
      · rw [update_of_ne hji, update_of_ne (hm j), update_of_ne hji, update_of_ne hji]
        exact hxy j
    rw [WL.col_succ, WL.col_succ, ih p hp σ x y hxy]
    congr 1
    rw [← map_univ_equiv f (fun w => fun i => WL.col H k r (update y i w))]
    exact congrArg (fun g => Multiset.map g Finset.univ.val) (funext hpt)

/-- If the entries of `x`, `y` with index `≥ t` sit on the pebbles with the same index, then the
tuples agreeing with `x` and with `y` above `t` have the same multisets of colours. -/
theorem ms_eq_of_pebbled (r t : ℕ) (ht : t ≤ k) : ∀ p ∈ S, ∀ (x : Fin k → V) (y : Fin k → W),
    (∀ j : Fin k, t ≤ j.val → p j.castSucc = some (x j, y j)) →
    ms G r (agreeAbove t x) = ms H r (agreeAbove t y) := by
  induction t with
  | zero =>
    intro p hp x y hxy
    rw [agreeAbove_zero, agreeAbove_zero, ms, ms, Finset.sum_singleton, Finset.sum_singleton,
      col_eq_of_pebbled hS hstep r p hp Fin.castSucc x y fun j => hxy j (Nat.zero_le _)]
  | succ t ih =>
    intro p hp x y hxy
    have htk : t < k := by omega
    obtain ⟨f, hf⟩ := hstep p hp (⟨t, htk⟩ : Fin k).castSucc
    have hv : ∀ v, ms G r (agreeAbove t (update x ⟨t, htk⟩ v)) =
        ms H r (agreeAbove t (update y ⟨t, htk⟩ (f v))) := by
      intro v
      refine ih (by omega) _ (hf v) _ _ fun j hj => ?_
      by_cases hjt : j = ⟨t, htk⟩
      · subst hjt; simp
      · have hne : j.castSucc ≠ (⟨t, htk⟩ : Fin k).castSucc :=
          fun h => hjt (Fin.castSucc_injective _ h)
        rw [update_of_ne hne, update_of_ne hjt, update_of_ne hjt]
        exact hxy j (by rw [Fin.ext_iff] at hjt; simp at hjt; omega)
    rw [agreeAbove_succ htk, agreeAbove_succ htk, ms, ms,
      Finset.sum_biUnion (pairwiseDisjoint_agreeAbove htk x),
      Finset.sum_biUnion (pairwiseDisjoint_agreeAbove htk y)]
    show ∑ v, ms G r (agreeAbove t (update x ⟨t, htk⟩ v)) =
      ∑ w, ms H r (agreeAbove t (update y ⟨t, htk⟩ w))
    simp only [hv]
    exact Equiv.sum_comp f fun w => ms H r (agreeAbove t (update y ⟨t, htk⟩ w))

end Strategy

theorem hist_eq_ms {X : Type*} [Fintype X] [DecidableEq X] (Γ : SimpleGraph X)
    [DecidableRel Γ.Adj] (r : ℕ) : WL.hist Γ k r = ms Γ r Finset.univ := by
  rw [WL.hist, ms, Finset.sum_eq_multiset_sum]
  conv_lhs => rw [← Multiset.sum_map_singleton (Finset.univ.val.map (WL.col Γ k r)),
    Multiset.map_map]
  rfl

/-- At dimension one the unused pebble matches the neighbourhoods of a pebbled
pair by a bijection preserving the preceding round of colour refinement. -/
theorem cr_of_two_pebbles (h : DuplicatorWins 2 G H) : Indist 1 G H := by
  obtain ⟨S, h0, hS, hstep⟩ := h
  have hc : ∀ r, ∀ p ∈ S, ∀ i x y, p i = some (x, y) →
      CR.colour G r x = CR.colour H r y := by
    intro r
    induction r with
    | zero => intros; rfl
    | succ r ih =>
      intro p hp i x y hxy
      obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by omega⟩
      obtain ⟨f, hf⟩ := hstep p hp j
      refine Prod.ext (ih p hp i x y hxy) (CR.map_neighbors G H x y f ?_ r ?_)
      · intro z
        exact (hS _ (hf z) i j (x, y) (z, f z) (by rwa [update_of_ne hij])
          (update_self ..)).2
      · exact fun z => ih _ (hf z) j z (f z) (update_self ..)
  obtain ⟨f, hf⟩ := hstep _ h0 0
  intro r
  rw [CR.hist, CR.hist, ← map_univ_equiv f (CR.colour H r)]
  exact Multiset.map_congr rfl fun z _ => hc r _ (hf z) 0 z (f z) (update_self ..)

end PebbleGame

open PebbleGame

/-- **Theorem 2.3, the direction used for the lower bound.** If Duplicator wins the bijective
`(k+1)`-pebble game on `G` and `H`, then `k`-WL does not distinguish `G` and `H`. -/
theorem indist_of_duplicatorWins (h : DuplicatorWins (k + 1) G H) : WL.Indist k G H := by
  by_cases hk0 : k = 0
  · subst k; trivial
  by_cases hk1 : k = 1
  · subst k; exact cr_of_two_pebbles h
  rw [indist_iff_hist (by omega : 2 ≤ k)]
  obtain ⟨S, h0, hS, hstep⟩ := h
  obtain ⟨f₀, -⟩ := hstep _ h0 0
  intro r
  rw [hist_eq_ms, hist_eq_ms]
  by_cases hx : Nonempty (Fin k → V)
  · obtain ⟨x⟩ := hx
    rw [← agreeAbove_of_le le_rfl x, ← agreeAbove_of_le le_rfl (fun j => f₀ (x j))]
    exact ms_eq_of_pebbled hS hstep r k le_rfl _ h0 x _ fun j hj => absurd j.2 (by omega)
  · have hy : ¬ Nonempty (Fin k → W) := fun ⟨y⟩ => hx ⟨fun j => f₀.symm (y j)⟩
    rw [not_nonempty_iff] at hx hy
    simp [ms]

end

/-- If `G` is not isomorphic to a graph that `j`-WL does not distinguish from it for any `j ≤ k`,
then the Weisfeiler–Leman dimension of `G` is at least `k + 1`. -/
theorem le_dim_of_indist {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}
    (hiso : IsEmpty (G ≃g H)) (hind : ∀ j ≤ k, WL.Indist j G H) : k + 1 ≤ WL.dim G := by
  unfold WL.dim
  refine le_csInf ⟨Fintype.card V + 2, by exact ⟨by omega, WL.identifies_card_add_two⟩⟩ fun j hj => ?_
  by_contra hlt
  obtain ⟨e⟩ := hj.2 W H (hind j (by omega))
  exact hiso.false e

end WL
