import WL.ColourRefinement

/-!
# The `k`-dimensional Weisfeiler–Leman algorithm

We formalise the `k`-WL algorithm of the preliminaries of the paper.

The colour of a `k`-tuple is an element of a type `Col k r` that does not depend on the graph, so
colours of tuples in different graphs can be compared directly:

* round `0`: the atomic type of the tuple (`atp`), i.e. which entries are equal and which are
  adjacent;
* round `r + 1`: the pair consisting of the old colour and the multiset
  `{{ (χ_r(v̄[w/1]), …, χ_r(v̄[w/k])) | w ∈ V }}`.

For `k ≥ 2` we compare the histograms of these tuples. At `k = 1`, `Indist` compares the
histograms of ordinary vertex colour refinement (`CR.hist`).

Two graphs are *`k`-WL indistinguishable* (`WL.Indist`) if their colour histograms agree in every
round. This is equivalent to the paper's formulation with stable colourings, because the colour of
a tuple in round `r + 1` determines its colour in round `r`. A graph `G` is *identified* by `k`-WL
(`WL.Identifies`) if every `k`-WL indistinguishable graph is isomorphic to `G`, and the
*Weisfeiler–Leman dimension* (`WL.dim`) is the least such `k`.
-/

open Function

namespace WL

/-- The atomic type of a `k`-tuple: for every pair of positions, whether the entries are equal and
whether they are adjacent. -/
abbrev AtomicType (k : ℕ) := Fin k → Fin k → Bool × Bool

/-- The atomic type (isomorphism type of the ordered induced subgraph) of a tuple. -/
def atp {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (x : Fin k → V) : AtomicType k :=
  fun i j => (decide (x i = x j), decide (G.Adj (x i) (x j)))

theorem atp_eq_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [DecidableEq V]
    [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ} {x : Fin k → V}
    {y : Fin k → W} :
    atp G x = atp H y ↔
      ∀ i j, (x i = x j ↔ y i = y j) ∧ (G.Adj (x i) (x j) ↔ H.Adj (y i) (y j)) := by
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [atp, Prod.mk.injEq] at this
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  · intro h
    funext i j
    simp only [atp, Prod.mk.injEq, decide_eq_decide]
    exact h i j

/-- The colours used in round `r` of `k`-WL. -/
def Col (k : ℕ) : ℕ → Type
  | 0 => AtomicType k
  | r + 1 => Col k r × Multiset (Fin k → Col k r)

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The colour of a `k`-tuple after `r` rounds of `k`-WL. -/
def col (k : ℕ) : (r : ℕ) → (Fin k → V) → Col k r
  | 0, x => atp G x
  | r + 1, x =>
    ((col k r x, Finset.univ.val.map fun w => fun i => col k r (update x i w)) :
      Col k r × Multiset (Fin k → Col k r))

/-- The multiset of colours that appear in round `r` (the colour histogram). -/
def hist (k r : ℕ) : Multiset (Col k r) :=
  Finset.univ.val.map (col G k r)

end Defs

/-- `k`-WL does not distinguish `G` and `H`. -/
def Indist {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (k : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  match k with
  | 0 => True
  | 1 => ∀ r, CR.hist G r = CR.hist H r
  | j + 2 => ∀ r, hist G (j + 2) r = hist H (j + 2) r

theorem indist_iff_hist {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (hk : 2 ≤ k) : Indist k G H ↔ ∀ r, hist G k r = hist H k r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  rfl

theorem Indist.symm {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (h : Indist k G H) : Indist k H G := by
  match k with
  | 0 => trivial
  | 1 => exact fun r => (h r).symm
  | j + 2 => exact fun r => (h r).symm

/-- `k`-WL *identifies* `G`: every graph that `k`-WL does not distinguish from `G` is isomorphic
to `G`. -/
def Identifies {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Indist k G H → Nonempty (G ≃g H)

/-- The Weisfeiler–Leman dimension of `G`: the least `k` such that `k`-WL identifies `G`. -/
noncomputable def dim {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  sInf {k | 1 ≤ k ∧ Identifies k G}

/-- Zero is a dummy index at which no graphs are distinguished. -/
theorem Identifies.pos {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : Identifies k G) : 1 ≤ k := by
  by_contra! h0
  obtain rfl : k = 0 := by omega
  obtain ⟨e⟩ := h (Fin (Fintype.card V + 1)) ⊥ trivial
  have he := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at he
  omega

theorem dim_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (h : Identifies k G) : dim G ≤ k :=
  Nat.sInf_le (show k ∈ {j | 1 ≤ j ∧ Identifies j G} from ⟨h.pos, h⟩)

section Basic

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ}

theorem col_succ (r : ℕ) (x : Fin k → V) :
    col G k (r + 1) x =
      ((col G k r x, Finset.univ.val.map fun w => fun i => col G k r (update x i w)) :
        Col k r × Multiset (Fin k → Col k r)) := rfl

/-- The colour in round `r + 1` determines the colour in round `r`. -/
theorem col_of_col_succ {r : ℕ} {x : Fin k → V} {y : Fin k → W}
    (h : col G k (r + 1) x = col H k (r + 1) y) : col G k r x = col H k r y :=
  congrArg Prod.fst h

theorem col_of_col_le {r r' : ℕ} (hr : r ≤ r') {x : Fin k → V} {y : Fin k → W}
    (h : col G k r' x = col H k r' y) : col G k r x = col H k r y := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (col_of_col_succ h)

/-- The colour of a tuple determines its atomic type. -/
theorem atp_of_col {r : ℕ} {x : Fin k → V} {y : Fin k → W} (h : col G k r x = col H k r y) :
    atp G x = atp H y :=
  col_of_col_le (Nat.zero_le r) h

/-- The multisets in the refinement step agree. -/
theorem multiset_of_col_succ {r : ℕ} {x : Fin k → V} {y : Fin k → W}
    (h : col G k (r + 1) x = col H k (r + 1) y) :
    (Finset.univ.val.map fun w => fun i => col G k r (update x i w)) =
      (Finset.univ.val.map fun w => fun i => col H k r (update y i w)) :=
  congrArg Prod.snd h

/-- Replacing an entry: if two tuples have the same colour in round `r + 1`, then for every way
of replacing the `i`-th entry of the first tuple there is a replacement of the `i`-th entry of the
second tuple with the same colour in round `r`. -/
theorem exists_col_update {r : ℕ} {x : Fin k → V} {y : Fin k → W}
    (h : col G k (r + 1) x = col H k (r + 1) y) (i : Fin k) (u : V) :
    ∃ u' : W, col G k r (update x i u) = col H k r (update y i u') := by
  have hm := multiset_of_col_succ h
  have : (fun i => col G k r (update x i u)) ∈
      (Finset.univ.val.map fun w => fun i => col H k r (update y i w)) := by
    rw [← hm]
    exact Multiset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩
  obtain ⟨u', -, hu'⟩ := Multiset.mem_map.1 this
  exact ⟨u', (congrFun hu' i).symm⟩

/-- Copying an entry into another position preserves equality of colours (losing one round). -/
theorem col_copy {r : ℕ} {x : Fin k → V} {y : Fin k → W}
    (h : col G k (r + 1) x = col H k (r + 1) y) (i j : Fin k) :
    col G k r (update x j (x i)) = col H k r (update y j (y i)) := by
  by_cases hij : i = j
  · subst hij
    simpa using col_of_col_succ h
  obtain ⟨u', hu'⟩ := exists_col_update h j (x i)
  have ha := (atp_eq_iff.1 (atp_of_col hu') i j).1
  simp only [update_self, ne_eq, hij, not_false_eq_true, update_of_ne, true_iff] at ha
  rw [hu', ← ha]

theorem copy_list_aux {X : Type*} [DecidableEq X] {p a : Fin k} {L : List (Fin k)}
    (z : Fin k → X) :
    (fun i => if i ∈ L then update z a (z p) p else update z a (z p) i) =
      (fun i => if i ∈ a :: L then z p else z i) := by
  funext i
  have hpz : update z a (z p) p = z p := by
    by_cases hpa : p = a
    · subst hpa; simp
    · simp [hpa]
  by_cases hiL : i ∈ L
  · simp [hiL, hpz]
  · by_cases hia : i = a
    · subst hia; simp [hiL]
    · simp [hiL, hia]

/-- Copying the `p`-th entry into all positions of a list. -/
theorem col_copy_list (p : Fin k) (L : List (Fin k)) :
    ∀ (r : ℕ) (x : Fin k → V) (y : Fin k → W),
      col G k (r + L.length) x = col H k (r + L.length) y →
      col G k r (fun i => if i ∈ L then x p else x i) =
        col H k r (fun i => if i ∈ L then y p else y i) := by
  induction L with
  | nil =>
    intro r x y h
    simpa using h
  | cons a L ih =>
    intro r x y h
    rw [List.length_cons, ← Nat.add_assoc] at h
    have hc := ih r _ _ (col_copy h p a)
    rwa [copy_list_aux x, copy_list_aux y] at hc

/-- Updating the right part of an appended tuple. -/
theorem append_update_natAdd {t : ℕ} {α : Type*} (s : Fin t → α) (x : Fin k → α) (j : Fin k)
    (w : α) : update (Fin.append s x) (Fin.natAdd t j) w = Fin.append s (update x j w) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have : Fin.castAdd k i ≠ Fin.natAdd t j := by
      simp [Fin.ext_iff]; omega
    rw [update_of_ne this, Fin.append_left, Fin.append_left]
  · by_cases hij : i = j
    · subst hij; rw [update_self, Fin.append_right, update_self]
    · have : Fin.natAdd t i ≠ Fin.natAdd t j := by
        intro h; exact hij ((Fin.natAdd_inj t).1 h)
      rw [update_of_ne this, Fin.append_right, Fin.append_right, update_of_ne hij]

theorem append_const_aux {t : ℕ} {X : Type*} (j : Fin k) (s : Fin t → X) (z : Fin k → X) :
    (fun i => if i ∈ List.ofFn (fun j : Fin k => Fin.natAdd t j) then
        Fin.append s z (Fin.natAdd t j) else Fin.append s z i) =
      Fin.append s fun _ => z j := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have : Fin.castAdd k i ∉ List.ofFn (fun j : Fin k => Fin.natAdd t j) := by
      simp only [List.mem_ofFn, not_exists]
      intro y hy
      simp [Fin.ext_iff] at hy; omega
    simp [this]
  · have : Fin.natAdd t i ∈ List.ofFn (fun j : Fin k => Fin.natAdd t j) := by
      simp only [List.mem_ofFn]
      exact ⟨i, rfl⟩
    simp [this]

/-- If two tuples `s ++ x` and `s' ++ x'` have the same colour in round `r + k`, then the tuples
`s ++ (x_j, …, x_j)` and `s' ++ (x'_j, …, x'_j)` have the same colour in round `r`. -/
theorem col_append_const {t r : ℕ} {s : Fin t → V} {s' : Fin t → W} {x : Fin k → V}
    {x' : Fin k → W} (h : col G (t + k) (r + k) (Fin.append s x) =
      col H (t + k) (r + k) (Fin.append s' x')) (j : Fin k) :
    col G (t + k) r (Fin.append s fun _ => x j) =
      col H (t + k) r (Fin.append s' fun _ => x' j) := by
  have hc := col_copy_list (Fin.natAdd t j) (List.ofFn fun j : Fin k => Fin.natAdd t j) r
    (Fin.append s x) (Fin.append s' x') (by rwa [List.length_ofFn])
  rwa [append_const_aux, append_const_aux] at hc

/-- Indistinguishable graphs have the same number of vertices. -/
theorem card_eq_of_indist (hk : 0 < k) (h : Indist k G H) : Fintype.card V = Fintype.card W := by
  by_cases hk1 : k = 1
  · subst k
    simpa [CR.hist] using congrArg Multiset.card (h 0)
  have h0 := congrArg Multiset.card ((indist_iff_hist (by omega : 2 ≤ k)).mp h 0)
  simp only [hist, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at h0
  exact Nat.pow_left_injective hk.ne' h0

end Basic

/-! ### Stable colourings relative to individualised vertices -/

section Stable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A colouring `χ` of `k`-tuples is *stable for `G` relative to the individualised tuple `s`* if
it refines the atomic types of the tuples `s ++ x̄` and is stable under the `k`-WL refinement step.
The stable colouring computed by `k`-WL on `(G, s)` is the coarsest such colouring, so a statement
about *all* such colourings is a statement about `k`-WL on the individualised graph `(G, s)`. -/
structure IsStableRel {t k : ℕ} (s : Fin t → V) {C : Type*} (χ : (Fin k → V) → C) : Prop where
  atp_eq : ∀ x y, χ x = χ y → atp G (Fin.append s x) = atp G (Fin.append s y)
  refine : ∀ x y, χ x = χ y →
    (Finset.univ.val.map fun w => fun i => χ (update x i w)) =
      (Finset.univ.val.map fun w => fun i => χ (update y i w))

/-- Individualising the entries of `s` and running `k`-WL *discretises* `G`: in every stable
colouring of `(G, s)`, distinct vertices `v` get distinct colours `χ(v, …, v)`. -/
def IRDiscrete {t : ℕ} (s : Fin t → V) (k : ℕ) : Prop :=
  ∀ (C : Type) (χ : (Fin k → V) → C), IsStableRel G s χ → Injective fun v : V => χ fun _ => v

/-- The `k`-WL colourings stabilise. -/
theorem exists_stable_round (k : ℕ) :
    ∃ R, ∀ x y : Fin k → V, col G k (R + 1) x = col G k (R + 1) y ↔ col G k R x = col G k R y := by
  have : Finite (Setoid (Fin k → V)) :=
    Finite.of_injective (fun s : Setoid (Fin k → V) => s.r) fun a b h => Setoid.ext fun x y => by
      simp only at h; rw [h]
  let P : ℕ → Setoid (Fin k → V) := fun r => Setoid.ker (col G k r)
  have hP : Antitone P := by
    refine antitone_nat_of_succ_le fun r x y hxy => ?_
    exact col_of_col_succ (G := G) (H := G) hxy
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hP
  refine ⟨n, fun x y => ?_⟩
  have := hn (n + 1) (Nat.le_succ n)
  have hxy := Setoid.ext_iff.1 this x y
  simp only [P, Setoid.ker_def] at hxy
  exact hxy.symm

end Stable

end WL
