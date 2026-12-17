/-
# Symmetric dimension expanders (Lemma 8.8)

For every `r ≥ 2` there are symmetric matrices `L₁,…,L₁₆ ∈ 𝔽₂^{r×r}` with the expansion property
(8.1). The proof is the counting argument of the paper, carried out with cardinalities instead of
probabilities:

* symmetric matrices are parametrised by functions `Sym2 (Fin r) → 𝔽₂` (`symOf`);
* `card_orth_mul_le`, `card_image_sym2_ge`: for sets `J`, `Kx` of indices of a basis `b`, at most
  a `2^{-|T|}` fraction of symmetric `L` satisfy `b_jᵀ L b_k = 0` for all `j ∈ J`, `k ∈ Kx`, where
  `T` is the set of unordered pairs `{j, k}` and `|J||Kx| ≤ 2|T|` (each independent entry of
  `bᵀLb` is prescribed at most twice);
* `exists_adapted_basis`: there is a basis with at least `dim Y` vectors in `Y = S^⊥` and at least
  `dim P` vectors in `P` (extend a basis of `P ∩ Y` to `P` and to `Y`);
* a union bound over the at most `2^{r b}` pairs `P ≤ S`, parametrised by a basis of `P` and
  `b - t` further vectors, with `b = ⌊(3t-1)/2⌋` (`card_badSet_mul_le`). For each `t` this bounds
  the fraction of bad tuples by `2^{-t}` (the paper has `2^{-tr/2}`), and `∑_{t ≥ 1} 2^{-t} < 1`
  (`geom_sum_two`).
-/
import SRGLogLowerBound.Witness

open Matrix Module Set

namespace WLLower

variable {r : ℕ}

/-! ### Symmetric matrices from functions on `Sym2` -/

/-- The symmetric matrix with entries `g {i,j}`. -/
def symOf (g : Sym2 (Fin r) → K) : Mat r := Matrix.of fun i j => g s(i, j)

theorem symOf_transpose (g : Sym2 (Fin r) → K) : (symOf g)ᵀ = symOf g := by
  ext i j; simp [symOf, Sym2.eq_swap]

theorem symOf_injective : Function.Injective (symOf (r := r)) := by
  intro g g' h
  funext z
  induction z using Sym2.ind with
  | h i j => exact congrFun (congrFun h i) j

/-- The bilinear form `(x, y) ↦ xᵀ L y`. -/
def bform (L : Mat r) : Vec r →ₗ[K] Vec r →ₗ[K] K := (dotL r).compl₂ L.mulVecLin

theorem bform_apply (L : Mat r) (x y : Vec r) : bform L x y = x ⬝ᵥ (L *ᵥ y) := rfl

theorem eq_of_bform_basis {L L' : Mat r} (b : Basis (Fin r) K (Vec r))
    (h : ∀ j k, b j ⬝ᵥ (L *ᵥ b k) = b j ⬝ᵥ (L' *ᵥ b k)) : L = L' := by
  have hB : bform L = bform L' := LinearMap.ext_basis b b h
  ext i j
  have := LinearMap.congr_fun₂ hB (Pi.single i 1) (Pi.single j 1)
  simpa [bform_apply, single_dot, mulVec, dotProduct, Pi.single_apply] using this

/-! ### Counting symmetric matrices with prescribed zero entries -/

open Classical in
/-- **One matrix.** If `L` is symmetric and `b j ⬝ L b k = 0` for `j ∈ J`, `k ∈ Kx`, then at most
`2^{N - |T|}` such `L` exist, where `N = |Sym2 (Fin r)|` is the number of independent entries and
`T` is the set of unordered pairs from `J × Kx`. -/
theorem card_orth_mul_le (b : Basis (Fin r) K (Vec r)) (J Kx : Finset (Fin r)) :
    Fintype.card {g : Sym2 (Fin r) → K // ∀ j ∈ J, ∀ k ∈ Kx, b j ⬝ᵥ (symOf g *ᵥ b k) = 0} *
        2 ^ ((J ×ˢ Kx).image fun p => s(p.1, p.2)).card ≤
      2 ^ Fintype.card (Sym2 (Fin r)) := by
  set T := (J ×ˢ Kx).image fun p => s(p.1, p.2) with hT
  set A := {g : Sym2 (Fin r) → K // ∀ j ∈ J, ∀ k ∈ Kx, b j ⬝ᵥ (symOf g *ᵥ b k) = 0}
  let ent : (Sym2 (Fin r) → K) → Sym2 (Fin r) → K := fun g =>
    Sym2.lift ⟨fun j k => b j ⬝ᵥ (symOf g *ᵥ b k), fun j k => dot_mulVec_symm (symOf_transpose g) _ _⟩
  have hent : ∀ g j k, ent g s(j, k) = b j ⬝ᵥ (symOf g *ᵥ b k) := fun g j k => rfl
  let Ψ : A × (T → K) → (Sym2 (Fin r) → K) := fun p z =>
    ent p.1.1 z + if hz : z ∈ T then p.2 ⟨z, hz⟩ else 0
  have hΨ : Function.Injective Ψ := by
    rintro ⟨⟨g, hg⟩, h⟩ ⟨⟨g', hg'⟩, h'⟩ hΨ
    have hz : ∀ z ∈ T, ent g z = 0 ∧ ent g' z = 0 := by
      intro z hz
      obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
      exact ⟨hg j hj k hk, hg' j hj k hk⟩
    have hhh : h = h' := by
      funext ⟨z, hzT⟩
      have := congrFun hΨ z
      simp only [Ψ, dite_eq_left hzT, (hz z hzT).1, (hz z hzT).2, zero_add] at this
      exact this
    subst hhh
    have hent' : ∀ z, ent g z = ent g' z := by
      intro z
      have := congrFun hΨ z
      simpa [Ψ] using this
    have hgg' : g = g' := by
      apply symOf_injective
      apply eq_of_bform_basis b
      intro j k
      rw [← hent, ← hent, hent']
    subst hgg'
    rfl
  have := Fintype.card_le_of_injective Ψ hΨ
  simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe] using this

/-- The image of `J × Kx` in `Sym2` has at least `|J||Kx|/2` elements. -/
theorem card_image_sym2_ge (J Kx : Finset (Fin r)) :
    J.card * Kx.card ≤ 2 * ((J ×ˢ Kx).image fun p => s(p.1, p.2)).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image _ 2 fun z hz => ?_
  obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.mp hz
  calc ((J ×ˢ Kx).filter fun p => s(p.1, p.2) = s(j, k)).card
      ≤ ({(j, k), (k, j)} : Finset (Fin r × Fin r)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Sym2.eq_iff] at hp
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Prod.ext_iff, h1, h2]
        · simp [Prod.ext_iff, h1, h2]
    _ ≤ 2 := Finset.card_le_two

/-! ### Adapted bases -/

open Classical in
/-- There is a basis of `𝔽₂ʳ` with at least `dim Y` vectors in `Y` and at least `dim P` vectors
in `P`. -/
theorem exists_adapted_basis (P Y : Submodule K (Vec r)) :
    ∃ b : Basis (Fin r) K (Vec r),
      finrank K Y ≤ (Finset.univ.filter fun i => b i ∈ Y).card ∧
      finrank K P ≤ (Finset.univ.filter fun i => b i ∈ P).card := by
  classical
  set I := P ⊓ Y
  obtain ⟨sI, hsII, -, hIspan, hsI⟩ :=
    exists_linearIndepOn_id_extension (linearIndepOn_empty K id) (empty_subset (I : Set (Vec r)))
  have hsIP : sI ⊆ P := fun x hx => (hsII hx).1
  have hsIY : sI ⊆ Y := fun x hx => (hsII hx).2
  obtain ⟨sP, hsPP, hIsP, hPspan, hsP⟩ := exists_linearIndepOn_id_extension hsI hsIP
  obtain ⟨sY, hsYY, hIsY, hYspan, hsY⟩ := exists_linearIndepOn_id_extension hsI hsIY
  -- `sP ∪ (sY \ sI)` is linearly independent
  have hdisjI : Disjoint (Submodule.span K sI) (Submodule.span K (sY \ sI)) := by
    have h := (linearIndepOn_union_iff (v := id) (R := K) disjoint_sdiff_right).mp
      (by rwa [union_sdiff_cancel hIsY])
    simpa using h.2.2
  have hdisj : Disjoint (Submodule.span K sP) (Submodule.span K (sY \ sI)) := by
    rw [Submodule.disjoint_def]
    intro x hxP hxY
    have hxP' : x ∈ P := (Submodule.span_le.mpr hsPP) hxP
    have hxY' : x ∈ Y := (Submodule.span_le.mpr (Set.sdiff_subset.trans hsYY)) hxY
    have hxI : x ∈ Submodule.span K sI := hIspan ⟨hxP', hxY'⟩
    exact (Submodule.disjoint_def.mp hdisjI) x hxI hxY
  set U := sP ∪ (sY \ sI) with hU
  have hUli : LinearIndepOn K id U := hsP.id_union (hsY.mono sdiff_subset) hdisj
  have hsPU : sP ⊆ U := subset_union_left
  have hsYU : sY ⊆ U := by
    intro x hx
    by_cases hxI : x ∈ sI
    · exact Or.inl (hIsP hxI)
    · exact Or.inr ⟨hx, hxI⟩
  -- extend to a basis of `V` and reindex by `Fin r`
  set E := hUli.extend (subset_univ U)
  let b₀ : Basis E K (Vec r) := Basis.extend hUli
  have hUE : U ⊆ E := Basis.subset_extend hUli
  have hcard : Fintype.card E = r := by
    rw [← finrank_eq_card_basis b₀, Module.finrank_fin_fun]
  let e : E ≃ Fin r := Fintype.equivFinOfCardEq hcard
  let b := b₀.reindex e
  have hb : ∀ x : E, b (e x) = x := by
    intro x
    simp only [b, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Basis.extend_apply_self hUli x
  -- a spanning argument gives the cardinality bounds
  have key : ∀ (Q : Submodule K (Vec r)) (s : Set (Vec r)), s ⊆ U → s ⊆ Q →
      (Q : Set (Vec r)) ⊆ Submodule.span K s →
      finrank K Q ≤ (Finset.univ.filter fun i => b i ∈ Q).card := by
    intro Q s hsU hsQ hQs
    set JQ := Finset.univ.filter fun i => b i ∈ Q
    have hle : Q ≤ Submodule.span K (Set.range fun i : JQ => b i) := by
      intro y hy
      refine Submodule.span_mono ?_ (hQs hy)
      intro x hx
      have hxE : x ∈ E := hUE (hsU hx)
      refine ⟨⟨e ⟨x, hxE⟩, ?_⟩, ?_⟩
      · simp only [JQ, Finset.mem_filter, Finset.mem_univ, true_and, hb]
        exact hsQ hx
      · simp [hb]
    refine (Submodule.finrank_mono hle).trans ?_
    refine (finrank_span_range_le _).trans ?_
    simp
  exact ⟨b, key Y sY hsYU hsYY hYspan, key P sP hsPU hsPP hPspan⟩

/-! ### The union bound -/

/-- `b_t = ⌊(3t-1)/2⌋`, the largest dimension `< 3t/2`. -/
def bt (t : ℕ) : ℕ := (3 * t - 1) / 2

open Classical in
/-- Tuples of sixteen symmetric matrices that map `span v` into `span (v, w)`; empty unless `v` is
linearly independent. -/
noncomputable def badSet (t : ℕ) (v : Fin t → Vec r) (w : Fin (bt t - t) → Vec r) :
    Finset (Fin 16 → Sym2 (Fin r) → K) :=
  if LinearIndependent K v then
    Finset.univ.filter fun f => ∀ i, ∀ p ∈ Submodule.span K (range v),
      symOf (f i) *ᵥ p ∈ Submodule.span K (range (Sum.elim v w))
  else ∅

/-- Failure of expansion puts a tuple into some `badSet`. -/
theorem mem_badSet_of_not_expanding (f : Fin 16 → Sym2 (Fin r) → K)
    (h : ¬ Expanding (fun i => symOf (f i))) :
    ∃ t ∈ Finset.Icc 1 (r / 2), ∃ v : Fin t → Vec r, ∃ w : Fin (bt t - t) → Vec r,
      f ∈ badSet t v w := by
  classical
  simp only [Expanding, not_forall, not_le] at h
  obtain ⟨P, hpos, hsmall, hlt⟩ := h
  set t := finrank K P with ht
  set S := P ⊔ ⨆ i, P.map (symOf (f i)).mulVecLin with hS
  refine ⟨t, Finset.mem_Icc.mpr ⟨hpos, by omega⟩, ?_⟩
  -- a basis of `P`
  let bP := Module.finBasisOfFinrankEq K P ht.symm
  let v : Fin t → Vec r := fun j => bP j
  have hv : LinearIndependent K v := bP.linearIndependent.map' P.subtype P.ker_subtype
  have hvspan : Submodule.span K (range v) = P := by
    have : range v = P.subtype '' range bP := by
      ext x; simp [v]
    rw [this, Submodule.span_image, bP.span_eq, Submodule.map_subtype_top]
  -- a complement `C` of `P` in `S`
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  set C := Q ⊓ S with hC
  have hPS : P ≤ S := le_sup_left
  have hSPC : S = P ⊔ C := by
    rw [hC, ← sup_inf_assoc_of_le Q hPS, hQ.sup_eq_top, top_inf_eq]
  have hPC : P ⊓ C = ⊥ := by
    rw [eq_bot_iff, hC]
    exact (inf_le_inf_left P inf_le_left).trans hQ.inf_eq_bot.le
  have hdimC : finrank K C ≤ bt t - t := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P C
    rw [← hSPC, hPC, finrank_bot] at h1
    simp only [bt]
    omega
  -- pad a basis of `C`
  let bC := Module.finBasis K C
  let w : Fin (bt t - t) → Vec r := fun j =>
    if hj : (j : ℕ) < finrank K C then bC ⟨j, hj⟩ else 0
  refine ⟨v, w, ?_⟩
  have hSle : S ≤ Submodule.span K (range (Sum.elim v w)) := by
    rw [hSPC]
    apply sup_le
    · rw [← hvspan]
      exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩)
    · intro x hx
      have hx' : (⟨x, hx⟩ : C) ∈ Submodule.span K (range bC) := by
        rw [bC.span_eq]; trivial
      have : x ∈ (Submodule.span K (range bC)).map C.subtype := ⟨_, hx', rfl⟩
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨Sum.inr ⟨j, by have := j.2; omega⟩, ?_⟩
      simp [w, j.2]
  simp only [badSet, ite_eq_left hv, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i p hp
  rw [hvspan] at hp
  apply hSle
  exact (le_iSup (fun i => P.map (symOf (f i)).mulVecLin) i).trans le_sup_right ⟨p, hp, rfl⟩

/-- Arithmetic for the union bound. -/
theorem union_bound_arith {t m B : ℕ} (r : ℕ) (ht : 1 ≤ t) (htr : 2 * t ≤ r) (hB : 2 * B + 1 ≤ 3 * t)
    (hm : r ≤ m + B) : r * B + t ≤ 8 * (m * t) := by
  nlinarith [Nat.mul_le_mul_right t hm, Nat.mul_le_mul_right r hB, Nat.mul_le_mul_right t hB,
    Nat.mul_le_mul_right t htr]

/-- **One bad set.** `|badSet t v w| · 2^{r b_t + t} ≤ 2^{16 N}`. -/
theorem card_badSet_mul_le (t : ℕ) (ht : 1 ≤ t) (htr : 2 * t ≤ r) (v : Fin t → Vec r)
    (w : Fin (bt t - t) → Vec r) :
    (badSet t v w).card * 2 ^ (r * bt t + t) ≤ 2 ^ (16 * Fintype.card (Sym2 (Fin r))) := by
  classical
  unfold badSet
  split_ifs with hv
  swap
  · simp
  set P := Submodule.span K (range v)
  set S₀ := Submodule.span K (range (Sum.elim v w))
  set Y := perp S₀
  have hPdim : finrank K P = t := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hS₀dim : finrank K S₀ ≤ bt t := by
    have : finrank K S₀ ≤ Fintype.card (Fin t ⊕ Fin (bt t - t)) :=
      finrank_span_range_le (Sum.elim v w)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    have hbt : t ≤ bt t := by simp only [bt]; omega
    omega
  have hYdim : r ≤ finrank K Y + bt t := by
    have : finrank K S₀ + finrank K Y = r := finrank_add_finrank_perp S₀
    omega
  obtain ⟨b, hJ, hKx⟩ := exists_adapted_basis P Y
  set J := Finset.univ.filter fun i => b i ∈ Y
  set Kx := Finset.univ.filter fun i => b i ∈ P
  set T := (J ×ˢ Kx).image fun p => s(p.1, p.2)
  set A : Finset (Sym2 (Fin r) → K) :=
    Finset.univ.filter fun g => ∀ j ∈ J, ∀ k ∈ Kx, b j ⬝ᵥ (symOf g *ᵥ b k) = 0 with hA
  -- the bad set is contained in `A¹⁶`
  have hsub : (Finset.univ.filter fun f : Fin 16 → Sym2 (Fin r) → K => ∀ i, ∀ p ∈ P,
      symOf (f i) *ᵥ p ∈ S₀) ⊆ Fintype.piFinset fun _ => A := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Fintype.mem_piFinset]
    intro i
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj k hk
    simp only [J, Kx, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    exact hj _ (hf i _ hk)
  have hAcard : A.card * 2 ^ T.card ≤ 2 ^ Fintype.card (Sym2 (Fin r)) := by
    have h := card_orth_mul_le b J Kx
    have : A.card = Fintype.card {g : Sym2 (Fin r) → K //
        ∀ j ∈ J, ∀ k ∈ Kx, b j ⬝ᵥ (symOf g *ᵥ b k) = 0} := by
      rw [Fintype.card_subtype]
    rw [this]
    exact h
  have hT' : r * bt t + t ≤ 16 * T.card := by
    have h1 := card_image_sym2_ge J Kx
    have h2 : finrank K Y * t ≤ J.card * Kx.card := by
      rw [← hPdim]; exact Nat.mul_le_mul hJ hKx
    have h3 := union_bound_arith (m := finrank K Y) (B := bt t) r ht htr
      (by simp only [bt]; omega) hYdim
    calc r * bt t + t ≤ 8 * (finrank K Y * t) := h3
      _ ≤ 8 * (J.card * Kx.card) := Nat.mul_le_mul_left 8 h2
      _ ≤ 8 * (2 * T.card) := Nat.mul_le_mul_left 8 h1
      _ = 16 * T.card := by ring
  calc _ ≤ (Fintype.piFinset fun _ : Fin 16 => A).card * 2 ^ (r * bt t + t) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ A.card ^ 16 * 2 ^ (16 * T.card) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hT')
    _ = (A.card * 2 ^ T.card) ^ 16 := by rw [mul_pow, ← pow_mul, mul_comm T.card]
    _ ≤ (2 ^ Fintype.card (Sym2 (Fin r))) ^ 16 := Nat.pow_le_pow_left hAcard 16
    _ = 2 ^ (16 * Fintype.card (Sym2 (Fin r))) := by rw [← pow_mul, mul_comm]

/-- Geometric sum: `∑_{t=1}^{T} 2^{E-t} + 2^{E-T} = 2^E` for `T ≤ E`. -/
theorem geom_sum_two (E : ℕ) : ∀ T, T ≤ E →
    ∑ t ∈ Finset.Icc 1 T, 2 ^ (E - t) + 2 ^ (E - T) = 2 ^ E
  | 0, _ => by simp
  | T + 1, h => by
    rw [Finset.sum_Icc_succ_top (by omega), add_assoc, ← geom_sum_two E T (by omega)]
    congr 1
    have : E - T = (E - (T + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring

/-- **Lemma 8.8.** Symmetric dimension expanders exist. -/
theorem exists_expanding (_hr : 2 ≤ r) :
    ∃ L : Fin 16 → Mat r, (∀ i, (L i)ᵀ = L i) ∧ Expanding L := by
  classical
  set N := Fintype.card (Sym2 (Fin r))
  set E := 16 * N
  -- per-`t` counts
  set X : ℕ → ℕ := fun t => ∑ v : Fin t → Vec r, ∑ w : Fin (bt t - t) → Vec r,
    (badSet t v w).card with hX
  have hXt : ∀ t ∈ Finset.Icc 1 (r / 2), X t * 2 ^ t ≤ 2 ^ E := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    have htr : 2 * t ≤ r := by omega
    have hbt : t ≤ bt t := by simp only [bt]; omega
    have hsum : X t * 2 ^ (r * bt t + t) ≤ 2 ^ (r * bt t) * 2 ^ E := by
      calc X t * 2 ^ (r * bt t + t)
          = ∑ v : Fin t → Vec r, ∑ w : Fin (bt t - t) → Vec r,
              (badSet t v w).card * 2 ^ (r * bt t + t) := by
            simp only [hX, Finset.sum_mul]
        _ ≤ ∑ _v : Fin t → Vec r, ∑ _w : Fin (bt t - t) → Vec r, 2 ^ E :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
              card_badSet_mul_le t ht1 htr v w
        _ = 2 ^ (r * bt t) * 2 ^ E := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, smul_eq_mul]
            rw [← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
            congr 2
            rw [← mul_add, Nat.add_sub_cancel' hbt]
    rw [pow_add, ← mul_assoc, mul_comm (X t), mul_assoc] at hsum
    exact Nat.le_of_mul_le_mul_left hsum (by positivity)
  -- `r/2 ≤ E`
  have hTE : r / 2 ≤ E := by
    have : r ≤ N := by
      have := Fintype.card_le_of_injective (Sym2.diag (α := Fin r)) Sym2.diag_injective
      simpa using this
    omega
  have hXle : ∀ t ∈ Finset.Icc 1 (r / 2), X t ≤ 2 ^ (E - t) := by
    intro t ht
    have h := hXt t ht
    have htE : t ≤ E := (Finset.mem_Icc.mp ht).2.trans hTE
    rw [show 2 ^ E = 2 ^ (E - t) * 2 ^ t by rw [← pow_add, Nat.sub_add_cancel htE]] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have hsumX : ∑ t ∈ Finset.Icc 1 (r / 2), X t < 2 ^ E := by
    have h1 := Finset.sum_le_sum hXle
    have h2 := geom_sum_two E (r / 2) hTE
    have h3 : 0 < 2 ^ (E - r / 2) := by positivity
    omega
  -- the set of bad tuples is small
  set Bad := Finset.univ.filter fun f : Fin 16 → Sym2 (Fin r) → K =>
    ¬ Expanding (fun i => symOf (f i))
  have hBad : Bad ⊆ (Finset.Icc 1 (r / 2)).biUnion fun t =>
      Finset.univ.biUnion fun v : Fin t → Vec r =>
        Finset.univ.biUnion fun w : Fin (bt t - t) → Vec r => badSet t v w := by
    intro f hf
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨t, ht, v, w, hfw⟩ := mem_badSet_of_not_expanding f hf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨t, ht, v, w, hfw⟩
  have hBadcard : Bad.card < Fintype.card (Fin 16 → Sym2 (Fin r) → K) := by
    have h1 := Finset.card_le_card hBad
    have h2 : ((Finset.Icc 1 (r / 2)).biUnion fun t =>
        Finset.univ.biUnion fun v : Fin t → Vec r =>
          Finset.univ.biUnion fun w : Fin (bt t - t) → Vec r => badSet t v w).card ≤
        ∑ t ∈ Finset.Icc 1 (r / 2), X t := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
      exact Finset.card_biUnion_le
    have h3 : Fintype.card (Fin 16 → Sym2 (Fin r) → K) = 2 ^ E := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, E, N]
      rw [← pow_mul, mul_comm]
    omega
  obtain ⟨f, hf⟩ : ∃ f, f ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have : Bad = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at hBadcard
    exact lt_irrefl _ hBadcard
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hf
  exact ⟨fun i => symOf (f i), fun i => symOf_transpose _, hf⟩

end WLLower
