/-
# Witnesses, consistency, the rank bound and the extension lemma (Section 8.3)

* `IsWitness L H D X`: Definition 8.4 (a witness on `H`).
* `Consistent L H F`: Definition 8.4 (consistency of a tuple of matrices).
* `Consistent.squares`: Lemma 8.5.
* `IsWitness.rk_le`: Lemma 8.6, `rank X ≤ 2(s+1) dim H` (`= 34 dim H` for `s = 16`).
* `Consistent.extend`: Lemma 8.7, extension of consistent tuples when
  `8(s+1) dim H' ≤ r` (`136 dim H' ≤ r` for `s = 16`).

Tuples `F = (F₁,…,Fₛ)` are represented by `r × r` matrices; only their restrictions to the
relevant subspace matter, because every `Dᵢ` in a witness has image in that subspace.
-/
import SRGLogLowerBound.Basic

open Matrix Module

namespace WLLower

variable {r s : ℕ}

/-- The rank of a matrix: the dimension of its column space (equal to `Matrix.rank`,
`rk_eq_rank`). -/
noncomputable def rk (X : Mat r) : ℕ := finrank K (LinearMap.range X.mulVecLin)

/-- The expansion property (8.1) of the matrices `L₁,…,Lₛ`. -/
def Expanding (L : Fin s → Mat r) : Prop :=
  ∀ P : Submodule K (Vec r), 0 < finrank K P → 2 * finrank K P ≤ r →
    3 * finrank K P ≤ 2 * finrank K ↥(P ⊔ ⨆ i, P.map (L i).mulVecLin)

/-- **Definition 8.4.** A witness on `H`. -/
structure IsWitness (L : Fin s → Mat r) (H : Submodule K (Vec r)) (D : Fin s → Mat r)
    (X : Mat r) : Prop where
  range_le : ∀ i x, D i *ᵥ x ∈ H
  symm : Xᵀ = X
  rank_le : 2 * rk X ≤ r
  symm' : ∀ i, (D i + X * L i)ᵀ = D i + X * L i

/-- The trace pairing `⟨F, D⟩ = ∑ᵢ tr(Fᵢ Dᵢ)`. -/
def pair (F D : Fin s → Mat r) : K := ∑ i, trace (F i * D i)

variable [NeZero r]

/-- **Definition 8.4.** Consistency of `F` on `H`. -/
def Consistent (L : Fin s → Mat r) (H : Submodule K (Vec r)) (F : Fin s → Mat r) : Prop :=
  ∀ D X, IsWitness L H D X → pair F D = X 0 0

omit [NeZero r] in
theorem IsWitness.mono {L : Fin s → Mat r} {H H' : Submodule K (Vec r)} (h : H ≤ H')
    {D X} (hw : IsWitness L H D X) : IsWitness L H' D X :=
  ⟨fun i x => h (hw.range_le i x), hw.symm, hw.rank_le, hw.symm'⟩

theorem Consistent.mono {L : Fin s → Mat r} {H H' : Submodule K (Vec r)} (h : H ≤ H')
    {F} (hF : Consistent L H' F) : Consistent L H F :=
  fun D X hw => hF D X (hw.mono h)

/-! ### Rank lemmas -/

omit [NeZero r] in
theorem rk_vecMulVec_le (v w : Vec r) : rk (vecMulVec v w) ≤ 1 := by
  have h : LinearMap.range (vecMulVec v w).mulVecLin ≤ Submodule.span K {v} := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, vecMulVec_mulVec']
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  refine (Submodule.finrank_mono h).trans ?_
  exact (finrank_span_le_card ({v} : Set (Vec r))).trans (by simp)

omit [NeZero r] in
theorem rk_zero : rk (0 : Mat r) = 0 := by
  simp [rk]

omit [NeZero r] in
theorem rk_add_le (X Y : Mat r) : rk (X + Y) ≤ rk X + rk Y := by
  have h : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (finrank_sup_le' _ _)

omit [NeZero r] in
theorem eq_zero_of_rk_eq_zero {X : Mat r} (h : rk X = 0) : X = 0 := by
  rw [rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext a b
  have := congrFun (LinearMap.congr_fun h (Pi.single b 1)) a
  simpa [mulVec, dotProduct, Pi.single_apply] using this

omit [NeZero r] in
theorem rk_eq_rank (X : Mat r) : rk X = X.rank := by
  rw [rk, Matrix.rank]

omit [NeZero r] in
theorem rk_transpose (X : Mat r) : rk Xᵀ = rk X := by
  rw [rk_eq_rank, rk_eq_rank, Matrix.rank_transpose]

omit [NeZero r] in
theorem rk_le_of_range_le {D : Mat r} {H : Submodule K (Vec r)} (h : ∀ x, D *ᵥ x ∈ H) :
    rk D ≤ finrank K H := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact h x

omit [NeZero r] in
/-- **Lemma 8.6.** For symmetric expanding `L`, every witness `(D, X)` on a subspace of
dimension `h` satisfies `rk X ≤ 2(s+1)h`. -/
theorem IsWitness.rk_le {L : Fin s → Mat r} (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L)
    {H : Submodule K (Vec r)} {D : Fin s → Mat r} {X : Mat r} (hw : IsWitness L H D X) :
    rk X ≤ 2 * (s + 1) * finrank K H := by
  set P := LinearMap.range X.mulVecLin with hP
  by_cases hP0 : finrank K P = 0
  · rw [rk, ← hP, hP0]; exact Nat.zero_le _
  have hpos : 0 < finrank K P := Nat.pos_of_ne_zero hP0
  have hexpP := hexp P hpos hw.rank_le
  -- `Lᵢ X = X Lᵢ + Dᵢ + Dᵢᵀ`
  have hLX : ∀ i, L i * X = D i + X * L i + (D i)ᵀ := by
    intro i
    have h := hw.symm' i
    rw [transpose_add, transpose_mul, hw.symm, hL i] at h
    have h2 : L i * X = D i + X * L i - (D i)ᵀ := by rw [← h]; abel
    rw [h2, sub_eq_add']
  set Q := P ⊔ H ⊔ ⨆ i, LinearMap.range ((D i)ᵀ).mulVecLin with hQ
  have hle : P ⊔ ⨆ i, P.map (L i).mulVecLin ≤ Q := by
    apply sup_le
    · exact le_sup_left.trans le_sup_left
    · apply iSup_le
      intro i
      rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [mulVec_mulVec, hLX i, add_mulVec, add_mulVec, ← mulVec_mulVec]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact (le_sup_right.trans le_sup_left : H ≤ Q) (hw.range_le i x)
      · exact (le_sup_left.trans le_sup_left : P ≤ Q) ⟨L i *ᵥ x, rfl⟩
      · exact (le_iSup (fun i => LinearMap.range ((D i)ᵀ).mulVecLin) i).trans le_sup_right
          ⟨x, rfl⟩
  have hQdim : finrank K Q ≤ finrank K P + finrank K H + s * finrank K H := by
    refine (finrank_sup_le' _ _).trans ?_
    refine Nat.add_le_add (finrank_sup_le' _ _) ?_
    refine (finrank_iSup_le _).trans ?_
    have : ∀ i, finrank K (LinearMap.range ((D i)ᵀ).mulVecLin) ≤ finrank K H := by
      intro i
      have := rk_transpose (D i)
      rw [rk] at this
      rw [this]
      exact rk_le_of_range_le (hw.range_le i)
    calc ∑ i, finrank K (LinearMap.range ((D i)ᵀ).mulVecLin)
        ≤ ∑ _i : Fin s, finrank K H := Finset.sum_le_sum fun i _ => this i
      _ = s * finrank K H := by simp
  have := (Submodule.finrank_mono hle).trans hQdim
  rw [rk, ← hP]
  nlinarith

/-- The zero tuple is consistent on the zero subspace. -/
theorem consistent_bot {L : Fin s → Mat r} (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L) :
    Consistent L ⊥ 0 := by
  intro D X hw
  have h := hw.rk_le hL hexp
  simp only [finrank_bot, mul_zero, nonpos_iff_eq_zero] at h
  rw [eq_zero_of_rk_eq_zero h]
  simp [pair]

/-! ### Lemma 8.5 -/

omit [NeZero r] in
theorem pair_single (F : Fin s → Mat r) (i : Fin s) (M : Mat r) :
    pair F (Pi.single i M) = trace (F i * M) := by
  rw [pair, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- **Lemma 8.5.** A consistent tuple satisfies the equations (8.3) on `H`. -/
theorem Consistent.squares {L : Fin s → Mat r} (hL : ∀ i, (L i)ᵀ = L i) (hr : 2 ≤ r)
    {H : Submodule K (Vec r)} {F : Fin s → Mat r} (hF : Consistent L H F) {v : Vec r}
    (hv : v ∈ H) :
    (∀ i, (F i *ᵥ v) ⬝ᵥ v = 0) ∧ ∑ i, (F i *ᵥ v) ⬝ᵥ (L i *ᵥ v) = v 0 := by
  have hrange : ∀ w x : Vec r, vecMulVec v w *ᵥ x ∈ H := by
    intro w x
    rw [vecMulVec_mulVec']
    exact H.smul_mem _ hv
  constructor
  · intro j
    have hw : IsWitness L H (Pi.single j (vecMulVec v v)) 0 := by
      refine ⟨fun i x => ?_, by simp, by simp [rk_zero], fun i => ?_⟩
      · by_cases hij : i = j
        · subst hij; simpa using hrange v x
        · simp [hij, H.zero_mem]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    have := hF _ _ hw
    rw [pair_single, trace_mul_vecMulVec] at this
    rw [dotProduct_comm]
    simpa using this
  · have hw : IsWitness L H (fun i => vecMulVec v (v ᵥ* L i)) (vecMulVec v v) := by
      refine ⟨fun i x => hrange _ x, transpose_vecMulVec' v v, ?_, fun i => ?_⟩
      · have := rk_vecMulVec_le v v; omega
      · rw [vecMulVec_mul, add_self_eq_zero', transpose_zero]
    have := hF _ _ hw
    simp only [pair, trace_mul_vecMulVec, vecMulVec_apply, K_mul_self] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← dotProduct_mulVec]
    exact dot_mulVec_symm (hL i) _ _

/-! ### Lemma 8.7 -/

section Extension

variable (L : Fin s → Mat r)

/-- Tuples `D` supported on `H`. -/
def suppSub (H : Submodule K (Vec r)) : Submodule K (Fin s → Mat r) where
  carrier := {D | ∀ i x, D i *ᵥ x ∈ H}
  add_mem' hD hD' i x := by simpa [add_mulVec] using H.add_mem (hD i x) (hD' i x)
  zero_mem' i x := by simp [H.zero_mem]
  smul_mem' c D hD i x := by simpa [smul_mulVec] using H.smul_mem c (hD i x)

variable {L}

/-- For small `H'`, the witnesses on `H'` form a subspace. -/
def witSub (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L) (H' : Submodule K (Vec r))
    (hsmall : 8 * (s + 1) * finrank K H' ≤ r) : Submodule K ((Fin s → Mat r) × Mat r) where
  carrier := {p | IsWitness L H' p.1 p.2}
  add_mem' {p q} hp hq := by
    refine ⟨fun i x => ?_, ?_, ?_, fun i => ?_⟩
    · simpa [add_mulVec] using H'.add_mem (hp.range_le i x) (hq.range_le i x)
    · simp [transpose_add, hp.symm, hq.symm]
    · have h1 := hp.rk_le hL hexp
      have h2 := hq.rk_le hL hexp
      have h3 := rk_add_le p.2 q.2
      simp only [Prod.snd_add]
      nlinarith
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
      have e : p.1 i + q.1 i + (p.2 * L i + q.2 * L i) =
          (p.1 i + p.2 * L i) + (q.1 i + q.2 * L i) := by abel
      rw [e, transpose_add, hp.symm' i, hq.symm' i]
  zero_mem' := ⟨fun i x => by simp [H'.zero_mem], by simp, by simp [rk_zero], fun i => by simp⟩
  smul_mem' c p hp := by
    rcases K_cases c with rfl | rfl
    · simp only [zero_smul]
      exact ⟨fun i x => by simp [H'.zero_mem], by simp, by simp [rk_zero], fun i => by simp⟩
    · simpa using hp

/-- The trace pairing as a linear functional. -/
def pairL (F : Fin s → Mat r) : (Fin s → Mat r) →ₗ[K] K where
  toFun := pair F
  map_add' D D' := by simp [pair, mul_add, trace_add, Finset.sum_add_distrib]
  map_smul' c D := by simp [pair, Finset.mul_sum, trace_smul]

/-- The `(0,0)` entry as a linear functional. -/
def entry00 : Mat r →ₗ[K] K where
  toFun X := X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The elementary matrix `E_{ab}`. -/
def elem (a b : Fin r) : Mat r := Matrix.of fun a' b' => if a' = a ∧ b' = b then 1 else 0

omit [NeZero r] in
theorem matrix_eq_sum_elem (M : Mat r) : M = ∑ a, ∑ b, M a b • elem a b := by
  ext a' b'
  simp [elem, Matrix.sum_apply, ite_and, Finset.sum_ite_eq]

omit [NeZero r] in
/-- Every linear functional on tuples of matrices is a trace pairing. -/
theorem exists_pair_eq (ν : (Fin s → Mat r) →ₗ[K] K) :
    ∃ F : Fin s → Mat r, ∀ D, ν D = pair F D := by
  set F : Fin s → Mat r := fun i => Matrix.of fun j l => ν (Pi.single i (elem l j)) with hF
  refine ⟨F, fun D => ?_⟩
  have h1 : ∀ i (M : Mat r), ν (Pi.single i M) =
      ∑ a, ∑ b, M a b * ν (Pi.single i (elem a b)) := by
    intro i M
    have := congrArg (ν.comp (LinearMap.single K (fun _ : Fin s => Mat r) i))
      (matrix_eq_sum_elem M)
    simpa [map_sum, map_smul] using this
  have key : ν = pairL F := by
    refine LinearMap.pi_ext fun i M => ?_
    rw [h1 i M]
    show _ = pair F (Pi.single i M)
    rw [pair_single]
    simp only [trace, diag, mul_apply, hF, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [key]
  rfl

/-- **Lemma 8.7.** Consistent tuples extend from `H` to `H' ⊇ H` when `8(s+1) dim H' ≤ r`. -/
theorem Consistent.extend (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L)
    {H H' : Submodule K (Vec r)} (_hHH' : H ≤ H') (hsmall : 8 * (s + 1) * finrank K H' ≤ r)
    {F : Fin s → Mat r} (hF : Consistent L H F) :
    ∃ F' : Fin s → Mat r, Consistent L H' F' ∧ ∀ i, ∀ v ∈ H, F' i *ᵥ v = F i *ᵥ v := by
  set W := witSub hL hexp H' hsmall
  set A1 : Submodule K ((Fin s → Mat r) × K) :=
    (suppSub (s := s) H).map (LinearMap.prod LinearMap.id (pairL F)) with hA1
  set A2 : Submodule K ((Fin s → Mat r) × K) :=
    W.map (LinearMap.prodMap LinearMap.id entry00) with hA2
  set G := A1 ⊔ A2 with hG
  -- the global contradiction `0 = 1` is not in `G`
  have hnot : ((0 : Fin s → Mat r), (1 : K)) ∉ G := by
    intro hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨D1, hD1, rfl⟩ := hy
    obtain ⟨⟨D2, X⟩, hw, rfl⟩ := hz
    have h1 := congrArg Prod.fst hyz
    have h2 := congrArg Prod.snd hyz
    simp only [LinearMap.prod_apply, LinearMap.id_apply, LinearMap.prodMap_apply, Prod.fst_add,
      Prod.snd_add, Function.prod_apply, LinearMap.id_apply] at h1 h2
    have hD2 : D2 = D1 := by
      have := eq_neg_of_add_eq_zero_right h1
      rw [this, neg_eq_self']
    have hw' : IsWitness L H D2 X := by
      refine ⟨fun i x => ?_, hw.symm, hw.rank_le, hw.symm'⟩
      rw [hD2]; exact hD1 i x
    have hc := hF _ _ hw'
    have : pairL F D1 + entry00 X = 0 := by
      show pair F D1 + X 0 0 = 0
      rw [← hc, hD2, add_self_eq_zero']
    rw [this] at h2
    exact zero_ne_one h2
  -- a separating functional
  obtain ⟨f, hf1, hfG⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf1' : f (0, 1) = 1 := K_eq_one_of_ne_zero hf1
  set ν : (Fin s → Mat r) →ₗ[K] K := f.comp (LinearMap.inl K _ K) with hν
  have hνG : ∀ D c, (D, c) ∈ G → ν D = c := by
    intro D c hmem
    have h0 : f (D, c) = 0 := by
      have : f (D, c) ∈ G.map f := ⟨_, hmem, rfl⟩
      rw [hfG] at this
      exact (Submodule.mem_bot K).mp this
    have hsplit : ((D, c) : (Fin s → Mat r) × K) = (D, 0) + c • ((0 : Fin s → Mat r), (1 : K)) := by
      simp
    rw [hsplit, map_add, map_smul, hf1', smul_eq_mul, mul_one] at h0
    have : ν D = -c := eq_neg_of_add_eq_zero_left h0
    rw [this, neg_eq_self']
  obtain ⟨F', hF'⟩ := exists_pair_eq ν
  refine ⟨F', fun D X hw => ?_, fun i v hv => ?_⟩
  · rw [← hF']
    apply hνG
    exact Submodule.mem_sup_right ⟨(D, X), hw, rfl⟩
  · apply dotProduct_eq
    intro w
    have hmem : (Pi.single i (vecMulVec v w) : Fin s → Mat r) ∈ suppSub (s := s) H := by
      intro j x
      by_cases hij : j = i
      · subst hij; rw [Pi.single_eq_same, vecMulVec_mulVec']; exact H.smul_mem _ hv
      · simp [hij, H.zero_mem]
    have h := hνG (Pi.single i (vecMulVec v w)) (pair F (Pi.single i (vecMulVec v w)))
      (Submodule.mem_sup_left ⟨_, hmem, rfl⟩)
    rw [hF', pair_single, pair_single, trace_mul_vecMulVec, trace_mul_vecMulVec] at h
    rw [dotProduct_comm, h, dotProduct_comm]

end Extension

end WLLower
