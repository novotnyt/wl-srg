/-
# `Γ₀` and `Γ₁` are not isomorphic (Proposition 8.2)

* In `Γ₀` the map `v ↦ (v,0,0)` is a section of `π`.
* In `Γ₁` there is no section: a section would give alternating matrices `Fᵢ` with
  `∑ᵢ tr(Lᵢ Fᵢ) = 1`, but each trace vanishes (`no_section`).
* `M = ker π` is the unique abelian subgroup of order at least `|M|` (`card_lt_of_comm`, for
  `s ≥ 2`), so every isomorphism maps `M` to `M` (`π_map_eq_zero`), and an isomorphism
  `Γ₀ ≅ Γ₁` would transport the section (`Γ_not_iso`).
-/
import SRGLogLowerBound.Group

open Matrix Module

namespace WLLower

variable {r s : ℕ} [NeZero r]

/-- A symmetric array with zero diagonal over `𝔽₂` has zero total sum. -/
theorem sum_symm_zero_diag {n : ℕ} (T : Fin n → Fin n → K) (hsymm : ∀ j l, T j l = T l j)
    (hdiag : ∀ j, T j j = 0) : ∑ j, ∑ l, T j l = 0 := by
  set U : Fin n → Fin n → K := fun j l => if j < l then T j l else 0 with hU
  have hT : ∀ j l, T j l = U j l + U l j := by
    intro j l
    rcases lt_trichotomy j l with h | rfl | h
    · simp [hU, h, not_lt.mpr h.le]
    · simp [hU, hdiag]
    · simp [hU, h, not_lt.mpr h.le, hsymm j l]
  simp_rw [hT, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l => U l j)]
  exact add_self_eq_zero' _

/-- **No section in `Γ₁`.** -/
theorem no_section (L : Fin s → Mat r) (hL : ∀ i, (L i)ᵀ = L i) :
    ¬ ∃ σ : Vec r → Γ L 1, (∀ v w, σ (v + w) = σ v * σ w) ∧ ∀ v, π (σ v) = v := by
  rintro ⟨σ, hmul, hπ⟩
  set F : Vec r → Mid r s := fun v => (σ v).a.2 with hF
  have hFadd : ∀ v w, F (v + w) = F v + F w := by
    intro v w; simp only [hF, hmul]; rfl
  have hσ0 : σ 0 = 1 := by
    have h := hmul 0 0
    rw [add_zero] at h
    exact (mul_eq_left.mp h.symm)
  -- the squares of `σ v` are trivial
  have hsq : ∀ v, coc L 1 (σ v).a (σ v).a = 0 := by
    intro v
    have h := congrArg CExt.z (hmul v v)
    rw [add_self_eq_zero' v, hσ0] at h
    simp only [CExt.one_z, CExt.mul_z] at h
    rw [add_self_eq_zero', zero_add] at h
    exact h.symm
  have hav : ∀ v, (σ v).a = (v, F v) := by
    intro v; ext1
    · exact hπ v
    · rfl
  -- the two families of equations (8.3)
  have hsq1 : ∀ v i, F v i ⬝ᵥ v = 0 := by
    intro v i
    have h := congrArg (fun z : Zc s => z.2 i) (hsq v)
    simpa [coc_apply, β_apply, hav] using h
  have hsq2 : ∀ v, ∑ i, F v i ⬝ᵥ (L i *ᵥ v) = v 0 := by
    intro v
    have h := congrArg (fun z : Zc s => z.1) (hsq v)
    simp only [coc_apply, β_apply, hav, one_mul, Prod.fst_add, Prod.fst_zero] at h
    rw [K_mul_self] at h
    have := congrArg (· + v 0) h
    simpa [add_assoc, add_self_eq_zero'] using this
  -- bilinear forms `Bᵢ(x,y) = F(x)ᵢ ⬝ y` are alternating, hence symmetric
  set B : Fin s → Vec r → Vec r → K := fun i x y => F x i ⬝ᵥ y with hB
  have hBsymm : ∀ i x y, B i x y = B i y x := by
    intro i x y
    have h := hsq1 (x + y) i
    simp only [hFadd, Pi.add_apply, add_dotProduct, dotProduct_add, hsq1 x i, hsq1 y i,
      zero_add, add_zero] at h
    show F x i ⬝ᵥ y = F y i ⬝ᵥ x
    rw [← sub_eq_zero, sub_eq_add', add_comm]
    exact h
  -- sum the second family over the standard basis
  have hsum : ∑ j : Fin r, ∑ i, F (Pi.single j 1) i ⬝ᵥ (L i *ᵥ Pi.single j 1) = 1 := by
    simp_rw [hsq2]
    simp [Pi.single_apply]
  rw [Finset.sum_comm] at hsum
  have hzero : ∀ i, ∑ j : Fin r, F (Pi.single j 1) i ⬝ᵥ (L i *ᵥ Pi.single j 1) = 0 := by
    intro i
    have hexp : ∀ j : Fin r, F (Pi.single j 1) i ⬝ᵥ (L i *ᵥ Pi.single j 1) =
        ∑ l, B i (Pi.single j 1) (Pi.single l 1) * L i l j := by
      intro j
      simp only [hB, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hexp]
    apply sum_symm_zero_diag
    · intro j l
      rw [hBsymm i]
      congr 1
      have := congrFun (congrFun (hL i) j) l
      simpa [transpose_apply] using this
    · intro j
      have : B i (Pi.single j 1) (Pi.single j 1) = 0 := hsq1 _ _
      rw [this, zero_mul]
  rw [Finset.sum_eq_zero (fun i _ => hzero i)] at hsum
  exact zero_ne_one hsum

/-- **A section in `Γ₀`**: `v ↦ (v,0,0)`. -/
def ι₀ (L : Fin s → Mat r) (v : Vec r) : Γ L 0 := ⟨(v, 0), 0⟩

theorem ι₀_mul (L : Fin s → Mat r) (v w : Vec r) : ι₀ L (v + w) = ι₀ L v * ι₀ L w := by
  ext1
  · simp [ι₀]
  · ext <;> simp [ι₀, coc_apply]

/-! ### `M = ker π` is the unique large abelian subgroup -/

section Counting

variable (L : Fin s → Mat r) (ε : K)

/-- The kernel `M` of `π`, as a finset. -/
def Mset : Finset (Γ L ε) := Finset.univ.filter fun g => π g = 0

variable {L ε} in
@[simp] theorem mem_Mset {g : Γ L ε} : g ∈ Mset L ε ↔ π g = 0 := by
  rw [Mset, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem card_Mset : (Mset L ε).card = 2 ^ (r * s) * 2 ^ (s + 1) := by
  classical
  have : (Mset L ε).card = Fintype.card (Mid r s × Zc s) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun g => (g.1.a.2, g.1.z)
        invFun := fun p => ⟨⟨(0, p.1), p.2⟩, mem_Mset.mpr rfl⟩
        left_inv := ?_
        right_inv := fun p => rfl }
    rintro ⟨g, hg⟩
    rw [mem_Mset] at hg
    apply Subtype.ext
    ext1
    · exact Prod.ext hg.symm rfl
    · rfl
  rw [this]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

variable {L ε}

/-- If a commutative subgroup `H` contains an element outside `M`, then `|H| < |M|` (for
`s ≥ 2`). -/
theorem card_lt_of_comm [NeZero s] (hs : 2 ≤ s) (H : Subgroup (Γ L ε))
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (g : Γ L ε) (hg : g ∈ H) (hgπ : π g ≠ 0) :
    Nat.card H < (Mset L ε).card := by
  classical
  -- the subspace spanned by the projection of `H`
  set P : Submodule K (Vec r) := Submodule.span K (Set.range fun h : H => π (h : Γ L ε)) with hP
  set h := finrank K P with hh
  have hh1 : 1 ≤ h := by
    rw [hh, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    apply hgπ
    have : π g ∈ P := Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
    rw [hbot] at this
    exact (Submodule.mem_bot K).mp this
  have hhr : h ≤ r := by
    have := Submodule.finrank_le P
    simpa [hh] using this
  have hperp := finrank_add_finrank_perp P
  -- finsets
  set Hs : Finset (Γ L ε) := Finset.univ.filter (· ∈ H) with hHs
  have hcardH : Nat.card H = Hs.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp [hHs]))
  set HM : Finset (Γ L ε) := Hs.filter (fun x => π x = 0) with hHM
  -- elements of `H ∩ M` have middle part orthogonal to `P`
  have hHMperp : ∀ x ∈ HM, ∀ i, x.a.2 i ∈ perp P := by
    intro x hx i
    simp only [hHM, hHs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply mem_perp_span
    rintro ⟨y, hy⟩
    have hc := (CExt.commute_iff x y).mp (hcomm x hx.1 y hy)
    have hxa : x.a = (0, x.a.2) := Prod.ext hx.2 rfl
    rw [hxa] at hc
    have := congrArg (fun z : Zc s => z.2 i) hc
    simpa [coc_apply, β_apply, π] using this
  -- `|H ∩ M| ≤ |P^⊥|^s |Z|`
  have hHMcard : HM.card ≤ 2 ^ ((r - h) * s) * 2 ^ (s + 1) := by
    have hinj : Set.InjOn (fun x : Γ L ε => ((fun i => x.a.2 i), x.z)) (HM : Set (Γ L ε)) := by
      intro x hx y hy hxy
      simp only [hHM, hHs, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [Prod.mk.injEq] at hxy
      ext1
      · ext1
        · exact hx.2.trans hy.2.symm
        · exact funext fun i => congrFun hxy.1 i
      · exact hxy.2
    set T : Finset (Mid r s × Zc s) :=
      Finset.univ.filter (fun p => ∀ i, p.1 i ∈ perp P) with hT
    have hmaps : ∀ x ∈ HM, ((fun i => x.a.2 i), x.z) ∈ T := by
      intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hHMperp x hx
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    have h2 : T.card = 2 ^ ((r - h) * s) * 2 ^ (s + 1) := by
      have : T.card = Fintype.card ((Fin s → perp P) × Zc s) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun p => (fun i => ⟨p.1.1 i, by
                have := p.2; simp only [hT, Finset.mem_filter] at this; exact this.2 i⟩, p.1.2)
            invFun := fun q => ⟨((fun i => (q.1 i : Vec r)), q.2), by
                simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
                exact fun i => (q.1 i).2⟩
            left_inv := fun p => rfl
            right_inv := fun q => rfl }
      rw [this, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_submodule,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hr : finrank K (perp P) = r - h := by omega
      rw [hr, ← pow_mul, ← pow_succ']
    exact h1.trans h2.le
  -- fibres of `π` on `H` have size at most `|H ∩ M|`
  have hfib : ∀ p ∈ Hs.image π, (Hs.filter fun x => π x = p).card ≤ HM.card := by
    intro p hp
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hp
    have hx₀H : x₀ ∈ H := by simpa [hHs] using hx₀
    refine Finset.card_le_card_of_injOn (fun x => x * x₀⁻¹) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, hHs, Finset.mem_filter_univ] at hx
      rw [Finset.mem_coe, hHM, Finset.mem_filter, hHs, Finset.mem_filter_univ]
      refine ⟨H.mul_mem hx.1 (H.inv_mem hx₀H), ?_⟩
      simp [hx.2]
    · intro x _ y _ hxy
      exact mul_right_cancel hxy
  have himage : (Hs.image π).card ≤ 2 ^ h := by
    have hsub : Hs.image π ⊆ Finset.univ.filter (· ∈ P) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have hxH : x ∈ H := by simpa [hHs] using hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Submodule.subset_span ⟨⟨x, hxH⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [← card_submodule, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
  have hHcard := Finset.card_le_mul_card_image (f := π) Hs HM.card hfib
  rw [hcardH, card_Mset]
  calc Hs.card ≤ HM.card * (Hs.image π).card := hHcard
    _ ≤ 2 ^ ((r - h) * s) * 2 ^ (s + 1) * 2 ^ h := Nat.mul_le_mul hHMcard himage
    _ < 2 ^ (r * s) * 2 ^ (s + 1) := by
      rw [mul_comm (2 ^ ((r - h) * s)), mul_assoc, ← pow_add, mul_comm (2 ^ (r * s)),
        Nat.mul_lt_mul_left (by positivity)]
      apply Nat.pow_lt_pow_right (by norm_num)
      have : (r - h) * s + h < r * s := by
        have e : r * s = (r - h) * s + h * s := by
          rw [← add_mul, Nat.sub_add_cancel hhr]
        rw [e]
        have : h < h * s := by nlinarith
        omega
      exact this

/-- `M` as a subgroup; it is commutative (`Msub_comm`). -/
def Msub (L : Fin s → Mat r) (ε : K) : Subgroup (Γ L ε) where
  carrier := {g | π g = 0}
  mul_mem' {x y} hx hy := by simp_all [π]
  one_mem' := rfl
  inv_mem' {x} hx := by simp_all [π]

theorem Msub_comm (x y : Γ L ε) (hx : π x = 0) (hy : π y = 0) : x * y = y * x := by
  rw [CExt.commute_iff]
  have hxa : x.a = (0, x.a.2) := Prod.ext hx rfl
  have hya : y.a = (0, y.a.2) := Prod.ext hy rfl
  rw [hxa, hya]
  simp [coc_apply]

theorem card_Msub : Nat.card (Msub L ε) = (Mset L ε).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by rw [mem_Mset]; rfl)

/-- For `s ≥ 2`, every isomorphism between two groups `Γ_ε, Γ_ε'` maps `M` into `M`. -/
theorem π_map_eq_zero [NeZero s] (hs : 2 ≤ s) {ε' : K} (φ : Γ L ε ≃* Γ L ε') (g : Γ L ε)
    (hg : π g = 0) : π (φ g) = 0 := by
  by_contra hne
  set H := (Msub L ε).map φ.toMonoidHom with hH
  have hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, Msub_comm x y hx hy]
  have hlt := card_lt_of_comm hs H hcomm (φ g) ⟨g, hg, rfl⟩ hne
  have hcard : Nat.card H = Nat.card (Msub L ε) :=
    Subgroup.card_map_of_injective φ.injective
  rw [hcard, card_Msub] at hlt
  have : (Mset L ε).card = (Mset L ε').card := by rw [card_Mset, card_Mset]
  omega

end Counting

/-- **Proposition 8.2.** `Γ₀` and `Γ₁` are not isomorphic. -/
theorem Γ_not_iso [NeZero s] (hs : 2 ≤ s) (L : Fin s → Mat r) (hL : ∀ i, (L i)ᵀ = L i) :
    IsEmpty (Γ L 0 ≃* Γ L 1) := by
  constructor
  intro φ
  -- `ψ(v) = π(φ(v,0,0))` is an injective additive endomorphism of `V`
  let ψ : Vec r →+ Vec r :=
    { toFun := fun v => π (φ (ι₀ L v))
      map_zero' := by
        have : ι₀ L (0 : Vec r) = 1 := rfl
        simp [this]
      map_add' := fun v w => by simp [ι₀_mul] }
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := π_map_eq_zero hs φ.symm (φ (ι₀ L v)) hv
    simpa [ι₀, π] using h
  have hψbij : Function.Bijective ψ := ⟨hψinj, Finite.injective_iff_surjective.mp hψinj⟩
  let e := AddEquiv.ofBijective ψ hψbij
  apply no_section L hL
  refine ⟨fun w => φ (ι₀ L (e.symm w)), fun v w => ?_, fun w => ?_⟩
  · simp [map_add, ι₀_mul]
  · exact e.apply_symm_apply w

end WLLower
