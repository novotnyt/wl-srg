/-
# Local sections (Lemma 8.3)

A section over `H ≤ V` with middle part `F` is encoded by a function `a : V → Z` satisfying
`a(v+w) = a(v) + a(w) + C_F(v,w)` on `H`, where `C_F(v,w) = β(F v, w) + v₁w₁e₀`; the section
itself is `v ↦ (v, F v, a v)`. We prove

* `Φ_mul`: the map `Φ(v,u,z) = (v, u + F v, z + a v)` from `π₀⁻¹(H)` to `π₁⁻¹(H)` is
  multiplicative (Lemma 8.3(a)); it is a bijection `Γ₀ → Γ₁` commuting with `π`;
* `IsSection.extend`: sections extend along `H ≤ H'` whenever the new middle part `F'` satisfies
  (8.3) on `H'`, in the form `C_{F'}(v, v) = 0` for `v ∈ H'` (the extension part of
  Lemma 8.3(b); `Consistent.CF_self` gives this hypothesis for consistent `F'`). The proof goes
  through the general fact `exists_quad_ext` that a function polarising to an alternating
  bilinear form on a subspace extends to a larger one.
-/
import SRGLogLowerBound.NonIso
import SRGLogLowerBound.Witness

open Matrix Module

namespace WLLower

/-! ### Extending quadratic refinements -/

section Quad

variable {V Z : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Z] [Module K Z]

/-- If `C` is bilinear and alternating on `H'`, every `a` with
`a(v+w) = a v + a w + C v w` on `H ≤ H'` extends to such a function on `H'`. -/
theorem exists_quad_ext (C : V →ₗ[K] V →ₗ[K] Z) {H H' : Submodule K V} (hHH' : H ≤ H')
    (halt : ∀ v ∈ H', C v v = 0) (a : V → Z)
    (ha : ∀ v ∈ H, ∀ w ∈ H, a (v + w) = a v + a w + C v w) :
    ∃ a' : V → Z, (∀ v ∈ H', ∀ w ∈ H', a' (v + w) = a' v + a' w + C v w) ∧
      ∀ v ∈ H, a' v = a v := by
  classical
  set C' : H' →ₗ[K] H' →ₗ[K] Z := C.compl₁₂ H'.subtype H'.subtype with hC'
  have hC'app : ∀ x y : H', C' x y = C x y := fun x y => rfl
  have hsymm : ∀ x y : H', C' x y = C' y x := by
    intro x y
    have h := halt ((x : V) + y) (H'.add_mem x.2 y.2)
    simp only [map_add, LinearMap.add_apply, halt x x.2, halt y y.2, zero_add, add_zero] at h
    rw [hC'app, hC'app, eq_neg_of_add_eq_zero_left h, neg_eq_self']
  -- a bilinear form `B` with `B + Bᵀ = C'`
  set b := Module.finBasis K H'
  set B : H' →ₗ[K] H' →ₗ[K] Z :=
    b.constr K fun i => b.constr K fun j => if i < j then C' (b i) (b j) else 0 with hB
  have hBb : ∀ i j, B (b i) (b j) = if i < j then C' (b i) (b j) else 0 := by
    intro i j
    simp only [hB, Basis.constr_basis]
  have hBC : ∀ x y, B x y + B y x = C' x y := by
    have : B + B.flip = C' := by
      refine LinearMap.ext_basis b b fun i j => ?_
      simp only [LinearMap.add_apply, LinearMap.flip_apply, hBb]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp [hC'app, halt _ (b i).2]
      · simp [h, not_lt.mpr h.le, hsymm]
    intro x y
    have := LinearMap.congr_fun₂ this x y
    simpa using this
  set q : H' → Z := fun x => B x x with hq
  have hqadd : ∀ x y, q (x + y) = q x + q y + C' x y := by
    intro x y
    simp only [hq, map_add, LinearMap.add_apply, ← hBC x y]
    abel
  -- the linear correction on `H`
  set Hs : Submodule K H' := H.comap H'.subtype with hHs
  set ℓ0 : Hs →+ Z := AddMonoidHom.mk' (fun x => a ((x : H') : V) - q x) (by
    intro x y
    have h1 := ha _ x.2 _ y.2
    have h2 := hqadd (x : H') y
    simp only [Submodule.coe_add, Submodule.coe_subtype] at h1 h2 ⊢
    rw [h1, h2, hC'app]
    abel) with hℓ0
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (AddMonoidHom.toZModLinearMap 2 ℓ0)
  refine ⟨fun v => if hv : v ∈ H' then q ⟨v, hv⟩ + g ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv w hw
    have hvw : v + w ∈ H' := H'.add_mem hv hw
    dsimp only
    rw [dite_eq_left hvw, dite_eq_left hv, dite_eq_left hw]
    have e : (⟨v + w, hvw⟩ : H') = ⟨v, hv⟩ + ⟨w, hw⟩ := rfl
    have e2 : C' ⟨v, hv⟩ ⟨w, hw⟩ = C v w := rfl
    rw [e, hqadd, map_add, e2]
    abel
  · intro v hv
    have hv' : v ∈ H' := hHH' hv
    dsimp only
    rw [dite_eq_left hv']
    have : g ⟨v, hv'⟩ = ℓ0 ⟨⟨v, hv'⟩, hv⟩ := LinearMap.congr_fun hg ⟨⟨v, hv'⟩, hv⟩
    rw [this]
    simp [hℓ0]

end Quad

/-! ### Sections of `Γ₁` -/

variable {r s : ℕ} [NeZero r]

/-- `F v = (F₁ v, …, Fₛ v)`. -/
def Fv (F : Fin s → Mat r) (v : Vec r) : Mid r s := fun i => F i *ᵥ v

omit [NeZero r] in
theorem Fv_add (F : Fin s → Mat r) (v w : Vec r) : Fv F (v + w) = Fv F v + Fv F w := by
  ext1 i; simp [Fv, mulVec_add]

/-- The graph map `v ↦ (v, F v)`. -/
def graphL (F : Fin s → Mat r) : Vec r →ₗ[K] Base r s :=
  LinearMap.prod LinearMap.id (LinearMap.pi fun i => (F i).mulVecLin)

omit [NeZero r] in
theorem graphL_apply (F : Fin s → Mat r) (v : Vec r) : graphL F v = (v, Fv F v) := rfl

/-- The bilinear map `C_F(v,w) = β(F v, w) + v₁ w₁ e₀`. -/
def CF (L : Fin s → Mat r) (F : Fin s → Mat r) : Vec r →ₗ[K] Vec r →ₗ[K] Zc s :=
  (coc L 1).compl₁₂ (graphL F) (graphL F)

theorem CF_apply (L F : Fin s → Mat r) (v w : Vec r) :
    CF L F v w = β L (Fv F v) w + (v 0 * w 0, 0) := by
  simp [CF, graphL_apply, coc_apply]

/-- `v ↦ (v, F v, a v)` is a section over `H` with middle part `F`: `a` satisfies
`a(v+w) = a v + a w + C_F(v,w)` on `H`. -/
def IsSection (L : Fin s → Mat r) (H : Submodule K (Vec r)) (F : Fin s → Mat r)
    (a : Vec r → Zc s) : Prop :=
  ∀ v ∈ H, ∀ w ∈ H, a (v + w) = a v + a w + CF L F v w

theorem IsSection.mono {L F : Fin s → Mat r} {H H' : Submodule K (Vec r)} (h : H ≤ H')
    {a : Vec r → Zc s} (ha : IsSection L H' F a) : IsSection L H F a :=
  fun v hv w hw => ha v (h hv) w (h hw)

theorem isSection_bot (L F : Fin s → Mat r) : IsSection L ⊥ F 0 := by
  intro v hv w hw
  rw [(Submodule.mem_bot K).mp hv, (Submodule.mem_bot K).mp hw]
  simp

/-- A consistent tuple `F` satisfies (8.3) on `H`, i.e. `C_F` vanishes on the diagonal of `H`. -/
theorem Consistent.CF_self {L : Fin s → Mat r} (hL : ∀ i, (L i)ᵀ = L i) (hr : 2 ≤ r)
    {H : Submodule K (Vec r)} {F : Fin s → Mat r} (hF : Consistent L H F) {v : Vec r}
    (hv : v ∈ H) : CF L F v v = 0 := by
  obtain ⟨h1, h2⟩ := hF.squares hL hr hv
  rw [CF_apply, β_apply]
  ext
  · simp only [Fv, Prod.fst_add, h2, K_mul_self, Prod.fst_zero]
    exact add_self_eq_zero' _
  · simp [Fv, h1]

/-- **Lemma 8.3(b).** Extension of sections. -/
theorem IsSection.extend {L : Fin s → Mat r} {H H' : Submodule K (Vec r)} (hHH' : H ≤ H')
    {F F' : Fin s → Mat r} (hsq : ∀ v ∈ H', CF L F' v v = 0)
    (hFF' : ∀ i, ∀ v ∈ H, F' i *ᵥ v = F i *ᵥ v) {a : Vec r → Zc s} (ha : IsSection L H F a) :
    ∃ a', IsSection L H' F' a' ∧ ∀ v ∈ H, a' v = a v := by
  have ha' : IsSection L H F' a := by
    intro v hv w hw
    rw [ha v hv w hw, CF_apply, CF_apply,
      show Fv F v = Fv F' v from funext fun i => (hFF' i v hv).symm]
  exact exists_quad_ext (CF L F') hHH' hsq a ha'

/-! ### The maps `Φ` (Lemma 8.3(a)) -/

variable {L : Fin s → Mat r}

/-- `Φ(v,u,z) = (v, u + F v, z + a v)`. -/
def Φ (L : Fin s → Mat r) (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 0) : Γ L 1 :=
  ⟨(g.a.1, g.a.2 + Fv F g.a.1), g.z + a g.a.1⟩

/-- The inverse of `Φ`. -/
def Φinv (L : Fin s → Mat r) (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 1) : Γ L 0 :=
  ⟨(g.a.1, g.a.2 - Fv F g.a.1), g.z - a g.a.1⟩

@[simp] theorem π_Φ (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 0) :
    π (Φ L F a g) = π g := rfl

@[simp] theorem π_Φinv (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 1) :
    π (Φinv L F a g) = π g := rfl

theorem Φ_Φinv (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 1) :
    Φ L F a (Φinv L F a g) = g := by
  ext1
  · ext1 <;> simp [Φ, Φinv]
  · simp [Φ, Φinv]

theorem Φinv_Φ (F : Fin s → Mat r) (a : Vec r → Zc s) (g : Γ L 0) :
    Φinv L F a (Φ L F a g) = g := by
  ext1
  · ext1 <;> simp [Φ, Φinv]
  · simp [Φ, Φinv]

theorem Φ_injective (F : Fin s → Mat r) (a : Vec r → Zc s) : Function.Injective (Φ L F a) :=
  Function.LeftInverse.injective (Φinv_Φ F a)

/-- **Lemma 8.3(a).** `Φ` is multiplicative on `π₀⁻¹(H)`. -/
theorem Φ_mul {H : Submodule K (Vec r)} {F : Fin s → Mat r} {a : Vec r → Zc s}
    (ha : IsSection L H F a) {g h : Γ L 0} (hg : π g ∈ H) (hh : π h ∈ H) :
    Φ L F a (g * h) = Φ L F a g * Φ L F a h := by
  have hsec := ha _ hg _ hh
  simp only [π] at hsec
  ext1
  · ext1
    · simp [Φ]
    · simp only [Φ, CExt.mul_a, Prod.snd_add, Prod.fst_add, Fv_add]; abel
  · simp only [Φ, CExt.mul_z, CExt.mul_a, Prod.fst_add, hsec, CF_apply, coc_apply, map_add,
      LinearMap.add_apply, zero_mul, one_mul]
    simp only [Prod.mk_zero_zero, add_zero]
    abel

/-- `Φ` only depends on `F` and `a` over `π g`. -/
theorem Φ_congr {F F' : Fin s → Mat r} {a a' : Vec r → Zc s} {g : Γ L 0}
    (hF : ∀ i, F' i *ᵥ π g = F i *ᵥ π g) (ha : a' (π g) = a (π g)) :
    Φ L F' a' g = Φ L F a g := by
  simp only [π] at hF ha
  simp only [Φ, ha, show Fv F' g.a.1 = Fv F g.a.1 from funext hF]

end WLLower
