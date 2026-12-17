/-
# The groups `Γ₀` and `Γ₁` (Section 8.2, Lemma 8.1)

We construct central extensions of an elementary abelian `2`-group by a bilinear cocycle, and
specialise to the groups `Γ_ε = V × Vˢ × Z` of the paper, with multiplication
`(v,u,z)·(v',u',z') = (v+v', u+u', z+z'+β(u,v')+ε v₁v'₁ e₀)`.
-/
import SRGLogLowerBound.Basic

open Matrix Module
open scoped commutatorElement

namespace WLLower

/-! ### Central extensions by bilinear cocycles -/

/-- The central extension of `A` by `Z` with bilinear cocycle `c`: the set `A × Z` with
`(a,z)(a',z') = (a+a', z+z'+c a a')`. -/
@[ext]
structure CExt {A Z : Type*} [AddCommGroup A] [Module K A] [AddCommGroup Z] [Module K Z]
    (c : A →ₗ[K] A →ₗ[K] Z) where
  /-- The component in `A`. -/
  a : A
  /-- The central component. -/
  z : Z

namespace CExt

variable {A Z : Type*} [AddCommGroup A] [Module K A] [AddCommGroup Z] [Module K Z]
  {c : A →ₗ[K] A →ₗ[K] Z}

instance : Mul (CExt c) := ⟨fun x y => ⟨x.a + y.a, x.z + y.z + c x.a y.a⟩⟩
instance : One (CExt c) := ⟨⟨0, 0⟩⟩
instance : Inv (CExt c) := ⟨fun x => ⟨-x.a, -x.z + c x.a x.a⟩⟩

@[simp] theorem mul_a (x y : CExt c) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_z (x y : CExt c) : (x * y).z = x.z + y.z + c x.a y.a := rfl
@[simp] theorem one_a : (1 : CExt c).a = 0 := rfl
@[simp] theorem one_z : (1 : CExt c).z = 0 := rfl
@[simp] theorem inv_a (x : CExt c) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_z (x : CExt c) : x⁻¹.z = -x.z + c x.a x.a := rfl

instance : Group (CExt c) where
  mul_assoc x y w := by
    ext
    · simp [add_assoc]
    · simp only [mul_z, mul_a, map_add, LinearMap.add_apply]; abel
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext
    · simp
    · simp only [mul_z, inv_z, inv_a, one_z, map_neg, LinearMap.neg_apply]; abel

/-- The equivalence with `A × Z`. -/
def equivProd : CExt c ≃ A × Z where
  toFun x := (x.a, x.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype A] [Fintype Z] : Fintype (CExt c) := Fintype.ofEquiv _ equivProd.symm

instance [DecidableEq A] [DecidableEq Z] : DecidableEq (CExt c) := fun x y =>
  decidable_of_iff ((x.a, x.z) = (y.a, y.z)) (by
    constructor
    · intro h; ext <;> simp_all
    · intro h; rw [h])

theorem card_eq [Fintype A] [Fintype Z] :
    Fintype.card (CExt c) = Fintype.card A * Fintype.card Z := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod]

theorem commute_iff (x y : CExt c) : x * y = y * x ↔ c x.a y.a = c y.a x.a := by
  constructor
  · intro h
    have := congrArg CExt.z h
    simp only [mul_z] at this
    rw [add_comm x.z y.z] at this
    exact add_left_cancel this
  · intro h
    ext
    · simp [add_comm]
    · simp only [mul_z, h]; abel

/-- Elements with trivial `A`-component are central. -/
theorem mem_center_of_a_eq_zero {x : CExt c} (hx : x.a = 0) : x ∈ Subgroup.center (CExt c) := by
  rw [Subgroup.mem_center_iff]
  intro y
  rw [commute_iff, hx]
  simp

theorem commutator_a (x y : CExt c) : (⁅x, y⁆).a = 0 := by
  simp only [commutatorElement_def, mul_a, inv_a]; abel

/-- A central extension of this kind has nilpotency class at most two. -/
theorem upperCentralSeries_two : Subgroup.upperCentralSeries (CExt c) 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  show x ∈ Subgroup.upperCentralSeries (CExt c) (1 + 1)
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.upperCentralSeries_one]
  exact mem_center_of_a_eq_zero (commutator_a x y)

instance : Group.IsNilpotent (CExt c) := ⟨⟨2, upperCentralSeries_two⟩⟩

theorem nilpotencyClass_eq_two (h : ∃ x y : CExt c, x * y ≠ y * x) :
    Group.nilpotencyClass (CExt c) = 2 := by
  have h2 : Group.nilpotencyClass (CExt c) ≤ 2 :=
    (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le).mp upperCentralSeries_two
  have h1 : ¬ Group.nilpotencyClass (CExt c) ≤ 1 := by
    intro h1
    rw [Group.IsNilpotent.nilpotencyClass_le_one_iff] at h1
    obtain ⟨x, y, hxy⟩ := h
    exact hxy (h1.is_comm.comm x y)
  omega

end CExt

/-! ### The groups `Γ_ε` -/

variable (r s : ℕ)

/-- The space `Vˢ` of middle components. -/
abbrev Mid := Fin s → Vec r

/-- The centre `Z = 𝔽₂^{s+1}`, written as `𝔽₂ × 𝔽₂ˢ`: the first coordinate is the trace
coordinate `e₀`. -/
abbrev Zc := K × (Fin s → K)

/-- The base `A = V × Vˢ` of the extension. -/
abbrev Base := Vec r × Mid r s

variable {r s}

/-- `β(u,w) = (∑ᵢ uᵢᵀ Lᵢ w, u₁ᵀw, …, uₛᵀw)`. -/
def β (L : Fin s → Mat r) : Mid r s →ₗ[K] Vec r →ₗ[K] Zc s :=
  LinearMap.mk₂ K (fun u w => (∑ i, u i ⬝ᵥ (L i *ᵥ w), fun i => u i ⬝ᵥ w))
    (fun u u' w => by
      ext <;> simp [add_dotProduct, Finset.sum_add_distrib])
    (fun c u w => by
      ext <;> simp [smul_dotProduct, Finset.mul_sum])
    (fun u w w' => by
      ext <;> simp [dotProduct_add, mulVec_add, Finset.sum_add_distrib])
    (fun c u w => by
      ext <;> simp [dotProduct_smul, mulVec_smul, Finset.mul_sum])

theorem β_apply (L : Fin s → Mat r) (u : Mid r s) (w : Vec r) :
    β L u w = (∑ i, u i ⬝ᵥ (L i *ᵥ w), fun i => u i ⬝ᵥ w) := rfl

variable [NeZero r]

/-- The cocycle `((v,u),(v',u')) ↦ β(u,v') + ε v₁ v'₁ e₀`. -/
def coc (L : Fin s → Mat r) (ε : K) : Base r s →ₗ[K] Base r s →ₗ[K] Zc s :=
  LinearMap.mk₂ K (fun x y => β L x.2 y.1 + (ε * x.1 0 * y.1 0, 0))
    (fun x x' y => by
      simp only [Prod.snd_add, Prod.fst_add, map_add, LinearMap.add_apply, Pi.add_apply]
      ext <;> simp
      ring)
    (fun c x y => by
      simp only [Prod.smul_snd, Prod.smul_fst, map_smul, LinearMap.smul_apply, Pi.smul_apply]
      ext <;> simp
      ring)
    (fun x y y' => by
      simp only [Prod.fst_add, map_add, Pi.add_apply]
      ext <;> simp
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, map_smul, Pi.smul_apply]
      ext <;> simp
      ring)

theorem coc_apply (L : Fin s → Mat r) (ε : K) (x y : Base r s) :
    coc L ε x y = β L x.2 y.1 + (ε * x.1 0 * y.1 0, 0) := rfl

/-- The group `Γ_ε`. -/
abbrev Γ (L : Fin s → Mat r) (ε : K) := CExt (coc L ε)

/-- The projection `π : Γ_ε → V`. -/
def π {L : Fin s → Mat r} {ε : K} (g : Γ L ε) : Vec r := g.a.1

@[simp] theorem π_mul {L : Fin s → Mat r} {ε : K} (g h : Γ L ε) : π (g * h) = π g + π h := rfl
@[simp] theorem π_one {L : Fin s → Mat r} {ε : K} : π (1 : Γ L ε) = 0 := rfl
@[simp] theorem π_inv {L : Fin s → Mat r} {ε : K} (g : Γ L ε) : π g⁻¹ = -π g := rfl

/-- A direct instance; the generic one for `CExt` is slow to find inside products. -/
instance instDecidableEqΓ (L : Fin s → Mat r) (ε : K) : DecidableEq (Γ L ε) :=
  inferInstanceAs (DecidableEq (CExt (coc L ε)))

instance instFintypeΓ (L : Fin s → Mat r) (ε : K) : Fintype (Γ L ε) :=
  inferInstanceAs (Fintype (CExt (coc L ε)))

theorem card_Γ (L : Fin s → Mat r) (ε : K) :
    Fintype.card (Γ L ε) = 2 ^ (r + s * r + (s + 1)) := by
  rw [CExt.card_eq]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

theorem card_Γ_eq (L : Fin s → Mat r) (ε : K) (hs : s = 16) :
    Fintype.card (Γ L ε) = 2 ^ (17 * (r + 1)) := by
  rw [card_Γ, hs]; ring_nf

/-- `e₁`, the first unit vector of `V`. -/
def e₁ : Vec r := Pi.single 0 1

theorem not_commute_Γ [NeZero s] (L : Fin s → Mat r) (ε : K) :
    ∃ x y : Γ L ε, x * y ≠ y * x := by
  refine ⟨⟨(0, Pi.single 0 e₁), 0⟩, ⟨(e₁, 0), 0⟩, ?_⟩
  rw [Ne, CExt.commute_iff]
  intro h
  have h2 := congrArg (fun z : Zc s => z.2 0) h
  simp [coc_apply, β_apply, e₁, dotProduct, Pi.single_apply] at h2

theorem nilpotencyClass_Γ [NeZero s] (L : Fin s → Mat r) (ε : K) :
    Group.nilpotencyClass (Γ L ε) = 2 :=
  CExt.nilpotencyClass_eq_two (not_commute_Γ L ε)

end WLLower
