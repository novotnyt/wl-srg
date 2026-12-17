/-
# Fact (L2): the Latin square graph determines the group

For finite groups of order at least `5`, `LS Γ ≅ LS Γ'` implies `Γ ≅ Γ'` (cited in the paper from
[BCPS22, Prop. 2.4, Thm. 2.5]). We prove it directly.

* `IsNet3.clique_subset_line`: in a three-net, a clique with at least `5` points lies on a line.
  (Points of the clique other than a fixed point `a` lie on the three lines through `a`; if two of
  these lines are used, every line through `a` carries at most one further point.)
* `IsNet3.exists_image_line`, `IsNet3.exists_coord_perm`: hence, if `q ≥ 5`, a graph isomorphism
  maps lines onto lines, and there are a permutation `τ` of the three parallel classes and
  bijections `αᵢ` with `c'_{τ i}(φ x) = αᵢ(cᵢ x)`.
* `nonempty_mulEquiv_of_isotopy`, `nonempty_mulEquiv_of_anti_isotopy`: Albert's theorem — isotopic
  groups are isomorphic (and so are groups that are isotopic up to reversing the product).
* `nonempty_mulEquiv_of_LS_iso`: the six possible permutations `τ` of row, column and entry each
  give an isotopy, possibly after inverting a coordinate or reversing the product.
-/
import SRGLogLowerBound.LatinSquare

open Finset Function

namespace WLLower

/-! ### Lines of a three-net -/

section Net

variable {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
  {c : Fin 3 → X → Q}

/-- The line of class `i` through `x`. -/
def line (c : Fin 3 → X → Q) (i : Fin 3) (x : X) : Finset X :=
  univ.filter fun y => c i y = c i x

omit [DecidableEq X] [Fintype Q] in
@[simp] theorem mem_line {i : Fin 3} {x y : X} : y ∈ line c i x ↔ c i y = c i x := by
  simp [line]

omit [DecidableEq X] [Fintype Q] in
theorem line_eq_line_iff {i : Fin 3} {x y : X} : line c i x = line c i y ↔ c i x = c i y := by
  constructor
  · intro h
    have : x ∈ line c i y := h ▸ (mem_line.2 rfl)
    exact mem_line.1 this
  · intro h
    ext z
    simp [h]

/-- For three distinct classes, the third one is determined. -/
theorem fin3_third {i j m m' : Fin 3} (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) (hm'i : m' ≠ i)
    (hm'j : m' ≠ j) : m = m' := by
  revert i j m m'; decide

namespace IsNet3

variable (hc : IsNet3 c)
include hc

omit [DecidableEq X] in
theorem card_line' (i : Fin 3) (x : X) : (line c i x).card = Fintype.card Q :=
  hc.card_line i (c i x)

omit [DecidableEq X] in
/-- Lines of different classes are different (as soon as lines have two points). -/
theorem line_ne_line (hq : 2 ≤ Fintype.card Q) {i j : Fin 3} (hij : i ≠ j) (x y : X) :
    line c i x ≠ line c j y := by
  intro h
  have h2 : 1 < (line c i x).card := by rw [hc.card_line']; omega
  obtain ⟨z, hz, z', hz', hzz'⟩ := one_lt_card.1 h2
  have hzj : z ∈ line c j y := h ▸ hz
  have hz'j : z' ∈ line c j y := h ▸ hz'
  rw [mem_line] at hz hz' hzj hz'j
  exact hzz' (hc.eq_of_coord hij (hz.trans hz'.symm) (hzj.trans hz'j.symm))

omit [Fintype Q] in
/-- **Cliques of size at least `5` lie on a line.** -/
theorem clique_subset_line {K : Finset X} (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ i, c i x = c i y)
    (h5 : 5 ≤ K.card) {a : X} (ha : a ∈ K) : ∃ i, ∀ y ∈ K, c i y = c i a := by
  -- two points on different lines through `a` force uniqueness on the first line
  have key : ∀ i j, i ≠ j → ∀ y ∈ K, ∀ z ∈ K, ∀ y' ∈ K, y ≠ a → z ≠ a → y' ≠ a →
      c i y = c i a → c j z = c j a → c i y' = c i a → y' = y := by
    intro i j hij y hy z hz y' hy' hya hza hy'a hyi hzj hy'i
    have hyz : y ≠ z := by
      rintro rfl; exact hza (hc.eq_of_coord hij hyi hzj)
    have hy'z : y' ≠ z := by
      rintro rfl; exact hza (hc.eq_of_coord hij hy'i hzj)
    obtain ⟨m, hm⟩ := hK y hy z hz hyz
    obtain ⟨m', hm'⟩ := hK y' hy' z hz hy'z
    have hmi : m ≠ i := by
      rintro rfl; exact hza (hc.eq_of_coord hij (hm.symm.trans hyi) hzj)
    have hmj : m ≠ j := by
      rintro rfl; exact hya (hc.eq_of_coord hij hyi (hm.trans hzj))
    have hm'i : m' ≠ i := by
      rintro rfl; exact hza (hc.eq_of_coord hij (hm'.symm.trans hy'i) hzj)
    have hm'j : m' ≠ j := by
      rintro rfl; exact hy'a (hc.eq_of_coord hij hy'i (hm'.trans hzj))
    obtain rfl := fin3_third hij hmi hmj hm'i hm'j
    exact hc.eq_of_coord (Ne.symm hmi) (hy'i.trans hyi.symm) (hm'.trans hm.symm)
  have hcl : ∀ y ∈ K, y ≠ a → ∃ i, c i y = c i a := fun y hy hya => hK y hy a ha hya
  by_contra hcon
  push Not at hcon
  obtain ⟨y₀, hy₀, hy₀a⟩ := exists_mem_ne (by omega : 1 < K.card) a
  obtain ⟨i, hi⟩ := hcl y₀ hy₀ hy₀a
  obtain ⟨z, hz, hzi⟩ := hcon i
  have hza : z ≠ a := by rintro rfl; exact hzi rfl
  obtain ⟨j, hj⟩ := hcl z hz hza
  have hij : i ≠ j := by rintro rfl; exact hzi hj
  have h1 : (K \ {a, y₀, z}).card ≤ 1 := by
    rw [card_le_one]
    intro w hw w' hw'
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hw hw'
    obtain ⟨hw, hwa, hwy, hwz⟩ := hw
    obtain ⟨hw', hw'a, hw'y, hw'z⟩ := hw'
    obtain ⟨m, hm⟩ := hcl w hw hwa
    obtain ⟨m', hm'⟩ := hcl w' hw' hw'a
    have hmi : m ≠ i := by
      rintro rfl; exact hwy (key m j hij y₀ hy₀ z hz w hw hy₀a hza hwa hi hj hm)
    have hmj : m ≠ j := by
      rintro rfl; exact hwz (key m i hij.symm z hz y₀ hy₀ w hw hza hy₀a hwa hj hi hm)
    have hm'i : m' ≠ i := by
      rintro rfl; exact hw'y (key m' j hij y₀ hy₀ z hz w' hw' hy₀a hza hw'a hi hj hm')
    have hm'j : m' ≠ j := by
      rintro rfl; exact hw'z (key m' i hij.symm z hz y₀ hy₀ w' hw' hza hy₀a hw'a hj hi hm')
    obtain rfl := fin3_third hij hmi hmj hm'i hm'j
    exact (key m i hmi w hw y₀ hy₀ w' hw' hwa hy₀a hw'a hm hi hm').symm
  have h2 := card_le_card_sdiff_add_card (s := K) (t := {a, y₀, z})
  have h3 : ({a, y₀, z} : Finset X).card ≤ 3 := card_le_three
  omega

end IsNet3

/-! ### Isomorphisms of net graphs permute the parallel classes -/

variable {X' Q' : Type*} [Fintype X'] [DecidableEq X'] [Fintype Q'] [DecidableEq Q']
  {c' : Fin 3 → X' → Q'}

namespace IsNet3

variable (hc : IsNet3 c) (hc' : IsNet3 c') {G : SimpleGraph X} {G' : SimpleGraph X'}
  (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, c i x = c i y)
  (hG' : ∀ x y, G'.Adj x y ↔ x ≠ y ∧ ∃ i, c' i x = c' i y) (φ : G ≃g G')
  (hq : 5 ≤ Fintype.card Q)
include hc hc' hG hG' φ hq

omit hG hG' hq in
omit [DecidableEq X] [DecidableEq Q] [DecidableEq X'] [DecidableEq Q'] in
theorem card_eq_card : Fintype.card Q' = Fintype.card Q := by
  have h := Fintype.card_congr φ.toEquiv
  rw [hc.card_eq, hc'.card_eq] at h
  exact (Nat.pow_left_injective (by norm_num) h).symm

omit [DecidableEq X] in
/-- The image of a line is a line. -/
theorem exists_image_line (i : Fin 3) (x : X) :
    ∃ j, (line c i x).image φ = line c' j (φ x) := by
  have hcard : ((line c i x).image φ).card = Fintype.card Q := by
    rw [card_image_of_injective _ φ.injective, hc.card_line']
  obtain ⟨j, hj⟩ := hc'.clique_subset_line (K := (line c i x).image φ)
    (fun p hp p' hp' hpp' => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hp'
      have hadj : G.Adj y y' := (hG y y').2 ⟨fun h => hpp' (by rw [h]),
        i, (mem_line.1 hy).trans (mem_line.1 hy').symm⟩
      exact ((hG' _ _).1 (φ.map_adj_iff.2 hadj)).2)
    (by omega) (mem_image_of_mem _ (mem_line.2 rfl))
  refine ⟨j, eq_of_subset_of_card_le (fun p hp => mem_line.2 (hj p hp)) ?_⟩
  rw [hc'.card_line', hcard, hc.card_eq_card hc' φ]

omit [DecidableEq X] in
/-- There are a permutation `τ` of the classes and bijections `αᵢ : Q → Q'` with
`c'_{τ i}(φ x) = αᵢ(cᵢ x)`. -/
theorem exists_coord_perm :
    ∃ τ : Fin 3 → Fin 3, Injective τ ∧ ∃ α : Fin 3 → Q → Q', (∀ i, Bijective (α i)) ∧
      ∀ i x, c' (τ i) (φ x) = α i (c i x) := by
  classical
  have hqq := hc.card_eq_card hc' φ
  have hq2 : 2 ≤ Fintype.card Q' := by omega
  have hX : Nonempty X := by
    rw [← Fintype.card_pos_iff, hc.card_eq]; positivity
  obtain ⟨x₀⟩ := hX
  choose J hJ using hc.exists_image_line hc' hG hG' φ hq
  -- the class of the image does not depend on the line
  have hJ' : ∀ i x, (line c i x).image φ = line c' (J i x₀) (φ x) := by
    intro i x
    by_cases hjj : J i x₀ = J i x
    · rw [hjj, hJ]
    exfalso
    obtain ⟨p', hp'1, hp'2⟩ := hc'.exists_coord hjj (c' (J i x₀) (φ x₀)) (c' (J i x) (φ x))
    have h1 : p' ∈ (line c i x₀).image φ := by rw [hJ]; exact mem_line.2 hp'1
    have h2 : p' ∈ (line c i x).image φ := by rw [hJ]; exact mem_line.2 hp'2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
    obtain ⟨p₂, hp₂, hpp⟩ := mem_image.1 h2
    obtain rfl := φ.injective hpp
    have hl : line c i x₀ = line c i x :=
      line_eq_line_iff.2 ((mem_line.1 hp).symm.trans (mem_line.1 hp₂))
    have := (hJ i x₀).symm.trans ((congrArg (fun s => s.image φ) hl).trans (hJ i x))
    exact hc'.line_ne_line hq2 hjj _ _ this
  set τ := fun i => J i x₀ with hτ
  have hτinj : Injective τ := by
    intro i i' h
    by_contra hii
    have : (line c i x₀).image φ = (line c i' x₀).image φ := by
      rw [hJ' i x₀, hJ' i' x₀]; exact congrArg (fun j => line c' j (φ x₀)) h
    exact hc.line_ne_line (by omega) hii _ _ (image_injective φ.injective this)
  have hiff : ∀ i x y, c' (τ i) (φ y) = c' (τ i) (φ x) ↔ c i y = c i x := by
    intro i x y
    rw [← mem_line (c := c'), ← hJ' i x, ← mem_line (c := c)]
    exact ⟨fun h => by
      obtain ⟨y', hy', hyy'⟩ := mem_image.1 h
      rwa [← φ.injective hyy'], fun h => mem_image_of_mem _ h⟩
  -- a point on every line
  have hpt : ∀ i a, ∃ x, c i x = a := fun i a => by
    obtain ⟨x, hx, -⟩ := hc.exists_coord (i := i) (j := i + 1) (by fin_cases i <;> decide) a a
    exact ⟨x, hx⟩
  choose pt hpt using hpt
  refine ⟨τ, hτinj, fun i a => c' (τ i) (φ (pt i a)), fun i => ?_, fun i x => ?_⟩
  · have hinj : Injective fun a => c' (τ i) (φ (pt i a)) := by
      intro a b h
      have := (hiff i (pt i b) (pt i a)).1 h
      rwa [hpt, hpt] at this
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hqq.symm⟩
  · exact (hiff i _ _).2 (hpt i _).symm

end IsNet3

end Net

/-! ### Albert's theorem -/

section Albert

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- **Albert's theorem.** Isotopic groups are isomorphic: if `f x * g y = h (x * y)` with `h`
bijective, then `x ↦ (h 1)⁻¹ * h x` is an isomorphism. -/
theorem nonempty_mulEquiv_of_isotopy (f g h : Γ → Γ') (hh : Bijective h)
    (H : ∀ x y, f x * g y = h (x * y)) : Nonempty (Γ ≃* Γ') := by
  have hf : ∀ x, f x = h x * (g 1)⁻¹ := fun x => by
    have := H x 1
    rw [mul_one] at this
    rw [← this, mul_inv_cancel_right]
  have hg : ∀ y, g y = (f 1)⁻¹ * h y := fun y => by
    have := H 1 y
    rw [one_mul] at this
    rw [← this, inv_mul_cancel_left]
  have h1 : f 1 * g 1 = h 1 := by rw [H, one_mul]
  have key : ∀ x y, h (x * y) = h x * (h 1)⁻¹ * h y := by
    intro x y
    rw [← H, hf x, hg y, ← h1]
    group
  let ψ : Γ →* Γ' := MonoidHom.mk' (fun x => (h 1)⁻¹ * h x) fun x y => by
    simp only [key]
    group
  exact ⟨MulEquiv.ofBijective ψ ((Group.mulLeft_bijective _).comp hh)⟩

/-- Albert's theorem for a reversed product: if `f x * g y = h (y * x)` with `h` bijective, then
`Γ ≅ Γ'`. -/
theorem nonempty_mulEquiv_of_anti_isotopy (f g h : Γ → Γ') (hh : Bijective h)
    (H : ∀ x y, f x * g y = h (y * x)) : Nonempty (Γ ≃* Γ') := by
  refine nonempty_mulEquiv_of_isotopy (fun y => (g y)⁻¹) (fun x => (f x)⁻¹) (fun z => (h z)⁻¹)
    ((inv_involutive.bijective).comp hh) fun y x => ?_
  rw [← H, mul_inv_rev]

end Albert

/-! ### Fact (L2) -/

/-- **(L2).** For finite groups of order at least `5`, isomorphic Latin square graphs come from
isomorphic groups. -/
theorem nonempty_mulEquiv_of_LS_iso {Γ Γ' : Type*} [Group Γ] [Group Γ'] [Fintype Γ] [Fintype Γ']
    [DecidableEq Γ] [DecidableEq Γ'] (h5 : 5 ≤ Fintype.card Γ) (φ : LS Γ ≃g LS Γ') :
    Nonempty (Γ ≃* Γ') := by
  obtain ⟨τ, hτ, α, hα, hc⟩ := isNet3_lsCoord.exists_coord_perm isNet3_lsCoord
    (fun _ _ => LS_adj_iff) (fun _ _ => LS_adj_iff) φ h5
  have e0 := fun a b => hc 0 (a, b)
  have e1 := fun a b => hc 1 (a, b)
  have e2 := fun a b => hc 2 (a, b)
  obtain ⟨t0, ht0⟩ : ∃ t, τ 0 = t := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, τ 1 = t := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, τ 2 = t := ⟨_, rfl⟩
  have h01 : t0 ≠ t1 := by rw [← ht0, ← ht1]; exact hτ.ne (by decide)
  have h02 : t0 ≠ t2 := by rw [← ht0, ← ht2]; exact hτ.ne (by decide)
  have h12 : t1 ≠ t2 := by rw [← ht1, ← ht2]; exact hτ.ne (by decide)
  simp only [ht0, ht1, ht2] at e0 e1 e2
  fin_cases t0 <;> fin_cases t1 <;> fin_cases t2 <;> simp at h01 h02 h12 <;>
    simp [lsCoord] at e0 e1 e2
  -- τ = (0, 1, 2): `α₀ a * α₁ b = α₂ (a b)`
  · exact nonempty_mulEquiv_of_isotopy (α 0) (α 1) (α 2) (hα 2) fun a b => by
      rw [← e0 a b, ← e1 a b, e2]
  -- τ = (0, 2, 1): `α₀ a * α₂ (a b) = α₁ b`
  · exact nonempty_mulEquiv_of_isotopy (fun x => α 0 x⁻¹) (α 2) (α 1) (hα 1) fun x y => by
      have h0 := e0 x⁻¹ (x * y)
      have h1 := e1 x⁻¹ (x * y)
      have h2 := e2 x⁻¹ (x * y)
      rw [inv_mul_cancel_left] at h2
      rw [← h0, ← h2, h1]
  -- τ = (1, 0, 2): `α₁ b * α₀ a = α₂ (a b)`
  · exact nonempty_mulEquiv_of_anti_isotopy (α 1) (α 0) (α 2) (hα 2) fun x y => by
      rw [← e1 y x, ← e0 y x, e2]
  -- τ = (1, 2, 0): `α₂ (a b) * α₀ a = α₁ b`
  · exact nonempty_mulEquiv_of_anti_isotopy (α 2) (fun y => α 0 y⁻¹) (α 1) (hα 1) fun x y => by
      have h0 := e0 y⁻¹ (y * x)
      have h1 := e1 y⁻¹ (y * x)
      have h2 := e2 y⁻¹ (y * x)
      rw [inv_mul_cancel_left] at h2
      rw [← h2, ← h0, h1]
  -- τ = (2, 0, 1): `α₁ b * α₂ (a b) = α₀ a`
  · exact nonempty_mulEquiv_of_anti_isotopy (fun x => α 1 x⁻¹) (α 2) (α 0) (hα 0) fun x y => by
      have h0 := e0 (y * x) x⁻¹
      have h1 := e1 (y * x) x⁻¹
      have h2 := e2 (y * x) x⁻¹
      rw [mul_inv_cancel_right] at h2
      rw [← h1, ← h2, h0]
  -- τ = (2, 1, 0): `α₂ (a b) * α₁ b = α₀ a`
  · exact nonempty_mulEquiv_of_isotopy (α 2) (fun y => α 1 y⁻¹) (α 0) (hα 0) fun x y => by
      have h0 := e0 (x * y) y⁻¹
      have h1 := e1 (x * y) y⁻¹
      have h2 := e2 (x * y) y⁻¹
      rw [mul_inv_cancel_right] at h2
      rw [← h2, ← h1, h0]

end WLLower
