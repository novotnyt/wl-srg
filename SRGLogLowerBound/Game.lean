/-
# The bijective pebble game and Duplicator's strategy (Section 8.4)

The game itself (`WL.DuplicatorWins k G H`: Duplicator has a winning strategy in the bijective
`k`-pebble game on `G` and `H`) is defined in `WL.PebbleGame`.

The main result `duplicator_wins` is Duplicator's winning strategy from the proof of Theorem 1.2
in Section 8.4. The invariant `Good` asks for a subspace `H` containing the projections of all
pebbled cells (not necessarily their span). In each round (`Good.step`) Duplicator uses, on the
block `(v, w)`, the span of `v`, `w` and the projections of the other `k` pebble pairs, which
has dimension at most `2(k+1)`.
-/
import WL.PebbleGame
import SRGLogLowerBound.Section
import SRGLogLowerBound.LatinSquare

open Matrix Module

namespace WLLower

/-! ### Duplicator's invariant -/

variable {r s : ℕ} [NeZero r]

/-- Duplicator's invariant: all pebbled cells lie in `π₀⁻¹(H)²` for a subspace `H` carrying a
consistent tuple `F` and a section `a` with middle part `F`, and the partner of each pebbled cell
is its image under `Φ = Φ_{F,a}`. -/
def Good (L : Fin s → Mat r) {k : ℕ}
    (p : WL.Position k (Γ L 0 × Γ L 0) (Γ L 1 × Γ L 1)) : Prop :=
  ∃ (H : Submodule K (Vec r)) (F : Fin s → Mat r) (a : Vec r → Zc s),
    Consistent L H F ∧ IsSection L H F a ∧
    ∀ i x, p i = some x → π x.1.1 ∈ H ∧ π x.1.2 ∈ H ∧ x.2 = (Φ L F a x.1.1, Φ L F a x.1.2)

variable {L : Fin s → Mat r}

theorem good_empty (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L) {k : ℕ} :
    Good L (k := k) (fun _ => none) :=
  ⟨⊥, 0, 0, consistent_bot hL hexp, isSection_bot L 0, fun _ _ h => by simp at h⟩

theorem Good.isPartialIso {k : ℕ} {p : WL.Position k (Γ L 0 × Γ L 0) (Γ L 1 × Γ L 1)}
    (hp : Good L p) : WL.IsPartialIso (LS (Γ L 0)) (LS (Γ L 1)) p := by
  obtain ⟨H, F, a, -, ha, hpeb⟩ := hp
  intro i j x y hx hy
  obtain ⟨hx1, hx2, hxe⟩ := hpeb i x hx
  obtain ⟨hy1, hy2, hye⟩ := hpeb j y hy
  have hinj := Φ_injective (L := L) F a
  rw [hxe, hye]
  constructor
  · simp only [Prod.mk.injEq, hinj.eq_iff]
    constructor
    · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · simp only [LS_adj, ne_eq, Prod.mk.injEq, hinj.eq_iff]
    rw [← Φ_mul ha hx1 hx2, ← Φ_mul ha hy1 hy2, hinj.eq_iff]
    constructor
    · rintro ⟨hne, h⟩; exact ⟨fun h' => hne (Prod.ext h'.1 h'.2), h⟩
    · rintro ⟨hne, h⟩; exact ⟨fun h' => hne ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩, h⟩

/-- One round of the game: after Spoiler picks up pebble pair `i`, Duplicator has a bijection
such that the invariant holds wherever Spoiler places the pair. -/
theorem Good.step (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L) (hr : 2 ≤ r) {k : ℕ}
    (hsmall : 8 * (s + 1) * (2 * (k + 1)) ≤ r)
    {p : WL.Position (k + 1) (Γ L 0 × Γ L 0) (Γ L 1 × Γ L 1)} (hp : Good L p) (i : Fin (k + 1)) :
    ∃ f : (Γ L 0 × Γ L 0) ≃ (Γ L 1 × Γ L 1),
      ∀ x, Good L (Function.update p i (some (x, f x))) := by
  classical
  obtain ⟨H, F, a, hF, ha, hpeb⟩ := hp
  -- the subspace spanned by the projections of the pebbles other than `i`
  let vecs : Fin k × Bool → Vec r := fun jb =>
    match p (i.succAbove jb.1) with
    | none => 0
    | some x => if jb.2 then π x.1.1 else π x.1.2
  let H₀ := Submodule.span K (Set.range vecs)
  have hH₀H : H₀ ≤ H := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, b⟩, rfl⟩
    rcases hpj : p (i.succAbove j) with _ | x
    · simp [vecs, hpj, H.zero_mem]
    · obtain ⟨h1, h2, -⟩ := hpeb _ x hpj
      cases b <;> simp [vecs, hpj, h1, h2]
  have hmemH₀ : ∀ j, j ≠ i → ∀ x, p j = some x → π x.1.1 ∈ H₀ ∧ π x.1.2 ∈ H₀ := by
    intro j hj x hx
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    refine ⟨Submodule.subset_span ⟨(j', true), ?_⟩, Submodule.subset_span ⟨(j', false), ?_⟩⟩
    · simp [vecs, hx]
    · simp [vecs, hx]
  -- the subspace for the block `(v,w)`
  let Hvw : Vec r → Vec r → Submodule K (Vec r) := fun v w =>
    Submodule.span K (Set.range (Sum.elim vecs ![v, w]))
  have hH₀le : ∀ v w, H₀ ≤ Hvw v w := fun v w =>
    Submodule.span_mono (by rintro _ ⟨jb, rfl⟩; exact ⟨Sum.inl jb, rfl⟩)
  have hvmem : ∀ v w, v ∈ Hvw v w := fun v w => Submodule.subset_span ⟨Sum.inr 0, rfl⟩
  have hwmem : ∀ v w, w ∈ Hvw v w := fun v w => Submodule.subset_span ⟨Sum.inr 1, rfl⟩
  have hdim : ∀ v w, 8 * (s + 1) * finrank K (Hvw v w) ≤ r := by
    intro v w
    have h1 := finrank_span_range_le (Sum.elim vecs ![v, w])
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    calc 8 * (s + 1) * finrank K (Hvw v w) ≤ 8 * (s + 1) * (k * 2 + 2) :=
          Nat.mul_le_mul_left _ h1
      _ = 8 * (s + 1) * (2 * (k + 1)) := by ring
      _ ≤ r := hsmall
  -- extend `F` and `a` to every block
  have hext : ∀ v w, ∃ F' : Fin s → Mat r, ∃ a' : Vec r → Zc s,
      Consistent L (Hvw v w) F' ∧ IsSection L (Hvw v w) F' a' ∧
      (∀ j, ∀ u ∈ H₀, F' j *ᵥ u = F j *ᵥ u) ∧ ∀ u ∈ H₀, a' u = a u := by
    intro v w
    obtain ⟨F', hF', hFF'⟩ := Consistent.extend hL hexp (hH₀le v w) (hdim v w) (hF.mono hH₀H)
    obtain ⟨a', ha', haa'⟩ := IsSection.extend (hH₀le v w)
      (fun u hu => hF'.CF_self hL hr hu) hFF' (ha.mono hH₀H)
    exact ⟨F', a', hF', ha', hFF', haa'⟩
  choose F' a' hF' ha' hFF' haa' using hext
  -- Duplicator's bijection, block by block
  let f : (Γ L 0 × Γ L 0) → (Γ L 1 × Γ L 1) := fun x =>
    (Φ L (F' (π x.1) (π x.2)) (a' (π x.1) (π x.2)) x.1,
     Φ L (F' (π x.1) (π x.2)) (a' (π x.1) (π x.2)) x.2)
  let g : (Γ L 1 × Γ L 1) → (Γ L 0 × Γ L 0) := fun y =>
    (Φinv L (F' (π y.1) (π y.2)) (a' (π y.1) (π y.2)) y.1,
     Φinv L (F' (π y.1) (π y.2)) (a' (π y.1) (π y.2)) y.2)
  let e : (Γ L 0 × Γ L 0) ≃ (Γ L 1 × Γ L 1) :=
    { toFun := f
      invFun := g
      left_inv := fun x => by simp only [f, g, π_Φ, Φinv_Φ, Prod.mk.eta]
      right_inv := fun y => by simp only [f, g, π_Φinv, Φ_Φinv, Prod.mk.eta] }
  refine ⟨e, fun x => ?_⟩
  set v := π x.1
  set w := π x.2
  refine ⟨Hvw v w, F' v w, a' v w, hF' v w, ha' v w, fun j y hy => ?_⟩
  by_cases hji : j = i
  · rw [hji, Function.update_self] at hy
    obtain rfl := Option.some.inj hy
    exact ⟨hvmem v w, hwmem v w, rfl⟩
  · rw [Function.update_of_ne hji] at hy
    obtain ⟨h1, h2⟩ := hmemH₀ j hji y hy
    obtain ⟨-, -, hye⟩ := hpeb j y hy
    refine ⟨hH₀le v w h1, hH₀le v w h2, ?_⟩
    rw [hye, Φ_congr (fun j' => hFF' v w j' _ h1) (haa' v w _ h1),
      Φ_congr (fun j' => hFF' v w j' _ h2) (haa' v w _ h2)]

/-- **Duplicator wins** the bijective `(k+1)`-pebble game on `LS(Γ₀)` and `LS(Γ₁)` as soon as
`8(s+1)·2(k+1) ≤ r` (for `s = 16`: `r ≥ 272(k+1)`). -/
theorem duplicator_wins (hL : ∀ i, (L i)ᵀ = L i) (hexp : Expanding L) (hr : 2 ≤ r) (k : ℕ)
    (hsmall : 8 * (s + 1) * (2 * (k + 1)) ≤ r) :
    WL.DuplicatorWins (k + 1) (LS (Γ L 0)) (LS (Γ L 1)) :=
  ⟨{p | Good L p}, good_empty hL hexp, fun _ hp => Good.isPartialIso hp,
    fun _ hp i => Good.step hL hexp hr hsmall hp i⟩

end WLLower
