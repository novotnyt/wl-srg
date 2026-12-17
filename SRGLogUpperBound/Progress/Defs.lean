import SRGLogUpperBound.GeometricCase.Tests
import SRGLogUpperBound.Sparse.Prob

/-! # Lists and weights, Definitions 3.1 and 3.2 of `wl-srg-version5.tex` -/

open Finset
namespace WLUpper
open Geo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- A continuation of the tie `(x, y)` of `crp G S`: a stable refinement of `crp G S` in which
`x` and `y` have the same colour. -/
def IsCont (S : Finset V) (x y : V) (ψ : Setoid V) : Prop :=
  IsStable G ψ ∧ (∀ a b, ψ a b → crp G S a b) ∧ ψ x y

theorem isCont_crp {S : Finset V} {x y : V} (h : crp G S x y) : IsCont G S x y (crp G S) :=
  ⟨isStable_crp S, fun _ _ h => h, h⟩

/-- A continuation after individualising more vertices is a continuation before. -/
theorem IsCont.mono {S S' : Finset V} (hSS' : S ⊆ S') {x y : V} {ψ : Setoid V}
    (h : IsCont G S' x y ψ) : IsCont G S x y ψ :=
  ⟨h.1, fun a b hab => crp_mono hSS' (h.2.1 a b hab), h.2.2⟩

/-! ### Lists and weights (Definition 3.1) -/

variable {O : Type*} [Fintype O] [DecidableEq O]

variable (G) in
/-- `L` is a *list* for the object `u`, for the tie `(x, y)` of `crp G S`: `u ∉ L`, and `L` meets
every test containing `u` in every continuation. -/
def IsList (tests : Setoid V → Finset O → Prop) (S : Finset V) (x y : V) (u : O)
    (L : Finset O) : Prop :=
  u ∉ L ∧ ∀ ψ, IsCont G S x y ψ → ∀ T, tests ψ T → u ∈ T → (L ∩ T).Nonempty

variable (G) in
/-- The length of a shortest list. -/
noncomputable def minLen (tests : Setoid V → Finset O → Prop) (S : Finset V) (x y : V)
    (u : O) : ℕ :=
  sInf {k | ∃ L, IsList G tests S x y u L ∧ L.card = k}

open Classical in
variable (G) in
/-- The *weight* `a_u` of an object: `1/|L|` for a shortest list `L`, and `0` if there is none. -/
noncomputable def listWeight (tests : Setoid V → Finset O → Prop) (S : Finset V) (x y : V) (u : O) : ℝ :=
  if ∃ L, IsList G tests S x y u L then 1 / (minLen G tests S x y u : ℝ) else 0

variable (G) in
/-- The *weight* `W` of the tie `(x, y)`: the sum of the weights of the tracked objects. -/
noncomputable def tieWt (tests : Setoid V → Finset O → Prop) (R : Finset O) (S : Finset V)
    (x y : V) : ℝ :=
  ∑ u ∈ R, listWeight G tests S x y u

variable {tests : Setoid V → Finset O → Prop} {S S' : Finset V} {x y : V} {u : O}
  {L : Finset O}

omit [Fintype O] in
/-- Lists remain lists after individualising more vertices. -/
theorem IsList.mono (hSS' : S ⊆ S') (hL : IsList G tests S x y u L) :
    IsList G tests S' x y u L :=
  ⟨hL.1, fun ψ hψ => hL.2 ψ (hψ.mono hSS')⟩

/-- Lists are nonempty, as long as the tie exists and `univ` is a test. -/
theorem IsList.card_pos (htests : ∀ ψ, tests ψ univ) (hxy : crp G S x y)
    (hL : IsList G tests S x y u L) : 0 < L.card := by
  obtain ⟨z, hz⟩ := hL.2 _ (isCont_crp hxy) univ (htests _) (mem_univ u)
  exact Finset.card_pos.2 ⟨z, (mem_inter.1 hz).1⟩

theorem wt_nonneg : 0 ≤ listWeight G tests S x y u := by
  unfold listWeight
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype O] in
theorem minLen_spec (h : ∃ L, IsList G tests S x y u L) :
    ∃ L, IsList G tests S x y u L ∧ L.card = minLen G tests S x y u := by
  obtain ⟨L, hL⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ L, IsList G tests S x y u L ∧ L.card = k}) ⟨_, L, hL, rfl⟩

omit [Fintype O] in
theorem minLen_le (hL : IsList G tests S x y u L) : minLen G tests S x y u ≤ L.card :=
  Nat.sInf_le ⟨L, hL, rfl⟩

/-- `1/|L| ≤ a_u` for every list `L` (as long as the tie exists and `univ` is a test). -/
theorem one_div_card_le_wt (htests : ∀ ψ, tests ψ univ) (hxy : crp G S x y)
    (hL : IsList G tests S x y u L) : 1 / (L.card : ℝ) ≤ listWeight G tests S x y u := by
  have hex : ∃ L, IsList G tests S x y u L := ⟨L, hL⟩
  unfold listWeight
  rw [ite_eq_left hex]
  obtain ⟨L', hL', hc⟩ := minLen_spec hex
  have hpos' : 0 < minLen G tests S x y u := hc ▸ IsList.card_pos htests hxy hL'
  exact one_div_le_one_div_of_le (by exact_mod_cast hpos') (by exact_mod_cast minLen_le hL)

/-- If `a_u > 0`, there is a list of length `1 / a_u`. -/
theorem exists_list_of_wt_pos (h : 0 < listWeight G tests S x y u) :
    ∃ L, IsList G tests S x y u L ∧ 0 < L.card ∧ listWeight G tests S x y u = 1 / (L.card : ℝ) := by
  unfold listWeight at h ⊢
  split_ifs at h ⊢ with hex
  · obtain ⟨L, hL, hc⟩ := minLen_spec hex
    refine ⟨L, hL, ?_, by rw [hc]⟩
    rw [hc]
    rcases Nat.eq_zero_or_pos (minLen G tests S x y u) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero] at h; exact absurd h (lt_irrefl 0)
    · exact hpos
  · exact absurd h (lt_irrefl 0)

theorem listWeight_le_one : listWeight G tests S x y u ≤ 1 := by
  rcases (wt_nonneg (G := G) (tests := tests) (S := S) (x := x) (y := y) (u := u)).lt_or_eq
    with h | h
  · obtain ⟨L, hL, hpos, he⟩ := exists_list_of_wt_pos h
    rw [he]
    exact div_le_one_of_le₀ (by exact_mod_cast hpos) (Nat.cast_nonneg _)
  · rw [← h]; exact zero_le_one

/-- Weights never decrease while the tie survives (lists remain lists). -/
theorem wt_mono (htests : ∀ ψ, tests ψ univ) (hSS' : S ⊆ S') (hxy : crp G S' x y) :
    listWeight G tests S x y u ≤ listWeight G tests S' x y u := by
  rcases (wt_nonneg (G := G) (tests := tests) (S := S) (x := x) (y := y) (u := u)).lt_or_eq
    with h | h
  · obtain ⟨L, hL, -, he⟩ := exists_list_of_wt_pos h
    rw [he]
    exact one_div_card_le_wt htests hxy (hL.mono hSS')
  · rw [← h]; exact wt_nonneg

theorem tieWt_nonneg {R : Finset O} : 0 ≤ tieWt G tests R S x y :=
  sum_nonneg fun _ _ => wt_nonneg

theorem tieWt_le_card {R : Finset O} : tieWt G tests R S x y ≤ R.card := by
  unfold tieWt
  calc ∑ u ∈ R, listWeight G tests S x y u ≤ ∑ _u ∈ R, (1 : ℝ) :=
        sum_le_sum fun _ _ => listWeight_le_one
    _ = R.card := by simp

theorem tieWt_mono {R : Finset O} (htests : ∀ ψ, tests ψ univ) (hSS' : S ⊆ S')
    (hxy : crp G S' x y) : tieWt G tests R S x y ≤ tieWt G tests R S' x y :=
  sum_le_sum fun _ _ => wt_mono htests hSS' hxy

/-! ### The list rules (Definition 3.2) -/

variable (G) in
/-- A trial `(D, ent)` (outcomes `ω` with probabilities `D.w ω` and individualised vertices
`ent ω`) with labels `ρ` and relations `Γ` *obeys the list rules* with the constant `Dn`. The
rules are required for every tie of every partition `crp G S` that survives the trial. -/
structure ListRules (tests : Setoid V → Finset O → Prop) {Ω : Type*} [Fintype Ω] (D : FDist Ω)
    (ent : Ω → Finset V) (ρ : Ω → O → ℝ) (Γ : Ω → O → Finset O) (Dn : ℕ) : Prop where
  nonneg : ∀ ω u, 0 ≤ ρ ω u
  symm : ∀ ω u v, v ∈ Γ ω u → u ∈ Γ ω v
  self_mem : ∀ ω u, (Γ ω u).Nonempty → u ∈ Γ ω u
  card_le : ∀ ω u, (Γ ω u).card ≤ Dn
  /-- **Restriction.** -/
  restrict : ∀ ω, 0 < D.w ω → ∀ (S : Finset V) (x y : V), x ≠ y → crp G (S ∪ ent ω) x y →
    ∀ u L, IsList G tests S x y u L → 0 < ρ ω u →
      IsList G tests (S ∪ ent ω) x y u (L.filter fun v => ρ ω v = ρ ω u)
  /-- **Transfer.** -/
  transfer : ∀ ω, 0 < D.w ω → ∀ (S : Finset V) (x y : V), x ≠ y → crp G (S ∪ ent ω) x y →
    ∀ u L, IsList G tests S x y u L → ∀ w ∈ Γ ω u, w ∉ L.biUnion (Γ ω) →
      IsList G tests (S ∪ ent ω) x y w (L.biUnion (Γ ω))

end WLUpper
