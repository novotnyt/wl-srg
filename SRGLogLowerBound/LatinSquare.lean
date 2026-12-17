/-
# Latin square graphs and fact (L1)

`LS Γ` has vertex set `Γ × Γ`; distinct cells `(a,b)`, `(c,e)` are adjacent if `a = c`, `b = e`
or `ab = ce`. We prove (L1): for a finite group of order `q`, `LS Γ` is strongly regular with
parameters `(q², 3(q-1), q, 6)`.

The proof goes through *three-nets*: three coordinate functions `c₀, c₁, c₂ : X → Q` any two of
which form a bijection `X ≃ Q × Q` (`IsNet3`). Two distinct points are adjacent if they agree in
some coordinate. For `LS Γ` the coordinates are row, column and entry, `(a, b) ↦ a, b, ab`.
-/
import Mathlib

open Finset

namespace WLLower

/-! ### Three-nets -/

section Net

variable {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
  {c : Fin 3 → X → Q}

/-- Three coordinates any two of which determine a point, and every pair of values occurs: the
point set of a net with three parallel classes. -/
def IsNet3 (c : Fin 3 → X → Q) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective fun x => (c i x, c j x)

/-- The points agreeing with `x` in coordinate `i` and with `y` in coordinate `j`, other than `x`
and `y`. -/
def netT (c : Fin 3 → X → Q) (x y : X) (i j : Fin 3) : Finset X :=
  univ.filter fun w => w ≠ x ∧ w ≠ y ∧ c i w = c i x ∧ c j w = c j y

namespace IsNet3

variable (hc : IsNet3 c)
include hc

omit [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] in
theorem eq_of_coord {i j : Fin 3} (hij : i ≠ j) {x y : X} (hi : c i x = c i y)
    (hj : c j x = c j y) : x = y :=
  (hc i j hij).1 (Prod.ext hi hj)

omit [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] in
theorem exists_coord {i j : Fin 3} (hij : i ≠ j) (a b : Q) : ∃ x, c i x = a ∧ c j x = b := by
  obtain ⟨x, hx⟩ := (hc i j hij).2 (a, b)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

omit [DecidableEq X] [DecidableEq Q] in
theorem card_eq : Fintype.card X = Fintype.card Q ^ 2 := by
  rw [Fintype.card_of_bijective (hc 0 1 (by decide)), Fintype.card_prod, sq]

omit [DecidableEq X] in
/-- A line has `|Q|` points. -/
theorem card_line (i : Fin 3) (a : Q) :
    (univ.filter fun y => c i y = a).card = Fintype.card Q := by
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
  rw [← card_univ]
  refine card_bij (fun y _ => c j y) (fun _ _ => mem_univ _) ?_ ?_
  · intro y hy y' hy' h
    simp only [mem_filter, mem_univ, true_and] at hy hy'
    exact hc.eq_of_coord hij (hy.trans hy'.symm) h
  · intro b _
    obtain ⟨x, hx, hx'⟩ := hc.exists_coord hij a b
    exact ⟨x, by simp [hx], hx'⟩

variable {G : SimpleGraph X} [DecidableRel G.Adj]
  (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, c i x = c i y)
include hG

theorem degree_eq (x : X) : G.degree x = 3 * (Fintype.card Q - 1) := by
  have hN : G.neighborFinset x =
      univ.biUnion fun i : Fin 3 => (univ.filter fun y => c i y = c i x).erase x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, hG, mem_biUnion, mem_univ, true_and, mem_erase,
      mem_filter]
    constructor
    · rintro ⟨hne, i, hi⟩; exact ⟨i, hne.symm, hi.symm⟩
    · rintro ⟨i, hne, hi⟩; exact ⟨hne.symm, i, hi.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, card_biUnion]
  · have : ∀ i : Fin 3, ((univ.filter fun y => c i y = c i x).erase x).card =
        Fintype.card Q - 1 := fun i => by
      rw [card_erase_of_mem (by simp), hc.card_line]
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hy hy'
    exact hy.1 (hc.eq_of_coord hij hy.2 hy'.2)

omit [Fintype Q] in
theorem card_commonNeighbors {x y : X} (_hxy : x ≠ y) :
    Fintype.card (G.commonNeighbors x y) = ∑ p : Fin 3 × Fin 3, (netT c x y p.1 p.2).card := by
  have hcn : (G.commonNeighbors x y).toFinset = univ.biUnion fun p : Fin 3 × Fin 3 =>
      netT c x y p.1 p.2 := by
    ext w
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, hG, mem_biUnion, mem_univ,
      true_and, netT, mem_filter, Prod.exists]
    constructor
    · rintro ⟨⟨hxw, i, hi⟩, ⟨hyw, j, hj⟩⟩
      exact ⟨i, j, hxw.symm, hyw.symm, hi.symm, hj.symm⟩
    · rintro ⟨i, j, hwx, hwy, hi, hj⟩
      exact ⟨⟨hwx.symm, i, hi.symm⟩, ⟨hwy.symm, j, hj.symm⟩⟩
  rw [← Set.toFinset_card, hcn, card_biUnion]
  rintro ⟨i, j⟩ - ⟨i', j'⟩ - hne
  rw [Function.onFun, disjoint_left]
  intro w hw hw'
  simp only [netT, mem_filter, mem_univ, true_and] at hw hw'
  by_cases hii : i = i'
  · subst hii
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    exact hw.2.1 (hc.eq_of_coord hjj hw.2.2.2 hw'.2.2.2)
  · exact hw.1 (hc.eq_of_coord hii hw.2.2.1 hw'.2.2.1)

end IsNet3

namespace IsNet3

variable (hc : IsNet3 c)
include hc

omit [Fintype Q] in
theorem card_netT_of_ne {x y : X} {i j : Fin 3} (hij : i ≠ j) :
    (netT c x y i j).card = if c i x ≠ c i y ∧ c j x ≠ c j y then 1 else 0 := by
  obtain ⟨z, hzi, hzj⟩ := hc.exists_coord hij (c i x) (c j y)
  have hT : netT c x y i j = if z ≠ x ∧ z ≠ y then {z} else ∅ := by
    ext w
    simp only [netT, mem_filter, mem_univ, true_and]
    split_ifs with h
    · rw [mem_singleton]
      constructor
      · rintro ⟨-, -, hi, hj⟩
        exact hc.eq_of_coord hij (hi.trans hzi.symm) (hj.trans hzj.symm)
      · rintro rfl
        exact ⟨h.1, h.2, hzi, hzj⟩
    · simp only [notMem_empty, iff_false]
      rintro ⟨hwx, hwy, hi, hj⟩
      obtain rfl := hc.eq_of_coord hij (hi.trans hzi.symm) (hj.trans hzj.symm)
      exact h ⟨hwx, hwy⟩
  have hzx : z = x ↔ c j x = c j y :=
    ⟨fun h => by subst h; exact hzj, fun h => hc.eq_of_coord hij hzi (hzj.trans h.symm)⟩
  have hzy : z = y ↔ c i x = c i y :=
    ⟨fun h => by subst h; exact hzi.symm, fun h => hc.eq_of_coord hij (hzi.trans h) hzj⟩
  rw [hT]
  by_cases h1 : c i x = c i y <;> by_cases h2 : c j x = c j y <;>
    simp [hzx, hzy, h1, h2]

theorem card_netT_self {x y : X} (hxy : x ≠ y) (i : Fin 3) :
    (netT c x y i i).card = if c i x = c i y then Fintype.card Q - 2 else 0 := by
  split_ifs with h
  · have hT : netT c x y i i = ((univ.filter fun w => c i w = c i x).erase x).erase y := by
      ext w
      simp only [netT, mem_filter, mem_erase, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3, -⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3, h3.trans h⟩
    rw [hT, card_erase_of_mem, card_erase_of_mem (by simp), hc.card_line]
    · rfl
    · simp [Ne.symm hxy, h]
  · rw [card_eq_zero, netT, filter_eq_empty_iff]
    rintro w - ⟨-, -, h1, h2⟩
    exact h (h1.symm.trans h2)

theorem card_netT {x y : X} (hxy : x ≠ y) (i j : Fin 3) :
    (netT c x y i j).card = if i = j then (if c i x = c i y then Fintype.card Q - 2 else 0)
      else (if c i x ≠ c i y ∧ c j x ≠ c j y then 1 else 0) := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; exact hc.card_netT_self hxy i
  · rw [ite_eq_right hij]; exact hc.card_netT_of_ne hij

/-- **Three-nets are strongly regular** with parameters `(q², 3(q-1), q, 6)`. -/
theorem isSRGWith {G : SimpleGraph X} [DecidableRel G.Adj]
    (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, c i x = c i y) :
    G.IsSRGWith (Fintype.card Q ^ 2) (3 * (Fintype.card Q - 1)) (Fintype.card Q) 6 where
  card := hc.card_eq
  regular := hc.degree_eq hG
  of_adj x y hxy := by
    obtain ⟨hne, k, hk⟩ := (hG x y).1 hxy
    have hδ : ∀ i, i ≠ k → c i x ≠ c i y := fun i hik h => hne (hc.eq_of_coord hik h hk)
    have hq : 2 ≤ Fintype.card Q := by
      rw [← hc.card_line k (c k x)]
      have : ({x, y} : Finset X) ⊆ univ.filter fun w => c k w = c k x := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [hk]
      simpa [card_pair hne] using card_le_card this
    rw [hc.card_commonNeighbors hG hne, Fintype.sum_prod_type]
    simp only [hc.card_netT hne, Fin.sum_univ_three]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · have h1 := hδ 1 (by decide); have h2 := hδ 2 (by decide)
      simp [hk, h1, h2]; omega
    · have h0 := hδ 0 (by decide); have h2 := hδ 2 (by decide)
      simp [hk, h0, h2]; omega
    · have h0 := hδ 0 (by decide); have h1 := hδ 1 (by decide)
      simp [hk, h0, h1]; omega
  of_not_adj x y hne hxy := by
    have hδ : ∀ i, c i x ≠ c i y := fun i h => hxy ((hG x y).2 ⟨hne, i, h⟩)
    rw [hc.card_commonNeighbors hG hne, Fintype.sum_prod_type]
    simp only [hc.card_netT hne, Fin.sum_univ_three]
    simp [hδ 0, hδ 1, hδ 2]

end IsNet3

end Net

/-! ### Latin square graphs -/

variable (Γ : Type*) [Group Γ]

/-- The Latin square graph of a group. -/
def LS : SimpleGraph (Γ × Γ) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ x.1 * x.2 = y.1 * y.2)
  symm := ⟨fun x y h => ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

variable {Γ}

theorem LS_adj {x y : Γ × Γ} :
    (LS Γ).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ x.1 * x.2 = y.1 * y.2) := Iff.rfl

instance [DecidableEq Γ] : DecidableRel (LS Γ).Adj := fun _x _y =>
  decidable_of_iff _ LS_adj.symm

/-- Row, column and entry of a cell. -/
def lsCoord : Fin 3 → Γ × Γ → Γ := ![Prod.fst, Prod.snd, fun z => z.1 * z.2]

theorem LS_adj_iff {x y : Γ × Γ} :
    (LS Γ).Adj x y ↔ x ≠ y ∧ ∃ i, lsCoord i x = lsCoord i y := by
  rw [LS_adj]
  constructor
  · rintro ⟨hne, h | h | h⟩
    exacts [⟨hne, 0, h⟩, ⟨hne, 1, h⟩, ⟨hne, 2, h⟩]
  · rintro ⟨hne, i, hi⟩
    fin_cases i
    exacts [⟨hne, Or.inl hi⟩, ⟨hne, Or.inr (Or.inl hi)⟩, ⟨hne, Or.inr (Or.inr hi)⟩]

/-- Any two of row, column and entry determine a cell. -/
theorem isNet3_lsCoord : IsNet3 (lsCoord (Γ := Γ)) := by
  intro i j hij
  rw [Function.bijective_iff_has_inverse]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | skip
  · exact ⟨fun p => p, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun p => (p.1, p.1⁻¹ * p.2), fun z => by simp [lsCoord],
      fun p => by simp [lsCoord]⟩
  · exact ⟨fun p => (p.2, p.1), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun p => (p.2 * p.1⁻¹, p.1), fun z => by simp [lsCoord],
      fun p => by simp [lsCoord]⟩
  · exact ⟨fun p => (p.2, p.2⁻¹ * p.1), fun z => by simp [lsCoord],
      fun p => by simp [lsCoord]⟩
  · exact ⟨fun p => (p.1 * p.2⁻¹, p.2), fun z => by simp [lsCoord],
      fun p => by simp [lsCoord]⟩

/-- **(L1).** The Latin square graph of a group of order `q` is strongly regular with
parameters `(q², 3(q-1), q, 6)`. -/
theorem LS_isSRG [Fintype Γ] [DecidableEq Γ] :
    (LS Γ).IsSRGWith (Fintype.card Γ ^ 2) (3 * (Fintype.card Γ - 1)) (Fintype.card Γ) 6 :=
  isNet3_lsCoord.isSRGWith fun _ _ => LS_adj_iff

end WLLower
