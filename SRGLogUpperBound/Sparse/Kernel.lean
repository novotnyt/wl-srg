/-
# Random constructions as sequences of kernels (Section 8)

A *state* `(T, S)` consists of the current set `T` and the defining vertices `S` chosen so far.
A random construction is a sequence of steps, each a kernel from states to distributions of states:

* `nbhdK` — pass to the neighbourhood `N(T)`;
* `interK F good` — intersect with a fresh sample from the factor `F` (a distribution of states),
  conditioned on `good T T'`;
* `unionK hOf good` — intersect with `N(y₁) ∪ ⋯ ∪ N(y_h)` for `h = hOf T` fresh uniformly random
  vertices, conditioned on `good T T'`.

`incl D x = Pr(x ∈ T)` and `incl2 D x y = Pr(x, y ∈ T)`. The lemmas below bound them after each
kind of step (the witness bounds `(8.1)` and the independence bounds used in Lemma 8.5), track
properties of all outcomes (`AllSupp`), visibility of the outcomes for colour refinement and the
number of defining vertices.
-/
import SRGLogUpperBound.Sparse.Union

open Finset

namespace WLUpper

/-! ### Properties of all outcomes -/

namespace FDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Every outcome satisfies `P`. -/
def AllSupp (D : FDist α) (P : α → Prop) : Prop := ∀ a, 0 < D.w a → P a

theorem AllSupp.mono {D : FDist α} {P Q : α → Prop} (h : D.AllSupp P) (hPQ : ∀ a, P a → Q a) :
    D.AllSupp Q := fun a ha => hPQ a (h a ha)

theorem AllSupp.and {D : FDist α} {P Q : α → Prop} (h : D.AllSupp P) (h' : D.AllSupp Q) :
    D.AllSupp fun a => P a ∧ Q a := fun a ha => ⟨h a ha, h' a ha⟩

theorem AllSupp.bind {D : FDist α} {K : α → FDist β} {P : α → Prop} {Q : β → Prop}
    (h : D.AllSupp P) (hK : ∀ a, P a → (K a).AllSupp Q) : (D.bind K).AllSupp Q := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := bind_supp hb
  exact hK a (h a ha) b hab

theorem allSupp_map [DecidableEq β] {D : FDist α} {f : α → β} {Q : β → Prop}
    (h : ∀ a, 0 < D.w a → Q (f a)) : (D.map f).AllSupp Q := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := map_supp hb
  exact h a ha

theorem allSupp_cond {D : FDist α} {P : α → Prop} [DecidablePred P] (h : 0 < D.prob P) :
    (D.cond P).AllSupp P := fun _ ha => cond_supp h ha

theorem AllSupp.cond {D : FDist α} {Q : α → Prop} (h : D.AllSupp Q) (P : α → Prop)
    [DecidablePred P] : (D.cond P).AllSupp Q := fun a ha => h a (cond_supp' ha)

theorem allSupp_pure [DecidableEq α] {a : α} {Q : α → Prop} (h : Q a) : (pure a).AllSupp Q := by
  intro b hb
  simp only [pure] at hb
  split_ifs at hb with hab
  · rw [hab]; exact h
  · exact absurd hb (lt_irrefl 0)

theorem prob_pure [DecidableEq α] (a : α) (P : α → Prop) [DecidablePred P] :
    (pure a).prob P = if P a then 1 else 0 := by
  rw [prob_eq_exp, exp_pure]

/-- Probabilities and expectations only see the outcomes. -/
theorem prob_le_of_allSupp {D : FDist α} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    {I : α → Prop} (hI : D.AllSupp I) (h : ∀ a, I a → P a → Q a) : D.prob P ≤ D.prob Q :=
  D.prob_mono fun a ha => h a (hI a ha)

end FDist

/-! ### States and inclusion probabilities -/

/-- States of random constructions: the current set and its defining vertices. -/
abbrev St (V : Type) := Finset V × Finset V

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- `Pr(x ∈ T)`. -/
noncomputable def incl (D : FDist (St V)) (x : V) : ℝ := D.prob fun st => x ∈ st.1

/-- `Pr(x, y ∈ T)`. -/
noncomputable def incl2 (D : FDist (St V)) (x y : V) : ℝ :=
  D.prob fun st => x ∈ st.1 ∧ y ∈ st.1

theorem incl_nonneg (D : FDist (St V)) (x : V) : 0 ≤ incl D x := D.prob_nonneg _

theorem incl2_nonneg (D : FDist (St V)) (x y : V) : 0 ≤ incl2 D x y := D.prob_nonneg _

theorem incl2_le_incl (D : FDist (St V)) (x y : V) : incl2 D x y ≤ incl D x :=
  D.prob_and_le_left _ _

theorem incl2_self (D : FDist (St V)) (x : V) : incl2 D x x = incl D x :=
  D.prob_congr fun _ => and_self_iff

theorem incl2_comm (D : FDist (St V)) (x y : V) : incl2 D x y = incl2 D y x :=
  D.prob_congr fun _ => and_comm

/-- `𝔼|T| = ∑_x Pr(x ∈ T)`. -/
theorem sum_incl (D : FDist (St V)) : ∑ x, incl D x = D.exp fun st => (#st.1 : ℝ) := by
  have := exp_card_inter D (fun st => st.1) univ
  simp only [univ_inter] at this
  rw [this]; rfl

/-- `∑_y Pr(x, y ∈ T) = 𝔼[1_{x ∈ T} |T|]`. -/
theorem sum_incl2 (D : FDist (St V)) (x : V) :
    ∑ y, incl2 D x y = D.exp fun st => if x ∈ st.1 then (#st.1 : ℝ) else 0 := by
  simp only [incl2, FDist.prob_eq_exp]
  rw [← FDist.exp_sum]
  refine D.exp_congr fun st _ => ?_
  split_ifs with hx
  · simp [hx]
  · simp [hx]

/-- If every outcome has at most `w` elements, then `∑_y Pr(x, y ∈ T) ≤ w Pr(x ∈ T)`. -/
theorem sum_incl2_le (D : FDist (St V)) {w : ℝ} (hw : D.AllSupp fun st => (#st.1 : ℝ) ≤ w)
    (x : V) : ∑ y, incl2 D x y ≤ w * incl D x := by
  rw [sum_incl2, incl, FDist.prob_eq_exp, ← FDist.exp_mul_left]
  refine D.exp_mono fun st hst => ?_
  split_ifs
  · rw [mul_one]; exact hw st hst
  · rw [mul_zero]

/-! ### The neighbourhood step -/

variable (G) in
/-- Pass to the neighbourhood. -/
def nbhdK (st : St V) : FDist (St V) := FDist.pure (nbhdSet G st.1, st.2)

theorem incl_bind_nbhdK (D : FDist (St V)) (x : V) :
    incl (D.bind (nbhdK G)) x ≤ ∑ z ∈ nbhd G x, incl D z := by
  rw [incl, FDist.prob_bind]
  simp only [nbhdK, FDist.prob_pure]
  rw [← FDist.prob_eq_exp]
  refine le_trans (D.prob_mono fun st _ hx => ?_) (D.prob_exists_le (nbhd G x) fun z st => z ∈ st.1)
  obtain ⟨z, hz, hzx⟩ := (mem_nbhdSet).1 hx
  exact ⟨z, (mem_nbhd G).2 hzx.symm, hz⟩

theorem incl2_bind_nbhdK (D : FDist (St V)) (x y : V) :
    incl2 (D.bind (nbhdK G)) x y ≤ ∑ z ∈ nbhd G x, ∑ w ∈ nbhd G y, incl2 D z w := by
  rw [incl2, FDist.prob_bind]
  simp only [nbhdK, FDist.prob_pure]
  rw [← FDist.prob_eq_exp]
  have h := D.prob_exists_le (nbhd G x ×ˢ nbhd G y) fun p st => p.1 ∈ st.1 ∧ p.2 ∈ st.1
  rw [sum_product] at h
  refine le_trans (D.prob_mono fun st _ hxy => ?_) h
  obtain ⟨z, hz, hzx⟩ := (mem_nbhdSet).1 hxy.1
  obtain ⟨w, hw, hwy⟩ := (mem_nbhdSet).1 hxy.2
  exact ⟨(z, w), mem_product.2 ⟨(mem_nbhd G).2 hzx.symm, (mem_nbhd G).2 hwy.symm⟩, hz, hw⟩

theorem allSupp_nbhdK (st : St V) {Q : St V → Prop} (h : Q (nbhdSet G st.1, st.2)) :
    (nbhdK G st).AllSupp Q :=
  FDist.allSupp_pure h

/-! ### Conditioned intersections -/

section CondInter

variable {β : Type*} [Fintype β]

open Classical in
theorem incl_cond_map_inter (P : FDist β) (X Y : β → Finset V) (T S : Finset V)
    (good : Finset V → Prop) {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ P.prob fun b => good (T ∩ X b)) (x : V) :
    incl ((P.map fun b => (T ∩ X b, S ∪ Y b)).cond fun st' => good st'.1) x ≤
      (if x ∈ T then P.prob (fun b => x ∈ X b) else 0) / α := by
  have hα' : α ≤ (P.map fun b => (T ∩ X b, S ∪ Y b)).prob fun st' => good st'.1 := by
    rw [FDist.prob_map]; exact hα
  refine (FDist.prob_cond_le _ _ _ hα0 hα').trans ?_
  rw [FDist.prob_map]
  refine div_le_div_of_nonneg_right ?_ hα0.le
  split_ifs with hx
  · exact P.prob_mono fun b _ h => (mem_inter.1 h).2
  · exact (P.prob_mono fun b _ h => (hx (mem_inter.1 h).1).elim).trans (le_of_eq P.prob_false)

open Classical in
theorem incl2_cond_map_inter (P : FDist β) (X Y : β → Finset V) (T S : Finset V)
    (good : Finset V → Prop) {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ P.prob fun b => good (T ∩ X b)) (x y : V) :
    incl2 ((P.map fun b => (T ∩ X b, S ∪ Y b)).cond fun st' => good st'.1) x y ≤
      (if x ∈ T ∧ y ∈ T then P.prob (fun b => x ∈ X b ∧ y ∈ X b) else 0) / α := by
  have hα' : α ≤ (P.map fun b => (T ∩ X b, S ∪ Y b)).prob fun st' => good st'.1 := by
    rw [FDist.prob_map]; exact hα
  refine (FDist.prob_cond_le _ _ _ hα0 hα').trans ?_
  rw [FDist.prob_map]
  refine div_le_div_of_nonneg_right ?_ hα0.le
  split_ifs with hx
  · exact P.prob_mono fun b _ h => ⟨(mem_inter.1 h.1).2, (mem_inter.1 h.2).2⟩
  · exact (P.prob_mono fun b _ h =>
      (hx ⟨(mem_inter.1 h.1).1, (mem_inter.1 h.2).1⟩).elim).trans (le_of_eq P.prob_false)

end CondInter

open Classical in
/-- Intersect with a fresh sample from the factor `F`, conditioned on `good T T'`. -/
noncomputable def interK (F : FDist (St V)) (good : Finset V → Finset V → Prop) (st : St V) :
    FDist (St V) :=
  (F.map fun f => (st.1 ∩ f.1, st.2 ∪ f.2)).cond fun st' => good st.1 st'.1

open Classical in
theorem prob_good_interK (F : FDist (St V)) (good : Finset V → Finset V → Prop) (st : St V) :
    (F.map fun f => (st.1 ∩ f.1, st.2 ∪ f.2)).prob (fun st' => good st.1 st'.1) =
      F.prob fun f => good st.1 (st.1 ∩ f.1) := by
  rw [FDist.prob_map]

open Classical in
theorem incl_interK (F : FDist (St V)) (good : Finset V → Finset V → Prop) (st : St V)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ F.prob fun f => good st.1 (st.1 ∩ f.1)) (x : V) :
    incl (interK F good st) x ≤ (if x ∈ st.1 then incl F x else 0) / α :=
  incl_cond_map_inter F (fun f => f.1) (fun f => f.2) st.1 st.2 (good st.1) hα0 hα x

open Classical in
theorem incl2_interK (F : FDist (St V)) (good : Finset V → Finset V → Prop) (st : St V)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ F.prob fun f => good st.1 (st.1 ∩ f.1)) (x y : V) :
    incl2 (interK F good st) x y ≤ (if x ∈ st.1 ∧ y ∈ st.1 then incl2 F x y else 0) / α :=
  incl2_cond_map_inter F (fun f => f.1) (fun f => f.2) st.1 st.2 (good st.1) hα0 hα x y

open Classical in
theorem allSupp_interK (F : FDist (St V)) (good : Finset V → Finset V → Prop) (st : St V)
    (hpos : 0 < F.prob fun f => good st.1 (st.1 ∩ f.1)) {b : ℕ}
    (hF : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b) (hst : Vis G st.2 st.1) :
    (interK F good st).AllSupp fun st' => good st.1 st'.1 ∧ st'.1 ⊆ st.1 ∧
      Vis G st'.2 st'.1 ∧ #st'.2 ≤ #st.2 + b := by
  have h1 : (interK F good st).AllSupp fun st' => good st.1 st'.1 := by
    unfold interK
    refine FDist.allSupp_cond ?_
    rw [prob_good_interK]; exact hpos
  have h2 : (interK F good st).AllSupp fun st' => st'.1 ⊆ st.1 ∧ Vis G st'.2 st'.1 ∧
      #st'.2 ≤ #st.2 + b := by
    unfold interK
    refine FDist.AllSupp.cond (FDist.allSupp_map fun f hf => ?_) _
    obtain ⟨hv, hb⟩ := hF f hf
    refine ⟨inter_subset_left, ?_, (card_union_le _ _).trans (by omega)⟩
    exact (hst.mono subset_union_left).inter (hv.mono subset_union_right)
  exact h1.and h2 |>.mono fun st' h => ⟨h.1, h.2⟩

/-! ### Conditioned unions of random neighbourhoods -/

section UnionStep

variable [Nonempty V]

variable (G) in
open Classical in
/-- Intersect with `N(y₁) ∪ ⋯ ∪ N(y_h)`, `h = hOf T`, conditioned on `good T T'`. -/
noncomputable def unionK (hOf : Finset V → ℕ) (good : Finset V → Finset V → Prop) (st : St V) :
    FDist (St V) :=
  (((FDist.uniform V).pi (hOf st.1)).map
    fun ys => (st.1 ∩ unionNbhd G ys, st.2 ∪ univ.image ys)).cond fun st' => good st.1 st'.1

open Classical in
theorem incl_unionK (h : G.IsSRGWith n d ℓ μ) (hdn : d ≤ n) (hOf : Finset V → ℕ)
    (good : Finset V → Finset V → Prop) (st : St V) {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ ((FDist.uniform V).pi (hOf st.1)).prob fun ys => good st.1 (st.1 ∩ unionNbhd G ys))
    {hmax : ℕ} (hh : hOf st.1 ≤ hmax) (x : V) :
    incl (unionK G hOf good st) x ≤ (if x ∈ st.1 then hmax * ((d : ℝ) / n) else 0) / α := by
  refine (incl_cond_map_inter _ (unionNbhd G) (fun ys => univ.image ys) st.1 st.2 (good st.1)
    hα0 hα x).trans ?_
  refine div_le_div_of_nonneg_right ?_ hα0.le
  split_ifs
  · refine (union_prob_le h hdn _ x).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  · exact le_rfl

open Classical in
theorem incl2_unionK (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hOf : Finset V → ℕ) (good : Finset V → Finset V → Prop) (st : St V) {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ ((FDist.uniform V).pi (hOf st.1)).prob fun ys => good st.1 (st.1 ∩ unionNbhd G ys))
    {hmax : ℕ} (hh : hOf st.1 ≤ hmax) {x y : V} (hxy : x ≠ y) :
    incl2 (unionK G hOf good st) x y ≤
      (if x ∈ st.1 ∧ y ∈ st.1 then
        2 * (hmax * ((d : ℝ) / n)) ^ 2 * (1 + R * (if G.Adj x y then 1 else 0)) else 0) / α := by
  refine (incl2_cond_map_inter _ (unionNbhd G) (fun ys => univ.image ys) st.1 st.2 (good st.1)
    hα0 hα x y).trans ?_
  refine div_le_div_of_nonneg_right ?_ hα0.le
  by_cases hxy' : x ∈ st.1 ∧ y ∈ st.1
  · rw [ite_eq_left hxy', ite_eq_left hxy']
    rcases Nat.eq_zero_or_pos (hOf st.1) with h0 | h0
    · -- no neighbourhoods: the union is empty
      have : ((FDist.uniform V).pi (hOf st.1)).prob
          (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) = 0 := by
        rw [← FDist.prob_false ((FDist.uniform V).pi (hOf st.1))]
        refine FDist.prob_congr _ fun ys => ?_
        simp only [iff_false, not_and]
        intro hx
        obtain ⟨j, -⟩ := mem_unionNbhd.1 hx
        exact absurd j.2 (by omega)
      rw [this]
      have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
      positivity
    · refine (union_prob_pair_le h hP h0 hxy).trans ?_
      obtain ⟨A, hA⟩ : ∃ A : ℝ, A = if G.Adj x y then 1 else 0 := ⟨_, rfl⟩
      rw [← hA]
      have hA0 : 0 ≤ A := by rw [hA]; split_ifs <;> norm_num
      have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
      have hk : (1 : ℝ) ≤ hOf st.1 := by exact_mod_cast h0
      have hkm : (hOf st.1 : ℝ) ≤ hmax := by exact_mod_cast hh
      have h1 : (hOf st.1 * ((d : ℝ) / n)) ^ 2 ≤ (hmax * ((d : ℝ) / n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hkm (by positivity)) 2
      have h2 : 1 + R * A / hOf st.1 ≤ 1 + R * A := by
        have : R * A / hOf st.1 ≤ R * A := div_le_self (by positivity) hk
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
        (by positivity)
  · rw [ite_eq_right hxy', ite_eq_right hxy']

open Classical in
theorem allSupp_unionK (hOf : Finset V → ℕ) (good : Finset V → Finset V → Prop) (st : St V)
    (hpos : 0 < ((FDist.uniform V).pi (hOf st.1)).prob
      fun ys => good st.1 (st.1 ∩ unionNbhd G ys)) (hst : Vis G st.2 st.1) :
    (unionK G hOf good st).AllSupp fun st' => good st.1 st'.1 ∧ st'.1 ⊆ st.1 ∧
      Vis G st'.2 st'.1 ∧ #st'.2 ≤ #st.2 + hOf st.1 := by
  have h1 : (unionK G hOf good st).AllSupp fun st' => good st.1 st'.1 := by
    unfold unionK
    refine FDist.allSupp_cond ?_
    rw [FDist.prob_map]; exact hpos
  have h2 : (unionK G hOf good st).AllSupp fun st' => st'.1 ⊆ st.1 ∧ Vis G st'.2 st'.1 ∧
      #st'.2 ≤ #st.2 + hOf st.1 := by
    unfold unionK
    refine FDist.AllSupp.cond (FDist.allSupp_map fun ys _ => ?_) _
    refine ⟨inter_subset_left, ?_, ?_⟩
    · refine (hst.mono subset_union_left).inter ?_
      unfold unionNbhd
      refine Vis.biUnion fun j _ => vis_nbhd ?_
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    · refine (card_union_le _ _).trans ?_
      have : #(univ.image ys) ≤ hOf st.1 := card_image_le.trans (by simp)
      omega
  exact h1.and h2 |>.mono fun st' h => ⟨h.1, h.2⟩

end UnionStep

/-! ### Composition with a distribution of states -/

/-- If every kernel `K st` satisfies `Pr(x ∈ T') ≤ c [x ∈ st.1]`, then after the step
`Pr(x ∈ T') ≤ c Pr(x ∈ T)`. -/
theorem incl_bind_le (D : FDist (St V)) (K : St V → FDist (St V)) {I : St V → Prop}
    (hI : D.AllSupp I) {x : V} {c : ℝ}
    (hK : ∀ st, I st → incl (K st) x ≤ c * (if x ∈ st.1 then 1 else 0)) :
    incl (D.bind K) x ≤ c * incl D x := by
  rw [incl, FDist.prob_bind, incl, FDist.prob_eq_exp, ← FDist.exp_mul_left]
  exact D.exp_mono fun st hst => hK st (hI st hst)

theorem incl2_bind_le (D : FDist (St V)) (K : St V → FDist (St V)) {I : St V → Prop}
    (hI : D.AllSupp I) {x y : V} {c : ℝ}
    (hK : ∀ st, I st → incl2 (K st) x y ≤ c * (if x ∈ st.1 ∧ y ∈ st.1 then 1 else 0)) :
    incl2 (D.bind K) x y ≤ c * incl2 D x y := by
  rw [incl2, FDist.prob_bind, incl2, FDist.prob_eq_exp, ← FDist.exp_mul_left]
  exact D.exp_mono fun st hst => hK st (hI st hst)

open Classical in
/-- After an intersection step with success probability at least `α`. -/
theorem incl_bind_interK (D : FDist (St V)) (F : FDist (St V)) (good : Finset V → Finset V → Prop)
    {I : St V → Prop} (hI : D.AllSupp I) {α : ℝ} (hα0 : 0 < α)
    (hα : ∀ st, I st → α ≤ F.prob fun f => good st.1 (st.1 ∩ f.1)) (x : V) :
    incl (D.bind (interK F good)) x ≤ incl F x / α * incl D x := by
  refine incl_bind_le D _ hI fun st hst => (incl_interK F good st hα0 (hα st hst) x).trans ?_
  split_ifs <;> simp

open Classical in
theorem incl2_bind_interK (D : FDist (St V)) (F : FDist (St V))
    (good : Finset V → Finset V → Prop) {I : St V → Prop} (hI : D.AllSupp I) {α : ℝ}
    (hα0 : 0 < α) (hα : ∀ st, I st → α ≤ F.prob fun f => good st.1 (st.1 ∩ f.1)) (x y : V) :
    incl2 (D.bind (interK F good)) x y ≤ incl2 F x y / α * incl2 D x y := by
  refine incl2_bind_le D _ hI fun st hst => (incl2_interK F good st hα0 (hα st hst) x y).trans ?_
  split_ifs <;> simp

end WLUpper
