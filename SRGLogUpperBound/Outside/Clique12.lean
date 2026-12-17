/-
# Cliques in strongly regular graphs (Section 12.3, proof of Lemma 12.4)

Graph-theoretic facts used in the clique lemma, for a strongly regular graph with `λ > μ`:
* a vertex outside a maximal clique has at most `μ` neighbours in it, distinct maximal cliques
  meet in at most `μ` vertices, and a clique has at most `λ + 2` vertices;
* the *closure* `clo Y` (the vertices adjacent to all other members of `Y`) of a clique with
  more than `μ` vertices is a maximal clique;
* `A + mI` is positive semidefinite (`form_nonneg`), with the Cauchy–Schwarz inequality for the
  associated bilinear form (`form_cs`).
-/
import SRGLogUpperBound.Sparse.Nbhd
import SRGLogUpperBound.Sparse.Pair

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-! ### Cliques and maximal cliques -/

variable (G) in
/-- `Q` is a clique. -/
def IsCl (Q : Finset V) : Prop := ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y

variable (G) in
/-- `Q` is a maximal clique. -/
def IsMaxCl (Q : Finset V) : Prop := IsCl G Q ∧ ∀ x, x ∉ Q → ∃ y ∈ Q, ¬ G.Adj x y

variable (G) in
/-- The closure of `Y`: the vertices adjacent to every other member of `Y`. -/
def clo (Y : Finset V) : Finset V := univ.filter fun x => ∀ y ∈ Y, y ≠ x → G.Adj x y

theorem mem_clo {Y : Finset V} {x : V} : x ∈ clo G Y ↔ ∀ y ∈ Y, y ≠ x → G.Adj x y := by
  simp [clo]

theorem subset_clo {Y : Finset V} (hY : IsCl G Y) : Y ⊆ clo G Y := fun x hx =>
  mem_clo.2 fun y hy hne => hY x hx y hy hne.symm

/-- A vertex outside a maximal clique has at most `μ` neighbours in it. -/
theorem card_nbhd_inter_maxcl (h : G.IsSRGWith n d ℓ μ) {Q : Finset V} (hQ : IsMaxCl G Q)
    {x : V} (hx : x ∉ Q) : #(nbhd G x ∩ Q) ≤ μ := by
  obtain ⟨y, hyQ, hxy⟩ := hQ.2 x hx
  have hne : x ≠ y := fun e => hx (e ▸ hyQ)
  rw [← card_inter_of_not_adj h hne hxy]
  refine card_le_card fun z hz => ?_
  rw [mem_inter] at hz ⊢
  refine ⟨hz.1, ?_⟩
  have hzy : z ≠ y := fun e => hxy (e ▸ (mem_nbhd G).1 hz.1)
  exact (mem_nbhd G).2 (hQ.1 y hyQ z hz.2 hzy.symm)

/-- Distinct maximal cliques share at most `μ` vertices. -/
theorem card_maxcl_inter (h : G.IsSRGWith n d ℓ μ) {Q Q' : Finset V} (hQ : IsMaxCl G Q)
    (hQ' : IsMaxCl G Q') (hne : Q ≠ Q') : #(Q ∩ Q') ≤ μ := by
  have hex : ∃ x ∈ Q', x ∉ Q := by
    by_contra hc
    push Not at hc
    refine hne (Finset.Subset.antisymm (fun z hz => ?_) hc)
    by_contra hz'
    obtain ⟨y, hyQ', hzy⟩ := hQ'.2 z hz'
    have hne' : z ≠ y := fun e => hz' (e ▸ hyQ')
    exact hzy (hQ.1 z hz y (hc y hyQ') hne')
  obtain ⟨x, hxQ', hxQ⟩ := hex
  refine le_trans (card_le_card fun z hz => ?_) (card_nbhd_inter_maxcl h hQ hxQ)
  rw [mem_inter] at hz ⊢
  have hzx : z ≠ x := fun e => hxQ (e ▸ hz.1)
  exact ⟨(mem_nbhd G).2 (hQ'.1 x hxQ' z hz.2 hzx.symm), hz.1⟩

/-- A clique containing two distinct vertices `x, y` lies in `{x, y} ∪ (N(x) ∩ N(y))`. -/
theorem cl_subset {Q : Finset V} (hQ : IsCl G Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    Q ⊆ insert x (insert y (nbhd G x ∩ nbhd G y)) := fun z hz => by
  by_cases hzx : z = x
  · rw [hzx]; exact mem_insert_self _ _
  by_cases hzy : z = y
  · rw [hzy]; exact mem_insert_of_mem (mem_insert_self _ _)
  refine mem_insert_of_mem (mem_insert_of_mem (mem_inter.2 ⟨?_, ?_⟩))
  · exact (mem_nbhd G).2 (hQ x hx z hz (Ne.symm hzx))
  · exact (mem_nbhd G).2 (hQ y hy z hz (Ne.symm hzy))

/-- A clique with two distinct vertices has at most `λ + 2` vertices. -/
theorem card_cl_le (h : G.IsSRGWith n d ℓ μ) {Q : Finset V} (hQ : IsCl G Q) {x y : V}
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) : #Q ≤ ℓ + 2 := by
  refine (card_le_card (cl_subset hQ hx hy)).trans ?_
  refine (card_insert_le _ _).trans ?_
  have := card_insert_le y (nbhd G x ∩ nbhd G y)
  rw [card_inter_of_adj h (hQ x hx y hy hxy)] at this
  omega

/-- The closure of a clique with more than `μ` vertices is a maximal clique. -/
theorem clo_isMaxCl (h : G.IsSRGWith n d ℓ μ) {Y : Finset V} (hY : IsCl G Y) (hμ : μ < #Y) :
    IsMaxCl G (clo G Y) := by
  refine ⟨fun x hx x' hx' hne => ?_, fun x hx => ?_⟩
  · by_cases hxY : x ∈ Y
    · exact G.adj_symm (mem_clo.1 hx' x hxY hne)
    by_cases hx'Y : x' ∈ Y
    · exact mem_clo.1 hx x' hx'Y hne.symm
    by_contra hna
    have hc := card_inter_of_not_adj h hne hna
    have hsub : Y ⊆ nbhd G x ∩ nbhd G x' := fun y hy => mem_inter.2
      ⟨(mem_nbhd G).2 (mem_clo.1 hx y hy fun e => hxY (e ▸ hy)),
        (mem_nbhd G).2 (mem_clo.1 hx' y hy fun e => hx'Y (e ▸ hy))⟩
    have := card_le_card hsub
    omega
  · rw [mem_clo] at hx
    push Not at hx
    obtain ⟨y, hy, -, hna⟩ := hx
    exact ⟨y, subset_clo hY hy, hna⟩

/-- A vertex adjacent to all members of `Y` lies in its closure. -/
theorem mem_clo_of_adj {Y : Finset V} {v : V} (hv : ∀ y ∈ Y, G.Adj v y) : v ∈ clo G Y :=
  mem_clo.2 fun y hy _ => hv y hy

/-! ### Positive semidefiniteness of `A + mI` -/

variable (G) in
/-- The adjacency operator. -/
noncomputable def Aop (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ nbhd G x, f y

variable (G) in
/-- The bilinear form of `A + mI`. -/
noncomputable def Bf (m : ℝ) (f g : V → ℝ) : ℝ := ∑ x, f x * (Aop G g x + m * g x)

theorem Aop_eq (f : V → ℝ) (x : V) : Aop G f x = ∑ y, if G.Adj x y then f y else 0 := by
  unfold Aop nbhd
  rw [sum_filter]

theorem Aop_add_smul (f g : V → ℝ) (s : ℝ) (x : V) :
    Aop G (fun y => f y + s * g y) x = Aop G f x + s * Aop G g x := by
  unfold Aop
  rw [sum_add_distrib, mul_sum]

theorem sum_mul_Aop_comm (f g : V → ℝ) : ∑ x, f x * Aop G g x = ∑ x, g x * Aop G f x := by
  simp only [Aop_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos (G.adj_symm hxy)]; ring
  · rw [if_neg hxy, if_neg fun h => hxy (G.adj_symm h)]; ring

theorem sum_Aop (h : G.IsSRGWith n d ℓ μ) (f : V → ℝ) : ∑ x, Aop G f x = d * ∑ x, f x := by
  have := sum_mul_Aop_comm (G := G) (fun _ => (1 : ℝ)) f
  simp only [one_mul] at this
  rw [this, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold Aop
  rw [sum_const, card_nbhd h, nsmul_eq_mul, mul_one, mul_comm]

/-- `A² = (λ - μ) A + (d - μ) I + μ J`. -/
theorem Aop_Aop (h : G.IsSRGWith n d ℓ μ) (f : V → ℝ) (x : V) :
    Aop G (Aop G f) x = (ℓ - μ) * Aop G f x + (d - μ) * f x + μ * ∑ z, f z := by
  have e1 : Aop G (Aop G f) x = ∑ z, f z * #(nbhd G x ∩ nbhd G z) := by
    unfold Aop
    have : ∀ y ∈ nbhd G x, ∑ z ∈ nbhd G y, f z = ∑ z, if z ∈ nbhd G y then f z else 0 :=
      fun y _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have hf : (nbhd G x).filter (fun y => z ∈ nbhd G y) = nbhd G x ∩ nbhd G z := by
      ext y
      simp only [mem_filter, mem_inter, mem_nbhd]
      exact ⟨fun h => ⟨h.1, G.adj_symm h.2⟩, fun h => ⟨h.1, G.adj_symm h.2⟩⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hf]
  have key : ∀ z, (#(nbhd G x ∩ nbhd G z) : ℝ) =
      μ + (d - μ) * (if z = x then 1 else 0) + (ℓ - μ) * (if G.Adj x z then 1 else 0) := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      rw [inter_self, card_nbhd h, if_pos rfl, if_neg (G.irrefl (v := z))]; ring
    by_cases ha : G.Adj x z
    · rw [card_inter_of_adj h ha, if_neg hzx, if_pos ha]; ring
    · rw [card_inter_of_not_adj h (Ne.symm hzx) ha, if_neg hzx, if_neg ha]; ring
  rw [e1, sum_congr rfl fun z _ => by rw [key z]]
  have e2 : ∀ z, f z * (μ + (d - μ) * (if z = x then 1 else 0) +
      (ℓ - μ) * (if G.Adj x z then 1 else 0) : ℝ) =
      μ * f z + (d - μ) * (if z = x then f z else 0) + (ℓ - μ) * (if G.Adj x z then f z else 0) :=
    fun z => by split_ifs <;> ring
  rw [sum_congr rfl fun z _ => e2 z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, sum_ite_eq' univ x, if_pos (mem_univ x), ← Aop_eq]
  ring

/-- **`A + mI` is positive semidefinite.** -/
theorem form_nonneg {m : ℕ} (H : SparseRange G n d ℓ μ m) (hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2)
    (f : V → ℝ) : 0 ≤ Bf G m f f := by
  have h := H.srg
  obtain ⟨hm, hμ, hℓ, -, hn, -⟩ := H.basic
  have hth := H.theta_mul
  set θ : ℝ := (ℓ : ℝ) - μ + m with hθ
  set g : V → ℝ := fun x => Aop G f x + m * f x with hg
  set s : ℝ := ∑ x, f x with hs
  have hθm : 0 < θ + m := by rw [hθ]; linarith
  -- `A g = θ g + μ s`
  have hAg : ∀ x, Aop G g x = θ * g x + μ * s := by
    intro x
    have e : Aop G g x = Aop G (Aop G f) x + m * Aop G f x := Aop_add_smul _ _ _ x
    rw [e, Aop_Aop h]
    simp only [hg, hθ]
    linear_combination (-(f x)) * hth
  -- `|g|² = (θ + m) B(f, f) + μ s²`
  have hB : Bf G m f f = ∑ x, f x * g x := rfl
  have e1 : ∑ x, g x ^ 2 = ∑ x, g x * Aop G f x + m * ∑ x, f x * g x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [hg]; ring
  have e2 : ∑ x, g x * Aop G f x = ∑ x, f x * Aop G g x := sum_mul_Aop_comm g f
  have e3 : ∑ x, f x * Aop G g x = θ * ∑ x, f x * g x + μ * s * s := by
    rw [sum_congr rfl fun x _ => by rw [hAg x]]
    have : ∀ x, f x * (θ * g x + μ * s) = θ * (f x * g x) + μ * s * f x := fun x => by ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hgg : ∑ x, g x ^ 2 = (θ + m) * Bf G m f f + μ * s ^ 2 := by
    rw [e1, e2, e3, hB]; ring
  -- `|g|² ≥ (Σ g)²/n = (d + m)² s²/n ≥ μ s²`
  have hsg : ∑ x, g x = (d + m) * s := by
    simp only [hg, sum_add_distrib, sum_Aop h, ← mul_sum]; ring
  have hcs : (∑ x, g x) ^ 2 ≤ n * ∑ x, g x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := g)
    rwa [card_univ, h.card] at this
  have h1 : (μ : ℝ) * n * s ^ 2 ≤ n * ∑ x, g x ^ 2 := by
    refine le_trans ?_ hcs
    rw [hsg]
    have : (d : ℝ) ^ 2 ≤ ((d : ℝ) + m) ^ 2 := by
      have : (0 : ℝ) ≤ m := by linarith
      nlinarith
    have hs2 := sq_nonneg s
    calc (μ : ℝ) * n * s ^ 2 ≤ ((d : ℝ) + m) ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (hμn.trans this) hs2
      _ = ((d + m) * s) ^ 2 := by ring
  have h2 : (μ : ℝ) * s ^ 2 ≤ ∑ x, g x ^ 2 := by
    have e : (μ : ℝ) * n * s ^ 2 = n * (μ * s ^ 2) := by ring
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 hn
  have h3 : (θ + m) * 0 ≤ (θ + m) * Bf G m f f := by rw [mul_zero]; linarith
  exact le_of_mul_le_mul_left h3 hθm

theorem Bf_symm {m : ℝ} (f g : V → ℝ) : Bf G m f g = Bf G m g f := by
  unfold Bf
  simp only [mul_add, sum_add_distrib]
  rw [sum_mul_Aop_comm]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- **Cauchy–Schwarz** for the form of `A + mI`. -/
theorem form_cs {m : ℕ} (H : SparseRange G n d ℓ μ m) (hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2)
    (f g : V → ℝ) : Bf G m f g ^ 2 ≤ Bf G m f f * Bf G m g g := by
  have hq : ∀ s : ℝ, 0 ≤ Bf G m g g * (s * s) + 2 * Bf G m f g * s + Bf G m f f := by
    intro s
    have h0 := form_nonneg H hμn (fun x => f x + s * g x)
    have e : Bf G m (fun x => f x + s * g x) (fun x => f x + s * g x) =
        Bf G m f f + s * (Bf G m f g + Bf G m g f) + s ^ 2 * Bf G m g g := by
      unfold Bf
      simp only [Aop_add_smul]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e, Bf_symm g f] at h0
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

end WLUpper
