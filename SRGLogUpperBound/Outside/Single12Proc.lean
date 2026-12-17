import SRGLogUpperBound.Sparse.EdgeError
/-
# Growth from a singleton (Section 12.2): the killed union step

One step of the growth from a singleton passes from a set `U` to `S = N(U)`, draws `hmax`
independent uniformly random vertices `ω_0, …, ω_{hmax-1}` and intersects `S` with the union of
the neighbourhoods of the first `h = ⌈2nt/(d|S|)⌉` of them (`sgCand`). The result is kept if it
lies at scale `t` (`sgGood`: `t ≤ |C| ≤ 4t` and `e(C, C) ≤ mt`) and is replaced by `∅` (killed)
otherwise (`sgSet`, kernel `sgK`). Using the first `h` of `hmax` draws has the law of `h` draws
(`FDist.prob_pi_castLE`), so Lemma 8.3 applies.

* `sg_incl`, `sg_incl2` — the first two bounds of Lemma 8.5 for the killed step (no conditioning,
  so no factor `1/α`);
* `sg_allSupp` — outcomes are killed or at scale `t`, and stay visible;
* `prob_goodU_sharp` — Lemma 8.3 with the factor `1/h` kept;
* `sg_step_good` — from a set at scale `v` with `dv/n ≤ 1`, the step to scale `t = fκv` succeeds
  with probability at least `1/2` once `sgFail ≤ 1/2`;
* `chain_prob_ge` — a chain whose steps keep an event with probability `≥ 1/2` keeps it for `s`
  steps with probability `≥ 2⁻ˢ`.
-/
import SRGLogUpperBound.Outside.Grow12Rec
import SRGLogUpperBound.Outside.PairNbhd

open Finset Function

namespace WLUpper

/-! ### The first `h` of `k` independent draws -/

namespace FDist

variable {α : Type*} [Fintype α]

theorem exp_pi_init (D : FDist α) (k : ℕ) (g : (Fin k → α) → ℝ) :
    (D.pi (k + 1)).exp (fun ω => g (Fin.init ω)) = (D.pi k).exp g := by
  simp only [exp, pi]
  rw [sum_snoc_pi]
  refine sum_congr rfl fun ω' _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc]
  rw [← sum_mul, ← mul_sum, D.sum_one, mul_one]

theorem exp_pi_castLE_add (D : FDist α) {h : ℕ} (f : (Fin h → α) → ℝ) :
    ∀ r : ℕ, (D.pi (h + r)).exp (fun ω => f fun c => ω (Fin.castLE (Nat.le_add_right h r) c)) =
      (D.pi h).exp f
  | 0 => rfl
  | r + 1 => by
    rw [← exp_pi_castLE_add D f r]
    exact exp_pi_init D (h + r) (fun ω => f fun c => ω (Fin.castLE (Nat.le_add_right h r) c))

/-- **Marginal of independent draws**: the first `h` of `k` draws are `h` independent draws. -/
theorem exp_pi_castLE (D : FDist α) {h k : ℕ} (hle : h ≤ k) (f : (Fin h → α) → ℝ) :
    (D.pi k).exp (fun ω => f fun c => ω (Fin.castLE hle c)) = (D.pi h).exp f := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact exp_pi_castLE_add D f r

theorem prob_pi_castLE (D : FDist α) {h k : ℕ} (hle : h ≤ k) (P : (Fin h → α) → Prop)
    [DecidablePred P] :
    (D.pi k).prob (fun ω => P fun c => ω (Fin.castLE hle c)) = (D.pi h).prob P := by
  rw [prob_eq_exp, prob_eq_exp]
  exact exp_pi_castLE D hle (fun ys => if P ys then 1 else 0)

end FDist

/-- **Chains keeping an event.** If every step keeps the event `A` with probability at least
`1/2`, then `s` steps keep it with probability at least `2⁻ˢ`. -/
theorem chain_prob_ge {α : Type*} [Fintype α] {D₀ : FDist α} {K : ℕ → α → FDist α}
    (A : α → Prop) [DecidablePred A] :
    ∀ s : ℕ, (∀ i < s, ∀ x, 0 < (FDist.chain D₀ K i).w x → A x → 1 / 2 ≤ (K i x).prob A) →
      (1 / 2) ^ s * D₀.prob A ≤ (FDist.chain D₀ K s).prob A
  | 0, _ => by simp
  | s + 1, hK => by
    have ih := chain_prob_ge A s fun i hi => hK i (by omega)
    rw [FDist.chain_succ, FDist.prob_bind]
    have h1 : (FDist.chain D₀ K s).exp (fun x => 1 / 2 * (if A x then 1 else 0)) ≤
        (FDist.chain D₀ K s).exp (fun x => (K s x).prob A) := by
      refine FDist.exp_mono _ fun x hx => ?_
      by_cases hA : A x
      · rw [ite_eq_left hA, mul_one]; exact hK s (by omega) x hx hA
      · rw [ite_eq_right hA, mul_zero]; exact FDist.prob_nonneg _ _
    rw [FDist.exp_mul_left, ← FDist.prob_eq_exp] at h1
    calc (1 / 2 : ℝ) ^ (s + 1) * D₀.prob A = 1 / 2 * ((1 / 2) ^ s * D₀.prob A) := by ring
      _ ≤ 1 / 2 * (FDist.chain D₀ K s).prob A := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ _ := h1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### The union of the first `h` neighbourhoods -/

variable (G) in
/-- The union of the neighbourhoods of the first `h` of the draws `ω`. -/
def unionF {hmax : ℕ} (h : ℕ) (ω : Fin hmax → V) : Finset V :=
  unionNbhd G fun c : Fin (min h hmax) => ω (Fin.castLE (min_le_right h hmax) c)

theorem mem_unionF {hmax h : ℕ} {ω : Fin hmax → V} {x : V} :
    x ∈ unionF G h ω ↔ ∃ c : Fin hmax, (c : ℕ) < h ∧ G.Adj (ω c) x := by
  unfold unionF
  rw [mem_unionNbhd]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Fin.castLE (min_le_right h hmax) c, ?_, (mem_nbhd G).1 hc⟩
    have h1 := c.2
    simp only [Fin.val_castLE]
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  · rintro ⟨c, hc, hadj⟩
    exact ⟨⟨c, lt_min hc c.2⟩, (mem_nbhd G).2 hadj⟩

theorem unionF_eq {hmax h : ℕ} (hh : h ≤ hmax) (ω : Fin hmax → V) :
    unionF G h ω = unionNbhd G fun c : Fin h => ω (Fin.castLE hh c) := by
  ext x
  rw [mem_unionF, mem_unionNbhd]
  constructor
  · rintro ⟨c, hc, hadj⟩
    exact ⟨⟨c, hc⟩, (mem_nbhd G).2 hadj⟩
  · rintro ⟨c, hc⟩
    exact ⟨Fin.castLE hh c, c.2, (mem_nbhd G).1 hc⟩

/-! ### The step -/

variable (G) in
/-- A set at scale `t`: `t ≤ |C| ≤ 4t` and `e(C, C) ≤ mt`. -/
def sgGood (t mm : ℝ) (C : Finset V) : Prop :=
  t ≤ #C ∧ (#C : ℝ) ≤ 4 * t ∧ (eST G C C : ℝ) ≤ mm * t

variable (G) in
/-- The candidate `N(U) ∩ (N(ω_0) ∪ ⋯ ∪ N(ω_{h-1}))`, `h = ⌈2nt/(d|N(U)|)⌉`. -/
noncomputable def sgCand (n d : ℕ) {hmax : ℕ} (t : ℝ) (U : Finset V) (ω : Fin hmax → V) : Finset V :=
  nbhdSet G U ∩ unionF G (hOfU n d t (nbhdSet G U)) ω

open Classical in
variable (G) in
/-- The step: the candidate if it lies at scale `t`, otherwise `∅`. -/
noncomputable def sgSet (n d : ℕ) {hmax : ℕ} (mm t : ℝ) (U : Finset V) (ω : Fin hmax → V) :
    Finset V :=
  if sgGood G t mm (sgCand G n d t U ω) then sgCand G n d t U ω else ∅

variable (G) in
/-- The kernel of the step. -/
noncomputable def sgK [Nonempty V] (n d hmax : ℕ) (mm t : ℝ) (st : St V) : FDist (St V) :=
  ((FDist.uniform V).pi hmax).map fun ω => (sgSet G n d mm t st.1 ω, st.2 ∪ univ.image ω)

theorem sgSet_sub {hmax : ℕ} (mm t : ℝ) (U : Finset V) (ω : Fin hmax → V) :
    sgSet G n d mm t U ω ⊆ nbhdSet G U ∩ unionF G (hOfU n d t (nbhdSet G U)) ω := by
  unfold sgSet
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

theorem sgSet_cases {hmax : ℕ} (mm t : ℝ) (U : Finset V) (ω : Fin hmax → V) :
    sgSet G n d mm t U ω = ∅ ∨
      (sgGood G t mm (sgCand G n d t U ω) ∧ sgSet G n d mm t U ω = sgCand G n d t U ω) := by
  unfold sgSet
  split_ifs with hg
  · exact Or.inr ⟨hg, rfl⟩
  · exact Or.inl rfl

theorem sgSet_good {hmax : ℕ} (mm t : ℝ) (U : Finset V) (ω : Fin hmax → V) :
    sgSet G n d mm t U ω = ∅ ∨ sgGood G t mm (sgSet G n d mm t U ω) := by
  rcases sgSet_cases (G := G) (n := n) (d := d) mm t U ω with h | ⟨hg, he⟩
  · exact Or.inl h
  · exact Or.inr (he ▸ hg)

/-! ### Inclusion probabilities -/

section Incl

variable [Nonempty V]

open Classical in
/-- **Lemma 8.5, first bound**, for the killed step. -/
theorem sg_incl (h : G.IsSRGWith n d ℓ μ) (hdn : d ≤ n) {hmax : ℕ} (mm t : ℝ)
    (D : FDist (St V)) (x : V) :
    incl (D.bind (sgK G n d hmax mm t)) x ≤
      hmax * ((d : ℝ) / n) * ∑ z ∈ nbhd G x, incl D z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (incl_bind_nbhdK D x) (by positivity))
  rw [incl, FDist.prob_bind, incl, FDist.prob_bind, ← FDist.exp_mul_left]
  refine D.exp_mono fun st _ => ?_
  simp only [nbhdK, FDist.prob_pure, sgK, FDist.prob_map]
  by_cases hx : x ∈ nbhdSet G st.1
  · rw [ite_eq_left hx, mul_one]
    have h1 : ((FDist.uniform V).pi hmax).prob (fun ω => x ∈ sgSet G n d mm t st.1 ω) ≤
        ((FDist.uniform V).pi hmax).prob
          (fun ω => x ∈ unionF G (hOfU n d t (nbhdSet G st.1)) ω) :=
      FDist.prob_mono _ fun ω _ hω => (mem_inter.1 (sgSet_sub mm t st.1 ω hω)).2
    refine h1.trans ?_
    unfold unionF
    refine (FDist.prob_pi_castLE (FDist.uniform V) (min_le_right _ _)
      (fun ys => x ∈ unionNbhd G ys)).le.trans ?_
    refine (union_prob_le h hdn _ x).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity)
  · rw [ite_eq_right hx, mul_zero]
    have h1 : ((FDist.uniform V).pi hmax).prob (fun ω => x ∈ sgSet G n d mm t st.1 ω) ≤
        ((FDist.uniform V).pi hmax).prob (fun _ => False) :=
      FDist.prob_mono _ fun ω _ hω => hx (mem_inter.1 (sgSet_sub mm t st.1 ω hω)).1
    rwa [FDist.prob_false] at h1

open Classical in
/-- **Lemma 8.5, second bound**, for the killed step. -/
theorem sg_incl2 (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) {hmax : ℕ}
    (mm t : ℝ) (D : FDist (St V)) {x y : V} (hxy : x ≠ y) :
    incl2 (D.bind (sgK G n d hmax mm t)) x y ≤
      2 * (hmax * ((d : ℝ) / n)) ^ 2 * (1 + R * adjI G x y) *
        incl2 (D.bind (nbhdK G)) x y := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hA0 : 0 ≤ adjI G x y := by unfold adjI; split_ifs <;> norm_num
  rw [incl2, FDist.prob_bind, incl2, FDist.prob_bind, ← FDist.exp_mul_left]
  refine D.exp_mono fun st _ => ?_
  simp only [nbhdK, FDist.prob_pure, sgK, FDist.prob_map]
  by_cases hx : x ∈ nbhdSet G st.1 ∧ y ∈ nbhdSet G st.1
  · rw [ite_eq_left hx, mul_one]
    set k := hOfU n d t (nbhdSet G st.1) with hk
    have h1 : ((FDist.uniform V).pi hmax).prob
        (fun ω => x ∈ sgSet G n d mm t st.1 ω ∧ y ∈ sgSet G n d mm t st.1 ω) ≤
        ((FDist.uniform V).pi hmax).prob
          (fun ω => x ∈ unionF G k ω ∧ y ∈ unionF G k ω) :=
      FDist.prob_mono _ fun ω _ hω => ⟨(mem_inter.1 (sgSet_sub mm t st.1 ω hω.1)).2,
        (mem_inter.1 (sgSet_sub mm t st.1 ω hω.2)).2⟩
    refine h1.trans ?_
    unfold unionF
    refine (FDist.prob_pi_castLE (FDist.uniform V) (min_le_right _ _)
      (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys)).le.trans ?_
    rcases Nat.eq_zero_or_pos (min k hmax) with h0 | h0
    · -- no neighbourhoods
      have : ((FDist.uniform V).pi (min k hmax)).prob
          (fun ys => x ∈ unionNbhd G ys ∧ y ∈ unionNbhd G ys) = 0 := by
        rw [← FDist.prob_false ((FDist.uniform V).pi (min k hmax))]
        refine FDist.prob_congr _ fun ys => ?_
        simp only [iff_false, not_and]
        intro hx'
        obtain ⟨j, -⟩ := mem_unionNbhd.1 hx'
        exact absurd j.2 (by omega)
      rw [this]
      positivity
    · refine (union_prob_pair_le h hP h0 hxy).trans ?_
      have hk1 : (1 : ℝ) ≤ min k hmax := by exact_mod_cast h0
      have hkm : ((min k hmax : ℕ) : ℝ) ≤ hmax := by exact_mod_cast min_le_right _ _
      have e : (if G.Adj x y then (1 : ℝ) else 0) = adjI G x y := rfl
      rw [e]
      have h2 : (((min k hmax : ℕ) : ℝ) * ((d : ℝ) / n)) ^ 2 ≤ (hmax * ((d : ℝ) / n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hkm (by positivity)) 2
      have h3 : 1 + R * adjI G x y / ((min k hmax : ℕ) : ℝ) ≤ 1 + R * adjI G x y := by
        have : R * adjI G x y / ((min k hmax : ℕ) : ℝ) ≤ R * adjI G x y :=
          div_le_self (by positivity) hk1
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by positivity)
        (by positivity)
  · rw [ite_eq_right hx, mul_zero]
    have h1 : ((FDist.uniform V).pi hmax).prob
        (fun ω => x ∈ sgSet G n d mm t st.1 ω ∧ y ∈ sgSet G n d mm t st.1 ω) ≤
        ((FDist.uniform V).pi hmax).prob (fun _ => False) :=
      FDist.prob_mono _ fun ω _ hω => hx ⟨(mem_inter.1 (sgSet_sub mm t st.1 ω hω.1)).1,
        (mem_inter.1 (sgSet_sub mm t st.1 ω hω.2)).1⟩
    rwa [FDist.prob_false] at h1

/-- Outcomes of the step: killed or at scale `t`, visible, with `hmax` more defining vertices. -/
theorem sg_allSupp {hmax : ℕ} (mm t : ℝ) (st : St V) {c : ℕ}
    (hvis : Vis G st.2 st.1) (hc : #st.2 ≤ c) :
    (sgK G n d hmax mm t st).AllSupp fun st' => (st'.1 = ∅ ∨ sgGood G t mm st'.1) ∧
      st'.1 ⊆ nbhdSet G st.1 ∧ (Vis G st'.2 st'.1) ∧ #st'.2 ≤ c + hmax := by
  unfold sgK
  refine FDist.allSupp_map fun ω _ => ?_
  refine ⟨sgSet_good mm t st.1 ω, (sgSet_sub mm t st.1 ω).trans inter_subset_left,
    ?_, ?_⟩
  · rcases sgSet_cases (G := G) (n := n) (d := d) mm t st.1 ω with h0 | ⟨-, he⟩
    · rw [h0]; exact vis_empty
    · rw [he]
      unfold sgCand
      refine (hvis.nbhdSet.mono subset_union_left).inter ?_
      unfold unionF unionNbhd
      exact Vis.biUnion fun i _ => vis_nbhd (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  · refine (card_union_le _ _).trans ?_
    have : #(univ.image ω) ≤ hmax := card_image_le.trans (by simp)
    omega

end Incl

/-! ### Lemma 8.3 with the factor `1/h` -/

section Good

variable [Nonempty V]

open Classical in
/-- **One union step** (Lemma 8.3). If `t ≥ 1`, `(d/n)|S| ≤ t/4` and `|S| ≥ 8t`, then with
`h = ⌈2nt/(d|S|)⌉` the result is at scale `t` with probability at least
`1 - (9/t + 41Rν(S)/h + (81/8)(1 + R/h)ν(S)t/m)`. -/
theorem prob_goodU_sharp (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) {t : ℝ} (ht : 1 ≤ t) (S : Finset V)
    (hS1 : (d : ℝ) / n * #S ≤ t / 4) (hS2 : 8 * t ≤ #S) :
    1 - (9 / t + 41 * R * nu G S / hOfU n d t S +
      81 / 8 * (1 + R / hOfU n d t S) * nu G S * t / m) ≤
      ((FDist.uniform V).pi (hOfU n d t S)).prob
        fun ys => sgGood G t m (S ∩ unionNbhd G ys) := by
  set k := hOfU n d t S with hk
  set D := (FDist.uniform V).pi k
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by
    have : (0 : ℝ) < #S := by linarith
    positivity)
  have hconc := union_conc h hP hn hd hdn ht S hS1 hS2 (k := k) rfl
  have hkS : k * ((d : ℝ) / n) * #S ≤ 9 * t / 4 := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hS0 : (0 : ℝ) < #S := by linarith
    have : (k : ℝ) < 2 * n * t / (d * #S) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (k : ℝ) * (d * #S) < (2 * n * t / (d * #S) + 1) * (d * #S) :=
      mul_lt_mul_of_pos_right this (by positivity)
    have e2 : (2 * n * t / (d * #S) + 1) * (d * #S) = 2 * n * t + d * #S := by field_simp
    rw [e2] at h2
    have e3 : k * ((d : ℝ) / n) * #S = k * (d * #S) / n := by ring
    rw [e3, div_le_iff₀ hnR]
    have h3 : (d : ℝ) * #S ≤ t / 4 * n := by
      have := hS1; rw [div_mul_eq_mul_div, div_le_iff₀ hnR] at this; linarith
    linarith
  have hedge := union_edges h hP hk1 S hkS
  have hmt : 0 < m * t := by positivity
  have hmk := D.markov' (f := fun ys => (eST G (S ∩ unionNbhd G ys) (S ∩ unionNbhd G ys) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hmt
  have hE : D.prob (fun ys => m * t < eST G (S ∩ unionNbhd G ys) (S ∩ unionNbhd G ys)) ≤
      81 / 8 * (1 + R / k) * nu G S * t / m := by
    refine hmk.trans ?_
    rw [div_le_iff₀ hmt]
    have e : 81 / 8 * (1 + R / k) * nu G S * t / m * (m * t) =
        (81 / 8) * (1 + R / k) * nu G S * t ^ 2 := by
      field_simp
    rw [e]; exact hedge
  have hsplit : D.prob (fun ys => ¬ sgGood G t m (S ∩ unionNbhd G ys)) ≤
      D.prob (fun ys => ¬ (t ≤ #(S ∩ unionNbhd G ys) ∧ (#(S ∩ unionNbhd G ys) : ℝ) ≤ 4 * t)) +
      D.prob (fun ys => m * t < eST G (S ∩ unionNbhd G ys) (S ∩ unionNbhd G ys)) := by
    refine le_trans (D.prob_mono fun ys _ hf => ?_) (D.prob_or_le _ _)
    unfold sgGood at hf
    by_cases hs : t ≤ #(S ∩ unionNbhd G ys) ∧ (#(S ∩ unionNbhd G ys) : ℝ) ≤ 4 * t
    · right; push Not at hf; exact hf hs.1 hs.2
    · left; exact hs
  rw [D.prob_not] at hsplit
  linarith

end Good

/-! ### One step from a set at scale `v` -/

/-- The constant `K` of Lemma 8.1 with `C₁ = 4`, `M = 1`. -/
noncomputable def KN (C₀ : ℝ) : ℝ := 4 + 4 ^ 2 * 1 + 2 * C₀

/-- The constant `K'` of Lemma 8.1 with `C₁ = 4`, `M = 1`. -/
noncomputable def KP (C₀ : ℝ) : ℝ := KN C₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2))

/-- The failure bound of one step. -/
noncomputable def sgFail (C₀ f c₁ m : ℝ) : ℝ :=
  18 / f + 164 * KP C₀ * C₀ / f +
    81 / 8 * KP C₀ * (1 / m + f * c₁ / m + 2 * C₀ / f + 2 * C₀ * c₁)

theorem KN_pos {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 < KN C₀ := by unfold KN; positivity

theorem KP_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ KP C₀ := by unfold KP; positivity

/-- The failure terms of one step, as numbers. -/
theorem sg_fail_le {C₀ f c₁ m R κ v t k ν dn : ℝ} (hC₀ : 1 ≤ C₀) (hf : 0 < f) (hm : 1 ≤ m)
    (_hc₁ : 0 ≤ c₁) (hR : 0 ≤ R) (hκ : 1 / 2 ≤ κ) (hκm : κ ≤ c₁ * m) (hv : 1 ≤ v)
    (hdn : 0 ≤ dn) (ht : t = f * κ * v) (hk : f / 2 ≤ k) (hν0 : 0 ≤ ν)
    (hν : ν ≤ KP C₀ * (dn + 1 / (m * v))) (hRd : R * dn ≤ C₀ / m) (hRm : R ≤ C₀ * m)
    (hdt : dn * t ≤ 1) :
    9 / t + 41 * R * ν / k + 81 / 8 * (1 + R / k) * ν * t / m ≤ sgFail C₀ f c₁ m := by
  have hKP := KP_nonneg (by linarith : (0 : ℝ) ≤ C₀)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hκ0 : 0 < κ := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have hm0 : 0 < m := by linarith
  -- `9/t ≤ 18/f`
  have h1 : 9 / t ≤ 18 / f := by
    rw [div_le_div_iff₀ ht0 hf, ht]
    have : f ≤ f * κ * v * 2 := by
      have h2 : 1 ≤ κ * v * 2 := by nlinarith
      nlinarith
    linarith
  -- `R ν ≤ 2 KP C₀`
  have hRν : R * ν ≤ 2 * KP C₀ * C₀ := by
    have h2 : R * ν ≤ R * (KP C₀ * (dn + 1 / (m * v))) := mul_le_mul_of_nonneg_left hν hR
    have h3 : R * (KP C₀ * (dn + 1 / (m * v))) = KP C₀ * (R * dn + R / (m * v)) := by ring
    have h4 : R * dn ≤ C₀ := hRd.trans (div_le_self (by linarith) hm)
    have h5 : R / (m * v) ≤ C₀ := by
      rw [div_le_iff₀ (by positivity)]
      have : C₀ * m ≤ C₀ * (m * v) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      linarith
    rw [h3] at h2
    have : KP C₀ * (R * dn + R / (m * v)) ≤ KP C₀ * (2 * C₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hKP
    linarith
  have h2 : 41 * R * ν / k ≤ 164 * KP C₀ * C₀ / f := by
    rw [div_le_div_iff₀ hk0 hf]
    have hRν0 : 0 ≤ R * ν := mul_nonneg hR hν0
    calc 41 * R * ν * f = 41 * (R * ν) * f := by ring
      _ ≤ 41 * (R * ν) * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 82 * (R * ν) * k := by ring
      _ ≤ 82 * (2 * KP C₀ * C₀) * k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRν (by norm_num)) hk0.le
      _ = 164 * KP C₀ * C₀ * k := by ring
  -- the edge term
  have hRk : R / k ≤ 2 * R / f := by
    rw [div_le_div_iff₀ hk0 hf]; nlinarith
  have h3 : 81 / 8 * (1 + R / k) * ν * t / m ≤
      81 / 8 * (1 + 2 * R / f) * (KP C₀ * (dn + 1 / (m * v))) * t / m := by
    have : (1 + R / k) * ν ≤ (1 + 2 * R / f) * (KP C₀ * (dn + 1 / (m * v))) :=
      mul_le_mul (by linarith) hν hν0 (by positivity)
    have e1 : 81 / 8 * (1 + R / k) * ν * t / m = 81 / 8 * ((1 + R / k) * ν) * (t / m) := by ring
    have e2 : 81 / 8 * (1 + 2 * R / f) * (KP C₀ * (dn + 1 / (m * v))) * t / m =
        81 / 8 * ((1 + 2 * R / f) * (KP C₀ * (dn + 1 / (m * v)))) * (t / m) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num))
      (by positivity)
  have e3 : 81 / 8 * (1 + 2 * R / f) * (KP C₀ * (dn + 1 / (m * v))) * t / m =
      81 / 8 * KP C₀ * (dn * t / m + f * κ / m ^ 2 + 2 / f * (R / m) * (dn * t) +
        2 * R * κ / m ^ 2) := by
    rw [ht]; field_simp; ring
  have h4 : dn * t / m ≤ 1 / m := div_le_div_of_nonneg_right hdt hm0.le
  have h5 : f * κ / m ^ 2 ≤ f * c₁ / m := by
    rw [div_le_div_iff₀ (by positivity) hm0]
    have : f * κ * m ≤ f * (c₁ * m) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκm hf.le) hm0.le
    nlinarith
  have h6 : 2 / f * (R / m) * (dn * t) ≤ 2 * C₀ / f := by
    have hRm' : R / m ≤ C₀ := by rw [div_le_iff₀ hm0]; linarith
    have hdt0 : 0 ≤ dn * t := by positivity
    calc 2 / f * (R / m) * (dn * t) ≤ 2 / f * C₀ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRm' (by positivity)) hdt hdt0 (by positivity)
      _ = 2 * C₀ / f := by ring
  have h7 : 2 * R * κ / m ^ 2 ≤ 2 * C₀ * c₁ := by
    rw [div_le_iff₀ (by positivity)]
    have : R * κ ≤ (C₀ * m) * (c₁ * m) := mul_le_mul hRm hκm hκ0.le (by positivity)
    nlinarith
  have h8 : 81 / 8 * KP C₀ * (dn * t / m + f * κ / m ^ 2 + 2 / f * (R / m) * (dn * t) +
      2 * R * κ / m ^ 2) ≤ 81 / 8 * KP C₀ * (1 / m + f * c₁ / m + 2 * C₀ / f + 2 * C₀ * c₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold sgFail
  linarith

open Classical in
/-- **One step of the growth from a singleton** succeeds with probability at least `1/2`. -/
theorem sg_step_good [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n) {hmax : ℕ} {f c₁ v : ℝ} (hf : 16 ≤ f)
    (hc₁ : 0 ≤ c₁) (hv : 1 ≤ v) (hdv : (d : ℝ) * v / n ≤ 1)
    (hdt : (d : ℝ) / n * (f * ((d : ℝ) ^ 2 / n) * v) ≤ 1)
    (hNd : 8 * f * KN C₀ * d ≤ n) (hh : 2 * f * KN C₀ ≤ hmax) (hκ : (d : ℝ) ^ 2 / n ≤ c₁ * m)
    (hfail : sgFail C₀ f c₁ m ≤ 1 / 2)
    (U W : Finset V) (hU : sgGood G v m U) :
    1 / 2 ≤ (sgK G n d hmax m (f * ((d : ℝ) ^ 2 / n) * v) (U, W)).prob
      fun st => st.1.Nonempty := by
  obtain ⟨hm1, hC₀, hRd, hR2, hdn', hn2, hm2, hℓd, hμn⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR1 := hP.R_ge
  have hκ0 := hP.kappa_lo
  obtain ⟨hU1, hU2, hU3⟩ := hU
  have hv0 : 0 < v := by linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  rw [← hκdef] at hdt hκ hκ0 ⊢
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = f * κ * v := ⟨_, rfl⟩
  rw [← htdef] at hdt ⊢
  have ht8 : 8 ≤ t := by
    rw [htdef]
    have : 1 / 2 * 1 ≤ κ * v := mul_le_mul hκ0 hv (by norm_num) (by linarith)
    nlinarith
  have ht1 : 1 ≤ t := by linarith
  -- Lemma 8.1 for `S = N(U)`
  obtain ⟨g1, g2, g3⟩ := nbhd_fixed h hP hn hd (C₁ := 4) (M := 1) hv0 U hU1 hU2 hU3 hdv
  obtain ⟨S, hS⟩ : ∃ S, S = nbhdSet G U := ⟨_, rfl⟩
  rw [← hS] at g1 g2 g3
  have hKN : (4 : ℝ) + 4 ^ 2 * 1 + 2 * C₀ = KN C₀ := rfl
  rw [hKN] at g1 g3
  have hKP : KN C₀ ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) = KP C₀ := rfl
  rw [hKP] at g3
  have hKN0 := KN_pos (by linarith : (0 : ℝ) ≤ C₀)
  have hS0 : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) g1
  have g1' : (d : ℝ) * v ≤ KN C₀ * #S := by
    have := (div_le_iff₀ hKN0).1 g1; linarith
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hκv0 : 0 ≤ κ * v := mul_nonneg (by linarith) (by linarith)
  -- the conditions of Lemma 8.3
  have hS1 : (d : ℝ) / n * #S ≤ t / 4 := by
    have h1 : (d : ℝ) / n * #S ≤ (d : ℝ) / n * (4 * d * v) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast g2) (by positivity)
    have e : (d : ℝ) / n * (4 * d * v) = 4 * (κ * v) := by rw [hκdef]; ring
    rw [e] at h1
    have : 4 * (κ * v) ≤ t / 4 := by
      rw [htdef]; nlinarith
    linarith
  have hS2 : 8 * t ≤ #S := by
    have h1 : 8 * f * KN C₀ * d * (d * v) ≤ n * (d * v) :=
      mul_le_mul_of_nonneg_right hNd (by positivity)
    have e : 8 * t * KN C₀ * n = 8 * f * KN C₀ * d * (d * v) := by
      rw [htdef, hκdef]; field_simp
    have h2 : 8 * t * KN C₀ * n ≤ KN C₀ * #S * n := by
      have : n * (d * v) ≤ n * (KN C₀ * #S) := mul_le_mul_of_nonneg_left g1' (by positivity)
      linarith only [e, h1, this]
    have h3 : 8 * t * KN C₀ ≤ KN C₀ * #S := le_of_mul_le_mul_right h2 hnR
    exact le_of_mul_le_mul_left (show KN C₀ * (8 * t) ≤ KN C₀ * #S by linarith) hKN0
  -- the number of neighbourhoods
  have e2 : 2 * n * t = 2 * f * (d * (d * v)) := by
    rw [htdef, hκdef]; field_simp
  have hk_le : hOfU n d t S ≤ hmax := by
    unfold hOfU
    rw [Nat.ceil_le]
    refine le_trans ?_ hh
    rw [div_le_iff₀ (by positivity), e2]
    have h1 : 2 * f * (d * (d * v)) ≤ 2 * f * (d * (KN C₀ * #S)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1' hdR.le) (by positivity)
    have e3 : 2 * f * (d * (KN C₀ * #S)) = 2 * f * KN C₀ * (d * #S) := by ring
    linarith
  have hk_ge : f / 2 ≤ hOfU n d t S := by
    unfold hOfU
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity), e2]
    have h1 : f / 2 * (d * #S) ≤ f / 2 * (d * (4 * d * v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast g2) hdR.le)
        (by positivity)
    have e3 : f / 2 * (d * (4 * d * v)) = 2 * f * (d * (d * v)) := by ring
    linarith
  -- the failure bound
  have hgood := prob_goodU_sharp (m := m) h hP hn hd hdn ht1 S hS1 hS2
  have hfail' := sg_fail_le (C₀ := C₀) (f := f) (c₁ := c₁) (m := m) (R := R) (κ := κ) (v := v)
    (t := t) (k := hOfU n d t S) (ν := nu G S) (dn := (d : ℝ) / n) hC₀ (by linarith) hm1 hc₁
    (by linarith) hκ0 hκ hv (by positivity) htdef hk_ge (nu_nonneg S) g3
    (by rw [← mul_div_assoc]; exact hRd) hP.R_le hdt
  -- the step succeeds on the good event
  have hrw : ((FDist.uniform V).pi (hOfU n d t S)).prob
      (fun ys => sgGood G t m (S ∩ unionNbhd G ys)) ≤
      (sgK G n d hmax m t (U, W)).prob fun st => st.1.Nonempty := by
    unfold sgK
    rw [FDist.prob_map]
    rw [← FDist.prob_pi_castLE (FDist.uniform V) hk_le
      (fun ys => sgGood G t m (S ∩ unionNbhd G ys))]
    refine FDist.prob_mono _ fun ω _ hω => ?_
    have hc : sgCand G n d t U ω = S ∩ unionNbhd G fun c => ω (Fin.castLE hk_le c) := by
      unfold sgCand; rw [← hS, unionF_eq hk_le]
    simp only
    unfold sgSet
    rw [ite_eq_left (by rw [hc]; exact hω), hc]
    refine Finset.card_pos.1 ?_
    have h1 : t ≤ (#(S ∩ unionNbhd G fun c => ω (Fin.castLE hk_le c)) : ℝ) := hω.1
    exact Nat.cast_pos.1 (lt_of_lt_of_le (by linarith) h1)
  linarith
