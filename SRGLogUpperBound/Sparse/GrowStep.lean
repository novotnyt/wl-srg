/-
# The steps of the growth recursion (Construction 9.1)

* `goodF τ L S S'` — condition `(9.1)` for an intersection `S' = S ∩ F`:
  `τ|S|/2 ≤ |S'| ≤ 3τ|S|` and `ν(S') ≤ L ν(S)`;
* `goodU t m S S'` — the requirement on the result of a union step: `t ≤ |S'| ≤ 4t` and
  `e(S', S') ≤ mt`;
* `interSeq F good D i` — `i` successive intersections with fresh samples from `F`, each conditioned
  on `good`.

`prob_goodF`: under (F1) and (F2), an intersection satisfies `(9.1)` with probability at least
`1 - 2/(100I)` (the size part by (F2), the density part by Markov's inequality with `L = 400IE`).
`interSeq_spec`: sizes, densities, visibility, the number of defining vertices and inclusion
probabilities after `i` intersections. `prob_goodU`, `unionStep_spec`: the same for the union
step, using Lemma 8.3.
-/
import SRGLogUpperBound.Sparse.Kernel
import SRGLogUpperBound.Sparse.Schedule

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- Condition `(9.1)` for one intersection. -/
def goodF (τ L : ℝ) (S S' : Finset V) : Prop :=
  τ * #S / 2 ≤ #S' ∧ (#S' : ℝ) ≤ 3 * τ * #S ∧ nu G S' ≤ L * nu G S

variable (G) in
/-- The requirement on the result of a union step. -/
def goodU (t mm : ℝ) (_S S' : Finset V) : Prop :=
  t ≤ #S' ∧ (#S' : ℝ) ≤ 4 * t ∧ (eST G S' S' : ℝ) ≤ mm * t

/-- The number of random neighbourhoods in a union step, `h = ⌈2nt/(d|S|)⌉`. -/
noncomputable def hOfU (n d : ℕ) (t : ℝ) (S : Finset V) : ℕ := ⌈2 * n * t / (d * #S)⌉₊

/-- `i` successive intersections with fresh samples from `F`. -/
noncomputable def interSeq (F : FDist (St V)) (good : Finset V → Finset V → Prop)
    (D : FDist (St V)) : ℕ → FDist (St V)
  | 0 => D
  | i + 1 => (interSeq F good D i).bind (interK F good)

omit [Fintype V] [DecidableEq V] in
theorem nu_nonneg (S : Finset V) : 0 ≤ nu G S := by unfold nu; positivity

omit [Fintype V] in
theorem eST_inter_le (S T : Finset V) : eST G (S ∩ T) (S ∩ T) ≤ eST G S S :=
  eST_mono inter_subset_left inter_subset_left

/-! ### Intersections -/

open Classical in
/-- **One intersection.** Under (F1) and (F2) for `S`, `(9.1)` holds with probability at least
`1 - 2/(100I)`. -/
theorem prob_goodF (F : FDist (St V)) {τ E : ℝ} {I : ℕ} (hI : 1 ≤ I) (hτ : 0 < τ) (hE : 0 < E)
    (hF1 : ∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2) (S : Finset V)
    (hF2 : 1 - 1 / (100 * I) ≤
      F.prob fun f => τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S) :
    1 - 2 / (100 * I) ≤ F.prob fun f => goodF G τ (400 * I * E) S (S ∩ f.1) := by
  have hIR : (1 : ℝ) ≤ I := by exact_mod_cast hI
  set L : ℝ := 400 * I * E with hL
  have hL0 : 0 < L := by positivity
  -- the density part fails with probability at most `1/(100I)`
  have hdens : F.prob (fun f => (τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S) ∧
      ¬ nu G (S ∩ f.1) ≤ L * nu G S) ≤ 1 / (100 * I) := by
    rcases (eST G S S).eq_zero_or_pos with he | he
    · -- no edges: the density condition always holds
      refine le_trans (F.prob_mono fun f _ hf => ?_) (by rw [F.prob_false]; positivity)
      exact hf.2 (by
        have : eST G (S ∩ f.1) (S ∩ f.1) = 0 := Nat.eq_zero_of_le_zero (he ▸ eST_inter_le S f.1)
        unfold nu; rw [this]; simp only [Nat.cast_zero, zero_div]
        exact mul_nonneg hL0.le (nu_nonneg S))
    · have heR : (0 : ℝ) < eST G S S := by exact_mod_cast he
      have hS0 : (0 : ℝ) < #S := by
        have : 0 < #S := by
          rcases (#S).eq_zero_or_pos with h0 | h0
          · rw [card_eq_zero.1 h0] at he; simp [eST] at he
          · exact h0
        exact_mod_cast this
      have hthr : 0 < L / 4 * τ ^ 2 * eST G S S := by positivity
      have hmk := F.markov' (f := fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hthr
      refine le_trans (F.prob_mono fun f _ hf => ?_) (hmk.trans ?_)
      · -- on the size event, a density failure forces many edges
        obtain ⟨⟨hs1, -⟩, hs2⟩ := hf
        unfold nu at hs2
        push Not at hs2
        have hS'0 : 0 < (#(S ∩ f.1) : ℝ) := lt_of_lt_of_le (by positivity) hs1
        rw [lt_div_iff₀ (by positivity)] at hs2
        have h1 : (τ * #S / 2) ^ 2 ≤ (#(S ∩ f.1) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
        have h2 : L * (eST G S S / (#S : ℝ) ^ 2) * (τ * #S / 2) ^ 2 = L / 4 * τ ^ 2 * eST G S S := by
          field_simp; ring
        have h3 : L * (eST G S S / (#S : ℝ) ^ 2) * (τ * #S / 2) ^ 2 ≤
            L * (eST G S S / (#S : ℝ) ^ 2) * (#(S ∩ f.1) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      · -- `𝔼 e(S ∩ F, S ∩ F) ≤ Eτ² e(S,S)`
        rw [exp_eST_inter, div_le_iff₀ hthr]
        have h1 : ∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2),
            F.prob (fun f => p.1 ∈ f.1 ∧ p.2 ∈ f.1) ≤ eST G S S * (E * τ ^ 2) := by
          refine (sum_le_sum fun p hp => hF1 p.1 p.2 (G.ne_of_adj (mem_filter.1 hp).2)).trans ?_
          rw [sum_const, nsmul_eq_mul]; rfl
        have e : 1 / (100 * I) * (L / 4 * τ ^ 2 * eST G S S) = eST G S S * (E * τ ^ 2) := by
          rw [hL]; field_simp; ring
        rw [e]; exact h1
  -- combine
  have hsplit : F.prob (fun f => ¬ goodF G τ L S (S ∩ f.1)) ≤
      F.prob (fun f => ¬ (τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S)) +
      F.prob (fun f => (τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S) ∧
        ¬ nu G (S ∩ f.1) ≤ L * nu G S) := by
    refine le_trans (F.prob_mono fun f _ hf => ?_) (F.prob_or_le _ _)
    unfold goodF at hf
    by_cases hs : τ * #S / 2 ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S
    · exact Or.inr ⟨hs, fun hd => hf ⟨hs.1, hs.2, hd⟩⟩
    · exact Or.inl hs
  rw [F.prob_not] at hsplit
  rw [F.prob_not] at hsplit
  have : 2 / (100 * (I : ℝ)) = 1 / (100 * I) + 1 / (100 * I) := by ring
  linarith

open Classical in
/-- **`i` intersections.** -/
theorem interSeq_spec (F : FDist (St V)) {τ L H E : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hL : 1 ≤ L)
    (hF1 : ∀ x, incl F x ≤ H * τ) (hF1' : ∀ x y, x ≠ y → incl2 F x y ≤ E * τ ^ 2) {b : ℕ}
    (hFvis : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b) (D : FDist (St V)) {A B νB : ℝ}
    (hA : 0 ≤ A) (hνB : 0 ≤ νB) (c : ℕ)
    (hD : D.AllSupp fun st => A ≤ #st.1 ∧ (#st.1 : ℝ) ≤ B ∧ nu G st.1 ≤ νB ∧
      Vis G st.2 st.1 ∧ #st.2 ≤ c) (i : ℕ)
    (hgood : ∀ S : Finset V, 0 < i → (τ / 2) ^ (i - 1) * A ≤ #S → nu G S ≤ L ^ (i - 1) * νB →
      1 / 2 ≤ F.prob fun f => goodF G τ L S (S ∩ f.1)) :
    (interSeq F (goodF G τ L) D i).AllSupp (fun st => (τ / 2) ^ i * A ≤ #st.1 ∧
      (#st.1 : ℝ) ≤ (3 * τ) ^ i * B ∧ nu G st.1 ≤ L ^ i * νB ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ c + i * b) ∧
    (∀ x, incl (interSeq F (goodF G τ L) D i) x ≤ (2 * H * τ) ^ i * incl D x) ∧
    (∀ x y, x ≠ y → incl2 (interSeq F (goodF G τ L) D i) x y ≤ (2 * E * τ ^ 2) ^ i * incl2 D x y) := by
  have key : ∀ q, q ≤ i → (interSeq F (goodF G τ L) D q).AllSupp (fun st => (τ / 2) ^ q * A ≤ #st.1 ∧
      (#st.1 : ℝ) ≤ (3 * τ) ^ q * B ∧ nu G st.1 ≤ L ^ q * νB ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ c + q * b) ∧
      (∀ x, incl (interSeq F (goodF G τ L) D q) x ≤ (2 * H * τ) ^ q * incl D x) ∧
      (∀ x y, x ≠ y → incl2 (interSeq F (goodF G τ L) D q) x y ≤
        (2 * E * τ ^ 2) ^ q * incl2 D x y) := by
    intro q
    induction q with
    | zero =>
      intro _
      refine ⟨hD.mono fun st h => ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1,
        h.2.2.2.1, by simpa using h.2.2.2.2⟩, fun x => by simp [interSeq],
        fun x y _ => by simp [interSeq]⟩
    | succ q ih =>
      intro hq
      obtain ⟨hI, hincl, hincl2⟩ := ih (by omega)
      -- the success probability before the `(q+1)`-st intersection
      have hα : ∀ st : St V, ((τ / 2) ^ q * A ≤ #st.1 ∧ (#st.1 : ℝ) ≤ (3 * τ) ^ q * B ∧
          nu G st.1 ≤ L ^ q * νB ∧ Vis G st.2 st.1 ∧ #st.2 ≤ c + q * b) →
          1 / 2 ≤ F.prob fun f => goodF G τ L st.1 (st.1 ∩ f.1) := by
        intro st hst
        refine hgood st.1 (by omega) (le_trans ?_ hst.1) (hst.2.2.1.trans ?_)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by linarith)
            (by omega)) hA
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) hνB
      refine ⟨?_, fun x => ?_, fun x y hxy => ?_⟩
      · refine hI.bind fun st hst => ?_
        have hpos : 0 < F.prob fun f => goodF G τ L st.1 (st.1 ∩ f.1) :=
          lt_of_lt_of_le (by norm_num) (hα st hst)
        refine (allSupp_interK F (goodF G τ L) st hpos hFvis hst.2.2.2.1).mono fun st' h => ?_
        obtain ⟨⟨hg1, hg2, hg3⟩, -, hvis, hcard⟩ := h
        refine ⟨?_, ?_, ?_, hvis, ?_⟩
        · calc (τ / 2) ^ (q + 1) * A = τ * ((τ / 2) ^ q * A) / 2 := by ring
            _ ≤ τ * #st.1 / 2 := by gcongr; exact hst.1
            _ ≤ #st'.1 := hg1
        · calc (#st'.1 : ℝ) ≤ 3 * τ * #st.1 := hg2
            _ ≤ 3 * τ * ((3 * τ) ^ q * B) := by gcongr; exact hst.2.1
            _ = (3 * τ) ^ (q + 1) * B := by ring
        · calc nu G st'.1 ≤ L * nu G st.1 := hg3
            _ ≤ L * (L ^ q * νB) := by gcongr; exact hst.2.2.1
            _ = L ^ (q + 1) * νB := by ring
        · have := hst.2.2.2.2; nlinarith
      · show incl ((interSeq F (goodF G τ L) D q).bind (interK F (goodF G τ L))) x ≤ _
        refine (incl_bind_interK _ F _ hI (by norm_num : (0 : ℝ) < 1 / 2) hα x).trans ?_
        have h1 : incl F x / (1 / 2) ≤ 2 * H * τ := by
          rw [div_le_iff₀ (by norm_num)]; linarith [hF1 x]
        calc incl F x / (1 / 2) * incl (interSeq F (goodF G τ L) D q) x ≤
            (2 * H * τ) * ((2 * H * τ) ^ q * incl D x) :=
              mul_le_mul h1 (hincl x) (incl_nonneg _ x) (by
                have := (incl_nonneg F x).trans (hF1 x); nlinarith)
          _ = (2 * H * τ) ^ (q + 1) * incl D x := by ring
      · show incl2 ((interSeq F (goodF G τ L) D q).bind (interK F (goodF G τ L))) x y ≤ _
        refine (incl2_bind_interK _ F _ hI (by norm_num : (0 : ℝ) < 1 / 2) hα x y).trans ?_
        have h1 : incl2 F x y / (1 / 2) ≤ 2 * E * τ ^ 2 := by
          rw [div_le_iff₀ (by norm_num)]; linarith [hF1' x y hxy]
        calc incl2 F x y / (1 / 2) * incl2 (interSeq F (goodF G τ L) D q) x y ≤
            (2 * E * τ ^ 2) * ((2 * E * τ ^ 2) ^ q * incl2 D x y) :=
              mul_le_mul h1 (hincl2 x y hxy) (incl2_nonneg _ x y) (by
                have := (incl2_nonneg F x y).trans (hF1' x y hxy); nlinarith)
          _ = (2 * E * τ ^ 2) ^ (q + 1) * incl2 D x y := by ring
  exact key i le_rfl

/-! ### The union step -/

section UnionStep

variable [Nonempty V]

open Classical in
/-- **One union step.** If `t ≥ 1`, `(d/n)|S| ≤ t/4` and `|S| ≥ 8t`, then with `h = ⌈2nt/(d|S|)⌉`
the result fails `goodU` with probability at most `9/t + 41Rν(S) + (81/4) R ν(S) t/m`. -/
theorem prob_goodU (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) {t : ℝ} (ht : 1 ≤ t) (S : Finset V)
    (hS1 : (d : ℝ) / n * #S ≤ t / 4) (hS2 : 8 * t ≤ #S) :
    1 - (9 / t + 41 * R * nu G S + 81 / 4 * R * nu G S * t / m) ≤
      ((FDist.uniform V).pi (hOfU n d t S)).prob
        fun ys => goodU G t m S (S ∩ unionNbhd G ys) := by
  set k := hOfU n d t S with hk
  set D := (FDist.uniform V).pi k
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hR1 := hP.R_ge
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 (by
    have : (0 : ℝ) < #S := by linarith
    positivity)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hconc := union_conc h hP hn hd hdn ht S hS1 hS2 (k := k) rfl
  -- the edge part, by Markov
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
      81 / 4 * R * nu G S * t / m := by
    refine hmk.trans ?_
    rw [div_le_iff₀ hmt]
    have hnu := nu_nonneg (G := G) S
    have h1 : (81 / 8) * (1 + R / k) * nu G S * t ^ 2 ≤ (81 / 8) * (2 * R) * nu G S * t ^ 2 := by
      have : 1 + R / k ≤ 2 * R := by
        have : R / k ≤ R := div_le_self (by linarith) hkR
        linarith
      gcongr
    have e : 81 / 4 * R * nu G S * t / m * (m * t) = (81 / 8) * (2 * R) * nu G S * t ^ 2 := by
      field_simp; ring
    rw [e]; exact hedge.trans h1
  -- combine
  have hsplit : D.prob (fun ys => ¬ goodU G t m S (S ∩ unionNbhd G ys)) ≤
      D.prob (fun ys => ¬ (t ≤ #(S ∩ unionNbhd G ys) ∧ (#(S ∩ unionNbhd G ys) : ℝ) ≤ 4 * t)) +
      D.prob (fun ys => m * t < eST G (S ∩ unionNbhd G ys) (S ∩ unionNbhd G ys)) := by
    refine le_trans (D.prob_mono fun ys _ hf => ?_) (D.prob_or_le _ _)
    unfold goodU at hf
    by_cases hs : t ≤ #(S ∩ unionNbhd G ys) ∧ (#(S ∩ unionNbhd G ys) : ℝ) ≤ 4 * t
    · right; push Not at hf; exact hf hs.1 hs.2
    · left; exact hs
  rw [D.prob_not] at hsplit
  have h41 : 41 * R * nu G S / k ≤ 41 * R * nu G S := by
    have : 0 ≤ 41 * R * nu G S := by have := nu_nonneg (G := G) S; positivity
    exact div_le_self this hkR
  linarith

open Classical in
/-- **The union step.** -/
theorem unionStep_spec (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hdn : d ≤ n) (D : FDist (St V)) (t : ℝ) {hmax c : ℕ} {Inv : Finset V → Prop}
    (hD : D.AllSupp fun st => Inv st.1 ∧ Vis G st.2 st.1 ∧ #st.2 ≤ c)
    (hgood : ∀ S, Inv S → 1 / 2 ≤ ((FDist.uniform V).pi (hOfU n d t S)).prob
      (fun ys => goodU G t m S (S ∩ unionNbhd G ys)) ∧ hOfU n d t S ≤ hmax) :
    (D.bind (unionK G (hOfU n d t) (goodU G t m))).AllSupp (fun st => t ≤ #st.1 ∧
      (#st.1 : ℝ) ≤ 4 * t ∧ (eST G st.1 st.1 : ℝ) ≤ m * t ∧ Vis G st.2 st.1 ∧
      #st.2 ≤ c + hmax) ∧
    (∀ x, incl (D.bind (unionK G (hOfU n d t) (goodU G t m))) x ≤
      2 * (hmax * ((d : ℝ) / n)) * incl D x) ∧
    (∀ x y, x ≠ y → incl2 (D.bind (unionK G (hOfU n d t) (goodU G t m))) x y ≤
      4 * (hmax * ((d : ℝ) / n)) ^ 2 * (1 + R * (if G.Adj x y then 1 else 0)) * incl2 D x y) := by
  refine ⟨?_, fun x => ?_, fun x y hxy => ?_⟩
  · refine hD.bind fun st hst => ?_
    obtain ⟨hα, hh⟩ := hgood st.1 hst.1
    have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hα
    refine (allSupp_unionK (G := G) (hOfU n d t) (goodU G t m) st hpos hst.2.1).mono
      fun st' h' => ?_
    obtain ⟨⟨g1, g2, g3⟩, -, hvis, hcard⟩ := h'
    exact ⟨g1, g2, g3, hvis, by have := hst.2.2; omega⟩
  · refine incl_bind_le D _ hD fun st hst => ?_
    obtain ⟨hα, hh⟩ := hgood st.1 hst.1
    refine (incl_unionK h hdn (hOfU n d t) (goodU G t m) st (by norm_num) hα hh x).trans ?_
    split_ifs <;> simp; ring_nf; rfl
  · refine incl2_bind_le D _ hD fun st hst => ?_
    obtain ⟨hα, hh⟩ := hgood st.1 hst.1
    refine (incl2_unionK h hP (hOfU n d t) (goodU G t m) st (by norm_num) hα hh hxy).trans ?_
    by_cases hxy' : x ∈ st.1 ∧ y ∈ st.1
    · rw [ite_eq_left hxy', ite_eq_left hxy']; exact le_of_eq (by ring)
    · rw [ite_eq_right hxy', ite_eq_right hxy']; simp

end UnionStep

end WLUpper
