/-
# Tools for the slow-growth constructions (Sections 10.4–10.5)

In the slow case the set `V` of Lemma 10.9 is built by pure existence: each step only needs an
outcome of positive probability. The tools:

* `keepB` — Lemma 10.6 together with control of a bad set `B` (`|S ∩ F ∩ B| ≤ η'|S ∩ F|`);
* `overshoot_ok` — the overshoot hypothesis of Lemma 10.6 from `(d/n)|S| ≥ X` and `Rν(S) ≤ Y`;
* `unionB` — a union step (Lemma 8.3) that also keeps at most half of the result in `B`;
* `unionCopies` — the union of `k` independent copies of a random set, with its inclusion
  probabilities.
-/
import SRGLogUpperBound.Sparse.Samples
import SRGLogUpperBound.Sparse.Finish
import SRGLogUpperBound.Sparse.Keep
import SRGLogUpperBound.Sparse.GrowStep

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-- An event of positive probability has an outcome. -/
theorem FDist.exists_of_prob_pos {α : Type*} [Fintype α] (D : FDist α) {P : α → Prop}
    [DecidablePred P] (h : 0 < D.prob P) : ∃ a, 0 < D.w a ∧ P a := by
  by_contra hc
  push Not at hc
  have := FDist.prob_eq_zero_of_allSupp (D := D) (P := P) fun a ha => hc a ha
  linarith

/-- `Pr(P ∧ Q) ≥ Pr(P) - Pr(¬Q)`. -/
theorem FDist.prob_and_ge {α : Type*} [Fintype α] (D : FDist α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    D.prob P - D.prob (fun a => ¬ Q a) ≤ D.prob (fun a => P a ∧ Q a) := by
  have : D.prob P ≤ D.prob (fun a => P a ∧ Q a) + D.prob (fun a => ¬ Q a) := by
    refine le_trans (D.prob_mono fun a _ h => ?_) (D.prob_or_le _ _)
    by_cases hq : Q a
    · exact Or.inl ⟨h, hq⟩
    · exact Or.inr hq
  linarith

/-! ### Lemma 10.6 with a bad set -/

open Classical in
/-- **Lemma 10.6 with a bad set**: with probability at least `c/2`, the conclusions of Lemma 10.6
hold and `|S ∩ F ∩ B| ≤ (2Pη/c²)|S ∩ F|`, where `c = keepC c₁`, `Pr(x ∈ F) ≤ Pτ` and
`|S ∩ B| ≤ η|S|`. -/
theorem keepB (F : FDist (St V)) {τ c₁ Q P η : ℝ} (S Ω B : Finset V) (hτ : 0 < τ)
    (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hSΩ : c₁ * #S ≤ #(S ∩ Ω)) (hS : 0 < #S)
    (hK1 : ∀ x ∈ Ω, c₁ * τ ≤ incl F x)
    (hK2 : F.exp (fun f => max 0 ((#(S ∩ f.1) : ℝ) - 2 * τ * #S)) ≤ c₁ ^ 2 / 12 * (τ * #S))
    (hQ : 0 ≤ Q) (hK3 : F.exp (fun f => (eST G (S ∩ f.1) (S ∩ f.1) : ℝ)) ≤ Q * τ ^ 2 * eST G S S)
    (hP : ∀ x, incl F x ≤ P * τ) (hP0 : 0 < P) (hη : 0 < η)
    (hSB : (#(S ∩ B) : ℝ) ≤ η * #S) :
    keepC c₁ / 2 ≤ F.prob (fun f => (keepC c₁ * τ * #S ≤ #(S ∩ f.1) ∧
      (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S ∧ keepC c₁ * #(S ∩ f.1) ≤ #(S ∩ f.1 ∩ Ω) ∧
      nu G (S ∩ f.1) ≤ Q / keepC c₁ * nu G S) ∧
      (#(S ∩ f.1 ∩ B) : ℝ) ≤ 2 * P * η / keepC c₁ ^ 2 * #(S ∩ f.1)) := by
  have hk := keep (G := G) F S Ω hτ hc₁ hc₁1 hSΩ hS hK1 hK2 hQ hK3
  have hkc : 0 < keepC c₁ := by unfold keepC; positivity
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS
  set c : ℝ := 2 * P * η * τ * #S / keepC c₁ with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  -- the bad part
  have hE : F.exp (fun f => (#(S ∩ f.1 ∩ B) : ℝ)) ≤ η * P * τ * #S := by
    have e : ∀ f : St V, S ∩ f.1 ∩ B = (S ∩ B) ∩ f.1 := fun f => by
      ext x; simp only [mem_inter]; tauto
    simp_rw [e]
    rw [exp_card_inter F (fun f => f.1) (S ∩ B)]
    calc ∑ x ∈ S ∩ B, F.prob (fun f => x ∈ f.1) ≤ ∑ _x ∈ S ∩ B, P * τ :=
          sum_le_sum fun x _ => hP x
      _ = #(S ∩ B) * (P * τ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ η * #S * (P * τ) := by gcongr
      _ = η * P * τ * #S := by ring
  have hbad : F.prob (fun f => c < (#(S ∩ f.1 ∩ B) : ℝ)) ≤ keepC c₁ / 2 := by
    refine (F.markov' (fun _ _ => Nat.cast_nonneg _) hc0).trans ?_
    rw [div_le_iff₀ hc0]
    calc F.exp (fun f => (#(S ∩ f.1 ∩ B) : ℝ)) ≤ η * P * τ * #S := hE
      _ = keepC c₁ / 2 * c := by rw [hc]; field_simp
  have h2 := FDist.prob_and_ge F
    (fun f => keepC c₁ * τ * #S ≤ #(S ∩ f.1) ∧ (#(S ∩ f.1) : ℝ) ≤ 3 * τ * #S ∧
      keepC c₁ * #(S ∩ f.1) ≤ #(S ∩ f.1 ∩ Ω) ∧ nu G (S ∩ f.1) ≤ Q / keepC c₁ * nu G S)
    (fun f => (#(S ∩ f.1 ∩ B) : ℝ) ≤ c)
  have h3 : F.prob (fun f => ¬ (#(S ∩ f.1 ∩ B) : ℝ) ≤ c) ≤ keepC c₁ / 2 :=
    le_trans (le_of_eq (F.prob_congr fun f => not_le)) hbad
  refine le_trans (by linarith) (h2.trans (F.prob_mono fun f _ hf => ⟨hf.1, ?_⟩))
  obtain ⟨⟨h1, -⟩, hB⟩ := hf
  refine hB.trans ?_
  calc c = 2 * P * η / keepC c₁ ^ 2 * (keepC c₁ * τ * #S) := by rw [hc]; field_simp
    _ ≤ 2 * P * η / keepC c₁ ^ 2 * #(S ∩ f.1) := by gcongr

/-- **The overshoot hypothesis of Lemma 10.6** for `F = N(U)`, from `(d/n)|S| ≥ X`, `Rν(S) ≤ Y`
and `P²(1/X + 2Y) ≤ (c²/12)²`, where `Pr(z ∈ U) ≤ Pu/n`. -/
theorem overshoot_ok [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (D : FDist (St V)) {u Pt c X Y : ℝ} (hu : 0 < u)
    (hD : D.AllSupp fun st => (#st.1 : ℝ) < 2 * u) (hp : ∀ z, incl D z ≤ Pt * u / n)
    (hPt : 0 ≤ Pt) (S : Finset V) (hX : 0 < X) (hSX : X ≤ (d : ℝ) / n * #S) (hY0 : 0 ≤ Y)
    (hY : R * nu G S ≤ Y) (hc : Pt ^ 2 * (1 / X + 2 * Y) ≤ (c ^ 2 / 12) ^ 2) :
    (D.map fun st => (nbhdSet G st.1, st.2)).exp
        (fun f => max 0 ((#(S ∩ f.1) : ℝ) - 2 * ((d : ℝ) * u / n) * #S)) ≤
      c ^ 2 / 12 * ((d : ℝ) * u / n * #S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (keep_overshoot h hP hn D hD hp S).trans ?_
  set a : ℝ := (d : ℝ) / n * #S with ha
  have ha0 : 0 < a := lt_of_lt_of_le hX hSX
  have hS0 : (0 : ℝ) < #S := by
    by_contra hc'; push Not at hc'
    have : (#S : ℝ) = 0 := le_antisymm hc' (Nat.cast_nonneg _)
    rw [ha, this, mul_zero] at ha0; exact lt_irrefl 0 ha0
  set W : ℝ := 1 / X + 2 * Y with hW
  have hW0 : 0 ≤ W := by positivity
  -- the radicand
  have hrad : a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S ≤ a ^ 2 * W := by
    have he : (eST G S S : ℝ) = nu G S * (#S : ℝ) ^ 2 := by
      unfold nu; field_simp
    have h1 : a ≤ a ^ 2 * (1 / X) := by
      rw [mul_one_div, le_div_iff₀ hX]; nlinarith
    have h2 : 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S ≤ a ^ 2 * (2 * Y) := by
      rw [he]
      have : 2 * R * ((d : ℝ) / n) ^ 2 * (nu G S * (#S : ℝ) ^ 2) = 2 * (R * nu G S) * a ^ 2 := by
        rw [ha]; ring
      rw [this]
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    rw [hW]; nlinarith
  have hsq : Real.sqrt (a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) ≤ a * Real.sqrt W := by
    calc Real.sqrt (a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) ≤ Real.sqrt (a ^ 2 * W) :=
          Real.sqrt_le_sqrt hrad
      _ = a * Real.sqrt W := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0.le]
  have hPW : Pt * Real.sqrt W ≤ c ^ 2 / 12 := by
    have h1 : Real.sqrt (Pt ^ 2 * W) ≤ Real.sqrt ((c ^ 2 / 12) ^ 2) := Real.sqrt_le_sqrt hc
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hPt, Real.sqrt_sq (by positivity)] at h1
  calc Pt * u / n * n * Real.sqrt (a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S) =
        u * (Pt * Real.sqrt (a + 2 * R * ((d : ℝ) / n) ^ 2 * eST G S S)) := by field_simp
    _ ≤ u * (Pt * (a * Real.sqrt W)) := by gcongr
    _ = u * a * (Pt * Real.sqrt W) := by ring
    _ ≤ u * a * (c ^ 2 / 12) := by gcongr
    _ = c ^ 2 / 12 * ((d : ℝ) * u / n * #S) := by rw [ha]; ring

/-! ### The union step with a bad set -/

section UnionB

variable [Nonempty V]

open Classical in
/-- **A union step avoiding a bad set**: if `|S ∩ B| ≤ |S|/18` and the failure bound of
`prob_goodU` is at most `1/2`, some outcome of the union step is good and has at most half of
its vertices in `B`. -/
theorem unionB (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) {t : ℝ} (ht : 1 ≤ t) (S B : Finset V)
    (hS1 : (d : ℝ) / n * #S ≤ t / 4) (hS2 : 8 * t ≤ #S) (hSB : (#(S ∩ B) : ℝ) ≤ #S / 18)
    (hfail : 9 / t + 41 * R * nu G S + 81 / 4 * R * nu G S * t / m ≤ 1 / 2) :
    ∃ ys : Fin (hOfU n d t S) → V, goodU G t m S (S ∩ unionNbhd G ys) ∧
      (#(S ∩ unionNbhd G ys ∩ B) : ℝ) ≤ #(S ∩ unionNbhd G ys) / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hS0 : (0 : ℝ) < #S := by linarith
  set k := hOfU n d t S with hk
  set D := (FDist.uniform V).pi k
  have hgood := prob_goodU h hP hn hd hdn ht S hS1 hS2
  rw [← hk] at hgood
  -- `k (d/n) |S| ≤ 9t/4`
  have hkS : k * ((d : ℝ) / n) * #S ≤ 9 * t / 4 := by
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
  -- the bad part, by Markov
  have hE : D.exp (fun ys => (#(S ∩ unionNbhd G ys ∩ B) : ℝ)) ≤ t / 8 := by
    have e : ∀ ys : Fin k → V, S ∩ unionNbhd G ys ∩ B = (S ∩ B) ∩ unionNbhd G ys := fun ys => by
      ext x; simp only [mem_inter]; tauto
    simp_rw [e]
    rw [exp_card_inter D (fun ys => unionNbhd G ys) (S ∩ B)]
    calc ∑ x ∈ S ∩ B, D.prob (fun ys => x ∈ unionNbhd G ys) ≤ ∑ _x ∈ S ∩ B, k * ((d : ℝ) / n) :=
          sum_le_sum fun x _ => union_prob_le h hdn k x
      _ = #(S ∩ B) * (k * ((d : ℝ) / n)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #S / 18 * (k * ((d : ℝ) / n)) := by gcongr
      _ = (k * ((d : ℝ) / n) * #S) / 18 := by ring
      _ ≤ (9 * t / 4) / 18 := by gcongr
      _ = t / 8 := by ring
  have hbad : D.prob (fun ys => t / 2 < (#(S ∩ unionNbhd G ys ∩ B) : ℝ)) ≤ 1 / 4 := by
    have ht2 : 0 < t / 2 := by linarith
    refine (D.markov' (fun _ _ => Nat.cast_nonneg _) ht2).trans ?_
    rw [div_le_iff₀ ht2]; linarith
  have h2 := FDist.prob_and_ge D (fun ys => goodU G t m S (S ∩ unionNbhd G ys))
    (fun ys => (#(S ∩ unionNbhd G ys ∩ B) : ℝ) ≤ t / 2)
  have h3 : D.prob (fun ys => ¬ (#(S ∩ unionNbhd G ys ∩ B) : ℝ) ≤ t / 2) ≤ 1 / 4 :=
    le_trans (le_of_eq (D.prob_congr fun ys => not_le)) hbad
  have hpos : 0 < D.prob (fun ys => goodU G t m S (S ∩ unionNbhd G ys) ∧
      (#(S ∩ unionNbhd G ys ∩ B) : ℝ) ≤ t / 2) := by linarith
  obtain ⟨ys, -, hg, hb⟩ := D.exists_of_prob_pos hpos
  exact ⟨ys, hg, hb.trans (by have := hg.1; linarith)⟩

end UnionB

/-! ### Unions of independent copies -/

/-- The union of `k` independent copies of a random set (with the union of their defining
vertices). -/
noncomputable def unionCopies (F : FDist (St V)) (k : ℕ) : FDist (St V) :=
  (F.pi k).map fun fs => (univ.biUnion fun i => (fs i).1, univ.biUnion fun i => (fs i).2)

theorem unionCopies_supp (F : FDist (St V)) (k : ℕ) {b : ℕ}
    (hF : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b) :
    (unionCopies F k).AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ k * b := by
  refine FDist.allSupp_map fun fs hfs => ⟨?_, ?_⟩
  · refine Vis.biUnion fun i _ => ?_
    exact (hF (fs i) (FDist.pi_supp hfs i)).1.mono (subset_biUnion_of_mem (fun i => (fs i).2)
      (mem_univ i))
  · refine card_biUnion_le.trans ?_
    calc ∑ i, #(fs i).2 ≤ ∑ _i : Fin k, b := sum_le_sum fun i _ =>
          (hF (fs i) (FDist.pi_supp hfs i)).2
      _ = k * b := by simp

open Classical in
/-- `Pr(x ∈ F*) ≤ k Pr(x ∈ F)`. -/
theorem incl_unionCopies_le (F : FDist (St V)) (k : ℕ) (x : V) :
    incl (unionCopies F k) x ≤ k * incl F x := by
  have e : ∀ i : Fin k, (F.pi k).prob (fun fs => x ∈ (fs i).1) = F.prob (fun f => x ∈ f.1) := by
    intro i
    rw [FDist.prob_eq_exp, FDist.prob_eq_exp]
    exact FDist.exp_pi_apply F k i (fun f => if x ∈ f.1 then (1 : ℝ) else 0)
  calc incl (unionCopies F k) x = (F.pi k).prob (fun fs => ∃ i ∈ univ, x ∈ (fs i).1) := by
        unfold incl unionCopies
        rw [FDist.prob_map]
        exact FDist.prob_congr _ fun fs => by simp [mem_biUnion]
    _ ≤ ∑ i ∈ univ, (F.pi k).prob (fun fs => x ∈ (fs i).1) := by
        convert FDist.prob_exists_le (F.pi k) univ (fun i fs => x ∈ (fs i).1)
    _ = k * incl F x := by
        rw [sum_congr rfl fun i _ => e i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

open Classical in
/-- `Pr(x ∈ F*) ≥ kp - (kp)²/2` with `p = Pr(x ∈ F)`. -/
theorem incl_unionCopies_ge (F : FDist (St V)) (k : ℕ) (x : V) :
    k * incl F x - (k * incl F x) ^ 2 / 2 ≤ incl (unionCopies F k) x := by
  have hA : (F.pi k).prob (fun fs => ∀ i, ¬ x ∈ (fs i).1) = (1 - incl F x) ^ k := by
    rw [FDist.prob_pi_forall F k (fun _ f => ¬ x ∈ f.1) _ fun fs => Iff.rfl]
    simp only [FDist.prob_not, prod_const, card_univ, Fintype.card_fin, incl]
  have h1 : incl (unionCopies F k) x = 1 - (1 - incl F x) ^ k := by
    rw [← hA, ← FDist.prob_not]
    unfold incl unionCopies
    rw [FDist.prob_map]
    exact FDist.prob_congr _ fun fs => by simp [mem_biUnion]
  rw [h1]
  have := one_sub_pow_le (incl_nonneg F x) (FDist.prob_le_one _ _) k
  linarith

open Classical in
/-- `Pr(x, y ∈ F*) ≤ k Pr(x, y ∈ F) + k² Pr(x ∈ F) Pr(y ∈ F)`. -/
theorem incl2_unionCopies_le (F : FDist (St V)) (k : ℕ) (x y : V) :
    incl2 (unionCopies F k) x y ≤ k * incl2 F x y + (k : ℝ) ^ 2 * (incl F x * incl F y) := by
  set Z := F.pi k
  set P₁ : Fin k → (Fin k → St V) → Prop := fun i fs => x ∈ (fs i).1 ∧ y ∈ (fs i).1
  set P₂ : Fin k × Fin k → (Fin k → St V) → Prop := fun p fs => x ∈ (fs p.1).1 ∧ y ∈ (fs p.2).1
  set S₂ := (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
  have e0 : incl2 (unionCopies F k) x y = Z.prob (fun fs =>
      (∃ i, x ∈ (fs i).1) ∧ ∃ i, y ∈ (fs i).1) := by
    unfold incl2 unionCopies
    rw [FDist.prob_map]
    exact FDist.prob_congr _ fun fs => by simp [mem_biUnion]
  rw [e0]
  have hsplit := FDist.prob_le_sum₂ Z univ S₂
    (fun fs => (∃ i, x ∈ (fs i).1) ∧ ∃ i, y ∈ (fs i).1) P₁ P₂ fun fs hz => by
    obtain ⟨⟨i, hi⟩, ⟨l, hl⟩⟩ := hz
    by_cases hil : i = l
    · subst hil; exact Or.inl ⟨i, mem_univ _, hi, hl⟩
    · exact Or.inr ⟨(i, l), mem_filter.2 ⟨mem_univ _, hil⟩, hi, hl⟩
  refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
  · have e : ∀ i : Fin k, Z.prob (P₁ i) = incl2 F x y := by
      intro i
      rw [FDist.prob_eq_exp, incl2, FDist.prob_eq_exp]
      exact FDist.exp_pi_apply F k i (fun f => if x ∈ f.1 ∧ y ∈ f.1 then (1 : ℝ) else 0)
    rw [sum_congr rfl fun i _ => e i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have e : ∀ p ∈ S₂, Z.prob (P₂ p) = incl F x * incl F y := by
      intro p hp
      have hne := (mem_filter.1 hp).2
      have := FDist.exp_pi_apply₂ F k hne (fun f => if x ∈ f.1 then (1 : ℝ) else 0)
        (fun f => if y ∈ f.1 then (1 : ℝ) else 0)
      rw [← FDist.prob_eq_exp F, ← FDist.prob_eq_exp F] at this
      rw [FDist.prob_eq_exp, incl, incl, ← this]
      refine FDist.exp_congr _ fun fs _ => ?_
      simp only [P₂]
      by_cases h1 : x ∈ (fs p.1).1 <;> by_cases h2 : y ∈ (fs p.2).1 <;> simp [h1, h2]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    have : (#S₂ : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : #S₂ ≤ k ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        simp [sq]
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ incl F x * incl F y := mul_nonneg (incl_nonneg _ _) (incl_nonneg _ _)
    exact mul_le_mul_of_nonneg_right this h0

end WLUpper
