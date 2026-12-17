/-
# The final factor of the small/large construction (Section 10.5)

`Y = F₁ ∩ F₂ ∩ F₃ ∩ N(z)` for three independent copies `F_l = N(U_l)` of the large factor and a
uniformly random vertex `z`, conditioned on the conclusions of Lemma 10.6 for the three
intersections (starting from `V(G)`), on the concentration of `|S ∩ N(z)|` and on
`e(Y,Y) ≤ m|Y|`, and finally on a dyadic level of `|Y|`. The conditionings have probability
bounded from below, so the point and pair ratios of `Y` are those of the product up to a
constant factor; `F* = N(Y)` is the final factor, with Lemma 8.8 (`edge_error`) for its pairs.

This file: the product distributions and their sequential lower bounds.
-/
import SRGLogUpperBound.Sparse.EdgeError

open Finset

namespace WLUpper

namespace FDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Sequential lower bound for an event on a product. -/
theorem prob_prod_ge (D : FDist α) (E : FDist β) (P : α → Prop) [DecidablePred P]
    (Q : α → β → Prop) [∀ a, DecidablePred (Q a)] {a b : ℝ} (hb : 0 ≤ b)
    (hP : a ≤ D.prob P) (hQ : ∀ x, 0 < D.w x → P x → b ≤ E.prob (Q x)) :
    a * b ≤ (D.prod E).prob (fun p => P p.1 ∧ Q p.1 p.2) := by
  classical
  rw [FDist.prob_eq_exp, FDist.exp_prod]
  have h1 : ∀ x, 0 < D.w x → (if P x then b else 0) ≤
      E.exp (fun y => if P x ∧ Q x y then (1 : ℝ) else 0) := by
    intro x hx
    by_cases hPx : P x
    · rw [ite_eq_left hPx]
      refine (hQ x hx hPx).trans (le_of_eq ?_)
      rw [FDist.prob_eq_exp]
      exact E.exp_congr fun y _ => by simp [hPx]
    · rw [ite_eq_right hPx]
      exact E.exp_nonneg fun y _ => by split_ifs <;> norm_num
  refine le_trans ?_ (D.exp_mono h1)
  have e : D.exp (fun x => if P x then b else 0) = b * D.prob P := by
    rw [FDist.prob_eq_exp, ← FDist.exp_mul_left]
    exact D.exp_congr fun x _ => by split_ifs <;> simp
  rw [e]
  have ha : a ≤ D.prob P := hP
  nlinarith [D.prob_nonneg P]

/-- Independence on a product. -/
theorem prob_prod_and (D : FDist α) (E : FDist β) (P : α → Prop) [DecidablePred P]
    (Q : β → Prop) [DecidablePred Q] :
    (D.prod E).prob (fun p => P p.1 ∧ Q p.2) = D.prob P * E.prob Q := by
  classical
  rw [FDist.prob_eq_exp, FDist.exp_prod, FDist.prob_eq_exp, FDist.prob_eq_exp,
    ← FDist.exp_mul_right]
  refine D.exp_congr fun x _ => ?_
  by_cases hPx : P x
  · simp only [hPx, true_and, ite_true, one_mul]
  · simp only [hPx, false_and, ite_false, zero_mul]
    exact E.exp_const 0

end FDist

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

variable (G) in
/-- The conclusions of Lemma 10.6 for `S ∩ T`. -/
def keepOK (Ω : Finset V) (c τ Q : ℝ) (S T : Finset V) : Prop :=
  keepC c * τ * #S ≤ #(S ∩ T) ∧ (#(S ∩ T) : ℝ) ≤ 3 * τ * #S ∧
    keepC c * #(S ∩ T) ≤ #(S ∩ T ∩ Ω) ∧ nu G (S ∩ T) ≤ Q / keepC c * nu G S

open Classical in
/-- **Lemma 10.6 for a factor `N(U)`**, with the overshoot hypothesis from `(d/n)|S| ≥ X`,
`Rν(S) ≤ Y`. -/
theorem keepOK_prob [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) {D : FDist (St V)} {u : ℝ} {Ω : Finset V} {c P Q : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) {c' X Y : ℝ} (hc' : 0 < c') (hc'1 : c' ≤ c) (hc1 : c ≤ 1)
    (hP0 : 0 ≤ P) (hQ : 0 ≤ Q) (S : Finset V) (hSΩ : c' * #S ≤ #(S ∩ Ω)) (hS : 0 < #S)
    (hX : 0 < X) (hSX : X ≤ (d : ℝ) / n * #S) (hY0 : 0 ≤ Y) (hY : R * nu G S ≤ Y)
    (hover : P ^ 2 * (1 / X + 2 * Y) ≤ (c' ^ 2 / 12) ^ 2) :
    keepC c' ≤ (D.map (nbhdPair G)).prob (fun f => keepOK G Ω c' (d * u / n) Q S f.1) := by
  have hu := hF.u_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 < (d : ℝ) * u / n := by positivity
  have hK2 := overshoot_ok h hP hn D hu hF.lt hF.inclU hP0 S hX hSX hY0 hY hover
  have hK3 := keep_edges (D.map (nbhdPair G)) hF.edge S
  have hk := keep (G := G) (D.map (nbhdPair G)) S Ω hτ hc' (hc'1.trans hc1) hSΩ hS
    (fun x hx => le_trans (by gcongr) (hF.lo x hx)) (by rw [mul_assoc] at hK2 ⊢; exact hK2) hQ
    hK3
  exact hk.trans (le_of_eq (FDist.prob_congr _ fun f => Iff.rfl))

open Classical in
/-- **The last intersection** `S ∩ N(z)`: with probability at least
`1 - 4/a - 8Rν(S) - 4R(d/n)ν(S)|S|/m`, `a = (d/n)|S|`, its size is in `[a/2, 3a]` and it has at
most `m` ordered edges per vertex. -/
theorem nbhd_last_prob [Nonempty V] (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀)
    (hn : 0 < n) (hd : 0 < d) (S : Finset V) (hS : 0 < #S) :
    1 - (4 / ((d : ℝ) / n * #S) + 8 * (R * nu G S) + 6 * R * ((d : ℝ) / n) * nu G S * #S / m) ≤
      (FDist.uniform V).prob (fun z => (d : ℝ) / n * #S / 2 ≤ #(S ∩ nbhd G z) ∧
        (#(S ∩ nbhd G z) : ℝ) ≤ 3 * ((d : ℝ) / n * #S) ∧
        (eST G (S ∩ nbhd G z) (S ∩ nbhd G z) : ℝ) ≤ m * #(S ∩ nbhd G z)) := by
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR1 := hP.R_ge
  set U := FDist.uniform V
  set a : ℝ := (d : ℝ) / n * #S with ha
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS
  have ha0 : 0 < a := by positivity
  have hν := nu_nonneg (G := G) S
  -- the size
  have hmean := nbhd_mean h (G := G) S
  have hvar := nbhd_var h hP hn S
  rw [← ha] at hmean hvar
  have hcheb := U.chebyshev (fun z => (#(nbhd G z ∩ S) : ℝ)) (c := a / 2) (by linarith)
  rw [hmean] at hcheb
  have hbad1 : U.prob (fun z => ¬ (a / 2 ≤ #(S ∩ nbhd G z) ∧ (#(S ∩ nbhd G z) : ℝ) ≤ 3 * a)) ≤
      4 / a + 8 * (R * nu G S) := by
    refine le_trans (U.prob_mono fun z _ hz => ?_) (hcheb.trans ?_)
    · rw [inter_comm] at hz
      rw [not_and_or] at hz
      rcases hz with h1 | h1
      · push Not at h1; rw [abs_sub_comm, le_abs]; left; linarith
      · push Not at h1; rw [le_abs]; left; linarith
    · refine (div_le_div_of_nonneg_right hvar (by positivity)).trans (le_of_eq ?_)
      unfold nu; rw [ha]; field_simp; ring
  -- the edges
  have hE : U.exp (fun z => (eST G (S ∩ nbhd G z) (S ∩ nbhd G z) : ℝ)) ≤
      3 * R * ((d : ℝ) / n) ^ 2 * eST G S S := by
    rw [exp_eST_inter U (fun z => nbhd G z) S]
    have : ∀ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2),
        U.prob (fun z => p.1 ∈ nbhd G z ∧ p.2 ∈ nbhd G z) ≤ 3 * R * ((d : ℝ) / n) ^ 2 := by
      intro p hp
      have hadj := (mem_filter.1 hp).2
      rw [prob_mem_nbhd₂ h, div_le_iff₀ hnR]
      have := codeg_le h hP (G.ne_of_adj hadj)
      rw [ite_eq_left hadj] at this
      have e : 3 * R * ((d : ℝ) / n) ^ 2 * n = (d : ℝ) ^ 2 / n * (3 * R) := by field_simp
      rw [e]
      have : (d : ℝ) ^ 2 / n * (1 + 2 * R * 1) ≤ (d : ℝ) ^ 2 / n * (3 * R) := by
        gcongr; linarith
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, eST, mul_comm]
  have hT : 0 < m * (a / 2) := by positivity
  have hbad2 : U.prob (fun z => m * (a / 2) < (eST G (S ∩ nbhd G z) (S ∩ nbhd G z) : ℝ)) ≤
      6 * R * ((d : ℝ) / n) * nu G S * #S / m := by
    refine (U.markov' (fun _ _ => Nat.cast_nonneg _) hT).trans ?_
    rw [div_le_iff₀ hT]
    refine hE.trans (le_of_eq ?_)
    unfold nu; rw [ha]; field_simp; ring
  -- combine
  have hsplit : U.prob (fun z => ¬ ((d : ℝ) / n * #S / 2 ≤ #(S ∩ nbhd G z) ∧
      (#(S ∩ nbhd G z) : ℝ) ≤ 3 * ((d : ℝ) / n * #S) ∧
      (eST G (S ∩ nbhd G z) (S ∩ nbhd G z) : ℝ) ≤ m * #(S ∩ nbhd G z))) ≤
      U.prob (fun z => ¬ (a / 2 ≤ #(S ∩ nbhd G z) ∧ (#(S ∩ nbhd G z) : ℝ) ≤ 3 * a)) +
      U.prob (fun z => m * (a / 2) < (eST G (S ∩ nbhd G z) (S ∩ nbhd G z) : ℝ)) := by
    refine le_trans (U.prob_mono fun z _ hz => ?_) (U.prob_or_le _ _)
    by_cases hs : a / 2 ≤ #(S ∩ nbhd G z) ∧ (#(S ∩ nbhd G z) : ℝ) ≤ 3 * a
    · right
      by_contra hc; push Not at hc
      apply hz
      refine ⟨hs.1, hs.2, hc.trans ?_⟩
      exact mul_le_mul_of_nonneg_left hs.1 hm0.le
    · left; exact hs
  rw [U.prob_not] at hsplit
  linarith

/-! ### The random set `Y` -/

/-- The product space of `Y`: three factors and a vertex. -/
abbrev YOm (V : Type) := ((St V × St V) × St V) × V

/-- The product distribution. -/
noncomputable def yProd [Nonempty V] (F : FDist (St V)) : FDist (YOm V) :=
  ((F.prod F).prod F).prod (FDist.uniform V)

variable (G) in
/-- `Y = F₁ ∩ F₂ ∩ F₃ ∩ N(z)`. -/
def ySet (p : YOm V) : Finset V := p.1.1.1.1 ∩ p.1.1.2.1 ∩ p.1.2.1 ∩ nbhd G p.2

/-- The defining vertices of `Y`. -/
def yDef (p : YOm V) : Finset V := p.1.1.1.2 ∪ p.1.1.2.2 ∪ p.1.2.2 ∪ {p.2}

variable (G) in
/-- The concentration of the last intersection. -/
def lastOK (n d : ℕ) (m : ℝ) (S T : Finset V) : Prop :=
  (d : ℝ) / n * #S / 2 ≤ #(S ∩ T) ∧ (#(S ∩ T) : ℝ) ≤ 3 * ((d : ℝ) / n * #S) ∧
    (eST G (S ∩ T) (S ∩ T) : ℝ) ≤ m * #(S ∩ T)

variable (G) in
/-- The event on which `Y` is used. -/
def yGood (n d : ℕ) (m : ℝ) (Ω : Finset V) (c τ Q : ℝ) (p : YOm V) : Prop :=
  ((keepOK G Ω c τ Q univ p.1.1.1.1 ∧
    keepOK G Ω (cseq c 1) τ Q (univ ∩ p.1.1.1.1) p.1.1.2.1) ∧
    keepOK G Ω (cseq c 2) τ Q (univ ∩ p.1.1.1.1 ∩ p.1.1.2.1) p.1.2.1) ∧
    lastOK G n d m (univ ∩ p.1.1.1.1 ∩ p.1.1.2.1 ∩ p.1.2.1) (nbhd G p.2)

omit [Fintype V] in
/-- One more intersection keeps the invariants. -/
theorem keepOK_inv {Ω : Finset V} {c τ Q lo hi ν₀ : ℝ} {S T : Finset V} (hτ : 0 ≤ τ)
    (hk : keepOK G Ω c τ Q S T) (hlo : lo ≤ #S) (hhi : (#S : ℝ) ≤ hi) (hν : nu G S ≤ ν₀)
    (hQ : 0 ≤ Q) (hc : 0 < c) :
    keepC c * τ * lo ≤ #(S ∩ T) ∧ (#(S ∩ T) : ℝ) ≤ 3 * τ * hi ∧
      keepC c * #(S ∩ T) ≤ #(S ∩ T ∩ Ω) ∧ nu G (S ∩ T) ≤ Q / keepC c * ν₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  have hkc := keepC_pos hc
  refine ⟨le_trans (by gcongr) h1, h2.trans (by gcongr), h3, h4.trans (by gcongr)⟩

theorem cseq_one (c : ℝ) : cseq c 1 = keepC c := by rw [cseq_succ]; rfl

theorem cseq_two (c : ℝ) : cseq c 2 = keepC (cseq c 1) := cseq_succ c 1

theorem cseq_three (c : ℝ) : cseq c 3 = keepC (cseq c 2) := cseq_succ c 2

section YProb

variable [Nonempty V]

open Classical in
set_option maxHeartbeats 4000000 in
/-- **The event of `Y` has probability at least `k³/2`**, `k = keepC³(c)`. -/
theorem yGood_prob (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {D : FDist (St V)} {u : ℝ} {Ω : Finset V} {c P Q : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1) (hP0 : 0 ≤ P)
    (hQk : cseq c 3 ≤ Q) (hΩ : c * n ≤ #Ω) (hτ1 : d * u / n ≤ 1) {X Y : ℝ} (hX : 0 < X)
    (hY0 : 0 ≤ Y) (hXq : X ≤ d * (cseq c 3 * (d * u / n)) ^ 2)
    (hYq : R * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n)) ≤ Y)
    (hover : P ^ 2 * (1 / X + 2 * Y) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (hlast : 4 / (d * (cseq c 3 * (d * u / n)) ^ 3) +
      8 * (R * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n))) +
      6 * R * ((d : ℝ) / n) * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n)) *
        ((3 * (d * u / n)) ^ 3 * n) / m ≤ 1 / 2) :
    cseq c 3 ^ 3 / 2 ≤ (yProd (D.map (nbhdPair G))).prob
      (fun p => yGood G n d m Ω c (d * u / n) Q p) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set F := D.map (nbhdPair G) with hFdef
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  have hk1 : k ≤ 1 := (cseq_le hc hc1 3).trans hc1
  have hQ0 : 0 < Q := lt_of_lt_of_le hk0 hQk
  have hQk1 : 1 ≤ Q / k := by rw [le_div_iff₀ hk0]; linarith
  have hkτ1 : k * τ ≤ 1 := by nlinarith
  have hc₁ : 0 < cseq c 1 := cseq_pos hc 1
  have hc₂ : 0 < cseq c 2 := cseq_pos hc 2
  have hkc₀ : k ≤ keepC c := by rw [← cseq_one]; exact cseq_anti hc hc1 (by norm_num)
  have hkc₁ : k ≤ keepC (cseq c 1) := by rw [← cseq_two]; exact cseq_anti hc hc1 (by norm_num)
  have hkc₂ : k ≤ keepC (cseq c 2) := by rw [← cseq_three]
  have hc₁c : cseq c 1 ≤ c := cseq_le hc hc1 1
  have hc₂c : cseq c 2 ≤ c := cseq_le hc hc1 2
  have hk_c₁ : k ≤ cseq c 1 := cseq_anti hc hc1 (by norm_num)
  have hk_c₂ : k ≤ cseq c 2 := cseq_anti hc hc1 (by norm_num)
  have hcard : (#(univ : Finset V) : ℝ) = n := by rw [card_univ, h.card]
  have hνu : nu G (univ : Finset V) = (d : ℝ) / n := nu_univ h hn
  have hdn0 : 0 ≤ (d : ℝ) / n := by positivity
  have hover' : ∀ c', k ≤ c' → P ^ 2 * (1 / X + 2 * Y) ≤ (c' ^ 2 / 12) ^ 2 := fun c' hc' =>
    hover.trans (by gcongr)
  -- the three keeps
  have hK₁ : k ≤ F.prob (fun f => keepOK G Ω c τ Q univ f.1) := by
    refine hkc₀.trans (keepOK_prob h hP hn hd hF hc le_rfl hc1 hP0 hQ0.le univ
      (by rw [univ_inter, hcard]; exact hΩ) (by rw [card_univ, h.card]; exact hn) hX ?_ hY0 ?_
      (hover' c (cseq_le hc hc1 3)))
    · rw [hcard, div_mul_cancel₀ _ hnR.ne']
      refine hXq.trans ?_
      have : (k * τ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkτ1
      nlinarith
    · rw [hνu]
      refine le_trans ?_ hYq
      have : (d : ℝ) / n ≤ (Q / k) ^ 2 * ((d : ℝ) / n) :=
        le_mul_of_one_le_left hdn0 (one_le_pow₀ hQk1)
      exact mul_le_mul_of_nonneg_left this hR
  -- bounds after the first keep
  have hS₁ : ∀ f₁ : St V, keepOK G Ω c τ Q univ f₁.1 →
      k * τ * n ≤ #(univ ∩ f₁.1) ∧ (#(univ ∩ f₁.1) : ℝ) ≤ 3 * τ * n ∧
      cseq c 1 * #(univ ∩ f₁.1) ≤ #(univ ∩ f₁.1 ∩ Ω) ∧
      nu G (univ ∩ f₁.1) ≤ Q / k * ((d : ℝ) / n) := by
    intro f₁ hk₁
    obtain ⟨a1, a2, a3, a4⟩ := keepOK_inv hτ0.le hk₁ hcard.symm.le hcard.le hνu.le hQ0.le hc
    refine ⟨le_trans (by gcongr) a1, a2, by rw [cseq_one]; exact a3, a4.trans ?_⟩
    gcongr
  have hK₂ : ∀ f₁ : St V, keepOK G Ω c τ Q univ f₁.1 →
      k ≤ F.prob (fun f => keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f.1) := by
    intro f₁ hk₁
    obtain ⟨a1, a2, a3, a4⟩ := hS₁ f₁ hk₁
    have hpos : (0 : ℝ) < #(univ ∩ f₁.1) := lt_of_lt_of_le (by positivity) a1
    refine hkc₁.trans (keepOK_prob h hP hn hd hF hc₁ hc₁c hc1 hP0 hQ0.le _ a3
      (by exact_mod_cast hpos) hX ?_ hY0 ?_ (hover' _ hk_c₁))
    · refine hXq.trans ?_
      calc (d : ℝ) * (k * τ) ^ 2 ≤ d * (k * τ) := by
            have h0 : 0 ≤ k * τ := by positivity
            have : (k * τ) ^ 2 ≤ k * τ := by
              rw [sq]; exact mul_le_of_le_one_left h0 hkτ1
            gcongr
        _ = (d : ℝ) / n * (k * τ * n) := by field_simp
        _ ≤ (d : ℝ) / n * #(univ ∩ f₁.1) := by gcongr
    · refine le_trans ?_ hYq
      refine mul_le_mul_of_nonneg_left (a4.trans ?_) hR
      have : Q / k ≤ (Q / k) ^ 2 := by nlinarith
      gcongr
  -- bounds after the second keep
  have hS₂ : ∀ f₁ f₂ : St V, keepOK G Ω c τ Q univ f₁.1 →
      keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f₂.1 →
      (k * τ) ^ 2 * n ≤ #(univ ∩ f₁.1 ∩ f₂.1) ∧
      (#(univ ∩ f₁.1 ∩ f₂.1) : ℝ) ≤ (3 * τ) ^ 2 * n ∧
      cseq c 2 * #(univ ∩ f₁.1 ∩ f₂.1) ≤ #(univ ∩ f₁.1 ∩ f₂.1 ∩ Ω) ∧
      nu G (univ ∩ f₁.1 ∩ f₂.1) ≤ (Q / k) ^ 2 * ((d : ℝ) / n) := by
    intro f₁ f₂ hk₁ hk₂
    obtain ⟨a1, a2, a3, a4⟩ := hS₁ f₁ hk₁
    obtain ⟨b1, b2, b3, b4⟩ := keepOK_inv hτ0.le hk₂ a1 a2 a4 hQ0.le hc₁
    refine ⟨le_trans ?_ b1, b2.trans (le_of_eq (by ring)), by rw [cseq_two]; exact b3,
      b4.trans ?_⟩
    · calc (k * τ) ^ 2 * n = k * τ * (k * τ * n) := by ring
        _ ≤ keepC (cseq c 1) * τ * (k * τ * n) := by gcongr
    · rw [sq, ← mul_assoc]
      gcongr
  have hK₃ : ∀ f₁ f₂ : St V, keepOK G Ω c τ Q univ f₁.1 →
      keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f₂.1 →
      k ≤ F.prob (fun f => keepOK G Ω (cseq c 2) τ Q (univ ∩ f₁.1 ∩ f₂.1) f.1) := by
    intro f₁ f₂ hk₁ hk₂
    obtain ⟨a1, a2, a3, a4⟩ := hS₂ f₁ f₂ hk₁ hk₂
    have hpos : (0 : ℝ) < #(univ ∩ f₁.1 ∩ f₂.1) := lt_of_lt_of_le (by positivity) a1
    refine hkc₂.trans (keepOK_prob h hP hn hd hF hc₂ hc₂c hc1 hP0 hQ0.le _ a3
      (by exact_mod_cast hpos) hX ?_ hY0 ?_ (hover' _ hk_c₂))
    · refine hXq.trans ?_
      calc (d : ℝ) * (k * τ) ^ 2 = (d : ℝ) / n * ((k * τ) ^ 2 * n) := by field_simp
        _ ≤ (d : ℝ) / n * #(univ ∩ f₁.1 ∩ f₂.1) := by gcongr
    · exact le_trans (mul_le_mul_of_nonneg_left a4 hR) hYq
  -- bounds after the third keep
  have hS₃ : ∀ f₁ f₂ f₃ : St V, keepOK G Ω c τ Q univ f₁.1 →
      keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f₂.1 →
      keepOK G Ω (cseq c 2) τ Q (univ ∩ f₁.1 ∩ f₂.1) f₃.1 →
      (k * τ) ^ 3 * n ≤ #(univ ∩ f₁.1 ∩ f₂.1 ∩ f₃.1) ∧
      (#(univ ∩ f₁.1 ∩ f₂.1 ∩ f₃.1) : ℝ) ≤ (3 * τ) ^ 3 * n ∧
      nu G (univ ∩ f₁.1 ∩ f₂.1 ∩ f₃.1) ≤ (Q / k) ^ 3 * ((d : ℝ) / n) := by
    intro f₁ f₂ f₃ hk₁ hk₂ hk₃
    obtain ⟨a1, a2, a3, a4⟩ := hS₂ f₁ f₂ hk₁ hk₂
    obtain ⟨b1, b2, b3, b4⟩ := keepOK_inv hτ0.le hk₃ a1 a2 a4 hQ0.le hc₂
    refine ⟨le_trans ?_ b1, b2.trans (le_of_eq (by ring)), b4.trans ?_⟩
    · calc (k * τ) ^ 3 * n = k * τ * ((k * τ) ^ 2 * n) := by ring
        _ ≤ keepC (cseq c 2) * τ * ((k * τ) ^ 2 * n) := by gcongr
    · have hQk3 : Q / keepC (cseq c 2) ≤ Q / k := div_le_div_of_nonneg_left hQ0.le hk0 hkc₂
      calc Q / keepC (cseq c 2) * ((Q / k) ^ 2 * ((d : ℝ) / n)) ≤
            Q / k * ((Q / k) ^ 2 * ((d : ℝ) / n)) := by gcongr
        _ = (Q / k) ^ 3 * ((d : ℝ) / n) := by ring
  -- the last step
  have hK₄ : ∀ f₁ f₂ f₃ : St V, keepOK G Ω c τ Q univ f₁.1 →
      keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f₂.1 →
      keepOK G Ω (cseq c 2) τ Q (univ ∩ f₁.1 ∩ f₂.1) f₃.1 →
      1 / 2 ≤ (FDist.uniform V).prob
        (fun z => lastOK G n d m (univ ∩ f₁.1 ∩ f₂.1 ∩ f₃.1) (nbhd G z)) := by
    intro f₁ f₂ f₃ hk₁ hk₂ hk₃
    obtain ⟨a1, a2, a4⟩ := hS₃ f₁ f₂ f₃ hk₁ hk₂ hk₃
    set S := univ ∩ f₁.1 ∩ f₂.1 ∩ f₃.1
    have hpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) a1
    have hl := nbhd_last_prob h hP hn hd S (by exact_mod_cast hpos)
    refine le_trans ?_ (hl.trans (le_of_eq (FDist.prob_congr _ fun z => Iff.rfl)))
    have hν0 := nu_nonneg (G := G) S
    have b1 : 4 / ((d : ℝ) / n * #S) ≤ 4 / (d * (k * τ) ^ 3) := by
      have hle : (d : ℝ) * (k * τ) ^ 3 ≤ (d : ℝ) / n * #S := by
        calc (d : ℝ) * (k * τ) ^ 3 = (d : ℝ) / n * ((k * τ) ^ 3 * n) := by field_simp
          _ ≤ (d : ℝ) / n * #S := by gcongr
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
    have b2 : 8 * (R * nu G S) ≤ 8 * (R * ((Q / k) ^ 3 * ((d : ℝ) / n))) := by gcongr
    have b3 : 6 * R * ((d : ℝ) / n) * nu G S * #S / m ≤
        6 * R * ((d : ℝ) / n) * ((Q / k) ^ 3 * ((d : ℝ) / n)) * ((3 * τ) ^ 3 * n) / m := by
      gcongr
    linarith
  -- combine
  have L2 := FDist.prob_prod_ge F F (fun f => keepOK G Ω c τ Q univ f.1)
    (fun f₁ f => keepOK G Ω (cseq c 1) τ Q (univ ∩ f₁.1) f.1) hk0.le hK₁
    (fun f₁ _ hk₁ => hK₂ f₁ hk₁)
  have L3 := FDist.prob_prod_ge (F.prod F) F
    (fun r => keepOK G Ω c τ Q univ r.1.1 ∧ keepOK G Ω (cseq c 1) τ Q (univ ∩ r.1.1) r.2.1)
    (fun r f => keepOK G Ω (cseq c 2) τ Q (univ ∩ r.1.1 ∩ r.2.1) f.1) hk0.le L2
    (fun r _ hr => hK₃ r.1 r.2 hr.1 hr.2)
  have L4 := FDist.prob_prod_ge ((F.prod F).prod F) (FDist.uniform V)
    (fun q => (keepOK G Ω c τ Q univ q.1.1.1 ∧
      keepOK G Ω (cseq c 1) τ Q (univ ∩ q.1.1.1) q.1.2.1) ∧
      keepOK G Ω (cseq c 2) τ Q (univ ∩ q.1.1.1 ∩ q.1.2.1) q.2.1)
    (fun q z => lastOK G n d m (univ ∩ q.1.1.1 ∩ q.1.2.1 ∩ q.2.1) (nbhd G z)) (by norm_num) L3
    (fun q _ hq => hK₄ q.1.1 q.1.2 q.2 hq.1.1 hq.1.2 hq.2)
  refine le_trans (le_of_eq (by ring)) (L4.trans (le_of_eq ?_))
  exact FDist.prob_congr _ fun p => Iff.rfl

omit [Nonempty V] in
/-- The set `Y` is the last intersection. -/
theorem ySet_eq (p : YOm V) :
    ySet G p = univ ∩ p.1.1.1.1 ∩ p.1.1.2.1 ∩ p.1.2.1 ∩ nbhd G p.2 := by
  unfold ySet; rw [univ_inter]

omit [Nonempty V] in
/-- **The size of `Y` on the good event**: `k³w/2 ≤ |Y| ≤ 81w`, `w = dτ³`. -/
theorem yGood_size (hn : 0 < n) {Ω : Finset V} {c τ Q : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hτ : 0 < τ) (_hQ : 0 ≤ Q) (hcard : (#(univ : Finset V) : ℝ) = n) {p : YOm V}
    (hp : yGood G n d m Ω c τ Q p) :
    cseq c 3 ^ 3 * (d * τ ^ 3) / 2 ≤ #(ySet G p) ∧ (#(ySet G p) : ℝ) ≤ 81 * (d * τ ^ 3) ∧
      (eST G (ySet G p) (ySet G p) : ℝ) ≤ m * #(ySet G p) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨⟨hk₁, hk₂⟩, hk₃⟩, hl⟩ := hp
  set k := cseq c 3
  have hk0 : 0 < k := cseq_pos hc 3
  have hkc₀ : k ≤ keepC c := by rw [← cseq_one]; exact cseq_anti hc hc1 (by norm_num)
  have hkc₁ : k ≤ keepC (cseq c 1) := by rw [← cseq_two]; exact cseq_anti hc hc1 (by norm_num)
  have hkc₂ : k ≤ keepC (cseq c 2) := by rw [← cseq_three]
  obtain ⟨a1, a2, -, -⟩ := hk₁
  obtain ⟨b1, b2, -, -⟩ := hk₂
  obtain ⟨c1, c2, -, -⟩ := hk₃
  rw [hcard] at a1 a2
  set S₁ := univ ∩ p.1.1.1.1
  set S₂ := S₁ ∩ p.1.1.2.1
  set S₃ := S₂ ∩ p.1.2.1
  have l1 : k * τ * n ≤ #S₁ := le_trans (by gcongr) a1
  have hp1 : 0 ≤ keepC (cseq c 1) * τ := mul_nonneg (keepC_pos (cseq_pos hc 1)).le hτ.le
  have hp2 : 0 ≤ keepC (cseq c 2) * τ := mul_nonneg (keepC_pos (cseq_pos hc 2)).le hτ.le
  have l2 : (k * τ) ^ 2 * n ≤ #S₂ := by
    refine le_trans ?_ b1
    calc (k * τ) ^ 2 * n = k * τ * (k * τ * n) := by ring
      _ ≤ keepC (cseq c 1) * τ * #S₁ :=
          mul_le_mul (by gcongr) l1 (by positivity) hp1
  have l3 : (k * τ) ^ 3 * n ≤ #S₃ := by
    refine le_trans ?_ c1
    calc (k * τ) ^ 3 * n = k * τ * ((k * τ) ^ 2 * n) := by ring
      _ ≤ keepC (cseq c 2) * τ * #S₂ :=
          mul_le_mul (by gcongr) l2 (by positivity) hp2
  have u3 : (#S₃ : ℝ) ≤ 27 * τ ^ 3 * n := by
    calc (#S₃ : ℝ) ≤ 3 * τ * #S₂ := c2
      _ ≤ 3 * τ * (3 * τ * #S₁) := by gcongr
      _ ≤ 3 * τ * (3 * τ * (3 * τ * n)) := by gcongr
      _ = 27 * τ ^ 3 * n := by ring
  obtain ⟨d1, d2, d3⟩ := hl
  rw [ySet_eq]
  refine ⟨le_trans ?_ d1, d2.trans ?_, d3⟩
  · calc k ^ 3 * (d * τ ^ 3) / 2 = (d : ℝ) / n * ((k * τ) ^ 3 * n) / 2 := by field_simp
      _ ≤ (d : ℝ) / n * #S₃ / 2 := by gcongr
  · calc 3 * ((d : ℝ) / n * #S₃) ≤ 3 * ((d : ℝ) / n * (27 * τ ^ 3 * n)) := by gcongr
      _ = 81 * (d * τ ^ 3) := by field_simp; ring

open Classical in
/-- `Pr(x ∈ Y) = Pr(x ∈ F)³ d/n` for the product. -/
theorem yProd_incl (h : G.IsSRGWith n d ℓ μ) (F : FDist (St V)) (x : V) :
    (yProd F).prob (fun p => x ∈ ySet G p) = incl F x ^ 3 * ((d : ℝ) / n) := by
  have e : (yProd F).prob (fun p => x ∈ ySet G p) = (yProd F).prob (fun p =>
      ((x ∈ p.1.1.1.1 ∧ x ∈ p.1.1.2.1) ∧ x ∈ p.1.2.1) ∧ x ∈ nbhd G p.2) :=
    FDist.prob_congr _ fun p => by simp only [ySet, mem_inter]
  rw [e, yProd, FDist.prob_prod_and ((F.prod F).prod F) (FDist.uniform V)
    (fun q => (x ∈ q.1.1.1 ∧ x ∈ q.1.2.1) ∧ x ∈ q.2.1) (fun z => x ∈ nbhd G z),
    FDist.prob_prod_and (F.prod F) F (fun r => x ∈ r.1.1 ∧ x ∈ r.2.1) (fun f => x ∈ f.1),
    FDist.prob_prod_and F F (fun f => x ∈ f.1) (fun f => x ∈ f.1), prob_mem_nbhd h]
  unfold incl; ring

open Classical in
/-- `Pr(x, y ∈ Y) = Pr(x, y ∈ F)³ |N(x) ∩ N(y)|/n` for the product. -/
theorem yProd_incl2 (h : G.IsSRGWith n d ℓ μ) (F : FDist (St V)) (x y : V) :
    (yProd F).prob (fun p => x ∈ ySet G p ∧ y ∈ ySet G p) =
      incl2 F x y ^ 3 * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) := by
  have e : (yProd F).prob (fun p => x ∈ ySet G p ∧ y ∈ ySet G p) = (yProd F).prob (fun p =>
      (((x ∈ p.1.1.1.1 ∧ y ∈ p.1.1.1.1) ∧ (x ∈ p.1.1.2.1 ∧ y ∈ p.1.1.2.1)) ∧
        (x ∈ p.1.2.1 ∧ y ∈ p.1.2.1)) ∧ (x ∈ nbhd G p.2 ∧ y ∈ nbhd G p.2)) :=
    FDist.prob_congr _ fun p => by simp only [ySet, mem_inter]; tauto
  rw [e, yProd, FDist.prob_prod_and ((F.prod F).prod F) (FDist.uniform V)
    (fun q => ((x ∈ q.1.1.1 ∧ y ∈ q.1.1.1) ∧ (x ∈ q.1.2.1 ∧ y ∈ q.1.2.1)) ∧
      (x ∈ q.2.1 ∧ y ∈ q.2.1)) (fun z => x ∈ nbhd G z ∧ y ∈ nbhd G z),
    FDist.prob_prod_and (F.prod F) F (fun r => (x ∈ r.1.1 ∧ y ∈ r.1.1) ∧ (x ∈ r.2.1 ∧ y ∈ r.2.1))
      (fun f => x ∈ f.1 ∧ y ∈ f.1),
    FDist.prob_prod_and F F (fun f => x ∈ f.1 ∧ y ∈ f.1) (fun f => x ∈ f.1 ∧ y ∈ f.1),
    prob_mem_nbhd₂ h]
  unfold incl2; ring

/-- Outcomes of the product: visibility and defining vertices. -/
theorem yProd_supp (F : FDist (St V)) {b : ℕ}
    (hF : F.AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b) :
    (yProd F).AllSupp fun p => Vis G (yDef p) (ySet G p) ∧ #(yDef p) ≤ 3 * b + 1 := by
  intro p hp
  obtain ⟨hq, -⟩ := FDist.prod_supp hp
  obtain ⟨hr, h3⟩ := FDist.prod_supp hq
  obtain ⟨h1, h2⟩ := FDist.prod_supp hr
  obtain ⟨v1, c1⟩ := hF _ h1
  obtain ⟨v2, c2⟩ := hF _ h2
  obtain ⟨v3, c3⟩ := hF _ h3
  refine ⟨?_, ?_⟩
  · unfold ySet yDef
    refine (((v1.mono ?_).inter (v2.mono ?_)).inter (v3.mono ?_)).inter
      (vis_nbhd (mem_union_right _ (mem_singleton_self _)))
    · intro a ha; simp [ha]
    · intro a ha; simp [ha]
    · intro a ha; simp [ha]
  · unfold yDef
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le _ _) _)) _).trans ?_
    simp only [card_singleton]
    omega

open Classical in
set_option maxHeartbeats 4000000 in
/-- **The random set `Y`** at a dyadic level `[v, 2v)`, `k³w/2 ≤ v ≤ 81w`, `w = dτ³`, obtained
by conditioning the product on an event of probability `α ≥ k³/(2J)`. -/
theorem yFactor (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {D : FDist (St V)} {u : ℝ} {Ω : Finset V} {c P Q : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1) (hP0 : 0 ≤ P)
    (hQk : cseq c 3 ≤ Q) (hΩ : c * n ≤ #Ω) (hτ1 : d * u / n ≤ 1) {X Y : ℝ} (hX : 0 < X)
    (hY0 : 0 ≤ Y) (hXq : X ≤ d * (cseq c 3 * (d * u / n)) ^ 2)
    (hYq : R * ((Q / cseq c 3) ^ 2 * ((d : ℝ) / n)) ≤ Y)
    (hover : P ^ 2 * (1 / X + 2 * Y) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (hlast : 4 / (d * (cseq c 3 * (d * u / n)) ^ 3) +
      8 * (R * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n))) +
      6 * R * ((d : ℝ) / n) * ((Q / cseq c 3) ^ 3 * ((d : ℝ) / n)) *
        ((3 * (d * u / n)) ^ 3 * n) / m ≤ 1 / 2)
    {J : ℕ} (hJ1 : 1 ≤ J) (hJ : 162 < cseq c 3 ^ 3 * 2 ^ J) :
    ∃ (DY : FDist (St V)) (v α : ℝ),
      cseq c 3 ^ 3 * (d * (d * u / n) ^ 3) / 2 ≤ v ∧ v ≤ 81 * (d * (d * u / n) ^ 3) ∧
      cseq c 3 ^ 3 / (2 * J) ≤ α ∧ α ≤ 1 ∧
      DY.AllSupp (fun st => v ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * v ∧
        (eST G st.1 st.1 : ℝ) ≤ m * #st.1 ∧ Vis G st.2 st.1 ∧ #st.2 ≤ 3 * b + 1) ∧
      (∀ x, incl DY x ≤ incl (D.map (nbhdPair G)) x ^ 3 * ((d : ℝ) / n) / α) ∧
      (∀ x y, incl2 DY x y ≤
        incl2 (D.map (nbhdPair G)) x y ^ 3 * ((#(nbhd G x ∩ nbhd G y) : ℝ) / n) / α) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  set F := D.map (nbhdPair G) with hFdef
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  have hQ0 : 0 ≤ Q := hk0.le.trans hQk
  set w : ℝ := d * τ ^ 3 with hw
  have hw0 : 0 < w := by positivity
  have hcard : (#(univ : Finset V) : ℝ) = n := by rw [card_univ, h.card]
  set Dp := yProd F
  set E : YOm V → Prop := fun p => yGood G n d m Ω c τ Q p
  have hE := yGood_prob h hP hn hd hF hc hc1 hP0 hQk hΩ hτ1 hX hY0 hXq hYq hover hlast
  -- the levels
  set lev : ℕ → ℝ := fun j => k ^ 3 * w / 2 * 2 ^ j with hlev
  have hsplit : Dp.prob E ≤ ∑ j ∈ range J, Dp.prob (fun p => E p ∧ levB (lev j) (ySet G p)) := by
    refine le_trans (Dp.prob_mono fun p _ hp => ?_) (FDist.prob_exists_le _ (range J) _)
    obtain ⟨s1, s2, -⟩ := yGood_size hn hc hc1 hτ0 hQ0 hcard hp
    have hlt : (#(ySet G p) : ℝ) < 2 ^ J * (k ^ 3 * w / 2) := by
      have : 81 * w < 2 ^ J * (k ^ 3 * w / 2) := by nlinarith
      linarith
    obtain ⟨j, hj, hj'⟩ := exists_level J s1 hlt
    refine ⟨j, mem_range.2 hj, hp, ?_, ?_⟩
    · simp only [hlev]; linarith [hj'.1]
    · simp only [hlev]
      calc (#(ySet G p) : ℝ) < 2 ^ (j + 1) * (k ^ 3 * w / 2) := hj'.2
        _ = 2 * (k ^ 3 * w / 2 * 2 ^ j) := by ring
  obtain ⟨j, hj, hjα⟩ : ∃ j < J, k ^ 3 / (2 * J) ≤
      Dp.prob (fun p => E p ∧ levB (lev j) (ySet G p)) := by
    by_contra hcon
    push Not at hcon
    have hJR : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hlt : ∑ j ∈ range J, Dp.prob (fun p => E p ∧ levB (lev j) (ySet G p)) <
        ∑ _j ∈ range J, k ^ 3 / (2 * J) :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun j hj => hcon j (mem_range.1 hj)
    rw [sum_const, card_range, nsmul_eq_mul] at hlt
    have : (J : ℝ) * (k ^ 3 / (2 * J)) = k ^ 3 / 2 := by field_simp
    linarith
  set α := Dp.prob (fun p => E p ∧ levB (lev j) (ySet G p)) with hα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hjα
  set DY := (Dp.cond fun p => E p ∧ levB (lev j) (ySet G p)).map fun p => (ySet G p, yDef p)
  -- the level is at most `81w`
  obtain ⟨p₀, -, hp₀⟩ := Dp.exists_of_prob_pos hα0
  have hv81 : lev j ≤ 81 * w := by
    obtain ⟨-, s2, -⟩ := yGood_size hn hc hc1 hτ0 hQ0 hcard hp₀.1
    linarith [hp₀.2.1]
  have hvlo : k ^ 3 * w / 2 ≤ lev j := by
    simp only [hlev]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have : 0 ≤ k ^ 3 * w / 2 := by positivity
    nlinarith
  have hsuppF := hF.visF
  refine ⟨DY, lev j, α, hvlo, hv81, hjα, Dp.prob_le_one _, ?_, fun x => ?_, fun x y => ?_⟩
  · refine FDist.allSupp_map fun p hp => ?_
    obtain ⟨hEp, hl⟩ := FDist.cond_supp hα0 hp
    obtain ⟨-, -, he⟩ := yGood_size hn hc hc1 hτ0 hQ0 hcard hEp
    obtain ⟨hv, hb⟩ := yProd_supp F hsuppF p (FDist.cond_supp' hp)
    exact ⟨hl.1, hl.2, he, hv, hb⟩
  · unfold incl
    rw [FDist.prob_map]
    refine (FDist.prob_cond_le Dp _ _ hα0 le_rfl).trans (le_of_eq ?_)
    have := yProd_incl h F x
    unfold incl at this
    rw [← this]
  · unfold incl2
    rw [FDist.prob_map]
    refine (FDist.prob_cond_le Dp _ _ hα0 le_rfl).trans (le_of_eq ?_)
    have := yProd_incl2 h F x y
    unfold incl2 at this
    rw [← this]

/-- The constant `H` of the final factor in Lemma 10.9. -/
noncomputable def kH (C₀ CR : ℝ) : ℝ := 4 + 4 * CR + kW C₀ + kE C₀

set_option maxHeartbeats 4000000 in
/-- **The final factor `F* = N(Y)`**, from a random set `Y` at level `[v, 2v)` with point ratios
`≤ H_pt`, `≤ h₀` outside a set of `e_x` vertices, and pair ratios `≤ H(1 + RA)`: the hypotheses
of Lemma 10.9 with `σ = dv/n`, `c₁ = c_N²/20`, `C₁ = 4 + h₀(1 + 2C_R)` and
`H' = k_H(1 + P)H`. -/
theorem fStar (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (DY : FDist (St V)) {v Hpt H h₀ CR Pe ex : ℝ} {b : ℕ} (hv : 1 ≤ v)
    (hdv : d * v / n ≤ 1) (hHpt : 1 ≤ Hpt) (hHH : Hpt ≤ H) (hh₀ : 0 ≤ h₀) (hCR : R ≤ CR * v)
    (hPe : 0 ≤ Pe) (hPm : 2 * Hpt ≤ m ^ 2)
    (hsupp : DY.AllSupp fun st => v ≤ #st.1 ∧ (#st.1 : ℝ) < 2 * v ∧
      (eST G st.1 st.1 : ℝ) ≤ m * #st.1 ∧ Vis G st.2 st.1 ∧ #st.2 ≤ b)
    (hpt : ∀ z, incl DY z ≤ Hpt * (v / n))
    (hexc : ∑ z, max 0 (n * incl DY z / v - h₀) ≤ ex) (hex : ex ≤ 2 * Pe * n / m ^ 2 * Hpt)
    (hpair : ∀ z w, z ≠ w → incl2 DY z w ≤ H * (1 + R * adjI G z w) * (v / n) ^ 2) :
    ∃ (Ω' : Finset V) (ξ : V → V → ℝ),
      cN C₀ 1 ^ 2 / 20 * n ≤ #Ω' ∧
      (∀ x ∈ Ω', cN C₀ 1 ^ 2 / 20 * (d * v / n) ≤ incl (DY.map (nbhdPair G)) x) ∧
      (∀ x, incl (DY.map (nbhdPair G)) x ≤ kH C₀ CR * (1 + Pe) * H * (d * v / n)) ∧
      (∀ x y, 0 ≤ ξ x y) ∧ (∀ x y, ξ x y ≤ kH C₀ CR * (1 + Pe) * H) ∧
      ∑ x, ∑ y, ξ x y ≤ (n : ℝ) ^ 2 * (kH C₀ CR * (1 + Pe) * H) / m ∧
      ∑ x, ∑ y, (if G.Adj x y then ξ x y else 0) ≤ n * d * (kH C₀ CR * (1 + Pe) * H) / m ∧
      (∀ x y, x ≠ y → incl2 (DY.map (nbhdPair G)) x y ≤
        (d * v / n) ^ 2 * (4 + h₀ * (1 + 2 * CR) + ξ x y)) ∧
      (DY.map (nbhdPair G)).AllSupp fun f => Vis G f.2 f.1 ∧ #f.2 ≤ b := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  have hv0 : 0 < v := by linarith
  have hR1 := hP.R_ge
  have hCR0 : 0 ≤ CR := by
    by_contra hc; push Not at hc
    have : CR * v < 0 := mul_neg_of_neg_of_pos hc hv0
    linarith
  have hH1 : 1 ≤ H := hHpt.trans hHH
  have hkW : 0 ≤ kW C₀ := by unfold kW; positivity
  have hkE : 0 ≤ kE C₀ := by unfold kE; positivity
  set K := kH C₀ CR * (1 + Pe) with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; unfold kH
    have : 1 ≤ 4 + 4 * CR + kW C₀ + kE C₀ := by linarith
    nlinarith
  -- the points
  obtain ⟨p1, -, Ω', hΩ'1, hΩ'2⟩ := sample_points h hP hn hd DY (Cm := 1) hv0 zero_le_one hdv
    (by linarith) hPm (fun st hst => ⟨(hsupp st hst).1, (hsupp st hst).2.1, by
      have := (hsupp st hst).2.2.1; linarith⟩) (fun z => by
        have := hpt z; rw [mul_div_assoc]; exact this)
  have hcN0 : 0 < cN C₀ 1 := by unfold cN; positivity
  have hcN1 : cN C₀ 1 ≤ 1 := by
    unfold cN; rw [div_le_one (by positivity)]; nlinarith
  -- the pairs
  obtain ⟨ξ, hξ0, hξH, hξ1, hξ2, hξp⟩ := edge_error h hP hn hd DY hv hH1 hh₀ hCR
    (fun st hst => ⟨(hsupp st hst).1, (hsupp st hst).2.1⟩)
    (fun z => (hpt z).trans (by gcongr)) hpair hexc
  refine ⟨Ω', ξ, ?_, fun x hx => le_trans ?_ (hΩ'2 x hx), fun x => (p1 x).trans ?_, hξ0,
    fun x y => (hξH x y).trans ?_, hξ1.trans ?_, hξ2.trans ?_, fun x y hxy => (hξp x y hxy).trans ?_,
    FDist.allSupp_map fun st hst => ⟨(hsupp st hst).2.2.2.1.nbhdSet, (hsupp st hst).2.2.2.2⟩⟩
  · have : cN C₀ 1 ^ 2 / 20 * n = cN C₀ 1 ^ 2 * n / 20 := by ring
    rw [this]; exact hΩ'1
  · have : cN C₀ 1 ^ 2 / 20 ≤ cN C₀ 1 / 2 := by nlinarith
    gcongr
  · have : Hpt ≤ K * H := by nlinarith
    gcongr
  · rw [hK]; unfold kH
    have : 1 + 2 * CR + kW C₀ ≤ (4 + 4 * CR + kW C₀ + kE C₀) * (1 + Pe) := by nlinarith
    nlinarith
  · -- `n/v · ex ≤ n² 2Pe Hpt/m`
    have h1 : (n : ℝ) / v * ex ≤ (n : ℝ) ^ 2 * (2 * Pe * Hpt) / m := by
      have hex0 : 0 ≤ ex := le_trans (sum_nonneg fun z _ => le_max_left _ _) hexc
      calc (n : ℝ) / v * ex ≤ n / 1 * (2 * Pe * n / m ^ 2 * Hpt) := by gcongr
        _ = (n : ℝ) ^ 2 * (2 * Pe * Hpt) / m * (1 / m) := by field_simp
        _ ≤ (n : ℝ) ^ 2 * (2 * Pe * Hpt) / m * 1 := by
            gcongr; rw [div_le_one hm0]; exact hm1
        _ = _ := mul_one _
    have h2 : (n : ℝ) ^ 2 * (2 * Pe * Hpt) / m + kE C₀ * ((n : ℝ) ^ 2 * H / m) ≤
        (n : ℝ) ^ 2 * (K * H) / m := by
      rw [show kE C₀ * ((n : ℝ) ^ 2 * H / m) = (n : ℝ) ^ 2 * (kE C₀ * H) / m by ring, ← add_div,
        div_le_div_iff_of_pos_right hm0, ← mul_add]
      have : 2 * Pe * Hpt + kE C₀ * H ≤ K * H := by
        have a : 2 * Pe * Hpt ≤ 2 * Pe * H := by gcongr
        have e : K * H - (2 * Pe * H + kE C₀ * H) = 4 * H + 4 * CR * H + kW C₀ * H +
            2 * Pe * H + 4 * CR * Pe * H + kW C₀ * Pe * H + kE C₀ * Pe * H := by
          rw [hK]; unfold kH; ring
        have : 0 ≤ 4 * H + 4 * CR * H + kW C₀ * H + 2 * Pe * H + 4 * CR * Pe * H +
            kW C₀ * Pe * H + kE C₀ * Pe * H := by positivity
        linarith
      gcongr
    linarith
  · have h1 : 2 * CR * d * ex ≤ n * d * (4 * CR * Pe * Hpt) / m := by
      have hex0 : 0 ≤ ex := le_trans (sum_nonneg fun z _ => le_max_left _ _) hexc
      calc 2 * CR * d * ex ≤ 2 * CR * d * (2 * Pe * n / m ^ 2 * Hpt) := by gcongr
        _ = n * d * (4 * CR * Pe * Hpt) / m * (1 / m) := by field_simp; ring
        _ ≤ n * d * (4 * CR * Pe * Hpt) / m * 1 := by
            gcongr; rw [div_le_one hm0]; exact hm1
        _ = _ := mul_one _
    have h2 : n * d * (4 * CR * Pe * Hpt) / m + kE C₀ * (n * d * H / m) ≤
        n * d * (K * H) / m := by
      rw [show kE C₀ * (n * d * H / m) = n * d * (kE C₀ * H) / m by ring, ← add_div,
        div_le_div_iff_of_pos_right hm0]
      have : 4 * CR * Pe * Hpt + kE C₀ * H ≤ K * H := by
        have a : 4 * CR * Pe * Hpt ≤ 4 * CR * Pe * H := by gcongr
        have e : K * H - (4 * CR * Pe * H + kE C₀ * H) = 4 * H + 4 * CR * H + kW C₀ * H +
            4 * Pe * H + kW C₀ * Pe * H + kE C₀ * Pe * H := by
          rw [hK]; unfold kH; ring
        have : 0 ≤ 4 * H + 4 * CR * H + kW C₀ * H + 4 * Pe * H + kW C₀ * Pe * H +
            kE C₀ * Pe * H := by positivity
        linarith
      have : (0 : ℝ) ≤ n * d := by positivity
      nlinarith
    linarith
  · have : h₀ * (1 + 2 * R) / v ≤ h₀ * (1 + 2 * CR) := by
      rw [div_le_iff₀ hv0]
      have : 1 + 2 * R ≤ (1 + 2 * CR) * v := by nlinarith
      nlinarith
    gcongr

end YProb

end WLUpper
