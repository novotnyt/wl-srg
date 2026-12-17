/-
# Finite probability distributions for random constructions (Section 8)

The random constructions of Sections 8–12 choose vertices independently and uniformly, form new
sets, and condition on events. All sample spaces are finite, so a distribution is a family of
nonnegative weights summing to one (`FDist`), and probabilities and expectations are finite sums.

* `bind` (sequential composition with a kernel), `map` (law of a function), `uniform`,
  `prod` and `pi` (independent samples), `cond` (conditioning on an event);
* `exp_bind`, `exp_map`, `exp_prod`, `exp_pi_prod`, `exp_cond_le` (conditioning on an event of
  probability at least `α` increases expectations of nonnegative functions by at most `1/α`);
* Markov's and Chebyshev's inequalities, the union bound.

`toDistr` turns a distribution of sets into a `Distr` (Section 7).
-/
import SRGLogUpperBound.Sparse.Admissible

open Finset

namespace WLUpper

/-- A probability distribution on a finite type. -/
structure FDist (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  sum_one : ∑ a, w a = 1

namespace FDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Expectation. -/
noncomputable def exp (D : FDist α) (f : α → ℝ) : ℝ := ∑ a, D.w a * f a

/-- Probability of an event. -/
noncomputable def prob (D : FDist α) (P : α → Prop) [DecidablePred P] : ℝ :=
  ∑ a, if P a then D.w a else 0

section Basic

variable (D : FDist α)

theorem prob_eq_exp (P : α → Prop) [DecidablePred P] :
    D.prob P = D.exp (fun a => if P a then 1 else 0) := by
  simp only [prob, exp]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem exp_mono {f g : α → ℝ} (h : ∀ a, 0 < D.w a → f a ≤ g a) : D.exp f ≤ D.exp g := by
  apply sum_le_sum
  intro a _
  rcases (D.nonneg a).lt_or_eq with ha | ha
  · exact mul_le_mul_of_nonneg_left (h a ha) ha.le
  · rw [← ha]; simp

theorem exp_congr {f g : α → ℝ} (h : ∀ a, 0 < D.w a → f a = g a) : D.exp f = D.exp g :=
  le_antisymm (D.exp_mono fun a ha => (h a ha).le) (D.exp_mono fun a ha => (h a ha).ge)

theorem exp_const (c : ℝ) : D.exp (fun _ => c) = c := by
  simp [exp, ← sum_mul, D.sum_one]

theorem exp_add (f g : α → ℝ) : D.exp (fun a => f a + g a) = D.exp f + D.exp g := by
  simp [exp, mul_add, sum_add_distrib]

theorem exp_sub (f g : α → ℝ) : D.exp (fun a => f a - g a) = D.exp f - D.exp g := by
  simp [exp, mul_sub, sum_sub_distrib]

theorem exp_mul_left (c : ℝ) (f : α → ℝ) : D.exp (fun a => c * f a) = c * D.exp f := by
  simp only [exp, mul_sum]
  exact sum_congr rfl fun a _ => by ring

theorem exp_mul_right (c : ℝ) (f : α → ℝ) : D.exp (fun a => f a * c) = D.exp f * c := by
  simp only [exp, sum_mul]
  exact sum_congr rfl fun a _ => by ring

theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    D.exp (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, D.exp (f i) := by
  simp only [exp, mul_sum]
  exact sum_comm

theorem exp_nonneg {f : α → ℝ} (h : ∀ a, 0 < D.w a → 0 ≤ f a) : 0 ≤ D.exp f := by
  have := D.exp_mono (f := fun _ => 0) h
  rwa [exp_const] at this

theorem exp_le_const {f : α → ℝ} {c : ℝ} (h : ∀ a, 0 < D.w a → f a ≤ c) : D.exp f ≤ c := by
  have := D.exp_mono (g := fun _ => c) h
  rwa [exp_const] at this

theorem const_le_exp {f : α → ℝ} {c : ℝ} (h : ∀ a, 0 < D.w a → c ≤ f a) : c ≤ D.exp f := by
  have := D.exp_mono (f := fun _ => c) h
  rwa [exp_const] at this

theorem prob_nonneg (P : α → Prop) [DecidablePred P] : 0 ≤ D.prob P :=
  sum_nonneg fun a _ => by split_ifs <;> simp [D.nonneg a]

theorem prob_le_one (P : α → Prop) [DecidablePred P] : D.prob P ≤ 1 := by
  rw [← D.sum_one]
  exact sum_le_sum fun a _ => by split_ifs <;> simp [D.nonneg a]

theorem prob_mono {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, 0 < D.w a → P a → Q a) : D.prob P ≤ D.prob Q := by
  rw [prob_eq_exp, prob_eq_exp]
  refine D.exp_mono fun a ha => ?_
  by_cases hp : P a
  · rw [ite_eq_left hp, ite_eq_left (h a ha hp)]
  · rw [ite_eq_right hp]; split_ifs <;> norm_num

theorem prob_or_le (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    D.prob (fun a => P a ∨ Q a) ≤ D.prob P + D.prob Q := by
  rw [prob_eq_exp, prob_eq_exp, prob_eq_exp, ← exp_add]
  refine D.exp_mono fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

theorem prob_not (P : α → Prop) [DecidablePred P] :
    D.prob (fun a => ¬ P a) = 1 - D.prob P := by
  have : D.prob (fun a => ¬ P a) + D.prob P = 1 := by
    rw [← D.sum_one]
    simp only [prob, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by by_cases hp : P a <;> simp [hp]
  linarith

theorem prob_congr {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    D.prob P = D.prob Q :=
  sum_congr rfl fun a _ => by simp only [h a]

theorem prob_not' (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, ¬ P a ↔ Q a) :
    D.prob Q = 1 - D.prob P := by
  rw [← prob_not]
  exact (D.prob_congr fun a => (h a).symm)

/-- Inclusion–exclusion for two events. -/
theorem prob_or (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    D.prob (fun a => P a ∨ Q a) = D.prob P + D.prob Q - D.prob (fun a => P a ∧ Q a) := by
  simp only [prob, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

/-- The covariance of two events equals that of their complements. -/
theorem cov_compl (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    D.prob (fun a => P a ∧ Q a) - D.prob P * D.prob Q =
      D.prob (fun a => ¬ P a ∧ ¬ Q a) - D.prob (fun a => ¬ P a) * D.prob (fun a => ¬ Q a) := by
  have h1 : D.prob (fun a => ¬ P a ∧ ¬ Q a) = 1 - D.prob (fun a => P a ∨ Q a) := by
    rw [← prob_not]
    exact D.prob_congr fun a => by tauto
  rw [h1, prob_or, prob_not, prob_not]
  ring

theorem prob_true : D.prob (fun _ => True) = 1 := by
  simp [prob, D.sum_one]

theorem prob_false : D.prob (fun _ => False) = 0 := by
  simp [prob]

theorem prob_and_le_left (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    D.prob (fun a => P a ∧ Q a) ≤ D.prob P :=
  D.prob_mono fun _ _ h => h.1

/-- The union bound over a finite family. -/
theorem prob_exists_le {ι : Type*} (s : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    D.prob (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, D.prob (P i) := by
  classical
  simp only [prob_eq_exp]
  rw [← exp_sum]
  refine D.exp_mono fun a _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hP⟩ := h
    have : (1 : ℝ) ≤ if P i a then 1 else 0 := by rw [ite_eq_left hP]
    exact this.trans (single_le_sum (f := fun i => if P i a then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) hi)
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- **Markov's inequality.** -/
theorem markov {f : α → ℝ} (hf : ∀ a, 0 < D.w a → 0 ≤ f a) {c : ℝ} (hc : 0 < c) :
    D.prob (fun a => c ≤ f a) ≤ D.exp f / c := by
  rw [le_div_iff₀ hc, prob_eq_exp, ← exp_mul_right]
  refine D.exp_mono fun a ha => ?_
  split_ifs with h
  · linarith
  · simp [hf a ha]

/-- **Markov's inequality**, strict version. -/
theorem markov' {f : α → ℝ} (hf : ∀ a, 0 < D.w a → 0 ≤ f a) {c : ℝ} (hc : 0 < c) :
    D.prob (fun a => c < f a) ≤ D.exp f / c :=
  (D.prob_mono fun _ _ h => h.le).trans (D.markov hf hc)

/-- **Chebyshev's inequality.** -/
theorem chebyshev (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    D.prob (fun a => c ≤ |f a - D.exp f|) ≤ D.exp (fun a => (f a - D.exp f) ^ 2) / c ^ 2 := by
  have h := D.markov (f := fun a => (f a - D.exp f) ^ 2) (fun a _ => sq_nonneg _) (pow_pos hc 2)
  refine (D.prob_mono fun a _ ha => ?_).trans h
  have : c ^ 2 ≤ |f a - D.exp f| ^ 2 := pow_le_pow_left₀ hc.le ha 2
  rwa [sq_abs] at this

/-- The variance is at most the second moment about any point. -/
theorem var_le (f : α → ℝ) :
    D.exp (fun a => (f a - D.exp f) ^ 2) = D.exp (fun a => f a ^ 2) - D.exp f ^ 2 := by
  have e : ∀ a, (f a - D.exp f) ^ 2 = f a ^ 2 + (-2 * D.exp f) * f a + D.exp f ^ 2 :=
    fun a => by ring
  simp_rw [e]
  rw [exp_add, exp_add, exp_mul_left, exp_const]
  ring

theorem exists_supp : ∃ a, 0 < D.w a := by
  by_contra h
  push Not at h
  have : ∑ a, D.w a ≤ 0 := sum_nonpos fun a _ => h a
  linarith [D.sum_one]

end Basic

/-! ### Constructions -/

/-- Sequential composition: draw `a ∼ D`, then `b ∼ K a`. -/
def bind (D : FDist α) (K : α → FDist β) : FDist β where
  w b := ∑ a, D.w a * (K a).w b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (D.nonneg a) ((K a).nonneg b)
  sum_one := by
    rw [sum_comm]
    simp [← mul_sum, (K _).sum_one, D.sum_one]

theorem exp_bind (D : FDist α) (K : α → FDist β) (f : β → ℝ) :
    (D.bind K).exp f = D.exp fun a => (K a).exp f := by
  simp only [exp, bind, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem prob_bind (D : FDist α) (K : α → FDist β) (P : β → Prop) [DecidablePred P] :
    (D.bind K).prob P = D.exp fun a => (K a).prob P := by
  rw [prob_eq_exp, exp_bind]
  simp only [prob_eq_exp]

theorem bind_supp {D : FDist α} {K : α → FDist β} {b : β} (h : 0 < (D.bind K).w b) :
    ∃ a, 0 < D.w a ∧ 0 < (K a).w b := by
  by_contra hne
  push Not at hne
  have : (D.bind K).w b ≤ 0 := by
    refine sum_nonpos fun a _ => ?_
    rcases (D.nonneg a).lt_or_eq with ha | ha
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le (hne a ha)
    · rw [← ha, zero_mul]
  linarith

/-- The law of `f a` for `a ∼ D`. -/
def map [DecidableEq β] (f : α → β) (D : FDist α) : FDist β where
  w b := ∑ a, if f a = b then D.w a else 0
  nonneg b := sum_nonneg fun a _ => by split_ifs <;> simp [D.nonneg a]
  sum_one := by
    rw [sum_comm]
    simp [D.sum_one]

theorem exp_map [DecidableEq β] (f : α → β) (D : FDist α) (g : β → ℝ) :
    (D.map f).exp g = D.exp fun a => g (f a) := by
  simp only [exp, map, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
  · simp

theorem prob_map [DecidableEq β] (f : α → β) (D : FDist α) (P : β → Prop) [DecidablePred P] :
    (D.map f).prob P = D.prob fun a => P (f a) := by
  rw [prob_eq_exp, exp_map, prob_eq_exp]

theorem map_supp [DecidableEq β] {f : α → β} {D : FDist α} {b : β} (h : 0 < (D.map f).w b) :
    ∃ a, 0 < D.w a ∧ f a = b := by
  by_contra hne
  push Not at hne
  have : (D.map f).w b ≤ 0 := by
    refine sum_nonpos fun a _ => ?_
    split_ifs with hab
    · rcases (D.nonneg a).lt_or_eq with ha | ha
      · exact absurd hab (hne a ha)
      · rw [← ha]
    · exact le_rfl
  linarith

/-- The point mass. -/
def pure [DecidableEq α] (a : α) : FDist α where
  w b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  sum_one := by simp

theorem exp_pure [DecidableEq α] (a : α) (f : α → ℝ) : (pure a).exp f = f a := by
  simp [exp, pure]

/-- The uniform distribution. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FDist α where
  w _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_one := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    field_simp

theorem exp_uniform [Nonempty α] (f : α → ℝ) :
    (uniform α).exp f = (∑ a, f a) / Fintype.card α := by
  simp only [exp, uniform, sum_div]
  exact sum_congr rfl fun a _ => by ring

theorem prob_uniform [Nonempty α] (P : α → Prop) [DecidablePred P] :
    (uniform α).prob P = #(univ.filter P) / Fintype.card α := by
  rw [prob_eq_exp, exp_uniform, sum_boole]

/-- Independent samples from `D` and `E`. -/
def prod (D : FDist α) (E : FDist β) : FDist (α × β) where
  w p := D.w p.1 * E.w p.2
  nonneg p := mul_nonneg (D.nonneg _) (E.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, E.sum_one, D.sum_one]

theorem exp_prod (D : FDist α) (E : FDist β) (f : α × β → ℝ) :
    (D.prod E).exp f = D.exp fun a => E.exp fun b => f (a, b) := by
  simp only [exp, prod, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem prod_supp {D : FDist α} {E : FDist β} {p : α × β} (h : 0 < (D.prod E).w p) :
    0 < D.w p.1 ∧ 0 < E.w p.2 := by
  simp only [prod] at h
  rcases (D.nonneg p.1).lt_or_eq with h1 | h1
  · rcases (E.nonneg p.2).lt_or_eq with h2 | h2
    · exact ⟨h1, h2⟩
    · rw [← h2, mul_zero] at h; exact absurd h (lt_irrefl 0)
  · rw [← h1, zero_mul] at h; exact absurd h (lt_irrefl 0)

/-- `k` independent samples from `D`. -/
def pi (D : FDist α) (k : ℕ) : FDist (Fin k → α) where
  w f := ∏ i, D.w (f i)
  nonneg f := prod_nonneg fun i _ => D.nonneg _
  sum_one := by
    rw [← Fintype.prod_sum (fun _ : Fin k => D.w), D.sum_one, prod_const_one]

theorem exp_pi_prod (D : FDist α) (k : ℕ) (g : Fin k → α → ℝ) :
    (D.pi k).exp (fun f => ∏ i, g i (f i)) = ∏ i, D.exp (g i) := by
  simp only [exp, pi]
  rw [Fintype.prod_sum (fun i a => D.w a * g i a)]
  exact sum_congr rfl fun f _ => by rw [prod_mul_distrib]

theorem prob_pi_forall (D : FDist α) (k : ℕ) (P : Fin k → α → Prop) [∀ i, DecidablePred (P i)]
    (Q : (Fin k → α) → Prop) [DecidablePred Q] (hQ : ∀ f, Q f ↔ ∀ i, P i (f i)) :
    (D.pi k).prob Q = ∏ i, D.prob (P i) := by
  rw [prob_eq_exp]
  simp only [prob_eq_exp]
  rw [← exp_pi_prod]
  refine (D.pi k).exp_congr fun f _ => ?_
  by_cases h : ∀ i, P i (f i)
  · rw [ite_eq_left ((hQ f).2 h)]
    exact (prod_eq_one fun i _ => by rw [ite_eq_left (h i)]).symm
  · rw [ite_eq_right fun hq => h ((hQ f).1 hq)]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi])).symm

/-- A product over `Fin k` whose factors are one outside `i`. -/
theorem prod_eq_of_one {k : ℕ} (φ : Fin k → ℝ) (i : Fin k) (h : ∀ l, l ≠ i → φ l = 1) :
    ∏ l, φ l = φ i :=
  prod_eq_single i (fun l _ hl => h l hl) (fun h => absurd (mem_univ i) h)

/-- A product over `Fin k` whose factors are one outside `i` and `j`. -/
theorem prod_eq_of_one₂ {k : ℕ} (φ : Fin k → ℝ) {i j : Fin k} (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → φ l = 1) : ∏ l, φ l = φ i * φ j := by
  rw [← mul_prod_erase univ φ (mem_univ i),
    ← mul_prod_erase _ φ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), prod_eq_one, mul_one]
  intro l hl
  obtain ⟨hlj, hl⟩ := mem_erase.1 hl
  exact h l (mem_erase.1 hl).1 hlj

/-- Coordinates of independent samples are distributed as `D`. -/
theorem exp_pi_apply (D : FDist α) (k : ℕ) (i : Fin k) (g : α → ℝ) :
    (D.pi k).exp (fun f => g (f i)) = D.exp g := by
  classical
  have H := exp_pi_prod D k (fun l a => if l = i then g a else 1)
  rw [prod_eq_of_one _ i fun l hl => by simp only [ite_eq_right hl]; exact D.exp_const 1] at H
  simp only [ite_true] at H
  rw [← H]
  refine (D.pi k).exp_congr fun f _ => ?_
  rw [prod_eq_of_one _ i fun l hl => by simp only [ite_eq_right hl]]
  simp

/-- Two distinct coordinates of independent samples are independent. -/
theorem exp_pi_apply₂ (D : FDist α) (k : ℕ) {i j : Fin k} (hij : i ≠ j) (g h : α → ℝ) :
    (D.pi k).exp (fun f => g (f i) * h (f j)) = D.exp g * D.exp h := by
  classical
  have H := exp_pi_prod D k (fun l a => if l = i then g a else if l = j then h a else 1)
  rw [prod_eq_of_one₂ _ hij fun l hi hj => by simp only [ite_eq_right hi, ite_eq_right hj]; exact D.exp_const 1]
    at H
  simp only [ite_true, ite_eq_right hij.symm] at H
  rw [← H]
  refine (D.pi k).exp_congr fun f _ => ?_
  rw [prod_eq_of_one₂ _ hij fun l hi hj => by simp only [ite_eq_right hi, ite_eq_right hj]]
  simp [ite_eq_right hij.symm]

theorem pi_supp {D : FDist α} {k : ℕ} {f : Fin k → α} (h : 0 < (D.pi k).w f) (i : Fin k) :
    0 < D.w (f i) := by
  rcases (D.nonneg (f i)).lt_or_eq with hi | hi
  · exact hi
  · have : (D.pi k).w f = 0 := prod_eq_zero (mem_univ i) hi.symm
    linarith

/-- Conditioning on an event (unchanged if the event has probability zero). -/
noncomputable def cond (D : FDist α) (P : α → Prop) [DecidablePred P] : FDist α :=
  if h : 0 < D.prob P then
    { w := fun a => if P a then D.w a / D.prob P else 0
      nonneg := fun a => by split_ifs <;> [exact div_nonneg (D.nonneg a) h.le; exact le_rfl]
      sum_one := by
        have : ∑ a, (if P a then D.w a / D.prob P else 0) = (∑ a, if P a then D.w a else 0) /
            D.prob P := by
          rw [sum_div]; exact sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [this]
        exact div_self h.ne' }
  else D

theorem cond_w_of_pos (D : FDist α) (P : α → Prop) [DecidablePred P] (h : 0 < D.prob P) (a : α) :
    (D.cond P).w a = if P a then D.w a / D.prob P else 0 := by
  simp [cond, h]

theorem cond_supp {D : FDist α} {P : α → Prop} [DecidablePred P] (h : 0 < D.prob P) {a : α}
    (ha : 0 < (D.cond P).w a) : P a := by
  rw [cond_w_of_pos D P h] at ha
  by_contra hP
  rw [ite_eq_right hP] at ha
  exact lt_irrefl 0 ha

theorem cond_supp' {D : FDist α} {P : α → Prop} [DecidablePred P] {a : α}
    (ha : 0 < (D.cond P).w a) : 0 < D.w a := by
  by_cases h : 0 < D.prob P
  · rw [cond_w_of_pos D P h] at ha
    split_ifs at ha
    · exact (div_pos_iff_of_pos_right h).1 ha
    · exact absurd ha (lt_irrefl 0)
  · simpa [cond, h] using ha

/-- Conditioning on an event of probability at least `α₀` costs at most a factor `1/α₀`. -/
theorem exp_cond_le (D : FDist α) (P : α → Prop) [DecidablePred P] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {α₀ : ℝ} (h0 : 0 < α₀) (hα : α₀ ≤ D.prob P) :
    (D.cond P).exp f ≤ D.exp f / α₀ := by
  have hp : 0 < D.prob P := h0.trans_le hα
  simp only [exp, cond_w_of_pos D P hp]
  rw [sum_div]
  refine sum_le_sum fun a _ => ?_
  split_ifs
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hp h0]
    exact mul_le_mul_of_nonneg_left hα (mul_nonneg (D.nonneg a) (hf a))
  · rw [zero_mul]; exact div_nonneg (mul_nonneg (D.nonneg a) (hf a)) h0.le

theorem prob_cond_le (D : FDist α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    {α₀ : ℝ} (h0 : 0 < α₀) (hα : α₀ ≤ D.prob P) :
    (D.cond P).prob Q ≤ D.prob Q / α₀ := by
  rw [prob_eq_exp, prob_eq_exp]
  exact exp_cond_le D P (fun a => by split_ifs <;> norm_num) h0 hα

/-- A distribution of sets as a `Distr`. -/
def toDistr {V : Type} [Fintype V] [DecidableEq V] (D : FDist (Finset V)) : Distr V :=
  ⟨D.w, D.nonneg, D.sum_one⟩

end FDist

end WLUpper
