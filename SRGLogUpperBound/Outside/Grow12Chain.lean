/- Finite chains of random intersections. Outcomes outside the window are sent to the empty set. -/
import SRGLogUpperBound.Outside.Grow12Est

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

namespace FDist

variable {α : Type*} [Fintype α]

/-- A time-inhomogeneous Markov chain. -/
def chain (D₀ : FDist α) (K : ℕ → α → FDist α) : ℕ → FDist α
  | 0 => D₀
  | i + 1 => (chain D₀ K i).bind (K i)

@[simp] theorem chain_zero (D₀ : FDist α) (K : ℕ → α → FDist α) : chain D₀ K 0 = D₀ := rfl

theorem chain_succ (D₀ : FDist α) (K : ℕ → α → FDist α) (i : ℕ) :
    chain D₀ K (i + 1) = (chain D₀ K i).bind (K i) := rfl

/-- Some point of the support is at least the mean. -/
theorem exists_supp_ge (D : FDist α) (g : α → ℝ) : ∃ a, 0 < D.w a ∧ D.exp g ≤ g a := by
  by_contra hne
  push Not at hne
  obtain ⟨a₀, ha₀⟩ := D.exists_supp
  have h1 : D.exp g < D.exp (fun _ => D.exp g) := by
    unfold exp
    refine sum_lt_sum (fun a _ => ?_) ⟨a₀, mem_univ _, ?_⟩
    · rcases (D.nonneg a).lt_or_eq with ha | ha
      · exact mul_le_mul_of_nonneg_left (hne a ha).le ha.le
      · rw [← ha]; simp
    · exact mul_lt_mul_of_pos_left (hne a₀ ha₀) ha₀
  rw [exp_const] at h1
  exact lt_irrefl _ h1

theorem chain_allSupp {D₀ : FDist α} {K : ℕ → α → FDist α} {I : ℕ → α → Prop}
    (h0 : D₀.AllSupp (I 0)) (hK : ∀ i x, I i x → (K i x).AllSupp (I (i + 1))) :
    ∀ i, (chain D₀ K i).AllSupp (I i)
  | 0 => h0
  | i + 1 => (chain_allSupp h0 hK i).bind (hK i)

end FDist

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

theorem nbhdSet_empty' : nbhdSet G (∅ : Finset V) = ∅ := by
  ext v; simp [mem_nbhdSet]

open Classical in
/-- Killing outside `P`: the state is replaced by `∅` (keeping the defining vertices). -/
noncomputable def killS (P : Finset V → Prop) (st : St V) : St V :=
  if P st.1 then st else (∅, st.2)

theorem killS_fst_or (P : Finset V → Prop) (st : St V) :
    (killS P st) = st ∨ (killS P st).1 = ∅ := by
  unfold killS; split_ifs <;> simp

theorem killS_of (P : Finset V → Prop) {st : St V} (h : P st.1) : killS P st = st := by
  unfold killS; rw [ite_eq_left h]

theorem killS_of_not (P : Finset V → Prop) {st : St V} (h : ¬ P st.1) : killS P st = (∅, st.2) := by
  unfold killS; rw [ite_eq_right h]

/-- Killing keeps a dead state dead (for `(10.3)` with functions vanishing on dead states). -/
theorem fst_killS_empty {P : Finset V → Prop} {st : St V} (h : st.1 = ∅) : (killS P st).1 = ∅ := by
  rcases killS_fst_or P st with h1 | h1
  · rw [h1, h]
  · exact h1

section Grow

variable [Nonempty V] {e j : ℕ}

/-- `q = nʲᵉ γ`. -/
noncomputable def qH (n d e j : ℕ) : ℝ := (n : ℝ) ^ (j * e) * gH n d e j

variable (G) in
/-- The size-weighted step with killing outside `c i U U'`. -/
noncomputable def kStep (n d e j : ℕ) (c : ℕ → Finset V → Finset V → Prop) (i : ℕ) (st : St V) :
    FDist (St V) :=
  (hStep G n d e j st).map (killS (c i st.1))

/-- From a dead state, the step stays dead. -/
theorem hStep_dead {st : St V} (h : st.1 = ∅) :
    (hStep G n d e j st).AllSupp fun st' => st'.1 = ∅ := by
  intro st' hst'
  unfold hStep wGen at hst'
  obtain ⟨o, -, rfl⟩ := FDist.map_supp hst'
  cases o with
  | none => rfl
  | some ω => simp [h, nbhdSet_empty']

theorem kStep_dead (c : ℕ → Finset V → Finset V → Prop) (i : ℕ) {st : St V} (h : st.1 = ∅) :
    (kStep G n d e j c i st).AllSupp fun st' => st'.1 = ∅ := by
  intro st' hst'
  unfold kStep at hst'
  obtain ⟨a, ha, rfl⟩ := FDist.map_supp hst'
  exact fst_killS_empty (hStep_dead h a ha)

open Classical in
/-- **`(10.3)` for the killed step**, with the expectation over `Z` written as a sum. -/
theorem kStep_tilt (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hγ : 0 < gH n d e j)
    (c : ℕ → Finset V → Finset V → Prop) (i : ℕ) (st : St V) (f : Finset V → ℝ) (hf : f ∅ = 0) :
    (kStep G n d e j c i st).exp (fun st' => f st'.1 / #st'.1) =
      (∑ ω : Fin j → Fin e → V, if c i st.1 (nbhdSet G st.1 ∩ hJ G ω) then
        f (nbhdSet G st.1 ∩ hJ G ω) else 0) / (qH n d e j * #st.1) := by
  classical
  rw [kStep, FDist.exp_map]
  set g : Finset V → ℝ := fun U' => if c i st.1 U' then f U' else 0 with hg
  have e1 : ∀ st' : St V, f (killS (c i st.1) st').1 / #(killS (c i st.1) st').1 =
      g st'.1 / #st'.1 := by
    intro st'
    by_cases hc : c i st.1 st'.1
    · rw [killS_of _ hc]; simp [g, hc]
    · rw [killS_of_not _ hc]; simp [g, hc, hf]
  rw [FDist.exp_congr _ fun st' _ => e1 st', hStep,
    wGen_tilt (hJ_hs h hd hγ st.1) g (by simp [g, hf])]
  have hcard : (Fintype.card V : ℝ) = n := by exact_mod_cast h.card
  have hn0 : (0 : ℝ) < n := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  unfold FDist.exp
  simp_rw [hZ_w, hcard]
  rw [← mul_sum, qH]
  have : ((1 : ℝ) / n) ^ (j * e) = 1 / (n : ℝ) ^ (j * e) := by rw [one_div_pow]
  rw [this]
  have hpow : (0 : ℝ) < (n : ℝ) ^ (j * e) := by positivity
  rcases (Nat.cast_nonneg #st.1 : (0 : ℝ) ≤ #st.1).lt_or_eq with hU | hU
  · field_simp
    rfl
  · rw [← hU]; simp

theorem sum_snoc_pi {s : ℕ} {Ω M : Type*} [Fintype Ω] [AddCommMonoid M]
    (F : (Fin (s + 1) → Ω) → M) :
    ∑ z, F z = ∑ z' : Fin s → Ω, ∑ x, F (Fin.snoc z' x) := by
  rw [← (Fin.snocEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

end Grow

end WLUpper
