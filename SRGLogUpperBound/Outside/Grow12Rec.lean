import SRGLogUpperBound.Outside.Grow12Chain

open Finset

set_option linter.unusedSectionVars false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

/-! ### Generalities -/
theorem wexp_card_le_one (D : FDist (St V)) (E : Finset V → Prop) :
    wexp D E (fun U => (#U : ℝ)) ≤ 1 := by
  classical
  unfold wexp
  refine FDist.exp_le_const _ fun st _ => ?_
  split_ifs
  · exact div_self_le_one _
  · norm_num

theorem sum_aV_le_n (D : FDist (St V)) (E : Finset V → Prop) : ∑ x, aV n D E x ≤ n := by
  classical
  unfold aV
  rw [← mul_sum, ← wexp_sum]
  have e : (fun U : Finset V => ∑ x, if x ∈ U then (1 : ℝ) else 0) = fun U => (#U : ℝ) := by
    funext U
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (wexp_card_le_one D E)

theorem eST_eq_sum_sum' (U : Finset V) :
    eST G U U = ∑ x, ∑ y, if x ∈ U ∧ y ∈ U ∧ G.Adj x y then 1 else 0 := by
  have e : (U ×ˢ U).filter (fun p : V × V => G.Adj p.1 p.2) =
      (univ ×ˢ univ).filter fun p : V × V => p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2 := by
    ext p; simp [and_assoc]
  unfold eST
  rw [e, card_filter, sum_product]

theorem sum_nbhd_ind (S : Finset V) :
    ∑ x, ∑ y ∈ nbhd G x, (if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) = (eST G S S : ℝ) := by
  rw [eST_eq_sum_sum']
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [nbhd, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hxy : G.Adj x y <;> simp [hx, hy, hxy]

section Cross

variable [Nonempty V] {e j : ℕ}

/-- The support of a size-weighted step. -/
theorem hStep_supp {st st' : St V} (h : 0 < (hStep G n d e j st).w st') :
    st' = (∅, st.2) ∨ ∃ ω : Fin j → Fin e → V, st' = (nbhdSet G st.1 ∩ hJ G ω, st.2 ∪ hVs ω) := by
  unfold hStep wGen at h
  obtain ⟨o, -, rfl⟩ := FDist.map_supp h
  cases o with
  | none => left; rfl
  | some ω => right; exact ⟨ω, rfl⟩

variable (V) in
/-- The uniformly random singleton. -/
noncomputable def singD : FDist (St V) := (FDist.uniform V).map fun v => ({v}, {v})

/-- The window forces a nonempty outcome from a nonempty set. -/
theorem win_ne {γ K R : ℝ} (hγ : 0 < γ) (hK : 0 < K) {U U' : Finset V} (hU : U.Nonempty)
    (hw : win γ K R U U') : U'.Nonempty := by
  have hU0 : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  have : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) hw.1
  exact card_pos.1 (by exact_mod_cast this)
end Cross

section Rec

variable [Nonempty V] {e j : ℕ}

theorem hZ_exp (h : G.IsSRGWith n d ℓ μ) (g : (Fin j → Fin e → V) → ℝ) :
    (hZ V e j).exp g = (∑ ω, g ω) / (n : ℝ) ^ (j * e) := by
  unfold FDist.exp
  simp only [hZ_w, h.card, one_div_pow]
  rw [← mul_sum, one_div_mul_eq_div]

/-- **The tilt** for a killed step: `E[f(U')/|U'|] ≤ E_ω f(N(U) ∩ J_ω)/(γ|U|)`. -/
theorem kStep_le (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hγ : 0 < gH n d e j)
    (c : ℕ → Finset V → Finset V → Prop) (i : ℕ) (st : St V) (f : Finset V → ℝ)
    (hf : ∀ U, 0 ≤ f U) (hf0 : f ∅ = 0) :
    (kStep G n d e j c i st).exp (fun st' => f st'.1 / #st'.1) ≤
      (hZ V e j).exp (fun ω => f (nbhdSet G st.1 ∩ hJ G ω)) / (gH n d e j * #st.1) := by
  classical
  rw [kStep_tilt h hd hγ c i st f hf0, hZ_exp h, qH, div_div, mul_assoc]
  refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ => ?_) (by positivity)
  split_ifs
  · exact le_rfl
  · exact hf _

theorem kStep_gle (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hγ : 0 < gH n d e j)
    (c : ℕ → Finset V → Finset V → Prop) (i : ℕ) (D : FDist (St V)) {E E' : Finset V → Prop}
    (hmono : ∀ st, ¬ E st.1 → (kStep G n d e j c i st).AllSupp fun st' => ¬ E' st'.1)
    (hne : ∀ U, E U → U.Nonempty) :
    GStepLE G (hZ V e j) (hJ G) (gH n d e j) D (kStep G n d e j c i) E E' 1 :=
  ⟨one_pos, hmono, fun st _ hE => hne _ hE, fun st _ _ f hf hf0 => by
    rw [div_one]; exact kStep_le h hd hγ c i st f hf hf0⟩

theorem kStep_supp {c : ℕ → Finset V → Finset V → Prop} {i : ℕ} {st st' : St V}
    (hst : 0 < (kStep G n d e j c i st).w st') : st'.1 = ∅ ∨ c i st.1 st'.1 := by
  unfold kStep at hst
  obtain ⟨a, -, rfl⟩ := FDist.map_supp hst
  by_cases hc : c i st.1 a.1
  · right; rw [killS_of _ hc]; exact hc
  · left; rw [killS_of_not _ hc]

theorem aV_singD_le (h : G.IsSRGWith n d ℓ μ) (E : Finset V → Prop) (x : V) :
    aV n (singD V) E x ≤ 1 := by
  classical
  unfold aV wexp singD
  rw [FDist.exp_map, FDist.exp_uniform, h.card]
  have hs : ∑ v : V, (if E ({v} : Finset V) then
      (if x ∈ ({v} : Finset V) then (1 : ℝ) else 0) / #({v} : Finset V) else 0) ≤ 1 := by
    calc _ ≤ ∑ v : V, (if x = v then (1 : ℝ) else 0) := sum_le_sum fun v _ => by
          simp only [mem_singleton, card_singleton, Nat.cast_one, div_one]
          split_ifs <;> simp_all
      _ = 1 := by rw [sum_ite_eq]; simp
  have hn : (0 : ℝ) < n := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos
    rw [h.card] at h1
    exact_mod_cast h1
  have e : ∀ S : ℝ, (n : ℝ) * (S / n) = S := fun S => by field_simp
  rw [e]
  exact hs


theorem yV_singD_le (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hd : 0 < d)
    (E : Finset V → Prop) {x y : V} (hxy : x ≠ y) :
    yV G n d (singD V) E x y ≤ 1 + 2 * R := by
  classical
  unfold yV wexp singD
  rw [FDist.exp_map, FDist.exp_uniform, h.card]
  have hs : ∑ v : V, (if E ({v} : Finset V) then (if x ∈ nbhdSet G {v} ∧ y ∈ nbhdSet G {v}
      then (1 : ℝ) else 0) / #({v} : Finset V) else 0) ≤ #(nbhd G x ∩ nbhd G y) := by
    calc _ ≤ ∑ v : V, (if v ∈ nbhd G x ∩ nbhd G y then (1 : ℝ) else 0) :=
          sum_le_sum fun v _ => by
            simp only [card_singleton, Nat.cast_one, div_one, mem_nbhdSet, mem_singleton,
              exists_eq_left, mem_inter, mem_nbhd]
            simp only [G.adj_comm v x, G.adj_comm v y]
            split_ifs <;> norm_num
      _ = _ := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hn : 0 < n := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos
    rwa [h.card] at h1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR := hP.R_ge
  have h1 : (#(nbhd G x ∩ nbhd G y) : ℝ) ≤ (d : ℝ) ^ 2 / n * (1 + 2 * R) := by
    refine (codeg_le h hP hxy).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    split_ifs <;> linarith
  have e : ((n : ℝ) / d) ^ 2 * ((d : ℝ) ^ 2 / n * (1 + 2 * R) / n) = 1 + 2 * R := by
    field_simp
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hs.trans h1) hnR.le)
    (by positivity)) (le_of_eq e)

/-! ### Iterating on edges -/

theorem Kop_add_const_adj (h : G.IsSRGWith n d ℓ μ) (f : V → V → ℝ) (c : ℝ) {x y : V}
    (hxy : G.Adj x y) :
    Kop G n d (fun a b => f a b + c) x y = Kop G n d f x y + cK n d ℓ μ * c := by
  have := Kpow_add_const (n := n) (d := d) h 1 f c hxy
  rw [pow_one] at this
  exact this

/-- **Iterating on edges with mixing**: if `Y_{k+1} ≤ c₀ + 4𝒦Y_k` on edges for `k < r` and
`ε^{2r} ‖Y_0‖² ≤ 1`, then on edges `Y_r ≤ 4^r (C^r Ȳ_0 + 1) + c₀(4C+1)^r`. -/
theorem edge_iter (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (Y : ℕ → V → V → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (r : ℕ)
    (hY0 : ∀ a b, 0 ≤ Y 0 a b)
    (hstep : ∀ k < r, ∀ x y, G.Adj x y → Y (k + 1) x y ≤ c₀ + 4 * Kop G n d (Y k) x y)
    (hmix : ((6 + 3 * C₀ ^ 2 * R ^ 2) / m ^ 2) ^ r * eSum G (fun a b => Y 0 a b ^ 2) ≤ 1)
    {x y : V} (hxy : G.Adj x y) :
    Y r x y ≤ 4 ^ r * ((3 + 4 * C₀ ^ 2) ^ r * (eSum G (Y 0) / (n * d)) + 1) +
      c₀ * (4 * (3 + 4 * C₀ ^ 2) + 1) ^ r := by
  set Λ : ℝ := 4 * (3 + 4 * C₀ ^ 2) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hcK : ∀ {a b : V}, G.Adj a b → 4 * cK n d ℓ μ ≤ Λ := fun hab => by
    have := cK_le h hP hn hd hab; rw [hΛ]; linarith
  have claim : ∀ k, k ≤ r → ∀ a b, G.Adj a b →
      Y k a b ≤ 4 ^ k * Kpow G n d k (Y 0) a b + c₀ * (Λ + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ a b _
      show Y 0 a b ≤ 4 ^ 0 * Y 0 a b + c₀ * (Λ + 1) ^ 0
      simp only [pow_zero, one_mul, mul_one]; linarith
    | succ k ih =>
      intro hk a b hab
      have h1 := hstep k (by omega) a b hab
      have h2 : Kop G n d (Y k) a b ≤ Kop G n d (fun a' b' =>
          4 ^ k * Kpow G n d k (Y 0) a' b' + c₀ * (Λ + 1) ^ k) a b :=
        Kop_mono (fun a' b' hab' => ih (by omega) a' b' hab') a b
      rw [Kop_add_const_adj h _ _ hab, Kop_smul] at h2
      have h3 : Kop G n d (Kpow G n d k (Y 0)) a b = Kpow G n d (k + 1) (Y 0) a b := rfl
      rw [h3] at h2
      have h4 := hcK hab
      have hpow : 1 ≤ (Λ + 1) ^ k := one_le_pow₀ (by linarith)
      have h5 : c₀ ≤ c₀ * (Λ + 1) ^ k := le_mul_of_one_le_right hc₀ hpow
      have h6 : 4 * cK n d ℓ μ * (c₀ * (Λ + 1) ^ k) ≤ Λ * (c₀ * (Λ + 1) ^ k) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have e : c₀ * (Λ + 1) ^ (k + 1) = c₀ * (Λ + 1) ^ k + Λ * (c₀ * (Λ + 1) ^ k) := by ring
      rw [e, pow_succ]
      nlinarith
  have hc := claim r le_rfl x y hxy
  -- mixing
  have hdev := Kpow_dev_sq h hP hn hd (Y 0) r hxy
  set M := eSum G (Y 0) / (n * d) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    exact div_nonneg (eSum_nonneg fun a b _ => hY0 a b) (by positivity)
  have h1 : Kpow G n d r (Y 0) x y - cK n d ℓ μ ^ r * M ≤ 1 := by
    have := hdev.trans hmix
    nlinarith [sq_nonneg (Kpow G n d r (Y 0) x y - cK n d ℓ μ ^ r * M - 1)]
  have h2 : cK n d ℓ μ ^ r * M ≤ (3 + 4 * C₀ ^ 2) ^ r * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cK_nonneg h hxy) (cK_le h hP hn hd hxy) r) hM0
  have h3 : Kpow G n d r (Y 0) x y ≤ (3 + 4 * C₀ ^ 2) ^ r * M + 1 := by linarith
  have h4 : (4 : ℝ) ^ r * Kpow G n d r (Y 0) x y ≤ 4 ^ r * ((3 + 4 * C₀ ^ 2) ^ r * M + 1) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem Pop_iter_le_sup (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) {f : V → ℝ} {c : ℝ}
    (hf : ∀ x, f x ≤ c) : ∀ i x, (Pop G d)^[i] f x ≤ c
  | 0, x => hf x
  | i + 1, x => by
    rw [Function.iterate_succ_apply']
    exact Pop_le_sup (fun y => Pop_iter_le_sup h hd hf i y) h hd x

end Rec

end WLUpper
