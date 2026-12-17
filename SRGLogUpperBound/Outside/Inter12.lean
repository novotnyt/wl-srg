import SRGLogUpperBound.Outside.Common12

open Finset Function

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}


/-! ### Counting tuples -/

/-- `#{z : Fin a → V | ∀ i, z i ∈ X} = |X|^a`. -/
theorem card_tuples_mem {a : ℕ} (X : Finset V) :
    #(univ.filter fun z : Fin a → V => ∀ i, z i ∈ X) = #X ^ a := by
  have : (univ.filter fun z : Fin a → V => ∀ i, z i ∈ X) = Fintype.piFinset fun _ => X := by
    ext z; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem sum_tuples_ite {a : ℕ} (X : Finset V) (c : ℝ) :
    ∑ z : Fin a → V, (if ∀ i, z i ∈ X then c else 0) = (#X : ℝ) ^ a * c := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_tuples_mem]
  push_cast; ring

variable (G) in
/-- `N(z₁) ∩ ⋯ ∩ N(z_a)`. -/
def interU {a : ℕ} (z : Fin a → V) : Finset V := univ.filter fun y => ∀ i, G.Adj (z i) y

omit [DecidableEq V] in
theorem mem_interU {a : ℕ} (z : Fin a → V) (y : V) :
    y ∈ interU G z ↔ ∀ i, z i ∈ nbhd G y := by
  simp only [interU, mem_filter, mem_univ, true_and, mem_nbhd]
  exact forall_congr' fun i => ⟨fun h => h.symm, fun h => h.symm⟩

theorem mem_interU₂ {a : ℕ} (z : Fin a → V) (y y' : V) :
    (y ∈ interU G z ∧ y' ∈ interU G z) ↔ ∀ i, z i ∈ nbhd G y ∩ nbhd G y' := by
  simp only [mem_interU, mem_inter]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- `∑_z |U₀(z)| = n d^a`. -/
theorem sum_card_interU (hG : G.IsSRGWith n d ℓ μ) (a : ℕ) :
    ∑ z : Fin a → V, (#(interU G z) : ℝ) = n * (d : ℝ) ^ a := by
  have e : ∀ z : Fin a → V, (#(interU G z) : ℝ) = ∑ y, if y ∈ interU G z then 1 else 0 := by
    intro z; rw [sum_boole, filter_mem_eq_inter, univ_inter]
  simp only [e]
  rw [sum_comm]
  have : ∀ y : V, ∑ z : Fin a → V, (if y ∈ interU G z then (1 : ℝ) else 0) = (d : ℝ) ^ a := by
    intro y
    simp only [mem_interU]
    rw [sum_tuples_ite, card_nbhd hG, mul_one]
  simp only [this, sum_const, card_univ, hG.card, nsmul_eq_mul]

/-- `|N(y) ∩ N(y')|^a ≤ [y = y'] d^a + [y ~ y'] λ^a + μ^a`. -/
theorem card_common_pow_le (hG : G.IsSRGWith n d ℓ μ) (a : ℕ) (y y' : V) :
    ((#(nbhd G y ∩ nbhd G y') : ℕ) : ℝ) ^ a ≤
      (if y = y' then (d : ℝ) ^ a else 0) + (if G.Adj y y' then (ℓ : ℝ) ^ a else 0) +
        (μ : ℝ) ^ a := by
  by_cases h1 : y = y'
  · subst h1
    rw [inter_self, card_nbhd hG, ite_eq_left rfl, ite_eq_right (G.irrefl)]
    have : (0 : ℝ) ≤ (μ : ℝ) ^ a := by positivity
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : G.Adj y y'
    · rw [ite_eq_left h2, card_inter_of_adj hG h2]
      have : (0 : ℝ) ≤ (μ : ℝ) ^ a := by positivity
      linarith
    · rw [ite_eq_right h2, card_inter_of_not_adj hG h1 h2]
      simp

/-- `∑_z |U₀(z)|² ≤ n d^a + n d λ^a + n² μ^a`. -/
theorem sum_card_interU_sq_le (hG : G.IsSRGWith n d ℓ μ) (a : ℕ) :
    ∑ z : Fin a → V, (#(interU G z) : ℝ) ^ 2 ≤
      n * (d : ℝ) ^ a + n * d * (ℓ : ℝ) ^ a + (n : ℝ) ^ 2 * (μ : ℝ) ^ a := by
  have e : ∀ z : Fin a → V, (#(interU G z) : ℝ) ^ 2 =
      ∑ y, ∑ y', if y ∈ interU G z ∧ y' ∈ interU G z then 1 else 0 := by
    intro z
    rw [← sum_pair_mem]
  simp only [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin a → V)))]
  have h1 : ∀ y y' : V, ∑ z : Fin a → V,
      (if y ∈ interU G z ∧ y' ∈ interU G z then (1 : ℝ) else 0) =
        ((#(nbhd G y ∩ nbhd G y') : ℕ) : ℝ) ^ a := by
    intro y y'
    simp only [mem_interU₂]
    rw [sum_tuples_ite, mul_one]
  simp only [h1]
  calc ∑ y : V, ∑ y' : V, ((#(nbhd G y ∩ nbhd G y') : ℕ) : ℝ) ^ a ≤
      ∑ y : V, ∑ y' : V, ((if y = y' then (d : ℝ) ^ a else 0) +
        (if G.Adj y y' then (ℓ : ℝ) ^ a else 0) + (μ : ℝ) ^ a) :=
        sum_le_sum fun y _ => sum_le_sum fun y' _ => card_common_pow_le hG a y y'
    _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          hG.card, nsmul_eq_mul]
        have : ∀ y : V, ∑ y' : V, (if G.Adj y y' then (ℓ : ℝ) ^ a else 0) = d * (ℓ : ℝ) ^ a := by
          intro y
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          have : #(univ.filter fun y' => G.Adj y y') = d := card_nbhd hG y
          rw [this]
        simp only [this, sum_const, card_univ, hG.card, nsmul_eq_mul]
        ring

/-! ### The window -/

/-- **Choice of a window.** If `f ≥ 0` has mean `a ≥ 1` and second moment at most `(2 + b)a²`,
then some dyadic window `[u, 2u)` with `a/2 ≤ u < 4(2+b)a` carries at least a
`a/(8Ju)`-fraction of the points, `J = ⌈8(2+b)⌉`. -/
theorem window_exists {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hsum : ∑ x, f x = Fintype.card α * a)
    (hsq : ∑ x, f x ^ 2 ≤ Fintype.card α * ((2 + b) * a ^ 2)) :
    ∃ u : ℝ, a / 2 ≤ u ∧ u < 4 * (2 + b) * a ∧
      Fintype.card α * a / (8 * ⌈8 * (2 + b)⌉₊ * u) ≤
        #(univ.filter fun x => u ≤ f x ∧ f x < 2 * u) := by
  classical
  set N : ℝ := ((Fintype.card α : ℕ) : ℝ) with hN
  set K : ℝ := 4 * (2 + b) with hK
  set J : ℕ := ⌈8 * (2 + b)⌉₊ with hJ
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by positivity
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hJ1 : (8 : ℝ) * (2 + b) ≤ J := Nat.le_ceil _
  have hJ0 : (0 : ℝ) < J := by linarith
  -- small values
  have hlow : ∑ x, f x * (if f x < a / 2 then 1 else 0) ≤ N * a / 2 := by
    calc ∑ x, f x * (if f x < a / 2 then 1 else 0) ≤ ∑ _x : α, a / 2 := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with h
          · linarith
          · rw [mul_zero]; linarith
      _ = N * a / 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  -- large values
  have hhigh : ∑ x, f x * (if K * a ≤ f x then 1 else 0) ≤ N * a / 4 := by
    have h1 : ∑ x, f x * (if K * a ≤ f x then 1 else 0) ≤ ∑ x, f x ^ 2 / (K * a) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · rw [mul_one, le_div_iff₀ (by positivity)]
        nlinarith [hf x]
      · rw [mul_zero]; positivity
    rw [← sum_div] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : N * ((2 + b) * a ^ 2) ≤ N * a / 4 * (K * a) := by
      rw [hK]; nlinarith
    linarith
  -- the middle
  have hmid : N * a / 4 ≤ ∑ x, f x * (if a / 2 ≤ f x ∧ f x < K * a then 1 else 0) := by
    have e : ∀ x, f x = f x * (if f x < a / 2 then 1 else 0) +
        f x * (if a / 2 ≤ f x ∧ f x < K * a then 1 else 0) +
        f x * (if K * a ≤ f x then 1 else 0) := by
      intro x
      by_cases h1 : f x < a / 2
      · have h2 : ¬ (a / 2 ≤ f x ∧ f x < K * a) := fun h => by linarith [h.1]
        have h3 : ¬ K * a ≤ f x := by nlinarith
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
      · by_cases h2 : f x < K * a
        · have h3 : ¬ K * a ≤ f x := by linarith
          rw [ite_eq_right h1, ite_eq_left ⟨not_lt.1 h1, h2⟩, ite_eq_right h3]; ring
        · have h3 : K * a ≤ f x := by linarith
          rw [ite_eq_right h1, ite_eq_right (fun h => h2 h.2), ite_eq_left h3]; ring
    have : ∑ x, f x = ∑ x, f x * (if f x < a / 2 then 1 else 0) +
        ∑ x, f x * (if a / 2 ≤ f x ∧ f x < K * a then 1 else 0) +
        ∑ x, f x * (if K * a ≤ f x then 1 else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => e x
    linarith
  -- the windows
  set W : ℕ → α → ℝ := fun j x =>
    f x * (if 2 ^ j * a / 2 ≤ f x ∧ f x < 2 ^ (j + 1) * a / 2 ∧ f x < K * a then 1 else 0) with hW
  have hcover : ∀ x, f x * (if a / 2 ≤ f x ∧ f x < K * a then 1 else 0) ≤
      ∑ j ∈ range J, W j x := by
    intro x
    split_ifs with h
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * f x / a by
        rw [le_div_iff₀ ha0]; linarith [h.1]) (show (1 : ℝ) < 2 by norm_num)
      have hjJ : j < J := by
        have h2 : (2 : ℝ) ^ j < 2 * K := by
          calc (2 : ℝ) ^ j ≤ 2 * f x / a := hj1
            _ < 2 * K := by rw [div_lt_iff₀ ha0]; nlinarith [h.2]
        have h3 : (2 : ℝ) * K ≤ J := by rw [hK]; linarith
        have h4 : (2 : ℝ) ^ j < (2 : ℝ) ^ J := by
          calc (2 : ℝ) ^ j < J := lt_of_lt_of_le h2 h3
            _ ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h4
      have hWj : W j x = f x := by
        simp only [hW]
        rw [ite_eq_left, mul_one]
        refine ⟨?_, ?_, h.2⟩
        · rw [le_div_iff₀ ha0] at hj1
          linarith
        · rw [div_lt_iff₀ ha0] at hj2
          linarith
      rw [mul_one, ← hWj]
      exact single_le_sum (f := fun j => W j x) (fun i _ => by
        simp only [hW]; split_ifs <;> simp [hf x]) (mem_range.2 hjJ)
    · rw [mul_zero]
      exact sum_nonneg fun j _ => by simp only [hW]; split_ifs <;> simp [hf x]
  have hsumW : N * a / 4 ≤ ∑ j ∈ range J, ∑ x, W j x := by
    rw [sum_comm]
    exact hmid.trans (sum_le_sum fun x _ => hcover x)
  -- pigeonhole
  obtain ⟨j, hjJ, hj⟩ : ∃ j ∈ range J, N * a / 4 / J ≤ ∑ x, W j x := by
    by_contra hcon
    push Not at hcon
    have : ∑ j ∈ range J, ∑ x, W j x < ∑ _j ∈ range J, N * a / 4 / J :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by exact_mod_cast hJ0)⟩ hcon
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have e : (J : ℝ) * (N * a / 4 / J) = N * a / 4 := by field_simp
    linarith
  set u : ℝ := 2 ^ j * a / 2 with hu
  have hu0 : 0 < u := by positivity
  -- the window is nonempty below `Ka`
  have hpos : 0 < ∑ x, W j x := lt_of_lt_of_le (by positivity) hj
  obtain ⟨x₀, -, hx₀⟩ := exists_lt_of_sum_lt (show ∑ _x : α, (0 : ℝ) < ∑ x, W j x by simpa)
  have hx₀' : 2 ^ j * a / 2 ≤ f x₀ ∧ f x₀ < 2 ^ (j + 1) * a / 2 ∧ f x₀ < K * a := by
    simp only [hW] at hx₀
    by_contra hc
    rw [ite_eq_right hc, mul_zero] at hx₀
    exact lt_irrefl _ hx₀
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [hu]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  · exact lt_of_le_of_lt hx₀'.1 hx₀'.2.2
  · have h2 : ∑ x, W j x ≤ 2 * u * #(univ.filter fun x => u ≤ f x ∧ f x < 2 * u) := by
      calc ∑ x, W j x ≤ ∑ x, (if u ≤ f x ∧ f x < 2 * u then 2 * u else 0) := by
            refine sum_le_sum fun x _ => ?_
            simp only [hW]
            by_cases h1 : 2 ^ j * a / 2 ≤ f x ∧ f x < 2 ^ (j + 1) * a / 2 ∧ f x < K * a
            · have e2 : (2 : ℝ) ^ (j + 1) * a / 2 = 2 * u := by rw [hu, pow_succ]; ring
              have h1' : u ≤ f x ∧ f x < 2 * u := ⟨h1.1, e2 ▸ h1.2.1⟩
              rw [ite_eq_left h1, ite_eq_left h1', mul_one]; exact h1'.2.le
            · rw [ite_eq_right h1, mul_zero]; split_ifs <;> linarith
        _ = _ := by rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; ring
    have e : N * a / (8 * J * u) = N * a / 4 / J / (2 * u) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith

/-! ### The conditioned sample -/

variable (G) in
/-- The window weight `1[u ≤ |U₀(z)| < 2u]`. -/
noncomputable def winW {a : ℕ} (u : ℝ) (z : Fin a → V) : ℝ :=
  if u ≤ #(interU G z) ∧ (#(interU G z) : ℝ) < 2 * u then 1 else 0

omit [DecidableEq V] in
theorem winW_nonneg {a : ℕ} (u : ℝ) (z : Fin a → V) : 0 ≤ winW G u z := by
  unfold winW; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem winW_le_one {a : ℕ} (u : ℝ) (z : Fin a → V) : winW G u z ≤ 1 := by
  unfold winW; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem winW_pos {a : ℕ} {u : ℝ} {z : Fin a → V} (hz : 0 < winW G u z) :
    u ≤ #(interU G z) ∧ (#(interU G z) : ℝ) < 2 * u := by
  unfold winW at hz
  split_ifs at hz with h
  · exact h
  · exact absurd hz (lt_irrefl _)

omit [DecidableEq V] in
theorem sum_winW {a : ℕ} (u : ℝ) :
    ∑ z : Fin a → V, winW G u z =
      #(univ.filter fun z : Fin a → V => u ≤ #(interU G z) ∧ (#(interU G z) : ℝ) < 2 * u) := by
  unfold winW; rw [sum_boole]

/-- The two divisions of the spread bound. -/
theorem win_aux {X Y u u₀ J S : ℝ} (hS : Y * u₀ / (8 * J * u) ≤ S) (hu : u₀ / 2 ≤ u)
    (hu₀ : 0 < u₀) (hJ : 0 < J) (hX : 0 ≤ X) (hY : 0 < Y) :
    X / u / S ≤ 8 * J * X / (Y * u₀) ∧ X / u ^ 2 / S ≤ 16 * J * X / (Y * u₀ ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have h1 : X / u / S ≤ X / u / (Y * u₀ / (8 * J * u)) := by gcongr
  have h2 : X / u ^ 2 / S ≤ X / u ^ 2 / (Y * u₀ / (8 * J * u)) := by gcongr
  refine ⟨h1.trans (le_of_eq (by field_simp)), h2.trans ?_⟩
  have e : X / u ^ 2 / (Y * u₀ / (8 * J * u)) = 8 * J * X / (Y * u₀ * u) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ 8 * J * X * Y * u₀ := by positivity
  nlinarith

theorem pow_div_identities (hn : 0 < n) (hd : 0 < d) (a : ℕ) :
    (n : ℝ) ^ a * (n * ((d : ℝ) / n) ^ a) = n * (d : ℝ) ^ a ∧
    (n : ℝ) ^ a * (n * ((d : ℝ) / n) ^ a) ^ 2 = (n : ℝ) ^ 2 * ((d : ℝ) ^ 2 / n) ^ a ∧
    ∀ c : ℝ, c ^ a = ((n : ℝ) * c / (d : ℝ) ^ 2) ^ a * ((d : ℝ) ^ 2 / n) ^ a := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hdR : (d : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, fun c => ?_⟩
  · rw [div_pow]; field_simp
  · rw [div_pow, div_pow]; field_simp; ring
  · rw [← mul_pow]; congr 1; field_simp

/-- **The spread bound** of the window-conditioned intersection. -/
theorem inter_spread (hG : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d) {a : ℕ}
    {b u J : ℝ} (hb0 : 0 ≤ b) (hJ : 0 < J) (hb : ((n : ℝ) * ℓ / (d : ℝ) ^ 2) ^ a ≤ b * (n / d))
    (hμ : (μ : ℝ) ≤ (d : ℝ) ^ 2 / n)
    (hu : n * ((d : ℝ) / n) ^ a / 2 ≤ u)
    (hcount : (n : ℝ) ^ a * (n * ((d : ℝ) / n) ^ a) / (8 * J * u) ≤ ∑ z : Fin a → V, winW G u z)
    (hpos : 0 < ∑ z : Fin a → V, winW G u z) :
    Spread G n d (16 * J * (1 + b)) (tupleTest (winW G u) (winW_nonneg u) hpos (interU G)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set u₀ : ℝ := n * ((d : ℝ) / n) ^ a with hu₀
  have hu₀0 : 0 < u₀ := by positivity
  have hu0 : 0 < u := by linarith
  obtain ⟨E1, E2, E3⟩ := pow_div_identities hn hd a
  have hnμ : (n : ℝ) * μ / (d : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    rw [le_div_iff₀ hnR] at hμ; linarith
  -- the pair bound for a common neighbourhood of size `c`
  have hpair : ∀ y y' : V, (tupleTest (winW G u) (winW_nonneg u) hpos (interU G)).exp
      (fun st => sw st.1 y * sw st.1 y') ≤
        16 * J * (((n : ℝ) * #(nbhd G y ∩ nbhd G y') / (d : ℝ) ^ 2) ^ a) / n ^ 2 := by
    intro y y'
    refine (exp_tupleTest_le _ (fun z => if ∀ i, z i ∈ nbhd G y ∩ nbhd G y' then 1 / u ^ 2 else 0)
      (fun z hz => ?_) (winW_le_one u) (fun z => by split_ifs <;> positivity)).trans ?_
    · obtain ⟨h1, -⟩ := winW_pos hz
      have hU0 : (0 : ℝ) < #(interU G z) := lt_of_lt_of_le hu0 h1
      simp only [sw]
      by_cases hyy : y ∈ interU G z ∧ y' ∈ interU G z
      · rw [ite_eq_left hyy.1, ite_eq_left hyy.2, ite_eq_left ((mem_interU₂ z y y').1 hyy)]
        rw [div_mul_div_comm, one_mul, ← sq]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu0.le h1 2)
      · have : (if y ∈ interU G z then 1 / (#(interU G z) : ℝ) else 0) *
            (if y' ∈ interU G z then 1 / (#(interU G z) : ℝ) else 0) = 0 := by
          by_cases h1 : y ∈ interU G z
          · rw [ite_eq_right (fun h2 => hyy ⟨h1, h2⟩), mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        rw [this]; split_ifs <;> positivity
    · rw [sum_tuples_ite, mul_one_div]
      have h := (win_aux (X := ((#(nbhd G y ∩ nbhd G y') : ℕ) : ℝ) ^ a) hcount hu hu₀0 hJ
        (pow_nonneg (Nat.cast_nonneg _) a) (pow_pos hnR a)).2
      refine h.trans (le_of_eq ?_)
      rw [E2, E3 (#(nbhd G y ∩ nbhd G y') : ℝ)]
      have hQ : 0 < ((d : ℝ) ^ 2 / n) ^ a := by positivity
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
  refine ⟨fun y => ?_, fun y y' hyy => ?_, fun y y' hne hyy => ?_⟩
  · refine (exp_tupleTest_le _ (fun z => if ∀ i, z i ∈ nbhd G y then 1 / u else 0)
      (fun z hz => ?_) (winW_le_one u) (fun z => by split_ifs <;> positivity)).trans ?_
    · obtain ⟨h1, -⟩ := winW_pos hz
      have hU0 : (0 : ℝ) < #(interU G z) := lt_of_lt_of_le hu0 h1
      simp only [sw]
      by_cases hy : y ∈ interU G z
      · rw [ite_eq_left hy, ite_eq_left ((mem_interU z y).1 hy)]
        exact one_div_le_one_div_of_le hu0 h1
      · rw [ite_eq_right hy]; split_ifs <;> positivity
    · rw [sum_tuples_ite, card_nbhd hG, mul_one_div]
      have h := (win_aux (X := (d : ℝ) ^ a) hcount hu hu₀0 hJ (pow_nonneg hdR.le a)
        (pow_pos hnR a)).1
      refine h.trans ?_
      rw [E1]
      have e : 8 * J * (d : ℝ) ^ a / (n * (d : ℝ) ^ a) = 8 * J / n := by field_simp
      rw [e, div_le_div_iff_of_pos_right hnR]
      nlinarith
  · refine (hpair y y').trans ?_
    rw [card_inter_of_adj hG hyy]
    have h1 : 16 * J * (((n : ℝ) * ℓ / (d : ℝ) ^ 2) ^ a) / n ^ 2 ≤ 16 * J * (b * (n / d)) / n ^ 2 := by
      gcongr
    refine h1.trans (le_of_eq_of_le ?_ (?_ : 16 * J * b / (n * d) ≤ 16 * J * (1 + b) / (n * d)))
    · field_simp
    · gcongr; linarith
  · refine (hpair y y').trans ?_
    rw [card_inter_of_not_adj hG hne hyy]
    have h1 : ((n : ℝ) * μ / (d : ℝ) ^ 2) ^ a ≤ 1 := pow_le_one₀ (by positivity) hnμ
    have : 16 * J * (((n : ℝ) * μ / (d : ℝ) ^ 2) ^ a) ≤ 16 * J * (1 + b) := by
      have : (0 : ℝ) ≤ 16 * J := by positivity
      nlinarith
    gcongr
/-! ### The input -/

/-- The number of windows. -/
noncomputable def jW (b : ℝ) : ℕ := ⌈8 * (2 + b)⌉₊

/-- The spread bound of the single intersection. -/
noncomputable def bW (b : ℝ) : ℝ := 16 * jW b * (1 + b)

theorem jW_pos {b : ℝ} (hb : 0 ≤ b) : (0 : ℝ) < jW b := by
  have : (8 : ℝ) * (2 + b) ≤ jW b := Nat.le_ceil _
  linarith

theorem bW_ge {b : ℝ} (hb : 0 ≤ b) : 1 ≤ bW b := by
  have : (8 : ℝ) * (2 + b) ≤ jW b := Nat.le_ceil _
  unfold bW; nlinarith

end WLUpper
