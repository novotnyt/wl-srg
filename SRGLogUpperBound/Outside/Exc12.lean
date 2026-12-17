/-
# Exceptional vertices (proof of Lemma 12.4, third part)

* If `S` has at most `L` vertices and spans at most `tL²` ordered edges, with `100t ≤ q²` and
  `9m ≤ q²L`, then at most `m` vertices have `qL/2` or more neighbours in `S` (`exc_Z`): this is
  the Cauchy–Schwarz inequality for the positive semidefinite form of `A + mI`.
* For a clique `Q` and a set `T` outside `Q` whose members have at most `μ ≤ q|Q|` neighbours in
  `Q`, at most `d/(q²|T|)` members of `Q` are adjacent to more than a `2q`-proportion of `T`
  (`exc_clique`). With `M` the adjacency matrix between `Q` and its complement,
  `MMᵀ = (d - λ - 1)I + (λ + 2 - |Q|)J`, so the non-constant part of `M 1_T/|T|` has squared norm
  at most `(d - λ - 1)/|T|`.
-/
import SRGLogUpperBound.Outside.Dense12

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- The indicator of a set. -/
noncomputable def ind (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

theorem Aop_ind (S : Finset V) (x : V) : Aop G (ind S) x = #(nbhd G x ∩ S) := by
  unfold Aop ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]

theorem Bf_ind (m : ℝ) (Z S : Finset V) :
    Bf G m (ind Z) (ind S) = ∑ x ∈ Z, ((#(nbhd G x ∩ S) : ℝ) + m * ind S x) := by
  unfold Bf
  simp only [Aop_ind]
  exact sum_ind_mul Z _

/-- **Few vertices with many neighbours in a sparse set.** -/
theorem exc_Z {m : ℕ} (H : SparseRange G n d ℓ μ m) (hμn : (μ : ℝ) * n ≤ (d : ℝ) ^ 2)
    {S Z : Finset V} {L t q : ℝ} (hL : 0 < L) (hq : 0 < q) (hS : (#S : ℝ) ≤ L)
    (he : (eST G S S : ℝ) ≤ t * L ^ 2) (htq : 100 * t ≤ q ^ 2) (hqL : 9 * m ≤ q ^ 2 * L)
    (hZ : ∀ x ∈ Z, q * L / 2 ≤ #(nbhd G x ∩ S)) : (#Z : ℝ) ≤ m := by
  obtain ⟨hm, -⟩ := H.basic
  have hcs := form_cs H hμn (ind Z) (ind S)
  have hind0 : ∀ (X : Finset V) x, 0 ≤ ind X x := fun X x => by unfold ind; split_ifs <;> norm_num
  have hind1 : ∀ (X : Finset V) x, ind X x ≤ 1 := fun X x => by unfold ind; split_ifs <;> norm_num
  have hfg : (#Z : ℝ) * (q * L / 2) ≤ Bf G m (ind Z) (ind S) := by
    rw [Bf_ind]
    calc (#Z : ℝ) * (q * L / 2) = ∑ x ∈ Z, q * L / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun x hx => by
          have := hZ x hx
          have : 0 ≤ (m : ℝ) * ind S x := mul_nonneg (by positivity) (hind0 S x)
          linarith
  have hff : Bf G m (ind Z) (ind Z) ≤ (#Z : ℝ) ^ 2 + m * #Z := by
    rw [Bf_ind]
    calc ∑ x ∈ Z, ((#(nbhd G x ∩ Z) : ℝ) + m * ind Z x) ≤ ∑ x ∈ Z, ((#Z : ℝ) + m) :=
          sum_le_sum fun x _ => by
            have h1 : (#(nbhd G x ∩ Z) : ℝ) ≤ #Z := by exact_mod_cast card_le_card inter_subset_right
            have h2 : (m : ℝ) * ind Z x ≤ m * 1 := mul_le_mul_of_nonneg_left (hind1 Z x) (by positivity)
            linarith
      _ = (#Z : ℝ) ^ 2 + m * #Z := by rw [sum_const, nsmul_eq_mul]; ring
  have hgg : Bf G m (ind S) (ind S) ≤ t * L ^ 2 + m * L := by
    rw [Bf_ind]
    have e : ∑ x ∈ S, ((#(nbhd G x ∩ S) : ℝ) + m * ind S x) = eST G S S + m * #S := by
      rw [sum_add_distrib, ← eST_self_eq_sum, ← mul_sum]
      congr 2
      rw [sum_congr rfl fun x hx => (show ind S x = 1 by unfold ind; exact if_pos hx), sum_const,
        nsmul_eq_mul, mul_one]
    rw [e]
    have : (m : ℝ) * #S ≤ m * L := mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  by_contra hc
  push Not at hc
  have hZ0 : (0 : ℝ) < #Z := lt_trans (by positivity) hc
  have hfg0 : 0 ≤ (#Z : ℝ) * (q * L / 2) := by positivity
  have hgg0 : 0 ≤ Bf G m (ind S) (ind S) := form_nonneg H hμn _
  have h1 : ((#Z : ℝ) * (q * L / 2)) ^ 2 ≤ ((#Z : ℝ) ^ 2 + m * #Z) * (t * L ^ 2 + m * L) := by
    calc ((#Z : ℝ) * (q * L / 2)) ^ 2 ≤ Bf G m (ind Z) (ind S) ^ 2 := pow_le_pow_left₀ hfg0 hfg 2
      _ ≤ Bf G m (ind Z) (ind Z) * Bf G m (ind S) (ind S) := hcs
      _ ≤ ((#Z : ℝ) ^ 2 + m * #Z) * (t * L ^ 2 + m * L) := by
          refine mul_le_mul hff hgg hgg0 (by positivity)
  have h2 : ((#Z : ℝ) ^ 2 + m * #Z) < 2 * (#Z : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < t * L ^ 2 + m * L := by
    have : 0 < (m : ℝ) * L := by positivity
    have : 0 ≤ t * L ^ 2 := by
      have := eST G S S
      have h0 : (0 : ℝ) ≤ eST G S S := Nat.cast_nonneg _
      linarith
    linarith
  have h3 : ((#Z : ℝ) * (q * L / 2)) ^ 2 < 2 * (#Z : ℝ) ^ 2 * (t * L ^ 2 + m * L) :=
    lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 hpos)
  have e : ((#Z : ℝ) * (q * L / 2)) ^ 2 = (#Z : ℝ) ^ 2 * (q ^ 2 * L ^ 2 / 4) := by ring
  rw [e] at h3
  have h3' : (#Z : ℝ) ^ 2 * (q ^ 2 * L ^ 2 / 4) < (#Z : ℝ) ^ 2 * (2 * (t * L ^ 2 + m * L)) := by
    have e2 : 2 * (#Z : ℝ) ^ 2 * (t * L ^ 2 + m * L) = (#Z : ℝ) ^ 2 * (2 * (t * L ^ 2 + m * L)) := by
      ring
    linarith
  have h4 : q ^ 2 * L ^ 2 / 4 < 2 * (t * L ^ 2 + m * L) :=
    lt_of_mul_lt_mul_left h3' (sq_nonneg _)
  have h5 : 100 * t * L ^ 2 ≤ q ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right htq (sq_nonneg L)
  have h6 : 9 * m * L ≤ q ^ 2 * L * L := mul_le_mul_of_nonneg_right hqL hL.le
  nlinarith

/-- Double counting of edges between two sets. -/
theorem sum_card_nbhd_inter_comm (A B : Finset V) :
    ∑ x ∈ A, (#(nbhd G x ∩ B) : ℝ) = ∑ y ∈ B, (#(nbhd G y ∩ A) : ℝ) := by
  simp only [card_nbhd_inter_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos (G.adj_symm hxy)]
  · rw [if_neg hxy, if_neg fun h => hxy (G.adj_symm h)]

/-- The common neighbours of two members of a clique outside it. -/
theorem card_common_out (h : G.IsSRGWith n d ℓ μ) {Q : Finset V} (hQ : IsCl G Q) {x x' : V}
    (hx : x ∈ Q) (hx' : x' ∈ Q) :
    (#((nbhd G x ∩ nbhd G x') \ Q) : ℝ) =
      (d - ℓ - 1) * (if x = x' then 1 else 0) + (ℓ + 2 - #Q) := by
  have hsd := card_sdiff_add_card_inter (nbhd G x ∩ nbhd G x') Q
  by_cases e : x = x'
  · subst e
    rw [inter_self] at hsd ⊢
    have hi : nbhd G x ∩ Q = Q.erase x := by
      ext z
      simp only [mem_inter, mem_nbhd, mem_erase]
      constructor
      · rintro ⟨ha, hz⟩; exact ⟨fun e => G.irrefl (e ▸ ha), hz⟩
      · rintro ⟨hne, hz⟩; exact ⟨hQ x hx z hz (Ne.symm hne), hz⟩
    rw [hi, card_erase_of_mem hx, card_nbhd h] at hsd
    have h1 : 1 ≤ #Q := card_pos.2 ⟨x, hx⟩
    have : (#(nbhd G x \ Q) : ℝ) + (#Q - 1 : ℕ) = d := by exact_mod_cast hsd
    rw [Nat.cast_sub h1, Nat.cast_one] at this
    rw [if_pos rfl]; linarith
  · have hi : nbhd G x ∩ nbhd G x' ∩ Q = (Q.erase x).erase x' := by
      ext z
      simp only [mem_inter, mem_nbhd, mem_erase]
      constructor
      · rintro ⟨⟨ha, ha'⟩, hz⟩
        exact ⟨fun e => G.irrefl (e ▸ ha'), fun e => G.irrefl (e ▸ ha), hz⟩
      · rintro ⟨hne', hne, hz⟩
        exact ⟨⟨hQ x hx z hz (Ne.symm hne), hQ x' hx' z hz (Ne.symm hne')⟩, hz⟩
    have hx'e : x' ∈ Q.erase x := mem_erase.2 ⟨Ne.symm e, hx'⟩
    rw [hi, card_erase_of_mem hx'e, card_erase_of_mem hx,
      card_inter_of_adj h (hQ x hx x' hx' e)] at hsd
    have h2 : 2 ≤ #Q := by
      have := card_erase_of_mem hx
      have : 0 < #(Q.erase x) := card_pos.2 ⟨x', hx'e⟩
      omega
    have : (#((nbhd G x ∩ nbhd G x') \ Q) : ℝ) + ((#Q - 1 - 1 : ℕ) : ℝ) = ℓ := by
      exact_mod_cast hsd
    rw [show #Q - 1 - 1 = #Q - 2 by omega, Nat.cast_sub h2, Nat.cast_ofNat] at this
    rw [if_neg e]; linarith

/-- `∑_{y ∉ Q} (∑_{x ∈ Q} h_x A_{xy})² = (d - λ - 1) ∑ h² + (λ + 2 - |Q|)(∑ h)²`. -/
theorem sum_out_sq (h : G.IsSRGWith n d ℓ μ) {Q : Finset V} (hQ : IsCl G Q) (f : V → ℝ) :
    ∑ y ∈ Qᶜ, (∑ x ∈ Q, f x * (if G.Adj x y then 1 else 0)) ^ 2 =
      (d - ℓ - 1) * ∑ x ∈ Q, f x ^ 2 + (ℓ + 2 - #Q) * (∑ x ∈ Q, f x) ^ 2 := by
  have e1 : ∀ y, (∑ x ∈ Q, f x * (if G.Adj x y then (1 : ℝ) else 0)) ^ 2 =
      ∑ x ∈ Q, ∑ x' ∈ Q, f x * f x' *
        (if G.Adj x y ∧ G.Adj x' y then 1 else 0) := by
    intro y
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    split_ifs <;> simp_all
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ x ∈ Q, ∑ y ∈ Qᶜ, ∑ x' ∈ Q, f x * f x' * (if G.Adj x y ∧ G.Adj x' y then (1 : ℝ) else 0)
      = ∑ x' ∈ Q, f x * f x' * ((d - ℓ - 1) * (if x = x' then 1 else 0) + (ℓ + 2 - #Q)) := by
    intro x hx
    rw [sum_comm]
    refine sum_congr rfl fun x' hx' => ?_
    have hfl : Qᶜ.filter (fun y => G.Adj x y ∧ G.Adj x' y) = (nbhd G x ∩ nbhd G x') \ Q := by
      ext y
      simp only [mem_filter, mem_compl, mem_sdiff, mem_inter, mem_nbhd]
      tauto
    rw [← mul_sum, ← card_common_out h hQ hx hx', sum_boole, hfl]
  rw [sum_congr rfl e2]
  have e3 : ∀ x ∈ Q, ∑ x' ∈ Q, f x * f x' * ((d - ℓ - 1) * (if x = x' then 1 else 0) + (ℓ + 2 - #Q))
      = (d - ℓ - 1) * f x ^ 2 + (ℓ + 2 - #Q) * (f x * ∑ x' ∈ Q, f x') := by
    intro x hx
    have : ∀ x' ∈ Q, f x * f x' * (((d : ℝ) - ℓ - 1) * (if x = x' then 1 else 0) + (ℓ + 2 - #Q))
        = (d - ℓ - 1) * (if x = x' then f x * f x' else 0) + (ℓ + 2 - #Q) * (f x * f x') :=
      fun x' _ => by split_ifs <;> ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq Q x, if_pos hx,
      ← mul_sum]
    ring
  rw [sum_congr rfl e3, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  ring

/-- **Exceptional members of a clique.** -/
theorem exc_clique (h : G.IsSRGWith n d ℓ μ) {Q T : Finset V} (hQ : IsCl G Q)
    (hTQ : Disjoint T Q) (hT : 0 < #T) {q : ℝ} (hq : 0 < q) (hmean : (μ : ℝ) ≤ q * #Q)
    (hout : ∀ y ∈ T, #(nbhd G y ∩ Q) ≤ μ) :
    (#(Q.filter fun x => 2 * q * #T < #(nbhd G x ∩ T)) : ℝ) * q ^ 2 ≤ d / #T := by
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · subst hQe; simp only [filter_empty, card_empty, Nat.cast_zero, zero_mul]; positivity
  set τ : ℝ := (#T : ℝ) with hτ
  set κ : ℝ := (#Q : ℝ) with hκ
  have hτ0 : 0 < τ := by rw [hτ]; exact_mod_cast hT
  have hκ0 : 0 < κ := by rw [hκ]; exact_mod_cast card_pos.2 hQne
  set f : V → ℝ := fun x => (#(nbhd G x ∩ T) : ℝ) / τ with hf
  set fb : ℝ := (∑ x ∈ Q, f x) / κ with hfb
  -- the mean is at most `q`
  have hfb_le : fb ≤ q := by
    have h1 : ∑ x ∈ Q, (#(nbhd G x ∩ T) : ℝ) ≤ τ * μ := by
      rw [sum_card_nbhd_inter_comm, hτ, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun y hy => by exact_mod_cast hout y hy
    have h2 : ∑ x ∈ Q, f x = (∑ x ∈ Q, (#(nbhd G x ∩ T) : ℝ)) / τ := by rw [hf, sum_div]
    rw [hfb, h2, div_div, div_le_iff₀ (by positivity)]
    calc ∑ x ∈ Q, (#(nbhd G x ∩ T) : ℝ) ≤ τ * μ := h1
      _ ≤ τ * (q * κ) := mul_le_mul_of_nonneg_left hmean hτ0.le
      _ = q * (τ * κ) := by ring
  set g : V → ℝ := fun x => f x - fb with hg
  have hsg : ∑ x ∈ Q, g x = 0 := by
    rw [hg, sum_sub_distrib, sum_const, nsmul_eq_mul, hfb]
    field_simp
    ring
  -- `∑ g² = (1/τ) ∑_{y ∈ T} Γ_y`
  set Γ : V → ℝ := fun y => ∑ x ∈ Q, g x * (if G.Adj x y then 1 else 0) with hΓ
  have hgg : ∑ x ∈ Q, g x ^ 2 = (∑ y ∈ T, Γ y) / τ := by
    have h1 : ∑ x ∈ Q, g x ^ 2 = ∑ x ∈ Q, g x * f x := by
      have : ∑ x ∈ Q, g x * f x = ∑ x ∈ Q, g x ^ 2 + fb * ∑ x ∈ Q, g x := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hg]; ring
      rw [this, hsg, mul_zero, add_zero]
    rw [h1, hΓ, sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    show g x * ((#(nbhd G x ∩ T) : ℝ) / τ) = _
    rw [card_nbhd_inter_eq_sum, mul_div_assoc]
  have hCS : (∑ y ∈ T, Γ y) ^ 2 ≤ τ * ∑ y ∈ T, Γ y ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := T) (f := Γ)
    rwa [← hτ] at this
  have hsub : ∑ y ∈ T, Γ y ^ 2 ≤ ∑ y ∈ Qᶜ, Γ y ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun y hy => mem_compl.2 fun hyQ =>
      disjoint_left.1 hTQ hy hyQ) fun y _ _ => sq_nonneg _
  have hout2 : ∑ y ∈ Qᶜ, Γ y ^ 2 ≤ d * ∑ x ∈ Q, g x ^ 2 := by
    rw [hΓ, sum_out_sq h hQ g, hsg]
    have h0 : 0 ≤ ∑ x ∈ Q, g x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
    have : ((d : ℝ) - ℓ - 1) * ∑ x ∈ Q, g x ^ 2 ≤ d * ∑ x ∈ Q, g x ^ 2 := by
      have : (d : ℝ) - ℓ - 1 ≤ d := by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _; linarith
      exact mul_le_mul_of_nonneg_right this h0
    simpa using this
  set Sg := ∑ x ∈ Q, g x ^ 2 with hSg
  have hSg0 : 0 ≤ Sg := sum_nonneg fun x _ => sq_nonneg _
  have hSg_le : Sg ≤ d / τ := by
    rcases hSg0.lt_or_eq with hpos | hzero
    · have h1 : Sg ^ 2 * τ ^ 2 ≤ τ * (d * Sg) := by
        have e : Sg ^ 2 * τ ^ 2 = (∑ y ∈ T, Γ y) ^ 2 := by
          rw [hgg]; field_simp
        rw [e]
        exact hCS.trans (mul_le_mul_of_nonneg_left (hsub.trans hout2) hτ0.le)
      rw [le_div_iff₀ hτ0]
      have e2 : τ * (d * Sg) = (d : ℝ) * (Sg * τ) := by ring
      have e3 : Sg ^ 2 * τ ^ 2 = Sg * τ * (Sg * τ) := by ring
      rw [e2, e3] at h1
      exact le_of_mul_le_mul_right h1 (by positivity)
    · rw [← hzero]; exact div_nonneg (Nat.cast_nonneg _) hτ0.le
  -- the exceptional members
  set Ex := Q.filter fun x => 2 * q * #T < (#(nbhd G x ∩ T) : ℝ) with hExd
  have hEx : (#Ex : ℝ) * q ^ 2 ≤ Sg := by
    calc (#Ex : ℝ) * q ^ 2 = ∑ x ∈ Ex, q ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ex, g x ^ 2 := sum_le_sum fun x hx => by
          have h1 : 2 * q * τ < (#(nbhd G x ∩ T) : ℝ) := (mem_filter.1 hx).2
          have h2 : 2 * q < f x := by rw [hf, lt_div_iff₀ hτ0]; linarith
          have h3 : q < g x := by rw [hg]; linarith
          exact pow_le_pow_left₀ hq.le h3.le 2
      _ ≤ Sg := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => sq_nonneg _
  exact hEx.trans hSg_le

end WLUpper
