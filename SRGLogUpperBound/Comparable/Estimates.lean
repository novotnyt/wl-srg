/-
# Comparable codegrees: the setting and the estimates of Section 5

`CmpSetting G n d ℓ μ` bundles the assumptions of Section 5 after the dense case has been treated
separately: `G` is a primitive SRG with `d ≤ (n-1)/2`, `λ ≤ 8μ` and `d < 2⁻²⁰ n`. We put
`b = ⌊n/(512 d)⌋` (`CmpSetting.b`) and derive

* any two distinct vertices have at most `8μ` common neighbours, and `32 b · 8μ ≤ d`
  (the paper: at most `d/(32b)` common neighbours);
* `n ≤ 1024 d b`, `2¹¹ ≤ b` and `32 b ≤ d`;
* equation (5.1): `d |Z| ≤ 2 |N₁(Z)|` for `|Z| ≤ 2b` (`card_N1_ge'`).
-/
import SRGLogUpperBound.Separation

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `|N₁(Z)| ≥ d|Z| - c|Z|(|Z| - 1)` if all codegrees are at most `c`: subtract from the `d|Z|`
incidences between `Z` and `V` all ordered pairs of incidences at a common vertex. -/
theorem card_N1_ge {d c : ℕ} (hreg : ∀ v, #(nbhd G v) = d)
    (hc : ∀ x y, x ≠ y → #(nbhd G x ∩ nbhd G y) ≤ c) (Z : Finset V) :
    d * #Z ≤ #(N1 G Z) + c * (#Z * (#Z - 1)) := by
  classical
  -- `∑_z |N(z) ∩ Z| = d |Z|`
  have h1 : ∑ z, #(nbhd G z ∩ Z) = d * #Z := by
    rw [sum_card_inter_comm (G := G) univ Z, sum_congr rfl fun x _ => by
      rw [inter_univ, hreg x], sum_const, smul_eq_mul, mul_comm]
  -- `a ≤ [a = 1] + a (a - 1)`
  have h2 : ∀ z, #(nbhd G z ∩ Z) ≤ (if #(nbhd G z ∩ Z) = 1 then 1 else 0) +
      #((nbhd G z ∩ Z).offDiag) := by
    intro z
    rw [offDiag_card]
    split_ifs with h
    · omega
    · rcases Nat.lt_or_ge (#(nbhd G z ∩ Z)) 2 with h' | h'
      · interval_cases (#(nbhd G z ∩ Z)) <;> simp_all
      · have : 2 * #(nbhd G z ∩ Z) ≤ #(nbhd G z ∩ Z) * #(nbhd G z ∩ Z) :=
          Nat.mul_le_mul_right _ h'
        omega
  -- `∑_z |offDiag(N(z) ∩ Z)| = ∑_{x ≠ y ∈ Z} |N(x) ∩ N(y)|`
  have h3 : ∑ z, #((nbhd G z ∩ Z).offDiag) = ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) := by
    have e : ∀ z, (nbhd G z ∩ Z).offDiag =
        Z.offDiag.filter fun p => G.Adj z p.1 ∧ G.Adj z p.2 := by
      intro z
      ext p
      simp only [mem_offDiag, mem_inter, mem_nbhd, mem_filter]
      tauto
    simp_rw [e, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← card_filter]
    congr 1
    ext z
    simp [G.adj_comm]
  have h4 : ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) ≤ c * (#Z * (#Z - 1)) := by
    refine (sum_le_card_nsmul _ _ c fun p hp => hc _ _ (mem_offDiag.1 hp).2.2).trans ?_
    rw [smul_eq_mul, offDiag_card, mul_comm, Nat.mul_sub_one]
  have h5 : ∑ z, (if #(nbhd G z ∩ Z) = 1 then 1 else 0) = #(N1 G Z) := by
    rw [N1, card_filter]
  calc d * #Z = ∑ z, #(nbhd G z ∩ Z) := h1.symm
    _ ≤ ∑ z, ((if #(nbhd G z ∩ Z) = 1 then 1 else 0) + #((nbhd G z ∩ Z).offDiag)) :=
        sum_le_sum fun z _ => h2 z
    _ = #(N1 G Z) + ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) := by
        rw [sum_add_distrib, h5, h3]
    _ ≤ _ := Nat.add_le_add_left h4 _

/-- The setting of Section 5 for `d < 2⁻²⁰ n`. -/
structure CmpSetting (G : SimpleGraph V) [DecidableRel G.Adj] (n d ℓ μ : ℕ) : Prop where
  srg : G.IsSRGWith n d ℓ μ
  ne_top : G ≠ ⊤
  mu_pos : 0 < μ
  mu_lt : μ < d
  half : 2 * d + 1 ≤ n
  lam_le : ℓ ≤ 8 * μ
  small : 2 ^ 20 * d < n

namespace CmpSetting

variable {n d ℓ μ : ℕ} (H : CmpSetting G n d ℓ μ)
include H

/-- `b = ⌊n / (512 d)⌋`. -/
@[nolint unusedArguments]
def b (_H : CmpSetting G n d ℓ μ) : ℕ := n / (512 * d)

omit [DecidableEq V] in
theorem d_pos : 0 < d := by have := H.mu_pos; have := H.mu_lt; omega

omit [DecidableEq V] in
theorem card_eq : Fintype.card V = n := H.srg.card

theorem codeg_le {x y : V} (hne : x ≠ y) : #(nbhd G x ∩ nbhd G y) ≤ 8 * μ :=
  (card_inter_le H.srg hne).trans (max_le H.lam_le (by omega))

omit [DecidableEq V] in
/-- `n μ ≤ 2 d²`. -/
theorem n_mu_le : n * μ ≤ 2 * (d * d) := by
  have hp := param_identity G H.srg (by have := H.half; omega)
  have hsm := H.small
  have h1 : (n - d - 1) * μ ≤ d * d := by
    rw [← hp]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : n ≤ 2 * (n - d - 1) := by have := H.d_pos; omega
  calc n * μ ≤ 2 * (n - d - 1) * μ := Nat.mul_le_mul_right _ h2
    _ = 2 * ((n - d - 1) * μ) := by ring
    _ ≤ 2 * (d * d) := Nat.mul_le_mul_left _ h1

omit [DecidableEq V] in
theorem b_mul_le : 512 * d * H.b ≤ n := Nat.mul_div_le n (512 * d)

omit [DecidableEq V] in
theorem lt_b_succ : n < 512 * d * (H.b + 1) := by
  have := Nat.lt_mul_div_succ n (show 0 < 512 * d by have := H.d_pos; omega)
  rw [b]; linarith

omit [DecidableEq V] in
theorem b_ge : 2 ^ 11 ≤ H.b := by
  rw [b, Nat.le_div_iff_mul_le (by have := H.d_pos; omega)]
  have := H.small
  nlinarith

omit [DecidableEq V] in
/-- `32 b · 8μ ≤ d`: codegrees are at most `d/(32b)`. -/
theorem codeg_b : 32 * H.b * (8 * μ) ≤ d := by
  have h1 := H.n_mu_le
  have h2 := H.b_mul_le
  have hd := H.d_pos
  have h3 : 512 * d * H.b * μ ≤ 2 * (d * d) := (Nat.mul_le_mul_right μ h2).trans h1
  have h4 : d * (256 * H.b * μ) ≤ d * d := by nlinarith
  have := Nat.le_of_mul_le_mul_left h4 hd
  nlinarith

omit [DecidableEq V] in
/-- `n ≤ 1024 d b`, i.e. `db ≥ n/1024`. -/
theorem n_le_db : n ≤ 1024 * (d * H.b) := by
  have h1 := H.lt_b_succ
  have h2 := H.b_ge
  nlinarith

/-- `32 b ≤ d`, from `n ≤ 1 + d + d²`. -/
theorem b_le : 32 * H.b ≤ d := by
  have h1 := card_le_diam H.srg H.mu_pos (by have := H.half; omega)
  have h2 := H.b_mul_le
  have hd := H.d_pos
  have h3 : d * (512 * H.b) ≤ d * (3 * d) := by nlinarith
  have := Nat.le_of_mul_le_mul_left h3 hd
  omega

omit [DecidableEq V] in
theorem mu_le_d : 8 * μ ≤ d := by
  have h1 := H.codeg_b
  have h2 := H.b_ge
  nlinarith

/-- **Equation (5.1).** For `|Z| ≤ 2b`, `d |Z| ≤ 2 |N₁(Z)|`. -/
theorem card_N1_ge' {Z : Finset V} (hZ : #Z ≤ 2 * H.b) : d * #Z ≤ 2 * #(N1 G Z) := by
  have h1 := card_N1_ge (G := G) (card_nbhd H.srg) (fun x y hne => H.codeg_le hne) Z
  have h2 : 16 * (8 * μ) * (#Z - 1) ≤ d := by
    have := H.codeg_b
    have : #Z - 1 ≤ 2 * H.b := by omega
    nlinarith
  have h3 : 16 * (8 * μ * (#Z * (#Z - 1))) ≤ d * #Z := by
    calc 16 * (8 * μ * (#Z * (#Z - 1))) = (16 * (8 * μ) * (#Z - 1)) * #Z := by ring
      _ ≤ d * #Z := Nat.mul_le_mul_right _ h2
  omega

end CmpSetting

end WLUpper
