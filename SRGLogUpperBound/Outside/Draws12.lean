/-
# Draws from a common neighbourhood (proof of Lemma 12.4, last part)

For a set `Λ` and `H` independent uniform draws `z ∈ Λ^H` we bound the number of draw sequences in
an event `E` by `(∑_{y ∈ Λ} φ(y))^H / c` whenever `∏_j φ(z_j) ≥ c` on `E` (`card_filter_pi_le`).
With suitable `φ` this gives
* fewer than `k` draws outside a set `Q` with `|Λ ∩ Q| = α|Λ|`, `α ≤ 4/5`: at most
  `α (17/16)^H 16^{k-1} (4/5)^{H-k} |Λ|^H` sequences (`bad_draws`);
* a vertex adjacent to at most a `2q`-proportion of `Λ \ Q` that is adjacent to all draws, with at
  least `k` draws outside `Q`: at most `(2q)^k |Λ|^H` sequences (`member_draws`).
-/
import SRGLogUpperBound.Outside.Exc12
import SRGLogUpperBound.Outside.LargeCl12
import SRGLogUpperBound.Outside.Inter12

open Finset Fintype

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-- The number of draws outside `Q`. -/
def nOut {H : ℕ} (Q : Finset V) (z : Fin H → V) : ℕ := #(univ.filter fun j => z j ∉ Q)

/-- **Generating-function bound** for events on draw sequences. -/
theorem card_filter_pi_le {H : ℕ} (Λ : Finset V) (φ : V → ℝ) (hφ : ∀ y, 0 ≤ φ y) {c : ℝ}
    (E : (Fin H → V) → Prop) [DecidablePred E]
    (hE : ∀ z ∈ piFinset (fun _ : Fin H => Λ), E z → c ≤ ∏ j, φ (z j)) :
    (#((piFinset fun _ : Fin H => Λ).filter E) : ℝ) * c ≤ (∑ y ∈ Λ, φ y) ^ H := by
  rw [sum_pow']
  calc (#((piFinset fun _ : Fin H => Λ).filter E) : ℝ) * c =
        ∑ z ∈ (piFinset fun _ : Fin H => Λ).filter E, c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ (piFinset fun _ : Fin H => Λ).filter E, ∏ j, φ (z j) :=
        sum_le_sum fun z hz => hE z (mem_filter.1 hz).1 (mem_filter.1 hz).2
    _ ≤ ∑ z ∈ piFinset (fun _ : Fin H => Λ), ∏ j, φ (z j) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
          prod_nonneg fun j _ => hφ _

theorem prod_ite_out {H : ℕ} (Q : Finset V) (z : Fin H → V) (s : ℝ) :
    ∏ j, (if z j ∈ Q then (1 : ℝ) else s) = s ^ nOut Q z := by
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  rfl

theorem sum_ite_mem_le (Λ Q : Finset V) {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    ∑ y ∈ Λ, (if y ∈ Q then a else b) = a * #(Λ ∩ Q) + b * #(Λ \ Q) := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter]
  rw [show Λ.filter (fun y => y ∉ Q) = Λ \ Q by ext; simp]
  ring

/-- **Few draws outside a clique.** -/
theorem bad_draws {H k : ℕ} (Λ Q : Finset V) (hk : 1 ≤ k) (hkH : k ≤ H)
    (hα0 : 0 < #(Λ ∩ Q)) (hα : 5 * (#(Λ ∩ Q) : ℝ) ≤ 4 * #Λ) :
    (#((piFinset fun _ : Fin H => Λ).filter fun z => nOut Q z < k) : ℝ) ≤
      #(Λ ∩ Q) / #Λ * ((17 / 16) ^ H * 16 ^ (k - 1) * (4 / 5) ^ (H - k)) * (#Λ : ℝ) ^ H := by
  have hΛ0 : (0 : ℝ) < #Λ := by
    have : #(Λ ∩ Q) ≤ #Λ := card_le_card inter_subset_left
    exact_mod_cast lt_of_lt_of_le hα0 this
  set α : ℝ := #(Λ ∩ Q) / #Λ with hαdef
  have hα0' : 0 < α := by rw [hαdef]; exact div_pos (by exact_mod_cast hα0) hΛ0
  have hα45 : α ≤ 4 / 5 := by rw [hαdef, div_le_iff₀ hΛ0]; linarith
  set s : ℝ := α / 16 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hcard := card_filter_pi_le (H := H) Λ (fun y => if y ∈ Q then (1 : ℝ) else s)
    (fun y => by split_ifs <;> linarith) (c := s ^ (k - 1)) (fun z => nOut Q z < k)
    (fun z _ hz => by
      rw [prod_ite_out]
      exact pow_le_pow_of_le_one hs0.le hs1 (by omega))
  have hsum : ∑ y ∈ Λ, (if y ∈ Q then (1 : ℝ) else s) ≤ #Λ * (17 / 16 * α) := by
    rw [sum_ite_mem_le Λ Q zero_le_one hs0.le]
    have h1 : (#(Λ \ Q) : ℝ) ≤ #Λ := by exact_mod_cast card_le_card sdiff_subset
    have h2 : (#(Λ ∩ Q) : ℝ) = α * #Λ := by rw [hαdef]; field_simp
    have h3 : s * #(Λ \ Q) ≤ s * #Λ := mul_le_mul_of_nonneg_left h1 hs0.le
    rw [h2, hs] at *
    nlinarith
  have hsum0 : 0 ≤ ∑ y ∈ Λ, (if y ∈ Q then (1 : ℝ) else s) :=
    sum_nonneg fun y _ => by split_ifs <;> linarith
  have h1 := hcard.trans (pow_le_pow_left₀ hsum0 hsum H)
  -- `#bad · (α/16)^{k-1} ≤ |Λ|^H (17/16)^H α^H`
  have e1 : ((#Λ : ℝ) * (17 / 16 * α)) ^ H =
      (#Λ : ℝ) ^ H * (17 / 16) ^ H * α ^ (k - 1) * (α * α ^ (H - k)) := by
    have hpow : α ^ H = α ^ (k - 1) * (α * α ^ (H - k)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [mul_pow, mul_pow, hpow]
    ring
  have e2 : s ^ (k - 1) = α ^ (k - 1) / 16 ^ (k - 1) := by rw [hs, div_pow]
  rw [e1, e2] at h1
  have hαk : 0 < α ^ (k - 1) := pow_pos hα0' _
  have h2 : (#((piFinset fun _ : Fin H => Λ).filter fun z => nOut Q z < k) : ℝ) ≤
      (#Λ : ℝ) ^ H * (17 / 16) ^ H * 16 ^ (k - 1) * (α * α ^ (H - k)) := by
    have e3 : (#((piFinset fun _ : Fin H => Λ).filter fun z => nOut Q z < k) : ℝ) *
        (α ^ (k - 1) / 16 ^ (k - 1)) = (#((piFinset fun _ : Fin H => Λ).filter
          fun z => nOut Q z < k) : ℝ) / 16 ^ (k - 1) * α ^ (k - 1) := by ring
    rw [e3] at h1
    have e4 : (#Λ : ℝ) ^ H * (17 / 16) ^ H * α ^ (k - 1) * (α * α ^ (H - k)) =
        (#Λ : ℝ) ^ H * (17 / 16) ^ H * (α * α ^ (H - k)) * α ^ (k - 1) := by ring
    rw [e4] at h1
    have h3 := le_of_mul_le_mul_right h1 hαk
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  refine h2.trans ?_
  have h4 : α ^ (H - k) ≤ (4 / 5) ^ (H - k) := pow_le_pow_left₀ hα0'.le hα45 _
  have h5 : 0 ≤ (#Λ : ℝ) ^ H * (17 / 16) ^ H * 16 ^ (k - 1) * α := by positivity
  calc (#Λ : ℝ) ^ H * (17 / 16) ^ H * 16 ^ (k - 1) * (α * α ^ (H - k))
      = (#Λ : ℝ) ^ H * (17 / 16) ^ H * 16 ^ (k - 1) * α * α ^ (H - k) := by ring
    _ ≤ (#Λ : ℝ) ^ H * (17 / 16) ^ H * 16 ^ (k - 1) * α * (4 / 5) ^ (H - k) :=
        mul_le_mul_of_nonneg_left h4 h5
    _ = α * ((17 / 16) ^ H * 16 ^ (k - 1) * (4 / 5) ^ (H - k)) * (#Λ : ℝ) ^ H := by ring

/-- **A non-exceptional clique member adjacent to all draws.** -/
theorem member_draws {H k : ℕ} (Λ Q : Finset V) (x : V) {q : ℝ} (hq : 0 < q) (hq1 : 2 * q ≤ 1)
    (hx : (#(nbhd G x ∩ (Λ \ Q)) : ℝ) ≤ 2 * q * #(Λ \ Q)) :
    (#((piFinset fun _ : Fin H => Λ).filter fun z =>
      (∀ j, G.Adj (z j) x) ∧ k ≤ nOut Q z) : ℝ) ≤ (2 * q) ^ k * (#Λ : ℝ) ^ H := by
  set r : ℝ := 1 / (2 * q) with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by positivity)]; linarith
  have hcard := card_filter_pi_le (H := H) Λ
    (fun y => if y ∈ nbhd G x then (if y ∈ Q then (1 : ℝ) else r) else 0)
    (fun y => by split_ifs <;> linarith) (c := r ^ k)
    (fun z => (∀ j, G.Adj (z j) x) ∧ k ≤ nOut Q z)
    (fun z _ hz => by
      have e : ∏ j, (if z j ∈ nbhd G x then (if z j ∈ Q then (1 : ℝ) else r) else 0) =
          ∏ j, (if z j ∈ Q then (1 : ℝ) else r) :=
        prod_congr rfl fun j _ => if_pos ((mem_nbhd G).2 (G.adj_symm (hz.1 j)))
      rw [e, prod_ite_out]
      exact pow_le_pow_right₀ hr1 hz.2)
  have hsum : ∑ y ∈ Λ, (if y ∈ nbhd G x then (if y ∈ Q then (1 : ℝ) else r) else 0) ≤ #Λ := by
    have e : ∀ y, (if y ∈ nbhd G x then (if y ∈ Q then (1 : ℝ) else r) else 0) =
        (if y ∈ Q then (if y ∈ nbhd G x then 1 else 0) else (if y ∈ nbhd G x then r else 0)) :=
      fun y => by split_ifs <;> rfl
    rw [sum_congr rfl fun y _ => e y, sum_ite]
    rw [show Λ.filter (fun y => y ∈ Q) = Λ ∩ Q from filter_mem_eq_inter,
      show Λ.filter (fun y => y ∉ Q) = Λ \ Q by ext; simp]
    have h1 : ∑ y ∈ Λ ∩ Q, (if y ∈ nbhd G x then (1 : ℝ) else 0) ≤ #(Λ ∩ Q) := by
      rw [← nsmul_one, ← sum_const]
      exact sum_le_sum fun y _ => by split_ifs <;> norm_num
    have h2 : ∑ y ∈ Λ \ Q, (if y ∈ nbhd G x then r else 0) = r * #(nbhd G x ∩ (Λ \ Q)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter, inter_comm]
    have h3 : r * #(nbhd G x ∩ (Λ \ Q)) ≤ #(Λ \ Q) := by
      rw [hr, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have h4 : (#(Λ ∩ Q) : ℝ) + #(Λ \ Q) = #Λ := by
      rw [add_comm]; exact_mod_cast card_sdiff_add_card_inter Λ Q
    linarith
  have hsum0 : 0 ≤ ∑ y ∈ Λ, (if y ∈ nbhd G x then (if y ∈ Q then (1 : ℝ) else r) else 0) :=
    sum_nonneg fun y _ => by split_ifs <;> linarith
  have h1 := hcard.trans (pow_le_pow_left₀ hsum0 hsum H)
  have hrk : r ^ k * (2 * q) ^ k = 1 := by
    rw [← mul_pow, hr, one_div_mul_cancel (by positivity), one_pow]
  have h2 : (#((piFinset fun _ : Fin H => Λ).filter fun z =>
      (∀ j, G.Adj (z j) x) ∧ k ≤ nOut Q z) : ℝ) * (r ^ k * (2 * q) ^ k) ≤
        (2 * q) ^ k * (#Λ : ℝ) ^ H := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 * q) ^ k)
    linarith
  rwa [hrk, mul_one] at h2

/-- **A vertex with few neighbours in `Λ` adjacent to all draws.** -/
theorem few_draws {H : ℕ} (Λ : Finset V) (x : V) :
    (#((piFinset fun _ : Fin H => Λ).filter fun z => ∀ j, G.Adj (z j) x) : ℝ) ≤
      (#(nbhd G x ∩ Λ) : ℝ) ^ H := by
  have hcard := card_filter_pi_le (H := H) Λ (fun y => if y ∈ nbhd G x then (1 : ℝ) else 0)
    (fun y => by split_ifs <;> norm_num) (c := 1) (fun z => ∀ j, G.Adj (z j) x)
    (fun z _ hz => by
      rw [Finset.prod_eq_one fun j _ => if_pos ((mem_nbhd G).2 (G.adj_symm (hz j)))])
  rw [mul_one] at hcard
  refine hcard.trans (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]

end WLUpper
