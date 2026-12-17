/-
# Counting in strongly regular graphs (Lemma 2.5(c), (d))

`eST S T` is `e(S, T)`, the number of ordered pairs `(s, t) ∈ S × T` with `st ∈ E(G)`.

* `sum_mul_card_inter`: `∑_z |N(z) ∩ S| |N(z) ∩ T| = ∑_{(s,t) ∈ S × T} |N(s) ∩ N(t)|`;
* `sum_sq_le` — Lemma 2.5(c): `∑_z |N(z) ∩ T|² ≤ d|T| + μ|T|² + λ e(T,T)`;
* `card_N1_ge_srg` — Lemma 2.5(c): `|N₁(Z)| ≥ d|Z| - μ|Z|² - λ e(Z,Z)`;
* `sum_eST_nbhd` : `∑_x e(N(x) ∩ T, N(x) ∩ T) = λ e(T,T)`;
* `eST_nbhd_le` — Lemma 2.5(d): `e(N(x), N(y)) = (A³)_{xy} ≤ d + λ max(λ, μ) + dμ` for `x ≠ y`.
-/
import SRGLogUpperBound.Sparse.Basic

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `e(S, T)`: ordered pairs `(s, t) ∈ S × T` with `st ∈ E(G)`. -/
def eST (S T : Finset V) : ℕ := #((S ×ˢ T).filter fun p => G.Adj p.1 p.2)

theorem sum_mul_card_inter (S T : Finset V) :
    ∑ z, #(nbhd G z ∩ S) * #(nbhd G z ∩ T) = ∑ p ∈ S ×ˢ T, #(nbhd G p.1 ∩ nbhd G p.2) := by
  have e1 : ∀ z, #(nbhd G z ∩ S) * #(nbhd G z ∩ T) =
      #((S ×ˢ T).filter fun p => G.Adj z p.1 ∧ G.Adj z p.2) := by
    intro z
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_product, mem_inter, mem_nbhd, mem_filter]
    tauto
  simp_rw [e1, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]
  congr 1
  ext z
  simp [G.adj_comm]

variable {n d ℓ μ : ℕ}

/-- The codegree of a pair: `d` on the diagonal, `λ` on edges, `μ` on non-edges. -/
theorem card_inter_le_pair (h : G.IsSRGWith n d ℓ μ) (a b : V) :
    #(nbhd G a ∩ nbhd G b) ≤ (if a = b then d else 0) + (if G.Adj a b then ℓ else 0) + μ := by
  by_cases hab : a = b
  · subst hab; simp [card_nbhd h]
  by_cases hadj : G.Adj a b
  · simp [hab, hadj, card_inter_of_adj h hadj]
  · simp [hab, hadj, card_inter_of_not_adj h hab hadj]

/-- **Lemma 2.5(c)**, upper bound: `∑_z |N(z) ∩ T|² ≤ d|T| + μ|T|² + λ e(T,T)`. -/
theorem sum_sq_le (h : G.IsSRGWith n d ℓ μ) (T : Finset V) :
    ∑ z, #(nbhd G z ∩ T) * #(nbhd G z ∩ T) ≤ d * #T + μ * (#T * #T) + ℓ * eST G T T := by
  classical
  rw [sum_mul_card_inter]
  refine (sum_le_sum fun p _ => card_inter_le_pair h p.1 p.2).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_product, smul_eq_mul]
  have h1 : ∑ p ∈ T ×ˢ T, (if p.1 = p.2 then d else 0) = d * #T := by
    rw [sum_product, sum_congr rfl fun a ha => by rw [sum_ite_eq, ite_eq_left ha], sum_const,
      smul_eq_mul, mul_comm]
  have h2 : ∑ p ∈ T ×ˢ T, (if G.Adj p.1 p.2 then ℓ else 0) = ℓ * eST G T T := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, eST]
  rw [h1, h2]
  ring_nf
  omega

/-- **Lemma 2.5(c)**, the bound on `N₁`: `d|Z| ≤ |N₁(Z)| + μ|Z|² + λ e(Z,Z)`. -/
theorem card_N1_ge_srg (h : G.IsSRGWith n d ℓ μ) (Z : Finset V) :
    d * #Z ≤ #(N1 G Z) + μ * (#Z * #Z) + ℓ * eST G Z Z := by
  classical
  -- from the proof of `card_N1_ge`: `d|Z| ≤ |N₁(Z)| + ∑_{x ≠ y ∈ Z} |N(x) ∩ N(y)|`
  have hbase : d * #Z ≤ #(N1 G Z) + ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) := by
    have h1 : ∑ z, #(nbhd G z ∩ Z) = d * #Z := by
      rw [sum_card_inter_comm (G := G) univ Z, sum_congr rfl fun x _ => by
        rw [inter_univ, card_nbhd h x], sum_const, smul_eq_mul, mul_comm]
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
    have h3 : ∑ z, #((nbhd G z ∩ Z).offDiag) =
        ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) := by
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
    have h5 : ∑ z, (if #(nbhd G z ∩ Z) = 1 then 1 else 0) = #(N1 G Z) := by
      rw [N1, card_filter]
    calc d * #Z = ∑ z, #(nbhd G z ∩ Z) := h1.symm
      _ ≤ ∑ z, ((if #(nbhd G z ∩ Z) = 1 then 1 else 0) + #((nbhd G z ∩ Z).offDiag)) :=
          sum_le_sum fun z _ => h2 z
      _ = _ := by rw [sum_add_distrib, h5, h3]
  have hoff : ∑ p ∈ Z.offDiag, #(nbhd G p.1 ∩ nbhd G p.2) ≤ μ * (#Z * #Z) + ℓ * eST G Z Z := by
    refine (sum_le_sum fun p hp => (card_inter_le_pair h p.1 p.2).trans
      (by rw [ite_eq_right (mem_offDiag.1 hp).2.2, zero_add])).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    have h1 : #Z.offDiag ≤ #Z * #Z := by rw [offDiag_card]; omega
    have h2 : ∑ p ∈ Z.offDiag, (if G.Adj p.1 p.2 then ℓ else 0) ≤ ℓ * eST G Z Z := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, eST]
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ fun p hp =>
        mem_product.2 ⟨(mem_offDiag.1 hp).1, (mem_offDiag.1 hp).2.1⟩))
    have := Nat.mul_le_mul_right μ h1
    nlinarith
  omega

/-- `∑_x e(N(x) ∩ T, N(x) ∩ T) = λ e(T,T)`. -/
theorem sum_eST_nbhd (h : G.IsSRGWith n d ℓ μ) (T : Finset V) :
    ∑ x, eST G (nbhd G x ∩ T) (nbhd G x ∩ T) = ℓ * eST G T T := by
  classical
  have e1 : ∀ x, eST G (nbhd G x ∩ T) (nbhd G x ∩ T) =
      #(((T ×ˢ T).filter fun p => G.Adj p.1 p.2).filter fun p => G.Adj x p.1 ∧ G.Adj x p.2) := by
    intro x
    unfold eST
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_inter, mem_nbhd]
    tauto
  simp_rw [e1, card_filter]
  rw [sum_comm, eST, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter]
  have : (univ.filter fun x => G.Adj x p.1 ∧ G.Adj x p.2) = nbhd G p.1 ∩ nbhd G p.2 := by
    ext x; simp [G.adj_comm]
  rw [this, card_inter_of_adj h (mem_filter.1 hp).2]

/-- **Lemma 2.5(d)**: `e(N(x), N(y)) = (A³)_{xy} ≤ d + λ max(λ, μ) + dμ` for `x ≠ y`. -/
theorem eST_nbhd_le (h : G.IsSRGWith n d ℓ μ) {x y : V} (hxy : x ≠ y) :
    eST G (nbhd G x) (nbhd G y) ≤ d + ℓ * max ℓ μ + d * μ := by
  classical
  have e1 : eST G (nbhd G x) (nbhd G y) = ∑ a ∈ nbhd G x, #(nbhd G a ∩ nbhd G y) := by
    unfold eST
    rw [card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    congr 1
    ext b
    simp [and_comm]
  rw [e1]
  have hterm : ∀ a ∈ nbhd G x, #(nbhd G a ∩ nbhd G y) ≤
      (if a = y then d else 0) + (if G.Adj a y then ℓ else 0) + μ := fun a _ =>
    card_inter_le_pair h a y
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_nbhd h, smul_eq_mul]
  have h1 : ∑ a ∈ nbhd G x, (if a = y then d else 0) ≤ d := by
    rw [sum_ite_eq']; split_ifs <;> omega
  have h2 : ∑ a ∈ nbhd G x, (if G.Adj a y then ℓ else 0) ≤ ℓ * max ℓ μ := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ((card_le_card fun a ha => ?_).trans (card_inter_le h hxy))
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    exact mem_inter.2 ⟨ha1, (mem_nbhd G).2 ha2.symm⟩
  omega

end WLUpper
