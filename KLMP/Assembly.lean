/-
# Proof of the Koolen–Lv–Markowsky–Park theorem

Let `G` be a primitive strongly regular graph with smallest eigenvalue `-m`, `m ≥ 2`, and
`λ > 3mμ`; write `θ` for the other nontrivial eigenvalue, so `k = μ + m (λ + m - μ)`.

1. `μ = 1` is impossible: then `λ ≤ 3m` (`lam_le_of_mu_eq_one`).
2. Let `μ ≥ 2`, `d = ⌈m / 2⌉`, `σ = m + d - 1` and `c = λ + 2 - (μ - 1)(σ - 1)`. Metsch's two
   conditions hold (`metsch_cond1`, `metsch_cond2`), so every edge lies in a clique with at least
   `c` vertices (Metsch's theorem, `Metsch.metschCliques`), and the maximal cliques with at least
   `c` vertices form a line system with at most `σ` lines per point (`isLineSystem_metschLines`,
   `IsLineSystem.tau_le` in `KLMP/Metsch.lean`).
3. By Lemmas 3.2 and 3.3 there are two Delsarte vertices, so `μ = m α` with `1 ≤ α ≤ m`
   (Lemma 3.5), and `k = m s`, `λ + 1 = s + (m - 1)(α - 1)`, `s ≥ (3m - 1) μ + 3`.
4. Let `δ` be least with `δ (δ - 1) ≥ m`. Then `2 ≤ δ ≤ m` and `δ (δ - 1) ≤ 3m - 2`, and the
   conditions of `IsLineSystem.all_delsarte` hold (`case1_arith`); so every vertex is a Delsarte
   vertex (Theorem 4.3), and the lines form a partial geometry `pg(s, m - 1, α)`.
5. If `α ≤ m - 2`, Neumaier's bound `s ≤ (m - α)² (2α - 1)` (`Neumaier.neumaierPG`) contradicts
   `s > 2 m² α` (`neumaier_arith`). Hence `μ = m (m - 1)` or `μ = m²`, and `net_or_steiner`
   applies.

Compared with the paper we assume `λ > 3mμ` (a stronger hypothesis than their
`λ > (8/3) m (μ - 1) - …`), choose `σ ≈ 3m / 2` instead of `⌈(4t + 1)/3⌉`, and `δ ≈ √m` instead
of `⌊√(5t)⌋`, which makes the arithmetic simpler; the case `m = 2` needs no separate treatment.

Both classical results used are proved in this project: Metsch's theorem in the library `Metsch`
and Neumaier's bound in the library `Neumaier`; so `klmp_main` has no hypotheses.
-/
import KLMP.Statement
import KLMP.Geometric
import KLMP.Thm43
import KLMP.MuOne
import Metsch.MainTheorem
import Neumaier.MainTheorem

open Finset

namespace KLMP

/-! ### Arithmetic -/

/-- Metsch's condition (1) for `σ = m + d - 1` with `m ≤ 2d ≤ m + 1`. -/
theorem metsch_cond1 {m d μ ℓ k : ℤ} (hm : 2 ≤ m) (hd1 : m ≤ 2 * d) (hd2 : 2 * d ≤ m + 1)
    (hμ : 2 ≤ μ) (hℓ : 3 * m * μ + 1 ≤ ℓ) (hk : k = μ + m * (ℓ + m - μ)) :
    (μ - 1) * ((m + d - 1) * (m + d - 1 + 1)) < 2 * ((m + d - 1 + 1) * (ℓ + 1) - k) := by
  subst hk
  have a1 : (2 * (m + d - 1)) * (2 * (m + d)) ≤ (3 * m - 1) * (3 * m + 1) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have a2 : (μ - 1) * ((2 * (m + d - 1)) * (2 * (m + d))) ≤
      (μ - 1) * ((3 * m - 1) * (3 * m + 1)) := mul_le_mul_of_nonneg_left a1 (by omega)
  have a3 : 2 * d * (3 * m * μ + 1) ≤ 2 * d * ℓ := mul_le_mul_of_nonneg_left hℓ (by omega)
  have a4 : m * (3 * m * μ) ≤ 2 * d * (3 * m * μ) :=
    mul_le_mul_of_nonneg_right hd1 (by positivity)
  have a5 : 2 * μ ≤ m * μ := mul_le_mul_of_nonneg_right hm (by omega)
  have a6 : 0 ≤ m * m := by positivity
  nlinarith

/-- Metsch's condition (2) for `σ = m + d - 1` with `2d ≤ m + 1`. -/
theorem metsch_cond2 {m d μ ℓ : ℤ} (hm : 2 ≤ m) (hd2 : 2 * d ≤ m + 1) (hμ : 1 ≤ μ)
    (hℓ : 3 * m * μ + 1 ≤ ℓ) : (μ - 1) * (2 * (m + d - 1) - 1) < ℓ + 1 := by
  have : (μ - 1) * (2 * (m + d - 1) - 1) ≤ (μ - 1) * (3 * m - 2) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  nlinarith

/-- The arithmetic of Case 1: for `p = δ + q`,
`p (p - 1) u ≤ (3m - 1)(q + 1) u < s (q + 1) ≤ 2 s (p + 1 - δ)`. -/
theorem case1_arith {m δ q s u : ℤ} (hm : 2 ≤ m) (hδm : δ ≤ m) (hq0 : 0 ≤ q)
    (hqm : q ≤ m) (hδδ : δ * (δ - 1) ≤ 3 * m - 2) (hu : 0 ≤ u) (hs : (3 * m - 1) * u < s) :
    (δ + q) * (δ + q) * u + 2 * s * δ < 2 * s * (δ + q + 1) + (δ + q) * u := by
  have h0 : q * (2 * δ + q) ≤ q * (3 * m) := mul_le_mul_of_nonneg_left (by omega) hq0
  have h1 : (δ + q) * (δ + q - 1) ≤ (3 * m - 1) * (q + 1) := by nlinarith
  have h2 : (δ + q) * (δ + q - 1) * u ≤ (3 * m - 1) * (q + 1) * u :=
    mul_le_mul_of_nonneg_right h1 hu
  have h3 : (3 * m - 1) * u * (q + 1) < s * (q + 1) := mul_lt_mul_of_pos_right hs (by omega)
  have h4 : 0 ≤ s * (q + 1) := by
    have : 0 ≤ (3 * m - 1) * u := mul_nonneg (by omega) hu
    exact mul_nonneg (by omega) (by omega)
  nlinarith

/-- The arithmetic of the last step: `(m - α)² (2α - 1) < s` if `2 m² α < s`. -/
theorem neumaier_arith {m α s : ℤ} (hα1 : 1 ≤ α) (hαm : α ≤ m) (hs : 2 * m * m * α < s) :
    (m - α) ^ 2 * (2 * α - 1) < s := by
  have h1 : (m - α) ^ 2 ≤ m * m := by nlinarith
  have h2 : (m - α) ^ 2 * (2 * α - 1) ≤ m * m * (2 * α - 1) :=
    mul_le_mul_of_nonneg_right h1 (by omega)
  have h3 : m * m * (2 * α - 1) ≤ m * m * (2 * α) :=
    mul_le_mul_of_nonneg_left (by omega) (mul_self_nonneg m)
  nlinarith

/-! ### The theorem -/

/-- **The Koolen–Lv–Markowsky–Park theorem**, from Metsch's theorem (`Metsch.metschCliques`) and
Neumaier's bound for partial geometries (`Neumaier.neumaierPG`). -/
theorem klmp_main : KLMP := by
  have hM := Metsch.metschCliques
  have hN := Neumaier.neumaierPG
  intro V _ _ G _ n k ℓ μ m h hG hμ hμk hm hs hlam
  obtain ⟨hθ, hθm, hk⟩ := params_of_srgEigS hμk.le hs
  set θ := srgEigR k ℓ μ with hθdef
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hlamZ : 3 * (m : ℤ) * μ + 1 ≤ ℓ := by exact_mod_cast hlam
  -- `k = μ + m (λ + m - μ)`
  have hkZ : (k : ℤ) = μ + m * (ℓ + m - μ) := by
    have e : θ = ℓ - μ + m := by linarith
    rw [e] at hk
    have : ((k : ℤ) : ℝ) = ((μ + m * (ℓ + m - μ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- **`μ = 1` is impossible**
  rcases Nat.lt_or_ge μ 2 with hμ1 | hμ2
  · have hμ1 : μ = 1 := by omega
    subst hμ1
    have := lam_le_of_mu_eq_one h hG hθ hm (by simpa using hθm) (by simpa using hk) hk0
    omega
  -- **Metsch's partial linear space**
  set d := (m + 1) / 2 with hd
  have hd1 : m ≤ 2 * d := by omega
  have hd2 : 2 * d ≤ m + 1 := by omega
  set σ := m + d - 1 with hσdef
  have hσ2 : 2 ≤ σ := by omega
  have hσZ : (σ : ℤ) = m + d - 1 := by omega
  have hM1 : ((μ : ℤ) - 1) * (σ * (σ + 1)) < 2 * (((σ : ℤ) + 1) * (ℓ + 1) - k) := by
    rw [hσZ]
    exact metsch_cond1 (by exact_mod_cast hm) (by exact_mod_cast hd1) (by exact_mod_cast hd2)
      (by exact_mod_cast hμ2) hlamZ hkZ
  have hM2 : ((μ : ℤ) - 1) * (2 * σ - 1) < ℓ + 1 := by
    rw [hσZ]
    exact metsch_cond2 (by exact_mod_cast hm) (by exact_mod_cast hd2) (by exact_mod_cast hμ) hlamZ
  have hμZ : ((μ - 1 : ℕ) : ℤ) = μ - 1 := by omega
  have hσ1Z : ((σ - 1 : ℕ) : ℤ) = σ - 1 := by omega
  have hσσ : ((μ : ℤ) - 1) * (σ - 1) ≤ ((μ : ℤ) - 1) * (2 * σ - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hcle : (μ - 1) * (σ - 1) ≤ ℓ + 2 := by
    have : (((μ - 1) * (σ - 1) : ℕ) : ℤ) ≤ ℓ + 2 := by push_cast [hμZ, hσ1Z]; linarith
    exact_mod_cast this
  set c := ℓ + 2 - (μ - 1) * (σ - 1) with hcdef
  have hcZ : (c : ℤ) = ℓ + 2 - ((μ : ℤ) - 1) * (σ - 1) := by
    rw [hcdef, Nat.cast_sub hcle]
    push_cast [hμZ, hσ1Z]
    ring
  have hc : σ * (μ - 1) + 2 ≤ c := by
    have : ((σ * (μ - 1) + 2 : ℕ) : ℤ) ≤ c := by push_cast [hμZ]; rw [hcZ]; linarith only [hM2]
    exact_mod_cast this
  have hc2 : ℓ + 2 + μ < 2 * c := by
    have : ((ℓ + 2 + μ : ℕ) : ℤ) < ((2 * c : ℕ) : ℤ) := by push_cast; rw [hcZ]; linarith only [hM2]
    exact_mod_cast this
  have h1nat : (μ - 1) * (σ * (σ + 1)) + 2 * k < 2 * ((σ + 1) * (ℓ + 1)) := by
    have : (((μ - 1) * (σ * (σ + 1)) + 2 * k : ℕ) : ℤ) < ((2 * ((σ + 1) * (ℓ + 1)) : ℕ) : ℤ) := by
      push_cast [hμZ]
      linarith
    exact_mod_cast this
  have hcl : ∀ x y, G.Adj x y → ∃ C : Finset V, G.IsClique (C : Set V) ∧ x ∈ C ∧ y ∈ C ∧
      c ≤ #C := by
    intro x y hxy
    obtain ⟨C, hC, hx, hy, hcC⟩ := hM V G n k ℓ μ σ h hG hμ hσ2 hM1 hM2 x y hxy
    refine ⟨C, hC, hx, hy, ?_⟩
    rw [← hcZ] at hcC
    exact_mod_cast hcC
  set Lns := metschLines G c with hLns
  have hL : IsLineSystem G Lns := isLineSystem_metschLines h hc2 hcl
  have hmax : ∀ C ∈ Lns, IsMaxClique G C := fun C hC => (mem_metschLines.1 hC).1
  have hcC : ∀ C ∈ Lns, c ≤ #C := fun C hC => (mem_metschLines.1 hC).2
  have hσ : ∀ x, tau Lns x ≤ σ := hL.tau_le hmax h hc hcC h1nat
  -- an edge, and `c ≤ n`
  obtain ⟨x₀⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, h.card]
    have := h.add_two_le_card hG
    omega
  have hnbr : ∀ x : V, ∃ y, G.Adj x y := fun x => by
    have : 0 < #(G.neighborFinset x) := by
      rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq x]
      exact hk0
    obtain ⟨y, hy⟩ := card_pos.1 this
    exact ⟨y, (G.mem_neighborFinset x y).1 hy⟩
  have hnc : c ≤ n := by
    obtain ⟨y, hxy⟩ := hnbr x₀
    obtain ⟨C, hC, -, -⟩ := hL.exists_mem hxy
    rw [← h.card]
    exact (hcC C hC).trans (card_le_univ C)
  -- **Lemmas 3.2 and 3.3**: two Delsarte vertices
  have h32 := hL.card_le_card_add_card_delsarte h hG hμ hθ hm0 hθm hk hk0
  have h33 := card_mul_le Lns h.card hcC hσ
  have hσc : σ + 2 ≤ c := by
    have : σ ≤ σ * (μ - 1) := Nat.le_mul_of_pos_right σ (by omega)
    omega
  have hv : 2 ≤ #(univ.filter fun x => tau Lns x = m) := by
    set v := #(univ.filter fun x => tau Lns x = m)
    have e1 : c * n ≤ c * #Lns + c * v := by rw [← mul_add]; exact Nat.mul_le_mul_left c h32
    have e2 : (σ + 2) * n ≤ c * n := Nat.mul_le_mul_right n hσc
    have e3 : 2 * c ≤ 2 * n := by omega
    have r1 : (σ + 2) * n = σ * n + 2 * n := by ring
    have r2 : #Lns * c = c * #Lns := by ring
    have r3 : n * σ = σ * n := by ring
    have e4 : c * 2 ≤ c * v := by omega
    exact Nat.le_of_mul_le_mul_left e4 (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hv
  have hxD : tau Lns x = m := (mem_filter.1 hx).2
  -- **Lemma 3.5**: `μ = m α`, `1 ≤ α ≤ m`
  obtain ⟨α, hα, hαm⟩ := hL.exists_alpha h hG hμ hθ hm hθm hk hxy hxD (mem_filter.1 hy).2
  have hα1 : 1 ≤ α := by
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · rw [h0, mul_zero] at hα; omega
    · exact h0
  -- `k = m s`
  obtain ⟨y', hxy'⟩ := hnbr x
  obtain ⟨C, hC, hxC, -⟩ := hL.exists_mem hxy'
  set s := #C - 1 with hsdef
  have hks : k = m * s := (hL.delsarte_nat h hG hμ hθ hm0 hθm hk hxD.le hC hxC).symm
  -- `λ + 1 = s + (m - 1)(α - 1)`
  have hsZ : (s : ℤ) = α + ℓ + m - m * α := by
    have e : (m : ℤ) * s = m * (α + ℓ + m - m * α) := by
      have hk' : (k : ℤ) = m * s := by exact_mod_cast hks
      have hα' : (μ : ℤ) = m * α := by exact_mod_cast hα
      rw [← hk', hkZ, hα']
      ring
    exact mul_left_cancel₀ (by exact_mod_cast hm0.ne') e
  have hm1Z : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  have hα1Z : ((α - 1 : ℕ) : ℤ) = α - 1 := by omega
  have hℓ : ℓ + 1 = s + (m - 1) * (α - 1) := by
    have : ((ℓ + 1 : ℕ) : ℤ) = ((s + (m - 1) * (α - 1) : ℕ) : ℤ) := by
      push_cast [hm1Z, hα1Z, hsZ]
      ring
    exact_mod_cast this
  have hαZ : (μ : ℤ) = m * α := by exact_mod_cast hα
  have hmα : (m : ℤ) + α ≥ 2 := by omega
  have hsμ : (3 * (m : ℤ) - 1) * μ + 3 ≤ s := by
    rw [hsZ]
    linarith only [hαZ, hlamZ, hmα]
  have hs1 : (m - 1) * (α - 1) < s := by
    have h3 : 0 ≤ (3 * (m : ℤ) - 2) * μ := mul_nonneg (by omega) (by omega)
    have : (((m - 1) * (α - 1) : ℕ) : ℤ) < s := by
      push_cast [hm1Z, hα1Z]
      linarith only [hsμ, hαZ, h3, hmα]
    exact_mod_cast this
  -- **the choice of `δ`**
  have hmw : m ≤ m * (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m this
  have hex : ∃ δ, m ≤ δ * (δ - 1) := ⟨m, hmw⟩
  classical
  set δ := Nat.find hex with hδdef
  have hδ : m ≤ δ * (δ - 1) := Nat.find_spec hex
  have hδm : δ ≤ m := Nat.find_min' hex hmw
  have hδ2 : 2 ≤ δ := by
    by_contra hlt
    push Not at hlt
    interval_cases hδv : δ <;> simp at hδ <;> omega
  have hδmin : ¬ m ≤ (δ - 1) * (δ - 1 - 1) := Nat.find_min hex (by omega : δ - 1 < δ)
  have hδδ : (δ : ℤ) * (δ - 1) ≤ 3 * m - 2 := by
    have h1 : ((δ - 1 : ℕ) : ℤ) * ((δ - 1 - 1 : ℕ) : ℤ) < m := by exact_mod_cast not_le.1 hδmin
    have e1 : ((δ - 1 : ℕ) : ℤ) = δ - 1 := by omega
    have e2 : ((δ - 1 - 1 : ℕ) : ℤ) = δ - 2 := by omega
    rw [e1, e2] at h1
    have : (δ : ℤ) ≤ m := by exact_mod_cast hδm
    have e3 : (δ : ℤ) * (δ - 1) = (δ - 1) * (δ - 2) + 2 * δ - 2 := by ring
    linarith only [h1, this, e3]
  have hcase1 : ∀ p, δ ≤ p → p + m + 1 ≤ σ + δ →
      p * p * (μ - 1) + 2 * s * δ < 2 * s * (p + 1) + p * (μ - 1) := by
    intro p hp1 hp2
    obtain ⟨q, rfl⟩ : ∃ q, p = δ + q := ⟨p - δ, by omega⟩
    have := case1_arith (m := m) (δ := δ) (q := q) (s := s) (u := ((μ - 1 : ℕ) : ℤ))
      (by exact_mod_cast hm) (by exact_mod_cast hδm) (by positivity)
      (by omega) hδδ (by positivity) (by rw [hμZ]; linarith only [hsμ])
    exact_mod_cast this
  -- **Theorem 4.3**: every vertex is a Delsarte vertex
  have hall := hL.all_delsarte hmax h hG hμ hθ hm hθm hk hk0 hc hcC hσ hks hα hα1 hℓ hs1 hδ2 hδm
    hδ hcase1
  -- **Neumaier's bound** excludes `α ≤ m - 2`
  by_cases hαt : α + 2 ≤ m
  · exfalso
    have hN' := hN V Lns s (m - 1) α
      (hL.toPartialGeometry h hG hμ hθ hm0 hθm hk hall hks (by omega) hα) ⟨x₀⟩ hα1 (by omega)
    have hlt := neumaier_arith (m := m) (α := α) (s := s) (by exact_mod_cast hα1)
      (by exact_mod_cast hαm) (by
        have h4 : 0 ≤ (m : ℤ) * α * (m - 1) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        rw [hαZ] at hsμ
        linarith only [hsμ, h4])
    have e : (((m - 1 - α + 1) ^ 2 * (2 * α - 1) : ℕ) : ℤ) = ((m : ℤ) - α) ^ 2 * (2 * α - 1) := by
      push_cast [show m - 1 - α + 1 = m - α by omega, Nat.cast_sub (by omega : α ≤ m),
        Nat.cast_sub (by omega : 1 ≤ 2 * α)]
      ring
    have : (s : ℤ) ≤ (((m - 1 - α + 1) ^ 2 * (2 * α - 1) : ℕ) : ℤ) := by exact_mod_cast hN'
    rw [e] at this
    linarith
  -- **the geometric case**
  have hμm : μ = m * (m - 1) ∨ μ = m * m := by
    rcases (by omega : α = m - 1 ∨ α = m) with h' | h'
    · exact Or.inl (h' ▸ hα)
    · exact Or.inr (h' ▸ hα)
  exact net_or_steiner hL h hG hμ hθ hm hθm hk hk0 hall hμm

end KLMP
