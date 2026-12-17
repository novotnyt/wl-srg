/-
# Neumaier's bound for partial geometries

**Theorem** (Neumaier 1979, Theorem 4.5, in the dual form of Koolen–Lv–Markowsky–Park,
Theorem 2.3). A partial geometry `pg(s, t, α)` with at least one point and `1 ≤ α ≤ t - 1` has
`s ≤ (t - α + 1)² (2α - 1)`.

*Proof.* Let `H` be the point graph of the dual geometry `pg(t, s, α)` (the lines, adjacent when
they meet). It is strongly regular with parameters `k = t (s + 1)`, `λ = t - 1 + s (α - 1)`,
`μ = (s + 1) α` (`pg_isSRGWith`), and its complement `Hᶜ` has nontrivial eigenvalues `s` and
`-m` with `m = t - α + 1 ≥ 2`, and `μ(Hᶜ) α = s m (m - 1)`. With `μ̄ = μ(Hᶜ)`:

* if `m ≤ α`, Theorem 3.1 (`mu_le`) gives `μ̄ ≤ m³ (2m - 3)`, so
  `s (m - 1) ≤ α m² (2m - 3) ≤ (2α - 1)(m - 1) m²`;
* if `m ≥ α + 1`, the Krein condition (`krein`) gives `m (s + 2m - m²) ≤ α (s + m²)`, i.e.
  `s (m - α) ≤ m² (m + α - 2) ≤ m² (2α - 1)(m - α)`.
-/
import Neumaier.MuBound
import Neumaier.PartialGeometry

open Finset

namespace Neumaier

/-- If `r, m ≥ 0` with `r - m = λ - μ` and `k - μ = r m`, then the eigenvalues are `r` and `-m`. -/
theorem srgEig_of {k ℓ μ : ℕ} {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (h1 : r - m = ℓ - μ)
    (h2 : (k : ℝ) - μ = r * m) : srgEigS k ℓ μ = -m ∧ srgEigR k ℓ μ = r := by
  have hd : srgDisc k ℓ μ = (r + m) ^ 2 := by
    simp only [srgDisc]
    rw [← h1, h2]
    ring
  have hsq : Real.sqrt (srgDisc k ℓ μ) = r + m := by
    rw [hd, Real.sqrt_sq (by linarith)]
  constructor
  · simp only [srgEigS]
    rw [hsq, ← h1]
    ring
  · simp only [srgEigR]
    rw [hsq, ← h1]
    ring

/-- The arithmetic of Theorem 4.5. -/
theorem pg_arith {s a mm Mb : ℝ} (hs : 0 < s) (ha : 1 ≤ a) (hmm : 2 ≤ mm)
    (hint : mm ≤ a ∨ a + 1 ≤ mm)
    (hMb : Mb * a = s * mm * (mm - 1)) (hMu : Mb ≤ mm ^ 3 * (2 * mm - 3))
    (hK : Mb * (s + 2 * mm - mm ^ 2) ≤ s * (mm - 1) * (s + mm ^ 2)) :
    s ≤ mm ^ 2 * (2 * a - 1) := by
  have hpos : 0 < mm * (mm - 1) := mul_pos (by linarith) (by linarith)
  rcases hint with h | h
  · -- `m ≤ α`: Theorem 3.1
    have h1 : Mb * a ≤ mm ^ 3 * (2 * mm - 3) * a := mul_le_mul_of_nonneg_right hMu (by linarith)
    have h2 : mm ^ 3 * (a * (2 * mm - 3)) ≤ mm ^ 3 * ((2 * a - 1) * (mm - 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : s * (mm * (mm - 1)) ≤ mm ^ 2 * (2 * a - 1) * (mm * (mm - 1)) := by
      have e1 : s * (mm * (mm - 1)) = Mb * a := by rw [hMb]; ring
      have e2 : mm ^ 3 * (2 * mm - 3) * a = mm ^ 3 * (a * (2 * mm - 3)) := by ring
      have e3 : mm ^ 3 * ((2 * a - 1) * (mm - 1)) = mm ^ 2 * (2 * a - 1) * (mm * (mm - 1)) := by
        ring
      linarith
    exact le_of_mul_le_mul_right h3 hpos
  · -- `m ≥ α + 1`: the Krein condition
    have h1 : Mb * a * (s + 2 * mm - mm ^ 2) ≤ s * (mm - 1) * (s + mm ^ 2) * a := by
      have := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ a)
      linarith
    have hpos' : 0 < s * (mm - 1) := mul_pos hs (by linarith)
    have h2 : mm * (s + 2 * mm - mm ^ 2) * (s * (mm - 1)) ≤ a * (s + mm ^ 2) * (s * (mm - 1)) := by
      rw [hMb] at h1
      linarith
    have h3 := le_of_mul_le_mul_right h2 hpos'
    have h4 : s * (mm - a) ≤ mm ^ 2 * (2 * a - 1) * (mm - a) := by
      have e : mm ^ 2 * (2 * a - 1) * (mm - a) - mm ^ 2 * (mm + a - 2) =
          mm ^ 2 * (2 * ((a - 1) * (mm - a - 1))) := by ring
      have : 0 ≤ mm ^ 2 * (2 * ((a - 1) * (mm - a - 1))) := by
        have : 0 ≤ (a - 1) * (mm - a - 1) := mul_nonneg (by linarith) (by linarith)
        positivity
      nlinarith
    exact le_of_mul_le_mul_right h4 (by linarith)

variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] {s t α : ℕ}

/-- **Neumaier's bound for partial geometries** (Neumaier 1979, Theorem 4.5, dual form). -/
theorem pg_bound (pg : PartialGeometry P L s t α) (hne : Nonempty P) (hα : 1 ≤ α)
    (hαt : α + 1 ≤ t) : s ≤ (t - α + 1) ^ 2 * (2 * α - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  obtain ⟨x₀⟩ := hne
  -- two lines through `x₀`, a second point `q` on the first, and a line through `q` missing the
  -- second
  obtain ⟨l₁, hl₁, l₂, hl₂, hl₁₂⟩ :=
    Finset.one_lt_card.1 (by rw [PartialGeometry.card_linesThrough]; omega : 1 < (pg.linesThrough x₀).card)
  obtain ⟨q, hq, hqx⟩ := Finset.exists_mem_ne (by rw [pg.card_pts]; omega : 1 < (pg.pts l₁).card) x₀
  have hql₂ : q ∉ pg.pts l₂ := fun h =>
    hl₁₂ (pg.unique (Ne.symm hqx) (PartialGeometry.mem_linesThrough.1 hl₁) hq (PartialGeometry.mem_linesThrough.1 hl₂) h)
  have hlt : (univ.filter fun l' => q ∈ pg.pts l' ∧ (pg.pts l₂ ∩ pg.pts l').Nonempty).card <
      (pg.linesThrough q).card := by
    rw [pg.alpha hql₂, PartialGeometry.card_linesThrough]
    omega
  obtain ⟨l₃, hl₃, hl₃n⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  set H := (pgDual pg).graph
  have hadj : H.Adj l₁ l₂ :=
    (pgDual_graph_adj pg).2 ⟨hl₁₂, x₀, PartialGeometry.mem_linesThrough.1 hl₁, PartialGeometry.mem_linesThrough.1 hl₂⟩
  have hHtop : H ≠ ⊤ := by
    intro htop
    have h23 : l₂ ≠ l₃ := by
      rintro rfl
      exact hql₂ (PartialGeometry.mem_linesThrough.1 hl₃)
    have : H.Adj l₂ l₃ := by rw [htop]; exact h23
    obtain ⟨-, x, hx2, hx3⟩ := (pgDual_graph_adj pg).1 this
    exact hl₃n (mem_filter.2 ⟨mem_univ _, PartialGeometry.mem_linesThrough.1 hl₃, x, mem_inter.2 ⟨hx2, hx3⟩⟩)
  have hHctop : Hᶜ ≠ ⊤ := by
    intro htop
    have : Hᶜ.Adj l₁ l₂ := by rw [htop]; exact hl₁₂
    exact ((SimpleGraph.compl_adj H l₁ l₂).1 this).2 hadj
  -- the parameters of `H`
  obtain ⟨n', k', lam', mu', hH, hk', hlam', hmu'⟩ : ∃ n' k' lam' mu',
      H.IsSRGWith n' k' lam' mu' ∧ k' = t * (s + 1) ∧ lam' = t - 1 + s * (α - 1) ∧
        mu' = (s + 1) * α :=
    ⟨_, _, _, _, pg_isSRGWith (pgDual pg), rfl, rfl, rfl⟩
  have hmu0 : 0 < mu' := by rw [hmu']; positivity
  have hk2 := hH.add_two_le_card hHtop
  have hl2 := hH.lam_add_two_le hHtop hmu0
  have hmk := hH.mu_le hHtop
  have hcomp := two_mul_add_two_le hH hHtop
  have hU : 2 * k' - lam' ≤ n' := by
    rw [← hH.card_neighborFinset_union_of_adj hadj, ← hH.card]
    exact Finset.card_le_univ _
  have hpe := hH.param_eq_real hHtop hmu0
  -- the complement
  have hHc := hH.compl
  generalize hKb : n' - k' - 1 = Kb at hHc
  generalize hLb : n' - (2 * k' - mu') - 2 = Lb at hHc
  generalize hMb : n' - (2 * k' - lam') = Mb at hHc
  have hKbR : (Kb : ℝ) = n' - k' - 1 := by
    have : Kb + k' + 1 = n' := by omega
    rw [← this]; push_cast; ring
  have hLbR : (Lb : ℝ) = n' - 2 * k' + mu' - 2 := by
    have : Lb + 2 * k' + 2 = n' + mu' := by omega
    have : (Lb : ℝ) + 2 * k' + 2 = n' + mu' := by exact_mod_cast this
    linarith
  have hMbR : (Mb : ℝ) = n' - 2 * k' + lam' := by
    have : Mb + 2 * k' = n' + lam' := by omega
    have : (Mb : ℝ) + 2 * k' = n' + lam' := by exact_mod_cast this
    linarith
  have hk'R : (k' : ℝ) = t * (s + 1) := by rw [hk']; push_cast; ring
  have hlam'R : (lam' : ℝ) = t - 1 + s * (α - 1) := by
    rw [hlam']
    push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub hα]
    ring
  have hmu'R : (mu' : ℝ) = (s + 1) * α := by rw [hmu']; push_cast; ring
  set mm := t - α + 1 with hmm
  have hmmR : (mm : ℝ) = t - α + 1 := by
    rw [hmm]
    push_cast [Nat.cast_sub (by omega : α ≤ t)]
    ring
  have hmm2 : 2 ≤ mm := by omega
  have hmm2R : (2 : ℝ) ≤ mm := by exact_mod_cast hmm2
  -- the eigenvalues of the complement: `s` and `-m`
  obtain ⟨hsS, hsR⟩ := srgEig_of (k := Kb) (ℓ := Lb) (μ := Mb) (r := s) (m := mm)
    (by positivity) (by positivity) (by rw [hLbR, hMbR, hlam'R, hmu'R, hmmR]; ring)
    (by rw [hKbR, hMbR, hlam'R, hk'R, hmmR]; ring)
  -- `μ(Hᶜ) α = s m (m - 1)`, so `0 < μ(Hᶜ) < k(Hᶜ)`
  have hMbα : (Mb : ℝ) * α = s * mm * (mm - 1) := by
    have e : (Mb : ℝ) * mu' = ((k' : ℝ) - lam' - 1) * (k' - mu') := by
      rw [hMbR]
      linear_combination -hpe
    rw [hmu'R, hk'R, hlam'R] at e
    rw [hmmR]
    have hs1 : (0 : ℝ) < s + 1 := by positivity
    have e2 : (Mb : ℝ) * α * (s + 1) = s * (t - α + 1) * (t - α + 1 - 1) * (s + 1) := by
      linear_combination e
    exact mul_right_cancel₀ hs1.ne' e2
  have hMbpos : 0 < Mb := by
    have : (0 : ℝ) < Mb * α := by
      rw [hMbα]
      have : (0 : ℝ) < mm - 1 := by linarith
      positivity
    have : (0 : ℝ) < Mb := pos_of_mul_pos_left this (by positivity)
    exact_mod_cast this
  have hMbK : Mb < Kb := by
    have : (Mb : ℝ) < Kb := by
      rw [hMbR, hKbR, hlam'R, hk'R]
      have : (s : ℝ) * α < s * (t + 1) := by
        have : (α : ℝ) < t + 1 := by exact_mod_cast (by omega : α < t + 1)
        exact mul_lt_mul_of_pos_left this (by positivity)
      nlinarith
    exact_mod_cast this
  -- Theorem 3.1 and the Krein condition for `Hᶜ`
  have hMu := mu_le hHc hHctop hMbpos hMbK hmm2 hsS
  have hK := krein hHc hHctop hMbpos hMbK (by linarith : (1 : ℝ) < mm) hsS
  rw [hsR] at hK
  have hMuR : (Mb : ℝ) ≤ (mm : ℝ) ^ 3 * (2 * mm - 3) := by
    have e : ((mm ^ 3 * (2 * mm - 3) : ℕ) : ℝ) = (mm : ℝ) ^ 3 * (2 * mm - 3) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 3 ≤ 2 * mm)]
      push_cast
      ring
    rw [← e]
    exact_mod_cast hMu
  have hint : (mm : ℝ) ≤ α ∨ (α : ℝ) + 1 ≤ mm := by
    rcases le_or_gt mm α with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have key := pg_arith (s := s) (a := α) (mm := mm) (Mb := Mb) (by exact_mod_cast hs)
    (by exact_mod_cast hα) hmm2R hint hMbα hMuR hK
  have e : ((mm ^ 2 * (2 * α - 1) : ℕ) : ℝ) = (mm : ℝ) ^ 2 * (2 * α - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * α)]
    push_cast
    ring
  have : (s : ℝ) ≤ ((mm ^ 2 * (2 * α - 1) : ℕ) : ℝ) := by rw [e]; exact key
  exact_mod_cast this

end Neumaier
