/-
# The set `V` for the small and large samples (Section 10.5, second construction): one step

From a fixed set `S₀` (the neighbourhood of the current set, or `V(G)`), intersect with three
factors (`keepChain`) and then adjust the size with copies of a fourth factor (`adjust`,
Lemma 10.7). The factors are given by `Ds l`, `us l` (`l < 4`); the target scale is
`t = f s₀ ∏_{l<4} τ_l`.
-/
import SRGLogUpperBound.Sparse.Adjust
import SRGLogUpperBound.Sparse.OneStepChain

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

theorem FactorOK.mono_c {D : FDist (St V)} {u : ℝ} {Ω : Finset V} {c c' P Q : ℝ} {b : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (_hc' : 0 ≤ c') (hcc : c' ≤ c) :
    FactorOK G n d D u Ω c' P Q b :=
  { hF with lo := fun x hx => le_trans (mul_le_mul_of_nonneg_right hcc (by
      have := hF.u_pos
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      positivity)) (hF.lo x hx) }

/-- The constant of the edge bound after the adjustment. -/
noncomputable def kAdj (c P Q f a₀ : ℝ) : ℝ :=
  (⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀)⌉₊ : ℝ) ^ 2 *
      (8 / keepC (cseq c 3 / 2)) ^ 2 * P ^ 2 +
    36 * ⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀)⌉₊ * (Q / keepC (cseq c 3 / 2))

section Step

variable [Nonempty V]

set_option maxHeartbeats 4000000 in
/-- **One step of the small/large construction** from `S₀` (`a₀s₀ ≤ |S₀| ≤ 4s₀`) to a good set
at scale `t = f s₀ ∏_{l<4} τ_l`. -/
theorem adjVStep (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (Ds : ℕ → FDist (St V)) (us : ℕ → ℝ) {Ω B : Finset V} {c P Q : ℝ} {b : ℕ}
    (hF : ∀ l, FactorOK G n d (Ds l) (us l) Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hP0 : 0 < P) (hQk : cseq c 3 ≤ Q)
    (S₀ A₀ : Finset V) {s₀ a₀ ν₀ η₀ f t τlo X Y X' Y' : ℝ} (ha₀ : 0 < a₀) (hs₀ : 0 < s₀)
    (hη₀ : 0 < η₀) (hS₀lo : a₀ * s₀ ≤ #S₀) (hS₀hi : (#S₀ : ℝ) ≤ 4 * s₀)
    (hS₀Ω : c * #S₀ ≤ #(S₀ ∩ Ω)) (hS₀B : (#(S₀ ∩ B) : ℝ) ≤ η₀ * #S₀) (hS₀ν : nu G S₀ ≤ ν₀)
    (hA₀ : Vis G A₀ S₀) (hτlo0 : 0 < τlo) (hτlo : ∀ l, τlo ≤ d * us l / n)
    (hτ1 : ∀ l, d * us l / n ≤ 1)
    (ht : t = f * s₀ * ∏ l ∈ range 4, (d * us l / n)) (hf : 324 ≤ f)
    (hX : 0 < X) (hXdef : X ≤ (d : ℝ) / n * ((cseq c 3 * τlo) ^ 2 * (a₀ * s₀)))
    (hY0 : 0 ≤ Y) (hYdef : R * ((Q / cseq c 3) ^ 2 * ν₀) ≤ Y)
    (hover : P ^ 2 * (1 / X + 2 * Y) ≤ (cseq c 3 ^ 2 / 12) ^ 2)
    (hv4 : 4 * f * (d * us 3 / n) ≤ cseq c 3 ^ 4 * a₀)
    (hX' : 0 < X') (hX'def : 2 * X' ≤ (d : ℝ) / n * (cseq c 3 ^ 3 * τlo ^ 3 * (a₀ * s₀)))
    (hY'0 : 0 ≤ Y') (hY'def : 4 * (R * ((Q / cseq c 3) ^ 3 * ν₀)) ≤ Y')
    (hover' : P ^ 2 * (1 / X' + 2 * Y') ≤ ((cseq c 3 / 2) ^ 2 / 12) ^ 2)
    (hB : 2 * P * (2 * ((2 * P / cseq c 3 ^ 2) ^ 3 * η₀)) / keepC (cseq c 3 / 2) ^ 2 ≤ 1 / 2)
    (he : kAdj c P Q f a₀ * (Q / cseq c 3) ^ 3 * ν₀ * t ≤ 9 * m) :
    ∃ W A : Finset V, GoodV G m B t W ∧ Vis G A W ∧
      #A ≤ #A₀ + 3 * b + ⌈4 * f / (keepC (cseq c 3 / 2) * cseq c 3 ^ 3 * a₀)⌉₊ * b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  have hm1 := (hP.facts hn hd).1
  set k := cseq c 3 with hk
  have hk0 : 0 < k := cseq_pos hc 3
  have hk1 : k ≤ 1 := (cseq_le hc hc1 3).trans hc1
  have hkc : k ≤ c := cseq_le hc hc1 3
  have hQ : 0 ≤ Q := hk0.le.trans hQk
  have hQk1 : 1 ≤ Q / k := by rw [le_div_iff₀ hk0]; linarith
  set τ : ℕ → ℝ := fun l => d * us l / n with hτdef
  have hτ0 : ∀ l, 0 < τ l := fun l => lt_of_lt_of_le hτlo0 (hτlo l)
  have hkτ1 : k * τlo ≤ 1 := by
    have := hτlo 0; have := hτ1 0
    nlinarith
  have hν₀ : 0 ≤ ν₀ := le_trans (nu_nonneg _) hS₀ν
  have hS₀R : (0 : ℝ) < #S₀ := lt_of_lt_of_le (by positivity) hS₀lo
  have hS₀pos : 0 < #S₀ := by exact_mod_cast hS₀R
  -- the three intersections
  obtain ⟨S, A, hSS, hvis, hA, hlo, hhi, hnu, hBS, hΩS⟩ := keepChain h hP hn hd Ds us hF hc hc1
    hP0 hQ hη₀ hX hY0 3 S₀ A₀ hS₀pos hS₀Ω hS₀B hA₀
    (fun q hq => by
      refine hXdef.trans ?_
      gcongr (d : ℝ) / n * ?_
      have h1 : (k * τlo) ^ 2 ≤ (k * τlo) ^ q :=
        pow_le_pow_of_le_one (by positivity) hkτ1 (by omega)
      have h2 : (k * τlo) ^ q ≤ ∏ l ∈ range q, k * (d * us l / n) := by
        calc (k * τlo) ^ q = ∏ _l ∈ range q, k * τlo := by rw [prod_const, card_range]
          _ ≤ ∏ l ∈ range q, k * (d * us l / n) :=
            prod_le_prod₀ (fun _ _ => (mul_pos hk0 hτlo0).le)
              (fun l _ => mul_le_mul_of_nonneg_left (hτlo l) hk0.le)
      exact mul_le_mul (h1.trans h2) hS₀lo (by positivity)
        (prod_nonneg fun l _ => (mul_pos hk0 (hτ0 l)).le))
    (fun q hq => by
      refine le_trans ?_ hYdef
      have h1 : (Q / k) ^ q ≤ (Q / k) ^ 2 := pow_le_pow_right₀ hQk1 (by omega)
      have h2 : (Q / k) ^ q * nu G S₀ ≤ (Q / k) ^ 2 * ν₀ :=
        mul_le_mul h1 hS₀ν (nu_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left h2 hR)
    hover
  -- products
  obtain ⟨P3, hP3⟩ : ∃ P3 : ℝ, P3 = ∏ l ∈ range 3, (d * us l / n) := ⟨_, rfl⟩
  have hP30 : 0 < P3 := by rw [hP3]; exact prod_pos fun l _ => hτ0 l
  have hP4 : ∏ l ∈ range 4, (d * us l / n) = P3 * τ 3 := by rw [prod_range_succ, hP3]
  have hlo' : k ^ 3 * P3 * (a₀ * s₀) ≤ #S := by
    refine le_trans ?_ hlo
    rw [prod_mul_distrib, prod_const, card_range, ← hP3]
    gcongr
  have hhi' : (#S : ℝ) ≤ 27 * P3 * (4 * s₀) := by
    refine hhi.trans ?_
    rw [prod_mul_distrib, prod_const, card_range, ← hP3]
    have : (3 : ℝ) ^ 3 = 27 := by norm_num
    rw [this]
    gcongr
  have hP3lo : τlo ^ 3 ≤ P3 := by
    rw [hP3]
    calc τlo ^ 3 = ∏ _l ∈ range 3, τlo := by rw [prod_const, card_range]
      _ ≤ ∏ l ∈ range 3, (d * us l / n) := prod_le_prod₀ (fun _ _ => hτlo0.le) fun l _ => hτlo l
  have hSR : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hlo'
  have hSpos : 0 < #S := by exact_mod_cast hSR
  have ht' : t = f * s₀ * (P3 * τ 3) := by rw [ht, hP4]
  -- the adjustment
  have hv3 : 3 * τ 3 * #S ≤ t := by
    rw [ht']
    calc 3 * τ 3 * #S ≤ 3 * τ 3 * (27 * P3 * (4 * s₀)) := by
          have := hτ0 3; gcongr
      _ = 324 * s₀ * (P3 * τ 3) := by ring
      _ ≤ f * s₀ * (P3 * τ 3) := by
          have := hτ0 3; gcongr
  have hv4' : 4 * t ≤ k * #S := by
    rw [ht']
    calc 4 * (f * s₀ * (P3 * τ 3)) = (4 * f * τ 3) * (P3 * s₀) := by ring
      _ ≤ (k ^ 4 * a₀) * (P3 * s₀) := by gcongr
      _ = k * (k ^ 3 * P3 * (a₀ * s₀)) := by ring
      _ ≤ k * #S := by gcongr
  have hSX : 2 * X' ≤ (d : ℝ) / n * #S := by
    refine hX'def.trans ?_
    gcongr (d : ℝ) / n * ?_
    calc k ^ 3 * τlo ^ 3 * (a₀ * s₀) ≤ k ^ 3 * P3 * (a₀ * s₀) := by gcongr
      _ ≤ (#S : ℝ) := hlo'
  have hνS : nu G S ≤ (Q / k) ^ 3 * ν₀ := hnu.trans (by gcongr)
  have hSY : 4 * (R * nu G S) ≤ Y' := le_trans (by gcongr) hY'def
  have hηS : 0 < (2 * P / k ^ 2) ^ 3 * η₀ := by positivity
  obtain ⟨W, A', hWS, hW2, hW3, hWB, hWe, hWv, hA'⟩ := adjust h hP hn hd
    ((hF 3).mono_c hk0.le hkc) hk0 hk1 hP0 hQ hηS S A hvis hSpos hΩS hBS hv4' hv3 hX' hSX hY'0
    hSY hover'
  -- the number of rounds
  set k' := keepC (k / 2) with hk'
  have hk'0 : 0 < k' := keepC_pos (by linarith)
  have hR₀ : ⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ ≤ ⌈4 * f / (k' * k ^ 3 * a₀)⌉₊ := by
    refine Nat.ceil_mono ?_
    have hδ : k' * k ^ 3 * a₀ * s₀ * (P3 * τ 3) / 2 ≤ k' * τ 3 * #S / 2 := by
      have := hτ0 3
      calc k' * k ^ 3 * a₀ * s₀ * (P3 * τ 3) / 2 = k' * τ 3 * (k ^ 3 * P3 * (a₀ * s₀)) / 2 := by
            ring
        _ ≤ k' * τ 3 * #S / 2 := by gcongr
    rw [ht']
    calc 2 * (f * s₀ * (P3 * τ 3)) / (k' * τ 3 * #S / 2) ≤
          2 * (f * s₀ * (P3 * τ 3)) / (k' * k ^ 3 * a₀ * s₀ * (P3 * τ 3) / 2) := by
          have := hτ0 3
          gcongr
      _ = 4 * f / (k' * k ^ 3 * a₀) := by have := hτ0 3; field_simp; ring
  have ht0 : 0 ≤ t := by
    have := hτ0 3
    exact le_trans (by positivity) hv3
  have hWB' : (#(W ∩ B) : ℝ) ≤ #W / 2 := by
    refine hWB.trans ?_
    have := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (#W))
    linarith
  refine ⟨W, A', ⟨by linarith, by linarith, ?_, hWB'⟩, hWv, ?_⟩
  · -- the edges
    have heS : (eST G S S : ℝ) = nu G S * (#S : ℝ) ^ 2 := by unfold nu; field_simp
    have hτS : τ 3 * #S ≤ t / 3 := by linarith
    have hK0 : 0 ≤ kAdj c P Q f a₀ := by unfold kAdj; positivity
    have h1 : ((⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ : ℝ) ^ 2 * (8 / k') ^ 2 * P ^ 2 +
        36 * ⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ * (Q / k')) ≤ kAdj c P Q f a₀ := by
      unfold kAdj
      have : (⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ : ℝ) ≤ ⌈4 * f / (k' * k ^ 3 * a₀)⌉₊ := by
        exact_mod_cast hR₀
      rw [← hk', ← hk]
      gcongr
    have hνS0 : 0 ≤ nu G S := nu_nonneg S
    calc (eST G W W : ℝ) ≤ kAdj c P Q f a₀ * τ 3 ^ 2 * eST G S S := by
          refine hWe.trans ?_
          have : 0 ≤ τ 3 ^ 2 * (eST G S S : ℝ) := by positivity
          calc _ = ((⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ : ℝ) ^ 2 * (8 / k') ^ 2 * P ^ 2 +
                36 * ⌈2 * t / (k' * τ 3 * #S / 2)⌉₊ * (Q / k')) * (τ 3 ^ 2 * eST G S S) := by ring
            _ ≤ kAdj c P Q f a₀ * (τ 3 ^ 2 * eST G S S) := by gcongr
            _ = _ := by ring
      _ = kAdj c P Q f a₀ * nu G S * (τ 3 * #S) ^ 2 := by rw [heS]; ring
      _ ≤ kAdj c P Q f a₀ * ((Q / k) ^ 3 * ν₀) * (t / 3) ^ 2 := by
          have := hτ0 3
          gcongr
      _ = (kAdj c P Q f a₀ * (Q / k) ^ 3 * ν₀ * t) * t / 9 := by ring
      _ ≤ 9 * m * t / 9 := by gcongr
      _ = m * t := by ring
  · exact hA'.trans (Nat.add_le_add hA (Nat.mul_le_mul_right _ hR₀))

end Step

end WLUpper
