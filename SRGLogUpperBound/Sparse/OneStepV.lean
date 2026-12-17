/-
# The set `V` for the one-step sample (Section 10.5, first construction)

One step from a fixed set `S₀` (the neighbourhood of the current `V`, or `V(G)` at the start):
intersect with `i` copies of the factor `F = N(U)`, each chosen with the conclusions of
Lemma 10.6 and with control of the bad set (`keepChain`), then with a union of
`h = ⌈2nt/(d|S|)⌉` random vertex neighbourhoods (`unionB`). The result `W` has size in `[t, 4t]`,
at most `mt` ordered edges and at most half of its vertices in `B`.

`nbhdStart` and `univStart` provide `S₀`.
-/
import SRGLogUpperBound.Sparse.SlowChain

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ} {m R C₀ : ℝ}

section Step

variable [Nonempty V]

set_option maxHeartbeats 1000000 in
/-- **One step of the one-step construction**: from `S₀` with `a₀s₀ ≤ |S₀| ≤ 4s₀` to `W` at scale
`t = f(d/n)s₀τⁱ`. -/
theorem unionVStep (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ≤ n) (D : FDist (St V)) {u : ℝ} {Ω B : Finset V} {c P Q : ℝ} {b i : ℕ}
    (hF : FactorOK G n d D u Ω c P Q b) (hc : 0 < c) (hc1 : c ≤ 1) (hP0 : 0 < P)
    (hQk : cseq c i ≤ Q) (hτ1 : d * u / n ≤ 1) (hi : 1 ≤ i)
    (S₀ A₀ : Finset V) {s₀ a₀ ν₀ η₀ f t : ℝ} (ha₀ : 0 < a₀) (hs₀ : 0 < s₀) (hη₀ : 0 < η₀)
    (hS₀lo : a₀ * s₀ ≤ #S₀) (hS₀hi : (#S₀ : ℝ) ≤ 4 * s₀) (hS₀Ω : c * #S₀ ≤ #(S₀ ∩ Ω))
    (hS₀B : (#(S₀ ∩ B) : ℝ) ≤ η₀ * #S₀) (hS₀ν : nu G S₀ ≤ ν₀) (hA₀ : Vis G A₀ S₀)
    (ht : t = f * ((d : ℝ) / n) * s₀ * (d * u / n) ^ i)
    (hf : 16 * 3 ^ i ≤ f) (ht1 : 1 ≤ t)
    (h8 : 8 * f * ((d : ℝ) / n) ≤ cseq c i ^ i * a₀)
    (hη : (2 * P / cseq c i ^ 2) ^ i * η₀ ≤ 1 / 18)
    (hover : P ^ 2 * (1 / ((d : ℝ) / n * ((cseq c i * (d * u / n)) ^ (i - 1) * (a₀ * s₀))) +
      2 * (R * ((Q / cseq c i) ^ i * ν₀))) ≤ (cseq c i ^ 2 / 12) ^ 2)
    (hfail : 9 / t + 41 * R * ((Q / cseq c i) ^ i * ν₀) +
      81 / 4 * R * ((Q / cseq c i) ^ i * ν₀) * t / m ≤ 1 / 2) :
    ∃ W A : Finset V, t ≤ #W ∧ (#W : ℝ) ≤ 4 * t ∧ (eST G W W : ℝ) ≤ m * t ∧
      (#(W ∩ B) : ℝ) ≤ #W / 2 ∧ Vis G A W ∧
      #A ≤ #A₀ + i * b + ⌈2 * f / (cseq c i ^ i * a₀)⌉₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ R := le_trans zero_le_one hP.R_ge
  set k := cseq c i with hk
  have hk0 : 0 < k := cseq_pos hc i
  have hk1 : k ≤ 1 := (cseq_le hc hc1 i).trans hc1
  have hu := hF.u_pos
  set τ : ℝ := d * u / n with hτdef
  have hτ0 : 0 < τ := by positivity
  have hQ : 0 ≤ Q := hk0.le.trans hQk
  have hQk1 : 1 ≤ Q / k := by rw [le_div_iff₀ hk0]; linarith
  have hS₀R : (0 : ℝ) < #S₀ := lt_of_lt_of_le (by positivity) hS₀lo
  have hS₀pos : 0 < #S₀ := by exact_mod_cast hS₀R
  have hν₀ : 0 ≤ ν₀ := le_trans (by unfold nu; positivity) hS₀ν
  set X : ℝ := (d : ℝ) / n * ((k * τ) ^ (i - 1) * (a₀ * s₀)) with hX
  set Y : ℝ := R * ((Q / k) ^ i * ν₀) with hY
  have hX0 : 0 < X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hkτ1 : k * τ ≤ 1 := by
    calc k * τ ≤ 1 * 1 := mul_le_mul hk1 hτ1 hτ0.le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨S, A, hSS, hvis, hA, hlo, hhi, hnu, hB, -⟩ := keepChain h hP hn hd (fun _ => D)
    (fun _ => u) (fun _ => hF) hc hc1 hP0 hQ hη₀ hX0 hY0 i S₀ A₀ hS₀pos hS₀Ω hS₀B hA₀
    (fun q hq => by
      rw [prod_const, card_range]
      have h1 : (k * τ) ^ (i - 1) ≤ (k * τ) ^ q :=
        pow_le_pow_of_le_one (by positivity) hkτ1 (by omega)
      rw [hX]
      gcongr)
    (fun q hq => by
      rw [hY]
      have h1 : (Q / k) ^ q ≤ (Q / k) ^ i := pow_le_pow_right₀ hQk1 hq.le
      have h2 : (Q / k) ^ q * nu G S₀ ≤ (Q / k) ^ i * ν₀ :=
        mul_le_mul h1 hS₀ν (by unfold nu; positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h2 hR)
    hover
  rw [prod_const, card_range] at hlo
  rw [prod_const, card_range] at hhi
  have hlo' : (k * τ) ^ i * (a₀ * s₀) ≤ #S := le_trans (by gcongr) hlo
  have hhi' : (#S : ℝ) ≤ (3 * τ) ^ i * (4 * s₀) := hhi.trans (by gcongr)
  have hnuS : nu G S ≤ (Q / k) ^ i * ν₀ :=
    hnu.trans (mul_le_mul_of_nonneg_left hS₀ν (by positivity))
  -- the conditions of the union step
  have hS1 : (d : ℝ) / n * #S ≤ t / 4 := by
    calc (d : ℝ) / n * #S ≤ (d : ℝ) / n * ((3 * τ) ^ i * (4 * s₀)) := by gcongr
      _ = 4 * 3 ^ i * ((d : ℝ) / n * s₀ * τ ^ i) := by ring
      _ ≤ f / 4 * ((d : ℝ) / n * s₀ * τ ^ i) := by
          gcongr
          linarith
      _ = t / 4 := by rw [ht]; ring
  have hS2 : 8 * t ≤ #S := by
    calc 8 * t = 8 * f * ((d : ℝ) / n) * (s₀ * τ ^ i) := by rw [ht]; ring
      _ ≤ k ^ i * a₀ * (s₀ * τ ^ i) := by gcongr
      _ = (k * τ) ^ i * (a₀ * s₀) := by ring
      _ ≤ #S := hlo'
  have hSB : (#(S ∩ B) : ℝ) ≤ #S / 18 := by
    calc (#(S ∩ B) : ℝ) ≤ (2 * P / k ^ 2) ^ i * η₀ * #S := hB
      _ ≤ 1 / 18 * #S := by gcongr
      _ = #S / 18 := by ring
  have hfail' : 9 / t + 41 * R * nu G S + 81 / 4 * R * nu G S * t / m ≤ 1 / 2 := by
    have hm : 0 < m := lt_of_lt_of_le one_pos (hP.facts hn hd).1
    have h1 : 41 * R * nu G S ≤ 41 * R * ((Q / k) ^ i * ν₀) := by gcongr
    have h2 : 81 / 4 * R * nu G S * t / m ≤ 81 / 4 * R * ((Q / k) ^ i * ν₀) * t / m := by
      have : 0 ≤ t := by linarith
      gcongr
    linarith
  obtain ⟨ys, hg, hWB⟩ := unionB h hP hn hd hdn ht1 S B hS1 hS2 hSB hfail'
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨S ∩ unionNbhd G ys, A ∪ univ.image ys, g1, g2, g3, hWB, ?_, ?_⟩
  · refine (hvis.mono subset_union_left).inter ?_
    unfold unionNbhd
    refine Vis.biUnion fun j _ => vis_nbhd ?_
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · refine (card_union_le _ _).trans ?_
    have h1 : #(univ.image ys) ≤ hOfU n d t S := card_image_le.trans (by simp)
    have h2 : hOfU n d t S ≤ ⌈2 * f / (k ^ i * a₀)⌉₊ := by
      unfold hOfU
      refine Nat.ceil_mono ?_
      have hS0 : (0 : ℝ) < #S := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * n * t * (k ^ i * a₀) = 2 * f * (d * (k ^ i * a₀ * (s₀ * τ ^ i))) := by
            rw [ht]; field_simp
        _ = 2 * f * (d * ((k * τ) ^ i * (a₀ * s₀))) := by ring
        _ ≤ 2 * f * (d * #S) := by
            have : 0 ≤ f := by linarith [show (0 : ℝ) ≤ 16 * 3 ^ i by positivity]
            gcongr
    omega

end Step

/-! ### The starting sets -/

/-- `S₀ = N(W)` for a set `W` at scale `v` avoiding `B_Ω`. -/
theorem nbhdStart (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {Ω : Finset V} {c₁ v : ℝ} (hc₁ : 0 < c₁) (_hc₁1 : c₁ ≤ 1) (hΩ : c₁ * n ≤ #Ω)
    (W : Finset V) (hv : 0 < v) (hv1 : v ≤ #W) (hv2 : (#W : ℝ) ≤ 4 * v)
    (he : (eST G W W : ℝ) ≤ m * v) (hdv : d * v / n ≤ 1)
    (hB : (#(W ∩ badSet G n d Ω) : ℝ) ≤ #W / 2) :
    1 / (20 + 2 * C₀) * (d * v) ≤ #(nbhdSet G W) ∧ (#(nbhdSet G W) : ℝ) ≤ 4 * (d * v) ∧
      finA c₁ C₀ * #(nbhdSet G W) ≤ #(nbhdSet G W ∩ Ω) ∧
      (#(nbhdSet G W ∩ badSet G n d Ω) : ℝ) ≤
        4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * v / n)) * #(nbhdSet G W) ∧
      nu G (nbhdSet G W) ≤ (20 + 2 * C₀) ^ 2 * (2 * 4 * C₀ + 4 ^ 2 * (3 + 4 * C₀ ^ 2)) *
        ((d : ℝ) / n + 1 / (m * v)) := by
  obtain ⟨hm1, hC₀, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 < m := by linarith
  obtain ⟨g1, g2, g3⟩ := nbhd_fixed h hP hn hd (C₁ := 4) (M := 1) hv W hv1 hv2 he hdv
  have eK : (4 : ℝ) + 4 ^ 2 * 1 + 2 * C₀ = 20 + 2 * C₀ := by ring
  rw [eK] at g1 g3
  have hexp := expand h hP hn hd hc₁ hΩ W hv hv1 hv2 he hdv hB
  have hK : (0 : ℝ) < 20 + 2 * C₀ := by linarith
  have hN0 : (0 : ℝ) < #(nbhdSet G W) := lt_of_lt_of_le (by positivity) g1
  refine ⟨by rw [one_div_mul_eq_div]; exact g1, by linarith, ?_, ?_, g3⟩
  · rw [inter_comm]
    refine le_trans ?_ hexp
    calc finA c₁ C₀ * #(nbhdSet G W) ≤ finA c₁ C₀ * (4 * d * v) := by
          unfold finA; gcongr
      _ = c₁ ^ 2 * d * v / (16 * (20 + 2 * C₀)) := by unfold finA; field_simp; ring
  · have hΩ0 : Ω.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < #Ω := lt_of_lt_of_le (by positivity) hΩ
      exact_mod_cast this
    have hbad := card_badSet_le h hP hn hd hΩ0
    have h1 : (#(nbhdSet G W ∩ badSet G n d Ω) : ℝ) ≤ #(badSet G n d Ω) := by
      exact_mod_cast card_le_card inter_subset_right
    refine h1.trans (hbad.trans ?_)
    have hΩ2 : (c₁ * n) ^ 2 ≤ (#Ω : ℝ) ^ 2 := by gcongr
    calc 4 * (n : ℝ) ^ 3 / (m ^ 2 * (#Ω : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 3 / (m ^ 2 * (c₁ * n) ^ 2) := by
          gcongr
      _ = 4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * v / n)) * (d * v / (20 + 2 * C₀)) := by
          field_simp
      _ ≤ 4 * (20 + 2 * C₀) / (c₁ ^ 2 * m ^ 2 * (d * v / n)) * #(nbhdSet G W) := by
          gcongr

/-- `S₀ = V(G)`. -/
theorem univStart (h : G.IsSRGWith n d ℓ μ) (hP : SparsePair G n d ℓ μ m R C₀) (hn : 0 < n)
    (hd : 0 < d) {Ω : Finset V} {c₁ : ℝ} (hc₁ : 0 < c₁) (hΩ : c₁ * n ≤ #Ω) :
    (#(univ : Finset V) : ℝ) = n ∧ c₁ * #(univ : Finset V) ≤ #((univ : Finset V) ∩ Ω) ∧
      (#((univ : Finset V) ∩ badSet G n d Ω) : ℝ) ≤ 4 / (c₁ ^ 2 * m ^ 2) * #(univ : Finset V) ∧
      nu G (univ : Finset V) = (d : ℝ) / n := by
  obtain ⟨hm1, -⟩ := hP.facts hn hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  have hcard : (#(univ : Finset V) : ℝ) = n := by rw [card_univ, h.card]
  refine ⟨hcard, by rw [univ_inter, hcard]; exact hΩ, ?_, nu_univ h hn⟩
  have hΩ0 : Ω.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #Ω := lt_of_lt_of_le (by positivity) hΩ
    exact_mod_cast this
  rw [univ_inter, hcard]
  refine (card_badSet_le h hP hn hd hΩ0).trans ?_
  have hΩ2 : (c₁ * n) ^ 2 ≤ (#Ω : ℝ) ^ 2 := by gcongr
  calc 4 * (n : ℝ) ^ 3 / (m ^ 2 * (#Ω : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 3 / (m ^ 2 * (c₁ * n) ^ 2) := by
        gcongr
    _ = 4 / (c₁ ^ 2 * m ^ 2) * n := by field_simp

end WLUpper
