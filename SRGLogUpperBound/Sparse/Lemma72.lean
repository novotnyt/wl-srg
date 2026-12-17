/-
# Lemma 7.2: separation

`sep_good`: if `T` is admissible, good for `x ≠ y`, and both vertices are typical for `T`, then
`Z = (N(x) △ N(y)) ∩ T` has `|N₁(Z)| ≥ δn/(2C)`, provided `δ (16C² + 4B + 4) ≤ 1/(4C)`.

`admissible_family` — **Lemma 7.2**, combining this with `pr_fail_le`, `exists_good_tuple`,
`card_bad1_le` and `card_bad2_le`: `j` outcomes that are `δ/(2C)`-separating for a set of at least
`3n/4` vertices.
-/
import SRGLogUpperBound.Sparse.Family

open Finset

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem eST_comm (A B : Finset V) : eST G A B = eST G B A := by
  unfold eST
  refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_)
  · simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · exact Prod.swap_injective h
  · refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem eST_mono {A A' B B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B') :
    eST G A B ≤ eST G A' B' :=
  card_le_card (filter_subset_filter _ (product_subset_product hA hB))

omit [Fintype V] in
theorem eST_union_le (A B : Finset V) :
    eST G (A ∪ B) (A ∪ B) ≤ eST G A A + eST G B B + 2 * eST G A B := by
  classical
  have h : ((A ∪ B) ×ˢ (A ∪ B)).filter (fun p => G.Adj p.1 p.2) ⊆
      ((A ×ˢ A).filter fun p => G.Adj p.1 p.2) ∪ ((B ×ˢ B).filter fun p => G.Adj p.1 p.2) ∪
        ((A ×ˢ B).filter fun p => G.Adj p.1 p.2) ∪ ((B ×ˢ A).filter fun p => G.Adj p.1 p.2) := by
    intro p hp
    simp only [mem_filter, mem_product, mem_union] at hp ⊢
    tauto
  have := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hc := eST_comm (G := G) B A
  unfold eST at hc ⊢
  omega

variable {n d ℓ μ : ℕ} {m R C₀ δ C : ℝ}

/-- **Lemma 7.2, separation.** -/
theorem sep_good (h : G.IsSRGWith n d ℓ μ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (hC : 1 ≤ C) (hδ : 0 < δ) {T : Finset V}
    (hT : AdmSet G n d δ C R T) {B : ℝ} (_hB : 0 ≤ B) {x y : V}
    (hgood : Good G (δ * n / d) C R x y T)
    (hx1 : (d : ℝ) * #T / n / 2 ≤ #(nbhd G x ∩ T)) (hx2 : (#(nbhd G x ∩ T) : ℝ) ≤ 2 * (d * #T / n))
    (hy1 : (d : ℝ) * #T / n / 2 ≤ #(nbhd G y ∩ T)) (hy2 : (#(nbhd G y ∩ T) : ℝ) ≤ 2 * (d * #T / n))
    (hxe : R * eST G (nbhd G x ∩ T) (nbhd G x ∩ T) ≤ B * (δ * n / d) ^ 2)
    (hye : R * eST G (nbhd G y ∩ T) (nbhd G y ∩ T) ≤ B * (δ * n / d) ^ 2)
    (hδ₀ : δ * (16 * C ^ 2 + 4 * B + 4) ≤ 1 / (4 * C)) :
    δ / (2 * C) * n ≤ #(N1 G ((nbhd G x \ nbhd G y ∪ nbhd G y \ nbhd G x) ∩ T)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hCpos : (0 : ℝ) < C := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith [hP.R_ge]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ * n / d := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = d * #T / n := ⟨_, rfl⟩
  rw [← ht] at hgood hxe hye
  rw [← hE] at hx1 hx2 hy1 hy2
  have htpos : 0 < t := by rw [ht]; positivity
  have hEt : t / C ≤ E := by
    have := hT.size_lo
    rw [hE, ht]
    calc δ * n / d / C = d / n * (δ / C * ((n : ℝ) / d) ^ 2) := by field_simp
      _ ≤ d / n * #T := mul_le_mul_of_nonneg_left this (by positivity)
      _ = d * #T / n := by ring
  have hEt' : E ≤ C * t := by
    have := hT.size_hi
    rw [hE, ht]
    calc (d : ℝ) * #T / n = d / n * #T := by ring
      _ ≤ d / n * (C * δ * ((n : ℝ) / d) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = C * (δ * n / d) := by field_simp
  set Sx := nbhd G x ∩ T
  set Sy := nbhd G y ∩ T
  set Z := (nbhd G x \ nbhd G y ∪ nbhd G y \ nbhd G x) ∩ T
  have hZ : Z = Sx \ Sy ∪ Sy \ Sx := by
    ext a; simp only [Z, Sx, Sy, mem_inter, mem_union, mem_sdiff]; tauto
  have hZcard : (#Z : ℝ) + 2 * #(Sx ∩ Sy) = #Sx + #Sy := by
    have h1 := card_sdiff_add_card_inter Sx Sy
    have h2 := card_sdiff_add_card_inter Sy Sx
    rw [inter_comm] at h2
    have h3 : #Z = #(Sx \ Sy) + #(Sy \ Sx) := by
      rw [hZ, card_union_of_disjoint disjoint_sdiff_sdiff]
    have : #Z + 2 * #(Sx ∩ Sy) = #Sx + #Sy := by omega
    exact_mod_cast this
  have hZlo : 3 * t / (4 * C) ≤ #Z := by
    have hg := hgood.1
    have : t / C - t / (4 * C) = 3 * t / (4 * C) := by field_simp; ring
    have h8 : 2 * (t / (8 * C)) = t / (4 * C) := by field_simp; ring
    linarith
  have hZhi : (#Z : ℝ) ≤ 4 * C * t := by
    have : (0 : ℝ) ≤ #(Sx ∩ Sy) := Nat.cast_nonneg _
    linarith
  have heZ : R * eST G Z Z ≤ (2 * B + 2) * t ^ 2 := by
    have hsub : Z ⊆ Sx ∪ Sy := by
      rw [hZ]; exact union_subset_union sdiff_subset sdiff_subset
    have h1 := (eST_mono (G := G) hsub hsub).trans (eST_union_le Sx Sy)
    have h1' : (eST G Z Z : ℝ) ≤ eST G Sx Sx + eST G Sy Sy + 2 * eST G Sx Sy := by
      exact_mod_cast h1
    have h2 := hgood.2
    have h3 := mul_le_mul_of_nonneg_left h1' hR0
    linarith [h3, hxe, hye, h2]
  -- Lemma 2.5(c)
  have hN1 := card_N1_ge_srg h Z
  have hN1' : (d : ℝ) * #Z ≤ #(N1 G Z) + μ * (#Z * #Z) + ℓ * eST G Z Z := by
    exact_mod_cast hN1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d : ℝ) ^ 2 / n := ⟨_, rfl⟩
  have hμκ : (μ : ℝ) ≤ κ := hκ ▸ hP.mu_hi
  have hℓκ : (ℓ : ℝ) ≤ 2 * R * κ := hκ ▸ hP.lam_le
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hdt : (d : ℝ) * t = δ * n := by rw [ht]; field_simp
  have hκt : κ * t ^ 2 = δ ^ 2 * n := by rw [hκ, ht]; field_simp
  have he0 : (0 : ℝ) ≤ eST G Z Z := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
  have t1 : (d : ℝ) * (3 * t / (4 * C)) ≤ d * #Z := mul_le_mul_of_nonneg_left hZlo hdR.le
  have t2 : (μ : ℝ) * (#Z * #Z) ≤ κ * (16 * C ^ 2 * t ^ 2) := by
    have : (#Z : ℝ) * #Z ≤ 16 * C ^ 2 * t ^ 2 := by
      have := mul_self_le_mul_self hz0 hZhi
      linarith [show (4 * C * t) * (4 * C * t) = 16 * C ^ 2 * t ^ 2 by ring]
    exact mul_le_mul hμκ this (by positivity) hκpos.le
  have t3 : (ℓ : ℝ) * eST G Z Z ≤ 2 * κ * ((2 * B + 2) * t ^ 2) := by
    calc (ℓ : ℝ) * eST G Z Z ≤ 2 * R * κ * eST G Z Z := mul_le_mul_of_nonneg_right hℓκ he0
      _ = 2 * κ * (R * eST G Z Z) := by ring
      _ ≤ 2 * κ * ((2 * B + 2) * t ^ 2) := mul_le_mul_of_nonneg_left heZ (by positivity)
  have e1 : (d : ℝ) * (3 * t / (4 * C)) = 3 * δ * n / (4 * C) := by
    rw [mul_div_assoc', show (d : ℝ) * (3 * t) = 3 * (d * t) by ring, hdt]; ring
  have e2 : κ * (16 * C ^ 2 * t ^ 2) = 16 * C ^ 2 * (δ ^ 2 * n) := by rw [← hκt]; ring
  have e3 : 2 * κ * ((2 * B + 2) * t ^ 2) = (4 * B + 4) * (δ ^ 2 * n) := by rw [← hκt]; ring
  have hfin : 3 * δ * n / (4 * C) - 16 * C ^ 2 * (δ ^ 2 * n) - (4 * B + 4) * (δ ^ 2 * n) ≥
      δ / (2 * C) * n := by
    have h1 : δ * (16 * C ^ 2 + 4 * B + 4) * (δ * n) ≤ 1 / (4 * C) * (δ * n) :=
      mul_le_mul_of_nonneg_right hδ₀ (by positivity)
    have e4 : 3 * δ * n / (4 * C) - 1 / (4 * C) * (δ * n) = δ / (2 * C) * n := by
      field_simp; ring
    have e5 : δ * (16 * C ^ 2 + 4 * B + 4) * (δ * n) =
        16 * C ^ 2 * (δ ^ 2 * n) + (4 * B + 4) * (δ ^ 2 * n) := by ring
    linarith
  linarith

end WLUpper

namespace WLUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n d ℓ μ : ℕ} {m R C₀ δ C c : ℝ}

open Classical in
/-- **Lemma 7.2.** Let `D` be a `δ`-admissible distribution with constants `(C, c)` for a sparse
pair `(m, R)`, let `cj ≥ 60`, `B = 16 j C³` and `δ (16C² + 4B + 4) ≤ 1/(4C)`, and let `n` be large
(`hbig1`, `hbig2`). Then there are `j` outcomes `T₁, …, T_j` and a set `W` of at least `3n/4`
vertices such that `{T₁, …, T_j}` is `δ/(2C)`-separating for `W`. -/
theorem admissible_family (h : G.IsSRGWith n d ℓ μ) (hμℓ : μ ≤ ℓ) (hn : 0 < n) (hd : 0 < d)
    (hP : SparsePair G n d ℓ μ m R C₀) (hC : 1 ≤ C) (hδ : 0 < δ) (D : Distr V)
    (hD : AdmDistr G n d δ C c m R D) (j : ℕ) (hj : 0 < j)
    (hδ₀ : δ * (16 * C ^ 2 + 4 * (16 * j * C ^ 3) + 4) ≤ 1 / (4 * C))
    (hbig1 : 4 * C / (δ * n / d) + 8 / Real.log n ≤ 1 / (8 * j))
    (hbig2 : (n : ℝ) ^ 2 * ((16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀) * m ^ (-c)) ^ j < 1) :
    ∃ Ts : Fin j → Finset V, (∀ i, 0 < D.w (Ts i)) ∧ ∃ W : Finset V, 3 * n ≤ 4 * #W ∧
      ∀ v ∈ W, ∀ w ∈ W, v ≠ w → ∃ i,
        δ / (2 * C) * n ≤ #(N1 G ((nbhd G v \ nbhd G w ∪ nbhd G w \ nbhd G v) ∩ Ts i)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hCpos : (0 : ℝ) < C := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨hm, -, -, -⟩ := hP.consequences hn hd
  -- choosing the outcomes
  obtain ⟨Ts, hpos, hgood⟩ := exists_good_tuple D j (fun x y T => Good G (δ * n / d) C R x y T)
    (p := (16 * C * C₀ + 4 * C₀ ^ 3 + 3 * C₀) * m ^ (-c))
    (fun x y hxy => pr_fail_le h hμℓ hn hd hP hC hδ D hD hxy)
    (by
      have hC₀ : 0 < C₀ := by
        have h0 : 0 < (d : ℝ) / n * m * R := by
          have : 0 < R := by linarith [hP.R_ge]
          positivity
        linarith [hP.s3_hi]
      have := Real.rpow_pos_of_pos hm (-c)
      positivity)
    (by rw [h.card]; exact hbig2)
  refine ⟨Ts, hpos, ?_⟩
  set B : ℝ := 16 * j * C ^ 3
  have hB : 0 < B := by positivity
  -- the typical vertices
  let Bad1 : Fin j → Finset V := fun i => univ.filter fun x =>
    (#(nbhd G x ∩ Ts i) : ℝ) < (d : ℝ) * #(Ts i) / n / 2 ∨
      2 * ((d : ℝ) * #(Ts i) / n) < (#(nbhd G x ∩ Ts i) : ℝ)
  let Bad2 : Fin j → Finset V := fun i => univ.filter fun x =>
    B * (δ * n / d) ^ 2 < R * eST G (nbhd G x ∩ Ts i) (nbhd G x ∩ Ts i)
  set W := univ \ (univ : Finset (Fin j)).biUnion fun i => Bad1 i ∪ Bad2 i
  have hbad : ∀ i, (#(Bad1 i ∪ Bad2 i) : ℝ) ≤ n / (4 * j) := by
    intro i
    have hT := hD.out _ (hpos i)
    have h1 := card_bad1_le h hn hd hP hC hδ hT
    have h2 := card_bad2_le h hn hd hP hC hδ hT hB
    have h3 : (#(Bad1 i ∪ Bad2 i) : ℝ) ≤ #(Bad1 i) + #(Bad2 i) := by
      exact_mod_cast card_union_le _ _
    have h4 : (n : ℝ) * (4 * C / (δ * n / d) + 8 / Real.log n) ≤ n / (8 * j) := by
      calc (n : ℝ) * (4 * C / (δ * n / d) + 8 / Real.log n) ≤ n * (1 / (8 * j)) :=
            mul_le_mul_of_nonneg_left hbig1 hnR.le
        _ = n / (8 * j) := by ring
    have h5 : 2 * C ^ 3 * n / B = n / (8 * j) := by simp only [B]; field_simp; ring
    have h6 : (n : ℝ) / (8 * j) + n / (8 * j) = n / (4 * j) := by field_simp; ring
    linarith
  have hW : 3 * n ≤ 4 * #W := by
    have h1 : #W + #((univ : Finset (Fin j)).biUnion fun i => Bad1 i ∪ Bad2 i) = n := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, h.card]
    have h2 : (#((univ : Finset (Fin j)).biUnion fun i => Bad1 i ∪ Bad2 i) : ℝ) ≤ n / 4 := by
      calc (#((univ : Finset (Fin j)).biUnion fun i => Bad1 i ∪ Bad2 i) : ℝ)
          ≤ ∑ i, (#(Bad1 i ∪ Bad2 i) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i : Fin j, (n : ℝ) / (4 * j) := sum_le_sum fun i _ => hbad i
        _ = n / 4 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have h3 : ((#W + #((univ : Finset (Fin j)).biUnion fun i => Bad1 i ∪ Bad2 i) : ℕ) : ℝ) =
        n := by exact_mod_cast h1
    push_cast at h3
    have : (3 * n : ℝ) ≤ 4 * #W := by linarith
    exact_mod_cast this
  refine ⟨W, hW, fun v hv w hw hvw => ?_⟩
  obtain ⟨i, hi⟩ := hgood v w hvw
  have hvi : v ∉ Bad1 i ∪ Bad2 i := fun hb =>
    (mem_sdiff.1 hv).2 (mem_biUnion.2 ⟨i, mem_univ _, hb⟩)
  have hwi : w ∉ Bad1 i ∪ Bad2 i := fun hb =>
    (mem_sdiff.1 hw).2 (mem_biUnion.2 ⟨i, mem_univ _, hb⟩)
  simp only [Bad1, Bad2, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hvi hwi
  exact ⟨i, sep_good h hn hd hP hC hδ (hD.out _ (hpos i)) hB.le hi hvi.1.1 hvi.1.2 hwi.1.1
    hwi.1.2 hvi.2 hwi.2 hδ₀⟩

end WLUpper
