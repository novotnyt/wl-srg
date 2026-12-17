/-
# The case `μ = 1`

Let `G` be a strongly regular graph with `μ = 1` and smallest eigenvalue `-m`, `m ≥ 2`. Then
`λ ≤ 3m` (`lam_le_of_mu_eq_one`); this is the case `μ = 1` in the proof of Theorem 1.3 of
Koolen–Lv–Markowsky–Park (via their Lemma 3.4). We argue directly:

* the maximal cliques with at least two vertices form a line system (two of them share at most
  `μ = 1` vertex);
* every line has at least `λ + 2` vertices: if `x ≠ y` lie on the line `C`, then
  `{x, y} ∪ (Γ(x) ∩ Γ(y))` is a clique containing `C`, as two non-adjacent common neighbours of
  `x, y` would have two common neighbours;
* there is no Delsarte vertex: for a Delsarte clique `C` and `y ∉ C`, `m |Γ(y) ∩ C| = μ = 1`;
* so `n ≤ |Lns|` by Lemma 3.2, while double counting gives `|Lns| (λ + 2)(λ + 1) ≤ n k`. Hence
  `(λ + 1)(λ + 2) ≤ k = m (λ + m - 1) + 1`, which fails for `λ > 3m`.
-/
import KLMP.Metsch

open Finset

namespace KLMP

open Metsch

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

/-- Weighted double counting: `∑_C |C| g(C) = ∑_x ∑_{C ∋ x} g(C)`. -/
theorem sum_card_mul_eq (Lns : Finset (Finset V)) (g : Finset V → ℕ) :
    ∑ C ∈ Lns, #C * g C = ∑ x, ∑ C ∈ Lns.filter (x ∈ ·), g C := by
  calc ∑ C ∈ Lns, #C * g C = ∑ C ∈ Lns, ∑ x, if x ∈ C then g C else 0 := by
        refine sum_congr rfl fun C _ => ?_
        rw [← sum_filter, filter_univ_mem, sum_const, smul_eq_mul]
    _ = ∑ x, ∑ C ∈ Lns, if x ∈ C then g C else 0 := sum_comm
    _ = ∑ x, ∑ C ∈ Lns.filter (x ∈ ·), g C := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_filter]

/-- With `μ = 1`, the maximal cliques with at least two vertices form a line system. -/
theorem isLineSystem_mu_one (h : G.IsSRGWith n k ℓ 1) :
    IsLineSystem G (metschLines G 2) where
  isClique C hC := (mem_metschLines.1 hC).1.1
  one_lt_card C hC := (mem_metschLines.1 hC).2
  exists_mem x y hxy := by
    have hcl : G.IsClique (({x, y} : Finset V) : Set V) := by
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun _ => hxy
    obtain ⟨D, hCD, hD⟩ := exists_isMaxClique_superset hcl
    refine ⟨D, mem_metschLines.2 ⟨hD, ?_⟩, hCD (mem_insert_self _ _),
      hCD (mem_insert_of_mem (mem_singleton_self _))⟩
    calc 2 = #({x, y} : Finset V) := (card_pair hxy.ne).symm
      _ ≤ #D := card_le_card hCD
  eq_of_mem C hC D hD x y hxy hxC hyC hxD hyD := by
    by_contra hCD
    have h1 := card_inter_le_mu h (mem_metschLines.1 hC).1 (mem_metschLines.1 hD).1 hCD
    have h2 : #({x, y} : Finset V) ≤ #(C ∩ D) := card_le_card fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_inter.2 ⟨hxC, hxD⟩
      · rw [mem_singleton.1 hz]; exact mem_inter.2 ⟨hyC, hyD⟩
    rw [card_pair hxy] at h2
    omega

/-- With `μ = 1`, every maximal clique with at least two vertices has at least `λ + 2`. -/
theorem le_card_of_mu_one (h : G.IsSRGWith n k ℓ 1) {C : Finset V} (hC : C ∈ metschLines G 2) :
    ℓ + 2 ≤ #C := by
  obtain ⟨hCm, hC2⟩ := mem_metschLines.1 hC
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #C)
  have hadj : G.Adj x y := hCm.adj hx hy hxy
  set K := insert x (insert y (univ.filter fun z => G.Adj x z ∧ G.Adj y z)) with hK
  -- `K` is a clique
  have hKcl : ∀ u ∈ K, ∀ w ∈ K, u ≠ w → G.Adj u w := by
    have hcom : ∀ z ∈ univ.filter (fun z => G.Adj x z ∧ G.Adj y z), ∀ w ∈ univ.filter
        (fun z => G.Adj x z ∧ G.Adj y z), z ≠ w → G.Adj z w := by
      intro z hz w hw hzw
      by_contra hzw'
      have h1 := card_common_of_not_adj h hzw hzw'
      have h2 : #({x, y} : Finset V) ≤ #(univ.filter fun u => G.Adj z u ∧ G.Adj w u) :=
        card_le_card fun u hu => by
          rcases mem_insert.1 hu with rfl | hu
          · exact mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hz).2.1).symm, ((mem_filter.1 hw).2.1).symm⟩
          · rw [mem_singleton.1 hu]
            exact mem_filter.2 ⟨mem_univ _, ((mem_filter.1 hz).2.2).symm, ((mem_filter.1 hw).2.2).symm⟩
      rw [card_pair hxy] at h2
      omega
    intro u hu w hw huw
    simp only [hK, mem_insert] at hu hw
    rcases hu with rfl | rfl | hu <;> rcases hw with rfl | rfl | hw
    · exact absurd rfl huw
    · exact hadj
    · exact (mem_filter.1 hw).2.1
    · exact hadj.symm
    · exact absurd rfl huw
    · exact (mem_filter.1 hw).2.2
    · exact ((mem_filter.1 hu).2.1).symm
    · exact ((mem_filter.1 hu).2.2).symm
    · exact hcom u hu w hw huw
  -- `C ⊆ K`
  have hCK : C ⊆ K := by
    intro u hu
    by_cases hux : u = x
    · rw [hux]; exact mem_insert_self _ _
    by_cases huy : u = y
    · rw [huy]; exact mem_insert_of_mem (mem_insert_self _ _)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _,
      hCm.adj hx hu (Ne.symm hux), hCm.adj hy hu (Ne.symm huy)⟩))
  -- `K ⊆ C` by maximality
  have hKC : K ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨z, hzC, hwz⟩ := hCm.2 w hwC
    exact hwz (hKcl w hw z (hCK hzC) fun h => hwC (h ▸ hzC))
  have hKcard : #K = ℓ + 2 := by
    rw [hK, card_insert_of_notMem, card_insert_of_notMem, card_common_of_adj h hadj]
    · simp
    · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or]
      exact ⟨hxy, fun h => G.irrefl h.1⟩
  rw [← hKcard]
  exact card_le_card hKC

/-- **The case `μ = 1`**: `λ ≤ 3m`. -/
theorem lam_le_of_mu_eq_one (h : G.IsSRGWith n k ℓ 1) (hG : G ≠ ⊤) {θ : ℝ} (hθ : 0 ≤ θ)
    {m : ℕ} (hm : 2 ≤ m) (hθm : θ - m = ℓ - 1) (hk : (k : ℝ) - 1 = θ * m) (hk0 : 0 < k) :
    ℓ ≤ 3 * m := by
  have hL := isLineSystem_mu_one h
  have hm0 : 0 < m := by omega
  have hk1 : (k : ℝ) - ((1 : ℕ) : ℝ) = θ * m := by simpa using hk
  have hθm1 : θ - m = ℓ - ((1 : ℕ) : ℝ) := by simpa using hθm
  -- no Delsarte vertex
  have hVD : univ.filter (fun x => tau (metschLines G 2) x = m) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨y, hxy⟩ : ∃ y, G.Adj x y := by
      have : 0 < #(G.neighborFinset x) := by
        rw [G.card_neighborFinset_eq_degree, h.regular.degree_eq x]
        exact hk0
      obtain ⟨y, hy⟩ := card_pos.1 this
      exact ⟨y, (G.mem_neighborFinset x y).1 hy⟩
    obtain ⟨C, hC, hxC, -⟩ := hL.exists_mem hxy
    have hD := hL.delsarte_of_tau_le h hG one_pos hθ hm0 hθm1 hk1 hx.le hC hxC
    obtain ⟨z, hz⟩ : ∃ z, z ∉ C := by
      by_contra hcon
      push Not at hcon
      apply hG
      ext u w
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h => h.ne, fun huw => hL.adj hC (hcon u) (hcon w) huw⟩
    have := card_filter_adj_of_delsarte h hG one_pos (m := (m : ℝ)) (by exact_mod_cast hm0)
      hθm1 hk1 (hL.isClique C hC) hD ⟨x, hxC⟩ hz
    have h' : m * #(C.filter (G.Adj z)) = 1 := by exact_mod_cast this
    have := Nat.eq_one_of_mul_eq_one_right h'
    omega
  -- Lemma 3.2: `n ≤ |Lns|`
  have h1 := hL.card_le_card_add_card_delsarte h hG one_pos hθ hm0 hθm1 hk1 hk0
  rw [hVD, card_empty, add_zero] at h1
  -- double counting: `|Lns| (λ + 2)(λ + 1) ≤ n k`
  have h2 : #(metschLines G 2) * ((ℓ + 2) * (ℓ + 1)) ≤ n * k := by
    calc #(metschLines G 2) * ((ℓ + 2) * (ℓ + 1)) = ∑ _C ∈ metschLines G 2, (ℓ + 2) * (ℓ + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ metschLines G 2, #C * (#C - 1) := sum_le_sum fun C hC =>
          Nat.mul_le_mul (le_card_of_mu_one h hC) (by have := le_card_of_mu_one h hC; omega)
      _ = ∑ x, ∑ C ∈ (metschLines G 2).filter (x ∈ ·), (#C - 1) := sum_card_mul_eq _ _
      _ = ∑ _x : V, k := sum_congr rfl fun x _ => hL.sum_card_sub_one h x
      _ = n * k := by rw [sum_const, card_univ, h.card, smul_eq_mul]
  have hn : 0 < n := by have := h.add_two_le_card hG; omega
  have h3 : (ℓ + 2) * (ℓ + 1) ≤ k := by
    have : n * ((ℓ + 2) * (ℓ + 1)) ≤ n * k :=
      (Nat.mul_le_mul_right _ h1).trans h2
    exact Nat.le_of_mul_le_mul_left this hn
  -- `k = m (λ + m - 1) + 1`
  have hkm : (k : ℝ) = m * (ℓ + m - 1) + 1 := by
    have : θ = ℓ - 1 + m := by linarith
    rw [this] at hk
    linarith
  have hkm' : k = m * (ℓ + m - 1) + 1 := by
    have : ((m * (ℓ + m - 1) + 1 : ℕ) : ℝ) = m * (ℓ + m - 1) + 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ + m)]
      ring
    exact_mod_cast hkm.trans this.symm
  by_contra hlt
  push Not at hlt
  have : m * (ℓ + m - 1) + 1 < (ℓ + 2) * (ℓ + 1) := by
    have e : ℓ + m - 1 + 1 = ℓ + m := by omega
    nlinarith
  omega

end KLMP
