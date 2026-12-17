import SRGLogUpperBound.GeometricCase.Blocks
import SRGLogUpperBound.Automorphisms

/-! # The points of a singleton block covered by a small visible family (Section 4.2) -/

open Finset

namespace WLUpper.Geo

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Stable partitions and continuations -/

/-- `T` is visible in the partition `ψ`: a union of classes. -/
def VisIn (ψ : Setoid V) (T : Finset V) : Prop := ∀ a b, ψ a b → (a ∈ T ↔ b ∈ T)

/-- A partition is *stable* if equally coloured vertices have equally many neighbours in every
visible set. -/
def IsStable (ψ : Setoid V) : Prop :=
  ∀ v w, ψ v w → ∀ T, VisIn ψ T → #(nbhd G v ∩ T) = #(nbhd G w ∩ T)

variable {G}

theorem isStable_crp (S : Finset V) : IsStable G (crp G S) :=
  fun _ _ h _ hT => card_inter_eq hT h

variable {P : Type*} [DecidableEq P] {m t : ℕ}

/-! ### Visible sets of a stable partition -/

/-- `b` is a singleton of the partition `ψ`. -/
def IsSing (ψ : Setoid V) (b : V) : Prop := ∀ v, ψ v b → v = b

variable {ψ : Setoid V}

omit [Fintype V] [DecidableEq V] in
theorem IsSing.eq_of_rel {b v : V} (hb : IsSing ψ b) (h : ψ b v) : v = b :=
  hb v (ψ.symm' h)

omit [Fintype V] [DecidableEq V] in
theorem visIn_singleton {b : V} (hb : IsSing ψ b) : VisIn ψ {b} := fun x y hxy => by
  simp only [mem_singleton]
  constructor
  · rintro rfl; exact hb.eq_of_rel hxy
  · rintro rfl; exact hb x hxy

omit [Fintype V] in
theorem VisIn.inter' {T T' : Finset V} (h : VisIn ψ T) (h' : VisIn ψ T') : VisIn ψ (T ∩ T') :=
  fun x y hxy => by simp only [mem_inter, h x y hxy, h' x y hxy]

theorem adj_iff_of_sing (hψ : IsStable G ψ) {b v w : V} (hb : IsSing ψ b) (hvw : ψ v w) :
    G.Adj v b ↔ G.Adj w b := by
  have h := hψ v w hvw {b} (visIn_singleton hb)
  have key : ∀ x, #(nbhd G x ∩ {b}) = if G.Adj x b then 1 else 0 := fun x => by
    split_ifs with hx
    · rw [inter_singleton_of_mem ((mem_nbhd G).2 hx), card_singleton]
    · rw [inter_singleton_of_notMem (fun h => hx ((mem_nbhd G).1 h)), card_empty]
  rw [key, key] at h
  by_cases hv : G.Adj v b <;> by_cases hw : G.Adj w b <;> simp_all

theorem visIn_nbhd (hψ : IsStable G ψ) {b : V} (hb : IsSing ψ b) : VisIn ψ (nbhd G b) :=
  fun x y hxy => by
    simp only [mem_nbhd]
    rw [G.adj_comm, G.adj_comm b]
    exact adj_iff_of_sing hψ hb hxy

namespace Geom

variable (g : Geom G P m t)

/-! ### Basic facts on blocks -/

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_inter_le_one {v w : V} (hvw : v ≠ w) : #(g.blk v ∩ g.blk w) ≤ 1 :=
  card_le_one.2 fun p hp q hq => by
    by_contra hpq
    rw [mem_inter] at hp hq
    exact hvw (g.uniq hpq hp.1 hq.1 hp.2 hq.2)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_through_le_one {p q : P} (hpq : p ≠ q) :
    #(univ.filter fun v => p ∈ g.blk v ∧ q ∈ g.blk v) ≤ 1 :=
  card_le_one.2 fun v hv w hw => by
    simp only [mem_filter, mem_univ, true_and] at hv hw
    exact g.uniq hpq hv.1 hv.2 hw.1 hw.2

omit [DecidableEq V] in
/-- Two distinct blocks meet in one point if they are adjacent, and in none otherwise. -/
theorem card_inter_eq_ite {v w : V} (hvw : v ≠ w) :
    #(g.blk v ∩ g.blk w) = if G.Adj v w then 1 else 0 := by
  split_ifs with h
  · exact le_antisymm (g.card_inter_le_one hvw) (card_pos.2 ((g.adj_iff v w).1 h).2)
  · rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
    exact fun hne => h ((g.adj_iff v w).2 ⟨hvw, hne⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem inter_eq_singleton {v w : V} {u : P} (hvw : v ≠ w) (hu : u ∈ g.blk v ∩ g.blk w) :
    g.blk v ∩ g.blk w = {u} :=
  eq_singleton_iff_unique_mem.2
    ⟨hu, fun p hp => card_le_one.1 (g.card_inter_le_one hvw) p hp u hu⟩

omit [DecidableEq V] in
theorem inter_eq_empty {v w : V} (hvw : v ≠ w) (h : ¬ G.Adj v w) : g.blk v ∩ g.blk w = ∅ :=
  card_eq_zero.1 (by rw [g.card_inter_eq_ite hvw, ite_eq_right h])

/-- The star of a point: the blocks through it. -/
def star (p : P) : Finset V := univ.filter fun v => p ∈ g.blk v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_star {p : P} {v : V} : v ∈ g.star p ↔ p ∈ g.blk v := by simp [star]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_star (p : P) : #(g.star p) = t := g.star_card p

/-! ### Readable sets -/

/-- `T` is *readable* in `ψ`: blocks of the same colour meet `T` in equally many points. -/
def Readable (ψ : Setoid V) (T : Finset P) : Prop :=
  ∀ v w, ψ v w → #(g.blk v ∩ T) = #(g.blk w ∩ T)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Readable.sdiff {T T' : Finset P} (hT : g.Readable ψ T) (hT' : g.Readable ψ T')
    (h : T' ⊆ T) : g.Readable ψ (T \ T') := fun v w hvw => by
  have key : ∀ x, #(g.blk x ∩ (T \ T')) = #(g.blk x ∩ T) - #(g.blk x ∩ T') := fun x => by
    rw [show g.blk x ∩ (T \ T') = (g.blk x ∩ T) \ (g.blk x ∩ T') by
      ext; simp; tauto, card_sdiff_of_subset (inter_subset_inter_left h)]
  rw [key, key, hT v w hvw, hT' v w hvw]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Readable.mem_iff {z : P} (hz : g.Readable ψ {z}) {v w : V} (hvw : ψ v w) :
    z ∈ g.blk v ↔ z ∈ g.blk w := by
  have h := hz v w hvw
  by_cases hv : z ∈ g.blk v <;> by_cases hw : z ∈ g.blk w <;>
    simp_all [inter_singleton_of_mem, inter_singleton_of_notMem]

/-- Singleton blocks are readable. -/
theorem readable_blk (hψ : IsStable G ψ) {b : V} (hb : IsSing ψ b) : g.Readable ψ (g.blk b) := by
  intro v w hvw
  by_cases hv : v = b
  · subst hv
    rw [hb.eq_of_rel hvw]
  have hw : w ≠ b := fun h => hv (hb v (h ▸ hvw))
  rw [g.card_inter_eq_ite hv, g.card_inter_eq_ite hw]
  simp only [adj_iff_of_sing hψ hb hvw]

/-! ### Lemma 4.3 -/

/-- The points of the block `b` covered by the blocks of `F`. -/
def cover (b : V) (F : Finset V) : Finset P := (g.blk b).filter fun u => ∃ f ∈ F, u ∈ g.blk f

/-- The blocks that lie in `F` or meet a block of `F`. -/
def near (F : Finset V) : Finset V := univ.filter fun B => B ∈ F ∨ 0 < #(nbhd G B ∩ F)

theorem visIn_near (hψ : IsStable G ψ) {F : Finset V} (hF : VisIn ψ F) : VisIn ψ (near (G := G) F) :=
  fun x y hxy => by simp only [near, mem_filter, mem_univ, true_and, hF x y hxy, hψ x y hxy F hF]

/-- If `F` covers the common point `u` of `v` and `b`, then `v` and `b` have at least `t - 2`
common neighbours that lie in `F` or meet a block of `F`: the other blocks through `u`. -/
theorem le_card_near {F : Finset V} {v b : V} {u : P} (hvb : v ≠ b) (hu : u ∈ g.blk v ∩ g.blk b)
    {f : V} (hf : f ∈ F) (huf : u ∈ g.blk f) : t - 2 ≤ #(nbhd G v ∩ (nbhd G b ∩ near (G := G) F)) := by
  rw [mem_inter] at hu
  have hsub : ((g.star u).erase v).erase b ⊆ nbhd G v ∩ (nbhd G b ∩ near (G := G) F) := by
    intro B hB
    simp only [mem_erase, mem_star] at hB
    obtain ⟨hBb, hBv, huB⟩ := hB
    simp only [mem_inter, mem_nbhd, near, mem_filter, mem_univ, true_and]
    refine ⟨(g.adj_iff v B).2 ⟨Ne.symm hBv, u, mem_inter.2 ⟨hu.1, huB⟩⟩,
      (g.adj_iff b B).2 ⟨Ne.symm hBb, u, mem_inter.2 ⟨hu.2, huB⟩⟩, ?_⟩
    by_cases hBf : B = f
    · exact Or.inl (hBf ▸ hf)
    · exact Or.inr (card_pos.2 ⟨f, mem_inter.2
        ⟨(mem_nbhd G).2 ((g.adj_iff B f).2 ⟨hBf, u, mem_inter.2 ⟨huB, huf⟩⟩), hf⟩⟩)
  have hb : b ∈ (g.star u).erase v := mem_erase.2 ⟨Ne.symm hvb, g.mem_star.2 hu.2⟩
  have hv : v ∈ g.star u := g.mem_star.2 hu.1
  calc t - 2 = #(((g.star u).erase v).erase b) := by
        rw [card_erase_of_mem hb, card_erase_of_mem hv, g.card_star]; omega
    _ ≤ _ := card_le_card hsub

/-- If `F` does not cover the common point `u` of `v` and `b`, then at most `(m - 1)² + m²` common
neighbours of `v` and `b` lie in `F` or meet a block of `F`. -/
theorem card_near_le {F : Finset V} (hFm : #F ≤ m) {v b : V} {u : P} (hvb : v ≠ b)
    (hu : u ∈ g.blk v ∩ g.blk b) (hnot : ∀ f ∈ F, u ∉ g.blk f) :
    #(nbhd G v ∩ (nbhd G b ∩ near (G := G) F)) ≤ (m - 1) ^ 2 + m ^ 2 := by
  have hvb' : g.blk v ∩ g.blk b = {u} := g.inter_eq_singleton hvb hu
  rw [mem_inter] at hu
  let A₁ : Finset V := (((g.blk b).erase u) ×ˢ ((g.blk v).erase u)).biUnion
    fun pq => univ.filter fun B => pq.1 ∈ g.blk B ∧ pq.2 ∈ g.blk B
  let A₂ : Finset V := F.biUnion fun f => (g.blk f).biUnion
    fun p => univ.filter fun B => u ∈ g.blk B ∧ p ∈ g.blk B
  have hsub : nbhd G v ∩ (nbhd G b ∩ near (G := G) F) ⊆ A₁ ∪ A₂ := by
    intro B hB
    simp only [mem_inter, mem_nbhd, near, mem_filter, mem_univ, true_and] at hB
    obtain ⟨hvB, hbB, hBF⟩ := hB
    rw [mem_union]
    by_cases huB : u ∈ g.blk B
    · right
      rcases hBF with hBF | hBF
      · exact absurd huB (hnot B hBF)
      obtain ⟨f, hf⟩ := card_pos.1 hBF
      rw [mem_inter, mem_nbhd] at hf
      obtain ⟨p, hp⟩ := ((g.adj_iff B f).1 hf.1).2
      rw [mem_inter] at hp
      simp only [A₂, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨f, hf.2, p, hp.2, huB, hp.1⟩
    · left
      obtain ⟨p, hp⟩ := ((g.adj_iff b B).1 hbB).2
      obtain ⟨q, hq⟩ := ((g.adj_iff v B).1 hvB).2
      rw [mem_inter] at hp hq
      simp only [A₁, mem_biUnion, mem_product, mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨(p, q), ⟨⟨fun h => huB (h ▸ hp.2), hp.1⟩, ⟨fun h => huB (h ▸ hq.2), hq.1⟩⟩,
        hp.2, hq.2⟩
  have h₁ : #A₁ ≤ (m - 1) ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _pq ∈ ((g.blk b).erase u) ×ˢ ((g.blk v).erase u), 1 := by
          refine sum_le_sum fun pq hpq => g.card_through_le_one ?_
          simp only [mem_product, mem_erase] at hpq
          intro h
          have : pq.1 ∈ g.blk v ∩ g.blk b := mem_inter.2 ⟨h ▸ hpq.2.2, hpq.1.2⟩
          rw [hvb', mem_singleton] at this
          exact hpq.1.1 this
      _ = (m - 1) ^ 2 := by
          rw [sum_const, card_product, card_erase_of_mem hu.2, card_erase_of_mem hu.1,
            g.card_blk, g.card_blk, smul_eq_mul, mul_one, sq]
  have h₂ : #A₂ ≤ m ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _f ∈ F, m := by
          refine sum_le_sum fun f hf => card_biUnion_le.trans ?_
          calc _ ≤ ∑ _p ∈ g.blk f, 1 := sum_le_sum fun p hp =>
                g.card_through_le_one (p := u) (q := p) fun h => hnot f hf (h.symm ▸ hp)
            _ = m := by rw [sum_const, g.card_blk, smul_eq_mul, mul_one]
      _ ≤ m ^ 2 := by rw [sum_const, smul_eq_mul, sq]; exact Nat.mul_le_mul_right _ hFm
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add h₁ h₂))

/-- The number of points of `v ≠ b` covered by `F` in terms of what colour refinement sees. -/
theorem card_inter_cover {F : Finset V} (hFm : #F ≤ m) (ht : (m - 1) ^ 2 + m ^ 2 + 2 < t)
    {v b : V} (hvb : v ≠ b) : #(g.blk v ∩ g.cover b F) =
      if G.Adj v b ∧ t - 2 ≤ #(nbhd G v ∩ (nbhd G b ∩ near (G := G) F)) then 1 else 0 := by
  by_cases hadj : G.Adj v b
  · obtain ⟨u, hu⟩ := ((g.adj_iff v b).1 hadj).2
    have hcov : g.blk v ∩ g.cover b F = if ∃ f ∈ F, u ∈ g.blk f then {u} else ∅ := by
      rw [cover, inter_filter, g.inter_eq_singleton hvb hu, filter_singleton]
    have hiff : (∃ f ∈ F, u ∈ g.blk f) ↔ t - 2 ≤ #(nbhd G v ∩ (nbhd G b ∩ near (G := G) F)) := by
      constructor
      · rintro ⟨f, hf, huf⟩
        exact g.le_card_near hvb hu hf huf
      · intro h
        by_contra hne
        push Not at hne
        have := g.card_near_le hFm hvb hu hne
        omega
    rw [hcov]
    by_cases hc : ∃ f ∈ F, u ∈ g.blk f
    · rw [ite_eq_left hc, ite_eq_left ⟨hadj, hiff.1 hc⟩, card_singleton]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h.2)), card_empty]
  · rw [ite_eq_right (fun h => hadj h.1), card_eq_zero, ← subset_empty, ← g.inter_eq_empty hvb hadj]
    exact inter_subset_inter_left (filter_subset _ _)

/-- Lemma 4.3. The common-neighbour threshold reads membership in the cover. -/
theorem readable_cover (hψ : IsStable G ψ) {b : V} (hb : IsSing ψ b)
    {F : Finset V} (hF : VisIn ψ F) (hFm : #F ≤ m) (ht : (m - 1) ^ 2 + m ^ 2 + 2 < t) :
    g.Readable ψ (g.cover b F) := by
  intro v w hvw
  by_cases hv : v = b
  · subst hv
    rw [hb.eq_of_rel hvw]
  have hw : w ≠ b := fun he => hv (hb v (he ▸ hvw))
  rw [g.card_inter_cover hFm ht hv, g.card_inter_cover hFm ht hw]
  simp only [adj_iff_of_sing hψ hb hvw,
    hψ v w hvw _ ((visIn_nbhd hψ hb).inter' (visIn_near hψ hF))]

/-- The common point of two singleton blocks is known. -/
theorem readable_point (hψ : IsStable G ψ) {b c : V} (hb : IsSing ψ b) (hc : IsSing ψ c)
    (hbc : b ≠ c) {p : P} (hp : p ∈ g.blk b ∩ g.blk c)
    (hm : 1 ≤ m) (ht : (m - 1) ^ 2 + m ^ 2 + 2 < t) : g.Readable ψ {p} := by
  have he : g.cover b {c} = g.blk b ∩ g.blk c := by ext; simp [cover]
  rw [← g.inter_eq_singleton hbc hp, ← he]
  exact g.readable_cover hψ hb (visIn_singleton hc) (by simpa using hm) ht

end Geom

end WLUpper.Geo
