import SRGLogUpperBound.GeometricCase.Tests

/-! # Point tests and spreading through a known point

Definition 4.4 and Lemma 4.5 of `wl-srg-version5.tex`. All visibility statements here
are consequences of equitability for ordinary colour refinement.
-/

open Finset
namespace WLUpper.Geo.Geom

variable {V P : Type} [Fintype V] [DecidableEq V] [DecidableEq P]
  {G : SimpleGraph V} [DecidableRel G.Adj] {m t : ℕ} (g : Geom G P m t)
  {ψ : Setoid V} {z : P} {T : Finset P}

/-- Tests are used only on stable partitions. -/
def Test (ψ : Setoid V) (T : Finset P) : Prop :=
  IsStable G ψ → g.Readable ψ T ∧ ∀ b, IsSing ψ b → g.Readable ψ (T ∩ g.blk b)

theorem test_univ [Fintype P] (ψ : Setoid V) : g.Test ψ univ := by
  intro hψ
  exact ⟨fun _ _ _ => by simp [g.card_blk], fun b hb => by
    simpa using g.readable_blk hψ hb⟩

theorem restrict (ht : (m - 1)^2 + m^2 + 2 < t) (hm : 1 ≤ m)
    (hT : g.Test ψ T) {b : V} (hb : IsSing ψ b) : g.Test ψ (T ∩ g.blk b) := by
  intro hψ
  refine ⟨(hT hψ).2 _ hb, fun c hc => ?_⟩
  by_cases h : b = c
  · subst c
    simpa [inter_assoc] using (hT hψ).2 _ hb
  rw [inter_assoc]
  rcases (g.blk b ∩ g.blk c).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · simp [he, Readable]
  rw [g.inter_eq_singleton h hu]
  by_cases hu' : u ∈ T
  · rw [inter_singleton_of_mem hu']
    exact g.readable_point hψ hb hc h hu hm ht
  · simp [inter_singleton_of_notMem hu', Readable]

/-- Points in the same block through z, excluding z itself. -/
def gamma (z u : P) : Finset P :=
  if u = z then ∅ else (g.star z ∩ g.star u).biUnion fun b => (g.blk b).erase z

omit [DecidableRel G.Adj] in
theorem mem_gamma {u w : P} : w ∈ g.gamma z u ↔
    u ≠ z ∧ w ≠ z ∧ ∃ b, z ∈ g.blk b ∧ u ∈ g.blk b ∧ w ∈ g.blk b := by
  by_cases h : u = z
  · simp [gamma, h]
  simp only [gamma, ite_eq_right h, mem_biUnion, mem_inter, mem_star, mem_erase]
  grind

omit [DecidableRel G.Adj] in
theorem gamma_eq {u : P} {b : V} (hu : u ≠ z) (hz : z ∈ g.blk b) (hub : u ∈ g.blk b) :
    g.gamma z u = (g.blk b).erase z := by
  ext w
  rw [g.mem_gamma, mem_erase]
  constructor
  · rintro ⟨-, hw, c, hzc, huc, hwc⟩
    rw [g.uniq hu huc hzc hub hz] at hwc
    exact ⟨hw, hwc⟩
  · exact fun h => ⟨hu, h.1, b, hz, hub, h.2⟩

omit [DecidableRel G.Adj] in
theorem gamma_size (z u : P) (h : (g.gamma z u).Nonempty) : #(g.gamma z u) = m - 1 := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hu, -, b, hz, hub, -⟩ := g.mem_gamma.mp hw
  rw [g.gamma_eq hu hz hub, card_erase_of_mem hz, g.card_blk]

def pencil (z : P) (T : Finset P) : Finset V :=
  (g.star z).filter fun b => (g.blk b ∩ T.erase z).Nonempty

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_pencil {b : V} : b ∈ g.pencil z T ↔ z ∈ g.blk b ∧ (g.blk b ∩ T.erase z).Nonempty := by
  simp [pencil, mem_star]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem pencil_vis (hz : g.Readable ψ {z}) (hT : g.Readable ψ T) :
    VisIn ψ (g.pencil z T) := by
  have he : g.Readable ψ (T.erase z) := by
    by_cases h : z ∈ T
    · rw [← sdiff_singleton_eq_erase]
      exact Readable.sdiff g hT hz (singleton_subset_iff.mpr h)
    · rwa [erase_eq_of_notMem h]
  intro a b hab
  rw [g.mem_pencil, g.mem_pencil, ← card_pos, ← card_pos, he a b hab, Readable.mem_iff g hz hab]

omit [DecidableRel G.Adj] in
theorem mem_spread {w : P} : w ∈ T.biUnion (g.gamma z) ↔
    w ≠ z ∧ ∃ b ∈ g.pencil z T, w ∈ g.blk b := by
  simp only [mem_biUnion, g.mem_gamma, g.mem_pencil, Finset.Nonempty, mem_inter, mem_erase]
  grind

omit [DecidableRel G.Adj] in
theorem spread_in {v : V} (hv : z ∈ g.blk v) :
    g.blk v ∩ T.biUnion (g.gamma z) =
      if v ∈ g.pencil z T then (g.blk v).erase z else ∅ := by
  ext w
  simp only [mem_inter, g.mem_spread]
  split_ifs with h
  · rw [mem_erase]
    exact ⟨fun hw => ⟨hw.2.1, hw.1⟩, fun hw => ⟨hw.2, hw.1, v, h, hw.2⟩⟩
  · simp only [notMem_empty, iff_false]
    rintro ⟨hw, hne, c, hc, hwc⟩
    exact h ((g.uniq hne hwc (g.mem_pencil.mp hc).1 hw hv) ▸ hc)

theorem spread_out {v : V} (hv : z ∉ g.blk v) :
    g.blk v ∩ T.biUnion (g.gamma z) = g.cover v (nbhd G v ∩ g.pencil z T) ∧
    #(g.blk v ∩ T.biUnion (g.gamma z)) = #(nbhd G v ∩ g.pencil z T) := by
  let F := nbhd G v ∩ g.pencil z T
  have he : g.blk v ∩ T.biUnion (g.gamma z) = g.cover v F := by
    ext w
    simp only [mem_inter, mem_spread, cover, mem_filter]
    constructor
    · rintro ⟨hw, -, b, hb, hw'⟩
      have hne : v ≠ b := by rintro rfl; exact hv (g.mem_pencil.mp hb).1
      have ha := (g.adj_iff v b).mpr ⟨hne, w, mem_inter.mpr ⟨hw, hw'⟩⟩
      exact ⟨hw, b, mem_inter.mpr ⟨(mem_nbhd G).mpr ha, hb⟩, hw'⟩
    · rintro ⟨hw, b, hb, hw'⟩
      exact ⟨hw, by rintro rfl; contradiction, b, (mem_inter.mp hb).2, hw'⟩
  refine ⟨he, ?_⟩
  have he' : g.cover v F = F.biUnion fun b => g.blk v ∩ g.blk b := by
    ext w
    simp only [cover, mem_filter, mem_biUnion, mem_inter]
    grind
  have hd : Set.PairwiseDisjoint (↑F) (fun b => g.blk v ∩ g.blk b) := by
    intro b hb c hc hbc
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hwv, hwb⟩ := mem_inter.mp hw
    have hne : w ≠ z := by rintro rfl; contradiction
    exact hbc (g.uniq hne hwb (g.mem_pencil.mp (mem_inter.mp hb).2).1
      (mem_inter.mp hw').2 (g.mem_pencil.mp (mem_inter.mp hc).2).1)
  rw [he, he', card_biUnion hd]
  refine Eq.trans (sum_congr rfl (g := fun _ => 1) ?_) (by simp [F])
  intro b hb
  have ha := (mem_nbhd G).mp (mem_inter.mp hb).1
  rw [g.card_inter_eq_ite (G.ne_of_adj ha), ite_eq_left ha]

theorem spread (ht : (m - 1)^2 + m^2 + 2 < t)
    (hz : g.Readable ψ {z}) (hT : g.Test ψ T) : g.Test ψ (T.biUnion (g.gamma z)) := by
  intro hψ
  have hv := g.pencil_vis hz (hT hψ).1
  constructor
  · intro a b hab
    by_cases ha : z ∈ g.blk a
    · have hb := (Readable.mem_iff g hz hab).mp ha
      rw [g.spread_in ha, g.spread_in hb]
      simp only [hv a b hab]
      split
      · rw [card_erase_of_mem ha, card_erase_of_mem hb, g.card_blk, g.card_blk]
      · rfl
    · have hb := mt (Readable.mem_iff g hz hab).mpr ha
      rw [(g.spread_out ha).2, (g.spread_out hb).2, hψ a b hab _ hv]
  · intro b hb
    rw [inter_comm]
    by_cases h : z ∈ g.blk b
    · rw [g.spread_in h]
      split
      · rw [← sdiff_singleton_eq_erase]
        exact Readable.sdiff g (g.readable_blk hψ hb) hz (singleton_subset_iff.mpr h)
      · simp [Readable]
    · rw [(g.spread_out h).1]
      apply g.readable_cover hψ hb ((visIn_nbhd hψ hb).inter' hv) _ ht
      rw [← (g.spread_out h).2]
      exact card_le_card inter_subset_left |>.trans (g.card_blk b).le

end WLUpper.Geo.Geom
