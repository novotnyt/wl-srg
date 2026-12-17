import SRGLogUpperBound.Progress.Defs

open Finset

namespace WLUpper

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {O : Type*} [Fintype O] [DecidableEq O]

/-- The hypotheses of the progress lemma (Lemma 3.3). -/
structure ProgressHyp (tests : Setoid V → Finset O → Prop) {Ω : Type*} [Fintype Ω]
    (D : FDist Ω) (ent : Ω → Finset V) (ρ : Ω → O → ℝ) (Γ : Ω → O → Finset O) (Dn : ℕ)
    (R : Finset O) (B η : ℝ) : Prop where
  tests_univ : ∀ ψ, tests ψ univ
  rules : ListRules G tests D ent ρ Γ Dn
  Dn_pos : 0 < Dn
  two_le_B : 2 ≤ B
  eta_pos : 0 < η
  /-- Every tie has weight at least `1/B`. -/
  tie : ∀ (S : Finset V) (x y : V), x ≠ y → crp G S x y → 1 / B ≤ tieWt G tests R S x y
  /-- Positive labels are at least `4B`. -/
  label_large : ∀ ω, 0 < D.w ω → ∀ u, 0 < ρ ω u → 4 * B ≤ ρ ω u
  exp_label : ∀ u ∈ R, 1 ≤ D.exp fun ω => ρ ω u
  exp_label_mul : ∀ u ∈ R, ∀ v, v ≠ u → (D.exp fun ω => ρ ω u * ρ ω v) ≤ B
  exp_label_sq : ∀ u ∈ R, η * (D.exp fun ω => ρ ω u ^ 2) ≤ B
  exp_reach : ∀ u ∈ R, (Dn : ℝ) / B ≤ D.exp fun ω => (((Γ ω u ∩ R).erase u).card : ℝ)
  exp_overlap : ∀ u ∈ R, ∀ v, v ≠ u → (D.exp fun ω => ((Γ ω u ∩ Γ ω v).card : ℝ)) ≤ η * Dn

open Classical in
/-- The relative decrease `δ = 1 - W/W'` of `1/W` for the tie `(x, y)` of `crp G S` on an outcome
with entries `E`; it is `1` if the tie does not survive. -/
noncomputable def decr (tests : Setoid V → Finset O → Prop) (R : Finset O) (S E : Finset V)
    (x y : V) : ℝ :=
  if crp G (S ∪ E) x y then 1 - tieWt G tests R S x y / tieWt G tests R (S ∪ E) x y else 1

variable {G}

namespace ProgressHyp

variable {tests : Setoid V → Finset O → Prop} {Ω : Type*} [Fintype Ω]
    {D : FDist Ω} {ent : Ω → Finset V} {ρ : Ω → O → ℝ} {Γ : Ω → O → Finset O} {Dn : ℕ}
    {R : Finset O} {B η : ℝ} (p : ProgressHyp G tests D ent ρ Γ Dn R B η)
    {S : Finset V} {x y : V}

include p

theorem Bpos : 0 < B := by linarith [p.two_le_B]

theorem bounds (hxy : x ≠ y) (E : Finset V) :
    0 ≤ decr G tests R S E x y ∧ decr G tests R S E x y ≤ 1 := by
  unfold decr
  split_ifs with h
  · have := p.Bpos
    have h' := (show 0 < 1 / B by positivity).trans_le (p.tie _ _ _ hxy h)
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (tieWt_mono p.tests_univ subset_union_left h)
      h'.le), sub_le_self _ (div_nonneg tieWt_nonneg h'.le)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Count a label only when the average over the old list is at most `2B`. -/
private theorem hit (hxy : x ≠ y) {u : O} (hu : u ∈ R) :
    ∃ f : Ω → ℝ, (∀ ω, 0 ≤ f ω ∧ f ω ≤ ρ ω u) ∧ 1 / 2 ≤ D.exp f ∧
      ∀ ω, 0 < D.w ω → crp G (S ∪ ent ω) x y →
        listWeight G tests S x y u * f ω ≤
          4 * B * (listWeight G tests (S ∪ ent ω) x y u - listWeight G tests S x y u) := by
  classical
  have hb := p.Bpos
  rcases (wt_nonneg (G := G) (tests := tests) (S := S) (x := x) (y := y) (u := u)).eq_or_lt
    with he | hp
  · refine ⟨fun ω => ρ ω u, fun ω => ⟨p.rules.nonneg _ _, le_rfl⟩,
      le_trans (by norm_num) (p.exp_label u hu), fun ω _ _ => ?_⟩
    rw [← he, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) wt_nonneg
  obtain ⟨L, hl, hL, he⟩ := exists_list_of_wt_pos hp
  have hc : (0 : ℝ) < #L := by exact_mod_cast hL
  let f (ω : Ω) := if (∑ v ∈ L, ρ ω v) ≤ 2 * B * #L then ρ ω u else 0
  refine ⟨f, fun ω => by unfold f; split <;> simp [p.rules.nonneg], ?_, ?_⟩
  · have h1 : (2 * B * #L) * D.exp (fun ω => ρ ω u) ≤
        (2 * B * #L) * D.exp f + ∑ v ∈ L, D.exp (fun ω => ρ ω u * ρ ω v) := by
      rw [← D.exp_mul_left, ← D.exp_mul_left, ← D.exp_sum, ← D.exp_add]
      apply D.exp_mono
      intro ω _
      rw [← mul_sum]
      have h := p.rules.nonneg ω u
      unfold f
      split
      · exact le_add_of_nonneg_right (mul_nonneg h (sum_nonneg fun v _ => p.rules.nonneg _ _))
      · rw [mul_zero, zero_add, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) h
    have h2 : (∑ v ∈ L, D.exp (fun ω => ρ ω u * ρ ω v)) ≤ (#L : ℝ) * B := by
      simpa using sum_le_sum (s := L) (fun v hv =>
        p.exp_label_mul u hu v (by rintro rfl; exact hl.1 hv))
    apply le_of_mul_le_mul_left _ (show 0 < 2 * B * (#L : ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_left (p.exp_label u hu)
      (show 0 ≤ 2 * B * (#L : ℝ) by positivity)]
  · intro ω hω hs
    have h0 := mul_nonneg (show 0 ≤ 4 * B by positivity)
      (sub_nonneg.mpr (wt_mono (u := u) p.tests_univ subset_union_left hs))
    unfold f
    split_ifs with h
    · rcases (p.rules.nonneg ω u).eq_or_lt with hz | hz
      · rwa [← hz, mul_zero]
      let T := L.filter fun v => ρ ω v = ρ ω u
      have ht := p.rules.restrict ω hω S x y hxy hs u L hl hz
      have ht' : (0 : ℝ) < #T := by exact_mod_cast ht.card_pos p.tests_univ hs
      have h3 : (#T : ℝ) * ρ ω u ≤ 2 * B * #L := by
        calc
          _ = ∑ v ∈ T, ρ ω u := by simp
          _ = ∑ v ∈ T, ρ ω v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
          _ ≤ ∑ v ∈ L, ρ ω v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => p.rules.nonneg _ _)
          _ ≤ _ := h
      have h4 : listWeight G tests S x y u * ρ ω u ≤ 2 * B * listWeight G tests (S ∪ ent ω) x y u := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_div_card_le_wt p.tests_univ hs ht)
          (by positivity : 0 ≤ 2 * B))
        rw [he]
        change 1 / (#L : ℝ) * ρ ω u ≤ 2 * B * (1 / (#T : ℝ))
        field_simp
        linarith
      linarith [mul_le_mul_of_nonneg_left (p.label_large ω hω u hz) hp.le]
    · rwa [mul_zero]

private theorem moment {A : Finset O} (hA : A ⊆ R) (b : O → ℝ)
    (hb : ∀ u, 0 ≤ b u) (hs : ∑ u ∈ A, b u ≤ 1) (hl : ∀ u ∈ A, b u ≤ 4 * B^2 * η)
    (f : O → Ω → ℝ) (hf : ∀ u ∈ A, ∀ ω, 0 ≤ f u ω ∧ f u ω ≤ ρ ω u) :
    D.exp (fun ω => (∑ u ∈ A, b u * f u ω) ^ 2) ≤ (∑ u ∈ A, b u) * (5 * B^3) := by
  have hB := p.Bpos
  have h1 (u) (hu : u ∈ A) (v) (hv : v ∈ A) :
      b v * D.exp (fun ω => f u ω * f v ω) ≤ b v * B + if v = u then 4 * B^3 else 0 := by
    refine le_trans (mul_le_mul_of_nonneg_left (D.exp_mono (g := fun ω => ρ ω u * ρ ω v)
      fun ω _ => mul_le_mul (hf u hu ω).2 (hf v hv ω).2 (hf v hv ω).1
        (p.rules.nonneg _ _)) (hb v)) ?_
    split_ifs with he
    · subst v
      simp only [← sq]
      have h := mul_le_mul_of_nonneg_left (p.exp_label_sq u (hA hu))
        (show 0 ≤ 4 * B^2 by positivity)
      have h' := mul_le_mul_of_nonneg_right (hl u hu)
        (D.exp_nonneg (f := fun ω => ρ ω u ^ 2) fun _ _ => sq_nonneg _)
      linarith [mul_nonneg (hb u) hB.le]
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (p.exp_label_mul u (hA hu) v he) (hb v)
  have he (ω : Ω) : (∑ u ∈ A, b u * f u ω) ^ 2 =
      ∑ u ∈ A, b u * ∑ v ∈ A, b v * (f u ω * f v ω) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he, D.exp_sum, D.exp_mul_left]
  rw [sum_mul]
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hb u)
  simp_rw [D.exp_sum, D.exp_mul_left]
  refine (sum_le_sum (h1 u hu)).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_ite_eq', ite_eq_left hu]
  have hb' := p.two_le_B
  nlinarith [mul_le_mul_of_nonneg_right hs hB.le, one_le_pow₀ (show 1 ≤ B by linarith) (n := 2),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (show 1 ≤ B by linarith) (n := 2)) hB.le]

private theorem light (hxy : x ≠ y) (hs : crp G S x y) (A : Finset O) (hA : A ⊆ R)
    (b : O → ℝ) (he : ∀ u, b u = listWeight G tests S x y u / tieWt G tests R S x y)
    (hb : ∀ u, 0 ≤ b u) (hsum : ∑ u ∈ A, b u ≤ 1) (hl : ∀ u ∈ A, b u ≤ 4 * B^2 * η) :
    ∑ u ∈ A, b u ≤ (16 * B + 20 * B^3) *
      D.exp (fun ω => decr G tests R S (ent ω) x y) := by
  classical
  have hB := p.Bpos
  let W := tieWt G tests R S x y
  have hw : 0 < W := lt_of_lt_of_le (by positivity) (p.tie S x y hxy hs)
  choose! f hf hmean hstep using fun u hu => p.hit (S := S) hxy (u := u) hu
  let Z (ω : Ω) := ∑ u ∈ A, b u * f u ω
  let δ (ω : Ω) := decr G tests R S (ent ω) x y
  have h1 : (∑ u ∈ A, b u) * (1 / 2) ≤ D.exp Z := by
    unfold Z
    simp_rw [D.exp_sum, D.exp_mul_left, sum_mul]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hmean u (hA hu)) (hb u)
  have h2 := p.moment hA b hb hsum hl f (fun u hu => hf u (hA hu))
  have h3 (ω) (hω : 0 < D.w ω) : Z ω * (1 - δ ω) ≤ 4 * B * δ ω := by
    unfold δ decr
    split_ifs with h
    · let W' := tieWt G tests R (S ∪ ent ω) x y
      have hw' : 0 < W' := hw.trans_le (tieWt_mono p.tests_univ subset_union_left h)
      have hh : Z ω * W ≤ 4 * B * (W' - W) := by
        unfold Z
        rw [sum_mul]
        have hle (u : O) (hu : u ∈ A) :
            b u * f u ω * W ≤ 4 * B *
              (listWeight G tests (S ∪ ent ω) x y u - listWeight G tests S x y u) := by
          rw [he, mul_right_comm, div_mul_cancel₀ _ hw.ne']
          exact hstep u (hA hu) ω hω h
        refine (sum_le_sum hle).trans ?_
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold W' W tieWt
        rw [← sum_sub_distrib]
        exact sum_le_sum_of_subset_of_nonneg hA (fun u _ _ =>
          sub_nonneg.mpr (wt_mono p.tests_univ subset_union_left h))
      change Z ω * (1 - (1 - W / W')) ≤ 4 * B * (1 - W / W')
      field_simp
      linarith
    · simp [hB.le]
  let K := 5 * B^3
  have hk : 0 < K := by unfold K; positivity
  have h4 : 4 * K * D.exp Z ≤ 4 * K * (4 * B + K) * D.exp δ + D.exp (fun ω => Z ω ^ 2) := by
    rw [← D.exp_mul_left, ← D.exp_mul_left, ← D.exp_add]
    refine D.exp_mono fun ω hω => ?_
    have hd : 0 ≤ δ ω ∧ δ ω ≤ 1 := p.bounds (S := S) hxy (ent ω)
    have hdd := mul_nonneg (sq_nonneg K) (mul_nonneg hd.1 (sub_nonneg.mpr hd.2))
    linarith [sq_nonneg (Z ω - 2 * K * δ ω), mul_le_mul_of_nonneg_left (h3 ω hω) hk.le]
  change D.exp (fun ω => Z ω ^ 2) ≤ (∑ u ∈ A, b u) * K at h2
  change _ ≤ _ * D.exp δ
  apply le_of_mul_le_mul_left _ hk
  unfold K at *
  linarith [mul_le_mul_of_nonneg_left h1 hk.le]

/-- The expected loss from excluding the neighbours of a short list. -/
private theorem reach {u : O} (hu : u ∈ R) {T : Finset O} (ht : u ∉ T)
    (hc : 2 * B * η * #T ≤ 1) :
    (Dn : ℝ) / (2 * B) ≤ D.exp (fun ω => (#(((Γ ω u ∩ R).erase u) \ T.biUnion (Γ ω)) : ℝ)) := by
  have hb := p.Bpos
  have h : (Dn : ℝ) / B ≤ D.exp (fun ω => (#(((Γ ω u ∩ R).erase u) \ T.biUnion (Γ ω)) : ℝ)) +
      ∑ v ∈ T, D.exp (fun ω => (#(Γ ω u ∩ Γ ω v) : ℝ)) := by
    refine (p.exp_reach u hu).trans ?_
    rw [← D.exp_sum, ← D.exp_add]
    refine D.exp_mono fun ω _ => ?_
    norm_cast
    let A := (Γ ω u ∩ R).erase u
    have hs : A ∩ T.biUnion (Γ ω) ⊆ T.biUnion (fun v => Γ ω u ∩ Γ ω v) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hw2
      exact mem_biUnion.mpr ⟨v, hv, mem_inter.mpr
        ⟨(mem_inter.mp (mem_erase.mp hw1).2).1, hwv⟩⟩
    exact (card_sdiff_add_card_inter A (T.biUnion (Γ ω))).symm.le.trans
      (Nat.add_le_add_left ((card_le_card hs).trans card_biUnion_le) _)
  have he : (∑ v ∈ T, D.exp (fun ω => (#(Γ ω u ∩ Γ ω v) : ℝ))) ≤ (#T : ℝ) * (η * Dn) := by
    simpa using sum_le_sum (s := T) (fun v hv =>
      p.exp_overlap u hu v (by rintro rfl; exact ht hv))
  have hl : (#T : ℝ) * (η * Dn) ≤ (Dn : ℝ) / (2 * B) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) Dn)]
  rw [show (Dn : ℝ) / B = 2 * ((Dn : ℝ) / (2 * B)) by ring] at h
  linarith

private theorem pass {u w : O} {L : Finset O} (hxy : x ≠ y) (hl : IsList G tests S x y u L)
    (he : listWeight G tests S x y u = 1 / (#L : ℝ)) {ω} (hω : 0 < D.w ω)
    (hs : crp G (S ∪ ent ω) x y) (hw : w ∈ Γ ω u) (hn : w ∉ L.biUnion (Γ ω)) :
    listWeight G tests S x y u / Dn ≤ listWeight G tests (S ∪ ent ω) x y w := by
  have h := p.rules.transfer ω hω S x y hxy hs u L hl w hw hn
  have hi : #(L.biUnion (Γ ω)) ≤ #L * Dn := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := L) fun v _ => p.rules.card_le ω v
  rw [he, show 1 / (#L : ℝ) / Dn = 1 / ((#L : ℝ) * Dn) by ring]
  exact (one_div_le_one_div_of_le (by exact_mod_cast h.card_pos p.tests_univ hs)
    (by exact_mod_cast hi)).trans (one_div_card_le_wt p.tests_univ hs h)

private theorem heavy (hxy : x ≠ y) (hs : crp G S x y) (H : Finset O) (hH : H ⊆ R)
    (b : O → ℝ) (he : ∀ u, b u = listWeight G tests S x y u / tieWt G tests R S x y)
    (hb : ∀ u, 0 ≤ b u) (hsum : ∑ u ∈ H, b u ≤ 1) (hl : ∀ u ∈ H, 4 * B^2 * η < b u) :
    (1 + 1 / (2 * B)) * (∑ u ∈ H, b u) ≤
      1 + 2 * D.exp (fun ω => decr G tests R S (ent ω) x y) := by
  classical
  have hB := p.Bpos
  have hη := p.eta_pos
  have hd : (0 : ℝ) < Dn := by exact_mod_cast p.Dn_pos
  let W := tieWt G tests R S x y
  have hw : 0 < W := lt_of_lt_of_le (by positivity) (p.tie S x y hxy hs)
  have he' (u : O) : b u * W = listWeight G tests S x y u := by rw [he, div_mul_cancel₀ _ hw.ne']
  have hp (u) (hu : u ∈ H) : 0 < listWeight G tests S x y u := by
    rw [← he']
    exact mul_pos (lt_trans (by positivity) (hl _ hu)) hw
  choose! L hL hLp hLe using fun u hu => exists_list_of_wt_pos (hp u hu)
  let T (u) := L u ∪ H.erase u
  let F (ω : Ω) (u : O) := (Γ ω u ∩ R).erase u \ (T u).biUnion (Γ ω)
  have hF (u) (hu : u ∈ H) : (Dn : ℝ) / (2 * B) ≤ D.exp (fun ω => (#(F ω u) : ℝ)) := by
    refine p.reach (hH hu) (T := T u) (by simp [T, (hL u hu).1]) ?_
    have h1 : 4 * B * η * #H ≤ 1 := by
      have hh : ∑ _u ∈ H, 4 * B * η ≤ ∑ u ∈ H, b u := by
        refine sum_le_sum fun u hu => le_trans ?_ (hl u hu).le
        have := p.two_le_B
        exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le
      simpa [mul_comm] using hh.trans hsum
    have h2 : 4 * B * η * #(L u) ≤ 1 := by
      have h := mul_le_mul (hl _ hu).le (p.tie S x y hxy hs) (by positivity) (hb u)
      rw [he', hLe _ hu, le_div_iff₀ (by exact_mod_cast hLp u hu)] at h
      rw [show 4 * B^2 * η * (1 / B) = 4 * B * η by field_simp] at h
      exact h
    have hc : (#(T u) : ℝ) ≤ #(L u) + (#H : ℝ) := by
      exact_mod_cast (card_union_le (L u) (H.erase u)).trans
        (Nat.add_le_add_left (card_le_card (erase_subset _ _)) _)
    linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * B * η by positivity)]
  let g (ω) (u) := b u + (#(F ω u) : ℝ) * (b u / Dn)
  have h1 : (1 + 1 / (2 * B)) * (∑ u ∈ H, b u) ≤ D.exp (fun ω => ∑ u ∈ H, g ω u) := by
    rw [mul_sum, D.exp_sum]
    refine sum_le_sum fun u hu => ?_
    unfold g
    rw [D.exp_add, D.exp_const, D.exp_mul_right]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hF u hu)
      (div_nonneg (hb u) hd.le)))
    exact le_of_eq (by field_simp)
  refine h1.trans ?_
  rw [← D.exp_mul_left, ← D.exp_const 1, ← D.exp_add]
  refine D.exp_mono fun ω hω => ?_
  have h2 : ∑ u ∈ H, g ω u ≤ 2 := by
    refine le_trans ?_ (show 2 * (∑ u ∈ H, b u) ≤ 2 by linarith)
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have hc : (#(F ω u) : ℝ) ≤ Dn := by
      exact_mod_cast (card_le_card (show F ω u ⊆ Γ ω u from fun _ h =>
        (mem_inter.mp (mem_erase.mp (mem_sdiff.mp h).1).2).1)).trans (p.rules.card_le ω u)
    have h := mul_le_mul_of_nonneg_right hc (div_nonneg (hb u) hd.le)
    rw [mul_div_cancel₀ _ hd.ne'] at h
    unfold g
    linarith
  unfold decr
  split_ifs with h
  · let A (u : O) := insert u (F ω u)
    have hexc (u v w : O) (hv : v ∈ H) (hne : v ≠ u) (hw : w ∈ F ω u) :
        w ∉ A v := by
      intro hw'
      have hi := (mem_inter.mp (mem_erase.mp (mem_sdiff.mp hw).1).2).1
      refine (mem_sdiff.mp hw).2 (mem_biUnion.mpr
        ⟨v, mem_union_right _ (mem_erase.mpr ⟨hne, hv⟩), ?_⟩)
      rcases mem_insert.mp hw' with rfl | hwv
      · exact p.rules.self_mem _ _ ⟨u, p.rules.symm _ _ _ hi⟩
      · exact (mem_inter.mp (mem_erase.mp (mem_sdiff.mp hwv).1).2).1
    have hdis : Set.PairwiseDisjoint (↑H) A := by
      intro u hu v hv huv
      apply disjoint_left.mpr
      intro w hw hw'
      rcases mem_insert.mp hw with rfl | hwu
      · rcases mem_insert.mp hw' with rfl | hwv
        · exact huv rfl
        · exact hexc v w w hu huv hwv (mem_insert_self _ _)
      · exact hexc u v w hv huv.symm hwu hw'
    let W' := tieWt G tests R (S ∪ ent ω) x y
    have hw' : 0 < W' := hw.trans_le (tieWt_mono p.tests_univ subset_union_left h)
    have h3 : (∑ u ∈ H, g ω u) * W ≤ W' := by
      have hsub : H.biUnion A ⊆ R := by
        intro w hw
        obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hH hu
        · exact (mem_inter.mp (mem_erase.mp (mem_sdiff.mp hw).1).2).2
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
        (f := listWeight G tests (S ∪ ent ω) x y) (fun _ _ _ => wt_nonneg))
      rw [sum_biUnion hdis, sum_mul]
      refine sum_le_sum fun u hu => ?_
      have hn : u ∉ F ω u := by simp [F]
      unfold g A
      rw [sum_insert hn, add_mul, he', mul_assoc, div_mul_eq_mul_div, he']
      refine add_le_add (wt_mono p.tests_univ subset_union_left h) ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun w hw => p.pass hxy (hL u hu) (hLe u hu) hω h
        (mem_inter.mp (mem_erase.mp (mem_sdiff.mp hw).1).2).1 ?_
      intro hmem
      obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hmem
      exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨v, mem_union_left _ hv, hwv⟩)
    have h4 : 0 ≤ 1 - W / W' := sub_nonneg.mpr (div_le_one_of_le₀
      (tieWt_mono p.tests_univ subset_union_left h) hw'.le)
    have h5 : (∑ u ∈ H, g ω u) * (W / W') ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hw', one_mul]
      exact h3
    change _ ≤ 1 + 2 * (1 - W / W')
    linarith [mul_le_mul_of_nonneg_right h2 h4]
  · linarith

/-- Lemma 3.3 of `wl-srg-version5.tex` (`lem:progress`). The expected relative
decrease of the reciprocal weight is bounded below independently of the tie. -/
theorem progress_lemma (hxy : x ≠ y) (hs : crp G S x y) :
    1 / (64 * B ^ 4) ≤ D.exp fun ω => decr G tests R S (ent ω) x y := by
  classical
  have hB := p.Bpos
  have hw : 0 < tieWt G tests R S x y := lt_of_lt_of_le (by positivity) (p.tie S x y hxy hs)
  let b (u : O) := listWeight G tests S x y u / tieWt G tests R S x y
  let A := R.filter fun u => b u ≤ 4 * B^2 * η
  let H := R.filter fun u => ¬ b u ≤ 4 * B^2 * η
  have hb (u) : 0 ≤ b u := div_nonneg wt_nonneg hw.le
  have hs₁ : ∑ u ∈ R, b u = 1 := by unfold b; rw [← sum_div]; exact div_self hw.ne'
  have hs₂ (T : Finset O) (ht : T ⊆ R) : ∑ u ∈ T, b u ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg ht (fun u _ _ => hb u)).trans hs₁.le
  have he : ∑ u ∈ A, b u + ∑ u ∈ H, b u = 1 :=
    (sum_filter_add_sum_filter_not R _ b).trans hs₁
  have ha := p.light hxy hs A (filter_subset _ _) b (fun _ => rfl) hb
    (hs₂ A (filter_subset _ _)) (fun _ hu => (mem_filter.mp hu).2)
  have hh := p.heavy hxy hs H (filter_subset _ _) b (fun _ => rfl) hb
    (hs₂ H (filter_subset _ _)) (fun _ hu => lt_of_not_ge (mem_filter.mp hu).2)
  let E := D.exp fun ω => decr G tests R S (ent ω) x y
  have hE : 0 ≤ E := D.exp_nonneg fun ω _ => (p.bounds hxy _).1
  have h₁ : (2 * B + 1) * (∑ u ∈ H, b u) ≤ 2 * B * (1 + 2 * E) := by
    have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * B by positivity)
    rw [← mul_assoc, show 2 * B * (1 + 1 / (2 * B)) = 2 * B + 1 by field_simp] at this
    exact this
  have h₂ : 4 * B + (2 * B + 1) * (16 * B + 20 * B^3) ≤ 64 * B ^ 4 := by
    have h := p.two_le_B
    nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hB.le 3),
      mul_le_mul_of_nonneg_right h (sq_nonneg B), mul_le_mul_of_nonneg_right h hB.le]
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ E * _
  linarith [mul_le_mul_of_nonneg_right h₂ hE,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * B + 1 by positivity),
    congrArg (fun z : ℝ => (2 * B + 1) * z) he]

end ProgressHyp

end WLUpper
