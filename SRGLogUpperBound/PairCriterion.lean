import SRGLogUpperBound.Progress.Corollary
import SRGLogUpperBound.Params

/-! # The pair criterion of Section 5.1 in `wl-srg-version5.tex` -/

open Finset

namespace WLUpper
open Geo

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n d ℓ μ : ℕ}

/-! ### Densities and the pair criterion (Section 5.1) -/

variable (G) in
/-- The neighbour average `(P f)_x = (1/d) ∑_{z ∈ N(x)} f_z`. -/
noncomputable def nbAvg (d : ℕ) (f : V → ℝ) (x : V) : ℝ := (∑ z ∈ nbhd G x, f z) / d

variable (G) in
/-- The trial `(D, ent)` *supplies* `f`: on every outcome, `f` is constant on the classes of
`crp G (ent ω)`, hence on the classes of every stable partition in which the entries of the trial
are singletons. -/
def Supplies {Ω : Type*} [Fintype Ω] (D : FDist Ω) (ent : Ω → Finset V) (f : Ω → V → ℝ) :
    Prop :=
  ∀ ω, 0 < D.w ω → ∀ v w, crp G (ent ω) v w → f ω v = f ω w

namespace PairCrit

omit [DecidableEq V] in
theorem visIn_univ (ψ : Setoid V) : VisIn ψ (univ : Finset V) := fun _ _ _ => by simp

/-! ### Neighbour sums and neighbour averages -/


/-- Double counting: `∑_{u ∈ s} ∑_{z ∈ N(u)} φ z = ∑_z φ z |N(z) ∩ s|`. -/
theorem sum_sum_nbhd (s : Finset V) (φ : V → ℝ) :
    ∑ u ∈ s, ∑ z ∈ nbhd G u, φ z = ∑ z, φ z * #(nbhd G z ∩ s) := by
  classical
  simp_rw [nbhd, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [show s.filter (fun u => G.Adj u z) = univ.filter (G.Adj z) ∩ s by
    ext u; simp [G.adj_comm, and_comm]]

/-- If `φ` is constant on the classes of a stable partition, then equally coloured vertices have
equal neighbour sums of `φ`. -/
theorem sum_nbhd_eq_of_stable {ψ : Setoid V} (hψ : IsStable G ψ) {φ : V → ℝ}
    (hφ : ∀ a b, ψ a b → φ a = φ b) {u v : V} (huv : ψ u v) :
    ∑ z ∈ nbhd G u, φ z = ∑ z ∈ nbhd G v, φ z := by
  have key : ∀ x, ∑ z ∈ nbhd G x, φ z =
      ∑ t ∈ univ.image φ, t * #(nbhd G x ∩ univ.filter (φ · = t)) := by
    intro x
    rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ.image φ)
      (fun z _ => mem_image_of_mem φ (mem_univ z))]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (fun z hz => (mem_filter.1 hz).2), sum_const, nsmul_eq_mul, mul_comm]
    rw [show (nbhd G x).filter (φ · = t) = nbhd G x ∩ univ.filter (φ · = t) by
      ext z; simp]
  rw [key u, key v]
  refine sum_congr rfl fun t _ => ?_
  rw [hψ u v huv _ fun a b hab => by simp [hφ a b hab]]

/-- The neighbour average of a function that is constant on the classes of `crp G E` is
constant on these classes. -/
theorem nbAvg_eq_of_crp {E : Finset V} {φ : V → ℝ} (hφ : ∀ a b, crp G E a b → φ a = φ b)
    {u v : V} (huv : crp G E u v) : nbAvg G d φ u = nbAvg G d φ v := by
  unfold nbAvg
  rw [sum_nbhd_eq_of_stable (isStable_crp E) hφ huv]


theorem sum_nbAvg (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (φ : V → ℝ) :
    ∑ u, nbAvg G d φ u = ∑ v, φ v := by
  classical
  unfold nbAvg
  rw [← sum_div, sum_sum_nbhd]
  simp_rw [inter_univ, card_nbhd h]
  rw [← sum_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp


theorem sum_nbhd_nbAvg (φ : V → ℝ) (u : V) :
    ∑ w ∈ nbhd G u, nbAvg G d φ w = (∑ v, φ v * #(nbhd G v ∩ nbhd G u)) / d := by
  classical
  unfold nbAvg
  rw [← sum_div, sum_sum_nbhd]


omit [DecidableEq V] in
theorem nbAvg_nonneg {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v) (u : V) : 0 ≤ nbAvg G d φ u :=
  div_nonneg (sum_nonneg fun z _ => hφ z) (Nat.cast_nonneg d)


omit [DecidableEq V] in
theorem nbAvg_le {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v) (hs : ∑ v, φ v = n) (u : V) :
    nbAvg G d φ u ≤ n / d :=
  div_le_div_of_nonneg_right (hs ▸ sum_le_univ_sum_of_nonneg hφ) (Nat.cast_nonneg d)


omit [DecidableEq V] in
/-- Positive neighbour averages are large: at least `f_w / d` for a neighbour `w` with
`f_w > 0`. -/
theorem le_nbAvg_of_pos {c : ℝ} (hd : 0 < d) {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v)
    (hl : ∀ x, 0 < φ x → c * d ≤ φ x) {u : V} (hu : 0 < nbAvg G d φ u) :
    c ≤ nbAvg G d φ u := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold nbAvg at hu ⊢
  have hpos : 0 < ∑ z ∈ nbhd G u, φ z := (div_pos_iff_of_pos_right hd').1 hu
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ nbhd G u, 0 < φ z := by
    by_contra hc
    push Not at hc
    linarith [sum_nonpos hc]
  rw [le_div_iff₀ hd']
  exact (hl z hz').trans (single_le_sum (fun v _ => hφ v) hz)


omit [DecidableEq V] in
theorem mul_le_sq {c : ℝ} (hd : 0 < d) {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v)
    (hl : ∀ x, 0 < φ x → c * d ≤ φ x) (u : V) :
    c * nbAvg G d φ u ≤ nbAvg G d φ u ^ 2 := by
  rcases (nbAvg_nonneg (G := G) (d := d) hφ u).lt_or_eq with hu | hu
  · have := le_nbAvg_of_pos hd hφ hl hu
    nlinarith
  · rw [← hu]; simp


/-- Every neighbour `v` of `u` has `λ` common neighbours with `u`: `λ g_u ≤ ∑_{w ∈ N(u)} g_w`. -/
theorem lam_mul_le (h : G.IsSRGWith n d ℓ μ) {φ : V → ℝ} (hφ : ∀ v, 0 ≤ φ v) (u : V) :
    ℓ * nbAvg G d φ u ≤ ∑ w ∈ nbhd G u, nbAvg G d φ w := by
  rw [sum_nbhd_nbAvg]
  unfold nbAvg
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  rw [mul_sum]
  calc ∑ z ∈ nbhd G u, (ℓ : ℝ) * φ z
      ≤ ∑ z ∈ nbhd G u, φ z * #(nbhd G z ∩ nbhd G u) := sum_le_sum fun z hz => by
        rw [card_inter_of_adj h ((mem_nbhd G).1 hz).symm, mul_comm]
    _ ≤ ∑ z, φ z * #(nbhd G z ∩ nbhd G u) :=
        sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hφ z) (Nat.cast_nonneg _)

/-- Vertices outside `N(x)` have at least `μ` common neighbours with `x`:
`μ n / d - μ g_x ≤ ∑_{u ∈ N(x)} g_u`. -/
theorem mu_mul_le (h : G.IsSRGWith n d ℓ μ) (hμd : μ ≤ d) (hd : 0 < d) {φ : V → ℝ}
    (hφ : ∀ v, 0 ≤ φ v) (hs : ∑ v, φ v = n) (x : V) :
    μ * n / d - μ * nbAvg G d φ x ≤ ∑ w ∈ nbhd G x, nbAvg G d φ w := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_nbhd_nbAvg]
  unfold nbAvg
  have e : (μ : ℝ) * n / d - μ * ((∑ z ∈ nbhd G x, φ z) / d) =
      (μ * ∑ z ∈ univ \ nbhd G x, φ z) / d := by
    rw [← hs, ← sum_sdiff (subset_univ (nbhd G x))]
    field_simp
    ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  rw [mul_sum]
  calc ∑ z ∈ univ \ nbhd G x, (μ : ℝ) * φ z
      ≤ ∑ z ∈ univ \ nbhd G x, φ z * #(nbhd G z ∩ nbhd G x) := sum_le_sum fun z hz => by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hφ z)
        have hzx : ¬ G.Adj x z := by simpa using hz
        by_cases hxz : z = x
        · rw [hxz, inter_self, card_nbhd h]; exact_mod_cast hμd
        · rw [card_inter_of_not_adj h hxz fun ha => hzx ha.symm]
    _ ≤ ∑ z, φ z * #(nbhd G z ∩ nbhd G x) :=
        sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hφ z) (Nat.cast_nonneg _)

/-! ### Parameters -/

/-- `n μ ≤ 2 d²` (from (2.1), as `μ ≤ d`). -/
theorem n_mu_le (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ ≤ d) :
    (n : ℝ) * μ ≤ 2 * d ^ 2 := by
  have hp := h.param_eq_real hG hμ
  have h1 : (μ : ℝ) ≤ d := by exact_mod_cast hμd
  have h2 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  nlinarith

/-- `d² - d λ - d ≤ n μ` (from (2.1)). -/
theorem n_mu_ge (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) :
    (d : ℝ) ^ 2 - d * ℓ - d ≤ n * μ := by
  have hp := h.param_eq_real hG hμ
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  nlinarith

/-! ### The random density -/

variable {Ω : Type} [Fintype Ω]

variable (G) in
/-- The standing hypotheses on the random density in the proof of Proposition 5.2 (the density is
taken nonnegative on every outcome, also on outcomes of weight zero). -/
structure Dens (n d : ℕ) (Q : ℝ) (D : FDist Ω) (f : Ω → V → ℝ) : Prop where
  nonneg : ∀ ω v, 0 ≤ f ω v
  sum_eq : ∀ ω, 0 < D.w ω → ∑ v, f ω v = n
  large : ∀ ω, 0 < D.w ω → ∀ x, 0 < f ω x → 256 * Q * d ≤ f ω x
  pair : ∀ x y, x ≠ y → D.exp (fun ω => nbAvg G d (f ω) x * nbAvg G d (f ω) y) ≤ Q

section Dens

variable {D : FDist Ω} {f : Ω → V → ℝ} {Q : ℝ}

omit [DecidableEq V] in
theorem Dens.exp_nonneg (hf : Dens G n d Q D f) (u : V) :
    0 ≤ D.exp fun ω => nbAvg G d (f ω) u :=
  D.exp_nonneg fun ω _ => nbAvg_nonneg (hf.nonneg ω) u

/-- `E g_u ≤ 2Q`, from `∑_{y ≠ u} g_u g_y = g_u (n - g_u) ≥ n g_u / 2` (bounds (5.2)). -/
theorem Dens.exp_le (h : G.IsSRGWith n d ℓ μ) (hd : 2 ≤ d) (hQ : 0 ≤ Q)
    (hf : Dens G n d Q D f) (u : V) : (D.exp fun ω => nbAvg G d (f ω) u) ≤ 2 * Q := by
  have hn : (0 : ℝ) < n := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
    rw [h.card] at this
    exact_mod_cast this
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hstep : ∀ ω, 0 < D.w ω → (n : ℝ) / 2 * nbAvg G d (f ω) u ≤
      ∑ y ∈ univ.erase u, nbAvg G d (f ω) u * nbAvg G d (f ω) y := by
    intro ω hω
    rw [← mul_sum, sum_erase_eq_sub (mem_univ u), sum_nbAvg h (by omega), hf.sum_eq ω hω]
    have h0 := nbAvg_nonneg (G := G) (d := d) (hf.nonneg ω) u
    have h1 := nbAvg_le (G := G) (d := d) (hf.nonneg ω) (hf.sum_eq ω hω) u
    have h2 : (n : ℝ) / d ≤ n / 2 := div_le_div_of_nonneg_left hn.le (by norm_num) hd'
    nlinarith
  have hE := D.exp_mono hstep
  rw [FDist.exp_mul_left, FDist.exp_sum] at hE
  have hsum : ∑ y ∈ univ.erase u,
      (D.exp fun ω => nbAvg G d (f ω) u * nbAvg G d (f ω) y) ≤ n * Q := by
    calc _ ≤ ∑ y ∈ univ.erase u, Q :=
          sum_le_sum fun y hy => hf.pair u y (ne_of_mem_erase hy).symm
      _ = #(univ.erase u) * Q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * Q := by
        refine mul_le_mul_of_nonneg_right ?_ hQ
        have := card_erase_le (s := (univ : Finset V)) (a := u)
        rw [card_univ, h.card] at this
        exact_mod_cast this
  by_contra hc
  push Not at hc
  nlinarith

/-- `λ E g_u² ≤ d Q` (bounds (5.2)). -/
theorem Dens.lam_exp_sq_le (h : G.IsSRGWith n d ℓ μ) (hf : Dens G n d Q D f) (u : V) :
    ℓ * (D.exp fun ω => nbAvg G d (f ω) u ^ 2) ≤ d * Q := by
  have hstep : ∀ ω, 0 < D.w ω → (ℓ : ℝ) * nbAvg G d (f ω) u ^ 2 ≤
      ∑ w ∈ nbhd G u, nbAvg G d (f ω) u * nbAvg G d (f ω) w := by
    intro ω _
    rw [← mul_sum]
    have h0 := nbAvg_nonneg (G := G) (d := d) (hf.nonneg ω) u
    have h1 := lam_mul_le h (hf.nonneg ω) u
    nlinarith
  have hE := D.exp_mono hstep
  rw [FDist.exp_mul_left, FDist.exp_sum] at hE
  refine hE.trans ?_
  calc _ ≤ ∑ w ∈ nbhd G u, Q :=
        sum_le_sum fun w hw => hf.pair u w (G.ne_of_adj ((mem_nbhd G).1 hw))
    _ = d * Q := by rw [sum_const, card_nbhd h, nsmul_eq_mul]

omit [DecidableEq V] in
/-- `256 Q E g_u ≤ E g_u²` (bounds (5.2)). -/
theorem Dens.exp_le_exp_sq (hd : 0 < d) (hf : Dens G n d Q D f) (u : V) :
    256 * Q * (D.exp fun ω => nbAvg G d (f ω) u) ≤ D.exp fun ω => nbAvg G d (f ω) u ^ 2 := by
  rw [← FDist.exp_mul_left]
  exact D.exp_mono fun ω hω => mul_le_sq hd (hf.nonneg ω) (hf.large ω hω) u

omit [DecidableEq V] in
/-- `p E g_u² ≤ E g_u` (bounds (5.2)). -/
theorem Dens.exp_sq_le (hf : Dens G n d Q D f) (u : V) :
    (D.exp fun ω => nbAvg G d (f ω) u ^ 2) ≤ n / d * D.exp fun ω => nbAvg G d (f ω) u := by
  rw [← FDist.exp_mul_left]
  refine D.exp_mono fun ω hω => ?_
  have h0 := nbAvg_nonneg (G := G) (d := d) (hf.nonneg ω) u
  have h1 := nbAvg_le (G := G) (d := d) (hf.nonneg ω) (hf.sum_eq ω hω) u
  nlinarith

/-- `⟨E g⟩ = 1`. -/
theorem Dens.sum_exp (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hf : Dens G n d Q D f) :
    ∑ u, (D.exp fun ω => nbAvg G d (f ω) u) = n := by
  rw [← FDist.exp_sum]
  have : (D.exp fun ω => ∑ u, nbAvg G d (f ω) u) = D.exp fun _ => (n : ℝ) :=
    D.exp_congr fun ω hω => by rw [sum_nbAvg h hd, hf.sum_eq ω hω]
  rw [this, FDist.exp_const]

/-- `μ (1/p - E g_x) ≤ ∑_{u ∈ N(x)} E g_u`. -/
theorem Dens.mu_le_sum_exp (h : G.IsSRGWith n d ℓ μ) (hμd : μ ≤ d) (hd : 0 < d)
    (hf : Dens G n d Q D f) (x : V) :
    μ * n / d - μ * (D.exp fun ω => nbAvg G d (f ω) x) ≤
      ∑ u ∈ nbhd G x, D.exp fun ω => nbAvg G d (f ω) u := by
  have hE := D.exp_mono (f := fun ω => (μ : ℝ) * n / d - μ * nbAvg G d (f ω) x)
    fun ω hω => mu_mul_le h hμd hd (hf.nonneg ω) (hf.sum_eq ω hω) x
  rwa [FDist.exp_sub, FDist.exp_const, FDist.exp_mul_left, FDist.exp_sum] at hE

omit [DecidableEq V] in
/-- A positive entry is at most `n`. -/
theorem Dens.large_le (hf : Dens G n d Q D f) (hn : 0 < n) : 256 * Q * d ≤ n := by
  obtain ⟨ω, hω⟩ := D.exists_supp
  have hs := hf.sum_eq ω hω
  obtain ⟨x, hx⟩ : ∃ x, 0 < f ω x := by
    by_contra hc
    push Not at hc
    have := sum_nonpos (s := univ) fun x _ => hc x
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  calc 256 * Q * d ≤ f ω x := hf.large ω hω x hx
    _ ≤ ∑ v, f ω v := single_le_sum (fun v _ => hf.nonneg ω v) (mem_univ x)
    _ = n := hs

/-- `λ/d ≤ 1/256`: some `E g_u` is at least `1`. -/
theorem Dens.lam_le (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hn : 0 < n) (hQ : 0 < Q)
    (hf : Dens G n d Q D f) : 256 * (ℓ : ℝ) ≤ d := by
  have hne : (univ : Finset V).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, h.card]; exact hn
  obtain ⟨u, -, hu⟩ := exists_le_of_sum_le hne
    (f := fun _ => (1 : ℝ)) (g := fun u => D.exp fun ω => nbAvg G d (f ω) u) (by
      rw [hf.sum_exp h hd, sum_const, card_univ, h.card, nsmul_eq_mul, mul_one])
  have h1 := hf.lam_exp_sq_le h u
  have h2 := hf.exp_le_exp_sq hd u
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h3 : 256 * Q * ℓ ≤ 256 * Q * (D.exp fun ω => nbAvg G d (f ω) u) * ℓ := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 256 * Q * ℓ)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h2 hℓ
  have h5 : Q * (256 * ℓ) ≤ Q * d := by linarith
  exact le_of_mul_le_mul_left h5 hQ

end Dens

/-! ### Tracked neighbours -/

/-- The counting behind "every tie has weight at least `1/B`": for distinct `x` and `y`, at least
`(d + 1)/(256 Q)` neighbours `u` of `x` outside `N(y)` have `e_u ≥ 1/4`. Here `e_u = E g_u`. -/
theorem card_tracked (h : G.IsSRGWith n d ℓ μ) (hd : 0 < d) (hμ : 0 < μ)
    {Q : ℝ} (hQ : 1 ≤ Q) {e : V → ℝ} (he2 : ∀ u, e u ≤ 2 * Q)
    (hlam : ∀ u, 256 * (ℓ : ℝ) * e u ≤ d)
    (hsum : ∀ x, μ * n / d - μ * e x ≤ ∑ u ∈ nbhd G x, e u) (hp : 256 * Q * d ≤ n)
    (hmu1 : (n : ℝ) * μ ≤ 2 * d ^ 2) (hmu2 : (d : ℝ) ^ 2 - d * ℓ - d ≤ n * μ)
    (hlam' : 256 * (ℓ : ℝ) ≤ d) {x y : V} (hxy : x ≠ y) :
    ((d : ℝ) + 1) / (256 * Q) ≤ #((nbhd G x \ nbhd G y) ∩ univ.filter fun u => 1 / 4 ≤ e u) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  set F := univ.filter fun u => 1 / 4 ≤ e u with hF
  set T := (nbhd G x \ nbhd G y) ∩ F with hT
  -- `d ≥ 128 Q`
  have hdQ : 128 * Q ≤ d := by nlinarith
  -- `2 Q μ ≤ d / 64`
  have hQμ : 2 * Q * μ ≤ d / 64 := by nlinarith
  -- `μ n / d ≥ 253 d / 256`
  have hμn : 253 * (d : ℝ) / 256 ≤ μ * n / d := by
    rw [le_div_iff₀ hd']
    nlinarith
  -- splitting `∑_{N(x)} e`
  have hsplit := sum_inter_add_sum_sdiff (nbhd G x) (nbhd G y) e
  have hsplit' := sum_inter_add_sum_sdiff (nbhd G x \ nbhd G y) F e
  -- tracked neighbours outside `N(y)`
  have hT2 : ∑ u ∈ T, e u ≤ #T * (2 * Q) := by
    have := sum_le_card_nsmul T e (2 * Q) fun u _ => he2 u
    rwa [nsmul_eq_mul] at this
  -- untracked neighbours outside `N(y)`
  have hU : ∑ u ∈ (nbhd G x \ nbhd G y) \ F, e u ≤ d / 4 := by
    have h1 := sum_le_card_nsmul ((nbhd G x \ nbhd G y) \ F) e (1 / 4) fun u hu => by
      have : u ∉ F := (mem_sdiff.1 hu).2
      simp only [hF, mem_filter, mem_univ, true_and, not_le] at this
      exact this.le
    rw [nsmul_eq_mul] at h1
    have h2 : (#((nbhd G x \ nbhd G y) \ F) : ℝ) ≤ d := by
      have := card_le_card (show (nbhd G x \ nbhd G y) \ F ⊆ nbhd G x from
        sdiff_subset.trans sdiff_subset)
      rw [card_nbhd h] at this
      exact_mod_cast this
    nlinarith
  -- common neighbours
  have hI : ∑ u ∈ nbhd G x ∩ nbhd G y, e u ≤ d / 64 := by
    by_cases hadj : G.Adj x y
    · have hc := card_inter_of_adj h hadj
      rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
      · rw [hℓ, card_eq_zero] at hc
        rw [hc, sum_empty]
        positivity
      · have h1 := sum_le_card_nsmul (nbhd G x ∩ nbhd G y) (fun u => 256 * (ℓ : ℝ) * e u) d
          fun u _ => hlam u
        rw [← mul_sum, nsmul_eq_mul, hc] at h1
        have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
        have h2 : 256 * ∑ u ∈ nbhd G x ∩ nbhd G y, e u ≤ d := by
          have h3 : (ℓ : ℝ) * (256 * ∑ u ∈ nbhd G x ∩ nbhd G y, e u) ≤ ℓ * d := by linarith
          exact le_of_mul_le_mul_left h3 hℓ'
        linarith
    · have hc := card_inter_of_not_adj h hxy hadj
      have h1 := sum_le_card_nsmul (nbhd G x ∩ nbhd G y) e (2 * Q) fun u _ => he2 u
      rw [nsmul_eq_mul, hc] at h1
      linarith
  have hx := hsum x
  have hex := he2 x
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The list rules -/

/-- **Restriction.** If `ρ` is constant on the classes of `crp G E`, then a list `L` for `u`
restricts to the vertices of `L` with the label of `u`, after individualising `E`. -/
theorem restrict_of_const {E S : Finset V} {x y u : V} {L : Finset V} {ρ : V → ℝ}
    (hρ : ∀ a b, crp G E a b → ρ a = ρ b) (hL : IsList G VisIn S x y u L) :
    IsList G VisIn (S ∪ E) x y u (L.filter fun v => ρ v = ρ u) := by
  classical
  refine ⟨fun hm => hL.1 (mem_filter.1 hm).1, fun ψ hψ T hT huT => ?_⟩
  let C : Finset V := T ∩ univ.filter (ψ u ·)
  have hC : VisIn ψ C := fun a b hab => by
    simp only [C, mem_inter, mem_filter, mem_univ, true_and]
    exact and_congr (hT a b hab)
      ⟨fun h => ψ.iseqv.trans h hab, fun h => ψ.iseqv.trans h (ψ.iseqv.symm hab)⟩
  obtain ⟨v, hv⟩ := hL.2 ψ (hψ.mono subset_union_left) C hC (by
    simp only [C, mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨huT, ψ.iseqv.refl u⟩)
  simp only [C, mem_inter, mem_filter, mem_univ, true_and] at hv
  refine ⟨v, mem_inter.2 ⟨mem_filter.2 ⟨hv.1, ?_⟩, hv.2.1⟩⟩
  exact (hρ u v (crp_mono subset_union_right (hψ.2.1 u v hv.2.2))).symm

/-- **Transfer** along closed neighbourhoods: if `L` is a list for `u` and `w ∈ N[u] \ N[L]`,
then `N[L]` is a list for `w`. -/
theorem transfer_nbhd {S S' : Finset V} (hSS' : S ⊆ S') {x y u w : V} {L : Finset V}
    (hL : IsList G VisIn S x y u L) (hw : w ∈ insert u (nbhd G u))
    (hwL : w ∉ L.biUnion fun v => insert v (nbhd G v)) :
    IsList G VisIn S' x y w (L.biUnion fun v => insert v (nbhd G v)) := by
  classical
  refine ⟨hwL, fun ψ hψ T hT hwT => ?_⟩
  let C : Finset V := univ.filter (ψ u ·)
  have hC : VisIn ψ C := fun a b hab => by
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ψ.iseqv.trans h hab, fun h => ψ.iseqv.trans h (ψ.iseqv.symm hab)⟩
  obtain ⟨v, hv⟩ := hL.2 ψ (hψ.mono hSS') C hC (by
    simp only [C, mem_filter, mem_univ, true_and]
    exact ψ.iseqv.refl u)
  have hvL : v ∈ L := (mem_inter.1 hv).1
  have huv : ψ u v := by simpa [C] using (mem_inter.1 hv).2
  rcases mem_insert.1 hw with rfl | hw'
  · exact ⟨v, mem_inter.2 ⟨mem_biUnion.2 ⟨v, hvL, mem_insert_self v _⟩, (hT _ _ huv).1 hwT⟩⟩
  · have hc := hψ.1 _ _ huv T hT
    obtain ⟨z, hz⟩ : (nbhd G v ∩ T).Nonempty := by
      rw [← card_pos, ← hc]
      exact card_pos.2 ⟨w, mem_inter.2 ⟨hw', hwT⟩⟩
    exact ⟨z, mem_inter.2 ⟨mem_biUnion.2 ⟨v, hvL, mem_insert_of_mem (mem_inter.1 hz).1⟩,
      (mem_inter.1 hz).2⟩⟩

/-- `N(y)` is a list for every neighbour `u` of `x` outside `N(y)`, for the tie `(x, y)`. -/
theorem isList_nbhd {S : Finset V} {x y u : V} (hu : u ∈ nbhd G x) (huy : u ∉ nbhd G y) :
    IsList G VisIn S x y u (nbhd G y) := by
  refine ⟨huy, fun ψ hψ T hT huT => ?_⟩
  rw [← card_pos, ← hψ.1 x y hψ.2.2 T hT]
  exact card_pos.2 ⟨u, mem_inter.2 ⟨hu, huT⟩⟩

theorem card_closed_inter_le (h : G.IsSRGWith n d ℓ μ) {u v : V} (huv : u ≠ v) :
    #(insert u (nbhd G u) ∩ insert v (nbhd G v)) ≤ ℓ + μ + 2 := by
  have hsub : insert u (nbhd G u) ∩ insert v (nbhd G v) ⊆
      insert u (insert v (nbhd G u ∩ nbhd G v)) := by
    intro z hz
    simp only [mem_inter, mem_insert] at hz ⊢
    tauto
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  have := card_insert_le v (nbhd G u ∩ nbhd G v)
  have := card_inter_le h huv
  have : max ℓ μ ≤ ℓ + μ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  omega

/-! ### Proof of Proposition 5.2 -/

section Core

variable {Ω : Type} [Fintype Ω] {D : FDist Ω} {f : Ω → V → ℝ} {Q : ℝ}

/-- The tracked vertices `R = {u : E g_u ≥ 1/4}`. -/
noncomputable abbrev tracked (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (D : FDist Ω)
    (f : Ω → V → ℝ) : Finset V :=
  univ.filter fun u => 1 / 4 ≤ D.exp fun ω => nbAvg G d (f ω) u

/-- The count of tracked neighbours (`card_tracked`) for the density `f`. -/
theorem Dens.card_tracked (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hQ : 1 ≤ Q) (hf : Dens G n d Q D f) {x y : V} (hxy : x ≠ y) :
    ((d : ℝ) + 1) / (256 * Q) ≤ #((nbhd G x \ nbhd G y) ∩ tracked G d D f) := by
  have hd : 0 < d := by omega
  have hn : 0 < n := by rw [← h.card]; exact Fintype.card_pos_iff.2 ⟨x⟩
  have hQ0 : 0 < Q := by linarith
  refine PairCrit.card_tracked h hd hμ hQ (fun u => hf.exp_le h (by omega) hQ0.le u)
    (fun u => ?_) (hf.mu_le_sum_exp h hμd.le hd) (hf.large_le hn) (n_mu_le h hG hμ hμd.le)
    (n_mu_ge h hG hμ) (hf.lam_le h hd hn hQ0) hxy
  have h1 := hf.lam_exp_sq_le h u
  have h2 := hf.exp_le_exp_sq hd u
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h2 hℓ
  have h4 : Q * (256 * ℓ * D.exp fun ω => nbAvg G d (f ω) u) ≤ Q * d := by nlinarith
  exact le_of_mul_le_mul_left h4 hQ0

/-- The hypotheses of the progress lemma for the trial of Proposition 5.2. -/
theorem progressHyp (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hn2 : 2 ≤ n) (hQ : 1 ≤ Q) {ent : Ω → Finset V} (hsup : Supplies G D ent f)
    (hf : Dens G n d Q D f) :
    ProgressHyp G VisIn D ent (fun ω u => 4 * nbAvg G d (f ω) u)
      (fun _ u => insert u (nbhd G u)) (d + 1) (tracked G d D f) (256 * Q)
      ((ℓ + μ + 2) / d) := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ0 : 0 < Q := by linarith
  have hn : 0 < n := by omega
  refine
    { tests_univ := fun ψ => visIn_univ ψ
      rules := ?_
      Dn_pos := Nat.succ_pos d
      two_le_B := by linarith
      eta_pos := div_pos (by positivity) hd'
      tie := ?_
      label_large := ?_
      exp_label := ?_
      exp_label_mul := ?_
      exp_label_sq := ?_
      exp_reach := ?_
      exp_overlap := ?_ }
  · refine
      { nonneg := fun ω u => mul_nonneg (by norm_num) (nbAvg_nonneg (hf.nonneg ω) u)
        symm := fun ω u v huv => ?_
        self_mem := fun ω u _ => mem_insert_self u _
        card_le := fun ω u => ?_
        restrict := fun ω hω S x y _ _ u L hL _ => restrict_of_const (fun a b hab => ?_) hL
        transfer := fun ω _ S x y _ _ u L hL w hw hwL =>
          transfer_nbhd subset_union_left hL hw hwL }
    · rcases mem_insert.1 huv with rfl | huv
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((mem_nbhd G).2 ((mem_nbhd G).1 huv).symm)
    · exact (card_insert_le _ _).trans (by rw [card_nbhd h])
    · rw [nbAvg_eq_of_crp (hsup ω hω) hab]
  · -- every tie has weight at least `1/B`
    intro S x y hxy hS
    have hc := hf.card_tracked h hG hμ hμd hQ hxy
    have hsub : (nbhd G x \ nbhd G y) ∩ tracked G d D f ⊆ tracked G d D f := inter_subset_right
    unfold tieWt
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg)
    have hw : ∀ u ∈ (nbhd G x \ nbhd G y) ∩ tracked G d D f,
        1 / (d : ℝ) ≤ listWeight G VisIn S x y u := fun u hu => by
      have hu' := mem_sdiff.1 (mem_inter.1 hu).1
      have := one_div_card_le_wt (fun ψ => visIn_univ ψ) hS (isList_nbhd hu'.1 hu'.2)
      rwa [card_nbhd h] at this
    refine le_trans ?_ (sum_le_sum hw)
    rw [sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)] at hc
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / d * d = 1 := by field_simp
    nlinarith
  · -- positive labels are large
    intro ω hω u hu
    have := le_nbAvg_of_pos hd (hf.nonneg ω) (hf.large ω hω) (pos_of_mul_pos_right hu (by norm_num))
    linarith
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [FDist.exp_mul_left]
    linarith
  · intro u _ v hvu
    have := hf.pair u v hvu.symm
    have e : (fun ω => 4 * nbAvg G d (f ω) u * (4 * nbAvg G d (f ω) v)) =
        fun ω => 16 * (nbAvg G d (f ω) u * nbAvg G d (f ω) v) := funext fun ω => by ring
    rw [e, FDist.exp_mul_left]
    linarith
  · intro u _
    have e : (fun ω => (4 * nbAvg G d (f ω) u) ^ 2) = fun ω => 16 * nbAvg G d (f ω) u ^ 2 :=
      funext fun ω => by ring
    rw [e, FDist.exp_mul_left]
    have h1 := hf.lam_exp_sq_le h u
    have h2 := hf.exp_sq_le u
    have h3 := hf.exp_le h (by omega) hQ0.le u
    have h4 := n_mu_le h hG hμ hμd.le
    have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    have hs0 : 0 ≤ D.exp fun ω => nbAvg G d (f ω) u ^ 2 :=
      D.exp_nonneg fun ω _ => sq_nonneg _
    have he0 := hf.exp_nonneg u
    -- `d s ≤ n e`
    have h5 : (d : ℝ) * (D.exp fun ω => nbAvg G d (f ω) u ^ 2) ≤
        n * D.exp fun ω => nbAvg G d (f ω) u := by
      have := mul_le_mul_of_nonneg_left h2 hd'.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hd'.ne'] at this
    -- `(μ + 2) n ≤ 6 d²`
    have h6 : ((μ : ℝ) + 2) * n ≤ 6 * d ^ 2 := by nlinarith
    have h7 : (d : ℝ) * (((ℓ : ℝ) + μ + 2) * D.exp fun ω => nbAvg G d (f ω) u ^ 2) ≤
        d * (16 * d * Q) := by
      have h8 : ((μ : ℝ) + 2) * (n * D.exp fun ω => nbAvg G d (f ω) u) ≤ 6 * d ^ 2 * (2 * Q) :=
        by rw [← mul_assoc]; exact mul_le_mul h6 h3 he0 (by positivity)
      have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ μ + 2)
      nlinarith
    have h10 := le_of_mul_le_mul_left h7 hd'
    rw [div_mul_eq_mul_div, div_le_iff₀ hd']
    nlinarith
  · intro u _
    rw [FDist.exp_const]
    obtain ⟨y, hyu⟩ : ∃ y, y ≠ u := by
      have : 1 < Fintype.card V := by rw [h.card]; omega
      obtain ⟨y, -, hy⟩ := exists_mem_ne (s := univ) (by rwa [card_univ]) u
      exact ⟨y, hy⟩
    push_cast
    refine (hf.card_tracked h hG hμ hμd hQ hyu.symm).trans ?_
    norm_cast
    refine card_le_card fun z hz => ?_
    have hz' := mem_inter.1 hz
    have hzu : z ≠ u := fun hzu => G.loopless.irrefl u (by simpa [hzu] using (mem_sdiff.1 hz'.1).1)
    exact mem_erase.2 ⟨hzu, mem_inter.2 ⟨mem_insert_of_mem (mem_sdiff.1 hz'.1).1, hz'.2⟩⟩
  · intro u _ v hvu
    rw [FDist.exp_const]
    have := card_closed_inter_le h hvu.symm
    have hc : ((#(insert u (nbhd G u) ∩ insert v (nbhd G v)) : ℕ) : ℝ) ≤ ℓ + μ + 2 := by
      exact_mod_cast this
    refine hc.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hd']
    have : (0 : ℝ) ≤ ℓ + μ + 2 := by positivity
    push_cast
    nlinarith

end Core

end PairCrit


/-- Proposition 5.2 of `wl-srg-version5.tex`. A fixed set of entries may be
shared by every trial. This is useful when a growth process has a long prefix. -/
theorem pair_criterion (h : G.IsSRGWith n d ℓ μ) (hG : G ≠ ⊤) (hμ : 0 < μ) (hμd : μ < d)
    (hn : 2 * d + 1 ≤ n) {k : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) {Ω : Type} [Fintype Ω]
    {D : FDist Ω} {f : Ω → V → ℝ} {ent : Ω → Finset V} (S₀ : Finset V)
    (he : ∀ ω, 0 < D.w ω → #(ent ω) ≤ k)
    (hv : Supplies G D (fun ω => S₀ ∪ ent ω) f) (hf : PairCrit.Dens G n d Q D f) :
    ∃ S : Finset V, (#S : ℝ) ≤ #S₀ + ProgressHyp.coeff (256 * Q) k *
      (Real.logb 2 n + 1) ∧ Discrete G S := by
  apply (PairCrit.progressHyp h hG hμ hμd (by omega) hQ hv hf).discrete h.card
    (card_le_univ _ |>.trans h.card.le) (by omega) S₀
  intro ω hω S hS
  rw [← union_assoc, union_eq_left.mpr hS]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (he ω hω) _)

end WLUpper
