import WL.Basic
import WL.ColourRefinement
import WL.Individualisation
import WL.PebbleGame

/-- The uniform-start partition used to test discreteness is exactly the
partition into the graph-independent colours used by the 1-WL histograms. -/
theorem CR.part_iff_colour {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (x y : V) :
    CR.part G (fun _ => ()) r x y ↔ CR.colour G r x = CR.colour G r y := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    let π := CR.part G (fun _ => ()) r
    let f : Quotient π → CR.Colour r :=
      Quotient.lift (CR.colour G r) fun a b h => (ih a b).mp h
    have hf : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact fun h => Quotient.sound ((ih a b).mpr h)
    rw [CR.part_succ_iff, ih x y, CR.colour, CR.colour]
    erw [Prod.mk.injEq]
    apply and_congr_right
    intro _
    rw [← (Multiset.map_injective hf).eq_iff, Multiset.map_map, Multiset.map_map]
    rfl

/-- The minimum defining the dimension is attained, and is positive. -/
theorem WL.isLeast_dim {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsLeast {k | 1 ≤ k ∧ WL.Identifies k G} (WL.dim G) := by
  have hn : {k | 1 ≤ k ∧ WL.Identifies k G}.Nonempty :=
    ⟨Fintype.card V + 2, by omega, WL.identifies_card_add_two⟩
  exact ⟨Nat.sInf_mem hn, fun _ h => WL.dim_le h.2⟩
