module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.SubsetFlooding

import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Poisson Interval Splitting and Forward Shift Coupling

This module establishes the time-shift coupling and independent Poisson interval-splitting
infrastructure for `orderedChannelEventsOn` and `freshRun`:

1. **`freshRun_shift_add`**: deterministic coupling relating shifted events
   `(p.1 + u, p.2)` on `(u, t]` to unshifted events on `(0, t - u]`, preserving timestamps above
   `u` (shifted by `u`) as well as hop counts `.2`.
2. **`identDistrib_split_unifChannelMeasure`**: independent Poisson interval splitting of
   `(fun η e ↦ (η e).restrict (Ioc 0 t))` under `poissonPiMeasure r` into the product of
   `unifChannelMeasure r hr u` and `unifChannelMeasure r hr b` when `u + b = t`.
3. **`orderedChannelEventsOn_split_dirac`**: chronological concatenation of merged Poisson
   realizations on `(0, u]` and shifted `(0, b]`.

## Main declarations

* `Papers.arxiv_2501_13086.freshRun_shift_add`
* `Papers.arxiv_2501_13086.identDistrib_split_unifChannelMeasure`
* `Papers.arxiv_2501_13086.ae_distinct_mem_Ioc_infinitePi_split`
* `Papers.arxiv_2501_13086.orderedChannelEventsOn_split_dirac`
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 1. Deterministic Time-Shift Coupling for `freshRun` -/

section DeterministicShiftCoupling

variable {V : Type*} [DecidableEq V]

private lemma ite_update_apply_self {α : Type*} (c : Prop) [Decidable c]
    (f : V → α) (v : V) (val : α) :
    (if c then Function.update f v val else f) v = if c then val else f v := by
  split_ifs <;> simp

private lemma ite_update_apply_ne {α : Type*} (c : Prop) [Decidable c]
    (f : V → α) (v : V) (val : α) {w : V} (hw : w ≠ v) :
    (if c then Function.update f v val else f) w = f w := by
  split_ifs <;> simp [Function.update_of_ne hw]

private lemma freshStep_shift_add (G : SimpleGraph V) (u : ℝ≥0) (ev : ℝ≥0 × FwdEdge G)
    (hev : 0 < ev.1) {stA stB : V → FreshNodeState}
    (hnn : ∀ v, 0 ≤ (stB v).1)
    (h0 : ∀ v, (stB v).1 = 0 ↔ ¬ ((u : ℝ) < (stA v).1))
    (hsub : ∀ v, (u : ℝ) < (stA v).1 → (stB v).1 = (stA v).1 - (u : ℝ))
    (hhop : ∀ v, (u : ℝ) < (stA v).1 → (stB v).2 = (stA v).2) :
    (∀ v, 0 ≤ (freshStep G stB ev v).1) ∧
      (∀ v, (freshStep G stB ev v).1 = 0 ↔
        ¬ ((u : ℝ) < (freshStep G stA (ev.1 + u, ev.2) v).1)) ∧
      (∀ v, (u : ℝ) < (freshStep G stA (ev.1 + u, ev.2) v).1 →
        (freshStep G stB ev v).1 = (freshStep G stA (ev.1 + u, ev.2) v).1 - (u : ℝ)) ∧
      (∀ v, (u : ℝ) < (freshStep G stA (ev.1 + u, ev.2) v).1 →
        (freshStep G stB ev v).2 = (freshStep G stA (ev.1 + u, ev.2) v).2) := by
  rcases ev with ⟨τ, e⟩
  refine fwdEdge_cases G (P := fun e ↦
    (∀ v, 0 ≤ (freshStep G stB (τ, e) v).1) ∧
      (∀ v, (freshStep G stB (τ, e) v).1 = 0 ↔
        ¬ ((u : ℝ) < (freshStep G stA (τ + u, e) v).1)) ∧
      (∀ v, (u : ℝ) < (freshStep G stA (τ + u, e) v).1 →
        (freshStep G stB (τ, e) v).1 = (freshStep G stA (τ + u, e) v).1 - (u : ℝ)) ∧
      (∀ v, (u : ℝ) < (freshStep G stA (τ + u, e) v).1 →
        (freshStep G stB (τ, e) v).2 = (freshStep G stA (τ + u, e) v).2))
    ?_ ?_ e
  · intro v
    simp only [freshStep_fromSource]
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := hev
    have hcond : (stB v).1 < (τ : ℝ) ↔ (stA v).1 < ((τ + u : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]
      by_cases hgt : (u : ℝ) < (stA v).1
      · rw [hsub v hgt]
        constructor <;> intro h <;> linarith
      · have hle : (stA v).1 ≤ (u : ℝ) := not_lt.mp hgt
        have hB0 : (stB v).1 = 0 := (h0 v).mpr hgt
        rw [hB0]
        exact ⟨fun _ ↦ by linarith, fun _ ↦ hτ_pos⟩
    have hv_nn : 0 ≤ (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v).1 := by
      split_ifs
      · exact hτ_pos.le
      · exact hnn v
    have hv_0 : (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v).1 = 0 ↔
        ¬ ((u : ℝ) < (if (stA v).1 < ((τ + u : ℝ≥0) : ℝ) then
          (((τ + u : ℝ≥0) : ℝ), 1) else stA v).1) := by
      by_cases hc : (stB v).1 < (τ : ℝ)
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), NNReal.coe_add]
        exact ⟨fun h ↦ absurd h hτ_pos.ne', fun h ↦ absurd (by linarith) h⟩
      · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hcond.mpr h))]
        exact h0 v
    have hv_sub : (u : ℝ) < (if (stA v).1 < ((τ + u : ℝ≥0) : ℝ) then
          (((τ + u : ℝ≥0) : ℝ), 1) else stA v).1 →
        (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v).1 =
          (if (stA v).1 < ((τ + u : ℝ≥0) : ℝ) then
            (((τ + u : ℝ≥0) : ℝ), 1) else stA v).1 - (u : ℝ) := by
      intro hgt
      by_cases hc : (stB v).1 < (τ : ℝ)
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), NNReal.coe_add]
        ring
      · rw [ite_eq_right hc] at *
        rw [ite_eq_right (fun h ↦ hc (hcond.mpr h))] at hgt ⊢
        exact hsub v hgt
    have hv_hop : (u : ℝ) < (if (stA v).1 < ((τ + u : ℝ≥0) : ℝ) then
          (((τ + u : ℝ≥0) : ℝ), 1) else stA v).1 →
        (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v).2 =
          (if (stA v).1 < ((τ + u : ℝ≥0) : ℝ) then
            (((τ + u : ℝ≥0) : ℝ), 1) else stA v).2 := by
      intro hgt
      by_cases hc : (stB v).1 < (τ : ℝ)
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      · rw [ite_eq_right hc] at *
        rw [ite_eq_right (fun h ↦ hc (hcond.mpr h))] at hgt ⊢
        exact hhop v hgt
    refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self]; exact hv_nn
      · rw [ite_update_apply_ne _ _ _ _ hwv]; exact hnn w
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self, ite_update_apply_self]; exact hv_0
      · rw [ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]; exact h0 w
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self] at hw ⊢; rw [ite_update_apply_self]; exact hv_sub hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]; exact hsub w hw
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self] at hw ⊢; rw [ite_update_apply_self]; exact hv_hop hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]; exact hhop w hw
  · intro x v hxv
    simp only [freshStep_internal]
    have hv_quad :
        (0 ≤ (if (stB v).1 < (stB x).1 then ((stB x).1, (stB x).2 + 1) else stB v).1) ∧
        ((if (stB v).1 < (stB x).1 then ((stB x).1, (stB x).2 + 1) else stB v).1 = 0 ↔
          ¬ ((u : ℝ) < (if (stA v).1 < (stA x).1 then
            ((stA x).1, (stA x).2 + 1) else stA v).1)) ∧
        ((u : ℝ) < (if (stA v).1 < (stA x).1 then
            ((stA x).1, (stA x).2 + 1) else stA v).1 →
          (if (stB v).1 < (stB x).1 then ((stB x).1, (stB x).2 + 1) else stB v).1 =
            (if (stA v).1 < (stA x).1 then
              ((stA x).1, (stA x).2 + 1) else stA v).1 - (u : ℝ)) ∧
        ((u : ℝ) < (if (stA v).1 < (stA x).1 then
            ((stA x).1, (stA x).2 + 1) else stA v).1 →
          (if (stB v).1 < (stB x).1 then ((stB x).1, (stB x).2 + 1) else stB v).2 =
            (if (stA v).1 < (stA x).1 then
              ((stA x).1, (stA x).2 + 1) else stA v).2) := by
      by_cases hx : (u : ℝ) < (stA x).1 <;> by_cases hv : (u : ℝ) < (stA v).1
      · have hc : (stB v).1 < (stB x).1 ↔ (stA v).1 < (stA x).1 := by
          rw [hsub x hx, hsub v hv]
          constructor <;> intro h <;> linarith
        by_cases hA : (stA v).1 < (stA x).1
        · rw [ite_eq_left (hc.mpr hA), ite_eq_left hA]
          refine ⟨hnn x, ?_, fun _ ↦ hsub x hx, fun _ ↦ ?_⟩
          · rw [hsub x hx]
            exact ⟨fun h ↦ absurd (by linarith : (stA x).1 ≤ (u : ℝ)) (not_le.mpr hx),
              fun h ↦ absurd hx h⟩
          · dsimp only
            exact congrArg (· + 1) (hhop x hx)
        · rw [ite_eq_right (fun h ↦ hA (hc.mp h)), ite_eq_right hA]
          exact ⟨hnn v, h0 v, fun _ ↦ hsub v hv, fun _ ↦ hhop v hv⟩
      · have hv0 : (stB v).1 = 0 := (h0 v).mpr hv
        have hxpos : 0 < (stB x).1 := by rw [hsub x hx]; linarith
        have hB : (stB v).1 < (stB x).1 := by rw [hv0]; exact hxpos
        have hA : (stA v).1 < (stA x).1 := lt_of_le_of_lt (not_lt.mp hv) hx
        rw [ite_eq_left hB, ite_eq_left hA]
        refine ⟨hnn x, ?_, fun _ ↦ hsub x hx, fun _ ↦ congrArg (· + 1) (hhop x hx)⟩
        exact ⟨fun h ↦ absurd h hxpos.ne', fun h ↦ absurd hx h⟩
      · have hx0 : (stB x).1 = 0 := (h0 x).mpr hx
        have hB : ¬ (stB v).1 < (stB x).1 := by rw [hx0]; exact not_lt.mpr (hnn v)
        have hA : ¬ (stA v).1 < (stA x).1 := not_lt.mpr ((not_lt.mp hx).trans hv.le)
        rw [ite_eq_right hB, ite_eq_right hA]
        exact ⟨hnn v, h0 v, fun _ ↦ hsub v hv, fun _ ↦ hhop v hv⟩
      · have hx0 : (stB x).1 = 0 := (h0 x).mpr hx
        have hv0 : (stB v).1 = 0 := (h0 v).mpr hv
        have hB : ¬ (stB v).1 < (stB x).1 := by rw [hx0, hv0]; exact lt_irrefl 0
        rw [ite_eq_right hB, hv0]
        refine ⟨le_rfl, ⟨fun _ h ↦ ?_, fun _ ↦ rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
        · split_ifs at h
          · exact hx h
          · exact hv h
        · exfalso; split_ifs at h
          · exact hx h
          · exact hv h
        · exfalso; split_ifs at h
          · exact hx h
          · exact hv h
    refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self]; exact hv_quad.1
      · rw [ite_update_apply_ne _ _ _ _ hwv]; exact hnn w
    · by_cases hwv : w = v
      · subst hwv; rw [ite_update_apply_self, ite_update_apply_self]; exact hv_quad.2.1
      · rw [ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]; exact h0 w
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self] at hw ⊢
        rw [ite_update_apply_self]
        exact hv_quad.2.2.1 hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]; exact hsub w hw
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self] at hw ⊢
        rw [ite_update_apply_self]
        exact hv_quad.2.2.2 hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]; exact hhop w hw

/-- Deterministic shift coupling for `freshRun`: running strictly positive events `l` from
state `stB` versus running shifted events `(p.1 + u, p.2)` from state `stA` preserves
zero/above-`u` timestamps, the exact shift `t - u`, and hop counts `.2` above `u`. -/
theorem freshRun_shift_add (G : SimpleGraph V) (u : ℝ≥0) (l : List (ℝ≥0 × FwdEdge G))
    (hl : ∀ ev ∈ l, 0 < ev.1) :
    ∀ (stA stB : V → FreshNodeState),
      (∀ v, 0 ≤ (stB v).1) →
      (∀ v, (stB v).1 = 0 ↔ ¬ ((u : ℝ) < (stA v).1)) →
      (∀ v, (u : ℝ) < (stA v).1 → (stB v).1 = (stA v).1 - (u : ℝ)) →
      (∀ v, (u : ℝ) < (stA v).1 → (stB v).2 = (stA v).2) →
      (∀ v, 0 ≤ (freshRun G l stB v).1) ∧
        (∀ v, (freshRun G l stB v).1 = 0 ↔
          ¬ ((u : ℝ) < (freshRun G (l.map fun p ↦ (p.1 + u, p.2)) stA v).1)) ∧
        (∀ v, (u : ℝ) < (freshRun G (l.map fun p ↦ (p.1 + u, p.2)) stA v).1 →
          (freshRun G l stB v).1 =
            (freshRun G (l.map fun p ↦ (p.1 + u, p.2)) stA v).1 - (u : ℝ)) ∧
        (∀ v, (u : ℝ) < (freshRun G (l.map fun p ↦ (p.1 + u, p.2)) stA v).1 →
          (freshRun G l stB v).2 =
            (freshRun G (l.map fun p ↦ (p.1 + u, p.2)) stA v).2) := by
  induction l with
  | nil =>
    intro stA stB hnn h0 hsub hhop
    exact ⟨hnn, h0, hsub, hhop⟩
  | cons ev rest ih =>
    intro stA stB hnn h0 hsub hhop
    have hev : 0 < ev.1 := hl ev List.mem_cons_self
    have hstep := freshStep_shift_add G u ev hev hnn h0 hsub hhop
    exact ih (fun e he ↦ hl e (List.mem_cons_of_mem _ he)) _ _
      hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

end DeterministicShiftCoupling

/-! ### 2. Independent Interval Splitting of `poissonPiMeasure` and `orderedChannelEventsOn` -/

section IntervalSplitting

private lemma map_add_nnvolume_restrict_Ioc {u b t : ℝ≥0} (ht : u + b = t) :
    (nnvolume.restrict (Ioc 0 b)).map (fun τ : ℝ≥0 ↦ τ + u) = nnvolume.restrict (Ioc u t) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  refine he.map_injective ?_
  have hm_add_nn : Measurable (fun τ : ℝ≥0 ↦ τ + u) := measurable_id.add measurable_const
  have hm_add_r : Measurable (fun x : ℝ ↦ x + (u : ℝ)) := measurable_id.add measurable_const
  have h1 : (nnvolume.restrict (Ioc (0 : ℝ≥0) b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (b : ℝ)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (b : ℝ) = Ioc (0 : ℝ≥0) b := by
      ext x; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1.le⟩⟩
  have hL :
      ((nnvolume.restrict (Ioc 0 b)).map (fun τ : ℝ≥0 ↦ τ + u)).map ((↑) : ℝ≥0 → ℝ) =
        (volume.restrict (Ioc (0 : ℝ) (b : ℝ))).map (fun x : ℝ ↦ x + (u : ℝ)) := by
    have hcomp : ((↑) : ℝ≥0 → ℝ) ∘ (fun τ : ℝ≥0 ↦ τ + u) =
        (fun x : ℝ ↦ x + (u : ℝ)) ∘ ((↑) : ℝ≥0 → ℝ) := by
      ext τ; simp
    rw [Measure.map_map NNReal.continuous_coe.measurable hm_add_nn, hcomp,
      ← Measure.map_map hm_add_r NNReal.continuous_coe.measurable, h1]
  have hR : (nnvolume.restrict (Ioc u t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (u : ℝ) (t : ℝ)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) (t : ℝ) = Ioc (u : ℝ≥0) t := by
      ext x; simp
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, u.coe_nonneg.trans h.1.le⟩⟩
  have hpre : (fun x : ℝ ↦ x + (u : ℝ)) ⁻¹' Ioc (u : ℝ) (t : ℝ) = Ioc (0 : ℝ) (b : ℝ) := by
    have hcoe : (u : ℝ) + (b : ℝ) = (t : ℝ) := by exact_mod_cast ht
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h1', h2'⟩ <;> constructor <;> linarith
  have hme : MeasurableEmbedding (fun x : ℝ ↦ x + (u : ℝ)) :=
    (Homeomorph.addRight (u : ℝ)).measurableEmbedding
  have hpres := measurePreserving_add_right (volume : Measure ℝ) (u : ℝ)
  rw [hL, hR]
  conv_lhs => rw [← hpre, ← hme.restrict_map]
  rw [hpres.map_eq]

private lemma measurable_measure_add {X : Type*} [MeasurableSpace X] :
    Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun p : Measure X × Measure X ↦ (p.1 + p.2) s) =
      fun p ↦ p.1 s + p.2 s := funext fun p ↦ by simp
  rw [hfun]
  exact ((Measure.measurable_coe hs).comp measurable_fst).add
    ((Measure.measurable_coe hs).comp measurable_snd)

private lemma iIndepFun_of_identDistrib {Ω₁ Ω₂ ι β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {f₁ : Ω₁ → ι → β} {f₂ : Ω₂ → ι → β}
    (hid : IdentDistrib f₁ f₂ μ₁ μ₂)
    (hm₁ : ∀ e, Measurable fun ω ↦ f₁ ω e) (hm₂ : ∀ e, Measurable fun ω ↦ f₂ ω e)
    (hi₁ : iIndepFun (fun e ω ↦ f₁ ω e) μ₁) :
    iIndepFun (fun e ω ↦ f₂ ω e) μ₂ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T : Set (ι → β) := Set.univ.pi fun e ↦ if e ∈ S then sets e else Set.univ
  have hT_meas : MeasurableSet T := by
    have hT_eq : T = ⋂ e ∈ S, (fun x : ι → β ↦ x e) ⁻¹' sets e := by
      ext x
      simp only [T, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter]
      constructor
      · intro hx e he
        simpa [he] using hx e
      · intro hx e
        split_ifs with he
        · exact hx e he
        · trivial
    rw [hT_eq]
    exact Finset.measurableSet_biInter S fun e he ↦ (measurable_pi_apply e) (hsets e he)
  have hpre₁ : f₁ ⁻¹' T = ⋂ e ∈ S, (fun ω ↦ f₁ ω e) ⁻¹' sets e := by
    ext ω
    simp only [T, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter]
    constructor
    · intro h e he; simpa [he] using h e
    · intro h e; split_ifs with he; exacts [h e he, trivial]
  have hpre₂ : f₂ ⁻¹' T = ⋂ e ∈ S, (fun ω ↦ f₂ ω e) ⁻¹' sets e := by
    ext ω
    simp only [T, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter]
    constructor
    · intro h e he; simpa [he] using h e
    · intro h e; split_ifs with he; exacts [h e he, trivial]
  have hmap_eq : μ₂ (f₂ ⁻¹' T) = μ₁ (f₁ ⁻¹' T) := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr hm₂) hT_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hm₁) hT_meas, hid.map_eq]
  rw [← hpre₂, hmap_eq, hpre₁, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi₁ S hsets]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hide : IdentDistrib (fun ω ↦ f₁ ω e) (fun ω ↦ f₂ ω e) μ₁ μ₂ :=
    hid.comp (measurable_pi_apply e)
  rw [← Measure.map_apply (hm₂ e) (hsets e he), ← Measure.map_apply (hm₁ e) (hsets e he),
    hide.map_eq]

private lemma iIndepFun_add_prod {Ω₁ Ω₂ ι β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Finite ι] [MeasurableSpace β] [Add β] (hadd : Measurable fun p : β × β ↦ p.1 + p.2)
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {Y₁ : ι → Ω₁ → β} {Y₂ : ι → Ω₂ → β}
    (hY₁ : ∀ e, Measurable (Y₁ e)) (hY₂ : ∀ e, Measurable (Y₂ e))
    (hi₁ : iIndepFun Y₁ μ₁) (hi₂ : iIndepFun Y₂ μ₂) :
    iIndepFun (fun e (p : Ω₁ × Ω₂) ↦ Y₁ e p.1 + Y₂ e p.2) (μ₁.prod μ₂) := by
  classical
  cases nonempty_fintype ι
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hm_sum : ∀ e : ι, Measurable fun p : Ω₁ × Ω₂ ↦ Y₁ e p.1 + Y₂ e p.2 := fun e ↦
    hadd.comp ((hY₁ e).comp measurable_fst |>.prodMk ((hY₂ e).comp measurable_snd))
  have hm_pre : ∀ e ∈ S,
      MeasurableSet ((fun p : Ω₁ × Ω₂ ↦ Y₁ e p.1 + Y₂ e p.2) ⁻¹' sets e) := fun e he ↦
    hm_sum e (hsets e he)
  have hInter_meas :
      MeasurableSet (⋂ e ∈ S, (fun p : Ω₁ × Ω₂ ↦ Y₁ e p.1 + Y₂ e p.2) ⁻¹' sets e) :=
    Finset.measurableSet_biInter S hm_pre
  rw [Measure.prod_apply hInter_meas]
  have hslice_eq : ∀ ξ₁ : Ω₁,
      μ₂ (Prod.mk ξ₁ ⁻¹' ⋂ e ∈ S, (fun p : Ω₁ × Ω₂ ↦ Y₁ e p.1 + Y₂ e p.2) ⁻¹' sets e) =
        ∏ e ∈ S, μ₂ {ξ₂ | Y₁ e ξ₁ + Y₂ e ξ₂ ∈ sets e} := by
    intro ξ₁
    have hpre :
        (Prod.mk ξ₁ ⁻¹' ⋂ e ∈ S, (fun p : Ω₁ × Ω₂ ↦ Y₁ e p.1 + Y₂ e p.2) ⁻¹' sets e) =
          ⋂ e ∈ S, (Y₂ e) ⁻¹' {ν : β | Y₁ e ξ₁ + ν ∈ sets e} := by
      ext ξ₂; simp
    rw [hpre]
    have hsets_ξ₁ : ∀ e ∈ S, MeasurableSet {ν : β | Y₁ e ξ₁ + ν ∈ sets e} := fun e he ↦
      (hadd.comp (measurable_const.prodMk measurable_id)) (hsets e he)
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi₂) S hsets_ξ₁
  simp_rw [hslice_eq]
  let g : ι → β → ℝ≥0∞ := fun e y ↦ μ₂ {ξ₂ | y + Y₂ e ξ₂ ∈ sets e}
  have hg_meas : ∀ e ∈ S, Measurable (g e) := by
    intro e he
    let B : Set (β × Ω₂) := {p | p.1 + Y₂ e p.2 ∈ sets e}
    have hB : MeasurableSet B :=
      (hadd.comp (measurable_fst.prodMk ((hY₂ e).comp measurable_snd))) (hsets e he)
    have heq : g e = fun y ↦ ∫⁻ ξ₂, B.indicator (1 : β × Ω₂ → ℝ≥0∞) (y, ξ₂) ∂μ₂ := by
      funext y
      dsimp only [g]
      have hs_m : MeasurableSet {ξ₂ | y + Y₂ e ξ₂ ∈ sets e} :=
        (hadd.comp (measurable_const.prodMk (hY₂ e))) (hsets e he)
      have hind : (fun ξ₂ ↦ B.indicator (1 : β × Ω₂ → ℝ≥0∞) (y, ξ₂)) =
          Set.indicator {ξ₂ | y + Y₂ e ξ₂ ∈ sets e} 1 := by
        ext ξ₂; simp [B, Set.indicator_apply]
      rw [hind, lintegral_indicator_one hs_m]
    rw [heq]
    exact (measurable_one.indicator hB).lintegral_prod_right'
  have hswap :
      (∫⁻ ξ₁, ∏ e ∈ S, g e (Y₁ e ξ₁) ∂μ₁) = ∏ e ∈ S, ∫⁻ ξ₁, g e (Y₁ e ξ₁) ∂μ₁ := by
    clear hInter_meas hm_pre hslice_eq
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e₀ T he₀ ih =>
      have hT_sets : ∀ e ∈ T, MeasurableSet (sets e) := fun e he ↦
        hsets e (Finset.mem_insert_of_mem he)
      let g' : ι → β → ℝ≥0∞ := fun e ↦ if e ∈ insert e₀ T then g e else fun _ ↦ 1
      have hg'_meas : ∀ e, Measurable (g' e) := fun e ↦ by
        dsimp only [g']; split_ifs with he
        · exact hg_meas e he
        · exact measurable_const
      have hi_g' : iIndepFun (fun e ξ₁ ↦ g' e (Y₁ e ξ₁)) μ₁ := hi₁.comp g' hg'_meas
      have hind_T := hi_g'.indepFun_finsetProd_of_notMem
        (fun e ↦ (hg'_meas e).comp (hY₁ e)) he₀
      have hT_eq : (∏ j ∈ T, fun ξ₁ ↦ g' j (Y₁ j ξ₁)) =
          fun ξ₁ ↦ ∏ j ∈ T, g j (Y₁ j ξ₁) := by
        funext ξ₁
        rw [Finset.prod_apply]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        dsimp only [g']
        rw [ite_eq_left (Finset.mem_insert_of_mem hj)]
      have hprod_meas : Measurable (∏ j ∈ T, fun ξ₁ ↦ g' j (Y₁ j ξ₁)) := by
        rw [hT_eq]
        exact Finset.measurable_prod T fun j hj ↦
          (hg_meas j (Finset.mem_insert_of_mem hj)).comp (hY₁ j)
      have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        hprod_meas ((hg'_meas e₀).comp (hY₁ e₀)) hind_T
      have he₀_eq : (fun ξ₁ ↦ g' e₀ (Y₁ e₀ ξ₁)) = fun ξ₁ ↦ g e₀ (Y₁ e₀ ξ₁) := by
        funext ξ₁; simp [g']
      simp_rw [Finset.prod_insert he₀]
      have hLHS : (fun ξ₁ ↦ g e₀ (Y₁ e₀ ξ₁) * ∏ j ∈ T, g j (Y₁ j ξ₁)) =
          (∏ j ∈ T, fun ξ₁ ↦ g' j (Y₁ j ξ₁)) * (g' e₀ ∘ Y₁ e₀) := by
        funext ξ₁
        rw [Pi.mul_apply, hT_eq]
        dsimp only [Function.comp_apply]
        rw [show g' e₀ (Y₁ e₀ ξ₁) = g e₀ (Y₁ e₀ ξ₁) from congrFun he₀_eq ξ₁, mul_comm]
      rw [hLHS, hmul, hT_eq]
      change (∫⁻ ξ₁, (∏ j ∈ T, g j (Y₁ j ξ₁)) ∂μ₁) *
          (∫⁻ ξ₁, g' e₀ (Y₁ e₀ ξ₁) ∂μ₁) = _
      rw [he₀_eq, ih hT_sets (fun e he ↦ hg_meas e (Finset.mem_insert_of_mem he)), mul_comm]
  rw [hswap]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [Measure.prod_apply (hm_pre e he)]
  rfl

/-- Independent Poisson splitting on `(0, t] = (0, u] ∪ (u, t]`: restricting `poissonPiMeasure r`
to `(0, t]` has the exact same joint law as independent uniformized Poisson realizations on `(0, u]`
and shifted `(0, b]` under `unifChannelMeasure r hr u × unifChannelMeasure r hr b`. -/
theorem identDistrib_split_unifChannelMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ι → ℝ) (hr : ∀ e, 0 < r e) {u b t : ℝ≥0} (hu : 0 < u) (hb : 0 < b) (ht : u + b = t) :
    IdentDistrib
      (fun (η : ι → Measure ℝ≥0) (e : ι) ↦ (η e).restrict (Ioc 0 t))
      (fun (p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι)) (e : ι) ↦
        unifToChannels u p.1 e + (unifToChannels b p.2 e).map (fun τ ↦ τ + u))
      (poissonPiMeasure r)
      ((unifChannelMeasure r hr u).prod (unifChannelMeasure r hr b)) := by
  let μ₁ := unifChannelMeasure r hr u
  let μ₂ := unifChannelMeasure r hr b
  let Y₁ : ι → Measure (ℝ≥0 × ι) → Measure ℝ≥0 := fun e ξ₁ ↦ unifToChannels u ξ₁ e
  let Y₂ : ι → Measure (ℝ≥0 × ι) → Measure ℝ≥0 := fun e ξ₂ ↦ (unifToChannels b ξ₂ e).map (· + u)
  have hm₁ : ∀ e, Measurable (Y₁ e) := fun e ↦
    (measurable_pi_apply e).comp (measurable_unifToChannels u)
  have hm_add : Measurable (fun τ : ℝ≥0 ↦ τ + u) := measurable_id.add measurable_const
  have hm₂ : ∀ e, Measurable (Y₂ e) := fun e ↦
    (Measure.measurable_map _ hm_add).comp
      ((measurable_pi_apply e).comp (measurable_unifToChannels b))
  have hi_poi : iIndepFun (fun e (η : ι → Measure ℝ≥0) ↦ (η e).restrict (Ioc 0 t))
      (poissonPiMeasure r) :=
    (iIndepFun_poissonPiMeasure r).comp (fun _ μ ↦ μ.restrict (Ioc 0 t))
      (fun _ ↦ measurable_measure_restrict measurableSet_Ioc)
  have hid_u := identDistrib_restrict_Ioc_unifChannelMeasure r hr hu
  have hid_b := identDistrib_restrict_Ioc_unifChannelMeasure r hr hb
  have hi₁ : iIndepFun Y₁ μ₁ := by
    have hpoi_u : iIndepFun (fun e (η : ι → Measure ℝ≥0) ↦ (η e).restrict (Ioc 0 u))
        (poissonPiMeasure r) :=
      (iIndepFun_poissonPiMeasure r).comp (fun _ μ ↦ μ.restrict (Ioc 0 u))
        (fun _ ↦ measurable_measure_restrict measurableSet_Ioc)
    exact iIndepFun_of_identDistrib hid_u
      (fun e ↦ (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e))
      hm₁ hpoi_u
  have hi₂_raw : iIndepFun (fun e ξ₂ ↦ unifToChannels b ξ₂ e) μ₂ := by
    have hpoi_b : iIndepFun (fun e (η : ι → Measure ℝ≥0) ↦ (η e).restrict (Ioc 0 b))
        (poissonPiMeasure r) :=
      (iIndepFun_poissonPiMeasure r).comp (fun _ μ ↦ μ.restrict (Ioc 0 b))
        (fun _ ↦ measurable_measure_restrict measurableSet_Ioc)
    exact iIndepFun_of_identDistrib hid_b
      (fun e ↦ (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e))
      (fun e ↦ (measurable_pi_apply e).comp (measurable_unifToChannels b)) hpoi_b
  have hi₂ : iIndepFun Y₂ μ₂ :=
    hi₂_raw.comp (fun _ μ ↦ μ.map (· + u)) (fun _ ↦ Measure.measurable_map _ hm_add)
  have hi_sum : iIndepFun (fun e p ↦ Y₁ e p.1 + Y₂ e p.2) (μ₁.prod μ₂) :=
    iIndepFun_add_prod measurable_measure_add hm₁ hm₂ hi₁ hi₂
  have hident_e : ∀ e : ι,
      IdentDistrib
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
        (fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ Y₁ e p.1 + Y₂ e p.2)
        (poissonPiMeasure r) (μ₁.prod μ₂) := by
    intro e
    have hp1 : IsPoissonRandomMeasure (poissonPiMeasure r)
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))
        ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) :=
      (isPoissonRandomMeasure_poissonPiMeasure r e).restrict measurableSet_Ioc
    have hp_u : IsPoissonRandomMeasure (μ₁.prod μ₂) (fun p ↦ Y₁ e p.1)
        ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 u)) := by
      have h0 : IsPoissonRandomMeasure (poissonPiMeasure r)
          (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 u))
          ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 u)) :=
        (isPoissonRandomMeasure_poissonPiMeasure r e).restrict measurableSet_Ioc
      have hid_e : IdentDistrib
          (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 u))
          (fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ Y₁ e p.1)
          (poissonPiMeasure r) (μ₁.prod μ₂) := by
        have hcomp := (hid_u.comp (measurable_pi_apply e))
        have hcomp_eq :
            (poissonPiMeasure r).map (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 u)) =
              μ₁.map (Y₁ e) := hcomp.map_eq
        refine ⟨((measurable_measure_restrict measurableSet_Ioc).comp
          (measurable_pi_apply e)).aemeasurable, ((hm₁ e).comp measurable_fst).aemeasurable, ?_⟩
        change _ = Measure.map ((Y₁ e) ∘ Prod.fst) (μ₁.prod μ₂)
        rw [hcomp_eq, ← Measure.map_map (hm₁ e) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      exact h0.of_identDistrib ((hm₁ e).comp measurable_fst) hid_e
    have hp_b : IsPoissonRandomMeasure (μ₁.prod μ₂) (fun p ↦ Y₂ e p.2)
        ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc u t)) := by
      have h0 : IsPoissonRandomMeasure (poissonPiMeasure r)
          (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 b))
          ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 b)) :=
        (isPoissonRandomMeasure_poissonPiMeasure r e).restrict measurableSet_Ioc
      have hid_e : IdentDistrib
          (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 b))
          (fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ unifToChannels b p.2 e)
          (poissonPiMeasure r) (μ₁.prod μ₂) := by
        let Y₂_raw : Measure (ℝ≥0 × ι) → Measure ℝ≥0 := fun ξ ↦ unifToChannels b ξ e
        have hm₂_raw : Measurable Y₂_raw :=
          (measurable_pi_apply e).comp (measurable_unifToChannels b)
        have hcomp := (hid_b.comp (measurable_pi_apply e))
        have hcomp_eq :
            (poissonPiMeasure r).map (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 b)) =
              μ₂.map Y₂_raw := hcomp.map_eq
        refine ⟨((measurable_measure_restrict measurableSet_Ioc).comp
          (measurable_pi_apply e)).aemeasurable,
          (hm₂_raw.comp measurable_snd).aemeasurable, ?_⟩
        change _ = Measure.map (Y₂_raw ∘ Prod.snd) (μ₁.prod μ₂)
        rw [hcomp_eq, ← Measure.map_map hm₂_raw measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
      have hmap := (h0.of_identDistrib
        (((measurable_pi_apply e).comp (measurable_unifToChannels b)).comp measurable_snd)
        hid_e).map hm_add
      have hint_eq :
          ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 b)).map (fun τ : ℝ≥0 ↦ τ + u) =
            (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc u t) := by
        rw [Measure.restrict_smul, Measure.map_smul _ hm_add.aemeasurable,
          map_add_nnvolume_restrict_Ioc ht, Measure.restrict_smul]
      rwa [hint_eq] at hmap
    let Npair : Fin 2 → (Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι)) → Measure ℝ≥0 :=
      fun j p ↦ if j = 0 then Y₁ e p.1 else Y₂ e p.2
    have hind_pair : iIndepFun Npair (μ₁.prod μ₂) := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · have hS_eq : S = ({0, 1} : Finset (Fin 2)) := by
          ext j; fin_cases j <;> simp [h0, h1]
        rw [hS_eq]
        have hInter_eq :
            (⋂ i ∈ ({0, 1} : Finset (Fin 2)), Npair i ⁻¹' sets i) =
              (Npair 0 ⁻¹' sets 0) ∩ (Npair 1 ⁻¹' sets 1) := by
          ext p; simp
        rw [hInter_eq, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
        have hpre0 : (Npair 0 ⁻¹' sets 0) = ((fun p ↦ p.1) ⁻¹' (Y₁ e ⁻¹' sets 0)) := rfl
        have hpre1 : (Npair 1 ⁻¹' sets 1) = ((fun p ↦ p.2) ⁻¹' (Y₂ e ⁻¹' sets 1)) := rfl
        rw [hpre0, hpre1]
        have hset0 : MeasurableSet (Y₁ e ⁻¹' sets 0) := hm₁ e (hsets 0 h0)
        have hset1 : MeasurableSet (Y₂ e ⁻¹' sets 1) := hm₂ e (hsets 1 h1)
        rw [show ((fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ p.1) ⁻¹' (Y₁ e ⁻¹' sets 0)) ∩
            ((fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ p.2) ⁻¹' (Y₂ e ⁻¹' sets 1)) =
            (Y₁ e ⁻¹' sets 0) ×ˢ (Y₂ e ⁻¹' sets 1) by ext p; simp,
          show ((fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ p.1) ⁻¹' (Y₁ e ⁻¹' sets 0)) =
            (Y₁ e ⁻¹' sets 0) ×ˢ Set.univ by ext p; simp,
          show ((fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ p.2) ⁻¹' (Y₂ e ⁻¹' sets 1)) =
            Set.univ ×ˢ (Y₂ e ⁻¹' sets 1) by ext p; simp]
        simp [Measure.prod_prod]
      · have hS_eq : S = ({0} : Finset (Fin 2)) := by
          ext j; fin_cases j <;> simp [h0, h1]
        rw [hS_eq]; simp
      · have hS_eq : S = ({1} : Finset (Fin 2)) := by
          ext j; fin_cases j <;> simp [h0, h1]
        rw [hS_eq]; simp
      · have hS_eq : S = (∅ : Finset (Fin 2)) := by
          ext j; fin_cases j <;> simp [h0, h1]
        rw [hS_eq]; simp [measure_univ]
    let Λ : Fin 2 → Measure ℝ≥0 := fun j ↦
      if j = 0 then (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 u)
      else (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc u t)
    have hsum_prm := isPoissonRandomMeasure_finsetSum (s := (Finset.univ : Finset (Fin 2)))
      (N := Npair) (Λ := Λ)
      (fun j _ ↦ by
        fin_cases j
        · exact hp_u
        · exact hp_b)
      (hind_pair.precomp Subtype.coe_injective)
    have hsum_fn : (fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦
        ∑ j ∈ (Finset.univ : Finset (Fin 2)), Npair j p) =
        fun p ↦ Y₁ e p.1 + Y₂ e p.2 := by
      ext p
      rw [Fin.sum_univ_two]
      rfl
    have hsum_lam :
        (∑ j ∈ (Finset.univ : Finset (Fin 2)), Λ j) =
          (ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t) := by
      rw [Fin.sum_univ_two]
      simp only [Λ, ↓reduceIte, Fin.isValue]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      have hunion : Ioc 0 u ∪ Ioc u t = Ioc 0 t := by
        ext τ; simp only [Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (ht ▸ le_self_add)⟩
          · exact ⟨hu.trans h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases le_or_gt τ u with hle | hgt
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hgt, h2⟩
      have hdisj : Disjoint (Ioc 0 u) (Ioc u t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
      rw [← hunion, Measure.restrict_union hdisj measurableSet_Ioc]
    rw [hsum_fn, hsum_lam] at hsum_prm
    have hm_poi_e : Measurable fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t) :=
      (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e)
    have hm_sum_e : Measurable fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦
        Y₁ e p.1 + Y₂ e p.2 :=
      measurable_measure_add.comp
        (((hm₁ e).comp measurable_fst).prodMk ((hm₂ e).comp measurable_snd))
    have : SigmaFinite ((ENNReal.ofReal (r e) • nnvolume).restrict (Ioc 0 t)) := by
      rw [← channelPoissonIntensity_def]; infer_instance
    exact ⟨hm_poi_e.aemeasurable, hm_sum_e.aemeasurable,
      hp1.hasLaw_poissonLaw.map_eq.trans hsum_prm.hasLaw_poissonLaw.map_eq.symm⟩
  have hm_poi : ∀ e : ι, Measurable fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t) :=
    fun e ↦ (measurable_measure_restrict measurableSet_Ioc).comp (measurable_pi_apply e)
  have hm_sum : ∀ e : ι, Measurable fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦
      Y₁ e p.1 + Y₂ e p.2 :=
    fun e ↦ measurable_measure_add.comp
      (((hm₁ e).comp measurable_fst).prodMk ((hm₂ e).comp measurable_snd))
  have hlaw_poi := hi_poi.hasLaw_pi (fun e ↦ hasLaw_map (hm_poi e).aemeasurable)
  have hlaw_sum := hi_sum.hasLaw_pi (fun e ↦ hasLaw_map (hm_sum e).aemeasurable)
  have hpi_eq :
      (Measure.pi fun e : ι ↦ (poissonPiMeasure r).map
        (fun η : ι → Measure ℝ≥0 ↦ (η e).restrict (Ioc 0 t))) =
      Measure.pi fun e : ι ↦ (μ₁.prod μ₂).map
        (fun p : Measure (ℝ≥0 × ι) × Measure (ℝ≥0 × ι) ↦ Y₁ e p.1 + Y₂ e p.2) := by
    congr 1; funext e; exact (hident_e e).map_eq
  refine ⟨(measurable_pi_iff.mpr hm_poi).aemeasurable,
    (measurable_pi_iff.mpr hm_sum).aemeasurable, ?_⟩
  rw [hlaw_poi.map_eq, hlaw_sum.map_eq, hpi_eq]

/-- Almost every infinite sequence of uniformized marks in `(0, 1] × ι` has strictly positive
timestamps in `(0, 1]` and pairwise distinct timestamps across all coordinates. -/
theorem ae_distinct_mem_Ioc_infinitePi_split {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    ∀ᵐ p : ℕ → ℝ≥0 × ι ∂Measure.infinitePi (fun _ ↦ unifSpaceMeasure r hr),
      (∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1) ∧
        (∀ i j : ℕ, i ≠ j → (p i).1 ≠ (p j).1) := by
  let P_inf : Measure (ℕ → ℝ≥0 × ι) := Measure.infinitePi fun _ ↦ unifSpaceMeasure r hr
  have h1 : ∀ᵐ p ∂P_inf, ∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1 := by
    rw [ae_all_iff]
    intro j
    have hmap : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ (p j).1) = unifTimeMeasure := by
      have hm1 : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ p j) = unifSpaceMeasure r hr :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ unifSpaceMeasure r hr) j
      change P_inf.map (Prod.fst ∘ fun p : ℕ → ℝ≥0 × ι ↦ p j) = unifTimeMeasure
      rw [← Measure.map_map measurable_fst (measurable_pi_apply j), hm1, unifSpaceMeasure_def,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hmem : ∀ᵐ u ∂unifTimeMeasure, 0 < u ∧ u ≤ 1 := ae_mem_Ioc_unifTimeMeasure
    rw [← hmap] at hmem
    exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply j)).aemeasurable hmem
  have h2 : ∀ᵐ p ∂P_inf, ∀ i j : ℕ, i ≠ j → (p i).1 ≠ (p j).1 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h ↦ False.elim (h rfl)
    · have hpair : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) =
          unifTimeMeasure.prod unifTimeMeasure := by
        have hm := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ unifSpaceMeasure r hr) hij
        have hcomp : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) =
            (P_inf.map (fun p ↦ (p i, p j))).map (Prod.map Prod.fst Prod.fst) := by
          rw [Measure.map_map (measurable_fst.prodMap measurable_fst)
            ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
          rfl
        rw [hcomp, hm, unifSpaceMeasure_def,
          ← Measure.map_prod_map (unifTimeMeasure.prod (channelMarkMeasure r hr))
            (unifTimeMeasure.prod (channelMarkMeasure r hr)) measurable_fst measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hdiag : (unifTimeMeasure.prod unifTimeMeasure) {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = 0 := by
        have hs : MeasurableSet {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        rw [Measure.prod_apply hs]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
        have hpre : Prod.mk x ⁻¹' {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = {x} := by
          ext y; simp [eq_comm]
        change unifTimeMeasure (Prod.mk x ⁻¹' {z : ℝ≥0 × ℝ≥0 | z.1 = z.2}) = 0
        rw [hpre, unifTimeMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null Set.inter_subset_left (NullSingletonClass.measure_singleton x)
      have hm_pair : Measurable (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) :=
        (measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j))
      rw [← hpair, Measure.map_apply hm_pair
        (measurableSet_eq_fun measurable_fst measurable_snd)] at hdiag
      filter_upwards [compl_mem_ae_iff.mpr hdiag] with p hp _
      exact hp
  exact h1.and h2

private lemma sorted_eq_of_perm_of_nodup_fst {α : Type*} :
    ∀ (l₁ l₂ : List (ℝ≥0 × α)),
      l₁.Perm l₂ →
      l₁.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      l₂.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      (l₁.map Prod.fst).Nodup →
      l₁ = l₂
  | [], l₂, hperm, _, _, _ => hperm.nil_eq
  | _ :: _, [], hperm, _, _, _ => absurd hperm.symm.nil_eq (by simp)
  | a :: as, b :: bs, hperm, hp₁, hp₂, hnd => by
    have ha_in : a ∈ b :: bs := hperm.mem_iff.mp List.mem_cons_self
    have hb_in : b ∈ a :: as := hperm.mem_iff.mpr List.mem_cons_self
    have hab : b.1 ≤ a.1 := by
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₂).1 a ha_bs
    have hba : a.1 ≤ b.1 := by
      rcases List.mem_cons.mp hb_in with rfl | hb_as
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₁).1 b hb_as
    have hfst : a.1 = b.1 := le_antisymm hba hab
    have hab_eq : a = b := by
      rcases List.mem_cons.mp hb_in with h | hb_as
      · exact h.symm
      · have hmem : a.1 ∈ as.map Prod.fst := List.mem_map.mpr ⟨b, hb_as, hfst.symm⟩
        rw [List.map_cons, List.nodup_cons] at hnd
        exact False.elim (hnd.1 hmem)
    subst hab_eq
    congr 1
    exact sorted_eq_of_perm_of_nodup_fst as bs hperm.cons_inv
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      (List.nodup_cons.mp (by simpa using hnd)).2

private lemma restrict_finset_sum {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (F : ι → Measure α) (A : Set α) :
    (∑ j ∈ s, F j).restrict A = ∑ j ∈ s, (F j).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.restrict_add, ih, Finset.sum_insert ha]

private lemma map_finset_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (F : ι → Measure α) (f : α → β) (hf : Measurable f) :
    (∑ j ∈ s, F j).map f = ∑ j ∈ s, (F j).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- Chronological concatenation identity for `orderedChannelEventsOn` under split atomic Dirac
Poisson point-process realizations on `(0, u]` and shifted `(0, b]`. -/
theorem orderedChannelEventsOn_split_dirac {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    {u b t : ℝ≥0} (hu : 0 < u) (hb : 0 < b) (ht_sum : u + b = t)
    (m₁ m₂ : ℕ) (p₁ p₂ : ℕ → ℝ≥0 × ι)
    (hp₁_mem : ∀ j ∈ Finset.range m₁, 0 < (p₁ j).1 ∧ (p₁ j).1 ≤ 1)
    (hp₁_inj : ∀ i ∈ Finset.range m₁, ∀ j ∈ Finset.range m₁, i ≠ j → (p₁ i).1 ≠ (p₁ j).1)
    (hp₂_mem : ∀ j ∈ Finset.range m₂, 0 < (p₂ j).1 ∧ (p₂ j).1 ≤ 1)
    (hp₂_inj : ∀ i ∈ Finset.range m₂, ∀ j ∈ Finset.range m₂, i ≠ j → (p₂ i).1 ≠ (p₂ j).1) :
    let ξ₁ : Measure (ℝ≥0 × ι) := ∑ j ∈ Finset.range m₁, Measure.dirac (p₁ j)
    let ξ₂ : Measure (ℝ≥0 × ι) := ∑ j ∈ Finset.range m₂, Measure.dirac (p₂ j)
    orderedChannelEventsOn 0 t
        (fun e ↦ unifToChannels u ξ₁ e + (unifToChannels b ξ₂ e).map (fun τ ↦ τ + u)) =
      orderedChannelEventsOn 0 u (unifToChannels u ξ₁) ++
        (orderedChannelEventsOn 0 b (unifToChannels b ξ₂)).map (fun r ↦ (r.1 + u, r.2)) := by
  classical
  intro ξ₁ ξ₂
  have ht_pos : 0 < t := ht_sum ▸ add_pos hu hb
  have ht_ne : t ≠ 0 := ht_pos.ne'
  let q : ℕ → ℝ≥0 × ι := fun k ↦
    if k < m₁ then ((u / t) * (p₁ k).1, (p₁ k).2)
    else ((b * (p₂ (k - m₁)).1 + u) / t, (p₂ (k - m₁)).2)
  have hq_mem : ∀ k ∈ Finset.range (m₁ + m₂), 0 < (q k).1 ∧ (q k).1 ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    dsimp only [q]
    split_ifs with hkm
    · have hk1 := hp₁_mem k (Finset.mem_range.mpr hkm)
      refine ⟨mul_pos (div_pos hu ht_pos) hk1.1, ?_⟩
      calc (u / t) * (p₁ k).1 ≤ (u / t) * 1 := mul_le_mul_of_nonneg_left hk1.2 zero_le
        _ = u / t := mul_one _
        _ ≤ 1 := div_le_one_of_le₀ (ht_sum ▸ le_self_add) zero_le
    · have hk2 := hp₂_mem (k - m₁) (Finset.mem_range.mpr (by omega))
      refine ⟨div_pos (add_pos_of_nonneg_of_pos (mul_nonneg zero_le zero_le) hu) ht_pos, ?_⟩
      rw [div_le_one ht_pos]
      calc b * (p₂ (k - m₁)).1 + u ≤ b * 1 + u :=
            add_le_add (mul_le_mul_of_nonneg_left hk2.2 zero_le) le_rfl
        _ = t := by rw [mul_one, add_comm, ht_sum]
  have hq_inj : ∀ i ∈ Finset.range (m₁ + m₂), ∀ j ∈ Finset.range (m₁ + m₂),
      i ≠ j → (q i).1 ≠ (q j).1 := by
    intro i hi j hj hij heq
    rw [Finset.mem_range] at hi hj
    by_cases hi1 : i < m₁ <;> by_cases hj1 : j < m₁
    · simp only [q, hi1, hj1, ↓reduceIte] at heq
      exact hp₁_inj i (Finset.mem_range.mpr hi1) j (Finset.mem_range.mpr hj1) hij
        (mul_left_cancel₀ (div_pos hu ht_pos).ne' heq)
    · simp only [q, hi1, hj1, ↓reduceIte] at heq
      have hi_mem := hp₁_mem i (Finset.mem_range.mpr hi1)
      have hj_mem := hp₂_mem (j - m₁) (Finset.mem_range.mpr (by omega))
      have hle : (u / t) * (p₁ i).1 ≤ u / t := by
        simpa using mul_le_mul_of_nonneg_left hi_mem.2 (div_pos hu ht_pos).le
      have hgt : u / t < (b * (p₂ (j - m₁)).1 + u) / t :=
        div_lt_div_of_pos_right (lt_add_of_pos_left u (mul_pos hb hj_mem.1)) ht_pos
      exact absurd (heq.symm.trans_le hle) (not_le_of_gt hgt)
    · simp only [q, hi1, hj1, ↓reduceIte] at heq
      have hi_mem := hp₂_mem (i - m₁) (Finset.mem_range.mpr (by omega))
      have hj_mem := hp₁_mem j (Finset.mem_range.mpr hj1)
      have hle : (u / t) * (p₁ j).1 ≤ u / t := by
        simpa using mul_le_mul_of_nonneg_left hj_mem.2 (div_pos hu ht_pos).le
      have hgt : u / t < (b * (p₂ (i - m₁)).1 + u) / t :=
        div_lt_div_of_pos_right (lt_add_of_pos_left u (mul_pos hb hi_mem.1)) ht_pos
      exact absurd (heq.trans_le hle) (not_le_of_gt hgt)
    · simp only [q, hi1, hj1, ↓reduceIte] at heq
      have h1 : b * (p₂ (i - m₁)).1 + u = b * (p₂ (j - m₁)).1 + u :=
        div_left_inj₀ ht_ne |>.mp heq
      have h2 : (p₂ (i - m₁)).1 = (p₂ (j - m₁)).1 :=
        mul_left_cancel₀ hb.ne' (add_right_cancel h1)
      exact hp₂_inj (i - m₁) (Finset.mem_range.mpr (by omega))
        (j - m₁) (Finset.mem_range.mpr (by omega)) (by omega) h2
  have hm_mul : ∀ c : ℝ≥0, Measurable (fun p : ℝ≥0 × ι ↦ c * p.1) := fun _ ↦
    measurable_const.mul measurable_fst
  have hm_add : Measurable (fun τ : ℝ≥0 ↦ τ + u) := measurable_id.add measurable_const
  have hchan_eq : ∀ e : ι,
      unifToChannels t (∑ k ∈ Finset.range (m₁ + m₂), Measure.dirac (q k)) e =
        unifToChannels u ξ₁ e + (unifToChannels b ξ₂ e).map (fun τ ↦ τ + u) := by
    intro e
    have hsplit_sum :
        (∑ k ∈ Finset.range (m₁ + m₂), Measure.dirac (q k)) =
          (∑ j ∈ Finset.range m₁, Measure.dirac (q j)) +
            ∑ j ∈ Finset.range m₂, Measure.dirac (q (m₁ + j)) := by
      rw [Finset.sum_range_add]
    have hres_add : ∀ (ν₁ ν₂ : Measure (ℝ≥0 × ι)),
        unifToChannels t (ν₁ + ν₂) e = unifToChannels t ν₁ e + unifToChannels t ν₂ e := by
      intro ν₁ ν₂
      simp only [unifToChannels_def, Measure.restrict_add]
      exact Measure.map_add _ _ (hm_mul t)
    rw [hsplit_sum, hres_add]
    congr 1
    · simp only [unifToChannels_def, ξ₁]
      rw [restrict_finset_sum, restrict_finset_sum,
        map_finset_sum _ _ _ (hm_mul t), map_finset_sum _ _ _ (hm_mul u)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m₁ := Finset.mem_range.mp hj
      have hq_val : q j = ((u / t) * (p₁ j).1, (p₁ j).2) := by simp [q, hjm]
      rw [hq_val, MeasureTheory.restrict_dirac, MeasureTheory.restrict_dirac]
      by_cases he : (p₁ j).2 = e
      · simp only [Set.mem_ofPred_eq, he, ↓reduceIte]
        rw [Measure.map_dirac' (hm_mul t), Measure.map_dirac' (hm_mul u)]
        congr 1
        dsimp only
        rw [← mul_assoc, mul_div_cancel₀ _ ht_ne]
      · simp [Set.mem_ofPred_eq, he]
    · simp only [unifToChannels_def, ξ₂]
      rw [restrict_finset_sum, restrict_finset_sum,
        map_finset_sum _ _ _ (hm_mul t), map_finset_sum _ _ _ (hm_mul b),
        map_finset_sum _ _ _ hm_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot : ¬ (m₁ + j < m₁) := by omega
      have hsub_id : m₁ + j - m₁ = j := Nat.add_sub_cancel_left m₁ j
      have hq_val : q (m₁ + j) = ((b * (p₂ j).1 + u) / t, (p₂ j).2) := by
        simp [q, hnot, hsub_id]
      rw [hq_val, MeasureTheory.restrict_dirac, MeasureTheory.restrict_dirac]
      by_cases he : (p₂ j).2 = e
      · simp only [Set.mem_ofPred_eq, he, ↓reduceIte]
        rw [Measure.map_dirac' (hm_mul t), Measure.map_dirac' (hm_mul b),
          Measure.map_dirac' hm_add]
        congr 1
        dsimp only
        rw [mul_div_cancel₀ _ ht_ne]
      · simp [Set.mem_ofPred_eq, he]
  have hchan_fun :
      (fun e ↦ unifToChannels u ξ₁ e + (unifToChannels b ξ₂ e).map (fun τ ↦ τ + u)) =
        unifToChannels t (∑ k ∈ Finset.range (m₁ + m₂), Measure.dirac (q k)) :=
    funext fun e ↦ (hchan_eq e).symm
  rw [hchan_fun,
    orderedChannelEventsOn_unifToChannels_eq ht_pos (m₁ + m₂) q hq_mem hq_inj,
    orderedChannelEventsOn_unifToChannels_eq hu m₁ p₁ hp₁_mem hp₁_inj,
    orderedChannelEventsOn_unifToChannels_eq hb m₂ p₂ hp₂_mem hp₂_inj]
  let leq : (ℝ≥0 × ι) → (ℝ≥0 × ι) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  let L₀ := ((List.range m₁).map p₁).mergeSort leq
  let R₀ := ((List.range m₂).map p₂).mergeSort leq
  let L := L₀.map (fun r ↦ ((u / t) * r.1, r.2))
  let R := R₀.map (fun r ↦ ((b * r.1 + u) / t, r.2))
  have hperm_L₀ : ((List.range m₁).map p₁).Perm L₀ := (List.mergeSort_perm _ _).symm
  have hperm_R₀ : ((List.range m₂).map p₂).Perm R₀ := (List.mergeSort_perm _ _).symm
  have hperm_all :
      (((List.range (m₁ + m₂)).map q).mergeSort leq).Perm (L ++ R) := by
    refine (List.mergeSort_perm _ _).trans ?_
    rw [List.range_add, List.map_append, List.map_map]
    have hL_eq : (List.range m₁).map q =
        ((List.range m₁).map p₁).map (fun r ↦ ((u / t) * r.1, r.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj ↦ ?_
      have hjm : j < m₁ := List.mem_range.mp hj
      simp [q, hjm]
    have hR_eq : (List.range m₂).map (q ∘ (m₁ + ·)) =
        ((List.range m₂).map p₂).map (fun r ↦ ((b * r.1 + u) / t, r.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      have hnot : ¬ (m₁ + j < m₁) := by omega
      simp [q, hnot]
    rw [hL_eq, hR_eq]
    exact (hperm_L₀.map _).append (hperm_R₀.map _)
  have hpair_lhs : (((List.range (m₁ + m₂)).map q).mergeSort leq).Pairwise
      (fun x y ↦ x.1 ≤ y.1) := by
    simpa [leq] using (List.pairwise_mergeSort' (r := fun x y : ℝ≥0 × ι ↦ x.1 ≤ y.1) _)
  have hpair_L₀ : L₀.Pairwise (fun x y ↦ x.1 ≤ y.1) := by
    simpa [L₀, leq] using (List.pairwise_mergeSort' (r := fun x y : ℝ≥0 × ι ↦ x.1 ≤ y.1) _)
  have hpair_R₀ : R₀.Pairwise (fun x y ↦ x.1 ≤ y.1) := by
    simpa [R₀, leq] using (List.pairwise_mergeSort' (r := fun x y : ℝ≥0 × ι ↦ x.1 ≤ y.1) _)
  have hpair_L : L.Pairwise (fun x y ↦ x.1 ≤ y.1) := by
    rw [List.pairwise_map]
    exact hpair_L₀.imp fun hxy ↦ mul_le_mul_of_nonneg_left hxy zero_le
  have hpair_R : R.Pairwise (fun x y ↦ x.1 ≤ y.1) := by
    rw [List.pairwise_map]
    exact hpair_R₀.imp fun hxy ↦
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hxy zero_le) le_rfl) zero_le
  have hcross : ∀ x ∈ L, ∀ y ∈ R, x.1 ≤ y.1 := by
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases List.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    have hx_in : x₀ ∈ (List.range m₁).map p₁ := hperm_L₀.symm.mem_iff.mp hx₀
    have hy_in : y₀ ∈ (List.range m₂).map p₂ := hperm_R₀.symm.mem_iff.mp hy₀
    rcases List.mem_map.mp hx_in with ⟨j₁, hj₁, rfl⟩
    rcases List.mem_map.mp hy_in with ⟨j₂, hj₂, rfl⟩
    have hj₁_mem := hp₁_mem j₁ (Finset.mem_range.mpr (List.mem_range.mp hj₁))
    have hj₂_mem := hp₂_mem j₂ (Finset.mem_range.mpr (List.mem_range.mp hj₂))
    have hx_le : (u / t) * (p₁ j₁).1 ≤ u / t := by
      simpa using mul_le_mul_of_nonneg_left hj₁_mem.2 zero_le
    have hy_gt : u / t < (b * (p₂ j₂).1 + u) / t :=
      div_lt_div_of_pos_right (lt_add_of_pos_left u (mul_pos hb hj₂_mem.1)) ht_pos
    exact hx_le.trans hy_gt.le
  have hpair_rhs : (L ++ R).Pairwise (fun x y ↦ x.1 ≤ y.1) :=
    List.pairwise_append.mpr ⟨hpair_L, hpair_R, hcross⟩
  have hnd : ((((List.range (m₁ + m₂)).map q).mergeSort leq).map Prod.fst).Nodup := by
    have hperm_fst :
        ((((List.range (m₁ + m₂)).map q).mergeSort leq).map Prod.fst).Perm
          ((List.range (m₁ + m₂)).map fun k ↦ (q k).1) := by
      have hp := (List.mergeSort_perm ((List.range (m₁ + m₂)).map q) leq).map Prod.fst
      simpa [List.map_map, Function.comp_def] using hp
    refine hperm_fst.nodup_iff.mpr ?_
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    by_contra hne
    exact hq_inj i (Finset.mem_range.mpr (List.mem_range.mp hi))
      j (Finset.mem_range.mpr (List.mem_range.mp hj)) hne heq
  have hsort_eq : ((List.range (m₁ + m₂)).map q).mergeSort leq = L ++ R :=
    sorted_eq_of_perm_of_nodup_fst _ _ hperm_all hpair_lhs hpair_rhs hnd
  rw [hsort_eq, List.map_append]
  congr 1
  · simp only [L, List.map_map]
    refine List.map_congr_left fun r _ ↦ ?_
    ext
    · dsimp only [Function.comp_apply]
      rw [← mul_assoc, mul_div_cancel₀ _ ht_ne]
    · rfl
  · simp only [R, List.map_map]
    refine List.map_congr_left fun r _ ↦ ?_
    ext
    · dsimp only [Function.comp_apply]
      rw [mul_div_cancel₀ _ ht_ne]
    · rfl

end IntervalSplitting

end Papers.arxiv_2501_13086
