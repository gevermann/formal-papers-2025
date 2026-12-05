/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Trim
public import Papers.arxiv_2505_16343.PhaseSpace

/-!
# Random Data, Product Probability Spaces, Random Neural Field Problem, and `prop:kappaEst`

Formalizes the product probability setting (`hyp:independence`), the Random Neural Field problem
(`prob:NRNF`, `eq:NRNFOp`, `prob:C1Rgularity`, `prob:probabilityOne`), and all six statements of
`prop:kappaEst` from Section 3 of *Neural Field Equations with random data* (`arXiv:2505.16343`):

1. **Product probability spaces (`EventOmega`, `eventMeasure`)**: `Ω_w × Ω_g × Ω_v` when
   `mode = .linear` (`L = 1`) and `Ω_w × Ω_f × Ω_g × Ω_v` when `mode = .nonlinear` (`L = 0`),
   with canonical `MeasurePreserving` projections `eventW`, `eventF`, `eventG`, `eventV` and
   product sub-`σ`-algebra trim compatibility `eventMeasure_trim_eq`.
2. **Random Neural Field problem (`IsNRNFSolution`, `prob:NRNF`)**: strong `C¹(J, X)`-valued
   measurability and `ℙ`-a.s. satisfaction of `u'(t, ω) = N(t, u(t, ω), ω)` with `u(0, ω) = v(ω)`.
3. **Random-data bounds and measurability (`prop:kappaEst`)**: strong measurability of `κ_w`,
   `W` (in `H(W)` and `BL(X)`), `κ_g`, `κ_v`, `κ_f`, `κ_{f'}`, `κ_N`, `B_N`, the trajectory-wise
   Nemytskii measurability (`prop:NemitskiProperties`), and the vector-field Lipschitz and norm
   estimates (`prop:NProperties`, `eq:LipN`, `eq:BoundN`).

## Main declarations

* `Papers.arxiv_2505_16343.EventOmega`, `Papers.arxiv_2505_16343.eventMeasure`,
  `Papers.arxiv_2505_16343.eventW`, `Papers.arxiv_2505_16343.eventF`,
  `Papers.arxiv_2505_16343.eventG`, `Papers.arxiv_2505_16343.eventV`,
  `Papers.arxiv_2505_16343.prodSubSigma`, `Papers.arxiv_2505_16343.eventMeasure_trim_eq`.
* `Papers.arxiv_2505_16343.κw`, `Papers.arxiv_2505_16343.κg`,
  `Papers.arxiv_2505_16343.κv`, `Papers.arxiv_2505_16343.κf`,
  `Papers.arxiv_2505_16343.κf'`, `Papers.arxiv_2505_16343.randW`,
  `Papers.arxiv_2505_16343.κN`, `Papers.arxiv_2505_16343.BN`.
* `Papers.arxiv_2505_16343.randVectorField`, `Papers.arxiv_2505_16343.IsNRNFSolution`.
* `Papers.arxiv_2505_16343.aestronglyMeasurable_randW_range`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_nemytskii_traj`,
  `Papers.arxiv_2505_16343.norm_randVectorField_sub_le`,
  `Papers.arxiv_2505_16343.norm_randVectorField_le`.

## Source correspondence

* `hyp:independence` (`manuscript.tex:682-696`): `EventOmega`, `eventMeasure`.
* `prob:NRNF`, `eq:NRNFOp`, `prob:C1Rgularity`, `prob:probabilityOne` (`manuscript.tex:783-813`):
  `IsNRNFSolution`.
* `hyp:randomData` (`manuscript.tex:894-910`): `IsStrongRandomVariable` hypotheses on `w, g, v, f`.
* `prop:kappaEst` (`manuscript.tex:927-1019`): all six statements and `eq:LipN`, `eq:BoundN`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2505_16343

/-! ### Section 1: Product probability spaces (`hyp:independence`) -/

universe u

section ProductProbability

/-- Product sample space `Ω = ∏_{α ∈ U} Ω_α` (`hyp:independence`): `Ω_w × Ω_g × Ω_v` for
`L = 1` (`.linear`), and `Ω_w × Ω_f × Ω_g × Ω_v` for `L = 0` (`.nonlinear`). -/
abbrev EventOmega (mode : ModelMode) (Ωw Ωf Ωg Ωv : Type u) : Type u :=
  ModelMode.casesOn mode (Ωw × Ωg × Ωv) (Ωw × Ωf × Ωg × Ωv)

instance instMeasurableSpaceEventOmega (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] :
    MeasurableSpace (EventOmega mode Ωw Ωf Ωg Ωv) :=
  ModelMode.casesOn (motive := fun m ↦ MeasurableSpace (EventOmega m Ωw Ωf Ωg Ωv)) mode
    (inferInstanceAs (MeasurableSpace (Ωw × Ωg × Ωv)))
    (inferInstanceAs (MeasurableSpace (Ωw × Ωf × Ωg × Ωv)))

/-- Product probability measure `ℙ = ∏_{α ∈ U} ℙ_α` on `EventOmega mode Ωw Ωf Ωg Ωv`. -/
def eventMeasure (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) :
    Measure (EventOmega mode Ωw Ωf Ωg Ωv) :=
  ModelMode.casesOn (motive := fun m ↦ Measure (EventOmega m Ωw Ωf Ωg Ωv)) mode
    (μw.prod (μg.prod μv))
    (μw.prod (μf.prod (μg.prod μv)))

instance instIsProbabilityMeasureEventMeasure (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] :
    IsProbabilityMeasure (eventMeasure mode μw μf μg μv) := by
  cases mode with
  | linear =>
      change IsProbabilityMeasure (μw.prod (μg.prod μv))
      infer_instance
  | nonlinear =>
      change IsProbabilityMeasure (μw.prod (μf.prod (μg.prod μv)))
      infer_instance

/-- Projection `ω ↦ ω_w`. -/
def eventW (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} (ω : EventOmega mode Ωw Ωf Ωg Ωv) : Ωw :=
  match mode with
  | .linear => ω.1
  | .nonlinear => ω.1

/-- Projection `ω ↦ ω_g`. -/
def eventG (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} (ω : EventOmega mode Ωw Ωf Ωg Ωv) : Ωg :=
  match mode with
  | .linear => ω.2.1
  | .nonlinear => ω.2.2.1

/-- Projection `ω ↦ ω_v`. -/
def eventV (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} (ω : EventOmega mode Ωw Ωf Ωg Ωv) : Ωv :=
  match mode with
  | .linear => ω.2.2
  | .nonlinear => ω.2.2.2

/-- Projection `ω ↦ ω_f` in the nonlinear mode. -/
def eventF {Ωw Ωf Ωg Ωv : Type u} (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) : Ωf :=
  ω.2.1

/-- Firing-rate evaluation `f(ω_f)` for `.nonlinear` and `0` (unused) for `.linear`. -/
def eventFOrZero (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    (f : Ωf → BoundedContDiffOne) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : BoundedContDiffOne :=
  match mode with
  | .linear => 0
  | .nonlinear => f (eventF ω)

@[simp]
theorem eventFOrZero_linear {Ωw Ωf Ωg Ωv : Type u}
    (f : Ωf → BoundedContDiffOne) (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    eventFOrZero .linear f ω = 0 := rfl

@[simp]
theorem eventFOrZero_nonlinear {Ωw Ωf Ωg Ωv : Type u}
    (f : Ωf → BoundedContDiffOne) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    eventFOrZero .nonlinear f ω = f (eventF ω) := rfl

theorem measurable_eventW (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] :
    Measurable (eventW mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv)) := by
  cases mode <;> exact measurable_fst

theorem measurable_eventG (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] :
    Measurable (eventG mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv)) := by
  cases mode
  · exact measurable_fst.comp measurable_snd
  · exact measurable_fst.comp (measurable_snd.comp measurable_snd)

theorem measurable_eventV (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] :
    Measurable (eventV mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv)) := by
  cases mode
  · exact measurable_snd.comp measurable_snd
  · exact measurable_snd.comp (measurable_snd.comp measurable_snd)

theorem measurable_eventF {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] :
    Measurable (eventF (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv)) :=
  measurable_fst.comp measurable_snd

theorem measurePreserving_eventW (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] :
    MeasurePreserving (eventW mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv))
      (eventMeasure mode μw μf μg μv) μw := by
  cases mode
  · change MeasurePreserving (Prod.fst : Ωw × Ωg × Ωv → Ωw) (μw.prod (μg.prod μv)) μw
    exact MeasureTheory.measurePreserving_fst
  · change MeasurePreserving (Prod.fst : Ωw × Ωf × Ωg × Ωv → Ωw)
      (μw.prod (μf.prod (μg.prod μv))) μw
    exact MeasureTheory.measurePreserving_fst

theorem measurePreserving_eventG (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf] [SFinite μg] [IsProbabilityMeasure μv] :
    MeasurePreserving (eventG mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv))
      (eventMeasure mode μw μf μg μv) μg := by
  cases mode
  · change MeasurePreserving (Prod.fst ∘ Prod.snd : Ωw × Ωg × Ωv → Ωg)
      (μw.prod (μg.prod μv)) μg
    exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  · change MeasurePreserving (Prod.fst ∘ Prod.snd ∘ Prod.snd : Ωw × Ωf × Ωg × Ωv → Ωg)
      (μw.prod (μf.prod (μg.prod μv))) μg
    exact MeasureTheory.measurePreserving_fst.comp
      (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)

theorem measurePreserving_eventV (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [SFinite μv] :
    MeasurePreserving (eventV mode (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv))
      (eventMeasure mode μw μf μg μv) μv := by
  cases mode
  · change MeasurePreserving (Prod.snd ∘ Prod.snd : Ωw × Ωg × Ωv → Ωv)
      (μw.prod (μg.prod μv)) μv
    exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
  · change MeasurePreserving (Prod.snd ∘ Prod.snd ∘ Prod.snd : Ωw × Ωf × Ωg × Ωv → Ωv)
      (μw.prod (μf.prod (μg.prod μv))) μv
    exact MeasureTheory.measurePreserving_snd.comp
      (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)

theorem measurePreserving_eventF {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [SFinite μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] :
    MeasurePreserving (eventF (Ωw := Ωw) (Ωf := Ωf) (Ωg := Ωg) (Ωv := Ωv))
      (eventMeasure .nonlinear μw μf μg μv) μf := by
  change MeasurePreserving (Prod.fst ∘ Prod.snd : Ωw × Ωf × Ωg × Ωv → Ωf)
    (μw.prod (μf.prod (μg.prod μv))) μf
  exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd

/-- Product sub-`σ`-algebra `G = ∏_{α ∈ U} G_α` on `EventOmega` (`cor:subSigma`). -/
@[instance_reducible]
def prodSubSigma (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv) :
    MeasurableSpace (EventOmega mode Ωw Ωf Ωg Ωv) :=
  ModelMode.casesOn (motive := fun m ↦ MeasurableSpace (EventOmega m Ωw Ωf Ωg Ωv)) mode
    (Gw.prod (Gg.prod Gv))
    (Gw.prod (Gf.prod (Gg.prod Gv)))

theorem prodSubSigma_le (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    {Gw : MeasurableSpace Ωw} {Gf : MeasurableSpace Ωf}
    {Gg : MeasurableSpace Ωg} {Gv : MeasurableSpace Ωv}
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv) :
    prodSubSigma mode Gw Gf Gg Gv ≤ instMeasurableSpaceEventOmega mode := by
  cases mode with
  | linear => exact MeasurableSpace.prod_mono hmw (MeasurableSpace.prod_mono hmg hmv)
  | nonlinear =>
      exact MeasurableSpace.prod_mono hmw
        (MeasurableSpace.prod_mono hmf (MeasurableSpace.prod_mono hmg hmv))

theorem eventMeasure_trim_eq (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    {Gw : MeasurableSpace Ωw} {Gf : MeasurableSpace Ωf}
    {Gg : MeasurableSpace Ωg} {Gv : MeasurableSpace Ωv}
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsFiniteMeasure μw] [IsFiniteMeasure μf] [IsFiniteMeasure μg] [IsFiniteMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv) :
    @Measure.trim (EventOmega mode Ωw Ωf Ωg Ωv)
        (prodSubSigma mode Gw Gf Gg Gv) (instMeasurableSpaceEventOmega mode)
        (eventMeasure mode μw μf μg μv) (prodSubSigma_le mode hmw hmf hmg hmv) =
      @eventMeasure mode Ωw Ωf Ωg Ωv Gw Gf Gg Gv
        (μw.trim hmw) (μf.trim hmf) (μg.trim hmg) (μv.trim hmv) := by
  cases mode with
  | linear =>
      change (μw.prod (μg.prod μv)).trim
          (MeasurableSpace.prod_mono hmw (MeasurableSpace.prod_mono hmg hmv)) =
        @Measure.prod Ωw (Ωg × Ωv) Gw (Gg.prod Gv) (μw.trim hmw)
          (@Measure.prod Ωg Ωv Gg Gv (μg.trim hmg) (μv.trim hmv))
      symm
      rw [@prod_trim_eq_trim_prod Ωg Ωv Gg Gv mg mv μg μv _ _ hmg hmv]
      exact @prod_trim_eq_trim_prod Ωw (Ωg × Ωv) Gw (Gg.prod Gv) mw (mg.prod mv)
        μw (μg.prod μv) _ _ hmw (MeasurableSpace.prod_mono hmg hmv)
  | nonlinear =>
      change (μw.prod (μf.prod (μg.prod μv))).trim
          (MeasurableSpace.prod_mono hmw
            (MeasurableSpace.prod_mono hmf (MeasurableSpace.prod_mono hmg hmv))) =
        @Measure.prod Ωw (Ωf × Ωg × Ωv) Gw (Gf.prod (Gg.prod Gv)) (μw.trim hmw)
          (@Measure.prod Ωf (Ωg × Ωv) Gf (Gg.prod Gv) (μf.trim hmf)
            (@Measure.prod Ωg Ωv Gg Gv (μg.trim hmg) (μv.trim hmv)))
      symm
      rw [@prod_trim_eq_trim_prod Ωg Ωv Gg Gv mg mv μg μv _ _ hmg hmv]
      rw [@prod_trim_eq_trim_prod Ωf (Ωg × Ωv) Gf (Gg.prod Gv) mf (mg.prod mv)
        μf (μg.prod μv) _ _ hmf (MeasurableSpace.prod_mono hmg hmv)]
      exact @prod_trim_eq_trim_prod Ωw (Ωf × Ωg × Ωv) Gw (Gf.prod (Gg.prod Gv))
        mw (mf.prod (mg.prod mv)) μw (μf.prod (μg.prod μv)) _ _
        hmw (MeasurableSpace.prod_mono hmf (MeasurableSpace.prod_mono hmg hmv))

end ProductProbability

/-! ### Section 2: Random-data norms, random operators, and `prob:NRNF` -/

section ProblemAndNorms

/-- Kernel norm random variable `κ_w(ω_w) = ‖w(ω_w)‖_W`. -/
def κw {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) : ℝ :=
  ‖w ω‖

theorem κw_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    κw w ω = ‖w ω‖ := rfl

theorem nonneg_κw {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) : 0 ≤ κw w ω :=
  norm_nonneg (w ω)

/-- Forcing norm random variable `κ_g(ω_g) = ‖g(ω_g)‖_{C⁰(J, X)}`. -/
def κg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} {c : PhaseChoice}
    {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) : ℝ :=
  ‖g ω‖

theorem κg_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ}
    {c : PhaseChoice} {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) :
    κg g ω = ‖g ω‖ := rfl

theorem nonneg_κg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ}
    {c : PhaseChoice} {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) :
    0 ≤ κg g ω :=
  norm_nonneg (g ω)

/-- Initial-condition norm random variable `κ_v(ω_v) = ‖v(ω_v)‖_X`. -/
def κv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) : ℝ :=
  ‖v ω‖

theorem κv_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) :
    κv v ω = ‖v ω‖ := rfl

theorem nonneg_κv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) : 0 ≤ κv v ω :=
  norm_nonneg (v ω)

/-- Firing-rate sup-norm random variable `κ_f(ω_f) = ‖f(ω_f)‖_∞`. -/
def κf {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) : ℝ :=
  ‖(f ω).toBCF‖

theorem κf_def {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) :
    κf f ω = ‖(f ω).toBCF‖ := rfl

theorem nonneg_κf {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) : 0 ≤ κf f ω :=
  norm_nonneg _

/-- Firing-rate derivative sup-norm random variable `κ_{f'}(ω_f) = ‖∂_u f(ω_f)‖_∞`. -/
def κf' {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) : ℝ :=
  ‖(f ω).derivBCF‖

theorem κf'_def {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) :
    κf' f ω = ‖(f ω).derivBCF‖ := rfl

theorem nonneg_κf' {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (ω : Ωf) : 0 ≤ κf' f ω :=
  norm_nonneg _

/-- Random integral operator `W(ω_w) = H(w(ω_w))` (`eq:WOp`). -/
def randW {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D] (c : PhaseChoice)
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) : PhaseSpace D c →L[ℝ] PhaseSpace D c :=
  kernelOp D c (w ω)

theorem randW_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D] (c : PhaseChoice)
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    randW D c w ω = kernelOp D c (w ω) := rfl

/-- Lipschitz random variable `κ_N(ω)` from `prop:kappaEst` (`eq:LipN`). -/
def κN {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  detLip D mode c (w (eventW mode ω)) (eventFOrZero mode f ω)

theorem κN_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    κN D mode c w f ω = detLip D mode c (w (eventW mode ω)) (eventFOrZero mode f ω) := rfl

@[simp]
theorem κN_linear {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    κN D .linear c w f ω = 1 + κw w (eventW .linear ω) := rfl

@[simp]
theorem κN_nonlinear {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    κN D .nonlinear c w f ω = 1 + κD D * κw w (eventW .nonlinear ω) * κf' f (eventF ω) := rfl

/-- Growth bound random variable `B_N(ν, ω)` from `prop:kappaEst` (`eq:BoundN`). -/
def BN {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (ν : ℝ) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  detBound D mode c ν (w (eventW mode ω)) (eventFOrZero mode f ω) (κg g (eventG mode ω))

theorem BN_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (ν : ℝ) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    BN D mode c ν w f g ω =
      detBound D mode c ν (w (eventW mode ω)) (eventFOrZero mode f ω) (κg g (eventG mode ω)) :=
  rfl

@[simp]
theorem BN_linear {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (ν : ℝ) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    BN D .linear c ν w f g ω = (1 + κw w (eventW .linear ω)) * ν + κg g (eventG .linear ω) :=
  rfl

@[simp]
theorem BN_nonlinear {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (ν : ℝ) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    BN D .nonlinear c ν w f g ω =
      ν + κw w (eventW .nonlinear ω) * κD D * κf f (eventF ω) + κg g (eventG .nonlinear ω) :=
  rfl

/-- Random vector field `N(t, u, ω)` (`eq:NDef`). -/
def randVectorField {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    PhaseSpace D c :=
  vectorField mode c u (w (eventW mode ω)) (eventFOrZero mode f ω) (g (eventG mode ω) t)

theorem randVectorField_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    randVectorField D mode c w f g t u ω =
      vectorField mode c u (w (eventW mode ω)) (eventFOrZero mode f ω) (g (eventG mode ω) t) :=
  rfl

/-- Solution predicate for `prob:NRNF` (`eq:NRNFOp`, `prob:C1Rgularity`, `prob:probabilityOne`):
`u` is strongly `ℙ`-measurable with values in `C¹(J, X)` and solves `u'(t, ω) = N(t, u(t, ω), ω)`,
`u(0, ω) = v(ω_v)` `ℙ`-almost surely. -/
def IsNRNFSolution {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
    {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) : Prop :=
  IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
  ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
    u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
    ∀ t : Set.Icc (0 : ℝ) T,
      (u ω).derivFun t = randVectorField D mode c w f g t (u ω t) ω

theorem isNRNFSolution_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
    {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFSolution hT mode c μw μf μg μv w f g v u =
      (IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          (u ω).derivFun t = randVectorField D mode c w f g t (u ω t) ω) :=
  rfl

@[simp, grind =]
theorem isNRNFSolution_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
    {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFSolution hT mode c μw μf μg μv w f g v u ↔
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          (u ω).derivFun t = randVectorField D mode c w f g t (u ω t) ω :=
  Iff.rfl

/-- Equivalent event-probability formulation `ℙ(B₀ ∩ B_J) = 1` when `B₀ ∩ B_J` is null-measurable
(`prob:probabilityOne`). -/
theorem isNRNFSolution_measure_inter_eq_one {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
    {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u)
    (hnull : NullMeasurableSet
      ({ ω | u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) } ∩
       { ω | ∀ t : Set.Icc (0 : ℝ) T,
         (u ω).derivFun t = randVectorField D mode c w f g t (u ω t) ω })
      (eventMeasure mode μw μf μg μv)) :
    eventMeasure mode μw μf μg μv
      ({ ω | u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) } ∩
       { ω | ∀ t : Set.Icc (0 : ℝ) T,
         (u ω).derivFun t = randVectorField D mode c w f g t (u ω t) ω }) = 1 :=
  (mem_ae_iff_prob_eq_one₀ hnull).mp hu.2

theorem isNRNFSolution_hasDerivWithinAt {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
    {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        HasDerivWithinAt (fun s ↦ u ω (Set.projIcc 0 T hT.le s))
          (randVectorField D mode c w f g ⟨t, ht⟩ (u ω ⟨t, ht⟩) ω) (Set.Icc 0 T) t := by
  filter_upwards [hu.2] with ω ⟨h0, hJ⟩
  refine ⟨h0, fun t ht ↦ ?_⟩
  rw [← hJ ⟨t, ht⟩]
  exact (u ω).hasDerivWithinAt t ht

end ProblemAndNorms

/-! ### Section 3: Proposition `prop:kappaEst` (all six statements) -/

section PropKappaEst

/-- `prop:kappaEst` (1a): `κ_w` is strongly `μ_w`-measurable. -/
theorem aestronglyMeasurable_κw {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    IsStrongRandomVariable μw (κw w) :=
  continuous_norm.comp_aestronglyMeasurable hw

/-- `prop:kappaEst` (1b): `W = H ∘ w` is strongly `μ_w`-measurable as a `BL(X)`-valued map. -/
theorem aestronglyMeasurable_randW {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    IsStrongRandomVariable μw (randW D c w) :=
  (kernelOp D c).continuous.comp_aestronglyMeasurable hw

/-- `prop:kappaEst` (1c): `W = H ∘ w` is strongly `μ_w`-measurable with values in `H(W(X))`. -/
theorem aestronglyMeasurable_randW_range {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    IsStrongRandomVariable μw
      (fun ω ↦ (⟨randW D c w ω, ⟨w ω, rfl⟩⟩ : Set.range (kernelOp D c))) :=
  ((kernelOp D c).continuous.codRestrict Set.mem_range_self).comp_aestronglyMeasurable hw

/-- `prop:kappaEst` (1d): `‖W(ω_w)‖_{BL(X)} ≤ κ_w(ω_w)` (`eq:TBound`). -/
theorem norm_randW_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    ‖randW D c w ω‖ ≤ κw w ω :=
  norm_kernelOp_apply_le c (w ω)

/-- `prop:kappaEst` (2a): `κ_g` is strongly `μ_g`-measurable. -/
theorem aestronglyMeasurable_κg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} {Ωg : Type*} [MeasurableSpace Ωg] (μg : Measure Ωg)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} (hg : IsStrongRandomVariable μg g) :
    IsStrongRandomVariable μg (κg g) :=
  continuous_norm.comp_aestronglyMeasurable hg

/-- `prop:kappaEst` (2b): `‖g(t, ω_g)‖_X ≤ κ_g(ω_g)` for all `t ∈ [0, T]`. -/
theorem norm_g_apply_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} {Ωg : Type*}
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) (t : Set.Icc (0 : ℝ) T) :
    ‖g ω t‖ ≤ κg g ω :=
  (g ω).norm_coe_le_norm t

/-- `prop:kappaEst` (3): `κ_v` is strongly `μ_v`-measurable. -/
theorem aestronglyMeasurable_κv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωv : Type*} [MeasurableSpace Ωv] (μv : Measure Ωv)
    {v : Ωv → PhaseSpace D c} (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable μv (κv v) :=
  continuous_norm.comp_aestronglyMeasurable hv

/-- `prop:kappaEst` (4a): `κ_f` is strongly `μ_f`-measurable. -/
theorem aestronglyMeasurable_κf {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    {f : Ωf → BoundedContDiffOne} (hf : IsStrongRandomVariable μf f) :
    IsStrongRandomVariable μf (κf f) :=
  (continuous_norm.comp BoundedContDiffOne.toBCFCLM.continuous).comp_aestronglyMeasurable hf

/-- `prop:kappaEst` (4b, linear): `‖F(u, f(ω_f))‖_X = ‖u‖_X`. -/
theorem norm_nemytskiiOp_linear_rand {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωf : Type*} (f : Ωf → BoundedContDiffOne) (u : PhaseSpace D c) (ω : Ωf) :
    ‖nemytskiiOp .linear c u (f ω)‖ = ‖u‖ :=
  norm_nemytskiiOp_linear c u (f ω)

/-- `prop:kappaEst` (4c, nonlinear): `‖F(u, f(ω_f))‖_X ≤ κ_D κ_f(ω_f)`. -/
theorem norm_nemytskiiOp_nonlinear_rand_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωf : Type*}
    (f : Ωf → BoundedContDiffOne) (u : PhaseSpace D c) (ω : Ωf) :
    ‖nemytskiiOp .nonlinear c u (f ω)‖ ≤ κD D * κf f ω :=
  norm_nemytskiiOp_nonlinear_le c u (f ω)

/-- Continuous trajectory `t ↦ F(u(t), f₀)` in `C([0, T], X)` for a fixed `u ∈ C([0, T], X)`
and `f₀ ∈ BC¹(ℝ)`. -/
def nemytskiiTraj {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (f₀ : BoundedContDiffOne) : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) where
  toFun t := nemytskiiOp .nonlinear c (u t) f₀
  continuous_toFun := by
    have hlip : LipschitzWith ‖f₀.derivBCF‖₊
        (fun x : PhaseSpace D c ↦ nemytskiiOp .nonlinear c x f₀) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_nemytskiiOp_nonlinear_sub_le c x y f₀
    exact hlip.continuous.comp u.continuous

@[simp]
theorem nemytskiiTraj_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (f₀ : BoundedContDiffOne) (t : Set.Icc (0 : ℝ) T) :
    nemytskiiTraj c u f₀ t = nemytskiiOp .nonlinear c (u t) f₀ := rfl

theorem continuous_nemytskiiTraj {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    Continuous (nemytskiiTraj c u) := by
  have hlip : LipschitzWith ⟨κD D, (pos_κD D).le⟩ (nemytskiiTraj c u) := by
    refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg (pos_κD D).le (norm_nonneg _))).mpr fun t ↦ ?_
    change ‖nemytskiiOp .nonlinear c (u t) f₁ - nemytskiiOp .nonlinear c (u t) f₂‖ ≤
      κD D * ‖f₁ - f₂‖
    exact norm_nemytskiiOp_nonlinear_sub_f_le c (u t) f₁ f₂
  exact hlip.continuous

/-- `prop:kappaEst` (5, `prop:NemitskiProperties`): for any fixed `u ∈ C⁰(J, X)`,
`ω_f ↦ (t ↦ F(u(t), f(ω_f)))` is a strongly `μ_f`-measurable `C⁰(J, X)`-valued random variable. -/
theorem aestronglyMeasurable_nemytskii_traj {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (c : PhaseChoice)
    {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    {f : Ωf → BoundedContDiffOne} (hf : IsStrongRandomVariable μf f) :
    IsStrongRandomVariable μf (fun ω ↦ nemytskiiTraj c u (f ω)) :=
  (continuous_nemytskiiTraj c u).comp_aestronglyMeasurable hf

/-- `prop:kappaEst` (6a): `κ_{f'}` is strongly `μ_f`-measurable. -/
theorem aestronglyMeasurable_κf' {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    {f : Ωf → BoundedContDiffOne} (hf : IsStrongRandomVariable μf f) :
    IsStrongRandomVariable μf (κf' f) :=
  (continuous_norm.comp BoundedContDiffOne.derivBCFCLM.continuous).comp_aestronglyMeasurable hf

/-- `prop:kappaEst` (6b): `κ_N` is strongly `ℙ`-measurable on `EventOmega`. -/
theorem aestronglyMeasurable_κN {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w)
    {f : Ωf → BoundedContDiffOne} (hf : IsStrongRandomVariable μf f) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (κN D mode c (Ωg := Ωg) (Ωv := Ωv) w f) := by
  have hw' := (aestronglyMeasurable_κw μw hw).comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      exact ((aestronglyMeasurable_const (b := (1 : ℝ))).add hw').congr (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf' μf hf).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      have hprod := (aestronglyMeasurable_const (b := (1 : ℝ))).add
        (((aestronglyMeasurable_const (b := κD D)).mul hw').mul hf')
      exact hprod.congr (.of_forall fun _ ↦ rfl)

/-- `prop:kappaEst` (6c): `(t, u) ↦ N(t, u, ω)` is continuous on `J × X → X` for every `ω`. -/
theorem continuous_randVectorField {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × PhaseSpace D c ↦
      randVectorField D mode c w f g p.1 p.2 ω) :=
  continuous_vectorField_at mode c (w (eventW mode ω)) (eventFOrZero mode f ω) (g (eventG mode ω))

/-- `prop:kappaEst` (6d, `eq:LipN`): `‖N(t, u, ω) - N(t, v, ω)‖_X ≤ κ_N(ω) ‖u - v‖_X`. -/
theorem norm_randVectorField_sub_le {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (t : Set.Icc (0 : ℝ) T) (u v : PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖randVectorField D mode c w f g t u ω - randVectorField D mode c w f g t v ω‖ ≤
      κN D mode c w f ω * ‖u - v‖ :=
  norm_vectorField_sub_le mode c u v (w (eventW mode ω)) (eventFOrZero mode f ω)
    (g (eventG mode ω) t)

/-- `prop:kappaEst` (6e, `eq:BoundN`): `‖N(t, u, ω)‖_X ≤ B_N(‖u‖_X, ω)`. -/
theorem norm_randVectorField_le {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖randVectorField D mode c w f g t u ω‖ ≤ BN D mode c ‖u‖ w f g ω :=
  norm_vectorField_le mode c u (w (eventW mode ω)) (eventFOrZero mode f ω)
    (g (eventG mode ω) t) (norm_g_apply_le g (eventG mode ω) t)

/-- Strong `ℙ`-measurability of `B_N(ν, ω)`. -/
theorem aestronglyMeasurable_BN {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) {T : ℝ} {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (ν : ℝ) {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w)
    {f : Ωf → BoundedContDiffOne} (hf : IsStrongRandomVariable μf f)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} (hg : IsStrongRandomVariable μg g) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (BN D mode c ν w f g) := by
  have hw' := (aestronglyMeasurable_κw μw hw).comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' := (aestronglyMeasurable_κg μg hg).comp_quasiMeasurePreserving
    (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      have hprod := (((aestronglyMeasurable_const (b := (1 : ℝ))).add hw').mul
        (aestronglyMeasurable_const (b := ν))).add hg'
      exact hprod.congr (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf μf hf).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      have hprod := (((aestronglyMeasurable_const (b := ν)).add
        ((hw'.mul (aestronglyMeasurable_const (b := κD D))).mul hf'))).add hg'
      exact hprod.congr (.of_forall fun _ ↦ rfl)

end PropKappaEst

end Papers.arxiv_2505_16343
