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

public import Papers.arxiv_2505_16343.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Solution Bounds and Full Well-Posedness (`thm:existenceRealisationLNF`)

Formalizes Steps 5–6 and the complete packaged statement of Theorem
`thm:existenceRealisationLNF` from Section 4 of *Neural Field Equations with random data*
(`arXiv:2505.16343`, `manuscript.tex:1656-1961`) under standard Lean axioms:

1. **Explicit random bounds (`solPointBound`, `solC0Bound`, `solC1Bound`)**: `M(t, ω)`, `M₀(ω)`,
   and `M₁(ω)` for both the linear (`L = 1`) and nonlinear (`L = 0`) neural field models, with
   strong `ℙ`-measurability and nonnegativity.
2. **Duhamel/Grönwall bounds (`eq:UBound`, `eq:UC0Bound`, `eq:UC1Bound`)**: pathwise and `ℙ`-a.s.
   estimates for every solution of `prob:NRNF`.
3. **Complete theorem `exists_unique_nrnfSolution` (`thm:existenceRealisationLNF`)**: existence,
   `ℙ`-a.s. uniqueness, strong measurability in `C⁰([0, T], X)` and `C¹([0, T], X)`, and the
   strongly measurable bounds `M`, `M₀`, `M₁`.

## Main declarations

* `Papers.arxiv_2505_16343.solPointBound`, `Papers.arxiv_2505_16343.solC0Bound`,
  `Papers.arxiv_2505_16343.solC1Bound`.
* `Papers.arxiv_2505_16343.aestronglyMeasurable_solPointBound`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_solC0Bound`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_solC1Bound`.
* `Papers.arxiv_2505_16343.norm_apply_le_solPointBound_of_isNRNFPathSolution`,
  `Papers.arxiv_2505_16343.norm_toFun_le_solC0Bound_of_isNRNFPathSolution`,
  `Papers.arxiv_2505_16343.norm_le_solC1Bound_of_isNRNFPathSolution`.
* `Papers.arxiv_2505_16343.exists_unique_nrnfSolution`.

## Source correspondence

* `thm:existenceRealisationLNF`, Steps 5–6 and full theorem (`manuscript.tex:1656-1961`):
  `solPointBound`, `solC0Bound`, `solC1Bound`, `exists_unique_nrnfSolution`.
* `eq:UBound`, `eq:UC0Bound`, `eq:UC1Bound` (`manuscript.tex:1663-1697`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section SolutionBounds

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
  {Ωw Ωf Ωg Ωv : Type u}

/-- Explicit `C⁰`-norm bound `M₀(ω)` from `thm:existenceRealisationLNF` (`eq:UC0Bound`). -/
def solC0Bound (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦
      (κv v (eventV .linear ω') + κg g (eventG .linear ω') * T) *
        Real.exp (κw w (eventW .linear ω') * T))
    (fun ω' ↦
      2 * max (κv v (eventV .nonlinear ω'))
        (κg g (eventG .nonlinear ω') +
          κD D * κw w (eventW .nonlinear ω') * κf f (eventF ω')))
    ω

@[simp]
theorem solC0Bound_linear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solC0Bound .linear c w f g v ω =
      (κv v (eventV .linear ω) + κg g (eventG .linear ω) * T) *
        Real.exp (κw w (eventW .linear ω) * T) :=
  rfl

@[simp]
theorem solC0Bound_nonlinear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solC0Bound .nonlinear c w f g v ω =
      2 * max (κv v (eventV .nonlinear ω))
        (κg g (eventG .nonlinear ω) +
          κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω)) :=
  rfl

/-- Explicit pointwise bound `M(t, ω)` from `thm:existenceRealisationLNF` (`eq:UBound`). -/
def solPointBound (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦
      (κv v (eventV .linear ω') + κg g (eventG .linear ω') * t.1) *
        Real.exp (κw w (eventW .linear ω') * t.1))
    (fun ω' ↦ solC0Bound .nonlinear c w f g v ω')
    ω

@[simp]
theorem solPointBound_linear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solPointBound .linear c w f g v t ω =
      (κv v (eventV .linear ω) + κg g (eventG .linear ω) * t.1) *
        Real.exp (κw w (eventW .linear ω) * t.1) :=
  rfl

@[simp]
theorem solPointBound_nonlinear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solPointBound .nonlinear c w f g v t ω = solC0Bound .nonlinear c w f g v ω :=
  rfl

/-- Explicit `C¹`-norm bound `M₁(ω)` from `thm:existenceRealisationLNF` (`eq:UC1Bound`). -/
def solC1Bound (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦
      κg g (eventG .linear ω') +
        (2 + κw w (eventW .linear ω')) * solC0Bound .linear c w f g v ω')
    (fun ω' ↦
      2 * solC0Bound .nonlinear c w f g v ω' + κg g (eventG .nonlinear ω') +
        κD D * κw w (eventW .nonlinear ω') * κf f (eventF ω'))
    ω

@[simp]
theorem solC1Bound_linear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solC1Bound .linear c w f g v ω =
      κg g (eventG .linear ω) +
        (2 + κw w (eventW .linear ω)) * solC0Bound .linear c w f g v ω :=
  rfl

@[simp]
theorem solC1Bound_nonlinear (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solC1Bound .nonlinear c w f g v ω =
      2 * solC0Bound .nonlinear c w f g v ω + κg g (eventG .nonlinear ω) +
        κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) :=
  rfl

theorem aestronglyMeasurable_solC0Bound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (solC0Bound mode c w f g v) := by
  have hw' := (aestronglyMeasurable_κw μw hw).comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' := (aestronglyMeasurable_κg μg hg).comp_quasiMeasurePreserving
    (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  have hv' := (aestronglyMeasurable_κv μv hv).comp_quasiMeasurePreserving
    (measurePreserving_eventV mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      have hexp := Real.continuous_exp.comp_aestronglyMeasurable
        (hw'.mul (aestronglyMeasurable_const (b := T)))
      exact ((hv'.add (hg'.mul (aestronglyMeasurable_const (b := T)))).mul hexp).congr
        (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf μf (hf rfl)).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      have hmax := continuous_max.comp_aestronglyMeasurable
        (hv'.prodMk (hg'.add (((aestronglyMeasurable_const (b := κD D)).mul hw').mul hf')))
      exact ((aestronglyMeasurable_const (b := (2 : ℝ))).mul hmax).congr
        (.of_forall fun _ ↦ rfl)

theorem aestronglyMeasurable_solPointBound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (t : Set.Icc (0 : ℝ) T) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (solPointBound mode c w f g v t) := by
  cases mode with
  | linear =>
      have hw' := (aestronglyMeasurable_κw μw hw).comp_quasiMeasurePreserving
        (measurePreserving_eventW .linear μw μf μg μv).quasiMeasurePreserving
      have hg' := (aestronglyMeasurable_κg μg hg).comp_quasiMeasurePreserving
        (measurePreserving_eventG .linear μw μf μg μv).quasiMeasurePreserving
      have hv' := (aestronglyMeasurable_κv μv hv).comp_quasiMeasurePreserving
        (measurePreserving_eventV .linear μw μf μg μv).quasiMeasurePreserving
      have hexp := Real.continuous_exp.comp_aestronglyMeasurable
        (hw'.mul (aestronglyMeasurable_const (b := t.1)))
      exact ((hv'.add (hg'.mul (aestronglyMeasurable_const (b := t.1)))).mul hexp).congr
        (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      exact (aestronglyMeasurable_solC0Bound .nonlinear c μw μf μg μv hw hf hg hv).congr
        (.of_forall fun _ ↦ rfl)

theorem aestronglyMeasurable_solC1Bound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (solC1Bound mode c w f g v) := by
  have hm0 := aestronglyMeasurable_solC0Bound mode c μw μf μg μv hw hf hg hv
  have hw' := (aestronglyMeasurable_κw μw hw).comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' := (aestronglyMeasurable_κg μg hg).comp_quasiMeasurePreserving
    (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      exact (hg'.add (((aestronglyMeasurable_const (b := (2 : ℝ))).add hw').mul hm0)).congr
        (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf μf (hf rfl)).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      exact ((((aestronglyMeasurable_const (b := (2 : ℝ))).mul hm0).add hg').add
        (((aestronglyMeasurable_const (b := κD D)).mul hw').mul hf')).congr
        (.of_forall fun _ ↦ rfl)

private lemma integral_exp_neg_sub_le_one (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) ≤ 1 := by
  have hrew : (fun s : ℝ ↦ Real.exp (-(t - s))) = fun s ↦ Real.exp (-t) * Real.exp s := by
    ext s
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, mul_sub, mul_one,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [Real.exp_pos (-t)]

theorem norm_apply_le_solPointBound_of_isNRNFPathSolution
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFPathSolution hT mode c w f g v ω u) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ solPointBound mode c w f g v t ω := by
  obtain ⟨L, hL⟩ := lipschitzWith_randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω
  have hg_cont : ContinuousOn (fun s ↦ g (eventG mode ω) (Set.projIcc 0 T hT.le s))
      (Set.Icc 0 T) :=
    ((g (eventG mode ω)).continuous.comp continuous_projIcc).continuousOn
  have hsem := isSemilinearEvolutionSolution_of_isNRNFPathSolution hT mode c w f g v hu
  have hduhamel :=
    (IntegralEquation.isSemilinearEvolutionSolution_iff_duhamel hT.le hL.continuous hg_cont).mp
      hsem
  cases mode with
  | linear =>
      rw [solPointBound_linear]
      let φ : ℝ → ℝ := fun s ↦ ‖u (Set.projIcc 0 T hT.le s)‖
      have hφ_cont : ContinuousOn φ (Set.Icc 0 t.1) :=
        ((u.continuous.comp continuous_projIcc).norm).continuousOn
      have hgron : ∀ r ∈ Set.Icc (0 : ℝ) t.1,
          φ r ≤ (κv v (eventV .linear ω) + κg g (eventG .linear ω) * t.1) +
            κw w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
        intro r hr
        have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans t.2.2⟩
        have hdr := hduhamel.2 r hrT
        simp only [ContDiffOneIcc.toFun_apply] at hdr
        have hexp_r : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
        have h1 : ‖Real.exp (-r) • v (eventV .linear ω)‖ ≤ κv v (eventV .linear ω) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← κv_def]
          calc Real.exp (-r) * κv v (eventV .linear ω)
              ≤ 1 * κv v (eventV .linear ω) := by
                exact mul_le_mul_of_nonneg_right hexp_r (nonneg_κv v _)
            _ = κv v (eventV .linear ω) := one_mul _
        have hint_lh : IntervalIntegrable
            (fun s ↦ ‖Real.exp (-(r - s)) •
              (randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω (u (Set.projIcc 0 T hT.le s)) +
                g (eventG .linear ω) (Set.projIcc 0 T hT.le s))‖)
            volume 0 r := by
          have hc : Continuous (fun s ↦ Real.exp (-(r - s)) •
              (randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω (u (Set.projIcc 0 T hT.le s)) +
                g (eventG .linear ω) (Set.projIcc 0 T hT.le s))) :=
            (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).smul
              ((hL.continuous.comp (u.continuous.comp continuous_projIcc)).add
                ((g (eventG .linear ω)).continuous.comp continuous_projIcc))
          exact hc.norm.intervalIntegrable 0 r
        have hint_rh : IntervalIntegrable
            (fun s ↦ κg g (eventG .linear ω) + κw w (eventW .linear ω) * φ s) volume 0 r :=
          (continuous_const.add
            (continuous_const.mul (u.continuous.comp continuous_projIcc).norm)).intervalIntegrable
            0 r
        have h2 : ‖∫ s in (0 : ℝ)..r, Real.exp (-(r - s)) •
              (randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω (u (Set.projIcc 0 T hT.le s)) +
                g (eventG .linear ω) (Set.projIcc 0 T hT.le s))‖ ≤
            κg g (eventG .linear ω) * r + κw w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
          calc ‖∫ s in (0 : ℝ)..r, Real.exp (-(r - s)) • _‖
              ≤ ∫ s in (0 : ℝ)..r, ‖Real.exp (-(r - s)) • _‖ :=
                intervalIntegral.norm_integral_le_integral_norm hr.1
            _ ≤ ∫ s in (0 : ℝ)..r, (κg g (eventG .linear ω) + κw w (eventW .linear ω) * φ s) := by
                refine intervalIntegral.integral_mono_on hr.1 hint_lh hint_rh fun s hs ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                have hexp_s : Real.exp (-(r - s)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by linarith [hs.2])
                have hW : ‖randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω
                    (u (Set.projIcc 0 T hT.le s))‖ ≤
                    κw w (eventW .linear ω) * φ s := by
                  rw [randKernelOp_def, nemytskiiOp_linear]
                  refine ((randW D c w (eventW .linear ω)).le_opNorm _).trans ?_
                  exact mul_le_mul_of_nonneg_right (norm_randW_le c w (eventW .linear ω))
                    (norm_nonneg _)
                have hg_s : ‖g (eventG .linear ω) (Set.projIcc 0 T hT.le s)‖ ≤
                    κg g (eventG .linear ω) :=
                  norm_g_apply_le g (eventG .linear ω) _
                have htri : ‖randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω
                      (u (Set.projIcc 0 T hT.le s)) +
                    g (eventG .linear ω) (Set.projIcc 0 T hT.le s)‖ ≤
                    κg g (eventG .linear ω) + κw w (eventW .linear ω) * φ s :=
                  (norm_add_le _ _).trans (by linarith [hW, hg_s])
                calc Real.exp (-(r - s)) * _
                    ≤ 1 * (κg g (eventG .linear ω) + κw w (eventW .linear ω) * φ s) := by
                      exact mul_le_mul hexp_s htri (norm_nonneg _) zero_le_one
                  _ = _ := one_mul _
            _ = (∫ _ in (0 : ℝ)..r, κg g (eventG .linear ω)) +
                  ∫ s in (0 : ℝ)..r, κw w (eventW .linear ω) * φ s :=
                intervalIntegral.integral_add intervalIntegrable_const
                  ((continuous_const.mul
                    (u.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 r)
            _ = κg g (eventG .linear ω) * r + κw w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
                  intervalIntegral.integral_const_mul, mul_comm r]
        have hstep : φ r ≤ κv v (eventV .linear ω) + κg g (eventG .linear ω) * r +
            κw w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
          dsimp only [φ]
          rw [hdr]
          exact (norm_add_le _ _).trans (by linarith [h1, h2])
        have hκg : 0 ≤ κg g (eventG .linear ω) := nonneg_κg g _
        have hrt : r ≤ t.1 := hr.2
        linarith [mul_le_mul_of_nonneg_left hrt hκg]
      have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (nonneg_κw w _) hgron t.1
        ⟨t.2.1, le_rfl⟩
      simp only [sub_zero] at hle
      have hpt : φ t.1 = ‖u t‖ := by
        dsimp only [φ]
        rw [Set.projIcc_of_mem hT.le t.2]
      rwa [hpt] at hle
  | nonlinear =>
      rw [solPointBound_nonlinear, solC0Bound_nonlinear]
      have hdt := hduhamel.2 t.1 t.2
      simp only [Set.projIcc_of_mem hT.le t.2, ContDiffOneIcc.toFun_apply] at hdt
      let κ : ℝ := κg g (eventG .nonlinear ω) +
        κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω)
      have hκD : 0 ≤ κD D := (pos_κD D).le
      have hκg : 0 ≤ κg g (eventG .nonlinear ω) := nonneg_κg g _
      have hκw : 0 ≤ κw w (eventW .nonlinear ω) := nonneg_κw w _
      have hκf : 0 ≤ κf f (eventF ω) := nonneg_κf f _
      have hκ : 0 ≤ κ := by positivity
      have hexp_t : Real.exp (-t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.2.1])
      have h1 : ‖Real.exp (-t.1) • v (eventV .nonlinear ω)‖ ≤ κv v (eventV .nonlinear ω) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← κv_def]
        calc Real.exp (-t.1) * κv v (eventV .nonlinear ω)
            ≤ 1 * κv v (eventV .nonlinear ω) := mul_le_mul_of_nonneg_right hexp_t (nonneg_κv v _)
          _ = κv v (eventV .nonlinear ω) := one_mul _
      have hint_lh : IntervalIntegrable
          (fun s ↦ ‖Real.exp (-(t.1 - s)) •
            (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
              (u (Set.projIcc 0 T hT.le s)) +
              g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s))‖)
          volume 0 t.1 := by
        have hc : Continuous (fun s ↦ Real.exp (-(t.1 - s)) •
            (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
              (u (Set.projIcc 0 T hT.le s)) +
              g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s))) :=
          (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).smul
            ((hL.continuous.comp (u.continuous.comp continuous_projIcc)).add
              ((g (eventG .nonlinear ω)).continuous.comp continuous_projIcc))
        exact hc.norm.intervalIntegrable 0 t.1
      have hint_rh : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t.1 - s)) * κ) volume 0 t.1 :=
        ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
          continuous_const).intervalIntegrable 0 t.1
      have h2 : ‖∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) •
            (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
              (u (Set.projIcc 0 T hT.le s)) +
              g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s))‖ ≤ κ := by
        calc ‖∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) • _‖
            ≤ ∫ s in (0 : ℝ)..t.1, ‖Real.exp (-(t.1 - s)) • _‖ :=
              intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) * κ := by
              refine intervalIntegral.integral_mono_on t.2.1 hint_lh hint_rh fun s _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hW : ‖randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
                  (u (Set.projIcc 0 T hT.le s))‖ ≤
                  κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) := by
                rw [randKernelOp_def, eventFOrZero_nonlinear]
                refine ((randW D c w (eventW .nonlinear ω)).le_opNorm _).trans ?_
                have hW' := norm_randW_le c w (eventW .nonlinear ω)
                have hF' := norm_nemytskiiOp_nonlinear_rand_le f (u (Set.projIcc 0 T hT.le s))
                  (eventF ω)
                calc ‖randW D c w (eventW .nonlinear ω)‖ *
                      ‖nemytskiiOp .nonlinear c (u (Set.projIcc 0 T hT.le s)) (f (eventF ω))‖
                    ≤ κw w (eventW .nonlinear ω) * (κD D * κf f (eventF ω)) :=
                      mul_le_mul hW' hF' (norm_nonneg _) (norm_nonneg _)
                  _ = κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) := by ring
              have hg_s : ‖g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s)‖ ≤
                  κg g (eventG .nonlinear ω) :=
                norm_g_apply_le g (eventG .nonlinear ω) _
              exact (norm_add_le _ _).trans (by dsimp only [κ]; linarith [hW, hg_s])
          _ = (∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s))) * κ :=
              intervalIntegral.integral_mul_const _ _
          _ ≤ 1 * κ := mul_le_mul_of_nonneg_right (integral_exp_neg_sub_le_one t.1) hκ
          _ = κ := one_mul _
      calc ‖u t‖
          = ‖Real.exp (-t.1) • v (eventV .nonlinear ω) +
              ∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) •
                (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
                  (u (Set.projIcc 0 T hT.le s)) +
                  g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s))‖ := by rw [hdt]
        _ ≤ ‖Real.exp (-t.1) • v (eventV .nonlinear ω)‖ +
              ‖∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) •
                (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω
                  (u (Set.projIcc 0 T hT.le s)) +
                  g (eventG .nonlinear ω) (Set.projIcc 0 T hT.le s))‖ := norm_add_le _ _
        _ ≤ κv v (eventV .nonlinear ω) + κ := add_le_add h1 h2
        _ ≤ 2 * max (κv v (eventV .nonlinear ω)) κ := by
            linarith [le_max_left (κv v (eventV .nonlinear ω)) κ,
              le_max_right (κv v (eventV .nonlinear ω)) κ]

theorem norm_toFun_le_solC0Bound_of_isNRNFPathSolution
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFPathSolution hT mode c w f g v ω u) :
    ‖u.toFun‖ ≤ solC0Bound mode c w f g v ω := by
  have hnonneg : 0 ≤ solC0Bound mode c w f g v ω := by
    cases mode with
    | linear =>
        rw [solC0Bound_linear]
        have hT0 : 0 ≤ T := hT.le
        have hv0 : 0 ≤ κv v (eventV .linear ω) := nonneg_κv v _
        have hg0 : 0 ≤ κg g (eventG .linear ω) := nonneg_κg g _
        positivity
    | nonlinear =>
        rw [solC0Bound_nonlinear]
        have hv0 : 0 ≤ κv v (eventV .nonlinear ω) := nonneg_κv v _
        exact mul_nonneg (by norm_num) (le_max_of_le_left hv0)
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
  have hpt := norm_apply_le_solPointBound_of_isNRNFPathSolution hT mode c w f g v hu t
  cases mode with
  | linear =>
      rw [solC0Bound_linear]
      rw [solPointBound_linear] at hpt
      have htT : t.1 ≤ T := t.2.2
      have hκv : 0 ≤ κv v (eventV .linear ω) := nonneg_κv v _
      have hκg : 0 ≤ κg g (eventG .linear ω) := nonneg_κg g _
      have hκw : 0 ≤ κw w (eventW .linear ω) := nonneg_κw w _
      refine hpt.trans ?_
      gcongr
  | nonlinear =>
      simpa only [solPointBound_nonlinear, ContDiffOneIcc.toFun_apply] using hpt

theorem norm_le_solC1Bound_of_isNRNFPathSolution
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFPathSolution hT mode c w f g v ω u) :
    ‖u‖ ≤ solC1Bound mode c w f g v ω := by
  have hm0 := norm_toFun_le_solC0Bound_of_isNRNFPathSolution hT mode c w f g v hu
  have hm0_nonneg : 0 ≤ solC0Bound mode c w f g v ω := (norm_nonneg u.toFun).trans hm0
  rw [ContDiffOneIcc.norm_eq]
  cases mode with
  | linear =>
      rw [solC1Bound_linear]
      have hκg : 0 ≤ κg g (eventG .linear ω) := nonneg_κg g _
      have hκw : 0 ≤ κw w (eventW .linear ω) := nonneg_κw w _
      have hderiv : ‖u.derivFun‖ ≤
          (1 + κw w (eventW .linear ω)) * solC0Bound .linear c w f g v ω +
            κg g (eventG .linear ω) := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        change ‖u.derivFun t‖ ≤ _
        rw [hu.2 t]
        have hN := norm_randVectorField_le D .linear c w f g t (u t) ω
        rw [BN_linear] at hN
        have hut : ‖u t‖ ≤ solC0Bound .linear c w f g v ω :=
          (u.toFun.norm_coe_le_norm t).trans hm0
        refine hN.trans ?_
        gcongr
      linarith
  | nonlinear =>
      rw [solC1Bound_nonlinear]
      have hκD : 0 ≤ κD D := (pos_κD D).le
      have hκw : 0 ≤ κw w (eventW .nonlinear ω) := nonneg_κw w _
      have hκf : 0 ≤ κf f (eventF ω) := nonneg_κf f _
      have hκg : 0 ≤ κg g (eventG .nonlinear ω) := nonneg_κg g _
      have hderiv : ‖u.derivFun‖ ≤
          solC0Bound .nonlinear c w f g v ω +
            κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) +
            κg g (eventG .nonlinear ω) := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        change ‖u.derivFun t‖ ≤ _
        rw [hu.2 t]
        have hN := norm_randVectorField_le D .nonlinear c w f g t (u t) ω
        rw [BN_nonlinear] at hN
        have hut : ‖u t‖ ≤ solC0Bound .nonlinear c w f g v ω :=
          (u.toFun.norm_coe_le_norm t).trans hm0
        linarith
      linarith

/-- `ℙ`-a.s. pointwise solution bound `eq:UBound`. -/
theorem ae_norm_apply_le_solPointBound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      ∀ t : Set.Icc (0 : ℝ) T, ‖u ω t‖ ≤ solPointBound mode c w f g v t ω := by
  filter_upwards [hu.2] with ω hω t
  exact norm_apply_le_solPointBound_of_isNRNFPathSolution hT mode c w f g v hω t

/-- `ℙ`-a.s. `C⁰([0, T], X)` solution bound `eq:UC0Bound`. -/
theorem ae_norm_toFun_le_solC0Bound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      ‖(u ω).toFun‖ ≤ solC0Bound mode c w f g v ω := by
  filter_upwards [hu.2] with ω hω
  exact norm_toFun_le_solC0Bound_of_isNRNFPathSolution hT mode c w f g v hω

/-- `ℙ`-a.s. `C¹([0, T], X)` solution bound `eq:UC1Bound`. -/
theorem ae_norm_le_solC1Bound
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      ‖u ω‖ ≤ solC1Bound mode c w f g v ω := by
  filter_upwards [hu.2] with ω hω
  exact norm_le_solC1Bound_of_isNRNFPathSolution hT mode c w f g v hω

/-- **Theorem `thm:existenceRealisationLNF`**: existence, `ℙ`-almost sure uniqueness, strong
`ℙ`-measurability in `C⁰([0, T], X)` and `C¹([0, T], X)`, and explicit strongly measurable bounds
`M`, `M₀`, `M₁` (`eq:UBound`, `eq:UC0Bound`, `eq:UC1Bound`). -/
theorem exists_unique_nrnfSolution
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    ∃ u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT mode c μw μf μg μv w f g v u ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (fun ω ↦ (u ω).toFun) ∧
      (∀ u' : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT mode c μw μf μg μv w f g v u' →
        u' =ᵐ[eventMeasure mode μw μf μg μv] u) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
          (solPointBound mode c w f g v t)) ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
        (solC0Bound mode c w f g v) ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
        (solC1Bound mode c w f g v) ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        (∀ t : Set.Icc (0 : ℝ) T, ‖u ω t‖ ≤ solPointBound mode c w f g v t ω) ∧
        ‖(u ω).toFun‖ ≤ solC0Bound mode c w f g v ω ∧
        ‖u ω‖ ≤ solC1Bound mode c w f g v ω := by
  refine ⟨nrnfSol hT mode c w f g v,
    isNRNFSolution_nrnfSol hT mode c μw μf μg μv hw hf hg hv,
    aestronglyMeasurable_nrnfSol_toFun hT mode c μw μf μg μv hw hf hg hv,
    fun u' hu' ↦ nrnfSol_ae_unique hT mode c μw μf μg μv hu',
    fun t ↦ aestronglyMeasurable_solPointBound mode c μw μf μg μv hw hf hg hv t,
    aestronglyMeasurable_solC0Bound mode c μw μf μg μv hw hf hg hv,
    aestronglyMeasurable_solC1Bound mode c μw μf μg μv hw hf hg hv,
    ?_⟩
  filter_upwards
    [ae_norm_apply_le_solPointBound hT mode c μw μf μg μv
      (isNRNFSolution_nrnfSol hT mode c μw μf μg μv hw hf hg hv),
     ae_norm_toFun_le_solC0Bound hT mode c μw μf μg μv
      (isNRNFSolution_nrnfSol hT mode c μw μf μg μv hw hf hg hv),
     ae_norm_le_solC1Bound hT mode c μw μf μg μv
      (isNRNFSolution_nrnfSol hT mode c μw μf μg μv hw hf hg hv)]
    with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

end SolutionBounds

end Papers.arxiv_2505_16343
