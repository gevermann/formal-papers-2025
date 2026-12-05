module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Monotone Function Space and Linear Differential System Characterization

Formalization under standard Lean axioms of the functional space $\mathcal{F}$, the linear
differential system characterization, and the associated Cauchy problem from Section 4 of
Elishan C. Braun,
Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario Pezzella, *Data-Informed
Mathematical Characterization of Absorption Properties in Artificial and Natural Porous
Materials* (`arXiv:2506.07656v1`).

## Main declarations

- `Papers.arxiv_2506_07656.smoothMonotoneSpace`,
  `Papers.arxiv_2506_07656.smoothMonotoneWholeLine`,
  `Papers.arxiv_2506_07656.strictMonoOn_of_mem_smoothMonotoneSpace`,
  `Papers.arxiv_2506_07656.strictMono_of_mem_smoothMonotoneWholeLine`,
  `Papers.arxiv_2506_07656.affine_mem_smoothMonotoneSpace`,
  `Papers.arxiv_2506_07656.saturating_exp_mem_smoothMonotoneSpace`: Ramsay's smooth monotone
  spaces on $[0, \mathsf{T}]$ and $\mathbb{R}$, strict monotonicity, and affine and
  saturating-exponential imbibition witnesses.
- `Papers.arxiv_2506_07656.ramsaySystemMatrix`,
  `Papers.arxiv_2506_07656.ramsayStateVec`,
  `Papers.arxiv_2506_07656.ramsayWholeLineStateVec`,
  `Papers.arxiv_2506_07656.exists_l2_weight_ode_system`,
  `Papers.arxiv_2506_07656.exists_l2_weight_ode_system_wholeLine`: linear differential system
  characterization of $\mathcal{F}$ with square-integrable logarithmic-derivative weight $w_f$.
- `Papers.arxiv_2506_07656.ramsayCauchyInit`,
  `Papers.arxiv_2506_07656.ramsayExactTrajectory`,
  `Papers.arxiv_2506_07656.hasDerivWithinAt_ramsayExactTrajectory`,
  `Papers.arxiv_2506_07656.eqOn_ramsayExactTrajectory_of_cauchy_solution`,
  `Papers.arxiv_2506_07656.existsUnique_ramsay_cauchy_solution`,
  `Papers.arxiv_2506_07656.monotoneOn_ramsayExactTrajectory_zero`,
  `Papers.arxiv_2506_07656.derivWithin_log_derivWithin_ramsayExactTrajectory_zero`,
  `Papers.arxiv_2506_07656.ramsayExactTrajectory_zero_mem_smoothMonotoneSpace`,
  `Papers.arxiv_2506_07656.strictMonoOn_ramsayExactTrajectory_zero`: closed-form Cauchy
  trajectory, uniqueness on $[0, \mathsf{T}]$, monotonicity, and converse $\mathcal{F}$ membership.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 4
  (`\label{sec: DATA_An}`, lines 340--376): smooth monotone
  function space, differential system characterization, and Cauchy problem.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2506_07656

/-! ### Private calculus and integrability helpers -/

private theorem derivWithin_Icc_of_hasDerivAt {endTime : ℝ} (hT : 0 < endTime) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 endTime, HasDerivAt f (f' t) t) {t : ℝ} (ht : t ∈ Set.Icc 0 endTime) :
    derivWithin f (Set.Icc 0 endTime) t = f' t :=
  (hf t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private theorem memLp_two_restrict_Icc_of_continuousOn {endTime : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 endTime)) :
    MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 endTime)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact MeasureTheory.MemLp.of_bound (hw.aestronglyMeasurable measurableSet_Icc) C
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hC)

private theorem hasDerivWithinAt_integral_Icc {endTime : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 endTime)) {t : ℝ} (ht : t ∈ Set.Icc 0 endTime) :
    HasDerivWithinAt (fun s ↦ ∫ u in 0..s, f u) (f t) (Set.Icc 0 endTime) t := by
  have hfact : Fact (t ∈ Set.Icc 0 endTime) := Fact.mk ht
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf.continuousWithinAt ht)

private theorem eq_on_Icc_of_hasDerivWithinAt_zero {endTime : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc 0 endTime, HasDerivWithinAt φ 0 (Set.Icc 0 endTime) t)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 endTime) (hy : y ∈ Set.Icc 0 endTime) : φ y = φ x := by
  have hbound := (convex_Icc 0 endTime).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hφ (fun _ _ ↦ by simp) hx hy
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound

/-! ### 1. Ramsay's Smooth Monotone Function Spaces -/

/-- The Ramsay space of smooth strictly increasing functions on `[0, endTime]` whose positive
derivative has a differentiable logarithm with square-integrable logarithmic derivative on
`[0, endTime]`. -/
def smoothMonotoneSpace (endTime : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ |
    DifferentiableOn ℝ f (Set.Icc 0 endTime) ∧
    (∀ t ∈ Set.Icc 0 endTime, 0 < derivWithin f (Set.Icc 0 endTime) t) ∧
    DifferentiableOn ℝ (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t))
      (Set.Icc 0 endTime) ∧
    MeasureTheory.MemLp
      (derivWithin (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t)) (Set.Icc 0 endTime))
      2 (MeasureTheory.volume.restrict (Set.Icc 0 endTime))}

theorem smoothMonotoneSpace_def (endTime : ℝ) :
    smoothMonotoneSpace endTime =
      {f : ℝ → ℝ |
        DifferentiableOn ℝ f (Set.Icc 0 endTime) ∧
        (∀ t ∈ Set.Icc 0 endTime, 0 < derivWithin f (Set.Icc 0 endTime) t) ∧
        DifferentiableOn ℝ (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t))
          (Set.Icc 0 endTime) ∧
        MeasureTheory.MemLp
          (derivWithin (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t))
            (Set.Icc 0 endTime))
          2 (MeasureTheory.volume.restrict (Set.Icc 0 endTime))} := by
  unfold smoothMonotoneSpace; rfl

@[simp, grind =]
theorem mem_smoothMonotoneSpace_iff {endTime : ℝ} {f : ℝ → ℝ} :
    f ∈ smoothMonotoneSpace endTime ↔
      DifferentiableOn ℝ f (Set.Icc 0 endTime) ∧
      (∀ t ∈ Set.Icc 0 endTime, 0 < derivWithin f (Set.Icc 0 endTime) t) ∧
      DifferentiableOn ℝ (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t))
        (Set.Icc 0 endTime) ∧
      MeasureTheory.MemLp
        (derivWithin (fun t ↦ Real.log (derivWithin f (Set.Icc 0 endTime) t)) (Set.Icc 0 endTime))
        2 (MeasureTheory.volume.restrict (Set.Icc 0 endTime)) := by
  rw [smoothMonotoneSpace_def]; exact Iff.rfl

/-- Whole-line counterpart of Ramsay's smooth monotone space, consisting of globally differentiable
functions `f : ℝ → ℝ` with everywhere positive derivative, differentiable logarithmic derivative,
and globally square-integrable logarithmic derivative. -/
def smoothMonotoneWholeLine : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ |
    Differentiable ℝ f ∧ (∀ t : ℝ, 0 < deriv f t) ∧
    Differentiable ℝ (fun t ↦ Real.log (deriv f t)) ∧
    MeasureTheory.MemLp (deriv (fun t ↦ Real.log (deriv f t))) 2 MeasureTheory.volume}

theorem smoothMonotoneWholeLine_def :
    smoothMonotoneWholeLine =
      {f : ℝ → ℝ |
        Differentiable ℝ f ∧ (∀ t : ℝ, 0 < deriv f t) ∧
        Differentiable ℝ (fun t ↦ Real.log (deriv f t)) ∧
        MeasureTheory.MemLp (deriv (fun t ↦ Real.log (deriv f t))) 2 MeasureTheory.volume} := by
  unfold smoothMonotoneWholeLine; rfl

@[simp, grind =]
theorem mem_smoothMonotoneWholeLine_iff {f : ℝ → ℝ} :
    f ∈ smoothMonotoneWholeLine ↔
      Differentiable ℝ f ∧ (∀ t : ℝ, 0 < deriv f t) ∧
      Differentiable ℝ (fun t ↦ Real.log (deriv f t)) ∧
      MeasureTheory.MemLp (deriv (fun t ↦ Real.log (deriv f t))) 2 MeasureTheory.volume := by
  rw [smoothMonotoneWholeLine_def]; exact Iff.rfl

/-- Every function in `smoothMonotoneSpace endTime` for `0 < endTime` is strictly increasing on
`[0, endTime]`. -/
theorem strictMonoOn_of_mem_smoothMonotoneSpace {endTime : ℝ} (hT : 0 < endTime) {f : ℝ → ℝ}
    (hf : f ∈ smoothMonotoneSpace endTime) : StrictMonoOn f (Set.Icc 0 endTime) := by
  obtain ⟨hf_diff, hf_pos, -, -⟩ := hf
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 endTime) hf_diff.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have ht_mem : t ∈ Set.Icc 0 endTime := Set.Ioo_subset_Icc_self ht
  have hderiv : derivWithin f (Set.Icc 0 endTime) t = deriv f t :=
    ((hf_diff.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT t ht_mem)
  exact hderiv ▸ hf_pos t ht_mem

/-- Every function in `smoothMonotoneWholeLine` is strictly increasing on `ℝ`. -/
theorem strictMono_of_mem_smoothMonotoneWholeLine {f : ℝ → ℝ} (hf : f ∈ smoothMonotoneWholeLine) :
    StrictMono f := strictMono_of_deriv_pos hf.2.1

/-- Every affine imbibition profile `t ↦ q0 + v0 * t` with positive absorption rate `0 < v0`
belongs to `smoothMonotoneSpace endTime` for `0 < endTime`. -/
theorem affine_mem_smoothMonotoneSpace {endTime : ℝ} (hT : 0 < endTime) (q0 : ℝ) {v0 : ℝ}
    (hv0 : 0 < v0) : (fun t ↦ q0 + v0 * t) ∈ smoothMonotoneSpace endTime := by
  set I := Set.Icc 0 endTime
  set f : ℝ → ℝ := fun t ↦ q0 + v0 * t
  have hf_has : ∀ t : ℝ, HasDerivAt f v0 t := fun t ↦ by
    simpa [f] using ((hasDerivAt_id t).const_mul v0).const_add q0
  have hf_deriv : ∀ t ∈ I, derivWithin f I t = v0 := fun t ht ↦
    derivWithin_Icc_of_hasDerivAt hT (fun s _ ↦ hf_has s) ht
  have hlog_eq : Set.EqOn (fun t ↦ Real.log (derivWithin f I t)) (fun _ ↦ Real.log v0) I :=
    fun t ht ↦ by dsimp only; rw [hf_deriv t ht]
  have hlog_has : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ Real.log (derivWithin f I s)) 0 I t :=
    fun t ht ↦ (hasDerivWithinAt_const t I (Real.log v0)).congr hlog_eq (hlog_eq ht)
  refine ⟨fun t _ ↦ (hf_has t).differentiableAt.differentiableWithinAt,
    fun t ht ↦ by rw [hf_deriv t ht]; exact hv0,
    fun t ht ↦ (hlog_has t ht).differentiableWithinAt, ?_⟩
  have hw0 : ∀ t ∈ I, derivWithin (fun s ↦ Real.log (derivWithin f I s)) I t = 0 :=
    fun t ht ↦ (hlog_has t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  exact MeasureTheory.MemLp.zero.ae_eq
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hw0 t ht).symm)

/-- Every saturating exponential imbibition profile `t ↦ qMax - a * Real.exp (-r * t)` with
`0 < a` and `0 < r` belongs to `smoothMonotoneSpace endTime` for `0 < endTime`. -/
theorem saturating_exp_mem_smoothMonotoneSpace {endTime : ℝ} (hT : 0 < endTime) (qMax : ℝ)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (fun t ↦ qMax - a * Real.exp (-r * t)) ∈ smoothMonotoneSpace endTime := by
  set I := Set.Icc 0 endTime
  set f : ℝ → ℝ := fun t ↦ qMax - a * Real.exp (-r * t)
  have hf_has : ∀ t : ℝ, HasDerivAt f (a * r * Real.exp (-r * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa using (hasDerivAt_id t).const_mul (-r)
    have hsub := (hasDerivAt_const t qMax).fun_sub (hlin.exp.const_mul a)
    simpa only [show 0 - a * (Real.exp (-r * t) * -r) = a * r * Real.exp (-r * t) by ring]
      using hsub
  have hf_deriv : ∀ t ∈ I, derivWithin f I t = a * r * Real.exp (-r * t) := fun t ht ↦
    derivWithin_Icc_of_hasDerivAt hT (fun s _ ↦ hf_has s) ht
  have har : 0 < a * r := mul_pos ha hr
  have hlog_eq : Set.EqOn (fun t ↦ Real.log (derivWithin f I t))
      (fun t ↦ Real.log (a * r) - r * t) I := fun t ht ↦ by
    dsimp only; rw [hf_deriv t ht, Real.log_mul har.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlog_has : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ Real.log (derivWithin f I s)) (-r) I t :=
    fun t ht ↦ by
      have hm : HasDerivWithinAt (fun s : ℝ ↦ r * s) r I t := by
        simpa using (hasDerivWithinAt_id t I).const_mul r
      have haff : HasDerivWithinAt (fun s : ℝ ↦ Real.log (a * r) - r * s) (-r) I t := by
        simpa using (hasDerivWithinAt_const t I (Real.log (a * r))).fun_sub hm
      exact haff.congr hlog_eq (hlog_eq ht)
  refine ⟨fun t _ ↦ (hf_has t).differentiableAt.differentiableWithinAt,
    fun t ht ↦ by rw [hf_deriv t ht]; exact mul_pos har (Real.exp_pos _),
    fun t ht ↦ (hlog_has t ht).differentiableWithinAt, ?_⟩
  have hw_const : ∀ t ∈ I, derivWithin (fun s ↦ Real.log (derivWithin f I s)) I t = -r :=
    fun t ht ↦ (hlog_has t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  exact (MeasureTheory.memLp_const (-r)).ae_eq
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hw_const t ht).symm)

/-! ### 2. Ramsay's Linear Differential System Characterization -/

/-- The `2 × 2` coefficient matrix `[[0, 1], [0, w]]` of Ramsay's first-order linear differential
system for smooth monotone functions. -/
def ramsaySystemMatrix (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => 1 | 1, 1 => w | _, _ => 0

theorem ramsaySystemMatrix_def (w : ℝ) :
    ramsaySystemMatrix w =
      Matrix.of fun i j ↦ match i.1, j.1 with | 0, 1 => 1 | 1, 1 => w | _, _ => 0 := by
  unfold ramsaySystemMatrix; rfl

@[simp, grind =] theorem ramsaySystemMatrix_zero_zero (w : ℝ) : ramsaySystemMatrix w 0 0 = 0 := by
  simp [ramsaySystemMatrix_def]
@[simp, grind =] theorem ramsaySystemMatrix_zero_one (w : ℝ) : ramsaySystemMatrix w 0 1 = 1 := by
  simp [ramsaySystemMatrix_def]
@[simp, grind =] theorem ramsaySystemMatrix_one_zero (w : ℝ) : ramsaySystemMatrix w 1 0 = 0 := by
  simp [ramsaySystemMatrix_def]
@[simp, grind =] theorem ramsaySystemMatrix_one_one (w : ℝ) : ramsaySystemMatrix w 1 1 = w := by
  simp [ramsaySystemMatrix_def]

@[simp, grind =]
theorem ramsaySystemMatrix_mulVec_zero (w : ℝ) (v : Fin 2 → ℝ) :
    (ramsaySystemMatrix w *ᵥ v) 0 = v 1 := by
  simp [ramsaySystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem ramsaySystemMatrix_mulVec_one (w : ℝ) (v : Fin 2 → ℝ) :
    (ramsaySystemMatrix w *ᵥ v) 1 = w * v 1 := by
  simp [ramsaySystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two-component state vector `![f t, derivWithin f (Set.Icc 0 endTime) t]` pairing `f` with
its derivative within `[0, endTime]`. -/
noncomputable def ramsayStateVec (endTime : ℝ) (f : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![f t, derivWithin f (Set.Icc 0 endTime) t]

theorem ramsayStateVec_def (endTime : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ramsayStateVec endTime f t = ![f t, derivWithin f (Set.Icc 0 endTime) t] := by
  unfold ramsayStateVec; rfl

@[simp, grind =] theorem ramsayStateVec_zero (endTime : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ramsayStateVec endTime f t 0 = f t := by simp [ramsayStateVec_def]

@[simp, grind =] theorem ramsayStateVec_one (endTime : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ramsayStateVec endTime f t 1 = derivWithin f (Set.Icc 0 endTime) t := by
  simp [ramsayStateVec_def]

/-- Whole-line counterpart `![f t, deriv f t]` of the Ramsay state vector. -/
noncomputable def ramsayWholeLineStateVec (f : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := ![f t, deriv f t]

theorem ramsayWholeLineStateVec_def (f : ℝ → ℝ) (t : ℝ) :
    ramsayWholeLineStateVec f t = ![f t, deriv f t] := by
  unfold ramsayWholeLineStateVec; rfl

@[simp, grind =] theorem ramsayWholeLineStateVec_zero (f : ℝ → ℝ) (t : ℝ) :
    ramsayWholeLineStateVec f t 0 = f t := by simp [ramsayWholeLineStateVec_def]

@[simp, grind =] theorem ramsayWholeLineStateVec_one (f : ℝ → ℝ) (t : ℝ) :
    ramsayWholeLineStateVec f t 1 = deriv f t := by simp [ramsayWholeLineStateVec_def]

/-- For every `0 < endTime` and `f ∈ smoothMonotoneSpace endTime`, there exists a square-integrable
weight `w` on `[0, endTime]` such that `ramsayStateVec endTime f` satisfies
`F'(t) = ramsaySystemMatrix (w t) *ᵥ F(t)` at every point of `[0, endTime]`. -/
theorem exists_l2_weight_ode_system {endTime : ℝ} (hT : 0 < endTime) {f : ℝ → ℝ}
    (hf : f ∈ smoothMonotoneSpace endTime) :
    ∃ w : ℝ → ℝ,
      MeasureTheory.MemLp w 2 (MeasureTheory.volume.restrict (Set.Icc 0 endTime)) ∧
      ∀ t ∈ Set.Icc 0 endTime,
        HasDerivWithinAt (ramsayStateVec endTime f)
          (ramsaySystemMatrix (w t) *ᵥ ramsayStateVec endTime f t) (Set.Icc 0 endTime) t := by
  set I := Set.Icc 0 endTime
  obtain ⟨hf_diff, hf_pos, hg_diff, hw_lp⟩ := hf
  set g : ℝ → ℝ := fun s ↦ Real.log (derivWithin f I s)
  refine ⟨derivWithin g I, hw_lp, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, ramsayStateVec_zero, ramsaySystemMatrix_mulVec_zero,
      ramsayStateVec_one]
    exact (hf_diff t ht).hasDerivWithinAt
  · simp only [Fin.mk_one, ramsayStateVec_one, ramsaySystemMatrix_mulVec_one]
    have hexp_eq : ∀ s ∈ I, derivWithin f I s = Real.exp (g s) := fun s hs ↦
      (Real.exp_log (hf_pos s hs)).symm
    have hexp_deriv : derivWithin (fun s ↦ Real.exp (g s)) I t =
        derivWithin g I t * derivWithin f I t := by
      rw [derivWithin_exp (hg_diff t ht) (uniqueDiffOn_Icc hT t ht),
        Real.exp_log (hf_pos t ht), mul_comm]
    exact (hexp_deriv ▸ (hg_diff t ht).exp.hasDerivWithinAt).congr hexp_eq (hexp_eq t ht)

/-- Whole-line counterpart of Ramsay's differential system characterization: every
`f ∈ smoothMonotoneWholeLine` admits a globally square-integrable weight `w` such that
`ramsayWholeLineStateVec f` satisfies `F'(t) = ramsaySystemMatrix (w t) *ᵥ F(t)` on `ℝ`. -/
theorem exists_l2_weight_ode_system_wholeLine {f : ℝ → ℝ} (hf : f ∈ smoothMonotoneWholeLine) :
    ∃ w : ℝ → ℝ,
      MeasureTheory.MemLp w 2 MeasureTheory.volume ∧
      ∀ t : ℝ,
        HasDerivAt (ramsayWholeLineStateVec f)
          (ramsaySystemMatrix (w t) *ᵥ ramsayWholeLineStateVec f t) t := by
  obtain ⟨hf_diff, hf_pos, hg_diff, hw_lp⟩ := hf
  set g : ℝ → ℝ := fun s ↦ Real.log (deriv f s)
  refine ⟨deriv g, hw_lp, fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, ramsayWholeLineStateVec_zero, ramsaySystemMatrix_mulVec_zero,
      ramsayWholeLineStateVec_one]
    exact (hf_diff t).hasDerivAt
  · simp only [Fin.mk_one, ramsayWholeLineStateVec_one, ramsaySystemMatrix_mulVec_one]
    have hexp : HasDerivAt (fun s ↦ Real.exp (g s)) (deriv g t * deriv f t) t := by
      have hc := (hg_diff t).hasDerivAt.exp
      rwa [Real.exp_log (hf_pos t), mul_comm] at hc
    have hfun : (fun s ↦ Real.exp (g s)) = deriv f := funext fun s ↦ Real.exp_log (hf_pos s)
    rwa [hfun] at hexp

/-! ### 3. Cauchy Problem Solution, Uniqueness, and Converse Membership -/

/-- Finite-difference initial condition vector `![q0, (q1 - q0) / (tau1 - tau0)]` constructed from
the first two observed data pairs `(tau0, q0)` and `(tau1, q1)`. -/
noncomputable def ramsayCauchyInit (q0 q1 tau0 tau1 : ℝ) : Fin 2 → ℝ :=
  ![q0, (q1 - q0) / (tau1 - tau0)]

theorem ramsayCauchyInit_def (q0 q1 tau0 tau1 : ℝ) :
    ramsayCauchyInit q0 q1 tau0 tau1 = ![q0, (q1 - q0) / (tau1 - tau0)] := by
  unfold ramsayCauchyInit; rfl

@[simp, grind =] theorem ramsayCauchyInit_zero (q0 q1 tau0 tau1 : ℝ) :
    ramsayCauchyInit q0 q1 tau0 tau1 0 = q0 := by simp [ramsayCauchyInit_def]

@[simp, grind =] theorem ramsayCauchyInit_one (q0 q1 tau0 tau1 : ℝ) :
    ramsayCauchyInit q0 q1 tau0 tau1 1 = (q1 - q0) / (tau1 - tau0) := by
  simp [ramsayCauchyInit_def]

/-- Exact closed-form trajectory of Ramsay's linear differential system with weight `w` and initial
state `initVec` at `t = 0`. -/
noncomputable def ramsayExactTrajectory (w : ℝ → ℝ) (initVec : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![initVec 0 + initVec 1 * ∫ s in 0..t, Real.exp (∫ u in 0..s, w u),
    initVec 1 * Real.exp (∫ u in 0..t, w u)]

theorem ramsayExactTrajectory_def (w : ℝ → ℝ) (initVec : Fin 2 → ℝ) (t : ℝ) :
    ramsayExactTrajectory w initVec t =
      ![initVec 0 + initVec 1 * ∫ s in 0..t, Real.exp (∫ u in 0..s, w u),
        initVec 1 * Real.exp (∫ u in 0..t, w u)] := by
  unfold ramsayExactTrajectory; rfl

@[simp, grind =] theorem ramsayExactTrajectory_apply_zero (w : ℝ → ℝ) (initVec : Fin 2 → ℝ)
    (t : ℝ) : ramsayExactTrajectory w initVec t 0 =
      initVec 0 + initVec 1 * ∫ s in 0..t, Real.exp (∫ u in 0..s, w u) := by
  simp [ramsayExactTrajectory_def]

@[simp, grind =] theorem ramsayExactTrajectory_apply_one (w : ℝ → ℝ) (initVec : Fin 2 → ℝ)
    (t : ℝ) : ramsayExactTrajectory w initVec t 1 = initVec 1 * Real.exp (∫ u in 0..t, w u) := by
  simp [ramsayExactTrajectory_def]

@[simp, grind =] theorem ramsayExactTrajectory_at_zero (w : ℝ → ℝ) (initVec : Fin 2 → ℝ) :
    ramsayExactTrajectory w initVec 0 = initVec := by ext i; fin_cases i <;> simp

/-- For any continuous weight `w` on `[0, endTime]` and initial vector `initVec`,
`ramsayExactTrajectory w initVec` satisfies `F'(t) = ramsaySystemMatrix (w t) *ᵥ F(t)` at every
`t ∈ [0, endTime]`. -/
theorem hasDerivWithinAt_ramsayExactTrajectory {endTime : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 endTime)) (initVec : Fin 2 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 endTime) :
    HasDerivWithinAt (ramsayExactTrajectory w initVec)
      (ramsaySystemMatrix (w t) *ᵥ ramsayExactTrajectory w initVec t) (Set.Icc 0 endTime) t := by
  set I := Set.Icc 0 endTime
  have hW_deriv : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ ∫ u in 0..r, w u) (w s) I s :=
    fun s hs ↦ hasDerivWithinAt_integral_Icc hw hs
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (∫ u in 0..s, w u)) I :=
    Real.continuous_exp.comp_continuousOn (fun s hs ↦ (hW_deriv s hs).continuousWithinAt)
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, ramsayExactTrajectory_apply_zero, ramsaySystemMatrix_mulVec_zero,
      ramsayExactTrajectory_apply_one]
    simpa using ((hasDerivWithinAt_integral_Icc hexp_cont ht).const_mul (initVec 1)).const_add
      (initVec 0)
  · simp only [Fin.mk_one, ramsayExactTrajectory_apply_one, ramsaySystemMatrix_mulVec_one]
    have hc := (hW_deriv t ht).exp
    rw [mul_comm] at hc
    simpa only [mul_left_comm (initVec 1)] using hc.const_mul (initVec 1)

/-- Any solution `F` on `[0, endTime]` (`0 < endTime`) to Ramsay's Cauchy problem with continuous
weight `w` and initial value `F 0 = initVec` coincides on `[0, endTime]` with
`ramsayExactTrajectory w initVec`. -/
theorem eqOn_ramsayExactTrajectory_of_cauchy_solution {endTime : ℝ} (hT : 0 < endTime)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 endTime)) {initVec : Fin 2 → ℝ}
    {F : ℝ → Fin 2 → ℝ} (hF0 : F 0 = initVec)
    (hF : ∀ t ∈ Set.Icc 0 endTime,
      HasDerivWithinAt F (ramsaySystemMatrix (w t) *ᵥ F t) (Set.Icc 0 endTime) t) :
    Set.EqOn F (ramsayExactTrajectory w initVec) (Set.Icc 0 endTime) := by
  set I := Set.Icc 0 endTime
  have h0_mem : (0 : ℝ) ∈ I := Set.left_mem_Icc.mpr hT.le
  have hF_comp : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ F s 0) (F t 1) I t ∧
      HasDerivWithinAt (fun s ↦ F s 1) (w t * F t 1) I t := fun t ht ↦ by
    have hpi := hasDerivWithinAt_pi.mp (hF t ht)
    exact ⟨by simpa using hpi 0, by simpa using hpi 1⟩
  have hF1_eq : ∀ t ∈ I, F t 1 = ramsayExactTrajectory w initVec t 1 := by
    set φ₁ : ℝ → ℝ := fun s ↦ F s 1 * Real.exp (-(∫ u in 0..s, w u))
    have hφ₁_deriv : ∀ t ∈ I, HasDerivWithinAt φ₁ 0 I t := fun t ht ↦ by
      have hexp := ((hasDerivWithinAt_integral_Icc hw ht).fun_neg).exp
      simpa only [φ₁, show w t * F t 1 * Real.exp (-(∫ u in 0..t, w u)) +
        F t 1 * (Real.exp (-(∫ u in 0..t, w u)) * -w t) = 0 by ring] using
        (hF_comp t ht).2.fun_mul hexp
    intro t ht
    have hconst := (eq_on_Icc_of_hasDerivWithinAt_zero hφ₁_deriv h0_mem ht).trans
      (by simp [φ₁, hF0] : φ₁ 0 = initVec 1)
    calc F t 1 = φ₁ t * Real.exp (∫ u in 0..t, w u) := by
          simp only [φ₁, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = ramsayExactTrajectory w initVec t 1 := by rw [hconst]; rfl
  have hF0_eq : ∀ t ∈ I, F t 0 = ramsayExactTrajectory w initVec t 0 := by
    set φ₀ : ℝ → ℝ := fun s ↦ F s 0 - ramsayExactTrajectory w initVec s 0
    have hφ₀_deriv : ∀ t ∈ I, HasDerivWithinAt φ₀ 0 I t := fun t ht ↦ by
      have hexact := (hasDerivWithinAt_pi.mp
        (hasDerivWithinAt_ramsayExactTrajectory hw initVec ht)) 0
      simp only [ramsaySystemMatrix_mulVec_zero] at hexact
      have hsub := (hF_comp t ht).1.fun_sub hexact
      rwa [hF1_eq t ht, sub_self] at hsub
    intro t ht
    exact sub_eq_zero.mp ((eq_on_Icc_of_hasDerivWithinAt_zero hφ₀_deriv h0_mem ht).trans
      (by simp [φ₀, hF0]))
  intro t ht; ext i; fin_cases i
  · exact hF0_eq t ht
  · exact hF1_eq t ht

/-- Existence and uniqueness on `[0, endTime]` (`0 < endTime`) of solutions to Ramsay's Cauchy
problem with continuous weight `w` and initial state `initVec`. -/
theorem existsUnique_ramsay_cauchy_solution {endTime : ℝ} (hT : 0 < endTime) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 endTime)) (initVec : Fin 2 → ℝ) :
    ∃ F : ℝ → Fin 2 → ℝ,
      (F 0 = initVec ∧
        ∀ t ∈ Set.Icc 0 endTime,
          HasDerivWithinAt F (ramsaySystemMatrix (w t) *ᵥ F t) (Set.Icc 0 endTime) t) ∧
      ∀ G : ℝ → Fin 2 → ℝ,
        G 0 = initVec →
        (∀ t ∈ Set.Icc 0 endTime,
          HasDerivWithinAt G (ramsaySystemMatrix (w t) *ᵥ G t) (Set.Icc 0 endTime) t) →
        Set.EqOn G F (Set.Icc 0 endTime) :=
  ⟨ramsayExactTrajectory w initVec,
    ⟨ramsayExactTrajectory_at_zero w initVec,
      fun _ ht ↦ hasDerivWithinAt_ramsayExactTrajectory hw initVec ht⟩,
    fun _ hG0 hG ↦ eqOn_ramsayExactTrajectory_of_cauchy_solution hT hw hG0 hG⟩

/-- When `0 ≤ initVec 1` and `w` is continuous on `[0, endTime]`, the first component of
`ramsayExactTrajectory w initVec` is monotone non-decreasing on `[0, endTime]`. -/
theorem monotoneOn_ramsayExactTrajectory_zero {endTime : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 endTime)) {initVec : Fin 2 → ℝ} (hinit : 0 ≤ initVec 1) :
    MonotoneOn (fun t ↦ ramsayExactTrajectory w initVec t 0) (Set.Icc 0 endTime) := by
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (∫ u in 0..s, w u)) (Set.Icc 0 endTime) :=
    Real.continuous_exp.comp_continuousOn
      (fun s hs ↦ (hasDerivWithinAt_integral_Icc hw hs).continuousWithinAt)
  intro a ha b hb hab
  simp only [ramsayExactTrajectory_apply_zero]
  have hint_0a : IntervalIntegrable (fun s ↦ Real.exp (∫ u in 0..s, w u))
      MeasureTheory.volume 0 a :=
    (hexp_cont.mono (Set.Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
  have hint_ab : IntervalIntegrable (fun s ↦ Real.exp (∫ u in 0..s, w u))
      MeasureTheory.volume a b :=
    (hexp_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
  rw [(intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab).symm, mul_add, ← add_assoc]
  exact le_add_of_nonneg_right
    (mul_nonneg hinit (intervalIntegral.integral_nonneg hab fun _ _ ↦ (Real.exp_pos _).le))

private theorem hasDerivWithinAt_log_derivWithin_ramsayExactTrajectory_zero {endTime : ℝ}
    (hT : 0 < endTime) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 endTime))
    {initVec : Fin 2 → ℝ} (hinit : 0 < initVec 1) {t : ℝ} (ht : t ∈ Set.Icc 0 endTime) :
    HasDerivWithinAt
      (fun s ↦ Real.log
        (derivWithin (fun r ↦ ramsayExactTrajectory w initVec r 0) (Set.Icc 0 endTime) s))
      (w t) (Set.Icc 0 endTime) t := by
  set I := Set.Icc 0 endTime
  have hf_deriv : ∀ s ∈ I, derivWithin (fun r ↦ ramsayExactTrajectory w initVec r 0) I s =
      initVec 1 * Real.exp (∫ u in 0..s, w u) := fun s hs ↦ by
    have h0 := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_ramsayExactTrajectory hw initVec hs)) 0
    simp only [ramsaySystemMatrix_mulVec_zero, ramsayExactTrajectory_apply_one] at h0
    exact h0.derivWithin (uniqueDiffOn_Icc hT s hs)
  have hlog_eq : Set.EqOn
      (fun s ↦ Real.log (derivWithin (fun r ↦ ramsayExactTrajectory w initVec r 0) I s))
      (fun s ↦ Real.log (initVec 1) + ∫ u in 0..s, w u) I := fun s hs ↦ by
    dsimp only; rw [hf_deriv s hs, Real.log_mul hinit.ne' (Real.exp_pos _).ne', Real.log_exp]
  exact ((hasDerivWithinAt_integral_Icc hw ht).const_add (Real.log (initVec 1))).congr
    hlog_eq (hlog_eq ht)

/-- For `0 < endTime`, continuous `w` on `[0, endTime]`, and `0 < initVec 1`, the logarithmic
derivative of the first component of `ramsayExactTrajectory w initVec` on `[0, endTime]` recovers
`w` pointwise. -/
theorem derivWithin_log_derivWithin_ramsayExactTrajectory_zero {endTime : ℝ} (hT : 0 < endTime)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 endTime)) {initVec : Fin 2 → ℝ}
    (hinit : 0 < initVec 1) {t : ℝ} (ht : t ∈ Set.Icc 0 endTime) :
    derivWithin
      (fun s ↦ Real.log
        (derivWithin (fun r ↦ ramsayExactTrajectory w initVec r 0) (Set.Icc 0 endTime) s))
      (Set.Icc 0 endTime) t = w t :=
  (hasDerivWithinAt_log_derivWithin_ramsayExactTrajectory_zero hT hw hinit ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- Converse of Ramsay's differential system theorem on `[0, endTime]`: for `0 < endTime`,
continuous `w` on `[0, endTime]`, and `0 < initVec 1`, the first component of
`ramsayExactTrajectory w initVec` belongs to `smoothMonotoneSpace endTime`. -/
theorem ramsayExactTrajectory_zero_mem_smoothMonotoneSpace {endTime : ℝ} (hT : 0 < endTime)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 endTime)) {initVec : Fin 2 → ℝ}
    (hinit : 0 < initVec 1) :
    (fun t ↦ ramsayExactTrajectory w initVec t 0) ∈ smoothMonotoneSpace endTime := by
  set I := Set.Icc 0 endTime
  have hf_has : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ ramsayExactTrajectory w initVec r 0)
      (initVec 1 * Real.exp (∫ u in 0..s, w u)) I s := fun s hs ↦ by
    have h0 := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_ramsayExactTrajectory hw initVec hs)) 0
    simpa only [ramsaySystemMatrix_mulVec_zero, ramsayExactTrajectory_apply_one] using h0
  refine ⟨fun s hs ↦ (hf_has s hs).differentiableWithinAt,
    fun s hs ↦ by
      rw [(hf_has s hs).derivWithin (uniqueDiffOn_Icc hT s hs)]
      exact mul_pos hinit (Real.exp_pos _),
    fun s hs ↦ (hasDerivWithinAt_log_derivWithin_ramsayExactTrajectory_zero
      hT hw hinit hs).differentiableWithinAt, ?_⟩
  exact (memLp_two_restrict_Icc_of_continuousOn hw).ae_eq
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      (derivWithin_log_derivWithin_ramsayExactTrajectory_zero hT hw hinit hs).symm)

/-- When `0 < endTime`, `w` is continuous on `[0, endTime]`, and `0 < initVec 1`, the first
component of `ramsayExactTrajectory w initVec` is strictly increasing on `[0, endTime]`. -/
theorem strictMonoOn_ramsayExactTrajectory_zero {endTime : ℝ} (hT : 0 < endTime) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 endTime)) {initVec : Fin 2 → ℝ} (hinit : 0 < initVec 1) :
    StrictMonoOn (fun t ↦ ramsayExactTrajectory w initVec t 0) (Set.Icc 0 endTime) :=
  strictMonoOn_of_mem_smoothMonotoneSpace hT
    (ramsayExactTrajectory_zero_mem_smoothMonotoneSpace hT hw hinit)

end Papers.arxiv_2506_07656
