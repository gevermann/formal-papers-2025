module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmee Maitra, Ashish R. Hota, Rohit Gupta,
   Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk",
   arXiv:2504.08191, https://arxiv.org/abs/2504.08191. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08191.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Well-Posedness, Integrating-Factor Identities, and Simplex Invariance (Lemma 2.1)

Formalizes Lemma 2.1 (`\label{lem:invariant-set}`,
`main.tex:232-303`) of Urmee Maitra, Ashish R. Hota, Rohit Gupta,
and Alfred O. Hero, *Optimal protection and vaccination against epidemics with reinfection risk*
(`arXiv:2504.08191`):

1. **Admissible measurable controls and Carathéodory / classical ODE solutions**:
   `IsAdmissibleSIRIControl`, `IsSIRICaratheodorySol`, `IsSIRIHasDerivSol`, and exact equivalence
   between Carathéodory integral solutions and classical `HasDerivWithinAt` solutions under
   continuous controls (`isSIRICaratheodorySol_iff_hasDerivSol`).
2. **Total-mass conservation and integrating-factor identities (`\eqref{eq:x=}`)**:
   `siriSol_sum_eq`, `siriSol_xS_eq`, `siriSol_xI_eq`, and `siriSol_xR_eq`, proved via calculus
   along absolutely continuous curves and Lebesgue differentiation.
3. **Strict positivity and positive invariance of `Δ²` and `Δ²_end`**:
   `siriSol_xS_pos_of_pos`, `siriSol_xI_pos_of_pos`, `siriSol_mem_siriSimplex`, and
   `siriSol_mem_siriEndemicSimplex`.
4. **Source erratum counterexample on `[0, 1]³`**:
   `not_forwardInvariant_unitCube` shows that `[0, 1]³` without the simplex sum constraint
   `x_S + x_I + x_R = 1` is not forward invariant.
5. **Global existence and uniqueness of Carathéodory solutions on `[0, T]`**:
   `siriSol_unique`, `exists_siriSol_of_continuousOn`, and `existsUnique_siriSol_Icc` for all
   Lebesgue-measurable admissible controls `u` and initial states `x₀ ∈ siriSimplex`.
-/

namespace Papers.arxiv_2504_08191

open Filter Topology Metric Set MeasureTheory
open scoped NNReal

public section

/-- An input `u : ℝ → ℝ × ℝ` is an admissible measurable SIRI control on `[0, T]` if it is
Lebesgue a.e.-measurable on `[0, T]` and takes values in `siriControlSet p` almost everywhere on
`[0, T]` (`main.tex:238, 317-318`). -/
def IsAdmissibleSIRIControl (p : SIRIParams) (T : ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ siriControlSet p

@[simp, grind =]
lemma isAdmissibleSIRIControl_iff {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ} :
    IsAdmissibleSIRIControl p T u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ siriControlSet p :=
  Iff.rfl

/-- Carathéodory integral solution of the controlled SIRI system `ẋ = F(x, u(t))` on `[0, T]`
starting at `x₀` (`main.tex:240-241`). -/
def IsSIRICaratheodorySol (p : SIRIParams) (T : ℝ) (u : ℝ → ℝ × ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, siriField p (u s) (x s)

@[simp, grind =]
lemma isSIRICaratheodorySol_iff {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsSIRICaratheodorySol p T u x₀ x ↔
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, siriField p (u s) (x s) :=
  Iff.rfl

/-- Classical `HasDerivWithinAt` solution of the controlled SIRI system on `[0, T]`. -/
def IsSIRIHasDerivSol (p : SIRIParams) (T : ℝ) (u : ℝ → ℝ × ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (siriField p (u t) (x t)) (Icc 0 T) t

@[simp, grind =]
lemma isSIRIHasDerivSol_iff {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsSIRIHasDerivSol p T u x₀ x ↔
      x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (siriField p (u t) (x t)) (Icc 0 T) t :=
  Iff.rfl

/-! ### Continuous Linear Coordinates, Vector-Field Regularity, and Control Bounds -/

private noncomputable def xSCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := xS, map_add' := xS_add, map_smul' := xS_smul }

private noncomputable def xICLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := xI, map_add' := xI_add, map_smul' := xI_smul }

private noncomputable def xRCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := xR, map_add' := xR_add, map_smul' := xR_smul }

private lemma xSCLM_apply (x : EuclideanSpace ℝ (Fin 3)) : xSCLM x = xS x := rfl
private lemma xICLM_apply (x : EuclideanSpace ℝ (Fin 3)) : xICLM x = xI x := rfl
private lemma xRCLM_apply (x : EuclideanSpace ℝ (Fin 3)) : xRCLM x = xR x := rfl

private lemma eq_of_coords {x y : EuclideanSpace ℝ (Fin 3)}
    (hS : xS x = xS y) (hI : xI x = xI y) (hR : xR x = xR y) : x = y := by
  rw [← mkState_eta x, ← mkState_eta y, hS, hI, hR]

private lemma eq_mkState_basis (s i r : ℝ) :
    mkState s i r =
      s • mkState 1 0 0 + i • mkState 0 1 0 + r • mkState 0 0 1 := by
  refine eq_of_coords ?_ ?_ ?_ <;>
    simp [xS_add, xI_add, xR_add, xS_smul, xI_smul, xR_smul]

private lemma eq_basis_decomp (x : EuclideanSpace ℝ (Fin 3)) :
    x = xS x • mkState 1 0 0 + xI x • mkState 0 1 0 + xR x • mkState 0 0 1 := by
  conv_lhs => rw [← mkState_eta x]
  exact eq_mkState_basis (xS x) (xI x) (xR x)

private lemma xS_sub (x y : EuclideanSpace ℝ (Fin 3)) : xS (x - y) = xS x - xS y :=
  xSCLM.map_sub x y

private lemma xI_sub (x y : EuclideanSpace ℝ (Fin 3)) : xI (x - y) = xI x - xI y :=
  xICLM.map_sub x y

private lemma xR_sub (x y : EuclideanSpace ℝ (Fin 3)) : xR (x - y) = xR x - xR y :=
  xRCLM.map_sub x y

private lemma siriField_basis_eq (p : SIRIParams) (u : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    siriField p u x =
      (-p.beta * xS x * xI x * u.1 - xS x * u.2) • mkState 1 0 0 +
      (p.beta * xS x * xI x * u.1 + p.betaHat * xR x * xI x * u.1 - p.gamma * xI x) •
        mkState 0 1 0 +
      (-p.betaHat * xR x * xI x * u.1 + xS x * u.2 + p.gamma * xI x) • mkState 0 0 1 := by
  conv_lhs => rw [eq_basis_decomp (siriField p u x)]
  rw [xS_siriField, xI_siriField, xR_siriField]

private lemma siriField_controlAffine_eq (p : SIRIParams) (u : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    siriField p u x =
      siriField p (0, 0) x +
        u.1 • (siriField p (1, 0) x - siriField p (0, 0) x) +
        u.2 • (siriField p (0, 1) x - siriField p (0, 0) x) := by
  refine eq_of_coords ?_ ?_ ?_ <;>
    simp only [xS_add, xI_add, xR_add, xS_smul, xI_smul, xR_smul, xS_sub, xI_sub, xR_sub,
      xS_siriField, xI_siriField, xR_siriField] <;>
    ring

/-- Joint continuity of the SIRI vector field `(u, x) ↦ siriField p u x`. -/
lemma continuous_siriField_uncurry (p : SIRIParams) :
    Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ siriField p ux.1 ux.2) := by
  have h : (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ siriField p ux.1 ux.2) =
      fun ux ↦
        (-p.beta * xSCLM ux.2 * xICLM ux.2 * ux.1.1 - xSCLM ux.2 * ux.1.2) • mkState 1 0 0 +
        (p.beta * xSCLM ux.2 * xICLM ux.2 * ux.1.1 +
          p.betaHat * xRCLM ux.2 * xICLM ux.2 * ux.1.1 - p.gamma * xICLM ux.2) •
          mkState 0 1 0 +
        (-p.betaHat * xRCLM ux.2 * xICLM ux.2 * ux.1.1 +
          xSCLM ux.2 * ux.1.2 + p.gamma * xICLM ux.2) • mkState 0 0 1 := by
    ext1 ux; exact siriField_basis_eq p ux.1 ux.2
  rw [h]
  have hcS : Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ xSCLM ux.2) :=
    xSCLM.continuous.comp continuous_snd
  have hcI : Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ xICLM ux.2) :=
    xICLM.continuous.comp continuous_snd
  have hcR : Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ xRCLM ux.2) :=
    xRCLM.continuous.comp continuous_snd
  have hc1 : Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ ux.1.1) :=
    continuous_fst.fst
  have hc2 : Continuous (fun ux : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ ux.1.2) :=
    continuous_fst.snd
  fun_prop

/-- Coordinate bounds of an admissible SIRI control a.e. on `[0, T]`. -/
lemma IsAdmissibleSIRIControl.ae_bounds {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleSIRIControl p T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      p.uPMin ≤ (u t).1 ∧ (u t).1 ≤ 1 ∧ 0 ≤ (u t).2 ∧ (u t).2 ≤ p.uVMax :=
  hu.2.mono fun _ ht ↦ mem_siriControlSet_iff.mp ht

/-- Every admissible SIRI control is `L¹`-integrable on `[0, T]`. -/
lemma IsAdmissibleSIRIControl.integrableOn {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ}
    (hu : IsAdmissibleSIRIControl p T u) : IntegrableOn u (Icc 0 T) := by
  have hμ : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  refine Integrable.of_bound hu.1 1 ?_
  filter_upwards [hu.ae_bounds] with t ⟨_, h2, h3, h4⟩
  have hu1 : |(u t).1| ≤ 1 := abs_le.mpr ⟨by linarith [p.uPMin_pos], h2⟩
  have hu2 : |(u t).2| ≤ 1 := abs_le.mpr ⟨by linarith, h4.trans p.uVMax_lt_one.le⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hu1 hu2

/-- Any continuous function `u : ℝ → ℝ × ℝ` mapping `[0, T]` into `siriControlSet p` is an
admissible SIRI control. -/
lemma IsAdmissibleSIRIControl.of_continuousOn {p : SIRIParams} {T : ℝ} {u : ℝ → ℝ × ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ siriControlSet p) :
    IsAdmissibleSIRIControl p T u :=
  ⟨hu_cont.aestronglyMeasurable measurableSet_Icc,
    (ae_restrict_mem measurableSet_Icc).mono hu_mem⟩

private lemma contDiff_siriField_const (p : SIRIParams) (u : ℝ × ℝ) :
    ContDiff ℝ 1 (siriField p u) := by
  have h : siriField p u = fun x ↦
      (-p.beta * xSCLM x * xICLM x * u.1 - xSCLM x * u.2) • mkState 1 0 0 +
      (p.beta * xSCLM x * xICLM x * u.1 +
        p.betaHat * xRCLM x * xICLM x * u.1 - p.gamma * xICLM x) • mkState 0 1 0 +
      (-p.betaHat * xRCLM x * xICLM x * u.1 +
        xSCLM x * u.2 + p.gamma * xICLM x) • mkState 0 0 1 := by
    ext1 x; exact siriField_basis_eq p u x
  rw [h]
  have hS : ContDiff ℝ 1 xSCLM := xSCLM.contDiff
  have hI : ContDiff ℝ 1 xICLM := xICLM.contDiff
  have hR : ContDiff ℝ 1 xRCLM := xRCLM.contDiff
  fun_prop

private lemma exists_siriField_lipschitz_bound (p : SIRIParams) (R : ℝ) :
    ∃ M ≥ (0 : ℝ), ∃ L : ℝ≥0,
      (∀ u ∈ siriControlSet p, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ‖siriField p u x‖ ≤ M) ∧
      (∀ u ∈ siriControlSet p,
        LipschitzOnWith L (siriField p u) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) := by
  let S_ball : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 R
  have hconv : Convex ℝ S_ball := convex_closedBall 0 R
  have hcomp_ball : IsCompact S_ball := isCompact_closedBall 0 R
  have hcomp : IsCompact (siriControlSet p ×ˢ S_ball) :=
    (siriControlSet_isCompact p).prod hcomp_ball
  obtain ⟨M₀, hM₀⟩ :=
    hcomp.exists_bound_of_continuousOn (continuous_siriField_uncurry p).continuousOn
  obtain ⟨L₀, hL₀⟩ := (contDiff_siriField_const p (0, 0)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hconv hcomp_ball
  obtain ⟨L₁, hL₁⟩ := ((contDiff_siriField_const p (1, 0)).sub
    (contDiff_siriField_const p (0, 0))).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hconv hcomp_ball
  obtain ⟨L₂, hL₂⟩ := ((contDiff_siriField_const p (0, 1)).sub
    (contDiff_siriField_const p (0, 0))).contDiffOn.exists_lipschitzOnWith
    one_ne_zero hconv hcomp_ball
  refine ⟨max M₀ 0, le_max_right M₀ 0, L₀ + L₁ + L₂,
    fun u hu x hx ↦ (hM₀ (u, x) ⟨hu, hx⟩).trans (le_max_left M₀ 0), fun u hu ↦ ?_⟩
  obtain ⟨_, huP2, _, huV2⟩ := mem_siriControlSet_iff.mp hu
  have hu1 : |u.1| ≤ 1 := abs_le.mpr ⟨by linarith [p.uPMin_pos], huP2⟩
  have hu2 : |u.2| ≤ 1 := abs_le.mpr ⟨by linarith, huV2.trans p.uVMax_lt_one.le⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_add,
    siriField_controlAffine_eq p u x, siriField_controlAffine_eq p u y]
  set g₁ := fun z : EuclideanSpace ℝ (Fin 3) ↦ siriField p (1, 0) z - siriField p (0, 0) z
  set g₂ := fun z : EuclideanSpace ℝ (Fin 3) ↦ siriField p (0, 1) z - siriField p (0, 0) z
  have hsplit : (siriField p (0, 0) x + u.1 • g₁ x + u.2 • g₂ x) -
      (siriField p (0, 0) y + u.1 • g₁ y + u.2 • g₂ y) =
      (siriField p (0, 0) x - siriField p (0, 0) y) +
      u.1 • (g₁ x - g₁ y) + u.2 • (g₂ x - g₂ y) := by
    simp only [smul_sub]; abel
  rw [hsplit]
  have hd0 : ‖siriField p (0, 0) x - siriField p (0, 0) y‖ ≤ L₀ * ‖x - y‖ := by
    simpa [dist_eq_norm] using hL₀.dist_le_mul x hx y hy
  have hd1 : ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖ := by
    simpa [dist_eq_norm] using hL₁.dist_le_mul x hx y hy
  have hd2 : ‖g₂ x - g₂ y‖ ≤ L₂ * ‖x - y‖ := by
    simpa [dist_eq_norm] using hL₂.dist_le_mul x hx y hy
  have hn : ‖(siriField p (0, 0) x - siriField p (0, 0) y) +
      u.1 • (g₁ x - g₁ y) + u.2 • (g₂ x - g₂ y)‖ ≤
      ‖siriField p (0, 0) x - siriField p (0, 0) y‖ +
      |u.1| * ‖g₁ x - g₁ y‖ + |u.2| * ‖g₂ x - g₂ y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [norm_smul, Real.norm_eq_abs]
  have hm1 : |u.1| * ‖g₁ x - g₁ y‖ ≤ 1 * (L₁ * ‖x - y‖) :=
    mul_le_mul hu1 hd1 (norm_nonneg _) zero_le_one
  have hm2 : |u.2| * ‖g₂ x - g₂ y‖ ≤ 1 * (L₂ * ‖x - y‖) :=
    mul_le_mul hu2 hd2 (norm_nonneg _) zero_le_one
  linarith

private lemma integrableOn_siriField_along {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun s ↦ siriField p (u s) (x s)) (Icc 0 T) := by
  have hcomp_img : IsCompact (x '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx
  obtain ⟨R, hR⟩ := hcomp_img.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨M, _, _, hM, _⟩ := exists_siriField_lipschitz_bound p R
  have hμ : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun s ↦ siriField p (u s) (x s))
      (volume.restrict (Icc 0 T)) :=
    (continuous_siriField_uncurry p).comp_aestronglyMeasurable
      (hu.1.prodMk (hx.aestronglyMeasurable measurableSet_Icc))
  refine Integrable.of_bound hmeas M ?_
  filter_upwards [hu.2, ae_restrict_mem measurableSet_Icc] with s hus hs
  exact hM (u s) hus (x s) (hR ⟨s, hs, rfl⟩)

private lemma intervalIntegrable_siriField_along {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hx : ContinuousOn x (Icc 0 T))
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ siriField p (u s) (x s)) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_siriField_along hu hx).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

/-- Equivalence between Carathéodory integral solutions and classical `HasDerivWithinAt` solutions
on `[0, T]` when the control `u` is continuous on `[0, T]`. -/
theorem isSIRICaratheodorySol_iff_hasDerivSol {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} (hu_cont : ContinuousOn u (Icc 0 T))
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsSIRICaratheodorySol p T u x₀ x ↔ IsSIRIHasDerivSol p T u x₀ x := by
  have hcomp_cont : ∀ {y : ℝ → EuclideanSpace ℝ (Fin 3)}, ContinuousOn y (Icc 0 T) →
      ContinuousOn (fun s ↦ siriField p (u s) (y s)) (Icc 0 T) := fun hy ↦
    (continuous_siriField_uncurry p).comp_continuousOn (hu_cont.prodMk hy)
  constructor
  · rintro ⟨hx_cont, hx0, hx_eq⟩
    refine ⟨hx0, fun t ht ↦ ?_⟩
    have hf := hcomp_cont hx_cont
    have hii : IntervalIntegrable (fun s ↦ siriField p (u s) (x s)) volume 0 t :=
      (hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht)).intervalIntegrable
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T) hii
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)).const_add x₀
    exact hd.congr_of_mem hx_eq ht
  · rintro ⟨hx0, hderiv⟩
    have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
    refine ⟨hx_cont, hx0, fun t ht ↦ ?_⟩
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hf := hcomp_cont hx_cont
    have hii : IntervalIntegrable (fun s ↦ siriField p (u s) (x s)) volume 0 t :=
      (hf.mono (by rwa [uIcc_of_le ht.1])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hx_cont.mono hsub)
      (fun s hs ↦ (hderiv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      hii
    rw [hftc, hx0, add_sub_cancel]

/-! ### Total-Mass Conservation and Integrating-Factor Identities (`\eqref{eq:x=}`) -/

private lemma coord_eq_of_sol {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    L (x t) = L x₀ + ∫ s in (0 : ℝ)..t, L (siriField p (u s) (x s)) := by
  have hii := intervalIntegrable_siriField_along hu hsol.1 (left_mem_Icc.mpr hT) ht
  rw [hsol.2.2 t ht, L.map_add, ← L.intervalIntegral_comp_comm hii]

/-- **Total-mass conservation along Carathéodory solutions** (`main.tex:292`):
`x_S(t) + x_I(t) + x_R(t) = x_S(0) + x_I(0) + x_R(0)` for all `t ∈ [0, T]`. -/
theorem siriSol_sum_eq {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    xS (x t) + xI (x t) + xR (x t) = xS x₀ + xI x₀ + xR x₀ := by
  let sumCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := xSCLM + xICLM + xRCLM
  have hsum_apply : ∀ z, sumCLM z = xS z + xI z + xR z := fun _ ↦ rfl
  have h := coord_eq_of_sol hT hu hsol sumCLM ht
  simp only [hsum_apply, siriField_sum_eq_zero, intervalIntegral.integral_zero, add_zero] at h
  exact h

/-- Fundamental linear integrating-factor identity for scalar Carathéodory integral equations
`y(t) = y₀ + ∫₀ᵗ (-a(s) y(s) + b(s)) ds` on `[0, T]`. -/
private lemma linear_caratheodory_integrating_factor {T y₀ : ℝ} (hT : 0 ≤ T)
    {y a b : ℝ → ℝ}
    (ha : IntegrableOn a (Icc 0 T)) (hb : IntegrableOn b (Icc 0 T))
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, (-a s * y s + b s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = Real.exp (-∫ τ in (0 : ℝ)..t, a τ) *
      (y₀ + ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * b τ) := by
  have ha_ii : IntervalIntegrable a volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ha
  have hrhs_int : IntegrableOn (fun s ↦ -a s * y s + b s) (Icc 0 T) :=
    (ha.neg.mul_continuousOn hy_cont isCompact_Icc).add hb
  have hrhs_ii : IntervalIntegrable (fun s ↦ -a s * y s + b s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hrhs_int
  have h0_mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hA_ac : AbsolutelyContinuousOnInterval (fun τ ↦ ∫ s in (0 : ℝ)..τ, a s) 0 T :=
    ha_ii.absolutelyContinuousOnInterval_intervalIntegral' h0_mem
  have hY_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ y₀ + ∫ s in (0 : ℝ)..τ, (-a s * y s + b s)) 0 T := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ y₀) 0 T :=
      (LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc.add (hrhs_ii.absolutelyContinuousOnInterval_intervalIntegral' h0_mem)
  have hE_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, a s)) 0 T :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt hA_ac (φ := Real.exp)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hE_deriv : ∀ᵐ τ, τ ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, a s))
        (Real.exp (∫ s in (0 : ℝ)..τ, a s) * a τ) τ := by
    filter_upwards [ha_ii.ae_hasDerivAt_integral] with τ hAd hmem
    exact (hAd (hsub_uIcc (uIoc_subset_uIcc hmem)) 0 h0_mem).exp
  have hY_deriv : ∀ᵐ τ, τ ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r, (-a s * y s + b s))
        (-a τ * y τ + b τ) τ := by
    filter_upwards [hrhs_ii.ae_hasDerivAt_integral] with τ hYd hmem
    exact (hYd (hsub_uIcc (uIoc_subset_uIcc hmem)) 0 h0_mem).const_add y₀
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hE_ac.mono hsub_uIcc) (hY_ac.mono hsub_uIcc) hE_deriv hY_deriv
  simp only [intervalIntegral.integral_same, Real.exp_zero, add_zero, one_mul] at hibp
  rw [← hy_eq t ht] at hibp
  have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hE_cont : ContinuousOn (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, a s)) (Icc 0 t) :=
    (hE_ac.mono hsub_uIcc).continuousOn.mono (by rw [uIcc_of_le ht.1])
  have hi1 : IntervalIntegrable
      (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, a s) * (-a τ * y τ + b τ)) volume 0 t :=
    (hrhs_ii.mono_set hsub_uIcc).continuousOn_mul (by rwa [uIcc_of_le ht.1])
  have hi2 : IntervalIntegrable
      (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, a s) * a τ *
        (y₀ + ∫ s in (0 : ℝ)..τ, (-a s * y s + b s))) volume 0 t := by
    have ha_t : IntervalIntegrable a volume 0 t := ha_ii.mono_set hsub_uIcc
    have hY_cont : ContinuousOn
        (fun τ ↦ y₀ + ∫ s in (0 : ℝ)..τ, (-a s * y s + b s)) (Icc 0 t) :=
      (hY_ac.mono hsub_uIcc).continuousOn.mono (by rw [uIcc_of_le ht.1])
    have hprod_cont : ContinuousOn
        (fun τ ↦ Real.exp (∫ s in (0 : ℝ)..τ, a s) *
          (y₀ + ∫ s in (0 : ℝ)..τ, (-a s * y s + b s))) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact hE_cont.mul hY_cont
    have h1 := ha_t.continuousOn_mul hprod_cont
    exact h1.congr fun τ _ ↦ by ring
  have hsum_int :
      (∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * (-a τ * y τ + b τ)) +
      (∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * a τ *
        (y₀ + ∫ s in (0 : ℝ)..τ, (-a s * y s + b s))) =
      ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * b τ := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    have hτ_icc : τ ∈ Icc 0 T := hsub_icc (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.1] at hτ))
    rw [← hy_eq τ hτ_icc]
    ring
  have hprod : Real.exp (∫ τ in (0 : ℝ)..t, a τ) * y t =
      y₀ + ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * b τ := by
    linarith
  calc
    y t = Real.exp (-∫ τ in (0 : ℝ)..t, a τ) *
        (Real.exp (∫ τ in (0 : ℝ)..t, a τ) * y t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-∫ τ in (0 : ℝ)..t, a τ) *
        (y₀ + ∫ τ in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..τ, a s) * b τ) := by
      rw [hprod]

/-- **Susceptible integrating-factor identity (`\eqref{eq:x=}`, `main.tex:286`)**:
`x_S(t) = exp(-∫₀ᵗ (β x_I(τ) u_P(τ) + u_V(τ)) dτ) x_S(0)` for all `t ∈ [0, T]`. -/
theorem siriSol_xS_eq {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    xS (x t) =
      Real.exp (-∫ τ in (0 : ℝ)..t, (p.beta * xI (x τ) * (u τ).1 + (u τ).2)) * xS x₀ := by
  have hu1_int : IntegrableOn (fun τ ↦ (u τ).1) (Icc 0 T) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hu.integrableOn
  have hu2_int : IntegrableOn (fun τ ↦ (u τ).2) (Icc 0 T) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hu.integrableOn
  have hxI_cont : ContinuousOn (fun τ ↦ xI (x τ)) (Icc 0 T) :=
    xICLM.continuous.comp_continuousOn hsol.1
  have hxS_cont : ContinuousOn (fun τ ↦ xS (x τ)) (Icc 0 T) :=
    xSCLM.continuous.comp_continuousOn hsol.1
  have ha_int : IntegrableOn (fun τ ↦ p.beta * xI (x τ) * (u τ).1 + (u τ).2) (Icc 0 T) := by
    have h1 : IntegrableOn (fun τ ↦ (u τ).1 * (p.beta * xI (x τ))) (Icc 0 T) :=
      hu1_int.mul_continuousOn (continuousOn_const.mul hxI_cont) isCompact_Icc
    exact (h1.congr_fun (fun τ _ ↦ by ring) measurableSet_Icc).add hu2_int
  have hlin := linear_caratheodory_integrating_factor (y₀ := xS x₀) hT ha_int
    integrableOn_zero hxS_cont (fun s hs ↦ by
      have hc := coord_eq_of_sol hT hu hsol xSCLM hs
      simp only [xSCLM_apply, xS_siriField] at hc
      refine hc.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring) ht
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using hlin

/-- **Infected integrating-factor identity (`\eqref{eq:x=}`, `main.tex:287`)**:
`x_I(t) = exp(∫₀ᵗ ((β x_S(τ) + β̂ x_R(τ)) u_P(τ) - γ) dτ) x_I(0)` for all `t ∈ [0, T]`. -/
theorem siriSol_xI_eq {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    xI (x t) =
      Real.exp (∫ τ in (0 : ℝ)..t, ((p.beta * xS (x τ) + p.betaHat * xR (x τ)) * (u τ).1 -
        p.gamma)) * xI x₀ := by
  have hu1_int : IntegrableOn (fun τ ↦ (u τ).1) (Icc 0 T) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hu.integrableOn
  have hxS_cont : ContinuousOn (fun τ ↦ xS (x τ)) (Icc 0 T) :=
    xSCLM.continuous.comp_continuousOn hsol.1
  have hxI_cont : ContinuousOn (fun τ ↦ xI (x τ)) (Icc 0 T) :=
    xICLM.continuous.comp_continuousOn hsol.1
  have hxR_cont : ContinuousOn (fun τ ↦ xR (x τ)) (Icc 0 T) :=
    xRCLM.continuous.comp_continuousOn hsol.1
  let q : ℝ → ℝ := fun τ ↦ (p.beta * xS (x τ) + p.betaHat * xR (x τ)) * (u τ).1 - p.gamma
  have hq_int : IntegrableOn q (Icc 0 T) := by
    have hc : ContinuousOn (fun τ ↦ p.beta * xS (x τ) + p.betaHat * xR (x τ)) (Icc 0 T) :=
      (continuousOn_const.mul hxS_cont).add (continuousOn_const.mul hxR_cont)
    have h1 : IntegrableOn (fun τ ↦ (u τ).1 * (p.beta * xS (x τ) + p.betaHat * xR (x τ)))
        (Icc 0 T) := hu1_int.mul_continuousOn hc isCompact_Icc
    exact (h1.congr_fun (fun τ _ ↦ by ring) measurableSet_Icc).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hlin := linear_caratheodory_integrating_factor (y₀ := xI x₀) hT hq_int.neg
    integrableOn_zero hxI_cont (fun s hs ↦ by
      have hc := coord_eq_of_sol hT hu hsol xICLM hs
      simp only [xICLM_apply, xI_siriField] at hc
      refine hc.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp [q]; ring) ht
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg, neg_neg, mul_zero,
    intervalIntegral.integral_zero, add_zero] using hlin

/-- **Recovered variation-of-constants identity (`\eqref{eq:x=}`, `main.tex:288-290`)**. -/
theorem siriSol_xR_eq {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    xR (x t) =
      Real.exp (-∫ τ in (0 : ℝ)..t, p.betaHat * xI (x τ) * (u τ).1) *
        (xR x₀ + ∫ τ in (0 : ℝ)..t,
          Real.exp (∫ s in (0 : ℝ)..τ, p.betaHat * xI (x s) * (u s).1) *
            (xS (x τ) * (u τ).2 + p.gamma * xI (x τ))) := by
  have hu1_int : IntegrableOn (fun τ ↦ (u τ).1) (Icc 0 T) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hu.integrableOn
  have hu2_int : IntegrableOn (fun τ ↦ (u τ).2) (Icc 0 T) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hu.integrableOn
  have hxS_cont : ContinuousOn (fun τ ↦ xS (x τ)) (Icc 0 T) :=
    xSCLM.continuous.comp_continuousOn hsol.1
  have hxI_cont : ContinuousOn (fun τ ↦ xI (x τ)) (Icc 0 T) :=
    xICLM.continuous.comp_continuousOn hsol.1
  have hxR_cont : ContinuousOn (fun τ ↦ xR (x τ)) (Icc 0 T) :=
    xRCLM.continuous.comp_continuousOn hsol.1
  have ha_int : IntegrableOn (fun τ ↦ p.betaHat * xI (x τ) * (u τ).1) (Icc 0 T) := by
    have h1 : IntegrableOn (fun τ ↦ (u τ).1 * (p.betaHat * xI (x τ))) (Icc 0 T) :=
      hu1_int.mul_continuousOn (continuousOn_const.mul hxI_cont) isCompact_Icc
    exact h1.congr_fun (fun τ _ ↦ by ring) measurableSet_Icc
  have hb_int : IntegrableOn (fun τ ↦ xS (x τ) * (u τ).2 + p.gamma * xI (x τ)) (Icc 0 T) := by
    have h1 : IntegrableOn (fun τ ↦ (u τ).2 * xS (x τ)) (Icc 0 T) :=
      hu2_int.mul_continuousOn hxS_cont isCompact_Icc
    exact (h1.congr_fun (fun τ _ ↦ mul_comm _ _) measurableSet_Icc).add
      ((continuousOn_const.mul hxI_cont).integrableOn_Icc)
  exact linear_caratheodory_integrating_factor (y₀ := xR x₀) hT ha_int hb_int hxR_cont
    (fun s hs ↦ by
      have hc := coord_eq_of_sol hT hu hsol xRCLM hs
      simp only [xRCLM_apply, xR_siriField] at hc
      refine hc.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring) ht

/-! ### Positivity and Positive Invariance of `siriSimplex` and `siriEndemicSimplex` -/

/-- Strict positivity of `x_S(t)` is preserved for all `t ∈ [0, T]` (`main.tex:545`). -/
theorem siriSol_xS_pos_of_pos {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hxS0 : 0 < xS x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < xS (x t) := by
  rw [siriSol_xS_eq hT hu hsol ht]
  exact mul_pos (Real.exp_pos _) hxS0

/-- Nonnegativity of `x_S(t)` is preserved for all `t ∈ [0, T]` (`main.tex:292`). -/
theorem siriSol_xS_nonneg_of_nonneg {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hxS0 : 0 ≤ xS x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ xS (x t) := by
  rw [siriSol_xS_eq hT hu hsol ht]
  exact mul_nonneg (Real.exp_pos _).le hxS0

/-- Strict positivity of `x_I(t)` is preserved for all `t ∈ [0, T]` (`main.tex:556`). -/
theorem siriSol_xI_pos_of_pos {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hxI0 : 0 < xI x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < xI (x t) := by
  rw [siriSol_xI_eq hT hu hsol ht]
  exact mul_pos (Real.exp_pos _) hxI0

/-- Nonnegativity of `x_I(t)` is preserved for all `t ∈ [0, T]` (`main.tex:292`). -/
theorem siriSol_xI_nonneg_of_nonneg {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hxI0 : 0 ≤ xI x₀) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ xI (x t) := by
  rw [siriSol_xI_eq hT hu hsol ht]
  exact mul_nonneg (Real.exp_pos _).le hxI0

/-- Nonnegativity of `x_R(t)` is preserved whenever `x_S(0), x_I(0), x_R(0) ≥ 0`
(`main.tex:292`). -/
theorem siriSol_xR_nonneg_of_nonneg {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hxS0 : 0 ≤ xS x₀) (hxI0 : 0 ≤ xI x₀) (hxR0 : 0 ≤ xR x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ xR (x t) := by
  rw [siriSol_xR_eq hT hu hsol ht]
  refine mul_nonneg (Real.exp_pos _).le (add_nonneg hxR0 ?_)
  have hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ (u τ).2 :=
    hu.ae_bounds.mono fun _ h ↦ h.2.2.1
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_of_le ht.1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_mem (α := ℝ) measurableSet_Ioc] with τ hu2 hτ
  have hτT : τ ∈ Icc 0 T := hsub hτ
  have hS_nn := siriSol_xS_nonneg_of_nonneg hT hu hsol hxS0 hτT
  have hI_nn := siriSol_xI_nonneg_of_nonneg hT hu hsol hxI0 hτT
  exact mul_nonneg (Real.exp_pos _).le
    (add_nonneg (mul_nonneg hS_nn hu2) (mul_nonneg p.gamma_pos.le hI_nn))

/-- **Lemma 2.1 (`\label{lem:invariant-set}`, `main.tex:232-300`) — positive invariance of `Δ²`**:
every Carathéodory solution starting in `siriSimplex` remains in `siriSimplex` on `[0, T]`. -/
theorem siriSol_mem_siriSimplex {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hx₀ : x₀ ∈ siriSimplex) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ siriSimplex := by
  obtain ⟨hS0, hI0, hR0, hsum0⟩ := mem_siriSimplex_iff.mp hx₀
  refine mem_siriSimplex_iff.mpr
    ⟨siriSol_xS_nonneg_of_nonneg hT hu hsol hS0 ht,
     siriSol_xI_nonneg_of_nonneg hT hu hsol hI0 ht,
     siriSol_xR_nonneg_of_nonneg hT hu hsol hS0 hI0 hR0 ht, ?_⟩
  rw [siriSol_sum_eq hT hu hsol ht, hsum0]

/-- **Positive invariance of the endemic simplex `siriEndemicSimplex`** (`x_S > 0, x_I > 0`). -/
theorem siriSol_mem_siriEndemicSimplex {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u) (hsol : IsSIRICaratheodorySol p T u x₀ x)
    (hx₀ : x₀ ∈ siriEndemicSimplex) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ siriEndemicSimplex := by
  obtain ⟨hS0, hI0, hR0, hsum0⟩ := mem_siriEndemicSimplex_iff.mp hx₀
  refine mem_siriEndemicSimplex_iff.mpr
    ⟨siriSol_xS_pos_of_pos hT hu hsol hS0 ht,
     siriSol_xI_pos_of_pos hT hu hsol hI0 ht,
     siriSol_xR_nonneg_of_nonneg hT hu hsol hS0.le hI0.le hR0 ht, ?_⟩
  rw [siriSol_sum_eq hT hu hsol ht, hsum0]

/-! ### Source Erratum Counterexample: `[0, 1]³` Without the Simplex Constraint -/

/-- The coordinate unit cube `[0, 1]³` literally written in `main.tex:234` without the simplex
normalization `x_S + x_I + x_R = 1`. -/
def siriUnitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | xS x ∈ Icc 0 1 ∧ xI x ∈ Icc 0 1 ∧ xR x ∈ Icc 0 1}

/-- Concrete epidemiological parameter tuple (`β = 1`, `β̂ = 1`, `γ = 1/4`) witnessing that
`siriUnitCube` is not forward invariant under the controlled SIRI dynamics. -/
noncomputable def unitCubeCounterexampleParams : SIRIParams where
  beta := 1
  betaHat := 1
  gamma := 1 / 4
  uPMin := 1 / 2
  uVMax := 1 / 2
  cP := 1
  cV := 1
  cI := 1
  beta_pos := zero_lt_one
  betaHat_pos := zero_lt_one
  gamma_pos := by norm_num
  uPMin_pos := by norm_num
  uPMin_lt_one := by norm_num
  uVMax_pos := by norm_num
  uVMax_lt_one := by norm_num
  cP_pos := zero_lt_one
  cV_pos := zero_lt_one
  cI_pos := zero_lt_one

/-- **Source erratum counterexample (`main.tex:234`)**: without the simplex conservation condition
`x_S + x_I + x_R = 1`, the unit cube `[0, 1]³` is NOT forward invariant. Starting at
`x₀ = (1, 1, 0) ∈ [0, 1]³` with `u = (1, 0) ∈ siriControlSet p`, `ẋ_I(0) = 3/4 > 0`, so every
solution exits `[0, 1]³` immediately (`x_I(t) > 1` for arbitrarily small `t > 0`). -/
theorem not_forwardInvariant_unitCube {T : ℝ} (hT : 0 < T)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsSIRIHasDerivSol unitCubeCounterexampleParams T
      (fun _ ↦ (1, 0)) (mkState 1 1 0) x) :
    mkState 1 1 0 ∈ siriUnitCube ∧
      (1, 0) ∈ siriControlSet unitCubeCounterexampleParams ∧
      ∃ t ∈ Ioo 0 T, x t ∉ siriUnitCube := by
  refine ⟨by simp only [siriUnitCube, xS_mkState, xI_mkState, xR_mkState, mem_ofPred_eq,
      left_mem_Icc, right_mem_Icc, zero_le_one, and_self],
    mem_siriControlSet_iff.mpr ⟨by norm_num [unitCubeCounterexampleParams], le_rfl,
      le_rfl, by norm_num [unitCubeCounterexampleParams]⟩, ?_⟩
  have hd0 : HasDerivWithinAt x
      (siriField unitCubeCounterexampleParams (1, 0) (mkState 1 1 0)) (Icc 0 T) 0 := by
    simpa only [hsol.1] using hsol.2 0 (left_mem_Icc.mpr hT.le)
  have hdI0 : HasDerivWithinAt (fun t ↦ xI (x t)) (3 / 4 : ℝ) (Icc 0 T) 0 := by
    have hcomp : HasDerivWithinAt (fun t ↦ xI (x t))
        (xICLM (siriField unitCubeCounterexampleParams (1, 0) (mkState 1 1 0))) (Icc 0 T) 0 :=
      xICLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd0
    convert hcomp using 1
    rw [xICLM_apply, xI_siriField, xS_mkState, xI_mkState, xR_mkState]
    dsimp [unitCubeCounterexampleParams]
    norm_num
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdI0
  have hnhds : 𝓝[(Icc 0 T) \ {0}] (0 : ℝ) = 𝓝[>] 0 := by
    have hdiff : (Icc 0 T) \ {0} = Ioc 0 T := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1.ne'⟩
    rw [hdiff]
    exact le_antisymm (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Ioc_mem_nhdsGT hT)))
  rw [hnhds] at hslope
  obtain ⟨s, hs_pos_slope, hs_ioo⟩ :=
    ((hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4))).and
      (Ioo_mem_nhdsGT hT)).exists
  rw [slope_def_field, hsol.1, xI_mkState, sub_zero] at hs_pos_slope
  have hs_num : 0 < xI (x s) - 1 := (div_pos_iff_of_pos_right hs_ioo.1).mp hs_pos_slope
  exact ⟨s, hs_ioo, fun hmem ↦ by linarith [hmem.2.1.2]⟩

/-! ### Uniqueness of Carathéodory Solutions on `[0, T]` -/

/-- **Uniqueness of Carathéodory solutions on `[0, T]`** (`main.tex:280`): any two Carathéodory
solutions for the same admissible control `u` and initial condition `x₀` coincide on `[0, T]`. -/
theorem siriSol_unique {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {x y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsAdmissibleSIRIControl p T u)
    (hx : IsSIRICaratheodorySol p T u x₀ x) (hy : IsSIRICaratheodorySol p T u x₀ y) :
    EqOn x y (Icc 0 T) := by
  have hcomp_img : IsCompact ((x '' Icc 0 T) ∪ (y '' Icc 0 T)) :=
    (isCompact_Icc.image_of_continuousOn hx.1).union (isCompact_Icc.image_of_continuousOn hy.1)
  obtain ⟨R, hR⟩ := hcomp_img.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨_, _, L, _, hL⟩ := exists_siriField_lipschitz_bound p R
  let d : ℝ → ℝ := fun s ↦ ‖x s - y s‖
  have hd_cont : ContinuousOn d (Icc 0 T) := (hx.1.sub hy.1).norm
  have hd_ii : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ (L : ℝ) * d s) volume 0 t :=
    fun t ht ↦ ((continuousOn_const.mul hd_cont).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hd_le : ∀ t ∈ Icc 0 T, d t ≤ ∫ s in (0 : ℝ)..t, (L : ℝ) * d s := by
    intro t ht
    have hdiff : x t - y t =
        ∫ s in (0 : ℝ)..t, (siriField p (u s) (x s) - siriField p (u s) (y s)) := by
      have hi1 := intervalIntegrable_siriField_along hu hx.1 (left_mem_Icc.mpr hT) ht
      have hi2 := intervalIntegrable_siriField_along hu hy.1 (left_mem_Icc.mpr hT) ht
      rw [hx.2.2 t ht, hy.2.2 t ht, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
    dsimp [d]
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hi_norm : IntervalIntegrable
        (fun s ↦ ‖siriField p (u s) (x s) - siriField p (u s) (y s)‖) volume 0 t :=
      (intervalIntegrable_siriField_along hu hx.1 (left_mem_Icc.mpr hT) ht |>.sub
        (intervalIntegrable_siriField_along hu hy.1 (left_mem_Icc.mpr hT) ht)).norm
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi_norm)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hd_ii t ht)) ?_
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu.2,
      ae_restrict_mem (α := ℝ) measurableSet_Ioc] with s hus hs
    have hsT : s ∈ Icc 0 T := hsub hs
    simpa [dist_eq_norm] using (hL (u s) hus).dist_le_mul (x s)
      (hR (Or.inl ⟨s, hsT, rfl⟩)) (y s) (hR (Or.inr ⟨s, hsT, rfl⟩))
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (L : ℝ) * d s
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    have h0_mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    exact ((hd_ii T (right_mem_Icc.mpr hT)).absolutelyContinuousOnInterval_intervalIntegral'
      h0_mem).continuousOn.mono (by rw [uIcc_of_le hT])
  have hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I ((L : ℝ) * d t) t := by
    intro t ht
    have hcont_ld : ContinuousOn (fun s ↦ (L : ℝ) * d s) (Icc 0 T) :=
      continuousOn_const.mul hd_cont
    have hcont_at : ContinuousAt (fun s ↦ (L : ℝ) * d s) t :=
      hcont_ld.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right (hd_ii t (Ioo_subset_Icc_self ht))
      ⟨Ioo 0 T, Ioo_mem_nhds ht.1 ht.2,
        (hcont_ld.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      hcont_at
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * I t
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hI_cont
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (((hasDerivAt_id' t).const_mul (-(L : ℝ))).exp.mul
        (hI_deriv t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hdφ : HasDerivAt φ
          (Real.exp (-(L : ℝ) * t) * (-(L : ℝ)) * I t +
            Real.exp (-(L : ℝ) * t) * ((L : ℝ) * d t)) t :=
        (((hasDerivAt_id' t).const_mul (-(L : ℝ))).exp.mul (hI_deriv t ht)).congr_deriv
          (by simp [mul_comm])
      rw [hdφ.deriv]
      have hsub_le : (L : ℝ) * d t - (L : ℝ) * I t ≤ 0 := by
        nlinarith [L.coe_nonneg, hd_le t (Ioo_subset_Icc_self ht)]
      have hfact : Real.exp (-(L : ℝ) * t) * (-(L : ℝ)) * I t +
          Real.exp (-(L : ℝ) * t) * ((L : ℝ) * d t) =
          Real.exp (-(L : ℝ) * t) * ((L : ℝ) * d t - (L : ℝ) * I t) := by ring
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub_le
  intro t ht
  have hφ_le : φ t ≤ φ 0 := hφ_anti (left_mem_Icc.mpr hT) ht ht.1
  have hφ0 : φ 0 = 0 := by simp [φ, I]
  rw [hφ0] at hφ_le
  have hIt_le : I t ≤ 0 := nonpos_of_mul_nonpos_right hφ_le (Real.exp_pos _)
  have hdt_le : d t ≤ 0 := (hd_le t ht).trans hIt_le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hdt_le)

/-! ### Global Existence on `[0, T]` for Continuous and Measurable Admissible Controls -/

private lemma siriSimplex_norm_bound :
    ∃ R ≥ (0 : ℝ), ∀ x ∈ siriSimplex, ‖x‖ ≤ R := by
  let R : ℝ := ‖mkState 1 0 0‖ + ‖mkState 0 1 0‖ + ‖mkState 0 0 1‖
  refine ⟨R, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hS, hI, hR, hsum⟩ := mem_siriSimplex_iff.mp hx
  have hS1 : |xS x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hI1 : |xI x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hR1 : |xR x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  conv_lhs => rw [eq_basis_decomp x]
  have hn : ‖xS x • mkState 1 0 0 + xI x • mkState 0 1 0 + xR x • mkState 0 0 1‖ ≤
      |xS x| * ‖mkState 1 0 0‖ + |xI x| * ‖mkState 0 1 0‖ + |xR x| * ‖mkState 0 0 1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp [R]
  nlinarith [norm_nonneg (mkState 1 0 0), norm_nonneg (mkState 0 1 0), norm_nonneg (mkState 0 0 1)]

private lemma exists_siriSol_fixed_step_of_continuous (p : SIRIParams) :
    ∃ δ > (0 : ℝ), ∀ {u : ℝ → ℝ × ℝ}, Continuous u → (∀ t, u t ∈ siriControlSet p) →
      ∀ (t₀ : ℝ) {y : EuclideanSpace ℝ (Fin 3)}, y ∈ siriSimplex →
        ∃ α : ℝ → EuclideanSpace ℝ (Fin 3), α t₀ = y ∧ α (t₀ + δ) ∈ siriSimplex ∧
          ∀ t ∈ Icc t₀ (t₀ + δ),
            HasDerivWithinAt α (siriField p (u t) (α t)) (Icc t₀ (t₀ + δ)) t := by
  obtain ⟨R, hR, hR_simplex⟩ := siriSimplex_norm_bound
  obtain ⟨M, hM, K, hM_le, hK⟩ := exists_siriField_lipschitz_bound p (R + 1)
  let δ : ℝ := 1 / (M + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {u} hu_cont hu_mem t₀ {y} hy ↦ ?_⟩
  have hsub : closedBall y (1 : ℝ≥0) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hz
    have hy_norm : ‖y‖ ≤ R := hR_simplex y hy
    calc ‖z‖ = ‖(z - y) + y‖ := by simp
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ (1 : ℝ≥0) + R := add_le_add hz hy_norm
      _ = R + 1 := by norm_num; ring
  have hpl : IsPicardLindelof (fun t z ↦ siriField p (u t) z)
      (tmin := t₀) (tmax := t₀ + δ) ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ y 1 0
      (Real.toNNReal M) K := by
    refine
      { lipschitzOnWith := fun t _ ↦ (hK (u t) (hu_mem t)).mono hsub
        continuousOn := fun z _ ↦
          ((continuous_siriField_uncurry p).comp
            (hu_cont.prodMk continuous_const)).continuousOn
        norm_le := fun t _ z hz ↦ by
          rw [Real.coe_toNNReal _ hM]
          exact hM_le (u t) (hu_mem t) z (hsub hz)
        mul_max_le := by
          rw [Real.coe_toNNReal _ hM, sub_self, add_sub_cancel_left,
            max_eq_left hδ.le, NNReal.coe_one, NNReal.coe_zero, sub_zero]
          dsimp [δ]
          rw [mul_one_div, div_le_one (by positivity)]
          linarith }
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let β : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ α (t₀ + s)
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 δ) (Icc t₀ (t₀ + δ)) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hβ_deriv : IsSIRIHasDerivSol p δ (fun s ↦ u (t₀ + s)) y β := by
    refine ⟨by simp [β, hα0], fun s hs ↦ ?_⟩
    have hd := (hα_deriv (t₀ + s) (hmaps hs)).scomp s
      ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt hmaps
    simpa only [β, one_smul, Function.comp_def] using hd
  have hβ_car := (isSIRICaratheodorySol_iff_hasDerivSol hδ.le
    (hu_cont.comp (continuous_const.add continuous_id)).continuousOn).mpr hβ_deriv
  have hu_shift : IsAdmissibleSIRIControl p δ (fun s ↦ u (t₀ + s)) :=
    IsAdmissibleSIRIControl.of_continuousOn
      (hu_cont.comp (continuous_const.add continuous_id)).continuousOn
      (fun s _ ↦ hu_mem (t₀ + s))
  have hβ_end : α (t₀ + δ) ∈ siriSimplex := by
    simpa only [β] using siriSol_mem_siriSimplex hδ.le hu_shift hβ_car hy (right_mem_Icc.mpr hδ.le)
  exact ⟨α, hα0, hβ_end, hα_deriv⟩

/-- **Global existence for continuous admissible controls (`main.tex:280, 294`)**:
for any `0 ≤ T`, any `x₀ ∈ siriSimplex`, and any continuous control `u` valued in `siriControlSet p`
on `[0, T]`, there exists a Carathéodory solution `x` on `[0, T]`. -/
theorem exists_siriSol_of_continuousOn {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ siriControlSet p)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ siriSimplex) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), IsSIRICaratheodorySol p T u x₀ x := by
  let proj : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hproj_cont : Continuous proj := continuous_const.max (continuous_id.min continuous_const)
  have hproj_mem : ∀ t : ℝ, proj t ∈ Icc 0 T := fun t ↦
    ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩
  have hproj_id : ∀ t ∈ Icc 0 T, proj t = t := fun t ht ↦ by
    dsimp [proj]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let uExt : ℝ → ℝ × ℝ := fun t ↦ u (proj t)
  have huExt_cont : Continuous uExt := hu_cont.comp_continuous hproj_cont hproj_mem
  have huExt_mem : ∀ t : ℝ, uExt t ∈ siriControlSet p := fun t ↦ hu_mem _ (hproj_mem t)
  obtain ⟨δ, hδ, hstep⟩ := exists_siriSol_fixed_step_of_continuous p
  have hnat : ∀ n : ℕ, ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      x 0 = x₀ ∧ x ((n : ℝ) * δ) ∈ siriSimplex ∧
      ∀ t ∈ Icc 0 ((n : ℝ) * δ),
        HasDerivWithinAt x (siriField p (uExt t) (x t)) (Icc 0 ((n : ℝ) * δ)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, by simpa using hx₀, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      rw [← hasDerivWithinAt_sdiff_singleton, sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
    | succ n ih =>
      obtain ⟨x₁, hx₁0, hx₁_end, hx₁_deriv⟩ := ih
      let t₀ : ℝ := (n : ℝ) * δ
      have ht₀ : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg n) hδ.le
      have ht₁ : ((n + 1 : ℕ) : ℝ) * δ = t₀ + δ := by push_cast; ring
      rw [ht₁]
      obtain ⟨x₂, hx₂0, hx₂_end, hx₂_deriv⟩ := hstep huExt_cont huExt_mem t₀ hx₁_end
      let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ if t ≤ t₀ then x₁ t else x₂ t
      have hcongr1 : EqOn x x₁ (Icc 0 t₀) := by
        intro t ht
        dsimp [x]
        split_ifs with hnot
        · rfl
        · exact absurd ht.2 hnot
      have hcongr2 : EqOn x x₂ (Icc t₀ (t₀ + δ)) := by
        intro t ht
        dsimp [x]
        split_ifs with hle
        · have heq : t = t₀ := le_antisymm hle ht.1
          subst heq; exact hx₂0.symm
        · rfl
      have hunion : Icc 0 t₀ ∪ Icc t₀ (t₀ + δ) = Icc 0 (t₀ + δ) :=
        Icc_union_Icc_eq_Icc ht₀ (by linarith)
      refine ⟨x, by rw [hcongr1 (left_mem_Icc.mpr ht₀), hx₁0],
        by rw [hcongr2 (right_mem_Icc.mpr (by linarith))]; exact hx₂_end, fun t ht ↦ ?_⟩
      rcases le_or_gt t t₀ with hle | hgt
      · have ht1 : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
        have hd1 : HasDerivWithinAt x (siriField p (uExt t) (x t)) (Icc 0 t₀) t := by
          rw [hcongr1 ht1]
          exact (hx₁_deriv t ht1).congr hcongr1 (hcongr1 ht1)
        rcases lt_or_eq_of_le hle with hlt | heq
        · refine hd1.mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (inter_mem_nhdsWithin (Icc 0 (t₀ + δ)) (Iio_mem_nhds hlt))
            fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
        · subst heq
          have ht2 : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
          have hd2 : HasDerivWithinAt x (siriField p (uExt t₀) (x t₀)) (Icc t₀ (t₀ + δ)) t₀ := by
            rw [hcongr2 ht2]
            exact (hx₂_deriv t₀ ht2).congr hcongr2 (hcongr2 ht2)
          rw [← hunion]
          exact hd1.union hd2
      · have ht2 : t ∈ Icc t₀ (t₀ + δ) := ⟨hgt.le, ht.2⟩
        have hd2 : HasDerivWithinAt x (siriField p (uExt t) (x t)) (Icc t₀ (t₀ + δ)) t := by
          rw [hcongr2 ht2]
          exact (hx₂_deriv t ht2).congr hcongr2 (hcongr2 ht2)
        refine hd2.mono_of_mem_nhdsWithin ?_
        exact mem_of_superset (inter_mem_nhdsWithin (Icc 0 (t₀ + δ)) (Ioi_mem_nhds hgt))
          fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hT_le : T ≤ (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn |>.le
  obtain ⟨x, hx0, _, hx_deriv⟩ := hnat n
  refine ⟨x, (isSIRICaratheodorySol_iff_hasDerivSol hT hu_cont).mpr ⟨hx0, fun t ht ↦ ?_⟩⟩
  have hsub : Icc 0 T ⊆ Icc 0 ((n : ℝ) * δ) := Icc_subset_Icc_right hT_le
  have hd := (hx_deriv t (hsub ht)).mono hsub
  have hu_eq : uExt t = u t := by dsimp [uExt]; rw [hproj_id t ht]
  rwa [hu_eq] at hd

private lemma steklov_approx_siriControl {p : SIRIParams} {T : ℝ}
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u) :
    ∃ (uMeas : ℝ → ℝ × ℝ) (uSeq : ℕ → ℝ → ℝ × ℝ),
      Measurable uMeas ∧
      (∀ t, uMeas t ∈ siriControlSet p) ∧
      (u =ᵐ[volume.restrict (Icc 0 T)] uMeas) ∧
      (∀ n, Continuous (uSeq n)) ∧
      (∀ n t, uSeq n t ∈ siriControlSet p) ∧
      (∀ᵐ t, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (uMeas t))) := by
  let u₀ : ℝ → ℝ × ℝ := hu.1.mk u
  let defaultCtrl : ℝ × ℝ := (p.uPMin, 0)
  have hdef_mem : defaultCtrl ∈ siriControlSet p :=
    mem_siriControlSet_iff.mpr ⟨le_rfl, p.uPMin_lt_one.le, le_rfl, p.uVMax_pos.le⟩
  classical
  let uMeas : ℝ → ℝ × ℝ := fun t ↦
    if t ∈ Icc 0 T ∧ u₀ t ∈ siriControlSet p then u₀ t else defaultCtrl
  have huMeas_meas : Measurable uMeas := by
    have hset : MeasurableSet {t : ℝ | t ∈ Icc 0 T ∧ u₀ t ∈ siriControlSet p} :=
      measurableSet_Icc.inter
        ((siriControlSet_isCompact p).isClosed.measurableSet.preimage
          hu.1.stronglyMeasurable_mk.measurable)
    exact Measurable.ite hset hu.1.stronglyMeasurable_mk.measurable measurable_const
  have huMeas_mem : ∀ t, uMeas t ∈ siriControlSet p := by
    intro t
    dsimp [uMeas]
    split_ifs with h
    · exact h.2
    · exact hdef_mem
  have hu_ae : u =ᵐ[volume.restrict (Icc 0 T)] uMeas := by
    filter_upwards [hu.1.ae_eq_mk, hu.2, ae_restrict_mem (α := ℝ) measurableSet_Icc] with t h1 h2 ht
    have h2' : u₀ t ∈ siriControlSet p := by dsimp [u₀]; rwa [← h1]
    dsimp [uMeas]
    split_ifs with h
    · exact h1
    · exact absurd ⟨ht, h2'⟩ h
  have huMeas_bdd : ∀ t, ‖uMeas t‖ ≤ 1 := by
    intro t
    obtain ⟨_, h2, h3, h4⟩ := mem_siriControlSet_iff.mp (huMeas_mem t)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨by linarith [p.uPMin_pos], h2⟩)
      (abs_le.mpr ⟨by linarith, h4.trans p.uVMax_lt_one.le⟩)
  have huMeas_loc : LocallyIntegrable uMeas volume := by
    intro t
    refine ⟨closedBall t 1, closedBall_mem_nhds t zero_lt_one,
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).mono'
        huMeas_meas.aestronglyMeasurable (Filter.Eventually.of_forall huMeas_bdd)⟩
  have huMeas_ii : ∀ a b : ℝ, IntervalIntegrable uMeas volume a b := fun a b ↦
    intervalIntegrable_const.mono_fun' huMeas_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall huMeas_bdd)
  let hStep (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : ∀ n : ℕ, 0 < hStep n := fun n ↦ by dsimp [hStep]; positivity
  let uSeq (n : ℕ) (t : ℝ) : ℝ × ℝ := ((n : ℝ) + 1) • ∫ s in t..(t + hStep n), uMeas s
  have huSeq_cont : ∀ n, Continuous (uSeq n) := by
    intro n
    have hprim : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, uMeas s) :=
      intervalIntegral.continuous_primitive huMeas_ii 0
    change Continuous (fun t ↦ ((n : ℝ) + 1) • ∫ s in t..(t + hStep n), uMeas s)
    simp_rw [fun t ↦ (intervalIntegral.integral_interval_sub_left
      (huMeas_ii 0 (t + hStep n)) (huMeas_ii 0 t)).symm]
    exact Continuous.const_smul
      ((hprim.comp (continuous_id.add continuous_const)).sub hprim) ((n : ℝ) + 1)
  have huSeq_mem : ∀ n t, uSeq n t ∈ siriControlSet p := by
    intro n t
    have h1_ii : IntervalIntegrable (fun s ↦ (uMeas s).1) volume t (t + hStep n) :=
      intervalIntegrable_const.mono_fun'
        (continuous_fst.comp_aestronglyMeasurable huMeas_meas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s ↦ (le_max_left _ _).trans (huMeas_bdd s))
    have h2_ii : IntervalIntegrable (fun s ↦ (uMeas s).2) volume t (t + hStep n) :=
      intervalIntegrable_const.mono_fun'
        (continuous_snd.comp_aestronglyMeasurable huMeas_meas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s ↦ (le_max_right _ _).trans (huMeas_bdd s))
    have h1_eq : (uSeq n t).1 = ((n : ℝ) + 1) * ∫ s in t..(t + hStep n), (uMeas s).1 := by
      have hcomm := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
        (huMeas_ii t (t + hStep n))
      simpa [uSeq, smul_eq_mul] using congrArg (((n : ℝ) + 1) * ·) hcomm.symm
    have h2_eq : (uSeq n t).2 = ((n : ℝ) + 1) * ∫ s in t..(t + hStep n), (uMeas s).2 := by
      have hcomm := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
        (huMeas_ii t (t + hStep n))
      simpa [uSeq, smul_eq_mul] using congrArg (((n : ℝ) + 1) * ·) hcomm.symm
    have hle : t ≤ t + hStep n := by linarith [hh_pos n]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hmul_h : ((n : ℝ) + 1) * (t + hStep n - t) = 1 := by
      have hsub_t : t + hStep n - t = ((n : ℝ) + 1)⁻¹ := by dsimp [hStep]; ring
      rw [hsub_t]
      exact mul_inv_cancel₀ hne
    have hlo1 : p.uPMin ≤ (uSeq n t).1 := by
      rw [h1_eq]
      have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const h1_ii
        (fun s _ ↦ (mem_siriControlSet_iff.mp (huMeas_mem s)).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc p.uPMin = ((n : ℝ) + 1) * ((t + hStep n - t) * p.uPMin) := by
            rw [← mul_assoc, hmul_h, one_mul]
        _ ≤ ((n : ℝ) + 1) * ∫ s in t..(t + hStep n), (uMeas s).1 :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    have hhi1 : (uSeq n t).1 ≤ 1 := by
      rw [h1_eq]
      have hmono := intervalIntegral.integral_mono_on hle h1_ii intervalIntegrable_const
        (fun s _ ↦ (mem_siriControlSet_iff.mp (huMeas_mem s)).2.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc ((n : ℝ) + 1) * ∫ s in t..(t + hStep n), (uMeas s).1
        _ ≤ ((n : ℝ) + 1) * ((t + hStep n - t) * 1) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 1 := by rw [mul_one]; exact hmul_h
    have hlo2 : 0 ≤ (uSeq n t).2 := by
      rw [h2_eq]
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hle fun s _ ↦ ?_)
      exact (mem_siriControlSet_iff.mp (huMeas_mem s)).2.2.1
    have hhi2 : (uSeq n t).2 ≤ p.uVMax := by
      rw [h2_eq]
      have hmono := intervalIntegral.integral_mono_on hle h2_ii intervalIntegrable_const
        (fun s _ ↦ (mem_siriControlSet_iff.mp (huMeas_mem s)).2.2.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc ((n : ℝ) + 1) * ∫ s in t..(t + hStep n), (uMeas s).2
        _ ≤ ((n : ℝ) + 1) * ((t + hStep n - t) * p.uVMax) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = p.uVMax := by rw [← mul_assoc, hmul_h, one_mul]
    exact mem_siriControlSet_iff.mpr ⟨hlo1, hhi1, hlo2, hhi2⟩
  have huSeq_ae : ∀ᵐ t, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (uMeas t)) := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral huMeas_loc] with t ht
    have hslope := hasDerivAt_iff_tendsto_slope.mp (ht t)
    have hinv : Tendsto hStep atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ ↦ t + hStep n) atTop (𝓝[{t}ᶜ] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
        (Filter.Eventually.of_forall fun n ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left]
          exact (hh_pos n).ne')
    refine (hslope.comp hseq).congr fun n ↦ ?_
    dsimp [uSeq, hStep]
    rw [slope_def_module, add_sub_cancel_left, inv_inv, intervalIntegral.integral_same, sub_zero]
  exact ⟨uMeas, uSeq, huMeas_meas, huMeas_mem, hu_ae, huSeq_cont, huSeq_mem, huSeq_ae⟩

/-- **Lemma 2.1 (`\label{lem:invariant-set}`, `main.tex:232-300`) — global existence and uniqueness
of Carathéodory solutions on `[0, T]`**:
for every `T ≥ 0`, every initial state `x₀ ∈ siriSimplex`, and every Lebesgue-measurable admissible
control `u` (`IsAdmissibleSIRIControl p T u`), there exists a unique Carathéodory solution `x` on
`[0, T]`, and it satisfies `x t ∈ siriSimplex` for all `t ∈ [0, T]`. -/
theorem existsUnique_siriSol_Icc {p : SIRIParams} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ × ℝ} (hu : IsAdmissibleSIRIControl p T u)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ siriSimplex) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSIRICaratheodorySol p T u x₀ x ∧
      (∀ t ∈ Icc 0 T, x t ∈ siriSimplex) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsSIRICaratheodorySol p T u x₀ y → EqOn y x (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x₀
    have hx_sol : IsSIRICaratheodorySol p 0 u x₀ x :=
      ⟨continuousOn_const, rfl, fun t ht ↦ by
        simp only [Icc_self, mem_singleton_iff] at ht
        subst ht
        simp [x]⟩
    exact ⟨x, hx_sol, fun t ht ↦ by
      simp only [Icc_self, mem_singleton_iff] at ht
      subst ht; exact hx₀,
      fun y hy ↦ siriSol_unique le_rfl hu hy hx_sol⟩
  obtain ⟨uMeas, uSeq, huMeas_meas, huMeas_mem, hu_ae, huSeq_cont, huSeq_mem, huSeq_ae⟩ :=
    steklov_approx_siriControl hu
  choose xSeq hxSeq using fun n : ℕ ↦
    exists_siriSol_of_continuousOn hT_pos.le (huSeq_cont n).continuousOn
      (fun t _ ↦ huSeq_mem n t) hx₀
  have huSeq_adm : ∀ n, IsAdmissibleSIRIControl p T (uSeq n) := fun n ↦
    IsAdmissibleSIRIControl.of_continuousOn (huSeq_cont n).continuousOn (fun t _ ↦ huSeq_mem n t)
  have hxSeq_simplex : ∀ n, ∀ t ∈ Icc 0 T, xSeq n t ∈ siriSimplex := fun n t ht ↦
    siriSol_mem_siriSimplex hT_pos.le (huSeq_adm n) (hxSeq n) hx₀ ht
  obtain ⟨R_simp, hR_simp_nn, hR_simp⟩ := siriSimplex_norm_bound
  have hxSeq_bdd : ∃ R, ∀ n, ∀ t ∈ Icc 0 T, ‖xSeq n t‖ ≤ R :=
    ⟨R_simp, fun n t ht ↦ hR_simp (xSeq n t) (hxSeq_simplex n t ht)⟩
  let toVec : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ![w.1, w.2]
        map_add' := fun a b ↦ by ext k; fin_cases k <;> simp
        map_smul' := fun c a ↦ by ext k; fin_cases k <;> simp }
  let U_vec : Set (Fin 2 → ℝ) := toVec '' siriControlSet p
  have hU_comp : IsCompact U_vec := (siriControlSet_isCompact p).image toVec.continuous
  have hU_conv : Convex ℝ U_vec := (siriControlSet_convex p).linear_image toVec.toLinearMap
  let F₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := siriField p (0, 0)
  let F_ctrl : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ![fun z ↦ siriField p (1, 0) z - siriField p (0, 0) z,
      fun z ↦ siriField p (0, 1) z - siriField p (0, 0) z]
  have hF₀_cont : Continuous F₀ :=
    (continuous_siriField_uncurry p).comp (continuous_const.prodMk continuous_id)
  have hF_cont : ∀ k : Fin 2, Continuous (F_ctrl k) := by
    intro k
    fin_cases k
    · exact ((continuous_siriField_uncurry p).comp (continuous_const.prodMk continuous_id)).sub
        hF₀_cont
    · exact ((continuous_siriField_uncurry p).comp (continuous_const.prodMk continuous_id)).sub
        hF₀_cont
  let uVecSeq : ℕ → ℝ → (Fin 2 → ℝ) := fun n s ↦ toVec (uSeq n s)
  have hy_ca_eq : ∀ n, ∀ t ∈ Icc 0 T, xSeq n t = xSeq n 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (xSeq n s) + ∑ k : Fin 2, uVecSeq n s k • F_ctrl k (xSeq n s)) := by
    intro n t ht
    rw [(hxSeq n).2.1]
    refine ((hxSeq n).2.2 t ht).trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp [F₀, F_ctrl, uVecSeq, toVec]
    exact (siriField_controlAffine_eq p (uSeq n s) (xSeq n s)).trans (add_assoc _ _ _)
  obtain ⟨φ, x_lim, _, hφ_mono, _, _, _, hx_unif, _⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT_pos hU_comp hU_conv
      hF₀_cont hF_cont
      (fun n ↦ (toVec.continuous.comp (huSeq_cont n)).aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ mem_image_of_mem _ (huSeq_mem n t))
      hxSeq_bdd hy_ca_eq
  have hx_lim_cont : ContinuousOn x_lim (Icc 0 T) :=
    hx_unif.continuousOn (Filter.Eventually.of_forall fun r ↦ (hxSeq (φ r)).1).frequently
  have hx_lim_0 : x_lim 0 = x₀ := by
    have h0 := hx_unif.tendsto_at (left_mem_Icc.mpr hT_pos.le)
    simp only [(hxSeq _).2.1] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  obtain ⟨M_f, hM_f_nn, _, hM_f, _⟩ := exists_siriField_lipschitz_bound p R_simp
  have hx_lim_eq : ∀ t ∈ Icc 0 T,
      x_lim t = x₀ + ∫ s in (0 : ℝ)..t, siriField p (u s) (x_lim s) := by
    intro t ht
    have hsub_ioc : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have htend_rhs : Tendsto
        (fun r ↦ x₀ + ∫ s in (0 : ℝ)..t, siriField p (uSeq (φ r) s) (xSeq (φ r) s)) atTop
        (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, siriField p (uMeas s) (x_lim s))) := by
      refine tendsto_const_nhds.add ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_f)
        (Filter.Eventually.of_forall fun r ↦
          ((continuous_siriField_uncurry p).comp_continuousOn
            ((huSeq_cont (φ r)).continuousOn.prodMk (hxSeq (φ r)).1)).aestronglyMeasurable
            measurableSet_Icc |>.mono_measure (Measure.restrict_mono (by
              rw [uIoc_of_le ht.1]; exact hsub_ioc) le_rfl))
        (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := hsub_ioc (by rwa [uIoc_of_le ht.1] at hs)
          exact hM_f (uSeq (φ r) s) (huSeq_mem (φ r) s) (xSeq (φ r) s)
            (mem_closedBall_zero_iff.mpr
              (hR_simp (xSeq (φ r) s) (hxSeq_simplex (φ r) s hsT))))
        intervalIntegrable_const ?_
      filter_upwards [huSeq_ae] with s hs_u hs_ioc
      have hsT : s ∈ Icc 0 T := hsub_ioc (by rwa [uIoc_of_le ht.1] at hs_ioc)
      have hs_x : Tendsto (fun r ↦ xSeq (φ r) s) atTop (𝓝 (x_lim s)) :=
        hx_unif.tendsto_at hsT
      exact ((continuous_siriField_uncurry p).tendsto (uMeas s, x_lim s)).comp
        ((hs_u.comp hφ_mono.tendsto_atTop).prodMk_nhds hs_x)
    have hlim_meas : x_lim t = x₀ + ∫ s in (0 : ℝ)..t, siriField p (uMeas s) (x_lim s) :=
      tendsto_nhds_unique (hx_unif.tendsto_at ht)
        (htend_rhs.congr fun r ↦ ((hxSeq (φ r)).2.2 t ht).symm)
    rw [hlim_meas]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae_u : ∀ᵐ s ∂volume, s ∈ Icc 0 T → u s = uMeas s :=
      (ae_restrict_iff' measurableSet_Icc).mp hu_ae
    filter_upwards [hae_u] with s hs_eq hs_ioc
    have hsT : s ∈ Icc 0 T := hsub_ioc (by rwa [uIoc_of_le ht.1] at hs_ioc)
    rw [hs_eq hsT]
  have hx_sol : IsSIRICaratheodorySol p T u x₀ x_lim := ⟨hx_lim_cont, hx_lim_0, hx_lim_eq⟩
  exact ⟨x_lim, hx_sol,
    fun t ht ↦ siriSol_mem_siriSimplex hT_pos.le hu hx_sol hx₀ ht,
    fun y hy ↦ siriSol_unique hT_pos.le hu hy hx_sol⟩

end

end Papers.arxiv_2504_08191
