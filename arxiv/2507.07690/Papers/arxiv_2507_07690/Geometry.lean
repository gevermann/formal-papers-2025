module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# AdS$_5$--Schwarzschild Spacetime Geometry, Polyakov Action, and Virasoro Constraints

Formalization of Section 2 of *Trapped string states in AdS$_5$ black hole geometry: A path toward
Hawking radiation* (`arXiv:2507.07690v1`) under standard Lean axioms (`ads5MetricFn`,
`ads5LorentzianMetric`, `ads5TimeOrientation`, `exists_ads5Schwarzschild_lorentzian_witness`,
`worldsheetGaugeMatrix`, `polyakovAction`, `stringEmbedding`, `polyakovAction_stringEmbedding`,
`virasoroDiag_stringEmbedding`, `virasoroCross_stringEmbedding`).
-/

public section

noncomputable section

open Bundle Filter Matrix MeasureTheory Set TopologicalSpace
open TauCeti.Manifold (ContMDiffNondegenerateMetric IsLorentzianMetric IsTimelikeVector
  TimeOrientation contMDiffAt_restrictOpenTangentSpaceBilinear
  eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq isLorentzianMetric_iff
  restrictOpenTangentSpaceBilinear restrictOpenTangentSpaceBilinear_apply tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2507_07690

/-! ### 1. AdS₅ Metric Function, Coordinate Matrix, and Exterior Domain -/

/-- The AdS$_5$--Schwarzschild lapse function $f(r) = 1 - \mu / r^2 + \lambda r^2$. -/
def ads5MetricFn (μ lam r : ℝ) : ℝ := 1 - μ / r ^ 2 + lam * r ^ 2
theorem ads5MetricFn_def (μ lam : ℝ) :
    ads5MetricFn μ lam = fun r ↦ 1 - μ / r ^ 2 + lam * r ^ 2 := by rfl
@[simp] theorem ads5MetricFn_apply (μ lam r : ℝ) :
    ads5MetricFn μ lam r = 1 - μ / r ^ 2 + lam * r ^ 2 := by rfl

/-- Away from `r = 0`, `ads5MetricFn μ lam` is `C^∞`. -/
theorem contDiffAt_ads5MetricFn {μ lam r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (ads5MetricFn μ lam) r := by
  rw [ads5MetricFn_def]
  exact (contDiffAt_const.sub (contDiffAt_const.div
    ((contDiffAt_id (𝕜 := ℝ) (x := r)).pow 2) (pow_ne_zero 2 hr))).add
    (contDiffAt_const.mul ((contDiffAt_id (𝕜 := ℝ) (x := r)).pow 2))

/-- On `(0, ∞)`, `ads5MetricFn μ lam` is `C^∞`. -/
theorem contDiffOn_ads5MetricFn_Ioi (μ lam : ℝ) : ContDiffOn ℝ ∞ (ads5MetricFn μ lam) (Ioi 0) :=
  fun _ hr ↦ (contDiffAt_ads5MetricFn (ne_of_gt hr)).contDiffWithinAt

/-- On `(0, ∞)`, `ads5MetricFn μ lam` is continuous. -/
theorem continuousOn_ads5MetricFn_Ioi (μ lam : ℝ) : ContinuousOn (ads5MetricFn μ lam) (Ioi 0) :=
  (contDiffOn_ads5MetricFn_Ioi μ lam).continuousOn

/-- Positivity of `ads5MetricFn μ lam r` for `0 < r`, `μ < r ^ 2`, and `0 ≤ lam`. -/
theorem ads5MetricFn_pos {μ lam r : ℝ} (hr : 0 < r) (hμ : μ < r ^ 2) (hlam : 0 ≤ lam) :
    0 < ads5MetricFn μ lam r := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [ads5MetricFn_apply]; linarith [(div_lt_one hr2).mpr hμ, mul_nonneg hlam hr2.le]

/-- Exterior to `r = √μ`, `ads5MetricFn μ lam r` is strictly positive whenever `0 ≤ lam`. -/
theorem ads5MetricFn_pos_of_gt_sqrt {μ lam r : ℝ} (hlam : 0 ≤ lam) (hr : Real.sqrt μ < r) :
    0 < ads5MetricFn μ lam r :=
  have hrpos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr
  ads5MetricFn_pos hrpos ((Real.sqrt_lt' hrpos).mp hr) hlam

/-- Diagonal coordinate matrix `g_{μν}` of the 5D AdS--Schwarzschild background in
coordinates `q = (t, r, θ, χ, φ)`. -/
def ads5MetricMatrix (f : ℝ → ℝ) (q : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![-f (q 1), (f (q 1))⁻¹, (q 1) ^ 2,
    (q 1) ^ 2 * (Real.sin (q 2)) ^ 2, (q 1) ^ 2 * (Real.cos (q 2)) ^ 2]
theorem ads5MetricMatrix_def (f : ℝ → ℝ) (q : Fin 5 → ℝ) :
    ads5MetricMatrix f q = Matrix.diagonal ![-f (q 1), (f (q 1))⁻¹, (q 1) ^ 2,
      (q 1) ^ 2 * (Real.sin (q 2)) ^ 2, (q 1) ^ 2 * (Real.cos (q 2)) ^ 2] := by rfl
@[simp] theorem ads5MetricMatrix_apply (f : ℝ → ℝ) (q : Fin 5 → ℝ) (μ ν : Fin 5) :
    ads5MetricMatrix f q μ ν = if μ = ν then ![-f (q 1), (f (q 1))⁻¹, (q 1) ^ 2,
      (q 1) ^ 2 * (Real.sin (q 2)) ^ 2, (q 1) ^ 2 * (Real.cos (q 2)) ^ 2] μ else 0 := by
  simp [ads5MetricMatrix, Matrix.diagonal_apply]

theorem ads5MetricMatrix_isSymm (f : ℝ → ℝ) (q : Fin 5 → ℝ) : (ads5MetricMatrix f q).IsSymm := by
  ext μ ν; simp only [Matrix.transpose_apply, ads5MetricMatrix_apply]; split_ifs <;> simp_all

/-- Coordinate domain where `0 < r`, `0 < f r`, `sin θ ≠ 0`, and `cos θ ≠ 0`. -/
def ads5ExteriorSet (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x | 0 < x 1 ∧ 0 < f (x 1) ∧ Real.sin (x 2) ≠ 0 ∧ Real.cos (x 2) ≠ 0}
theorem ads5ExteriorSet_def (f : ℝ → ℝ) : ads5ExteriorSet f =
    {x | 0 < x 1 ∧ 0 < f (x 1) ∧ Real.sin (x 2) ≠ 0 ∧ Real.cos (x 2) ≠ 0} := by rfl
@[simp] theorem mem_ads5ExteriorSet_iff (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    x ∈ ads5ExteriorSet f ↔
      0 < x 1 ∧ 0 < f (x 1) ∧ Real.sin (x 2) ≠ 0 ∧ Real.cos (x 2) ≠ 0 := by rfl

/-- `ads5ExteriorSet f` is open whenever `f` is continuous on `(0, ∞)`. -/
theorem isOpen_ads5ExteriorSet {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    IsOpen (ads5ExteriorSet f) := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  have hp (i : Fin 5) : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i) x := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
  have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ f (y 1)) x :=
    ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin 5) ↦ y 1)
      (hf.continuousAt (isOpen_Ioi.mem_nhds hx.1)) (hp 1)
  filter_upwards [(hp 1).preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.1),
    h2.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2.1),
    (Real.continuous_sin.continuousAt.comp (hp 2)).preimage_mem_nhds
      (isOpen_ne.mem_nhds hx.2.2.1),
    (Real.continuous_cos.continuousAt.comp (hp 2)).preimage_mem_nhds
      (isOpen_ne.mem_nhds hx.2.2.2)] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The open exterior chart domain of the 5D AdS--Schwarzschild spacetime. -/
def ads5ExteriorDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 5)) :=
  ⟨ads5ExteriorSet f, isOpen_ads5ExteriorSet hf⟩
theorem coe_ads5ExteriorDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    (ads5ExteriorDomain f hf : Set (EuclideanSpace ℝ (Fin 5))) = ads5ExteriorSet f := by rfl
@[simp] theorem mem_ads5ExteriorDomain_iff (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0))
    (x : EuclideanSpace ℝ (Fin 5)) : x ∈ ads5ExteriorDomain f hf ↔
      0 < x 1 ∧ 0 < f (x 1) ∧ Real.sin (x 2) ≠ 0 ∧ Real.cos (x 2) ≠ 0 := by rfl

/-! ### 2. Smooth Lorentzian Bundle Metric, Signature (4, 1), and Time Orientation -/

private def ads5BasisBilin (i : Fin 5) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i)

private def ads5AmbientBilin (f : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  (-f (q 1)) • ads5BasisBilin 0 + (f (q 1))⁻¹ • ads5BasisBilin 1 +
    ((q 1) ^ 2) • ads5BasisBilin 2 + ((q 1) ^ 2 * (Real.sin (q 2)) ^ 2) • ads5BasisBilin 3 +
    ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) • ads5BasisBilin 4

private theorem ads5AmbientBilin_eq (f : ℝ → ℝ) : ads5AmbientBilin f = fun q ↦
    (-f (q 1)) • ads5BasisBilin 0 + (f (q 1))⁻¹ • ads5BasisBilin 1 +
      ((q 1) ^ 2) • ads5BasisBilin 2 + ((q 1) ^ 2 * (Real.sin (q 2)) ^ 2) • ads5BasisBilin 3 +
      ((q 1) ^ 2 * (Real.cos (q 2)) ^ 2) • ads5BasisBilin 4 := rfl

private theorem ads5AmbientBilin_apply (f : ℝ → ℝ) (q v w : EuclideanSpace ℝ (Fin 5)) :
    ads5AmbientBilin f q v w =
      -f (q 1) * (v 0 * w 0) + (f (q 1))⁻¹ * (v 1 * w 1) + (q 1) ^ 2 * (v 2 * w 2) +
        (q 1) ^ 2 * (Real.sin (q 2)) ^ 2 * (v 3 * w 3) +
        (q 1) ^ 2 * (Real.cos (q 2)) ^ 2 * (v 4 * w 4) := by
  simp only [ads5AmbientBilin, ads5BasisBilin, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private def ads5AmbientTangentBilin (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace (𝓡 5) y →L[ℝ] TangentSpace (𝓡 5) y →L[ℝ] ℝ :=
  let e := (NormedSpace.fromTangentSpace y).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ads5AmbientBilin f y)

private theorem contDiffAt_smul_const_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ} {q : E} (hg : ContDiffAt ℝ ∞ g q)
    (c : F) : ContDiffAt ℝ ∞ (fun y ↦ g y • c) q := hg.smul_const c

private theorem contDiffAt_ads5AmbientBilin {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {q : EuclideanSpace ℝ (Fin 5)} (hq : q ∈ ads5ExteriorSet f) :
    ContDiffAt ℝ ∞ (ads5AmbientBilin f) q := by
  have hp (i : Fin 5) : ContDiffAt ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hfq := (hf.contDiffAt (isOpen_Ioi.mem_nhds hq.1)).comp q (hp 1)
  have hsin := Real.contDiff_sin.contDiffAt.comp q (hp 2)
  have hcos := Real.contDiff_cos.contDiffAt.comp q (hp 2)
  have hsc (i : Fin 5) {g : EuclideanSpace ℝ (Fin 5) → ℝ} (hg : ContDiffAt ℝ ∞ g q) :
      ContDiffAt ℝ ∞ (fun y ↦ g y • ads5BasisBilin i) q :=
    contDiffAt_smul_const_real hg (ads5BasisBilin i)
  rw [ads5AmbientBilin_eq]
  exact ((((hsc 0 hfq.neg).add (hsc 1 (hfq.inv hq.2.1.ne'))).add (hsc 2 ((hp 1).pow 2))).add
    (hsc 3 (((hp 1).pow 2).mul (hsin.pow 2)))).add (hsc 4 (((hp 1).pow 2).mul (hcos.pow 2)))

private theorem ads5AmbientBilin_symm (f : ℝ → ℝ) (q v w : EuclideanSpace ℝ (Fin 5)) :
    ads5AmbientBilin f q v w = ads5AmbientBilin f q w v := by
  simp only [ads5AmbientBilin_apply]; ring

private theorem ads5AmbientBilin_nondegenerate {f : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 5)}
    (hq : q ∈ ads5ExteriorSet f) : (ads5AmbientBilin f q).toBilinForm.Nondegenerate := by
  have hl : ∀ v, (∀ w, ads5AmbientBilin f q v w = 0) → v = 0 := fun v hv ↦ by
    ext i; have h := hv (EuclideanSpace.single i 1); have r2 := pow_ne_zero 2 hq.1.ne'
    have s {a b : ℝ} (ha : a ≠ 0) (e : a * b = 0) : b = 0 := (mul_eq_zero.mp e).resolve_left ha
    simp only [ads5AmbientBilin_apply, PiLp.single_apply] at h; fin_cases i
    · exact s (neg_ne_zero.mpr hq.2.1.ne') (by simpa using h)
    · exact s (inv_ne_zero hq.2.1.ne') (by simpa using h)
    · exact s r2 (by simpa using h)
    · exact s (mul_ne_zero r2 (pow_ne_zero 2 hq.2.2.1)) (by simpa using h)
    · exact s (mul_ne_zero r2 (pow_ne_zero 2 hq.2.2.2)) (by simpa using h)
  exact ⟨hl, fun v hv ↦ hl v fun w ↦ by rw [ads5AmbientBilin_symm]; exact hv w⟩

private def ads5MetricSection (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    Cₛ^∞⟮𝓡 5; EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ,
      fun x : ads5ExteriorDomain f hf.continuousOn ↦
        TangentSpace (𝓡 5) x →L[ℝ] TangentSpace (𝓡 5) x →L[ℝ] ℝ⟯ where
  toFun := restrictOpenTangentSpaceBilinear (ads5AmbientTangentBilin f)
    (ads5ExteriorDomain f hf.continuousOn)
  contMDiff_toFun := by
    intro x; refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_; rw [contMDiffAt_section_iff]
    refine (contMDiffAt_iff_contDiffAt.mpr
      (contDiffAt_ads5AmbientBilin hf x.2)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
    let E5 := EuclideanSpace ℝ (Fin 5)
    change ((trivializationAt (E5 →L[ℝ] E5 →L[ℝ] ℝ)
      (fun z ↦ TangentSpace (𝓡 5) z →L[ℝ] TangentSpace (𝓡 5) z →L[ℝ] ℝ) x.1)
      ⟨y, ads5AmbientTangentBilin f y⟩).2 v w = ads5AmbientBilin f y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    have hsymm (u : E5) : (trivializationAt E5 (TangentSpace (𝓡 5)) x.1).symm y u = u := by
      simpa only [trivializationAt_model_space_apply] using
        (trivializationAt E5 (TangentSpace (𝓡 5)) x.1).symm_apply_apply_mk (by simp)
          (u : TangentSpace (𝓡 5) y)
    rw [hsymm v, hsymm w]; rfl

private theorem ads5MetricSection_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) (v w : TangentSpace (𝓡 5) x) :
    ads5MetricSection f hf x v w = ads5AmbientBilin f x.1
      (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v))
      (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w)) := by
  change restrictOpenTangentSpaceBilinear (ads5AmbientTangentBilin f)
    (ads5ExteriorDomain f hf.continuousOn) x v w = _
  rw [restrictOpenTangentSpaceBilinear_apply]; rfl

private theorem ads5MetricSection_symm (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) (v w : TangentSpace (𝓡 5) x) :
    ads5MetricSection f hf x v w = ads5MetricSection f hf x w v := by
  rw [ads5MetricSection_apply, ads5MetricSection_apply]; exact ads5AmbientBilin_symm f x.1 _ _

/-- The smooth nondegenerate Lorentzian metric on `ads5ExteriorDomain f hf.continuousOn`. -/
def ads5LorentzianMetric (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContMDiffNondegenerateMetric (I := 𝓡 5) (M := ads5ExteriorDomain f hf.continuousOn) where
  toContMDiffSection := ads5MetricSection f hf
  symm x := ⟨fun v w ↦ ads5MetricSection_symm f hf x v w⟩
  nondegenerate x := by
    have hl : ∀ v, (∀ w, (ads5MetricSection f hf x).toBilinForm v w = 0) → v = 0 := fun v hv ↦ by
      apply (tangentSpaceOpenEquiv x).injective; rw [map_zero]
      apply (NormedSpace.fromTangentSpace x.1).injective; rw [map_zero]
      refine (ads5AmbientBilin_nondegenerate x.2).1 _ fun u ↦ ?_
      have hw := hv ((tangentSpaceOpenEquiv x).symm ((NormedSpace.fromTangentSpace x.1).symm u))
      rwa [ContinuousLinearMap.toBilinForm_apply, ads5MetricSection_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hw
    exact ⟨hl, fun v hv ↦ hl v fun w ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, ads5MetricSection_symm]; exact hv w⟩

/-- Pointwise coordinate formula for `ads5LorentzianMetric`. -/
@[simp] theorem ads5LorentzianMetric_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) (v w : TangentSpace (𝓡 5) x) :
    ads5LorentzianMetric f hf x v w =
      -f (x.1 1) * (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) 0 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) 0) +
        (f (x.1 1))⁻¹ * (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) 1 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) 1) +
        (x.1 1) ^ 2 * (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) 2 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) 2) +
        (x.1 1) ^ 2 * (Real.sin (x.1 2)) ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) 3 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) 3) +
        (x.1 1) ^ 2 * (Real.cos (x.1 2)) ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) 4 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) 4) := by
  change ads5MetricSection f hf x v w = _; rw [ads5MetricSection_apply, ads5AmbientBilin_apply]

/-- Bridge relating `ads5LorentzianMetric` to the coordinate matrix `ads5MetricMatrix`. -/
theorem ads5LorentzianMetric_apply_eq_matrix (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) (v w : TangentSpace (𝓡 5) x) :
    ads5LorentzianMetric f hf x v w = ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f x.1 μ ν *
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x v) μ *
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) ν := by
  rw [ads5LorentzianMetric_apply]
  simp only [Fin.sum_univ_five, ads5MetricMatrix_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add]
  ring

/-- `ads5LorentzianMetric` has Lorentzian signature `(4, 1)` everywhere on
`ads5ExteriorDomain`. -/
theorem isLorentzianMetric_ads5LorentzianMetric (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    IsLorentzianMetric 4 (ads5LorentzianMetric f hf) := by
  rw [isLorentzianMetric_iff]; intro x
  let g := ads5LorentzianMetric f hf
  let Q : QuadraticForm ℝ (TangentSpace (𝓡 5) x) := (g x).toBilinForm.toQuadraticMap
  let coord : TangentSpace (𝓡 5) x →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (NormedSpace.fromTangentSpace x.1).toContinuousLinearMap.comp
      (tangentSpaceOpenEquiv x).toContinuousLinearMap
  let e₀ : TangentSpace (𝓡 5) x := (tangentSpaceOpenEquiv x).symm
    ((NormedSpace.fromTangentSpace x.1).symm (EuclideanSpace.single 0 1))
  let φ : TangentSpace (𝓡 5) x →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ 0).comp coord.toLinearMap
  have hc (u) : NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x u) = coord u := rfl
  have hce : coord e₀ = EuclideanSpace.single 0 1 := by
    dsimp [coord, e₀]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hφ : φ e₀ = 1 := by change coord e₀ 0 = 1; simp [hce]
  have hne : e₀ ≠ 0 := fun h ↦ by rw [h, map_zero] at hφ; exact zero_ne_one hφ
  let A := Submodule.span ℝ {e₀}; let B := LinearMap.ker φ
  have hAB : IsCompl A B := isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun v hvA hvB ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvA
    have h0 : φ (c • e₀) = 0 := LinearMap.mem_ker.mp hvB
    rw [map_smul, smul_eq_mul, hφ, mul_one] at h0; simp [h0], by
    rw [codisjoint_iff_le_sup]; intro v _
    refine Submodule.mem_sup.mpr ⟨φ v • e₀, Submodule.smul_mem A _ (Submodule.subset_span rfl),
      v - φ v • e₀, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφ, mul_one, sub_self]⟩
  have hA : ((-Q).restrict A).PosDef := by
    rintro ⟨v, hv⟩ hv0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc0 : c ≠ 0 := by rintro rfl; exact hv0 (by simp)
    have hec (i : Fin 5) : coord (c • e₀) i = if i = 0 then c else 0 := by
      rw [map_smul, hce]; fin_cases i <;> simp
    change 0 < -(g x (c • e₀) (c • e₀)); rw [ads5LorentzianMetric_apply]
    simp only [hc, hec, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero, neg_mul]
    have hfpos : 0 < f (x.1 1) := x.2.2.1; nlinarith [mul_self_pos.mpr hc0]
  have hB : ∀ v ∈ B, 0 ≤ Q v := fun v hv ↦ by
    have hv0 : coord v 0 = 0 := LinearMap.mem_ker.mp hv
    change 0 ≤ g x v v; rw [ads5LorentzianMetric_apply]
    simp only [hc, hv0, mul_zero, zero_add]; simp only [← sq]
    have hfpos : 0 < f (x.1 1) := x.2.2.1; positivity
  have hneg : sigNeg Q = 1 :=
    (QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hA hB).trans
      (finrank_span_singleton hne)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q
    ((g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x)))
  rw [show Module.finrank ℝ (TangentSpace (𝓡 5) x) = 5 from finrank_euclideanSpace_fin, hneg]
    at hsum
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos Q = 4; omega)
    (by rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg)

private def ads5TimeField (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    Cₛ^∞⟮𝓡 5; EuclideanSpace ℝ (Fin 5),
      fun x : ads5ExteriorDomain f hf.continuousOn ↦ TangentSpace (𝓡 5) x⟯ where
  toFun y := (tangentSpaceOpenEquiv (I := 𝓡 5) y).symm
    ((NormedSpace.fromTangentSpace y.1).symm (EuclideanSpace.single 0 1))
  contMDiff_toFun := by
    intro x₀; rw [contMDiffAt_section_iff]
    let E5 := EuclideanSpace ℝ (Fin 5); let c : E5 := EuclideanSpace.single 0 1
    let tr := trivializationAt E5
      (TangentSpace (𝓡 5) : ads5ExteriorDomain f hf.continuousOn → _) x₀
    refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      continuousAt_subtype_val.eventually ((trivializationAt E5
        (TangentSpace (𝓡 5) : E5 → _) x₀.1).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E5 (TangentSpace (𝓡 5) : E5 → _) x₀.1)),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓡 5) x₀]
      with y hyU hyE hsymm
    have hsymm_c : tr.symmL ℝ y c = (tangentSpaceOpenEquiv (I := 𝓡 5) y).symm
        ((NormedSpace.fromTangentSpace y.1).symm c) := by
      apply (tangentSpaceOpenEquiv (I := 𝓡 5) y).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm c, Trivialization.symmL_apply _ hyE]
      have h := (trivializationAt E5 (TangentSpace (𝓡 5)) x₀.1).symm_apply_apply_mk
        (b := (y : E5)) (by simp) (c : TangentSpace (𝓡 5) (y : E5))
      rwa [trivializationAt_model_space_apply] at h
    have hclm := tr.continuousLinearMapAt_symmL (R := ℝ) hyU c; rw [hsymm_c] at hclm
    rwa [tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU] at hclm

private theorem ads5TimeField_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) :
    NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x (ads5TimeField f hf x)) =
      EuclideanSpace.single 0 1 := by
  change NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv x ((tangentSpaceOpenEquiv x).symm
    ((NormedSpace.fromTangentSpace x.1).symm (EuclideanSpace.single 0 1)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The canonical future time orientation `∂_t` on `ads5ExteriorDomain`. -/
def ads5TimeOrientation (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    TimeOrientation (ads5LorentzianMetric f hf) where
  timeField := ads5TimeField f hf
  timelike x := by rw [ads5LorentzianMetric_apply, ads5TimeField_apply]; simp [x.2.2.1]

@[simp] theorem ads5TimeOrientation_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : ads5ExteriorDomain f hf.continuousOn) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (ads5TimeOrientation f hf x) =
      EuclideanSpace.single 0 1 := by
  have h := ads5TimeField_apply f hf x; rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h

/-- Open exterior domain of the explicit AdS$_5$--Schwarzschild metric `ads5MetricFn μ lam`. -/
def ads5SchwarzschildDomain (μ lam : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 5)) :=
  ads5ExteriorDomain (ads5MetricFn μ lam) (continuousOn_ads5MetricFn_Ioi μ lam)

/-- Explicit Lorentzian metric on `ads5SchwarzschildDomain μ lam`. -/
def ads5SchwarzschildMetric (μ lam : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓡 5) (M := ads5SchwarzschildDomain μ lam) :=
  ads5LorentzianMetric (ads5MetricFn μ lam) (contDiffOn_ads5MetricFn_Ioi μ lam)

/-- The AdS$_5$--Schwarzschild metric has Lorentzian signature `(4, 1)`. -/
theorem isLorentzianMetric_ads5SchwarzschildMetric (μ lam : ℝ) :
    IsLorentzianMetric 4 (ads5SchwarzschildMetric μ lam) :=
  isLorentzianMetric_ads5LorentzianMetric (ads5MetricFn μ lam) (contDiffOn_ads5MetricFn_Ioi μ lam)

/-- The canonical time orientation `∂_t` on `ads5SchwarzschildDomain μ lam`. -/
def ads5SchwarzschildTimeOrientation (μ lam : ℝ) :
    TimeOrientation (ads5SchwarzschildMetric μ lam) :=
  ads5TimeOrientation (ads5MetricFn μ lam) (contDiffOn_ads5MetricFn_Ioi μ lam)

/-- Any point with `r > √μ` and `sin θ ≠ 0, cos θ ≠ 0` lies in `ads5SchwarzschildDomain μ lam`. -/
theorem mem_ads5SchwarzschildDomain {μ lam : ℝ} (hlam : 0 ≤ lam) {q : EuclideanSpace ℝ (Fin 5)}
    (hr : Real.sqrt μ < q 1) (hsin : Real.sin (q 2) ≠ 0) (hcos : Real.cos (q 2) ≠ 0) :
    q ∈ ads5SchwarzschildDomain μ lam :=
  ⟨lt_of_le_of_lt (Real.sqrt_nonneg μ) hr, ads5MetricFn_pos_of_gt_sqrt hlam hr, hsin, hcos⟩

/-- Concrete non-vacuity witness: for `0 < μ` and `0 ≤ lam`, `ads5SchwarzschildDomain μ lam` is
nonempty and carries a signature-`(4, 1)` Lorentzian metric with everywhere timelike `∂_t`. -/
theorem exists_ads5Schwarzschild_lorentzian_witness {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    Nonempty (ads5SchwarzschildDomain μ lam) ∧
      IsLorentzianMetric 4 (ads5SchwarzschildMetric μ lam) ∧
      ∀ x : ads5SchwarzschildDomain μ lam, IsTimelikeVector (ads5SchwarzschildMetric μ lam) x
        (ads5SchwarzschildTimeOrientation μ lam x) := by
  let q : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 2 * Real.sqrt μ, Real.pi / 4, 0, 0]
  exact ⟨⟨⟨q, mem_ads5SchwarzschildDomain hlam
    (by change Real.sqrt μ < 2 * Real.sqrt μ; linarith [Real.sqrt_pos.mpr hμ])
    (by change Real.sin (Real.pi / 4) ≠ 0; rw [Real.sin_pi_div_four]; positivity)
    (by change Real.cos (Real.pi / 4) ≠ 0; rw [Real.cos_pi_div_four]; positivity)⟩⟩,
    isLorentzianMetric_ads5SchwarzschildMetric μ lam,
    fun x ↦ (ads5SchwarzschildTimeOrientation μ lam).isTimelikeVector x⟩

/-! ### 3. Worldsheet Conformal Gauge and Polyakov Action -/

/-- String tension $T = (2 \pi \alpha')^{-1}$. -/
def stringTension (α' : ℝ) : ℝ := (2 * Real.pi * α')⁻¹
theorem stringTension_def (α' : ℝ) : stringTension α' = (2 * Real.pi * α')⁻¹ := by rfl
@[simp] theorem stringTension_apply (α' : ℝ) : stringTension α' = (2 * Real.pi * α')⁻¹ := by rfl

/-- Worldsheet conformal-gauge metric `h_{ab} = diag(-1, +1)`. -/
def worldsheetGaugeMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]

theorem worldsheetGaugeMatrix_det : worldsheetGaugeMatrix.det = -1 := by
  simp [worldsheetGaugeMatrix, Matrix.det_diagonal]

private theorem worldsheetGaugeMatrix_mul_self :
    worldsheetGaugeMatrix * worldsheetGaugeMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [worldsheetGaugeMatrix, Matrix.mul_apply]

theorem worldsheetGaugeMatrix_inv : worldsheetGaugeMatrix⁻¹ = worldsheetGaugeMatrix :=
  Matrix.inv_eq_right_inv worldsheetGaugeMatrix_mul_self

/-- Weyl invariance of `√(-h) h^{ab}` under positive conformal rescalings `h ↦ c • h` in 2D. -/
theorem worldsheetGaugeMatrix_weyl_invariant {c : ℝ} (hc : 0 < c) :
    Real.sqrt (-(c • worldsheetGaugeMatrix).det) • (c • worldsheetGaugeMatrix)⁻¹ =
      Real.sqrt (-worldsheetGaugeMatrix.det) • worldsheetGaugeMatrix⁻¹ := by
  have hinv : (c • worldsheetGaugeMatrix)⁻¹ = c⁻¹ • worldsheetGaugeMatrix :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul, worldsheetGaugeMatrix_mul_self])
  have hsqrt : Real.sqrt (-(c ^ 2 * (-1))) = c := by
    rw [show -(c ^ 2 * (-1)) = c ^ 2 by ring, Real.sqrt_sq hc.le]
  rw [show (c • worldsheetGaugeMatrix).det = c ^ 2 * worldsheetGaugeMatrix.det by
    simp [Fintype.card_fin], hinv, worldsheetGaugeMatrix_det, hsqrt, neg_neg, Real.sqrt_one,
    one_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, worldsheetGaugeMatrix_inv]

/-- Conformal-gauge Polyakov Lagrangian density
`-(4π α')⁻¹ ( -g_{μν} ∂_τ X^μ ∂_τ X^ν + g_{μν} ∂_σ X^μ ∂_σ X^ν )`. -/
def polyakovLagrangianDensity (α' : ℝ) (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) : ℝ :=
  -(1 / (4 * Real.pi * α')) *
    (-(∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_τ ν) +
      ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_σ μ * dX_σ ν)
theorem polyakovLagrangianDensity_def (α' : ℝ) (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) :
    polyakovLagrangianDensity α' f X dX_τ dX_σ = -(1 / (4 * Real.pi * α')) *
      (-(∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_τ ν) +
        ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_σ μ * dX_σ ν) := by rfl
@[simp] theorem polyakovLagrangianDensity_apply (α' : ℝ) (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) :
    polyakovLagrangianDensity α' f X dX_τ dX_σ = -(1 / (4 * Real.pi * α')) *
      (-(∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_τ ν) +
        ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_σ μ * dX_σ ν) := by rfl

/-- The Polyakov Lagrangian density as a worldsheet contraction with `worldsheetGaugeMatrix`. -/
theorem polyakovLagrangianDensity_eq_worldsheetGauge (α' : ℝ) (f : ℝ → ℝ)
    (X dX_τ dX_σ : Fin 5 → ℝ) : polyakovLagrangianDensity α' f X dX_τ dX_σ =
      -(1 / (4 * Real.pi * α')) * ∑ a : Fin 2, ∑ b : Fin 2,
        Real.sqrt (-worldsheetGaugeMatrix.det) * worldsheetGaugeMatrix⁻¹ a b *
          (∑ μ : Fin 5, ∑ ν : Fin 5,
            ads5MetricMatrix f X μ ν * ![dX_τ, dX_σ] a μ * ![dX_τ, dX_σ] b ν) := by
  rw [polyakovLagrangianDensity_apply, worldsheetGaugeMatrix_det, worldsheetGaugeMatrix_inv]
  simp [Fin.sum_univ_two, worldsheetGaugeMatrix, Matrix.diagonal_apply]

/-- Conformal-gauge Polyakov action on `[a, b] × [0, 2π]`. -/
def polyakovAction (α' : ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Fin 5 → ℝ) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, ∫ σ in (0 : ℝ)..(2 * Real.pi),
    polyakovLagrangianDensity α' f (X τ σ) (deriv (fun s ↦ X s σ) τ) (deriv (fun u ↦ X τ u) σ)
theorem polyakovAction_def (α' : ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Fin 5 → ℝ) (a b : ℝ) :
    polyakovAction α' f X a b = ∫ τ in a..b, ∫ σ in (0 : ℝ)..(2 * Real.pi),
      polyakovLagrangianDensity α' f (X τ σ) (deriv (fun s ↦ X s σ) τ)
        (deriv (fun u ↦ X τ u) σ) := by rfl
@[simp] theorem polyakovAction_apply (α' : ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Fin 5 → ℝ) (a b : ℝ) :
    polyakovAction α' f X a b = ∫ τ in a..b, ∫ σ in (0 : ℝ)..(2 * Real.pi),
      polyakovLagrangianDensity α' f (X τ σ) (deriv (fun s ↦ X s σ) τ)
        (deriv (fun u ↦ X τ u) σ) := by rfl

/-! ### 4. Closed String Embedding and Reduced String Lagrangian -/

/-- Closed string ansatz `X^μ(τ, σ) = (t(τ), r(τ), θ(τ), kσ, φ(τ))`. -/
def stringEmbedding (t r θ φ : ℝ → ℝ) (k τ σ : ℝ) : Fin 5 → ℝ := ![t τ, r τ, θ τ, k * σ, φ τ]
theorem stringEmbedding_def (t r θ φ : ℝ → ℝ) (k : ℝ) :
    stringEmbedding t r θ φ k = fun τ σ ↦ ![t τ, r τ, θ τ, k * σ, φ τ] := by rfl
@[simp] theorem stringEmbedding_apply (t r θ φ : ℝ → ℝ) (k τ σ : ℝ) :
    stringEmbedding t r θ φ k τ σ = ![t τ, r τ, θ τ, k * σ, φ τ] := by rfl

/-- Reduced 4D string configuration curve `q(τ) = (t(τ), r(τ), θ(τ), φ(τ))`. -/
def stringConfig (t r θ φ : ℝ → ℝ) (τ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![t τ, r τ, θ τ, φ τ]
theorem stringConfig_def (t r θ φ : ℝ → ℝ) :
    stringConfig t r θ φ = fun τ ↦ WithLp.toLp 2 ![t τ, r τ, θ τ, φ τ] := by rfl
@[simp] theorem stringConfig_apply (t r θ φ : ℝ → ℝ) (τ : ℝ) (i : Fin 4) :
    stringConfig t r θ φ τ i = ![t τ, r τ, θ τ, φ τ] i := by rfl

/-- Reduced 1D effective string Lagrangian `ℒ(q, v)` from the Polyakov action. -/
def stringLagrangian (α' k : ℝ) (f : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(1 / (4 * Real.pi * α')) * (f (q 1) * (v 0) ^ 2 - (v 1) ^ 2 / f (q 1) -
    (q 1) ^ 2 * ((v 2) ^ 2 + (v 3) ^ 2 * (Real.cos (q 2)) ^ 2) +
    k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2)
theorem stringLagrangian_def (α' k : ℝ) (f : ℝ → ℝ) : stringLagrangian α' k f = fun q v ↦
    -(1 / (4 * Real.pi * α')) * (f (q 1) * (v 0) ^ 2 - (v 1) ^ 2 / f (q 1) -
      (q 1) ^ 2 * ((v 2) ^ 2 + (v 3) ^ 2 * (Real.cos (q 2)) ^ 2) +
      k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2) := by rfl
@[simp] theorem stringLagrangian_apply (α' k : ℝ) (f : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 4)) :
    stringLagrangian α' k f q v = -(1 / (4 * Real.pi * α')) * (f (q 1) * (v 0) ^ 2 -
      (v 1) ^ 2 / f (q 1) - (q 1) ^ 2 * ((v 2) ^ 2 + (v 3) ^ 2 * (Real.cos (q 2)) ^ 2) +
      k ^ 2 * (q 1) ^ 2 * (Real.sin (q 2)) ^ 2) := by rfl

/-- Worldsheet `τ`-derivative of `stringEmbedding`. -/
theorem deriv_stringEmbedding_tau {t r θ φ : ℝ → ℝ} {k τ σ : ℝ} (ht : DifferentiableAt ℝ t τ)
    (hr : DifferentiableAt ℝ r τ) (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ) :
    deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ =
      ![deriv t τ, deriv r τ, deriv θ τ, 0, deriv φ τ] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> simp only [stringEmbedding_apply] <;>
    (first | exact ht.hasDerivAt | exact hr.hasDerivAt | exact hθ.hasDerivAt |
      exact hφ.hasDerivAt | simpa using hasDerivAt_const τ (k * σ))

/-- Worldsheet `σ`-derivative of `stringEmbedding`. -/
theorem deriv_stringEmbedding_sigma (t r θ φ : ℝ → ℝ) (k τ σ : ℝ) :
    deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ = ![0, 0, 0, k, 0] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> simp only [stringEmbedding_apply] <;>
    (first | exact hasDerivAt_const σ _ | simpa using (hasDerivAt_id σ).const_mul k)

/-- Velocity vector of the reduced configuration curve `stringConfig`. -/
theorem deriv_stringConfig {t r θ φ : ℝ → ℝ} {τ : ℝ} (ht : DifferentiableAt ℝ t τ)
    (hr : DifferentiableAt ℝ r τ) (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ) :
    deriv (stringConfig t r θ φ) τ =
      WithLp.toLp 2 ![deriv t τ, deriv r τ, deriv θ τ, deriv φ τ] := by
  have hpi : HasDerivAt (fun s ↦ ![t s, r s, θ s, φ s])
      ![deriv t τ, deriv r τ, deriv θ τ, deriv φ τ] τ := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i <;> (first | exact ht.hasDerivAt | exact hr.hasDerivAt | exact hθ.hasDerivAt |
      exact hφ.hasDerivAt)
  rw [show stringConfig t r θ φ = fun s ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![t s, r s, θ s, φ s] by ext s i; rfl]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt τ hpi).deriv

/-- Along `stringEmbedding`, the Polyakov Lagrangian density reduces independently of `σ` to
`stringLagrangian`. -/
theorem polyakovLagrangianDensity_stringEmbedding (α' k : ℝ) (f : ℝ → ℝ) {t r θ φ : ℝ → ℝ}
    {τ σ : ℝ} (ht : DifferentiableAt ℝ t τ) (hr : DifferentiableAt ℝ r τ)
    (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ) :
    polyakovLagrangianDensity α' f (stringEmbedding t r θ φ k τ σ)
      (deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ)
      (deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ) =
      stringLagrangian α' k f (stringConfig t r θ φ τ) (deriv (stringConfig t r θ φ) τ) := by
  rw [deriv_stringEmbedding_tau ht hr hθ hφ, deriv_stringEmbedding_sigma,
    deriv_stringConfig ht hr hθ hφ]
  simp only [polyakovLagrangianDensity_apply, stringEmbedding_apply, stringLagrangian_apply,
    stringConfig_apply, ads5MetricMatrix_apply, Fin.sum_univ_five, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, mul_zero,
    add_zero, zero_add]; ring

/-- Along `stringEmbedding`, the Polyakov action on `[a, b] × [0, 2π]` equals `2π` times
`TauCeti.lagrangianAction` of `stringLagrangian`. -/
theorem polyakovAction_stringEmbedding (α' k : ℝ) (f : ℝ → ℝ) {t r θ φ : ℝ → ℝ} {a b : ℝ}
    (ht : ∀ τ ∈ uIcc a b, DifferentiableAt ℝ t τ) (hr : ∀ τ ∈ uIcc a b, DifferentiableAt ℝ r τ)
    (hθ : ∀ τ ∈ uIcc a b, DifferentiableAt ℝ θ τ)
    (hφ : ∀ τ ∈ uIcc a b, DifferentiableAt ℝ φ τ) :
    polyakovAction α' f (stringEmbedding t r θ φ k) a b = (2 * Real.pi) * TauCeti.lagrangianAction
      (fun _ (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ↦
        stringLagrangian α' k f p.1 p.2) (stringConfig t r θ φ) a b := by
  rw [polyakovAction_apply, TauCeti.lagrangianAction_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  simp only [polyakovLagrangianDensity_stringEmbedding α' k f (ht τ hτ) (hr τ hτ) (hθ τ hτ)
    (hφ τ hτ), intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-! ### 5. Virasoro Constraints -/

/-- Diagonal Virasoro expression `g_{μν} (∂_τ X^μ ∂_τ X^ν + ∂_σ X^μ ∂_σ X^ν)`. -/
def virasoroDiag (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * (dX_τ μ * dX_τ ν + dX_σ μ * dX_σ ν)
theorem virasoroDiag_def (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) :
    virasoroDiag f X dX_τ dX_σ = ∑ μ : Fin 5, ∑ ν : Fin 5,
      ads5MetricMatrix f X μ ν * (dX_τ μ * dX_τ ν + dX_σ μ * dX_σ ν) := by rfl
@[simp] theorem virasoroDiag_apply (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) :
    virasoroDiag f X dX_τ dX_σ = ∑ μ : Fin 5, ∑ ν : Fin 5,
      ads5MetricMatrix f X μ ν * (dX_τ μ * dX_τ ν + dX_σ μ * dX_σ ν) := by rfl

/-- Cross Virasoro constraint expression `g_{μν} ∂_τ X^μ ∂_σ X^ν`. -/
def virasoroCross (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_σ ν
theorem virasoroCross_def (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) : virasoroCross f X dX_τ dX_σ =
    ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_σ ν := by rfl
@[simp] theorem virasoroCross_apply (f : ℝ → ℝ) (X dX_τ dX_σ : Fin 5 → ℝ) :
    virasoroCross f X dX_τ dX_σ =
      ∑ μ : Fin 5, ∑ ν : Fin 5, ads5MetricMatrix f X μ ν * dX_τ μ * dX_σ ν := by rfl

/-- Along `stringEmbedding`, `virasoroDiag` gives
`-f(r) ṫ² + ṙ²/f(r) + r²(θ̇² + φ̇² cos²θ) + k² r² sin²θ`. -/
theorem virasoroDiag_stringEmbedding (f : ℝ → ℝ) {t r θ φ : ℝ → ℝ} {k τ σ : ℝ}
    (ht : DifferentiableAt ℝ t τ) (hr : DifferentiableAt ℝ r τ)
    (hθ : DifferentiableAt ℝ θ τ) (hφ : DifferentiableAt ℝ φ τ) :
    virasoroDiag f (stringEmbedding t r θ φ k τ σ)
      (deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ)
      (deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ) = -f (r τ) * (deriv t τ) ^ 2 +
        (deriv r τ) ^ 2 / f (r τ) + (r τ) ^ 2 * ((deriv θ τ) ^ 2 +
          (deriv φ τ) ^ 2 * (Real.cos (θ τ)) ^ 2) + k ^ 2 * (r τ) ^ 2 * (Real.sin (θ τ)) ^ 2 := by
  rw [deriv_stringEmbedding_tau ht hr hθ hφ, deriv_stringEmbedding_sigma]
  simp only [virasoroDiag_apply, stringEmbedding_apply, ads5MetricMatrix_apply, Fin.sum_univ_five,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, mul_zero, add_zero, zero_add]; ring

/-- Along `stringEmbedding`, `virasoroCross` vanishes identically. -/
theorem virasoroCross_stringEmbedding (f : ℝ → ℝ) (t r θ φ : ℝ → ℝ) (k τ σ : ℝ) :
    virasoroCross f (stringEmbedding t r θ φ k τ σ)
      (deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ)
      (deriv (fun u ↦ stringEmbedding t r θ φ k τ u) σ) = 0 := by
  have h3 : deriv (fun s ↦ stringEmbedding t r θ φ k s σ) τ 3 = 0 := by
    by_cases hdiff : DifferentiableAt ℝ (fun s ↦ stringEmbedding t r θ φ k s σ) τ
    · exact ((hasDerivAt_pi.mp hdiff.hasDerivAt) 3).unique (hasDerivAt_const τ (k * σ))
    · rw [deriv_zero_of_not_differentiableAt hdiff]; rfl
  rw [deriv_stringEmbedding_sigma]
  simp only [virasoroCross_apply, ads5MetricMatrix_apply, Fin.sum_univ_five, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, zero_mul, add_zero, zero_add, h3]

end Papers.arxiv_2507_07690

end
