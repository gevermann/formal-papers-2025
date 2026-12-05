module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00672.BurgersProfile
public import Papers.arxiv_2511_00672.SpectralStructure
public import Papers.arxiv_2511_00672.DerivativeSuprema
public import Papers.arxiv_2511_00672.ShockFrameExpansion
public import Papers.arxiv_2511_00672.SimilarityCorrection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Similarity Solution Derivative Bridge and Shallow Water Equations Example

This module bridges the pre-shock spatial derivative suprema of `DerivativeSuprema` to
`similaritySolution`, and formalizes the one-dimensional nondimensional shallow water equations
example of Eshima, Deike, and Stone (`arXiv:2511.00672`, Sections 5–6).

## Main declarations

* **Section 5 `similaritySolution` derivative bridge**: `similaritySolution_comp_eq`,
  `hasDerivAt_similaritySolution_comp`, `deriv_similaritySolution_comp`,
  `iteratedDeriv_two_similaritySolution_comp`, `sSup_range_abs_deriv_similaritySolution_comp_mul`,
  `sSup_range_abs_deriv_similaritySolution_comp`,
  `sSup_range_abs_iteratedDeriv_two_similaritySolution_comp`,
  `sSup_range_abs_iteratedDeriv_two_similaritySolution_comp_rpow`,
  `sSup_range_abs_deriv_similaritySolution_comp_of_zero`,
  `sSup_range_abs_iteratedDeriv_two_similaritySolution_comp_of_zero`,
  `tendsto_sSup_abs_deriv_similaritySolution_comp`,
  `tendsto_sSup_abs_iteratedDeriv_two_similaritySolution_comp`,
  `strictMonoOn_sSup_abs_iteratedDeriv_two_similaritySolution_comp`, and
  `injOn_sSup_abs_iteratedDeriv_two_similaritySolution_comp`.
* **Shallow water system, regularity, derivatives, and affinity**: `sweMatrix`, `sweMatrix_def`,
  `sweMatrix_zero_zero`, `sweMatrix_zero_one`, `sweMatrix_one_zero`, `sweMatrix_one_one`,
  `contDiff_sweMatrix`, `contDiffAt_sweMatrix`, `isClassicalHyperbolicPDESol_sweMatrix_iff`,
  `matDerivEntry_sweMatrix`, `matDerivEntry_sweMatrix_entries`, and `sweMatrix_affine`.
* **Mirror symmetry and periodic initial data**: `sweMirror`, `sweMirror_apply`, `sweMirror_zero`,
  `sweMirror_one`, `sweMirror_sweMirror`, `isClassicalHyperbolicPDESol_sweMatrix_mirror_iff`,
  `isClassicalHyperbolicPDESol_sweMatrix_mirror_univ_iff`, `sweInitialCond`, `sweInitialCond_zero`,
  `sweInitialCond_one`, `sweInitialCond_periodic`, `sweInitialCond_mirror`, and
  `sweMirror_sweInitialCond`.
* **Eigenstructure, strict hyperbolicity, sharpness, and `c = 3/2`**: `sweEigValPos`,
  `sweEigValNeg`, `sweRightEigPos`, `sweRightEigNeg`, `sweLeftEigPos`, `sweLeftEigNeg`,
  `sweMatrix_mulVec_rightEigPos`, `sweMatrix_mulVec_rightEigNeg`,
  `sweLeftEigPos_vecMul_sweMatrix`, `sweLeftEigNeg_vecMul_sweMatrix`,
  `sweLeftEigNeg_dotProduct_rightEigNeg`, `sweLeftEigPos_dotProduct_rightEigPos`, `sweDiagGL`,
  `sweDiagGL_conj`, `isStrictlyHyperbolicMatrix_sweMatrix`,
  `not_isHyperbolicMatrix_sweMatrix_zero`, `not_exists_real_eigenvalue_sweMatrix_neg`,
  `not_isHyperbolicMatrix_sweMatrix_nonpos`, `similarityConstant_smul_left`,
  `similarityConstant_sweMatrix_neg`, and `similarityConstant_sweMatrix_pos`.
* **Explicit SWE similarity solution, blowup laws, and joint witness**: `sweSimilaritySolution`,
  `sweSimilaritySolution_zero`, `sweSimilaritySolution_one`, `sweMirror_sweSimilaritySolution`,
  `sSup_range_abs_deriv_sweSimilaritySolution_zero`,
  `sSup_range_abs_deriv_sweSimilaritySolution_one`, `swe_firstDeriv_blowup_pair`,
  `sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_zero`,
  `sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_one`, `swe_secondDeriv_blowup_pair`,
  `swe_full_framework_instantiation`, and `swe_concrete_shock_witness`.

## Source correspondence

* `main.tex`, Section 5 (`sec:corollaries`, lines 258–273):
  `eq:first_deriv` and `eq:second_deriv`.
* `main.tex`, Section 6 (`sec:verif`, lines 276–366):
  `eq:swe_nondim`, mirror symmetry (lines 294, 315–317), eigenstructure and `eq:c`
  (lines 303–333), `eq:simil_soln_example`, `eq:first_deriv_example`, `eq:second_deriv_example`, and
  the benchmark parameters in `fig:verif` / `fig:collapse`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix ContDiff

namespace Papers.arxiv_2511_00672

/-! ### 1. Section 5 bridge to `similaritySolution` -/

section SimilaritySolutionBridge

/-- Componentwise slice of `similaritySolution` in `x` at fixed time `t`. -/
theorem similaritySolution_comp_eq {N : ℕ} (fStar e : Fin N → ℝ)
    (lam c K xStar tStar t : ℝ) (i : Fin N) :
    (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) =
      fun y ↦ fStar i + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K
          ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
        e i :=
  funext fun y ↦ by simp [similaritySolution_apply]

/-- Exact spatial `HasDerivAt` for the `i`-th component of `similaritySolution` when `t < tStar`,
`c ≠ 0`, and `0 < K`. -/
theorem hasDerivAt_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K)
    (i : Fin N) (x : ℝ) :
    HasDerivAt (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i)
      (((e i * c⁻¹) / (tStar - t)) *
        deriv (cubicProfile K)
          ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ)))) x := by
  rw [similaritySolution_comp_eq]
  exact hasDerivAt_similaritySpatialProfile ht hc hK x

/-- Exact spatial first derivative of the `i`-th component of `similaritySolution`. -/
theorem deriv_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K)
    (i : Fin N) (x : ℝ) :
    deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x =
      ((e i * c⁻¹) / (tStar - t)) *
        deriv (cubicProfile K)
          ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) :=
  (hasDerivAt_similaritySolution_comp ht hc hK i x).deriv

/-- Exact spatial second derivative `iteratedDeriv 2` of the `i`-th component of
`similaritySolution`. -/
theorem iteratedDeriv_two_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K)
    (i : Fin N) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x =
      ((e i * c⁻¹ ^ 2) / (tStar - t) ^ (5 / 2 : ℝ)) *
        iteratedDeriv 2 (cubicProfile K)
          ((x - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) := by
  rw [similaritySolution_comp_eq]
  exact iteratedDeriv_two_similaritySpatialProfile ht hc hK x

/-- Pre-shock spatial first-derivative supremum of `similaritySolution` expressed as a multiple of
the global profile supremum `sSup (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|)`. -/
theorem sSup_range_abs_deriv_similaritySolution_comp_mul {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) (i : Fin N) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) =
      (|e i * c⁻¹| / (tStar - t)) * sSup (Set.range fun ξ ↦ |deriv (cubicProfile K) ξ|) := by
  rw [similaritySolution_comp_eq, sSup_range_abs_deriv_similaritySpatialProfile ht hc hK,
    sSup_range_abs_deriv_cubicProfile hK, mul_one]

/-- Pre-shock first-derivative blowup law for the `i`-th component of `similaritySolution`. -/
theorem sSup_range_abs_deriv_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) (i : Fin N) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) =
      |e i * c⁻¹| / (tStar - t) := by
  rw [sSup_range_abs_deriv_similaritySolution_comp_mul ht hc hK i,
    sSup_range_abs_deriv_cubicProfile hK, mul_one]

/-- Pre-shock second-derivative blowup law for the `i`-th component of `similaritySolution`. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K) (i : Fin N) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) =
      (|e i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ)) *
        ((25 * Real.sqrt 15 / 108) * Real.sqrt K) := by
  rw [similaritySolution_comp_eq]
  exact sSup_range_abs_iteratedDeriv_two_similaritySpatialProfile ht hc hK

/-- Power-notation variant of `sSup_range_abs_iteratedDeriv_two_similaritySolution_comp` with
`K ^ (1 / 2 : ℝ)`. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySolution_comp_rpow {N : ℕ}
    {fStar e : Fin N → ℝ} {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0)
    (hK : 0 < K) (i : Fin N) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) =
      (|e i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ)) *
        ((25 * Real.sqrt 15 / 108) * K ^ (1 / 2 : ℝ)) := by
  rw [sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht hc hK i, Real.sqrt_eq_rpow K]

/-- When `e i = 0`, the spatial first-derivative supremum of component `i` of `similaritySolution`
vanishes. -/
theorem sSup_range_abs_deriv_similaritySolution_comp_of_zero {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0) (hK : 0 < K)
    {i : Fin N} (hei : e i = 0) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) = 0 := by
  rw [sSup_range_abs_deriv_similaritySolution_comp ht hc hK i, hei, zero_mul, abs_zero, zero_div]

/-- When `e i = 0`, the spatial second-derivative supremum of component `i` of
`similaritySolution` vanishes. -/
theorem sSup_range_abs_iteratedDeriv_two_similaritySolution_comp_of_zero {N : ℕ}
    {fStar e : Fin N → ℝ} {lam c K xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0)
    (hK : 0 < K) {i : Fin N} (hei : e i = 0) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|) =
      0 := by
  rw [sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht hc hK i, hei, zero_mul, abs_zero,
    zero_div, zero_mul]

/-- Divergence of the spatial first-derivative supremum of `similaritySolution` as `t → tStar⁻`
whenever `e i ≠ 0`. -/
theorem tendsto_sSup_abs_deriv_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar : ℝ} (hc : c ≠ 0) (hK : 0 < K) {i : Fin N} (hei : e i ≠ 0) :
    Tendsto
      (fun t ↦ sSup
        (Set.range fun x ↦
          |deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|))
      (𝓝[<] tStar) atTop := by
  have hfun :
      (fun t ↦ sSup
        (Set.range fun x ↦
          |deriv (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|)) =
      fun t ↦ sSup
        (Set.range fun x ↦
          |deriv (fun y ↦ fStar i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K
              ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e i) x|) := by
    ext t
    rw [similaritySolution_comp_eq]
  rw [hfun]
  exact tendsto_sSup_abs_deriv_similaritySpatialProfile hc hK hei

/-- Divergence of the spatial second-derivative supremum of `similaritySolution` as `t → tStar⁻`
whenever `e i ≠ 0`. -/
theorem tendsto_sSup_abs_iteratedDeriv_two_similaritySolution_comp {N : ℕ} {fStar e : Fin N → ℝ}
    {lam c K xStar tStar : ℝ} (hc : c ≠ 0) (hK : 0 < K) {i : Fin N} (hei : e i ≠ 0) :
    Tendsto
      (fun t ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|))
      (𝓝[<] tStar) atTop := by
  have hfun :
      (fun t ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|)) =
      fun t ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ fStar i + (tStar - t) ^ (1 / 2 : ℝ) *
            cubicProfile K
              ((y - xStar - lam * (tStar - t)) / (c * (tStar - t) ^ (3 / 2 : ℝ))) *
            e i) x|) := by
    ext t
    rw [similaritySolution_comp_eq]
  rw [hfun]
  exact tendsto_sSup_abs_iteratedDeriv_two_similaritySpatialProfile hc hK hei

/-- Strict monotonicity in `K ∈ (0, ∞)` of the second-derivative supremum of component `i` of
`similaritySolution` when `t < tStar`, `c ≠ 0`, and `e i ≠ 0`. -/
theorem strictMonoOn_sSup_abs_iteratedDeriv_two_similaritySolution_comp {N : ℕ}
    {fStar e : Fin N → ℝ} {lam c xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0)
    {i : Fin N} (hei : e i ≠ 0) :
    StrictMonoOn
      (fun K : ℝ ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|))
      (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  dsimp only
  rw [sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht hc hK₁ i,
    sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht hc hK₂ i]
  have hpre : 0 < |e i * c⁻¹ ^ 2| / (tStar - t) ^ (5 / 2 : ℝ) :=
    div_pos (abs_pos.mpr (mul_ne_zero hei (pow_ne_zero 2 (inv_ne_zero hc))))
      (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have hc15 : 0 < 25 * Real.sqrt 15 / 108 := by positivity
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hK₁.le hlt) hc15) hpre

/-- Injectivity in `K ∈ (0, ∞)` of the second-derivative supremum of `similaritySolution`, so
fitting the second-derivative prefactor uniquely determines `K`. -/
theorem injOn_sSup_abs_iteratedDeriv_two_similaritySolution_comp {N : ℕ}
    {fStar e : Fin N → ℝ} {lam c xStar tStar t : ℝ} (ht : t < tStar) (hc : c ≠ 0)
    {i : Fin N} (hei : e i ≠ 0) :
    Set.InjOn
      (fun K : ℝ ↦ sSup
        (Set.range fun x ↦
          |iteratedDeriv 2 (fun y ↦ similaritySolution fStar e lam c K xStar tStar y t i) x|))
      (Set.Ioi 0) :=
  (strictMonoOn_sSup_abs_iteratedDeriv_two_similaritySolution_comp ht hc hei).injOn

end SimilaritySolutionBridge

/-! ### 2. Nondimensional shallow water equations (`sweMatrix`) -/

section ShallowWaterSystem

/-- Coefficient matrix `M(u, η) = [[-u, -1], [-η, -u]]` for the 1D nondimensional shallow water
equations written as `∂_t (u, η) = M(u, η) · ∂_x (u, η)`. -/
def sweMatrix (f : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -f 0
    | 0, 1 => -1
    | 1, 0 => -f 1
    | 1, 1 => -f 0

/-- Definitional expansion of `sweMatrix`. -/
theorem sweMatrix_def (f : Fin 2 → ℝ) :
    sweMatrix f =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -f 0
        | 0, 1 => -1
        | 1, 0 => -f 1
        | 1, 1 => -f 0 :=
  rfl

/-- Top-left entry `(0, 0)` of `sweMatrix f` is `-f 0`. -/
@[simp, grind =]
theorem sweMatrix_zero_zero (f : Fin 2 → ℝ) : sweMatrix f 0 0 = -f 0 :=
  rfl

/-- Top-right entry `(0, 1)` of `sweMatrix f` is `-1`. -/
@[simp, grind =]
theorem sweMatrix_zero_one (f : Fin 2 → ℝ) : sweMatrix f 0 1 = -1 :=
  rfl

/-- Bottom-left entry `(1, 0)` of `sweMatrix f` is `-f 1`. -/
@[simp, grind =]
theorem sweMatrix_one_zero (f : Fin 2 → ℝ) : sweMatrix f 1 0 = -f 1 :=
  rfl

/-- Bottom-right entry `(1, 1)` of `sweMatrix f` is `-f 0`. -/
@[simp, grind =]
theorem sweMatrix_one_one (f : Fin 2 → ℝ) : sweMatrix f 1 1 = -f 0 :=
  rfl

private lemma contDiff_sweMatrix_top (i j : Fin 2) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun f : Fin 2 → ℝ ↦ sweMatrix f i j) := by
  fin_cases i <;> fin_cases j
  · exact (contDiff_pi.mp contDiff_id 0).neg
  · exact contDiff_const
  · exact (contDiff_pi.mp contDiff_id 1).neg
  · exact (contDiff_pi.mp contDiff_id 0).neg

/-- Every entry `f ↦ sweMatrix f i j` is `C^∞` on `Fin 2 → ℝ`. -/
theorem contDiff_sweMatrix (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun f : Fin 2 → ℝ ↦ sweMatrix f i j) :=
  (contDiff_sweMatrix_top i j).of_le le_top

/-- Every entry `f ↦ sweMatrix f i j` is `C^n` at any state `fStar : Fin 2 → ℝ`. -/
theorem contDiffAt_sweMatrix (fStar : Fin 2 → ℝ) (n : WithTop ℕ∞) (i j : Fin 2) :
    ContDiffAt ℝ n (fun f : Fin 2 → ℝ ↦ sweMatrix f i j) fStar :=
  (contDiff_sweMatrix_top i j).contDiffAt.of_le le_top

private lemma deriv_fin_two_coord_eq {g : ℝ → Fin 2 → ℝ} {a : ℝ}
    (hg : DifferentiableAt ℝ g a) (i : Fin 2) :
    deriv g a i = deriv (fun z ↦ g z i) a := by
  let pi : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  exact (pi.hasFDerivAt.comp_hasDerivAt a hg.hasDerivAt).deriv.symm

/-- Exact equivalence between `IsClassicalHyperbolicPDESol sweMatrix U f` and the coupled
nondimensional shallow water system `∂_t u = -u ∂_x u - ∂_x η`, `∂_t η = -η ∂_x u - u ∂_x η`
for `u = f · 0` and `η = f · 1`. -/
theorem isClassicalHyperbolicPDESol_sweMatrix_iff
    {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → Fin 2 → ℝ} :
    IsClassicalHyperbolicPDESol sweMatrix U f ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun y ↦ f (y, p.2) 0) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ f (y, p.2) 1) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ f (p.1, s) 0) p.2 ∧
          DifferentiableAt ℝ (fun s ↦ f (p.1, s) 1) p.2 ∧
          deriv (fun s ↦ f (p.1, s) 0) p.2 =
            -f p 0 * deriv (fun y ↦ f (y, p.2) 0) p.1 -
              deriv (fun y ↦ f (y, p.2) 1) p.1 ∧
          deriv (fun s ↦ f (p.1, s) 1) p.2 =
            -f p 1 * deriv (fun y ↦ f (y, p.2) 0) p.1 -
              f p 0 * deriv (fun y ↦ f (y, p.2) 1) p.1 := by
  rw [isClassicalHyperbolicPDESol_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hfx, hft, hpde⟩ := h p hp
    have hfx_pi := differentiableAt_pi.mp hfx
    have hft_pi := differentiableAt_pi.mp hft
    have h0 := congr_fun hpde 0
    have h1 := congr_fun hpde 1
    rw [deriv_fin_two_coord_eq hft 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sweMatrix_zero_zero, sweMatrix_zero_one, deriv_fin_two_coord_eq hfx 0,
      deriv_fin_two_coord_eq hfx 1] at h0
    rw [deriv_fin_two_coord_eq hft 1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sweMatrix_one_zero, sweMatrix_one_one, deriv_fin_two_coord_eq hfx 0,
      deriv_fin_two_coord_eq hfx 1] at h1
    refine ⟨hfx_pi 0, hfx_pi 1, hft_pi 0, hft_pi 1, ?_, ?_⟩
    · linarith
    · linarith
  · obtain ⟨hx0, hx1, ht0, ht1, heq0, heq1⟩ := h p hp
    have hfx : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 :=
      differentiableAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩)
    have hft : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 :=
      differentiableAt_pi.mpr (Fin.forall_fin_two.mpr ⟨ht0, ht1⟩)
    refine ⟨hfx, hft, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · rw [deriv_fin_two_coord_eq hft 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sweMatrix_zero_zero, sweMatrix_zero_one, deriv_fin_two_coord_eq hfx 0,
        deriv_fin_two_coord_eq hfx 1]
      linarith
    · rw [deriv_fin_two_coord_eq hft 1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sweMatrix_one_zero, sweMatrix_one_one, deriv_fin_two_coord_eq hfx 0,
        deriv_fin_two_coord_eq hfx 1]
      linarith

/-- All eight partial derivatives `M_{ij,k}(fStar)` of `sweMatrix`. -/
theorem matDerivEntry_sweMatrix (fStar : Fin 2 → ℝ) (i j k : Fin 2) :
    matDerivEntry sweMatrix fStar i j k =
      if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1)
      then -1 else 0 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have h00 : fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 0 0) fStar = -p0 :=
    (show (fun v : Fin 2 → ℝ ↦ sweMatrix v 0 0) = ⇑(-p0) from funext fun v ↦ by
      simp [p0]) ▸ (-p0).hasFDerivAt.fderiv
  have h10 : fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 0) fStar = -p1 :=
    (show (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 0) = ⇑(-p1) from funext fun v ↦ by
      simp [p1]) ▸ (-p1).hasFDerivAt.fderiv
  have h11 : fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 1) fStar = -p0 :=
    (show (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 1) = ⇑(-p0) from funext fun v ↦ by
      simp [p0]) ▸ (-p0).hasFDerivAt.fderiv
  rw [matDerivEntry_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 0 0) fStar (Pi.single 0 1) = _
    rw [h00]
    simp [p0]
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 0 0) fStar (Pi.single 1 1) = _
    rw [h00]
    simp [p0]
  · simp
  · simp
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 0) fStar (Pi.single 0 1) = _
    rw [h10]
    simp [p1]
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 0) fStar (Pi.single 1 1) = _
    rw [h10]
    simp [p1]
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 1) fStar (Pi.single 0 1) = _
    rw [h11]
    simp [p0]
  · change fderiv ℝ (fun v : Fin 2 → ℝ ↦ sweMatrix v 1 1) fStar (Pi.single 1 1) = _
    rw [h11]
    simp [p0]

/-- Explicit listing of the eight partial derivatives `M_{ij,k}(fStar)` for `sweMatrix`. -/
theorem matDerivEntry_sweMatrix_entries (fStar : Fin 2 → ℝ) :
    matDerivEntry sweMatrix fStar 0 0 0 = -1 ∧
      matDerivEntry sweMatrix fStar 0 1 0 = 0 ∧
      matDerivEntry sweMatrix fStar 1 0 0 = 0 ∧
      matDerivEntry sweMatrix fStar 1 1 0 = -1 ∧
      matDerivEntry sweMatrix fStar 0 0 1 = 0 ∧
      matDerivEntry sweMatrix fStar 0 1 1 = 0 ∧
      matDerivEntry sweMatrix fStar 1 0 1 = -1 ∧
      matDerivEntry sweMatrix fStar 1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [matDerivEntry_sweMatrix] <;> simp

/-- Global affinity of `sweMatrix`: `(sweMatrix (fStar + v) - sweMatrix fStar) *ᵥ w` equals
`quadraticFluxVector sweMatrix fStar v w` identically for all `fStar, v, w : Fin 2 → ℝ`. -/
theorem sweMatrix_affine (fStar v w : Fin 2 → ℝ) :
    (sweMatrix (fStar + v) - sweMatrix fStar) *ᵥ w =
      quadraticFluxVector sweMatrix fStar v w := by
  ext i
  simp_rw [quadraticFluxVector_apply, matDerivEntry_sweMatrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end ShallowWaterSystem

/-! ### 3. Mirror symmetry and periodic initial data -/

section MirrorAndInitialData

/-- Mirror symmetry transformation about `x = 1 / 2`: `(x, t) ↦ (1 - x, t)` and
`(u, η) ↦ (-u, η)`. -/
def sweMirror (f : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![-f (1 - p.1, p.2) 0, f (1 - p.1, p.2) 1]

/-- Evaluation formula for `sweMirror`. -/
@[simp, grind =]
theorem sweMirror_apply (f : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    sweMirror f p = ![-f (1 - p.1, p.2) 0, f (1 - p.1, p.2) 1] :=
  rfl

/-- First (`u`) component of `sweMirror f p`. -/
@[simp, grind =]
theorem sweMirror_zero (f : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    sweMirror f p 0 = -f (1 - p.1, p.2) 0 :=
  rfl

/-- Second (`η`) component of `sweMirror f p`. -/
@[simp, grind =]
theorem sweMirror_one (f : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    sweMirror f p 1 = f (1 - p.1, p.2) 1 :=
  rfl

/-- `sweMirror` is an involution on space-time state functions. -/
@[simp]
theorem sweMirror_sweMirror (f : ℝ × ℝ → Fin 2 → ℝ) :
    sweMirror (sweMirror f) = f := by
  ext p i
  fin_cases i <;> simp

private lemma isClassicalHyperbolicPDESol_sweMatrix_mirror_of
    {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsClassicalHyperbolicPDESol sweMatrix U f) :
    IsClassicalHyperbolicPDESol sweMatrix
      ((fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹' U) (sweMirror f) := by
  rw [isClassicalHyperbolicPDESol_sweMatrix_iff] at h ⊢
  intro p hp
  obtain ⟨hx0, hx1, ht0, ht1, heq0, heq1⟩ := h (1 - p.1, p.2) hp
  have hx0' : HasDerivAt (fun y ↦ sweMirror f (y, p.2) 0)
      (deriv (fun y ↦ f (y, p.2) 0) (1 - p.1)) p.1 := by
    have hcomp := (hx0.hasDerivAt.comp_const_sub 1 p.1).fun_neg
    simpa [sweMirror_zero] using hcomp
  have hx1' : HasDerivAt (fun y ↦ sweMirror f (y, p.2) 1)
      (-deriv (fun y ↦ f (y, p.2) 1) (1 - p.1)) p.1 := by
    have hcomp := hx1.hasDerivAt.comp_const_sub 1 p.1
    simpa [sweMirror_one] using hcomp
  have ht0' : HasDerivAt (fun s ↦ sweMirror f (p.1, s) 0)
      (-deriv (fun s ↦ f (1 - p.1, s) 0) p.2) p.2 := by
    simpa [sweMirror_zero] using ht0.hasDerivAt.fun_neg
  have ht1' : HasDerivAt (fun s ↦ sweMirror f (p.1, s) 1)
      (deriv (fun s ↦ f (1 - p.1, s) 1) p.2) p.2 := by
    simpa [sweMirror_one] using ht1.hasDerivAt
  refine ⟨hx0'.differentiableAt, hx1'.differentiableAt, ht0'.differentiableAt,
    ht1'.differentiableAt, ?_, ?_⟩
  · rw [ht0'.deriv, hx0'.deriv, hx1'.deriv, sweMirror_zero]
    linarith
  · rw [ht1'.deriv, hx0'.deriv, hx1'.deriv, sweMirror_zero, sweMirror_one]
    linarith

/-- Mirror invariance of the nondimensional shallow water equations on an arbitrary domain `U`. -/
theorem isClassicalHyperbolicPDESol_sweMatrix_mirror_iff
    {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → Fin 2 → ℝ} :
    IsClassicalHyperbolicPDESol sweMatrix
        ((fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹' U) (sweMirror f) ↔
      IsClassicalHyperbolicPDESol sweMatrix U f := by
  refine ⟨fun h ↦ ?_, isClassicalHyperbolicPDESol_sweMatrix_mirror_of⟩
  have h' := isClassicalHyperbolicPDESol_sweMatrix_mirror_of h
  have hpre : (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹'
      ((fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹' U) = U := by
    ext p
    simp
  rwa [hpre, sweMirror_sweMirror] at h'

/-- Global mirror invariance of the nondimensional shallow water equations on `ℝ × ℝ`. -/
theorem isClassicalHyperbolicPDESol_sweMatrix_mirror_univ_iff
    {f : ℝ × ℝ → Fin 2 → ℝ} :
    IsClassicalHyperbolicPDESol sweMatrix Set.univ (sweMirror f) ↔
      IsClassicalHyperbolicPDESol sweMatrix Set.univ f :=
  isClassicalHyperbolicPDESol_sweMatrix_mirror_iff (U := Set.univ)

/-- Periodic initial condition `(u(x, 0), η(x, 0)) = (sin(2πx), 1)` for the shallow water
example. -/
def sweInitialCond (x : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * x), 1]

/-- First component `u(x, 0) = sin(2πx)` of `sweInitialCond`. -/
@[simp, grind =]
theorem sweInitialCond_zero (x : ℝ) : sweInitialCond x 0 = Real.sin (2 * Real.pi * x) :=
  rfl

/-- Second component `η(x, 0) = 1` of `sweInitialCond`. -/
@[simp, grind =]
theorem sweInitialCond_one (x : ℝ) : sweInitialCond x 1 = 1 :=
  rfl

/-- `sweInitialCond` is `1`-periodic on `ℝ`. -/
theorem sweInitialCond_periodic (x : ℝ) :
    sweInitialCond (x + 1) = sweInitialCond x := by
  ext i
  fin_cases i
  · change sweInitialCond (x + 1) 0 = sweInitialCond x 0
    simp only [sweInitialCond_zero]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  · simp

/-- `sweInitialCond` satisfies the mirror symmetry `(-u(1 - x), η(1 - x)) = (u(x), η(x))`. -/
theorem sweInitialCond_mirror (x : ℝ) :
    ![-sweInitialCond (1 - x) 0, sweInitialCond (1 - x) 1] = sweInitialCond x := by
  ext i
  fin_cases i
  · change ![-sweInitialCond (1 - x) 0, sweInitialCond (1 - x) 1] 0 = sweInitialCond x 0
    simp only [Matrix.cons_val_zero, sweInitialCond_zero]
    rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
      Real.sin_two_pi_sub, neg_neg]
  · simp

/-- Applying `sweMirror` to the time-independent extension of `sweInitialCond` leaves it fixed. -/
theorem sweMirror_sweInitialCond (p : ℝ × ℝ) :
    sweMirror (fun q ↦ sweInitialCond q.1) p = sweInitialCond p.1 := by
  simpa [sweMirror_apply] using sweInitialCond_mirror p.1

end MirrorAndInitialData

/-! ### 4. Shallow water eigenstructure, strict hyperbolicity, and `c = 3 / 2` -/

section EigenstructureAndConstant

/-- Positive-branch eigenvalue `λ^(+) = -u_* + √η_*` of `sweMatrix ![uStar, etaStar]`. -/
def sweEigValPos (uStar etaStar : ℝ) : ℝ :=
  -uStar + Real.sqrt etaStar

/-- Negative-branch eigenvalue `λ^(-) = -u_* - √η_*` of `sweMatrix ![uStar, etaStar]`. -/
def sweEigValNeg (uStar etaStar : ℝ) : ℝ :=
  -uStar - Real.sqrt etaStar

/-- Positive-branch right eigenvector `e^(+) = (1, -√η_*)` of `sweMatrix ![uStar, etaStar]`. -/
def sweRightEigPos (etaStar : ℝ) : Fin 2 → ℝ :=
  ![1, -Real.sqrt etaStar]

/-- Negative-branch right eigenvector `e^(-) = (1, √η_*)` of `sweMatrix ![uStar, etaStar]`. -/
def sweRightEigNeg (etaStar : ℝ) : Fin 2 → ℝ :=
  ![1, Real.sqrt etaStar]

/-- Positive-branch left eigenvector `e^L_{(+)} = (√η_*, -1)` of `sweMatrix ![uStar, etaStar]`. -/
def sweLeftEigPos (etaStar : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt etaStar, -1]

/-- Negative-branch left eigenvector `e^L_{(-)} = (√η_*, 1)` of `sweMatrix ![uStar, etaStar]`. -/
def sweLeftEigNeg (etaStar : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt etaStar, 1]

/-- Evaluation formula for `sweEigValPos`. -/
@[simp, grind =]
theorem sweEigValPos_apply (uStar etaStar : ℝ) :
    sweEigValPos uStar etaStar = -uStar + Real.sqrt etaStar :=
  rfl

/-- Evaluation formula for `sweEigValNeg`. -/
@[simp, grind =]
theorem sweEigValNeg_apply (uStar etaStar : ℝ) :
    sweEigValNeg uStar etaStar = -uStar - Real.sqrt etaStar :=
  rfl

/-- Evaluation formula for `sweRightEigPos`. -/
@[simp, grind =]
theorem sweRightEigPos_apply (etaStar : ℝ) :
    sweRightEigPos etaStar = ![1, -Real.sqrt etaStar] :=
  rfl

/-- Evaluation formula for `sweRightEigNeg`. -/
@[simp, grind =]
theorem sweRightEigNeg_apply (etaStar : ℝ) :
    sweRightEigNeg etaStar = ![1, Real.sqrt etaStar] :=
  rfl

/-- Evaluation formula for `sweLeftEigPos`. -/
@[simp, grind =]
theorem sweLeftEigPos_apply (etaStar : ℝ) :
    sweLeftEigPos etaStar = ![Real.sqrt etaStar, -1] :=
  rfl

/-- Evaluation formula for `sweLeftEigNeg`. -/
@[simp, grind =]
theorem sweLeftEigNeg_apply (etaStar : ℝ) :
    sweLeftEigNeg etaStar = ![Real.sqrt etaStar, 1] :=
  rfl

/-- Right eigenvector identity `M(u_*, η_*) · e^(+) = λ^(+) e^(+)` for `0 ≤ η_*`. -/
theorem sweMatrix_mulVec_rightEigPos {uStar etaStar : ℝ} (hη : 0 ≤ etaStar) :
    sweMatrix ![uStar, etaStar] *ᵥ sweRightEigPos etaStar =
      sweEigValPos uStar etaStar • sweRightEigPos etaStar := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (sweMatrix ![uStar, etaStar] *ᵥ sweRightEigPos etaStar) 1 =
      (sweEigValPos uStar etaStar • sweRightEigPos etaStar) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt hη]

/-- Right eigenvector identity `M(u_*, η_*) · e^(-) = λ^(-) e^(-)` for `0 ≤ η_*`. -/
theorem sweMatrix_mulVec_rightEigNeg {uStar etaStar : ℝ} (hη : 0 ≤ etaStar) :
    sweMatrix ![uStar, etaStar] *ᵥ sweRightEigNeg etaStar =
      sweEigValNeg uStar etaStar • sweRightEigNeg etaStar := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · change (sweMatrix ![uStar, etaStar] *ᵥ sweRightEigNeg etaStar) 1 =
      (sweEigValNeg uStar etaStar • sweRightEigNeg etaStar) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt hη]

/-- Left eigenvector identity `e^L_{(+)} · M(u_*, η_*) = λ^(+) e^L_{(+)}` for `0 ≤ η_*`. -/
theorem sweLeftEigPos_vecMul_sweMatrix {uStar etaStar : ℝ} (hη : 0 ≤ etaStar) :
    sweLeftEigPos etaStar ᵥ* sweMatrix ![uStar, etaStar] =
      sweEigValPos uStar etaStar • sweLeftEigPos etaStar := by
  ext i
  fin_cases i
  · change (sweLeftEigPos etaStar ᵥ* sweMatrix ![uStar, etaStar]) 0 =
      (sweEigValPos uStar etaStar • sweLeftEigPos etaStar) 0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt hη]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Left eigenvector identity `e^L_{(-)} · M(u_*, η_*) = λ^(-) e^L_{(-)}` for `0 ≤ η_*`. -/
theorem sweLeftEigNeg_vecMul_sweMatrix {uStar etaStar : ℝ} (hη : 0 ≤ etaStar) :
    sweLeftEigNeg etaStar ᵥ* sweMatrix ![uStar, etaStar] =
      sweEigValNeg uStar etaStar • sweLeftEigNeg etaStar := by
  ext i
  fin_cases i
  · change (sweLeftEigNeg etaStar ᵥ* sweMatrix ![uStar, etaStar]) 0 =
      (sweEigValNeg uStar etaStar • sweLeftEigNeg etaStar) 0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt hη]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring

/-- Biorthogonal pairing `sweLeftEigNeg etaStar ⬝ᵥ sweRightEigNeg etaStar = 2 * √η_*`. -/
theorem sweLeftEigNeg_dotProduct_rightEigNeg (etaStar : ℝ) :
    sweLeftEigNeg etaStar ⬝ᵥ sweRightEigNeg etaStar = 2 * Real.sqrt etaStar := by
  simp only [dotProduct, Fin.sum_univ_two, sweLeftEigNeg_apply, sweRightEigNeg_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Biorthogonal pairing `sweLeftEigPos etaStar ⬝ᵥ sweRightEigPos etaStar = 2 * √η_*`. -/
theorem sweLeftEigPos_dotProduct_rightEigPos (etaStar : ℝ) :
    sweLeftEigPos etaStar ⬝ᵥ sweRightEigPos etaStar = 2 * Real.sqrt etaStar := by
  simp only [dotProduct, Fin.sum_univ_two, sweLeftEigPos_apply, sweRightEigPos_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Non-vanishing pairing `sweLeftEigNeg etaStar ⬝ᵥ sweRightEigNeg etaStar ≠ 0` when
`0 < etaStar`. -/
theorem sweLeftEigNeg_dotProduct_rightEigNeg_ne_zero {etaStar : ℝ} (hη : 0 < etaStar) :
    sweLeftEigNeg etaStar ⬝ᵥ sweRightEigNeg etaStar ≠ 0 := by
  rw [sweLeftEigNeg_dotProduct_rightEigNeg]
  exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hη).ne'

/-- Non-vanishing pairing `sweLeftEigPos etaStar ⬝ᵥ sweRightEigPos etaStar ≠ 0` when
`0 < etaStar`. -/
theorem sweLeftEigPos_dotProduct_rightEigPos_ne_zero {etaStar : ℝ} (hη : 0 < etaStar) :
    sweLeftEigPos etaStar ⬝ᵥ sweRightEigPos etaStar ≠ 0 := by
  rw [sweLeftEigPos_dotProduct_rightEigPos]
  exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hη).ne'

/-- `sweRightEigNeg etaStar` is always nonzero. -/
theorem sweRightEigNeg_ne_zero (etaStar : ℝ) : sweRightEigNeg etaStar ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- `sweRightEigPos etaStar` is always nonzero. -/
theorem sweRightEigPos_ne_zero (etaStar : ℝ) : sweRightEigPos etaStar ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

/-- Explicit invertible eigenvector matrix `P = [[1, 1], [-√η_*, √η_*]]` in `GL (Fin 2) ℝ`
diagonalizing `sweMatrix ![uStar, etaStar]` for `0 < etaStar`. -/
def sweDiagGL (etaStar : ℝ) (hη : 0 < etaStar) : GL (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt etaStar
  let hs : s ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => -s
      | 1, 1 => s
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 / 2
      | 0, 1 => -(1 / (2 * s))
      | 1, 0 => 1 / 2
      | 1, 1 => 1 / (2 * s)
  ⟨P, Pinv,
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hs] <;> ring,
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hs] <;> ring⟩

/-- Column `0` of `sweDiagGL etaStar hη` is `sweRightEigPos etaStar`. -/
@[simp]
theorem rightEigVec_sweDiagGL_zero (etaStar : ℝ) (hη : 0 < etaStar) :
    rightEigVec (sweDiagGL etaStar hη) 0 = sweRightEigPos etaStar := by
  ext i
  fin_cases i <;> simp [sweDiagGL, rightEigVec_apply]

/-- Column `1` of `sweDiagGL etaStar hη` is `sweRightEigNeg etaStar`. -/
@[simp]
theorem rightEigVec_sweDiagGL_one (etaStar : ℝ) (hη : 0 < etaStar) :
    rightEigVec (sweDiagGL etaStar hη) 1 = sweRightEigNeg etaStar := by
  ext i
  fin_cases i <;> simp [sweDiagGL, rightEigVec_apply]

/-- Row `0` of `(sweDiagGL etaStar hη)⁻¹` is `(2 * √η_*)⁻¹ • sweLeftEigPos etaStar`. -/
theorem leftEigVec_sweDiagGL_zero (etaStar : ℝ) (hη : 0 < etaStar) :
    leftEigVec (sweDiagGL etaStar hη) 0 =
      (2 * Real.sqrt etaStar)⁻¹ • sweLeftEigPos etaStar := by
  have hs : Real.sqrt etaStar ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  ext i
  fin_cases i
  · simp [sweDiagGL, leftEigVec_apply]
    field_simp [hs]
  · simp [sweDiagGL, leftEigVec_apply]

/-- Row `1` of `(sweDiagGL etaStar hη)⁻¹` is `(2 * √η_*)⁻¹ • sweLeftEigNeg etaStar`. -/
theorem leftEigVec_sweDiagGL_one (etaStar : ℝ) (hη : 0 < etaStar) :
    leftEigVec (sweDiagGL etaStar hη) 1 =
      (2 * Real.sqrt etaStar)⁻¹ • sweLeftEigNeg etaStar := by
  have hs : Real.sqrt etaStar ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  ext i
  fin_cases i
  · simp [sweDiagGL, leftEigVec_apply]
    field_simp [hs]
  · simp [sweDiagGL, leftEigVec_apply]

/-- Explicit diagonalization `u⁻¹ * sweMatrix ![uStar, etaStar] * u = diag(λ^(+), λ^(-))` for
`u = sweDiagGL etaStar hη`. -/
theorem sweDiagGL_conj (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) :
    (((sweDiagGL etaStar hη)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        sweMatrix ![uStar, etaStar] *
        (sweDiagGL etaStar hη : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![sweEigValPos uStar etaStar, sweEigValNeg uStar etaStar] := by
  have hs : Real.sqrt etaStar ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  have hsq : Real.sqrt etaStar ^ 2 = etaStar := Real.sq_sqrt hη.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sweDiagGL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hs] <;>
    nlinarith [hsq]

/-- For every `uStar : ℝ` and `0 < etaStar`, `sweMatrix ![uStar, etaStar]` is strictly hyperbolic.
-/
theorem isStrictlyHyperbolicMatrix_sweMatrix (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) :
    IsStrictlyHyperbolicMatrix (sweMatrix ![uStar, etaStar]) := by
  refine ⟨sweDiagGL etaStar hη, ![sweEigValPos uStar etaStar, sweEigValNeg uStar etaStar],
    sweDiagGL_conj uStar hη, fun a b hab ↦ ?_⟩
  have hs : 0 < Real.sqrt etaStar := Real.sqrt_pos.mpr hη
  fin_cases a <;> fin_cases b
  · rfl
  · change sweEigValPos uStar etaStar = sweEigValNeg uStar etaStar at hab
    simp only [sweEigValPos_apply, sweEigValNeg_apply] at hab
    linarith
  · change sweEigValNeg uStar etaStar = sweEigValPos uStar etaStar at hab
    simp only [sweEigValNeg_apply, sweEigValPos_apply] at hab
    linarith
  · rfl

/-- At `etaStar = 0`, `sweMatrix ![uStar, 0]` is a non-diagonalizable Jordan block and therefore not
hyperbolic. -/
theorem not_isHyperbolicMatrix_sweMatrix_zero (uStar : ℝ) :
    ¬ IsHyperbolicMatrix (sweMatrix ![uStar, 0]) := by
  rintro ⟨u, d, hu⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := sweMatrix ![uStar, 0]
  let N : Matrix (Fin 2) (Fin 2) ℝ := A + uStar • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hN_sq : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hconjN :
      (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * N *
          (u : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.diagonal (fun i ↦ d i + uStar) := by
    have h1 : (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (uStar • (1 : Matrix _ _ _)) *
        (u : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ ↦ uStar) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.inv_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [show N = A + uStar • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.mul_add,
      Matrix.add_mul, hu, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hconjN_sq :
      Matrix.diagonal (fun i ↦ (d i + uStar) ^ 2) = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hmul : Matrix.diagonal (fun i ↦ d i + uStar) * Matrix.diagonal (fun i ↦ d i + uStar) =
        Matrix.diagonal (fun i ↦ (d i + uStar) ^ 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [← hmul, ← hconjN]
    calc (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * N *
            (u : Matrix (Fin 2) (Fin 2) ℝ)) *
          (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * N *
            (u : Matrix (Fin 2) (Fin 2) ℝ))
        = ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * N *
            (((u : Matrix (Fin 2) (Fin 2) ℝ) *
              ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) * N) *
            (u : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Matrix.mul_assoc]
      _ = ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (N * N) *
            (u : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [Units.mul_inv, Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hN_sq, Matrix.mul_zero, Matrix.zero_mul]
  have hd_zero : Matrix.diagonal (fun i ↦ d i + uStar) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · have h00 := congr_fun₂ hconjN_sq 0 0
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, sq_eq_zero_iff] at h00
      simp [h00]
    · simp
    · simp
    · have h11 := congr_fun₂ hconjN_sq 1 1
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, sq_eq_zero_iff] at h11
      simp [h11]
  rw [hd_zero] at hconjN
  have hN_zero : N = 0 := by
    calc N = (u : Matrix (Fin 2) (Fin 2) ℝ) *
          (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * N *
            (u : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin 2) (Fin 2) ℝ)]
      _ = 0 := by rw [hconjN, Matrix.mul_zero, Matrix.zero_mul]
  have h01 := congr_fun₂ hN_zero 0 1
  simp [N, A] at h01

/-- For `etaStar < 0`, `sweMatrix ![uStar, etaStar]` has no real eigenvectors/eigenvalues. -/
theorem not_exists_real_eigenvalue_sweMatrix_neg {uStar etaStar : ℝ} (hη : etaStar < 0) :
    ¬ ∃ (v : Fin 2 → ℝ) (μ : ℝ), v ≠ 0 ∧ sweMatrix ![uStar, etaStar] *ᵥ v = μ • v := by
  rintro ⟨v, μ, hv0, heig⟩
  have h0 := congr_fun heig 0
  have h1 := congr_fun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sweMatrix_zero_zero, sweMatrix_zero_one, sweMatrix_one_zero,
    sweMatrix_one_one, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hv0_eq : ((uStar + μ) ^ 2 - etaStar) * v 0 = 0 := by
    linear_combination -(uStar + μ) * h0 + h1
  have hpos : 0 < (uStar + μ) ^ 2 - etaStar := by nlinarith [sq_nonneg (uStar + μ)]
  have hfz : v 0 = 0 := (mul_eq_zero.mp hv0_eq).resolve_left hpos.ne'
  have hfo : v 1 = 0 := by rw [hfz] at h0; linarith
  apply hv0
  ext i
  fin_cases i <;> simp [hfz, hfo]

/-- Sharpness of strict hyperbolicity: for `etaStar ≤ 0`, `sweMatrix ![uStar, etaStar]` is not
hyperbolic (and hence not strictly hyperbolic). -/
theorem not_isHyperbolicMatrix_sweMatrix_nonpos {uStar etaStar : ℝ} (hη : etaStar ≤ 0) :
    ¬ IsHyperbolicMatrix (sweMatrix ![uStar, etaStar]) := by
  rcases eq_or_lt_of_le hη with rfl | hneg
  · exact not_isHyperbolicMatrix_sweMatrix_zero uStar
  · intro hhyp
    obtain ⟨b, d, hb⟩ := isHyperbolicMatrix_iff_exists_basis.mp hhyp
    exact not_exists_real_eigenvalue_sweMatrix_neg hneg ⟨b 0, d 0, b.ne_zero 0, hb 0⟩

/-- Invariance of `similarityConstant` under nonzero left scaling of `eL`. -/
theorem similarityConstant_smul_left {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar e eL : Fin N → ℝ) {α : ℝ} (hα : α ≠ 0) :
    similarityConstant M fStar e (α • eL) = similarityConstant M fStar e eL := by
  rw [similarityConstant_def, similarityConstant_def]
  have hnum : -(∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      matDerivEntry M fStar i j k * (α • eL) i * e j * e k) =
      α * (-(∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        matDerivEntry M fStar i j k * eL i * e j * e k)) := by
    rw [mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hden : (α • eL) ⬝ᵥ e = α * (eL ⬝ᵥ e) := by rw [smul_dotProduct, smul_eq_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hα]

/-- Exact similarity constant `c = 3 / 2` along the negative branch `(e^(-), e^L_{(-)})` for
every `uStar : ℝ` and `0 < etaStar`. -/
theorem similarityConstant_sweMatrix_neg (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) :
    similarityConstant sweMatrix ![uStar, etaStar]
      (sweRightEigNeg etaStar) (sweLeftEigNeg etaStar) = 3 / 2 := by
  have hs : Real.sqrt etaStar ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  rw [similarityConstant_def, sweLeftEigNeg_dotProduct_rightEigNeg]
  simp_rw [matDerivEntry_sweMatrix]
  simp [Fin.sum_univ_two, sweRightEigNeg_apply, sweLeftEigNeg_apply]
  field_simp [hs]
  ring

/-- Exact similarity constant `c = 3 / 2` along the positive branch `(e^(+), e^L_{(+)})` for
every `uStar : ℝ` and `0 < etaStar`. -/
theorem similarityConstant_sweMatrix_pos (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) :
    similarityConstant sweMatrix ![uStar, etaStar]
      (sweRightEigPos etaStar) (sweLeftEigPos etaStar) = 3 / 2 := by
  have hs : Real.sqrt etaStar ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  rw [similarityConstant_def, sweLeftEigPos_dotProduct_rightEigPos]
  simp_rw [matDerivEntry_sweMatrix]
  simp [Fin.sum_univ_two, sweRightEigPos_apply, sweLeftEigPos_apply]
  field_simp [hs]
  ring

/-- Exact similarity constant `c = 3 / 2` evaluated at `leftEigVec (sweDiagGL etaStar hη) 1`. -/
theorem similarityConstant_sweMatrix_diagGL_one (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) :
    similarityConstant sweMatrix ![uStar, etaStar] (sweRightEigNeg etaStar)
      (leftEigVec (sweDiagGL etaStar hη) 1) = 3 / 2 := by
  have hα : (2 * Real.sqrt etaStar)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hη).ne')
  rw [leftEigVec_sweDiagGL_one etaStar hη, similarityConstant_smul_left _ _ _ _ hα]
  exact similarityConstant_sweMatrix_neg uStar hη

end EigenstructureAndConstant

/-! ### 5. Explicit SWE similarity solution, mirror pair, and blowup laws -/

section SWESimilarityAndBlowup

/-- Explicit self-similar shock-formation solution of the shallow water equations along the
negative eigenmode `e^(-) = (1, √η_*)`, `λ = -u_* - √η_*`, and `c = 3 / 2`. -/
def sweSimilaritySolution (uStar etaStar K xStar tStar x t : ℝ) : Fin 2 → ℝ :=
  similaritySolution ![uStar, etaStar] (sweRightEigNeg etaStar)
    (sweEigValNeg uStar etaStar) (3 / 2) K xStar tStar x t

/-- Definitional unfolding of `sweSimilaritySolution`. -/
theorem sweSimilaritySolution_def (uStar etaStar K xStar tStar x t : ℝ) :
    sweSimilaritySolution uStar etaStar K xStar tStar x t =
      similaritySolution ![uStar, etaStar] (sweRightEigNeg etaStar)
        (sweEigValNeg uStar etaStar) (3 / 2) K xStar tStar x t :=
  rfl

/-- Velocity component `u(x, t)` of `sweSimilaritySolution`. -/
@[simp, grind =]
theorem sweSimilaritySolution_zero (uStar etaStar K xStar tStar x t : ℝ) :
    sweSimilaritySolution uStar etaStar K xStar tStar x t 0 =
      uStar + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K
          ((x - xStar - sweEigValNeg uStar etaStar * (tStar - t)) /
            ((3 / 2 : ℝ) * (tStar - t) ^ (3 / 2 : ℝ))) := by
  simp [sweSimilaritySolution, similaritySolution_apply]

/-- Water height component `η(x, t)` of `sweSimilaritySolution`. -/
@[simp, grind =]
theorem sweSimilaritySolution_one (uStar etaStar K xStar tStar x t : ℝ) :
    sweSimilaritySolution uStar etaStar K xStar tStar x t 1 =
      etaStar + Real.sqrt etaStar * (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K
          ((x - xStar - sweEigValNeg uStar etaStar * (tStar - t)) /
            ((3 / 2 : ℝ) * (tStar - t) ^ (3 / 2 : ℝ))) := by
  simp [sweSimilaritySolution, similaritySolution_apply]
  ring

/-- Mirror-symmetric shock pair: reflecting `sweSimilaritySolution` at `(xStar, uStar, etaStar)`
along `e^(-)` via `sweMirror` yields the similarity solution at `(1 - xStar, -uStar, etaStar)`
along `e^(+)` with eigenvalue `sweEigValPos (-uStar) etaStar`. -/
theorem sweMirror_sweSimilaritySolution {uStar etaStar K xStar tStar x t : ℝ} (hK : 0 < K) :
    sweMirror (fun p ↦ sweSimilaritySolution uStar etaStar K xStar tStar p.1 p.2) (x, t) =
      similaritySolution ![-uStar, etaStar] (sweRightEigPos etaStar)
        (sweEigValPos (-uStar) etaStar) (3 / 2) K (1 - xStar) tStar x t := by
  have harg :
      ((1 - x) - xStar - sweEigValNeg uStar etaStar * (tStar - t)) /
          ((3 / 2 : ℝ) * (tStar - t) ^ (3 / 2 : ℝ)) =
        -((x - (1 - xStar) - sweEigValPos (-uStar) etaStar * (tStar - t)) /
          ((3 / 2 : ℝ) * (tStar - t) ^ (3 / 2 : ℝ))) := by
    simp only [sweEigValNeg_apply, sweEigValPos_apply]
    ring
  ext i
  fin_cases i
  · change -sweSimilaritySolution uStar etaStar K xStar tStar (1 - x) t 0 =
      similaritySolution ![-uStar, etaStar] (sweRightEigPos etaStar)
        (sweEigValPos (-uStar) etaStar) (3 / 2) K (1 - xStar) tStar x t 0
    rw [sweSimilaritySolution_zero, similaritySolution_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      sweRightEigPos_apply]
    rw [harg, cubicProfile_neg hK]
    ring
  · change sweSimilaritySolution uStar etaStar K xStar tStar (1 - x) t 1 =
      similaritySolution ![-uStar, etaStar] (sweRightEigPos etaStar)
        (sweEigValPos (-uStar) etaStar) (3 / 2) K (1 - xStar) tStar x t 1
    rw [sweSimilaritySolution_one, similaritySolution_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, sweRightEigPos_apply]
    rw [harg, cubicProfile_neg hK]
    ring

/-- First-derivative blowup law for `u`: `sup_x |∂_x u(x, t)| = 2 / (3 * (tStar - t))`. -/
theorem sSup_range_abs_deriv_sweSimilaritySolution_zero
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 0) x|) =
      2 / (3 * (tStar - t)) := by
  simp_rw [sweSimilaritySolution_def]
  rw [sSup_range_abs_deriv_similaritySolution_comp ht (by norm_num : (3 / 2 : ℝ) ≠ 0) hK 0]
  simp [sweRightEigNeg_apply]
  norm_num [div_eq_mul_inv]
  ring

/-- First-derivative blowup law for `η`:
`sup_x |∂_x η(x, t)| = (2 / (3 * (tStar - t))) * √η_*`. -/
theorem sSup_range_abs_deriv_sweSimilaritySolution_one
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |deriv (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 1) x|) =
      (2 / (3 * (tStar - t))) * Real.sqrt etaStar := by
  simp_rw [sweSimilaritySolution_def]
  rw [sSup_range_abs_deriv_similaritySolution_comp ht (by norm_num : (3 / 2 : ℝ) ≠ 0) hK 1]
  simp [sweRightEigNeg_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg etaStar)]
  norm_num [div_eq_mul_inv]
  ring

/-- Coupled first-derivative blowup law
`(sup_x |∂_x u|, sup_x |∂_x η|) = (2 / (3 * (t_* - t))) (1, √η_*)`. -/
theorem swe_firstDeriv_blowup_pair
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    (sSup (Set.range fun x ↦
        |deriv (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 0) x|),
      sSup (Set.range fun x ↦
        |deriv (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 1) x|)) =
      (2 / (3 * (tStar - t)), (2 / (3 * (tStar - t))) * Real.sqrt etaStar) :=
  Prod.ext (sSup_range_abs_deriv_sweSimilaritySolution_zero ht hK)
    (sSup_range_abs_deriv_sweSimilaritySolution_one ht hK)

/-- Second-derivative blowup law for `u` (with `Real.sqrt K`). -/
theorem sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_zero
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 0) x|) =
      ((25 * Real.sqrt 15 / 243) * Real.sqrt K) / (tStar - t) ^ (5 / 2 : ℝ) := by
  simp_rw [sweSimilaritySolution_def]
  rw [sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht
    (by norm_num : (3 / 2 : ℝ) ≠ 0) hK 0]
  simp [sweRightEigNeg_apply]
  norm_num [div_eq_mul_inv]
  ring

/-- Second-derivative blowup law for `u` (with `K ^ (1 / 2 : ℝ)`). -/
theorem sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_zero_rpow
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 0) x|) =
      (1 / (tStar - t) ^ (5 / 2 : ℝ)) * (25 * Real.sqrt 15 / 243) * K ^ (1 / 2 : ℝ) := by
  rw [sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_zero ht hK, Real.sqrt_eq_rpow K]
  ring

/-- Second-derivative blowup law for `η` (with `Real.sqrt K`). -/
theorem sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_one
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 1) x|) =
      (((25 * Real.sqrt 15 / 243) * Real.sqrt K) / (tStar - t) ^ (5 / 2 : ℝ)) *
        Real.sqrt etaStar := by
  simp_rw [sweSimilaritySolution_def]
  rw [sSup_range_abs_iteratedDeriv_two_similaritySolution_comp ht
    (by norm_num : (3 / 2 : ℝ) ≠ 0) hK 1]
  simp [sweRightEigNeg_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg etaStar)]
  norm_num [div_eq_mul_inv]
  ring

/-- Second-derivative blowup law for `η` (with `K ^ (1 / 2 : ℝ)`). -/
theorem sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_one_rpow
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    sSup
      (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 1) x|) =
      (1 / (tStar - t) ^ (5 / 2 : ℝ)) * (25 * Real.sqrt 15 / 243) * K ^ (1 / 2 : ℝ) *
        Real.sqrt etaStar := by
  rw [sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_one ht hK, Real.sqrt_eq_rpow K]
  ring

/-- Coupled second-derivative blowup law for `(u, η)`. -/
theorem swe_secondDeriv_blowup_pair
    {uStar etaStar K xStar tStar t : ℝ} (ht : t < tStar) (hK : 0 < K) :
    (sSup (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 0) x|),
      sSup (Set.range fun x ↦
        |iteratedDeriv 2 (fun y ↦ sweSimilaritySolution uStar etaStar K xStar tStar y t 1) x|)) =
      ((1 / (tStar - t) ^ (5 / 2 : ℝ)) * (25 * Real.sqrt 15 / 243) * K ^ (1 / 2 : ℝ),
        (1 / (tStar - t) ^ (5 / 2 : ℝ)) * (25 * Real.sqrt 15 / 243) * K ^ (1 / 2 : ℝ) *
          Real.sqrt etaStar) :=
  Prod.ext (sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_zero_rpow ht hK)
    (sSup_range_abs_iteratedDeriv_two_sweSimilaritySolution_one_rpow ht hK)

end SWESimilarityAndBlowup

/-! ### 6. Full-framework instantiation and joint intended-domain witness -/

section FullInstantiationAndWitness

/-- Full instantiation of the strictly hyperbolic similarity framework on the shallow water
system `sweMatrix` for arbitrary `uStar : ℝ`, `0 < etaStar`, `0 < K`, and `xStar, tStar, R : ℝ`.
-/
theorem swe_full_framework_instantiation
    (uStar : ℝ) {etaStar : ℝ} (hη : 0 < etaStar) {K : ℝ} (hK : 0 < K)
    (xStar tStar R : ℝ) :
    let u := sweDiagGL etaStar hη
    let d : Fin 2 → ℝ := ![sweEigValPos uStar etaStar, sweEigValNeg uStar etaStar]
    let fStar : Fin 2 → ℝ := ![uStar, etaStar]
    let e : Fin 2 → ℝ := sweRightEigNeg etaStar
    let eL : Fin 2 → ℝ := leftEigVec u 1
    let c : ℝ := similarityConstant sweMatrix fStar e eL
    let f_sim : ℝ × ℝ → Fin 2 → ℝ :=
      fun p ↦ sweSimilaritySolution uStar etaStar K xStar tStar p.1 p.2
    let f_corr : ℝ × ℝ → Fin 2 → ℝ :=
      fun p ↦ similaritySolution fStar e (d 1) c K xStar tStar p.1 p.2 +
        firstOrderCorrection u d 1 sweMatrix fStar e K xStar tStar p.1 p.2
    IsStrictlyHyperbolicMatrix (sweMatrix fStar) ∧
      c = 3 / 2 ∧
      IsSubstitutedExpansion sweMatrix fStar (d 1) e 0 (3 / 2) {p : ℝ × ℝ | 0 < p.2}
        (scaledBurgersG 0 c K) (firstOrderCorrectionShockFrame u d 1 sweMatrix fStar e K) ∧
      (∀ x t : ℝ, t < tStar →
        eL ⬝ᵥ
          (deriv (fun s ↦ f_sim (x, s)) t -
            sweMatrix (f_sim (x, t)) *ᵥ deriv (fun y ↦ f_sim (y, t)) x) = 0) ∧
      (∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧
        ∀ x t : ℝ, 0 < tStar - t → tStar - t ≤ τ₀ →
          |x - xStar - d 1 * (tStar - t)| ≤ R * |c| * (tStar - t) ^ (3 / 2 : ℝ) →
          ‖deriv (fun s ↦ f_corr (x, s)) t -
            sweMatrix (f_corr (x, t)) *ᵥ deriv (fun y ↦ f_corr (y, t)) x‖ ≤ C) ∧
      (∀ t : ℝ, t < tStar →
        ‖deriv (fun y ↦ f_corr (y, t)) (xStar + d 1 * (tStar - t))‖ =
          |c|⁻¹ * (tStar - t)⁻¹ * ‖e‖) ∧
      (∀ x t μ : ℝ, μ ≠ 0 →
        similaritySolution fStar (μ • e) (d 1) (μ * c) (μ ^ 2 * K) xStar tStar x t =
          f_sim (x, t)) := by
  intro u d fStar e eL c f_sim f_corr
  have hconj : (((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * sweMatrix fStar *
      (u : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal d :=
    sweDiagGL_conj uStar hη
  have hd : Function.Injective d := by
    intro a b hab
    have hs : 0 < Real.sqrt etaStar := Real.sqrt_pos.mpr hη
    fin_cases a <;> fin_cases b
    · rfl
    · change sweEigValPos uStar etaStar = sweEigValNeg uStar etaStar at hab
      simp only [sweEigValPos_apply, sweEigValNeg_apply] at hab
      linarith
    · change sweEigValNeg uStar etaStar = sweEigValPos uStar etaStar at hab
      simp only [sweEigValNeg_apply, sweEigValPos_apply] at hab
      linarith
    · rfl
  have he0 : e ≠ 0 := sweRightEigNeg_ne_zero etaStar
  have he : sweMatrix fStar *ᵥ e = d 1 • e := by
    simpa [d, fStar, e] using sweMatrix_mulVec_rightEigNeg (uStar := uStar) hη.le
  have hc_val : c = 3 / 2 := similarityConstant_sweMatrix_diagGL_one uStar hη
  have hc_ne : c ≠ 0 := by rw [hc_val]; norm_num
  have heL_dot : eL ⬝ᵥ e ≠ 0 := by
    have hα : (2 * Real.sqrt etaStar)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hη).ne')
    rw [show eL = (2 * Real.sqrt etaStar)⁻¹ • sweLeftEigNeg etaStar from
      leftEigVec_sweDiagGL_one etaStar hη, smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero hα (sweLeftEigNeg_dotProduct_rightEigNeg_ne_zero hη)
  have haff : ∀ v w : Fin 2 → ℝ,
      (sweMatrix (fStar + v) - sweMatrix fStar) *ᵥ w = quadraticFluxVector sweMatrix fStar v w :=
    fun v w ↦ sweMatrix_affine fStar v w
  have hM : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun v ↦ sweMatrix v i j) fStar :=
    fun i j ↦ contDiffAt_sweMatrix fStar 2 i j
  have hf_sim_eq : f_sim = fun p ↦ similaritySolution fStar e (d 1) c K xStar tStar p.1 p.2 := by
    ext p
    dsimp [f_sim, sweSimilaritySolution_def, fStar, e, d]
    rw [hc_val]
  refine ⟨isStrictlyHyperbolicMatrix_sweMatrix uStar hη, hc_val,
    substitutedExpansion_exact_with_correction hconj hd he0 he hK hc_ne,
    fun x t ht ↦ ?_,
    similaritySolution_corrected_pde_residual_bound hconj hd he0 he hK hc_ne hM,
    fun t ht ↦ similaritySolution_spatial_deriv_blowup ht hK hc_ne,
    fun x t μ hμ ↦ ?_⟩
  · rw [hf_sim_eq]
    exact similaritySolution_leftEigVec_residual_affine_eq_zero ht hK he heL_dot hc_ne haff
  · rw [hf_sim_eq]
    exact similaritySolution_scale_invariant fStar e (d 1) c K xStar tStar x t μ hK hμ

/-- Concrete joint non-vacuity certificate at the benchmark shallow water parameters
`uStar = 0`, `etaStar = 1`, `K = 14 / 100`, `xStar = 663 / 1000`, `tStar = 196 / 1000`, `R = 1`.
-/
theorem swe_concrete_shock_witness :
    let u := sweDiagGL 1 zero_lt_one
    let d : Fin 2 → ℝ := ![sweEigValPos 0 1, sweEigValNeg 0 1]
    let fStar : Fin 2 → ℝ := ![0, 1]
    let e : Fin 2 → ℝ := sweRightEigNeg 1
    let eL : Fin 2 → ℝ := leftEigVec u 1
    let c : ℝ := similarityConstant sweMatrix fStar e eL
    let f_sim : ℝ × ℝ → Fin 2 → ℝ :=
      fun p ↦ sweSimilaritySolution 0 1 (14 / 100) (663 / 1000) (196 / 1000) p.1 p.2
    let f_corr : ℝ × ℝ → Fin 2 → ℝ :=
      fun p ↦ similaritySolution fStar e (d 1) c (14 / 100) (663 / 1000) (196 / 1000) p.1 p.2 +
        firstOrderCorrection u d 1 sweMatrix fStar e (14 / 100) (663 / 1000) (196 / 1000) p.1 p.2
    IsStrictlyHyperbolicMatrix (sweMatrix fStar) ∧
      sweEigValNeg 0 1 = -1 ∧
      sweEigValPos 0 1 = 1 ∧
      sweRightEigNeg 1 = ![1, 1] ∧
      sweLeftEigNeg 1 = ![1, 1] ∧
      c = 3 / 2 ∧
      IsSubstitutedExpansion sweMatrix fStar (d 1) e 0 (3 / 2) {p : ℝ × ℝ | 0 < p.2}
        (scaledBurgersG 0 c (14 / 100))
        (firstOrderCorrectionShockFrame u d 1 sweMatrix fStar e (14 / 100)) ∧
      (∀ x t : ℝ, t < 196 / 1000 →
        eL ⬝ᵥ
          (deriv (fun s ↦ f_sim (x, s)) t -
            sweMatrix (f_sim (x, t)) *ᵥ deriv (fun y ↦ f_sim (y, t)) x) = 0) ∧
      (∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧
        ∀ x t : ℝ, 0 < 196 / 1000 - t → 196 / 1000 - t ≤ τ₀ →
          |x - 663 / 1000 - d 1 * (196 / 1000 - t)| ≤
            1 * |c| * (196 / 1000 - t) ^ (3 / 2 : ℝ) →
          ‖deriv (fun s ↦ f_corr (x, s)) t -
            sweMatrix (f_corr (x, t)) *ᵥ deriv (fun y ↦ f_corr (y, t)) x‖ ≤ C) ∧
      (∀ t : ℝ, t < 196 / 1000 →
        ‖deriv (fun y ↦ f_corr (y, t)) (663 / 1000 + d 1 * (196 / 1000 - t))‖ =
          |c|⁻¹ * (196 / 1000 - t)⁻¹ * ‖e‖) ∧
      (∀ x t μ : ℝ, μ ≠ 0 →
        similaritySolution fStar (μ • e) (d 1) (μ * c) (μ ^ 2 * (14 / 100))
          (663 / 1000) (196 / 1000) x t = f_sim (x, t)) ∧
      sweInitialCond (0 + 1) = sweInitialCond 0 ∧
      ![-sweInitialCond (1 - 663 / 1000) 0, sweInitialCond (1 - 663 / 1000) 1] =
        sweInitialCond (663 / 1000) := by
  obtain ⟨hsh, hc, hsub, hres, hbd, hbl, hinv⟩ :=
    swe_full_framework_instantiation 0 zero_lt_one (by norm_num : (0 : ℝ) < 14 / 100)
      (663 / 1000) (196 / 1000) 1
  refine ⟨hsh, ?_, ?_, ?_, ?_, hc, hsub, hres, hbd, hbl, hinv,
    sweInitialCond_periodic 0, sweInitialCond_mirror (663 / 1000)⟩
  · simp
  · simp
  · simp
  · simp

end FullInstantiationAndWitness

end Papers.arxiv_2511_00672

end

end
