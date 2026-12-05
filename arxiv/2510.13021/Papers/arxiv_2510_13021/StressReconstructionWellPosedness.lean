module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.StressReconstructionFluxes

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Local $\mathbb{RT}_0 \times \mathbb{P}^0$ Mixed Stress Reconstruction and Well-Posedness

This module formalizes in Lean with standard axioms the mixed finite-element stress reconstruction
problem on a strictly positively convex polygonal cell $c \in \mathcal{M}$ and its kernel
coercivity, discrete inf-sup theory, and saddle-point well-posedness for Frédéric Marazzato and
Shankar Venkataramani, *Computation of stresses in jammed packings modeled with Tresca friction*
(`arXiv:2510.13021`): multiplier space `CellP0Space n` ($Q := \mathbb{P}^0(\mathcal{M}_c)$) with
$L^2(c)$ norm `l2CellP0Norm`, skew embedding `skewEmbed`, bilinear forms `reconFormA` and
`reconFormB` with exact quadrature formulas, mixed problem `IsReconstructionSolution`, constant
symmetric stress exactness, unconditional $H(\mathrm{div}; c)^2$ kernel coercivity and stress
uniqueness on all convex $n$-gons, discrete inf-sup equivalences (`IsInfSupNondegenerate`), and
unconditional well-posedness whenever `Odd n ∨ n = 4`.

## Main declarations

* `Papers.arxiv_2510_13021.CellP0Space`, `Papers.arxiv_2510_13021.evalCellP0`,
  `Papers.arxiv_2510_13021.l2CellP0Norm`, `Papers.arxiv_2510_13021.skewEmbed`,
  `Papers.arxiv_2510_13021.reconFormA`, `Papers.arxiv_2510_13021.reconFormB`,
  `Papers.arxiv_2510_13021.IsReconstructionSolution`, `Papers.arxiv_2510_13021.constBrokenRT0`,
  `Papers.arxiv_2510_13021.isReconstructionSolution_constSymm`.
* `Papers.arxiv_2510_13021.reconFormA_eq_zero_of_mem_kernel`,
  `Papers.arxiv_2510_13021.reconstructionSolution_stress_unique`,
  `Papers.arxiv_2510_13021.exists_kernel_coercivity_reconFormA`.
* `Papers.arxiv_2510_13021.zeroFluxSkewVec`, `Papers.arxiv_2510_13021.reconFormB_zeroFlux_eq`,
  `Papers.arxiv_2510_13021.reconFormB_dirichletLift_eq`,
  `Papers.arxiv_2510_13021.IsInfSupNondegenerate`,
  `Papers.arxiv_2510_13021.isInfSupNondegenerate_iff_exists_pos_infSup`,
  `Papers.arxiv_2510_13021.existsUnique_isReconstructionSolution_iff`,
  `Papers.arxiv_2510_13021.existsUnique_isReconstructionSolution_of_odd_or_four`.

## Source correspondence

* `arxiv.tex`, Section 3.1–3.2 (lines 543–659):
  multiplier space $Q = \mathbb{P}^0(\mathcal{M}_c)$, bilinear forms $a(\sigma, \tau)$ and
  $b(\sigma, q)$, mixed problem `\label{eq:reconstruction}`, and Proposition `\label{th:recon}`.

## Formalization Notes

In `\label{th:recon}` (`arxiv.tex`, lines 641–648), kernel
coercivity of $a$ and uniqueness of $\sigma$ hold unconditionally on every convex $n$-gon, whereas
surjectivity of the $n$ skew-symmetry functionals on $\mathfrak{V}_0$ holds iff
`IsInfSupNondegenerate` holds; this is unconditional whenever `Odd n ∨ n = 4`
(`existsUnique_isReconstructionSolution_of_odd_or_four`), while symmetric even polygons with
$n \ge 6$ can admit a 1D alternating multiplier kernel (`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_13021

open EuclideanGeometry FiniteElement MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Multiplier Space $Q = \mathbb{P}^0(\mathcal{M}_c)$, Skew Embedding, and Bilinear Forms -/

section MixedFormulation

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def planarAffineFn (c₀ a₀ a₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := c₀ + a₀ * (x.ofLp 0 - x₀.ofLp 0) + a₁ * (x.ofLp 1 - x₀.ofLp 1)
  linear := { toFun := fun v ↦ a₀ * v.ofLp 0 + a₁ * v.ofLp 1
              map_add' := fun _ _ ↦ by simp only [WithLp.ofLp_add, Pi.add_apply]; ring
              map_smul' := fun _ _ ↦ by
                simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' _ _ := by
    simp only [vadd_eq_add, WithLp.ofLp_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring

/-- Piecewise-constant Lagrange multiplier space $Q := \mathbb{P}^0(\mathcal{M}_c)$. -/
abbrev CellP0Space (n : ℕ) : Type := Fin n → ℝ

/-- Skew-symmetric $2 \times 2$ matrix embedding `!![0, s; -s, 0]`. -/
def skewEmbed (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, s; -s, 0]

/-- Definitional unfolding of `skewEmbed`. -/
theorem skewEmbed_def (s : ℝ) : skewEmbed s = !![0, s; -s, 0] := rfl

private lemma frobenius_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = ∑ r : Fin 2, ∑ c : Fin 2, (A r c) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ r : Fin 2, ∑ c : Fin 2, ‖A r c‖ ^ (2 : ℝ)) =
      ∑ r : Fin 2, ∑ c : Fin 2, (A r c) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact Frobenius norm identity $\|j(s)\|_F = \sqrt{2}\, |s|$. -/
theorem norm_skewEmbed (s : ℝ) : ‖skewEmbed s‖ = Real.sqrt 2 * |s| := by
  have hsq : ‖skewEmbed s‖ ^ 2 = (Real.sqrt 2 * |s|) ^ 2 := by
    rw [frobenius_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [skewEmbed, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Frobenius pairing `trace (Aᵀ * skewEmbed s)` equals `s * (A 0 1 - A 1 0)`. -/
theorem trace_transpose_mul_skewEmbed (A : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    Matrix.trace (Aᵀ * skewEmbed s) = s * (A 0 1 - A 1 0) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
    skewEmbed, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

variable {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}

/-- Pointwise evaluation on $\mathbb{R}^2$ of a piecewise-constant multiplier `q`. -/
def evalCellP0 (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by
    classical
    exact if hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior then
      q hx.choose else 0

/-- Exact evaluation of `evalCellP0` on `interior (fanCellTriangle hpoly hxc i).closedInterior`. -/
theorem evalCellP0_of_mem_interior (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) {i : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    evalCellP0 hpoly hxc q x = q i := by
  classical rw [evalCellP0]; split_ifs with hex
  · congr; by_contra hne
    exact Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hne) hex.choose_spec hx
  · exact (hex ⟨i, hx⟩).elim

@[simp]
theorem evalCellP0_zero (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : evalCellP0 hpoly hxc (0 : CellP0Space n) = 0 := by
  ext x; classical simp only [evalCellP0, Pi.zero_apply]; split_ifs <;> rfl

private lemma setIntegral_hull_piecewise_interior
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : ∀ i : Fin n, Continuous (g i))
    (hF_in : ∀ (i : Fin n) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior → F x = g i x)
    (hF_out : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin n, x ∉ interior (fanCellTriangle hpoly hxc i).closedInterior) → F x = 0) :
    ∫ x in poly.hull ℝ, F x =
      ∑ i : Fin n, ∫ x in (fanCellTriangle hpoly hxc i).closedInterior, g i x := by
  let T := fanCellTriangle hpoly hxc
  have hF_ind : F = fun x ↦ ∑ i : Fin n, (interior (T i).closedInterior).indicator (g i) x := by
    ext x; by_cases hx : ∃ i : Fin n, x ∈ interior (T i).closedInterior
    · obtain ⟨i, hxi⟩ := hx
      rw [hF_in i hxi, Finset.sum_eq_single i
        (fun j _ hji ↦ indicator_of_notMem (fun hxj ↦
          Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hji) hxj hxi) _)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), indicator_of_mem hxi]
    · push Not at hx; rw [hF_out x hx]
      exact (Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hx i) _).symm
  have hF_int : IntegrableOn F (poly.hull ℝ) volume := by
    rw [hF_ind]; exact (integrable_and_integral_finset_sum Finset.univ fun i _ ↦
      (integrable_indicator_iff isOpen_interior.measurableSet).mpr <|
        ((hg i).continuousOn.integrableOn_compact
          (isCompact_closedInterior (T i))).mono_set interior_subset).1.integrableOn
  rw [setIntegral_hull_eq_sum_fanCellTriangle hpoly hxc hF_int]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i)),
    setIntegral_congr_fun isOpen_interior.measurableSet (fun x hx ↦ hF_in i hx),
    setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i))]

/-- Squared $L^2(c)$ norm $\int_c |q(x)|^2\,dx$ on `CellP0Space n`. -/
def l2CellP0NormSq (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) : ℝ :=
  ∫ x in poly.hull ℝ, (evalCellP0 hpoly hxc q x) ^ 2

/-- Definitional unfolding of `l2CellP0NormSq`. -/
theorem l2CellP0NormSq_def (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) :
    l2CellP0NormSq hpoly hxc q = ∫ x in poly.hull ℝ, (evalCellP0 hpoly hxc q x) ^ 2 := rfl

/-- Continuum $L^2(c)$ norm $\sqrt{\int_c |q(x)|^2\,dx}$ on `CellP0Space n`. -/
def l2CellP0Norm (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) : ℝ :=
  Real.sqrt (l2CellP0NormSq hpoly hxc q)

/-- Definitional unfolding of `l2CellP0Norm`. -/
theorem l2CellP0Norm_def (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) :
    l2CellP0Norm hpoly hxc q = Real.sqrt (l2CellP0NormSq hpoly hxc q) := rfl

/-- Nonnegativity of `l2CellP0NormSq`. -/
theorem l2CellP0NormSq_nonneg (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) : 0 ≤ l2CellP0NormSq hpoly hxc q :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `l2CellP0Norm`. -/
theorem l2CellP0Norm_nonneg (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) : 0 ≤ l2CellP0Norm hpoly hxc q :=
  Real.sqrt_nonneg _

/-- Exact elementwise sum formula $\|q\|_{L^2(c)}^2 = \sum_{i} |T_i|\, q_i^2$. -/
theorem l2CellP0NormSq_eq_sum (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (q : CellP0Space n) :
    l2CellP0NormSq hpoly hxc q =
      ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior * (q i) ^ 2 := by
  rw [l2CellP0NormSq_def, setIntegral_hull_piecewise_interior hpoly hxc _
    (fun i _ ↦ (q i) ^ 2) (fun _ ↦ continuous_const)
    (fun i _ hx ↦ by rw [evalCellP0_of_mem_interior hpoly hxc q hx])
    (fun x hx ↦ by
      classical
      have hne : ¬∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior :=
        fun ⟨i, hi⟩ ↦ hx i hi
      simp [evalCellP0, hne])]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [setIntegral_const, smul_eq_mul]

/-- Positive definiteness of `l2CellP0Norm` on `CellP0Space n`. -/
@[simp]
theorem l2CellP0Norm_eq_zero_iff (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) {q : CellP0Space n} :
    l2CellP0Norm hpoly hxc q = 0 ↔ q = 0 := by
  rw [l2CellP0Norm_def, Real.sqrt_eq_zero (l2CellP0NormSq_nonneg hpoly hxc q),
    l2CellP0NormSq_eq_sum]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i; have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc j).le
      (sq_nonneg _)).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left
    (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc i).ne')

/-- Least-squares divergence bilinear form
$a(\sigma, \tau) := \int_c \langle \mathrm{div}(\sigma), \mathrm{div}(\tau) \rangle\,dx$. -/
def reconFormA (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ τ : BrokenCellRT0 n) : ℝ :=
  ∫ x in poly.hull ℝ, ⟪divCellRT0 hpoly hxc σ x, divCellRT0 hpoly hxc τ x⟫_ℝ

/-- Definitional unfolding of `reconFormA`. -/
theorem reconFormA_def (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc σ τ =
      ∫ x in poly.hull ℝ, ⟪divCellRT0 hpoly hxc σ x, divCellRT0 hpoly hxc τ x⟫_ℝ := rfl

/-- Weak symmetry-constraint bilinear form
$b(\sigma, q) := \int_c \mathrm{tr}(\sigma(x)^{\mathsf{T}} j(q(x)))\,dx$. -/
def reconFormB (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ : BrokenCellRT0 n) (q : CellP0Space n) : ℝ :=
  ∫ x in poly.hull ℝ,
    Matrix.trace ((evalCellRT0 hpoly hxc σ x)ᵀ * skewEmbed (evalCellP0 hpoly hxc q x))

/-- Definitional unfolding of `reconFormB`. -/
theorem reconFormB_def (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc σ q = ∫ x in poly.hull ℝ,
      Matrix.trace ((evalCellRT0 hpoly hxc σ x)ᵀ * skewEmbed (evalCellP0 hpoly hxc q x)) := rfl

private lemma evalCellRT0_of_not_exists (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) {x : EuclideanSpace ℝ (Fin 2)}
    (hne : ¬∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    evalCellRT0 hpoly hxc τ x = 0 := by
  classical
  change (if hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior then
    (τ hx.choose).eval (simplexBarycenter (fanCellTriangle hpoly hxc hx.choose)) x else 0) = 0
  exact dite_eq_right_iff.mpr fun hx ↦ (hne hx).elim

private lemma divCellRT0_of_not_exists (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) {x : EuclideanSpace ℝ (Fin 2)}
    (hne : ¬∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    divCellRT0 hpoly hxc τ x = 0 := by
  classical
  change (if hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior then
    WithLp.toLp 2 (τ hx.choose).rowDiv else 0) = 0
  exact dite_eq_right_iff.mpr fun hx ↦ (hne hx).elim

/-- Exact elementwise quadrature formula for `reconFormA`. -/
theorem reconFormA_eq_sum (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc σ τ =
      ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior *
        ⟪WithLp.toLp 2 (σ i).rowDiv, WithLp.toLp 2 (τ i).rowDiv⟫_ℝ := by
  rw [reconFormA_def, setIntegral_hull_piecewise_interior hpoly hxc _
    (fun i _ ↦ ⟪WithLp.toLp 2 (σ i).rowDiv, WithLp.toLp 2 (τ i).rowDiv⟫_ℝ)
    (fun _ ↦ continuous_const)
    (fun i _ hx ↦ by
      rw [divCellRT0_of_mem_interior hpoly hxc σ hx, divCellRT0_of_mem_interior hpoly hxc τ hx])
    (fun x hx ↦ by
      rw [divCellRT0_of_not_exists hpoly hxc σ (fun ⟨i, hi⟩ ↦ hx i hi), inner_zero_left])]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [setIntegral_const, smul_eq_mul]

/-- Exact barycenter quadrature formula for `reconFormB`. -/
theorem reconFormB_eq_sum (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc σ q =
      ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior * q i *
        ((σ i).constPart 0 1 - (σ i).constPart 1 0) := by
  let fAff : Fin n → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) := fun i ↦
    planarAffineFn (q i * ((σ i).constPart 0 1 - (σ i).constPart 1 0))
      (-(q i * (σ i).linearCoeff 1)) (q i * (σ i).linearCoeff 0)
      (simplexBarycenter (fanCellTriangle hpoly hxc i))
  have hf_val : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin 2)), fAff i x =
      q i * (((σ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) x) 0 1 -
        ((σ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) x) 1 0) := fun i x ↦ by
    change q i * ((σ i).constPart 0 1 - (σ i).constPart 1 0) + _ + _ = _
    simp only [LocalMatrixRT0.eval_apply]; ring
  rw [reconFormB_def, setIntegral_hull_piecewise_interior hpoly hxc _
    (fun i x ↦ fAff i x) (fun i ↦ (fAff i).continuous_of_finiteDimensional)
    (fun i _ hx ↦ by
      rw [evalCellRT0_of_mem_interior hpoly hxc σ hx, evalCellP0_of_mem_interior hpoly hxc q hx,
        trace_transpose_mul_skewEmbed, hf_val])
    (fun x hx ↦ by rw [evalCellRT0_of_not_exists hpoly hxc σ (fun ⟨i, hi⟩ ↦ hx i hi)]; simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_closedInterior_affineMap_eq_mul_centroid _ (fAff i), ← simplexBarycenter_def,
    hf_val, LocalMatrixRT0.eval_self]; ring

private lemma reconFormA_add_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ₁ σ₂ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc (σ₁ + σ₂) τ = reconFormA hpoly hxc σ₁ τ + reconFormA hpoly hxc σ₂ τ := by
  simp only [reconFormA_eq_sum, Pi.add_apply, LocalMatrixRT0.rowDiv_add, WithLp.toLp_add,
    inner_add_left, mul_add, Finset.sum_add_distrib]
private lemma reconFormA_sub_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ₁ σ₂ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc (σ₁ - σ₂) τ = reconFormA hpoly hxc σ₁ τ - reconFormA hpoly hxc σ₂ τ := by
  simp only [reconFormA_eq_sum, Pi.sub_apply, LocalMatrixRT0.rowDiv_sub, WithLp.toLp_sub,
    inner_sub_left, mul_sub, Finset.sum_sub_distrib]
private lemma reconFormA_smul_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (σ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc (c • σ) τ = c * reconFormA hpoly hxc σ τ := by
  simp only [reconFormA_eq_sum, Pi.smul_apply, LocalMatrixRT0.rowDiv_smul, WithLp.toLp_smul,
    real_inner_smul_left, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormA_add_right (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ τ₁ τ₂ : BrokenCellRT0 n) :
    reconFormA hpoly hxc σ (τ₁ + τ₂) = reconFormA hpoly hxc σ τ₁ + reconFormA hpoly hxc σ τ₂ := by
  simp only [reconFormA_eq_sum, Pi.add_apply, LocalMatrixRT0.rowDiv_add, WithLp.toLp_add,
    inner_add_right, mul_add, Finset.sum_add_distrib]
private lemma reconFormA_smul_right (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (σ τ : BrokenCellRT0 n) :
    reconFormA hpoly hxc σ (c • τ) = c * reconFormA hpoly hxc σ τ := by
  simp only [reconFormA_eq_sum, Pi.smul_apply, LocalMatrixRT0.rowDiv_smul, WithLp.toLp_smul,
    real_inner_smul_right, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_add_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ₁ σ₂ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc (σ₁ + σ₂) q = reconFormB hpoly hxc σ₁ q + reconFormB hpoly hxc σ₂ q := by
  simp only [reconFormB_eq_sum, Pi.add_apply, LocalMatrixRT0.add_constPart, Matrix.add_apply,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_sub_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ₁ σ₂ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc (σ₁ - σ₂) q = reconFormB hpoly hxc σ₁ q - reconFormB hpoly hxc σ₂ q := by
  simp only [reconFormB_eq_sum, Pi.sub_apply, LocalMatrixRT0.sub_constPart, Matrix.sub_apply,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_smul_left (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (σ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc (c • σ) q = c * reconFormB hpoly hxc σ q := by
  simp only [reconFormB_eq_sum, Pi.smul_apply, LocalMatrixRT0.smul_constPart, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_add_right (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ : BrokenCellRT0 n) (q₁ q₂ : CellP0Space n) :
    reconFormB hpoly hxc σ (q₁ + q₂) = reconFormB hpoly hxc σ q₁ + reconFormB hpoly hxc σ q₂ := by
  simp only [reconFormB_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_sub_right (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (σ : BrokenCellRT0 n) (q₁ q₂ : CellP0Space n) :
    reconFormB hpoly hxc σ (q₁ - q₂) = reconFormB hpoly hxc σ q₁ - reconFormB hpoly hxc σ q₂ := by
  simp only [reconFormB_eq_sum, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma reconFormB_smul_right (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (σ : BrokenCellRT0 n) (q : CellP0Space n) :
    reconFormB hpoly hxc σ (c • q) = c * reconFormB hpoly hxc σ q := by
  simp only [reconFormB_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mixed variational stress reconstruction solution predicate on a convex polygonal cell:
$(\sigma, p) \in \mathfrak{V}_D \times Q$ satisfies $a(\sigma, \tau) + b(\tau, p) = 0$ for all
$\tau \in \mathfrak{V}_0$ and $b(\sigma, q) = 0$ for all $q \in Q$. -/
def IsReconstructionSolution (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (bdryData : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : BrokenCellRT0 n) (p : CellP0Space n) : Prop :=
  σ ∈ cellRT0DirichletSet hpoly hxc bdryData ∧
    (∀ τ ∈ CellRT0ZeroSpace hpoly hxc, reconFormA hpoly hxc σ τ + reconFormB hpoly hxc τ p = 0) ∧
    (∀ q : CellP0Space n, reconFormB hpoly hxc σ q = 0)

/-- Equivalence unfolding of `IsReconstructionSolution`. -/
@[simp, grind =]
theorem isReconstructionSolution_iff (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (bdryData : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : BrokenCellRT0 n) (p : CellP0Space n) :
    IsReconstructionSolution hpoly hxc bdryData σ p ↔
      σ ∈ cellRT0DirichletSet hpoly hxc bdryData ∧
        (∀ τ ∈ CellRT0ZeroSpace hpoly hxc,
          reconFormA hpoly hxc σ τ + reconFormB hpoly hxc τ p = 0) ∧
        (∀ q : CellP0Space n, reconFormB hpoly hxc σ q = 0) := Iff.rfl

end MixedFormulation

/-! ### 2. Constant Symmetric Stress Exactness -/

section ConstantSymmetricExactness

/-- Constant matrix embedded as a divergence-free element of `BrokenCellRT0 n`. -/
def constBrokenRT0 (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) : BrokenCellRT0 n :=
  fun _ ↦ { constPart := S, linearCoeff := 0 }

/-- Definitional unfolding of `constBrokenRT0`. -/
theorem constBrokenRT0_def (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    constBrokenRT0 n S = fun _ ↦ { constPart := S, linearCoeff := 0 } := rfl

@[simp, grind =]
theorem constBrokenRT0_constPart (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin n) :
    (constBrokenRT0 n S i).constPart = S := rfl

@[simp, grind =]
theorem constBrokenRT0_linearCoeff (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin n) :
    (constBrokenRT0 n S i).linearCoeff = 0 := rfl

variable {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}

/-- Any constant matrix field `constBrokenRT0 n S` belongs to `cellRT0DirichletSet` for its exact
outward normal boundary tractions `S · n_{c,i}`. -/
theorem constBrokenRT0_mem_cellRT0DirichletSet
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    constBrokenRT0 n S ∈ cellRT0DirichletSet hpoly hxc
      (fun i ↦ WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal poly i).ofLp)) := by
  rw [mem_cellRT0DirichletSet_iff, mem_cellRT0Space_iff]
  exact ⟨fun _ ↦ by ext; simp [constBrokenRT0], fun _ ↦ by ext; simp [constBrokenRT0]⟩

/-- Pointwise row-wise divergence of `constBrokenRT0 n S` vanishes identically. -/
@[simp]
theorem divCellRT0_constBrokenRT0 (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    divCellRT0 hpoly hxc (constBrokenRT0 n S) = 0 := by
  ext x r; by_cases hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior
  · obtain ⟨i, hi⟩ := hx; rw [divCellRT0_of_mem_interior hpoly hxc _ hi]; simp [constBrokenRT0]
  · rw [divCellRT0_of_not_exists hpoly hxc _ hx]; rfl

/-- On every open fan triangle interior, `evalCellRT0` of `constBrokenRT0 n S` equals `S`. -/
theorem evalCellRT0_constBrokenRT0_of_mem_interior
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (S : Matrix (Fin 2) (Fin 2) ℝ) {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    evalCellRT0 hpoly hxc (constBrokenRT0 n S) x = S := by
  rw [evalCellRT0_of_mem_interior hpoly hxc _ hx]; ext; simp [constBrokenRT0]

/-- **Constant Symmetric Stress Exactness**: for every symmetric $2 \times 2$ stress tensor `S`,
`(constBrokenRT0 n S, 0)` solves `IsReconstructionSolution` for `i ↦ S · n_{c,i}`. -/
theorem isReconstructionSolution_constSymm
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    IsReconstructionSolution hpoly hxc
      (fun i ↦ WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal poly i).ofLp))
      (constBrokenRT0 n S) 0 := by
  refine ⟨constBrokenRT0_mem_cellRT0DirichletSet hpoly hxc S, fun _ _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [reconFormA_eq_sum, reconFormB_eq_sum, constBrokenRT0, LocalMatrixRT0.rowDiv_def]
  · have hsymm : S 0 1 - S 1 0 = 0 := by linarith [hS.apply 0 1]
    simp [reconFormB_eq_sum, constBrokenRT0, hsymm]

end ConstantSymmetricExactness

/-! ### 3. Unconditional Kernel Coercivity and Stress Uniqueness on All Convex $n$-Gons -/

section KernelCoercivity

variable {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}

private lemma measureReal_fanCellTriangle_eq_volume
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (i : Fin n) : volume.real (fanCellTriangle hpoly hxc i).closedInterior =
      (fanCellTriangle hpoly hxc i).volume := by
  rw [measureReal_fanCellTriangle_closedInterior, fanCellTriangle_volume]

private lemma finRotate_iterate_zero_eq [NeZero n] (i : Fin n) : (finRotate n)^[i.1] 0 = i := by
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]

private lemma finRotate_iterate_full [NeZero n] : (finRotate n)^[n] 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change (finRotate (m + 1))^[((Fin.last m).1 + 1)] 0 = 0
  rw [Function.iterate_succ_apply', finRotate_iterate_zero_eq (Fin.last m), finRotate_last]

private lemma fanTriangleRT0OfFluxes_linearCoeff
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (i : Fin n) (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).linearCoeff =
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ •
        (poly.edgeLength i • h_i.ofLp + Φ_right.ofLp + -Φ_left.ofLp) := rfl

private lemma fanTriangleRT0OfFluxes_constPart_apply
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (i : Fin n) (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) (r c : Fin 2) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).constPart r c =
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        ((poly.edgeLength i • h_i.ofLp) r *
           ((simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp c - xc.ofLp c) +
         Φ_right.ofLp r *
           ((simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp c - (poly i).ofLp c) +
         (-Φ_left.ofLp) r * ((simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp c -
           (poly (finRotate n i)).ofLp c)) := rfl

/-- Exact row-wise divergence of `fanTriangleRT0OfFluxes` in terms of triangle boundary fluxes. -/
theorem rowDiv_fanTriangleRT0OfFluxes
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (i : Fin n) (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).rowDiv =
      (fanCellTriangle hpoly hxc i).volume⁻¹ •
        (poly.edgeLength i • h_i.ofLp + Φ_right.ofLp - Φ_left.ofLp) := by
  have hvol := (fanCellTriangle_volume_pos hpoly hxc i).ne'
  ext r; rw [LocalMatrixRT0.rowDiv_apply, fanTriangleRT0OfFluxes_linearCoeff]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp [hvol]; ring

/-- **Unconditional Discrete Kernel Definiteness**: on every strictly positively convex $n$-gon,
if `τ ∈ CellRT0ZeroSpace hpoly hxc` satisfies `reconFormB hpoly hxc τ q = 0` for all `q` and
`reconFormA hpoly hxc τ τ = 0`, then `τ = 0`. -/
theorem reconFormA_eq_zero_of_mem_kernel
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {τ : BrokenCellRT0 n} (hτ : τ ∈ CellRT0ZeroSpace hpoly hxc)
    (hq : ∀ q : CellP0Space n, reconFormB hpoly hxc τ q = 0)
    (ha : reconFormA hpoly hxc τ τ = 0) : τ = 0 := by
  have : NeZero n := ⟨by linarith [hpoly.three_le]⟩
  have hdiv0 : ∀ i : Fin n, (τ i).rowDiv = 0 := fun i ↦ by
    rw [reconFormA_eq_sum] at ha
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc j).le
        real_inner_self_nonneg).mp ha i (Finset.mem_univ i)
    exact congrArg WithLp.ofLp (inner_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
      (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc i).ne'))
  let Φ : Fin n → EuclideanSpace ℝ (Fin 2) := cellRT0ZeroFluxEquiv hpoly hxc ⟨τ, hτ⟩
  have hτ_eq : ∀ i : Fin n,
      τ i = fanTriangleRT0OfFluxes hpoly hxc i 0 (Φ i) (Φ (finRotate n i)) := fun i ↦
    (congrArg (fun z : CellRT0ZeroSpace hpoly hxc ↦ z.1 i)
      ((cellRT0ZeroFluxEquiv hpoly hxc).symm_apply_apply ⟨τ, hτ⟩)).symm
  have hΦ_step : ∀ i : Fin n, Φ (finRotate n i) = Φ i := fun i ↦ by
    have hd := hdiv0 i; rw [hτ_eq i, rowDiv_fanTriangleRT0OfFluxes] at hd
    ext r; have hr := congrFun hd r
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
      smul_eq_mul, mul_zero, zero_add] at hr
    linarith [(mul_eq_zero.mp hr).resolve_left
      (inv_ne_zero (fanCellTriangle_volume_pos hpoly hxc i).ne')]
  let w : EuclideanSpace ℝ (Fin 2) := Φ 0
  have hΦ_const : ∀ i : Fin n, Φ i = w := fun i ↦ by
    have hit : ∀ k : ℕ, Φ ((finRotate n)^[k] 0) = w := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hΦ_step, ih]
    simpa only [finRotate_iterate_zero_eq i] using hit i.1
  have hskew_i : ∀ i : Fin n, stdPlaneOrientation.areaForm w (poly.edgeVec i) = 0 := fun i ↦ by
    classical
    have hbi := hq (Pi.single i 1)
    rw [reconFormB_eq_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at hbi
    simp only [Pi.single_eq_same, mul_one, measureReal_fanCellTriangle_eq_volume] at hbi
    have hvol := (fanCellTriangle_volume_pos hpoly hxc i).ne'
    have hdiff := (mul_eq_zero.mp hbi).resolve_left hvol
    rw [hτ_eq i, hΦ_const i, hΦ_const (finRotate n i), fanTriangleRT0OfFluxes_constPart_apply,
      fanTriangleRT0OfFluxes_constPart_apply] at hdiff
    simp only [WithLp.ofLp_zero, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul,
      mul_zero, zero_mul, zero_add] at hdiff
    have harea : stdPlaneOrientation.areaForm w (poly.edgeVec i) =
        w.ofLp 0 * ((poly (finRotate n i)).ofLp 1 - (poly i).ofLp 1) -
          w.ofLp 1 * ((poly (finRotate n i)).ofLp 0 - (poly i).ofLp 0) := by
      rw [stdPlaneOrientation_areaForm_apply, Polygon.edgeVec_def, vsub_eq_sub]; rfl
    have hlin : (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        stdPlaneOrientation.areaForm w (poly.edgeVec i) = 0 := by rw [harea]; linarith
    exact (mul_eq_zero.mp hlin).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero hvol))
  have hw0 : w = 0 := eq_zero_of_areaForm_eq_zero_pair (hpoly.areaForm_edgeVec_pos 0).ne'
    (by rw [stdPlaneOrientation.areaForm_swap, hskew_i 0, neg_zero])
    (by rw [stdPlaneOrientation.areaForm_swap, hskew_i (finRotate n 0), neg_zero])
  have hΦ0 : Φ = 0 := by ext i r; simp [hΦ_const i, hw0]
  exact congrArg Subtype.val ((cellRT0ZeroFluxEquiv hpoly hxc).map_eq_zero_iff.mp hΦ0)

/-- Differences of elements in `cellRT0DirichletSet` belong to `CellRT0ZeroSpace`. -/
theorem sub_mem_cellRT0ZeroSpace_of_mem_dirichletSet
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {bdryData : Fin n → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : BrokenCellRT0 n}
    (h₁ : σ₁ ∈ cellRT0DirichletSet hpoly hxc bdryData)
    (h₂ : σ₂ ∈ cellRT0DirichletSet hpoly hxc bdryData) :
    σ₁ - σ₂ ∈ CellRT0ZeroSpace hpoly hxc := by
  rw [mem_cellRT0DirichletSet_iff] at h₁ h₂
  refine ⟨(CellRT0Space hpoly hxc).sub_mem h₁.1 h₂.1, fun i ↦ ?_⟩
  ext r; have e1 := congrFun (h₁.2 i) r; have e2 := congrFun (h₂.2 i) r
  simp only [Pi.sub_apply, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.sub_constPart,
    LocalMatrixRT0.sub_linearCoeff, Matrix.sub_mulVec, Pi.zero_apply] at e1 e2 ⊢; linarith

/-- **Unconditional Stress Uniqueness**: any two solutions `(σ₁, p₁)` and `(σ₂, p₂)` satisfy
`σ₁ = σ₂` on every strictly positively convex $n$-gon. -/
theorem reconstructionSolution_stress_unique
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {bdryData : Fin n → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : BrokenCellRT0 n} {p₁ p₂ : CellP0Space n}
    (h₁ : IsReconstructionSolution hpoly hxc bdryData σ₁ p₁)
    (h₂ : IsReconstructionSolution hpoly hxc bdryData σ₂ p₂) : σ₁ = σ₂ := by
  let δ : BrokenCellRT0 n := σ₁ - σ₂
  have hδ : δ ∈ CellRT0ZeroSpace hpoly hxc :=
    sub_mem_cellRT0ZeroSpace_of_mem_dirichletSet hpoly hxc h₁.1 h₂.1
  have hδB : ∀ q : CellP0Space n, reconFormB hpoly hxc δ q = 0 := fun q ↦ by
    rw [reconFormB_sub_left, h₁.2.2 q, h₂.2.2 q, sub_self]
  have hδA : reconFormA hpoly hxc δ δ = 0 := by
    have eq1 := h₁.2.1 δ hδ; have eq2 := h₂.2.1 δ hδ
    have hsub : reconFormA hpoly hxc δ δ + reconFormB hpoly hxc δ (p₁ - p₂) = 0 := by
      dsimp only [δ]; rw [reconFormA_sub_left, reconFormB_sub_right]; linarith
    rwa [hδB (p₁ - p₂), add_zero] at hsub
  exact sub_eq_zero.mp (reconFormA_eq_zero_of_mem_kernel hpoly hxc hδ hδB hδA)

/-- Any reconstructed stress for traction data induced by a constant symmetric matrix `S` equals
`constBrokenRT0 n S`. -/
theorem eq_constBrokenRT0_of_isReconstructionSolution
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) {σ : BrokenCellRT0 n} {p : CellP0Space n}
    (hsol : IsReconstructionSolution hpoly hxc
      (fun i ↦ WithLp.toLp 2 (S.mulVec (cellSideOutwardNormal poly i).ofLp)) σ p) :
    σ = constBrokenRT0 n S :=
  reconstructionSolution_stress_unique hpoly hxc hsol
    (isReconstructionSolution_constSymm hpoly hxc hS)

private lemma hDivCellNormSq_brokenCellRT0_eq_sum
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : BrokenCellRT0 n) :
    hDivCellNormSq poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) =
      (∑ i : Fin n, (volume.real (fanCellTriangle hpoly hxc i).closedInterior *
          (∑ r : Fin 2, ∑ c : Fin 2, ((τ i).constPart r c) ^ 2) +
        (∫ x in (fanCellTriangle hpoly hxc i).closedInterior, ∑ c : Fin 2,
          (x.ofLp c - (simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp c) ^ 2) *
          (∑ r : Fin 2, ((τ i).linearCoeff r) ^ 2))) + reconFormA hpoly hxc τ τ := by
  have hdiv_eq : (∫ x in poly.hull ℝ, ‖divCellRT0 hpoly hxc τ x‖ ^ 2) = reconFormA hpoly hxc τ τ :=
    setIntegral_congr_fun poly.isCompact_hull.isClosed.measurableSet fun _ _ ↦
      (real_inner_self_eq_norm_sq _).symm
  let g : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ ∑ r : Fin 2, ∑ c : Fin 2,
    ((τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) x r c) ^ 2
  have hg_cont : ∀ i : Fin n, Continuous (g i) := fun _ ↦
    continuous_sum_aux Finset.univ fun _ _ ↦ continuous_sum_aux Finset.univ fun c _ ↦
      (continuous_const.add (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) c).continuous).sub continuous_const))).pow 2
  rw [hDivCellNormSq_def, hdiv_eq]; congr 1
  rw [setIntegral_hull_piecewise_interior hpoly hxc _ g hg_cont
    (fun i _ hx ↦ by rw [evalCellRT0_of_mem_interior hpoly hxc τ hx, frobenius_norm_sq])
    (fun x hx ↦ by rw [evalCellRT0_of_not_exists hpoly hxc τ (fun ⟨i, hi⟩ ↦ hx i hi)]; simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let T := fanCellTriangle hpoly hxc i; let xT := simplexBarycenter T
  let linAff := planarAffineFn (∑ r : Fin 2, ∑ c : Fin 2, ((τ i).constPart r c) ^ 2)
    (2 * ∑ r : Fin 2, (τ i).constPart r 0 * (τ i).linearCoeff r)
    (2 * ∑ r : Fin 2, (τ i).constPart r 1 * (τ i).linearCoeff r) xT
  let A2 : ℝ := ∑ r : Fin 2, ((τ i).linearCoeff r) ^ 2
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin 2),
      g i x = linAff x + A2 * ∑ c : Fin 2, (x.ofLp c - xT.ofLp c) ^ 2 := fun x ↦ by
    change (∑ r : Fin 2, ∑ c : Fin 2, ((τ i).eval xT x r c) ^ 2) =
      ((∑ r : Fin 2, ∑ c : Fin 2, ((τ i).constPart r c) ^ 2) + _ + _) + _
    simp only [A2, LocalMatrixRT0.eval_apply, Fin.sum_univ_two]; ring
  have hq_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ c : Fin 2, (x.ofLp c - xT.ofLp c) ^ 2) :=
    continuous_sum_aux Finset.univ fun c _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) c).continuous).sub continuous_const).pow 2
  rw [setIntegral_congr_fun (isClosed_closedInterior T).measurableSet fun x _ ↦ hsplit x,
    integral_add
      (linAff.continuous_of_finiteDimensional.continuousOn.integrableOn_compact
        (isCompact_closedInterior T))
      ((hq_cont.const_mul A2).continuousOn.integrableOn_compact (isCompact_closedInterior T)),
    setIntegral_closedInterior_affineMap_eq_mul_centroid T linAff, ← simplexBarycenter_def]
  have hxT : linAff xT = ∑ r : Fin 2, ∑ c : Fin 2, ((τ i).constPart r c) ^ 2 := by
    change _ + _ * (xT.ofLp 0 - xT.ofLp 0) + _ * (xT.ofLp 1 - xT.ofLp 1) = _; ring
  rw [hxT, integral_const_mul]; ring

private lemma hDivCellNormSq_smul
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (c : ℝ) (τ : BrokenCellRT0 n) :
    hDivCellNormSq poly (evalCellRT0 hpoly hxc (c • τ)) (divCellRT0 hpoly hxc (c • τ)) =
      c ^ 2 * hDivCellNormSq poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) := by
  rw [hDivCellNormSq_def, hDivCellNormSq_def, evalCellRT0_smul, divCellRT0_smul]
  simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]; ring

/-- Positive definiteness of `hDivCellNorm` on `BrokenCellRT0 n`. -/
@[simp]
theorem hDivCellNorm_brokenCellRT0_eq_zero_iff
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {τ : BrokenCellRT0 n} :
    hDivCellNorm poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) = 0 ↔ τ = 0 := by
  rw [hDivCellNorm_def, Real.sqrt_eq_zero (hDivCellNormSq_nonneg _ _ _)]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; simp [hDivCellNormSq_def, evalCellRT0_zero, divCellRT0_zero]⟩
  obtain ⟨_, hdiv0⟩ := (add_eq_zero_iff_of_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp h
  have ha0 : reconFormA hpoly hxc τ τ = 0 := by
    rw [reconFormA_def, ← hdiv0]
    exact setIntegral_congr_fun poly.isCompact_hull.isClosed.measurableSet fun _ _ ↦
      real_inner_self_eq_norm_sq _
  rw [reconFormA_eq_sum] at ha0
  have hlin0 : ∀ i : Fin n, (τ i).linearCoeff = 0 := fun i ↦ by
    ext r; have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc j).le
        real_inner_self_nonneg).mp ha0 i (Finset.mem_univ i)
    have hr : (τ i).rowDiv r = 0 := congrFun (congrArg WithLp.ofLp (inner_self_eq_zero.mp
      ((mul_eq_zero.mp hi).resolve_left
        (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc i).ne'))) r
    rw [LocalMatrixRT0.rowDiv_apply] at hr; exact (mul_eq_zero.mp hr).resolve_left two_ne_zero
  have hsq0 : ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior *
      (∑ r : Fin 2, ∑ c : Fin 2, ((τ i).constPart r c) ^ 2) = 0 := by
    have hsum := hDivCellNormSq_brokenCellRT0_eq_sum hpoly hxc τ
    rw [h, reconFormA_eq_sum] at hsum; simpa [hlin0, LocalMatrixRT0.rowDiv_def] using hsum.symm
  ext i r c
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc j).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      hsq0 i (Finset.mem_univ i)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ((mul_eq_zero.mp hi).resolve_left
        (measureReal_fanCellTriangle_closedInterior_pos hpoly hxc i).ne') r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hr c (Finset.mem_univ c))
  · exact congrFun (hlin0 i) r

private lemma continuous_reconFormA_diag_and_hDivNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (T : E →ₗ[ℝ] BrokenCellRT0 n) :
    Continuous (fun z : E ↦ reconFormA hpoly hxc (T z) (T z)) ∧ Continuous (fun z : E ↦
      hDivCellNormSq poly (evalCellRT0 hpoly hxc (T z)) (divCellRT0 hpoly hxc (T z))) := by
  have hconst : ∀ (i : Fin n) (r c : Fin 2), Continuous (fun z : E ↦ (T z i).constPart r c) :=
    fun i r c ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun z ↦ (T z i).constPart r c, map_add' := fun _ _ ↦ by simp,
         map_smul' := fun _ _ ↦ by simp } : E →ₗ[ℝ] ℝ)
  have hlin : ∀ (i : Fin n) (r : Fin 2), Continuous (fun z : E ↦ (T z i).linearCoeff r) :=
    fun i r ↦ LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun z ↦ (T z i).linearCoeff r, map_add' := fun _ _ ↦ by simp,
         map_smul' := fun _ _ ↦ by simp } : E →ₗ[ℝ] ℝ)
  have hA : Continuous (fun z : E ↦ reconFormA hpoly hxc (T z) (T z)) := by
    have heq : (fun z : E ↦ reconFormA hpoly hxc (T z) (T z)) = fun z ↦
        ∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior *
          ∑ r : Fin 2, ((2 : ℝ) * (T z i).linearCoeff r) ^ 2 := by
      ext z; simp only [reconFormA_eq_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        LocalMatrixRT0.rowDiv_apply, Nat.cast_ofNat, sq]
    rw [heq]; exact continuous_sum_aux Finset.univ fun _ _ ↦ continuous_const.mul
      (continuous_sum_aux Finset.univ fun r _ ↦ (continuous_const.mul (hlin _ r)).pow 2)
  refine ⟨hA, ?_⟩; simp_rw [hDivCellNormSq_brokenCellRT0_eq_sum]
  refine (continuous_sum_aux Finset.univ fun i _ ↦ ?_).add hA
  exact (continuous_const.mul (continuous_sum_aux Finset.univ fun r _ ↦
    continuous_sum_aux Finset.univ fun c _ ↦ (hconst i r c).pow 2)).add
    (continuous_const.mul (continuous_sum_aux Finset.univ fun r _ ↦ (hlin i r).pow 2))

private lemma exists_pos_ratio_on_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf_pos : ∀ z : E, z ≠ 0 → 0 < f z) (hg_pos : ∀ z : E, z ≠ 0 → 0 < g z)
    (hf_hom : ∀ (c : ℝ), 0 < c → ∀ z : E, f (c • z) = c ^ 2 * f z)
    (hg_hom : ∀ (c : ℝ), 0 < c → ∀ z : E, g (c • z) = c ^ 2 * g z) :
    ∃ α > 0, ∀ z : E, α * g z ≤ f z := by
  by_cases hsub : Subsingleton E
  · exact ⟨1, zero_lt_one, fun z ↦ by rw [Subsingleton.elim z 0, hf0, hg0, mul_zero]⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E)
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := ⟨‖z₀‖⁻¹ • z₀, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀)]⟩
    obtain ⟨z_min, hz_min_S, hz_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne
      hf_cont.continuousOn
    obtain ⟨z_max, _, hz_max⟩ := (isCompact_sphere 0 1).exists_isMaxOn hS_ne hg_cont.continuousOn
    have hz_min_ne : z_min ≠ 0 := fun h0 ↦ by rw [h0] at hz_min_S; simp at hz_min_S
    have hm_pos : 0 < f z_min := hf_pos z_min hz_min_ne
    have hM_pos : 0 < g z_max := lt_of_lt_of_le (hg_pos z_min hz_min_ne) (hz_max hz_min_S)
    refine ⟨f z_min / g z_max, div_pos hm_pos hM_pos, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · rw [hz, hf0, hg0, mul_zero]
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let zHat : E := ‖z‖⁻¹ • z
      have hzHat_S : zHat ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnz.le), inv_mul_cancel₀ hnz.ne']
      have hz_eq : z = ‖z‖ • zHat := by simp [zHat, smul_smul, mul_inv_cancel₀ hnz.ne']
      have h1 : f z_min ≤ f zHat := hz_min hzHat_S
      have h2 : g zHat ≤ g z_max := hz_max hzHat_S
      have h3 : (f z_min / g z_max) * g zHat ≤ f zHat := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; nlinarith
      conv_lhs => rw [hz_eq, hg_hom ‖z‖ hnz zHat]
      conv_rhs => rw [hz_eq, hf_hom ‖z‖ hnz zHat]
      calc (f z_min / g z_max) * (‖z‖ ^ 2 * g zHat)
          = ‖z‖ ^ 2 * ((f z_min / g z_max) * g zHat) := by ring
        _ ≤ ‖z‖ ^ 2 * f zHat := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- **Unconditional $H(\mathrm{div}; c)^2$ Kernel Coercivity**: on every strictly positively convex
$n$-gon, there exists `α > 0` such that `α * ‖τ‖_{H(div; c)}^2 ≤ reconFormA hpoly hxc τ τ` for
every `τ ∈ CellRT0ZeroSpace hpoly hxc` annihilated by `reconFormB`. -/
theorem exists_kernel_coercivity_reconFormA
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ)) :
    ∃ α > 0, ∀ τ ∈ CellRT0ZeroSpace hpoly hxc,
      (∀ q : CellP0Space n, reconFormB hpoly hxc τ q = 0) →
      α * hDivCellNormSq poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) ≤
        reconFormA hpoly hxc τ τ := by
  let eV : (Fin n × Fin 2 → ℝ) ≃ₗ[ℝ] CellRT0ZeroSpace hpoly hxc :=
    (LinearEquiv.curry ℝ ℝ (Fin n) (Fin 2)).trans <|
      (LinearEquiv.piCongrRight fun _ ↦ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).trans
        (cellRT0ZeroFluxEquiv hpoly hxc).symm
  let T0 : (Fin n × Fin 2 → ℝ) →ₗ[ℝ] BrokenCellRT0 n :=
    (CellRT0ZeroSpace hpoly hxc).subtype.comp eV.toLinearMap
  let Bmap : (Fin n × Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (CellP0Space n) :=
    { toFun := fun u ↦ { toFun := fun q ↦ reconFormB hpoly hxc (T0 u) q
                         map_add' := reconFormB_add_right hpoly hxc (T0 u)
                         map_smul' := fun c q ↦ reconFormB_smul_right hpoly hxc c (T0 u) q }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, reconFormB_add_left]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, reconFormB_smul_left] }
  let K : Submodule ℝ (Fin n × Fin 2 → ℝ) := LinearMap.ker Bmap
  let T : K →ₗ[ℝ] BrokenCellRT0 n := T0.comp K.subtype
  obtain ⟨hA_cont, hN_cont⟩ := continuous_reconFormA_diag_and_hDivNormSq hpoly hxc T
  obtain ⟨α, hα, hbound⟩ := exists_pos_ratio_on_normedSpace hA_cont hN_cont
    (by simp [reconFormA_eq_sum]) (by simp [hDivCellNormSq_def, evalCellRT0_zero, divCellRT0_zero])
    (fun z hz ↦ by
      have hTz_ne : T z ≠ 0 := fun h0 ↦ hz <| Subtype.ext <| eV.injective <|
        (Subtype.ext h0).trans eV.map_zero.symm
      refine lt_of_le_of_ne (integral_nonneg fun _ ↦ real_inner_self_nonneg) fun h0 ↦ hTz_ne ?_
      exact reconFormA_eq_zero_of_mem_kernel hpoly hxc (eV z.1).2
        (fun q ↦ LinearMap.congr_fun z.2 q) h0.symm)
    (fun z hz ↦ by
      have hTz_ne : T z ≠ 0 := fun h0 ↦ hz <| Subtype.ext <| eV.injective <|
        (Subtype.ext h0).trans eV.map_zero.symm
      have hne := (hDivCellNorm_brokenCellRT0_eq_zero_iff hpoly hxc).not.mpr hTz_ne
      exact lt_of_le_of_ne (hDivCellNormSq_nonneg _ _ _)
        (Ne.symm fun h0 ↦ hne (by rw [hDivCellNorm_def, h0, Real.sqrt_zero])))
    (fun c _ z ↦ by rw [map_smul, reconFormA_smul_left, reconFormA_smul_right]; ring)
    (fun c _ z ↦ by rw [map_smul, hDivCellNormSq_smul])
  refine ⟨α, hα, fun τ hτ hq ↦ ?_⟩
  let u := eV.symm ⟨τ, hτ⟩
  have hev : T0 u = τ := congrArg Subtype.val (eV.apply_symm_apply ⟨τ, hτ⟩)
  have hu_ker : u ∈ K := LinearMap.mem_ker.mpr <| LinearMap.ext fun q ↦ by
    change reconFormB hpoly hxc (T0 u) q = 0; rw [hev]; exact hq q
  simpa only [show T ⟨u, hu_ker⟩ = τ from hev] using hbound ⟨u, hu_ker⟩

end KernelCoercivity

/-! ### 4. Radial-Flux Formula for `reconFormB`, Inf-Sup Equivalence, and `Odd n ∨ n = 4` -/

section InfSupAndWellPosedness

/-- Geometric skew-pairing vector `zeroFluxSkewVec poly xc q i` governing the action of
`reconFormB` against the $i$-th interior radial flux `Φ i`. -/
def zeroFluxSkewVec {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (q : CellP0Space n) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  (q ((finRotate n).symm i) - q i) • (poly i - xc) +
    (2 : ℝ) • (q i • (poly (finRotate n i) - xc) -
      q ((finRotate n).symm i) • (poly ((finRotate n).symm i) - xc))

/-- Definitional unfolding of `zeroFluxSkewVec`. -/
theorem zeroFluxSkewVec_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (q : CellP0Space n) (i : Fin n) :
    zeroFluxSkewVec poly xc q i = (q ((finRotate n).symm i) - q i) • (poly i - xc) +
      (2 : ℝ) • (q i • (poly (finRotate n i) - xc) -
        q ((finRotate n).symm i) • (poly ((finRotate n).symm i) - xc)) := rfl

theorem zeroFluxSkewVec_neg {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (q : CellP0Space n) (i : Fin n) :
    zeroFluxSkewVec poly xc (-q) i = -zeroFluxSkewVec poly xc q i := by
  rw [zeroFluxSkewVec_def, zeroFluxSkewVec_def]; simp only [Pi.neg_apply, neg_smul]; module

theorem zeroFluxSkewVec_add {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (q₁ q₂ : CellP0Space n) (i : Fin n) :
    zeroFluxSkewVec poly xc (q₁ + q₂) i =
      zeroFluxSkewVec poly xc q₁ i + zeroFluxSkewVec poly xc q₂ i := by
  rw [zeroFluxSkewVec_def, zeroFluxSkewVec_def, zeroFluxSkewVec_def]
  simp only [Pi.add_apply]; module

theorem zeroFluxSkewVec_smul {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (q : CellP0Space n) (i : Fin n) :
    zeroFluxSkewVec poly xc (c • q) i = c • zeroFluxSkewVec poly xc q i := by
  rw [zeroFluxSkewVec_def, zeroFluxSkewVec_def]; simp only [Pi.smul_apply, smul_eq_mul]; module

variable {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}

private lemma fanTriangleRT0OfFluxes_skew_term
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (i : Fin n) (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) (qi : ℝ) :
    volume.real (fanCellTriangle hpoly hxc i).closedInterior * qi *
      ((fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).constPart 0 1 -
        (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).constPart 1 0) =
      6⁻¹ * (poly.edgeLength i * qi *
          stdPlaneOrientation.areaForm h_i ((poly i - xc) + (poly (finRotate n i) - xc)) +
        stdPlaneOrientation.areaForm Φ_right
          (qi • (poly (finRotate n i) - xc) - (2 : ℝ) • (qi • (poly i - xc))) +
        stdPlaneOrientation.areaForm Φ_left
          ((2 : ℝ) • (qi • (poly (finRotate n i) - xc)) - qi • (poly i - xc))) := by
  have hvol := (fanCellTriangle_volume_pos hpoly hxc i).ne'
  rw [measureReal_fanCellTriangle_eq_volume]
  have hxT : simplexBarycenter (fanCellTriangle hpoly hxc i) =
      (3 : ℝ)⁻¹ • (xc + poly i + poly (finRotate n i)) := by
    rw [simplexBarycenter_eq_sum, Fin.sum_univ_three, Nat.cast_ofNat]
    simp only [fanCellTriangle_points_zero, fanCellTriangle_points_one,
      fanCellTriangle_points_two]; module
  rw [fanTriangleRT0OfFluxes_constPart_apply, fanTriangleRT0OfFluxes_constPart_apply, hxT,
    stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply,
    stdPlaneOrientation_areaForm_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hvol]; ring

/-- **Exact Radial-Flux Representation of `reconFormB`** on `CellRT0ZeroSpace hpoly hxc`:
`b(τ(Φ), q) = 6⁻¹ * ∑ i, areaForm (Φ i) (zeroFluxSkewVec poly xc q i)`. -/
theorem reconFormB_zeroFlux_eq
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (Φ : Fin n → EuclideanSpace ℝ (Fin 2)) (q : CellP0Space n) :
    reconFormB hpoly hxc ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 q =
      6⁻¹ * ∑ i : Fin n, stdPlaneOrientation.areaForm (Φ i) (zeroFluxSkewVec poly xc q i) := by
  rw [reconFormB_eq_sum]
  have hterm : ∀ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior * q i *
      ((((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 i).constPart 0 1 -
        (((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 i).constPart 1 0) =
      6⁻¹ * (stdPlaneOrientation.areaForm (Φ (finRotate n i))
          (q i • (poly (finRotate n i) - xc) - (2 : ℝ) • (q i • (poly i - xc))) +
        stdPlaneOrientation.areaForm (Φ i)
          ((2 : ℝ) • (q i • (poly (finRotate n i) - xc)) - q i • (poly i - xc))) := fun i ↦ by
    have hi : ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 i =
        fanTriangleRT0OfFluxes hpoly hxc i 0 (Φ i) (Φ (finRotate n i)) := rfl
    rw [hi, fanTriangleRT0OfFluxes_skew_term]; simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]; congr 1
  have hshift : (∑ i : Fin n, stdPlaneOrientation.areaForm (Φ (finRotate n i))
      (q i • (poly (finRotate n i) - xc) - (2 : ℝ) • (q i • (poly i - xc)))) =
      ∑ j : Fin n, stdPlaneOrientation.areaForm (Φ j)
        (q ((finRotate n).symm j) • (poly j - xc) -
          (2 : ℝ) • (q ((finRotate n).symm j) • (poly ((finRotate n).symm j) - xc))) := by
    rw [← Equiv.sum_comp (finRotate n) (fun j ↦ stdPlaneOrientation.areaForm (Φ j)
      (q ((finRotate n).symm j) • (poly j - xc) -
        (2 : ℝ) • (q ((finRotate n).symm j) • (poly ((finRotate n).symm j) - xc))))]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply]
  rw [hshift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_add]; congr 1; rw [zeroFluxSkewVec_def]; module

/-- **Exact Boundary-Lift Representation of `reconFormB`** for
`τ_D = (cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)`. -/
theorem reconFormB_dirichletLift_eq
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (bdryData : Fin n → EuclideanSpace ℝ (Fin 2)) (q : CellP0Space n) :
    reconFormB hpoly hxc ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 q =
      6⁻¹ * ∑ i : Fin n, poly.edgeLength i * q i *
        stdPlaneOrientation.areaForm (bdryData i)
          ((poly i - xc) + (poly (finRotate n i) - xc)) := by
  rw [reconFormB_eq_sum]
  have hterm : ∀ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior * q i *
      ((((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 i).constPart 0 1 -
        (((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 i).constPart 1 0) =
      6⁻¹ * (poly.edgeLength i * q i *
        stdPlaneOrientation.areaForm (bdryData i)
          ((poly i - xc) + (poly (finRotate n i) - xc))) := fun i ↦ by
    have hi : ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 i =
        fanTriangleRT0OfFluxes hpoly hxc i (bdryData i) 0 0 := rfl
    rw [hi, fanTriangleRT0OfFluxes_skew_term]; simp
  simp_rw [hterm, ← Finset.mul_sum]

/-- Discrete inf-sup (adjoint-nondegeneracy) condition on `reconFormB`. -/
def IsInfSupNondegenerate (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : Prop :=
  ∀ q : CellP0Space n, (∀ τ ∈ CellRT0ZeroSpace hpoly hxc, reconFormB hpoly hxc τ q = 0) → q = 0

/-- Equivalence unfolding of `IsInfSupNondegenerate`. -/
@[simp, grind =]
theorem isInfSupNondegenerate_iff (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : IsInfSupNondegenerate hpoly hxc ↔
      ∀ q : CellP0Space n,
        (∀ τ ∈ CellRT0ZeroSpace hpoly hxc, reconFormB hpoly hxc τ q = 0) → q = 0 := Iff.rfl

private lemma areaForm_neg_rightAngleRotation_self (v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (-stdPlaneOrientation.rightAngleRotation v) v = ‖v‖ ^ 2 := by
  have h1 := stdPlaneOrientation.inner_rightAngleRotation_left v
    (stdPlaneOrientation.rightAngleRotation v)
  rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map] at h1
  rw [map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, ← h1, neg_neg]

/-- Exact characterization of multipliers annihilating `CellRT0ZeroSpace` via `zeroFluxSkewVec`. -/
theorem forall_reconFormB_zero_iff_zeroFluxSkewVec
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (q : CellP0Space n) :
    (∀ τ ∈ CellRT0ZeroSpace hpoly hxc, reconFormB hpoly hxc τ q = 0) ↔
      ∀ i : Fin n, zeroFluxSkewVec poly xc q i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h τ hτ ↦ ?_⟩
  · classical
    let Φ : Fin n → EuclideanSpace ℝ (Fin 2) :=
      Pi.single i (-stdPlaneOrientation.rightAngleRotation (zeroFluxSkewVec poly xc q i))
    let τ := (cellRT0ZeroFluxEquiv hpoly hxc).symm Φ
    have h0 := h τ.1 τ.2
    rw [reconFormB_zeroFlux_eq, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Φ, Pi.single_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h0
    simp only [Φ, Pi.single_eq_same] at h0; rw [areaForm_neg_rightAngleRotation_self] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num)))
  · let Φ := cellRT0ZeroFluxEquiv hpoly hxc ⟨τ, hτ⟩
    have hτ_eq : τ = ((cellRT0ZeroFluxEquiv hpoly hxc).symm Φ).1 :=
      congrArg Subtype.val ((cellRT0ZeroFluxEquiv hpoly hxc).symm_apply_apply ⟨τ, hτ⟩).symm
    rw [hτ_eq, reconFormB_zeroFlux_eq]; simp [h]

/-- **Geometric Characterization of Inf-Sup Nondegeneracy** via `zeroFluxSkewVec`. -/
theorem isInfSupNondegenerate_iff_zeroFluxSkewVec
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ)) :
    IsInfSupNondegenerate hpoly hxc ↔
      ∀ q : CellP0Space n, (∀ i : Fin n, zeroFluxSkewVec poly xc q i = 0) → q = 0 := by
  simp_rw [IsInfSupNondegenerate, forall_reconFormB_zero_iff_zeroFluxSkewVec]

/-- Necessary boundary-data orthogonality condition for `IsReconstructionSolution`. -/
theorem reconFormB_dirichletLift_eq_zero_of_isReconstructionSolution
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {bdryData : Fin n → EuclideanSpace ℝ (Fin 2)} {σ : BrokenCellRT0 n} {p q : CellP0Space n}
    (hsol : IsReconstructionSolution hpoly hxc bdryData σ p)
    (hq : ∀ i : Fin n, zeroFluxSkewVec poly xc q i = 0) :
    reconFormB hpoly hxc ((cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)).1 q = 0 := by
  let σD := (cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)
  have hσD_mem : σD.1 ∈ cellRT0DirichletSet hpoly hxc bdryData :=
    (mem_cellRT0DirichletSet_iff hpoly hxc bdryData σD.1).mpr ⟨σD.2, fun i ↦
      congrArg (fun p ↦ (p.1 i).ofLp)
        ((cellRT0EdgeFluxEquiv hpoly hxc).right_inv (bdryData, 0))⟩
  have hB_diff := (forall_reconFormB_zero_iff_zeroFluxSkewVec hpoly hxc q).mpr hq (σ - σD.1)
    (sub_mem_cellRT0ZeroSpace_of_mem_dirichletSet hpoly hxc hsol.1 hσD_mem)
  rw [reconFormB_sub_left, hsol.2.2 q, zero_sub, neg_eq_zero] at hB_diff; exact hB_diff

/-- **Quantitative Discrete LBB Inf-Sup Equivalence**: `IsInfSupNondegenerate hpoly hxc` holds iff
there exists `β > 0` such that for every `q ∈ Q`, some nonzero `τ ∈ CellRT0ZeroSpace hpoly hxc`
satisfies `β * ‖τ‖_{H(div; c)} * ‖q‖_{L^2(c)} ≤ reconFormB hpoly hxc τ q`. -/
theorem isInfSupNondegenerate_iff_exists_pos_infSup
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ)) :
    IsInfSupNondegenerate hpoly hxc ↔
      ∃ β > 0, ∀ q : CellP0Space n, ∃ τ ∈ CellRT0ZeroSpace hpoly hxc, τ ≠ 0 ∧
        β * hDivCellNorm poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) *
          l2CellP0Norm hpoly hxc q ≤ reconFormB hpoly hxc τ q := by
  have : NeZero n := ⟨by linarith [hpoly.three_le]⟩
  refine ⟨fun hnd ↦ ?_, fun ⟨β, hβ, hinf⟩ q hq ↦ ?_⟩
  · let Φmap : CellP0Space n →ₗ[ℝ] (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun q i ↦ -stdPlaneOrientation.rightAngleRotation (zeroFluxSkewVec poly xc q i)
        map_add' := fun _ _ ↦ by ext; simp [zeroFluxSkewVec_add, map_add]; abel
        map_smul' := fun _ _ ↦ by ext; simp [zeroFluxSkewVec_smul, map_smul] }
    let τmap : CellP0Space n →ₗ[ℝ] CellRT0ZeroSpace hpoly hxc :=
      (cellRT0ZeroFluxEquiv hpoly hxc).symm.toLinearMap.comp Φmap
    let T : CellP0Space n →ₗ[ℝ] BrokenCellRT0 n := (CellRT0ZeroSpace hpoly hxc).subtype.comp τmap
    have hB_T : ∀ q : CellP0Space n, reconFormB hpoly hxc (T q) q =
        6⁻¹ * ∑ i : Fin n, ‖zeroFluxSkewVec poly xc q i‖ ^ 2 := fun q ↦ by
      change reconFormB hpoly hxc ((cellRT0ZeroFluxEquiv hpoly hxc).symm (Φmap q)).1 q = _
      rw [reconFormB_zeroFlux_eq]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ areaForm_neg_rightAngleRotation_self _
    have hB_pos : ∀ q : CellP0Space n, q ≠ 0 → 0 < reconFormB hpoly hxc (T q) q := fun q hq_ne ↦ by
      have hnot : ¬∀ i : Fin n, zeroFluxSkewVec poly xc q i = 0 := fun hall ↦
        hq_ne ((isInfSupNondegenerate_iff_zeroFluxSkewVec hpoly hxc).mp hnd q hall)
      push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot; rw [hB_T]
      exact mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 2⟩)
    have hT_ne : ∀ q : CellP0Space n, q ≠ 0 → T q ≠ 0 := fun q hq_ne h0 ↦ by
      have hb := hB_pos q hq_ne; rw [h0] at hb; simp [reconFormB_eq_sum] at hb
    have hB_cont : Continuous (fun q : CellP0Space n ↦ reconFormB hpoly hxc (T q) q) := by
      simp_rw [hB_T]; refine continuous_const.mul (continuous_sum_aux Finset.univ fun i _ ↦ ?_)
      exact (LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun q ↦ zeroFluxSkewVec poly xc q i
           map_add' := fun x y ↦ zeroFluxSkewVec_add poly xc x y i
           map_smul' := fun c x ↦ zeroFluxSkewVec_smul poly xc c x i } :
          CellP0Space n →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).norm.pow 2
    obtain ⟨_, hN_cont⟩ := continuous_reconFormA_diag_and_hDivNormSq hpoly hxc T
    have hQ_cont : Continuous (fun q : CellP0Space n ↦ l2CellP0NormSq hpoly hxc q) := by
      simp_rw [l2CellP0NormSq_eq_sum]
      exact continuous_sum_aux Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).pow 2)
    let Dfn : CellP0Space n → ℝ := fun q ↦
      hDivCellNorm poly (evalCellRT0 hpoly hxc (T q)) (divCellRT0 hpoly hxc (T q)) *
        l2CellP0Norm hpoly hxc q
    have hD_cont : Continuous Dfn :=
      (Real.continuous_sqrt.comp hN_cont).mul (Real.continuous_sqrt.comp hQ_cont)
    obtain ⟨β, hβ, hbound⟩ := exists_pos_ratio_on_normedSpace hB_cont hD_cont
      (by simp [reconFormB_eq_sum])
      (by dsimp only [Dfn]; rw [(l2CellP0Norm_eq_zero_iff hpoly hxc).mpr rfl, mul_zero]) hB_pos
      (fun q hq_ne ↦ mul_pos
        (lt_of_le_of_ne (hDivCellNorm_nonneg _ _ _)
          (Ne.symm ((hDivCellNorm_brokenCellRT0_eq_zero_iff hpoly hxc).not.mpr (hT_ne q hq_ne))))
        (lt_of_le_of_ne (l2CellP0Norm_nonneg hpoly hxc q)
          (Ne.symm ((l2CellP0Norm_eq_zero_iff hpoly hxc).not.mpr hq_ne))))
      (fun c _ q ↦ by rw [map_smul, reconFormB_smul_left, reconFormB_smul_right]; ring)
      (fun c hc q ↦ by
        dsimp only [Dfn]
        have h1 : hDivCellNorm poly (evalCellRT0 hpoly hxc (T (c • q)))
            (divCellRT0 hpoly hxc (T (c • q))) =
            c * hDivCellNorm poly (evalCellRT0 hpoly hxc (T q)) (divCellRT0 hpoly hxc (T q)) := by
          rw [map_smul, hDivCellNorm_def, hDivCellNormSq_smul, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq hc.le, ← hDivCellNorm_def]
        have h2 : l2CellP0Norm hpoly hxc (c • q) = c * l2CellP0Norm hpoly hxc q := by
          rw [l2CellP0Norm_def, l2CellP0NormSq_eq_sum]
          have hs : (∑ i : Fin n, volume.real (fanCellTriangle hpoly hxc i).closedInterior *
              ((c • q) i) ^ 2) = c ^ 2 * l2CellP0NormSq hpoly hxc q := by
            rw [l2CellP0NormSq_eq_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, ← l2CellP0Norm_def]
        rw [h1, h2]; ring)
    refine ⟨β, hβ, fun q ↦ ?_⟩; by_cases hq0 : q = 0
    · subst hq0
      let Φ₀ : Fin n → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
      let τ₀ : CellRT0ZeroSpace hpoly hxc := (cellRT0ZeroFluxEquiv hpoly hxc).symm Φ₀
      have hτ₀_ne : τ₀.1 ≠ 0 := fun h0 ↦ by
        have hsub0 : τ₀ = 0 := Subtype.ext h0
        have hΦ0 : Φ₀ = 0 := by simpa [τ₀] using congrArg (cellRT0ZeroFluxEquiv hpoly hxc) hsub0
        have h10 : (Φ₀ 0).ofLp 0 = 0 := by rw [hΦ0]; rfl
        simp [Φ₀] at h10
      exact ⟨τ₀.1, τ₀.2, hτ₀_ne, by
        rw [(l2CellP0Norm_eq_zero_iff hpoly hxc).mpr rfl, mul_zero]; simp [reconFormB_eq_sum]⟩
    · exact ⟨T q, (τmap q).2, hT_ne q hq0, by dsimp only [Dfn] at hbound; linarith [hbound q]⟩
  · obtain ⟨τ, hτ_mem, hτ_ne, hle⟩ := hinf q; rw [hq τ hτ_mem] at hle
    have hpos_prod := mul_pos hβ (lt_of_le_of_ne (hDivCellNorm_nonneg _ _ _)
      (Ne.symm ((hDivCellNorm_brokenCellRT0_eq_zero_iff hpoly hxc).not.mpr hτ_ne)))
    exact (l2CellP0Norm_eq_zero_iff hpoly hxc).mp <|
      le_antisymm (nonpos_of_mul_nonpos_right hle hpos_prod) (l2CellP0Norm_nonneg hpoly hxc q)

/-- **Sharp Saddle-Point Well-Posedness Equivalence**: `IsInfSupNondegenerate hpoly hxc` holds iff
`IsReconstructionSolution hpoly hxc bdryData` admits a unique solution pair for all `bdryData`. -/
theorem existsUnique_isReconstructionSolution_iff
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ)) :
    IsInfSupNondegenerate hpoly hxc ↔ ∀ bdryData : Fin n → EuclideanSpace ℝ (Fin 2),
      ∃! sp : BrokenCellRT0 n × CellP0Space n,
        IsReconstructionSolution hpoly hxc bdryData sp.1 sp.2 := by
  classical
  refine ⟨fun hnd bdryData ↦ ?_, fun hex q hq ↦ ?_⟩
  · have : FiniteDimensional ℝ (CellRT0ZeroSpace hpoly hxc) :=
      Module.Finite.equiv (cellRT0ZeroFluxEquiv hpoly hxc).symm
    let W := CellRT0ZeroSpace hpoly hxc × CellP0Space n
    let M : W →ₗ[ℝ] Module.Dual ℝ W :=
      { toFun := fun x ↦
          { toFun := fun y ↦ reconFormA hpoly hxc x.1.1 y.1.1 +
              reconFormB hpoly hxc y.1.1 x.2 + reconFormB hpoly hxc x.1.1 y.2
            map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
              rw [Prod.mk_add_mk]; dsimp
              rw [reconFormA_add_right, reconFormB_add_left, reconFormB_add_right]; ring
            map_smul' := fun c ⟨_, _⟩ ↦ by
              rw [Prod.smul_mk]; dsimp
              rw [reconFormA_smul_right, reconFormB_smul_left, reconFormB_smul_right]; ring }
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by
          rw [Prod.mk_add_mk]; dsimp
          rw [reconFormA_add_left, reconFormB_add_right, reconFormB_add_left]; ring
        map_smul' := fun c ⟨_, _⟩ ↦ LinearMap.ext fun ⟨_, _⟩ ↦ by
          rw [Prod.smul_mk]; dsimp
          rw [reconFormA_smul_left, reconFormB_smul_right, reconFormB_smul_left]; ring }
    have hM_inj : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨τ₀, p⟩ hker; rw [LinearMap.mem_ker] at hker
      have hB0 : ∀ q : CellP0Space n, reconFormB hpoly hxc τ₀.1 q = 0 := fun q ↦ by
        have h := LinearMap.congr_fun hker (0, q)
        change reconFormA hpoly hxc τ₀.1 0 + reconFormB hpoly hxc 0 p +
          reconFormB hpoly hxc τ₀.1 q = 0 at h
        simpa [reconFormA_eq_sum, reconFormB_eq_sum] using h
      have hA0 : reconFormA hpoly hxc τ₀.1 τ₀.1 = 0 := by
        have h := LinearMap.congr_fun hker (τ₀, 0)
        have hb : reconFormB hpoly hxc τ₀.1 0 = 0 := by simp [reconFormB_eq_sum]
        change reconFormA hpoly hxc τ₀.1 τ₀.1 + reconFormB hpoly hxc τ₀.1 p +
          reconFormB hpoly hxc τ₀.1 0 = 0 at h
        rw [hB0 p, hb] at h; linarith
      have hτ0 : τ₀ = 0 := Subtype.ext (reconFormA_eq_zero_of_mem_kernel hpoly hxc τ₀.2 hB0 hA0)
      have hp0 : p = 0 := hnd p fun ψ hψ ↦ by
        have h := LinearMap.congr_fun hker (⟨ψ, hψ⟩, 0); rw [hτ0] at h
        change reconFormA hpoly hxc 0 ψ + reconFormB hpoly hxc ψ p +
          reconFormB hpoly hxc 0 0 = 0 at h
        simpa [reconFormA_eq_sum, reconFormB_eq_sum] using h
      exact Prod.ext hτ0 hp0
    let eD := (Basis.ofVectorSpace ℝ W).toDualEquiv
    have hM_surj : Function.Surjective M := fun f ↦ by
      obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective
        (f := eD.symm.toLinearMap.comp M) (eD.symm.injective.comp hM_inj) (eD.symm f)
      exact ⟨x, eD.symm.injective hx⟩
    let σD := (cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)
    have hσD_mem : σD.1 ∈ cellRT0DirichletSet hpoly hxc bdryData :=
      (mem_cellRT0DirichletSet_iff hpoly hxc bdryData σD.1).mpr ⟨σD.2, fun i ↦
        congrArg (fun p ↦ (p.1 i).ofLp)
          ((cellRT0EdgeFluxEquiv hpoly hxc).right_inv (bdryData, 0))⟩
    let rhs : Module.Dual ℝ W :=
      { toFun := fun y ↦ -reconFormA hpoly hxc σD.1 y.1.1 - reconFormB hpoly hxc σD.1 y.2
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
          rw [Prod.mk_add_mk]; dsimp; rw [reconFormA_add_right, reconFormB_add_right]; ring
        map_smul' := fun _ ⟨_, _⟩ ↦ by
          rw [Prod.smul_mk]; dsimp; rw [reconFormA_smul_right, reconFormB_smul_right]; ring }
    obtain ⟨⟨τ₀, p⟩, hsolW⟩ := hM_surj rhs
    let σ : BrokenCellRT0 n := σD.1 + τ₀.1
    have hσ_mem : σ ∈ cellRT0DirichletSet hpoly hxc bdryData := by
      rw [mem_cellRT0DirichletSet_iff]
      refine ⟨(CellRT0Space hpoly hxc).add_mem σD.2
        (cellRT0ZeroSpace_le_cellRT0Space hpoly hxc τ₀.2), fun i ↦ ?_⟩
      ext r
      have hd := congrFun (((mem_cellRT0DirichletSet_iff hpoly hxc bdryData σD.1).mp hσD_mem).2 i) r
      have hz := congrFun (((mem_cellRT0ZeroSpace_iff hpoly hxc τ₀.1).mp τ₀.2).2 i) r
      simp only [σ, Pi.add_apply, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.add_constPart,
        LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec, Pi.zero_apply] at hd hz ⊢; linarith
    have hsol : IsReconstructionSolution hpoly hxc bdryData σ p := by
      refine ⟨hσ_mem, fun ψ hψ ↦ ?_, fun q ↦ ?_⟩
      · have h := LinearMap.congr_fun hsolW (⟨ψ, hψ⟩, 0)
        have hb0 : ∀ ξ : BrokenCellRT0 n, reconFormB hpoly hxc ξ 0 = 0 :=
          fun _ ↦ by simp [reconFormB_eq_sum]
        change reconFormA hpoly hxc τ₀.1 ψ + reconFormB hpoly hxc ψ p +
          reconFormB hpoly hxc τ₀.1 0 = -reconFormA hpoly hxc σD.1 ψ -
            reconFormB hpoly hxc σD.1 0 at h
        rw [hb0, hb0] at h; dsimp only [σ]; rw [reconFormA_add_left]; linarith
      · have h := LinearMap.congr_fun hsolW (0, q)
        have ha0 : ∀ ξ : BrokenCellRT0 n, reconFormA hpoly hxc ξ 0 = 0 :=
          fun _ ↦ by simp [reconFormA_eq_sum]
        have hb0 : reconFormB hpoly hxc 0 p = 0 := by simp [reconFormB_eq_sum]
        change reconFormA hpoly hxc τ₀.1 0 + reconFormB hpoly hxc 0 p +
          reconFormB hpoly hxc τ₀.1 q = -reconFormA hpoly hxc σD.1 0 -
            reconFormB hpoly hxc σD.1 q at h
        rw [ha0, ha0, hb0] at h; dsimp only [σ]; rw [reconFormB_add_left]; linarith
    refine ⟨(σ, p), hsol, ?_⟩; rintro ⟨σ', p'⟩ hsol'
    have hdiff : σ' - σD.1 ∈ CellRT0ZeroSpace hpoly hxc :=
      sub_mem_cellRT0ZeroSpace_of_mem_dirichletSet hpoly hxc hsol'.1 hσD_mem
    have hsolW' : M (⟨σ' - σD.1, hdiff⟩, p') = M (τ₀, p) := by
      rw [hsolW]; refine LinearMap.ext fun ⟨ψ, q⟩ ↦ ?_
      have h1 := hsol'.2.1 ψ.1 ψ.2; have h2 := hsol'.2.2 q
      change reconFormA hpoly hxc (σ' - σD.1) ψ.1 + reconFormB hpoly hxc ψ.1 p' +
        reconFormB hpoly hxc (σ' - σD.1) q = -reconFormA hpoly hxc σD.1 ψ.1 -
          reconFormB hpoly hxc σD.1 q
      rw [reconFormA_sub_left, reconFormB_sub_left]; linarith
    have heq := hM_inj hsolW'
    have hτ_eq : σ' - σD.1 = τ₀.1 := congrArg (fun z : W ↦ z.1.1) heq
    have hp_eq : p' = p := congrArg Prod.snd heq
    exact Prod.ext (by dsimp only [σ]; rw [← hτ_eq, add_sub_cancel]) hp_eq
  · obtain ⟨_, _, huniq⟩ := hex 0
    have h0_mem : (0 : BrokenCellRT0 n) ∈ cellRT0DirichletSet hpoly hxc 0 :=
      ⟨(CellRT0Space hpoly hxc).zero_mem, fun _ ↦ by ext; simp⟩
    have hsol0 : IsReconstructionSolution hpoly hxc 0 0 0 :=
      ⟨h0_mem, fun _ _ ↦ by simp [reconFormA_eq_sum, reconFormB_eq_sum],
        fun _ ↦ by simp [reconFormB_eq_sum]⟩
    have hsolq : IsReconstructionSolution hpoly hxc 0 0 q :=
      ⟨h0_mem, fun τ hτ ↦ by
        have ha : reconFormA hpoly hxc 0 τ = 0 := by simp [reconFormA_eq_sum]
        rw [ha, zero_add, hq τ hτ], fun _ ↦ by simp [reconFormB_eq_sum]⟩
    exact congrArg Prod.snd ((huniq (0, q) hsolq).trans (huniq (0, 0) hsol0).symm)

/-- **Alternating Area-Weighted Multiplier Recurrence**: whenever `zeroFluxSkewVec poly xc q i = 0`,
`|T_i| * q_i = -|T_{i-1}| * q_{i-1}`. -/
theorem fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    {q : CellP0Space n} {i : Fin n} (hz : zeroFluxSkewVec poly xc q i = 0) :
    (fanCellTriangle hpoly hxc i).volume * q i =
      -(fanCellTriangle hpoly hxc ((finRotate n).symm i)).volume *
        q ((finRotate n).symm i) := by
  let iPrev := (finRotate n).symm i
  have hrot : finRotate n iPrev = i := Equiv.apply_symm_apply _ i
  have h0 : stdPlaneOrientation.areaForm (poly i - xc) (zeroFluxSkewVec poly xc q i) = 0 := by
    rw [hz, map_zero]
  have hexp : stdPlaneOrientation.areaForm (poly i - xc) (zeroFluxSkewVec poly xc q i) =
      2 * q i * stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) +
        2 * q iPrev * stdPlaneOrientation.areaForm (poly iPrev - xc) (poly i - xc) := by
    rw [zeroFluxSkewVec_def]
    simp only [iPrev, stdPlaneOrientation_areaForm_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ha1 : stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) =
      2 * (fanCellTriangle hpoly hxc i).volume := by rw [fanCellTriangle_volume]; ring
  have ha2 : stdPlaneOrientation.areaForm (poly iPrev - xc) (poly i - xc) =
      2 * (fanCellTriangle hpoly hxc iPrev).volume := by
    have hv := fanCellTriangle_volume hpoly hxc iPrev; rw [hrot] at hv; rw [hv]; ring
  rw [hexp, ha1, ha2] at h0; linarith

/-- **Unconditional Inf-Sup Nondegeneracy on Odd-Sided Convex Polygons**. -/
theorem isInfSupNondegenerate_of_odd
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (hodd : Odd n) : IsInfSupNondegenerate hpoly hxc := by
  have : NeZero n := ⟨by linarith [hpoly.three_le]⟩
  rw [isInfSupNondegenerate_iff_zeroFluxSkewVec]; intro q hz
  let c : Fin n → ℝ := fun i ↦ (fanCellTriangle hpoly hxc i).volume * q i
  have hc_step : ∀ j : Fin n, c (finRotate n j) = -c j := fun j ↦ by
    have h := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz (finRotate n j))
    simpa only [c, Equiv.symm_apply_apply, neg_mul] using h
  have hc_iter : ∀ k : ℕ, c ((finRotate n)^[k] 0) = (-1 : ℝ) ^ k * c 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hc_step, ih, pow_succ]; ring
  have hc_cycle := hc_iter n; rw [finRotate_iterate_full, hodd.neg_one_pow] at hc_cycle
  have hc0 : c 0 = 0 := by linarith
  ext i; have hci : c i = 0 := by
    have hi := hc_iter i.1; rwa [finRotate_iterate_zero_eq i, hc0, mul_zero] at hi
  exact (mul_eq_zero.mp hci).resolve_left (fanCellTriangle_volume_pos hpoly hxc i).ne'

private lemma not_zeroFluxSkewVec_eq_zero_of_pos_four
    {poly4 : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {xc4 : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly4.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc4 ∈ interior (poly4.hull ℝ))
    {q : CellP0Space 4} (hz : ∀ i : Fin 4, zeroFluxSkewVec poly4 xc4 q i = 0)
    (hq0 : 0 < q 0) : False := by
  have hv0 := fanCellTriangle_volume_pos hpoly hxc 0
  have hv1 := fanCellTriangle_volume_pos hpoly hxc 1
  have hv2 := fanCellTriangle_volume_pos hpoly hxc 2
  have hv3 := fanCellTriangle_volume_pos hpoly hxc 3
  have hc1 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 1)
  have hc2 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 2)
  have hc3 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 3)
  rw [show (finRotate 4).symm 1 = 0 by decide] at hc1
  rw [show (finRotate 4).symm 2 = 1 by decide] at hc2
  rw [show (finRotate 4).symm 3 = 2 by decide] at hc3
  have hq1_neg : q 1 < 0 := neg_of_mul_neg_right (by nlinarith) hv1.le
  have hq2_pos : 0 < q 2 := pos_of_mul_pos_right (by nlinarith) hv2.le
  have hq3_neg : q 3 < 0 := neg_of_mul_neg_right (by nlinarith) hv3.le
  have hA01 : 0 < stdPlaneOrientation.areaForm (poly4 0 - xc4) (poly4 1 - xc4) := by
    simpa only [show finRotate 4 0 = 1 by decide] using fanCellTriangle_areaForm_pos hpoly hxc 0
  have hA23 : 0 < stdPlaneOrientation.areaForm (poly4 2 - xc4) (poly4 3 - xc4) := by
    simpa only [show finRotate 4 2 = 3 by decide] using fanCellTriangle_areaForm_pos hpoly hxc 2
  have eq0 : 2 * q 3 * stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) =
      (q 0 - q 3) * stdPlaneOrientation.areaForm (poly4 0 - xc4) (poly4 1 - xc4) := by
    have h0 : stdPlaneOrientation.areaForm (poly4 1 - xc4) (zeroFluxSkewVec poly4 xc4 q 0) = 0 :=
      by rw [hz 0, map_zero]
    rw [zeroFluxSkewVec_def, show finRotate 4 0 = 1 by decide,
      show (finRotate 4).symm 0 = 3 by decide] at h0
    simp only [stdPlaneOrientation_areaForm_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linarith
  have eq2 : (-2 * q 1) * stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) =
      (q 2 - q 1) * stdPlaneOrientation.areaForm (poly4 2 - xc4) (poly4 3 - xc4) := by
    have h2 : stdPlaneOrientation.areaForm (poly4 3 - xc4) (zeroFluxSkewVec poly4 xc4 q 2) = 0 :=
      by rw [hz 2, map_zero]
    rw [zeroFluxSkewVec_def, show finRotate 4 2 = 3 by decide,
      show (finRotate 4).symm 2 = 1 by decide] at h2
    simp only [stdPlaneOrientation_areaForm_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢; linarith
  have h13_neg : stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) < 0 := by
    have hp : 0 < 2 * q 3 * stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) := by
      rw [eq0]; exact mul_pos (by linarith) hA01
    nlinarith
  have h13_pos : 0 < stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) := by
    have hp : 0 < (-2 * q 1) * stdPlaneOrientation.areaForm (poly4 1 - xc4) (poly4 3 - xc4) := by
      rw [eq2]; exact mul_pos (by linarith) hA23
    nlinarith
  linarith

/-- **Unconditional Inf-Sup Nondegeneracy on Convex Quadrilaterals** (`n = 4`). -/
theorem isInfSupNondegenerate_of_four
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (hn : n = 4) : IsInfSupNondegenerate hpoly hxc := by
  subst hn; rw [isInfSupNondegenerate_iff_zeroFluxSkewVec]; intro q hz
  have hq0 : q 0 = 0 := by
    rcases lt_trichotomy (q 0) 0 with hneg | heq | hpos
    · exfalso
      have hz_neg : ∀ i : Fin 4, zeroFluxSkewVec poly xc (-q) i = 0 := fun i ↦ by
        rw [zeroFluxSkewVec_neg, hz i, neg_zero]
      exact not_zeroFluxSkewVec_eq_zero_of_pos_four hpoly hxc hz_neg (by simp [hneg])
    · exact heq
    · exact (not_zeroFluxSkewVec_eq_zero_of_pos_four hpoly hxc hz hpos).elim
  have hc1 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 1)
  have hc2 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 2)
  have hc3 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero hpoly hxc (hz 3)
  rw [show (finRotate 4).symm 1 = 0 by decide, hq0, mul_zero] at hc1
  have hq1 : q 1 = 0 := (mul_eq_zero.mp hc1).resolve_left
    (fanCellTriangle_volume_pos hpoly hxc 1).ne'
  rw [show (finRotate 4).symm 2 = 1 by decide, hq1, mul_zero] at hc2
  have hq2 : q 2 = 0 := (mul_eq_zero.mp hc2).resolve_left
    (fanCellTriangle_volume_pos hpoly hxc 2).ne'
  rw [show (finRotate 4).symm 3 = 2 by decide, hq2, mul_zero] at hc3
  have hq3 : q 3 = 0 := (mul_eq_zero.mp hc3).resolve_left
    (fanCellTriangle_volume_pos hpoly hxc 3).ne'
  ext i; fin_cases i <;> assumption

/-- **Unconditional Inf-Sup Nondegeneracy for `Odd n ∨ n = 4`**. -/
theorem isInfSupNondegenerate_of_odd_or_four
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (hn : Odd n ∨ n = 4) : IsInfSupNondegenerate hpoly hxc :=
  hn.elim (isInfSupNondegenerate_of_odd hpoly hxc) (isInfSupNondegenerate_of_four hpoly hxc)

/-- **Unconditional Mixed Stress Reconstruction Well-Posedness for `Odd n ∨ n = 4`**: for every
strictly positively convex $n$-gon `poly`, every interior center `xc ∈ interior (poly.hull ℝ)`, and
every boundary traction datum `bdryData`, if `Odd n ∨ n = 4`, then `IsReconstructionSolution`
admits a unique solution pair `(σ, p) ∈ BrokenCellRT0 n × CellP0Space n`. -/
theorem existsUnique_isReconstructionSolution_of_odd_or_four
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (hn : Odd n ∨ n = 4) (bdryData : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃! sp : BrokenCellRT0 n × CellP0Space n,
      IsReconstructionSolution hpoly hxc bdryData sp.1 sp.2 :=
  (existsUnique_isReconstructionSolution_iff hpoly hxc).mp
    (isInfSupNondegenerate_of_odd_or_four hpoly hxc hn) bdryData

end InfSupAndWellPosedness

end Papers.arxiv_2510_13021

end
