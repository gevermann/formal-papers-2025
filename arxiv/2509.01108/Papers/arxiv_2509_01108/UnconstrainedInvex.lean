module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vsevolod I. Ivanov,
"Multiobjective Programming and Weighting Scalar Problem", arXiv:2509.01108 (v1),
https://arxiv.org/abs/2509.01108. Original paper copyright (c) 2025 Vsevolod I. Ivanov,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.01108/README.md.
-/

public import Papers.arxiv_2509_01108.Preliminaries

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.Motzkin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Unconstrained Multiobjective Programming: Invexity, Strict Invexity, and Linear Scalarization

This module formalizes Proposition 3 from Section 2 and all of Section 3 (Unconstrained
multiobjective programming problems) of Vsevolod I. Ivanov, *"Multiobjective Programming and
Weighting Scalar Problem"*, `arXiv:2509.01108v1`:

1. **Vector invexity (`Papers.«arxiv-2509.01108».IsInvexOn`)**: Fréchet differentiable vector
   objectives on open sets `S ⊆ EuclideanSpace ℝ (Fin s)` admitting `η` with
   `jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x`, kernel/derivative/gradient equivalences, convexity
   sufficiency, absolute-value non-differentiability benchmark, and Proposition 3 (`\label{pr1}`).
2. **Ivanov's bi-objective example (`Papers.«arxiv-2509.01108».ivanovExampleObj`, `\label{ex1}`)**:
   piecewise quadratic/quartic flat-valley map vanishing on `[-1, 1]`, proving differentiability,
   convexity, invexity, coincidence of weakly efficient, vector critical, and positive-weight
   scalar solution sets with `[-1, 1]`, and insolvability of Gordan's system `\eqref{2}` at
   `x̄ = 0`.
3. **Strict invexity (`Papers.«arxiv-2509.01108».IsStrictlyInvexOn`) and scalarization
   equivalences**: strict invexity API, unique scalar optimality equivalence (`\label{th2}`),
   global scalar optimality equivalence (`\label{th3}`, `\label{th1}`), and multiplier-mismatch
   counterexample.
4. **Non-convex `2 × 2` strictly invex witness**: non-convex cubic-reparameterized witness on
   `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all hypotheses at explicit simplex weights.

## Main declarations (in `namespace Papers.«arxiv-2509.01108»`)

- `IsInvexOn`, `isInvexOn_iff_exists_kernel`, `isInvexOn_iff_fderiv`, `isInvexOn_iff_gradient`,
  `isInvexOn_of_convexOn`, `not_isInvexOn_abs`,
  `IsInvexOn.isWeightingGlobalSol_of_isVectorCriticalPoint`.
- `ivanovExampleCoord1`, `ivanovExampleCoord2`, `ivanovExampleObj`,
  `differentiable_ivanovExampleCoord1`, `differentiable_ivanovExampleCoord2`,
  `differentiable_ivanovExampleObj`, `convexOn_ivanovExampleCoord1`, `convexOn_ivanovExampleCoord2`,
  `isInvexOn_ivanovExampleObj`, `weaklyEfficient_ivanovExampleObj_iff`,
  `exists_isVectorCriticalPoint_ivanovExampleObj_iff`, `weightingGlobalSol_ivanovExampleObj_eq`,
  `not_exists_gordan_system_ivanovExampleObj`.
- `IsStrictlyInvexOn`, `isStrictlyInvexOn_iff_exists_kernel`, `isStrictlyInvexOn_iff_fderiv`,
  `isStrictlyInvexOn_iff_gradient`, `IsStrictlyInvexOn.isInvexOn`,
  `isStrictlyInvexOn_of_strictConvexOn`, `not_isStrictlyInvexOn_ivanovExampleObj`,
  `IsStrictlyInvexOn.isUniqueWeightingGlobalSol_of_isVectorCriticalPoint`.
- `forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn`,
  `forall_stdSimplex_isVectorCriticalPoint_isUniqueSol_iff_isStrictlyInvexOn`,
  `forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn`,
  `forall_stdSimplex_isVectorCriticalPoint_isGlobalSol_iff_isInvexOn`,
  `forall_isVectorCriticalPoint_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isInvexOn`,
  `exists_not_isInvexOn_forall_isVectorCriticalPoint_exists_other_lam`,
  `exists_nonconvex_isStrictlyInvexOn_witness_fin_two`.

## Source correspondence

Corresponds to `ScalarizationMultiobjective.tex` (`arXiv:2509.01108v1`), Section 2 (Proposition 3)
and Section 3 (Unconstrained multiobjective programming problems):

- Proposition 3 (`\label{pr1}`): `IsInvexOn.isWeightingGlobalSol_of_isVectorCriticalPoint`.
- Definition 3 (invex vector function): `IsInvexOn`, `isInvexOn_iff_exists_kernel`,
  `isInvexOn_iff_fderiv`, `isInvexOn_iff_gradient`, `isInvexOn_of_convexOn`,
  `not_isInvexOn_abs`.
- Quoted Theorem 2.4 (`\label{th1}`) and same-multiplier clarification:
  `forall_isVectorCriticalPoint_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isInvexOn`,
  `exists_not_isInvexOn_forall_isVectorCriticalPoint_exists_other_lam`.
- Example 1 (`\label{ex1}`): `ivanovExampleCoord1`, `ivanovExampleCoord2`, `ivanovExampleObj`,
  `differentiable_ivanovExampleObj`, `isInvexOn_ivanovExampleObj`,
  `weaklyEfficient_ivanovExampleObj_iff`, `exists_isVectorCriticalPoint_ivanovExampleObj_iff`,
  `weightingGlobalSol_ivanovExampleObj_eq`, `not_exists_gordan_system_ivanovExampleObj`.
- Definition 4 (strictly invex vector function): `IsStrictlyInvexOn`,
  `isStrictlyInvexOn_iff_exists_kernel`, `IsStrictlyInvexOn.isInvexOn`.
- Theorem 1 (`\label{th2}`):
  `forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn`,
  `forall_stdSimplex_isVectorCriticalPoint_isUniqueSol_iff_isStrictlyInvexOn`.
- Theorem 2 (`\label{th3}`):
  `forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn`,
  `forall_stdSimplex_isVectorCriticalPoint_isGlobalSol_iff_isInvexOn`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01108

open Multiobjective
open scoped Topology Matrix RealInnerProductSpace

/-! ### Invex vector functions and scalarization sufficiency -/

private lemma fderiv_le_sub_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} (hv : ConvexOn ℝ S v) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hd : DifferentiableAt ℝ v x) :
    fderiv ℝ v x (y - x) ≤ v y - v x := by
  let A : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hc : ConvexOn ℝ (A ⁻¹' S) (v ∘ A) := hv.comp_affineMap A
  have h0 : (0 : ℝ) ∈ A ⁻¹' S := by simpa [A] using hx
  have h1 : (1 : ℝ) ∈ A ⁻¹' S := by simpa [A] using hy
  have hD : HasDerivAt (v ∘ A) (fderiv ℝ v x (y - x)) 0 := by
    have hA0 : A 0 = x := AffineMap.lineMap_apply_zero x y
    have hvA : HasFDerivAt v (fderiv ℝ v x) (A 0) := hA0.symm ▸ hd.hasFDerivAt
    exact hvA.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  simpa [slope_def_field, A] using hc.le_slope_of_hasDerivAt h0 h1 zero_lt_one hD

section Invex

variable {s n : ℕ} {S : Set (EuclideanSpace ℝ (Fin s))}
  {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}

/-- A vector function `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ` is *invex* on `S` if `S` is open,
`f` is Fréchet differentiable on `S`, and for all `x ∈ S` and `y ∈ S` there exists a vector
`η : EuclideanSpace ℝ (Fin s)` such that `jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x`. -/
def IsInvexOn (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) : Prop :=
  IsOpen S ∧ DifferentiableOn ℝ f S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∃ η : EuclideanSpace ℝ (Fin s),
      jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x

/-- Definitional equality for `Papers.«arxiv-2509.01108».IsInvexOn`. -/
theorem isInvexOn_def (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) :
    IsInvexOn S f = (IsOpen S ∧ DifferentiableOn ℝ f S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∃ η : EuclideanSpace ℝ (Fin s), jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x) :=
  rfl

@[simp, grind =]
theorem isInvexOn_iff : IsInvexOn S f ↔ IsOpen S ∧ DifferentiableOn ℝ f S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∃ η : EuclideanSpace ℝ (Fin s), jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x :=
  Iff.rfl

/-- Openness projection for `IsInvexOn`. -/
theorem IsInvexOn.isOpen (h : IsInvexOn S f) : IsOpen S := h.1

/-- Fréchet differentiability projection for `IsInvexOn`. -/
theorem IsInvexOn.differentiableOn (h : IsInvexOn S f) : DifferentiableOn ℝ f S := h.2.1

/-- Kernel-vector existence projection for `IsInvexOn`. -/
theorem IsInvexOn.exists_eta (h : IsInvexOn S f)
    {x y : EuclideanSpace ℝ (Fin s)} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ η : EuclideanSpace ℝ (Fin s), jacobianMatrix f x *ᵥ η.ofLp ≤ f y - f x :=
  h.2.2 x hx y hy

/-- Equivalence between `IsInvexOn` and existence of an explicit kernel map
`η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)`. -/
theorem isInvexOn_iff_exists_kernel :
    IsInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ S, ∀ y ∈ S, jacobianMatrix f x *ᵥ (η x y).ofLp ≤ f y - f x := by
  classical
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun x y ↦ if hx : x ∈ S then if hy : y ∈ S then (h x hx y hy).choose else 0 else 0,
      fun x hx y hy ↦ by simp [hx, hy, (h x hx y hy).choose_spec]⟩,
      fun ⟨η, hη⟩ x hx y hy ↦ ⟨η x y, hη x hx y hy⟩⟩

/-- Coordinate Fréchet-derivative characterization of `IsInvexOn`. -/
theorem isInvexOn_iff_fderiv :
    IsInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∀ x ∈ S, ∀ y ∈ S, ∃ η : EuclideanSpace ℝ (Fin s),
          ∀ i : Fin n, fderiv ℝ (fun z ↦ f z i) x η ≤ f y i - f x i := by
  simp only [isInvexOn_iff, Pi.le_def, jacobianMatrix_mulVec_ofLp, Pi.sub_apply]

/-- Coordinate gradient characterization of `IsInvexOn`. -/
theorem isInvexOn_iff_gradient :
    IsInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∀ x ∈ S, ∀ y ∈ S, ∃ η : EuclideanSpace ℝ (Fin s),
          ∀ i : Fin n, ⟪gradient (fun z ↦ f z i) x, η⟫ ≤ f y i - f x i := by
  simp only [isInvexOn_iff, Pi.le_def, jacobianMatrix_mulVec_ofLp_eq_inner_gradient, Pi.sub_apply]

/-- Every Fréchet differentiable vector function on an open set `S` whose coordinate functions are
convex on `S` is invex on `S` (with standard kernel `η(x, y) = y - x`). -/
theorem isInvexOn_of_convexOn (hS : IsOpen S) (hf : DifferentiableOn ℝ f S)
    (hconv : ∀ i : Fin n, ConvexOn ℝ S (fun x ↦ f x i)) :
    IsInvexOn S f := by
  rw [isInvexOn_iff_fderiv]
  refine ⟨hS, hf, fun x hx y hy ↦ ⟨y - x, fun i ↦ ?_⟩⟩
  have hdiff_i : DifferentiableAt ℝ (fun z ↦ f z i) x :=
    differentiableAt_pi.mp (hf.differentiableAt (hS.mem_nhds hx)) i
  exact fderiv_le_sub_of_convexOn (hconv i) hx hy hdiff_i

/-- If `f` is invex on `S` and `(x, lam)` is a vector critical point for `f` on `S`, then `x` is a
global solution of the weighting scalar problem `(P_λ)` on `S`. -/
theorem IsInvexOn.isWeightingGlobalSol_of_isVectorCriticalPoint
    {x : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (hinv : IsInvexOn S f) (hcrit : IsVectorCriticalPoint S f x lam) :
    IsWeightingGlobalSol S f lam x := by
  rw [isWeightingGlobalSol_iff_dotProduct_sub_nonneg]
  refine ⟨hcrit.mem, fun y hy ↦ ?_⟩
  obtain ⟨η, hη⟩ := hinv.exists_eta hcrit.mem hy
  have hle : lam ⬝ᵥ (jacobianMatrix f x *ᵥ η.ofLp) ≤ lam ⬝ᵥ (f y - f x) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hη i) (hcrit.nonneg i)
  rwa [← vecMul_jacobianMatrix_dotProduct_ofLp, hcrit.vecMul_jacobianMatrix_eq_zero,
    zero_dotProduct] at hle

end Invex

/-- Non-differentiable convex functions are excluded from `IsInvexOn`: `x ↦ ![|x 0|]` on
`EuclideanSpace ℝ (Fin 1)` is not invex on `Set.univ` because it fails Fréchet differentiability
at `0`. -/
theorem not_isInvexOn_abs :
    ¬ IsInvexOn Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ![|x 0|]) := by
  intro hinv
  have hf : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ![|x 0|]) :=
    differentiableOn_univ.mp hinv.differentiableOn
  have hd0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) 0 := by
    simpa using differentiableAt_pi.mp (hf 0) 0
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hcomp : DifferentiableAt ℝ ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) ∘ ι) 0 :=
    DifferentiableAt.comp 0 (by simpa [ι] using hd0) ι.differentiableAt
  have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [ι])
  have hhas := habs.hasDerivAt
  have hneg : HasDerivAt (fun t : ℝ ↦ |t|) (-deriv (fun t : ℝ ↦ |t|) 0) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ |t|) (deriv (fun t : ℝ ↦ |t|) 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hhas
    simpa only [Function.comp_def, abs_neg, mul_neg, mul_one] using
      h0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have hd_zero : deriv (fun t : ℝ ↦ |t|) 0 = 0 := by linarith [hhas.unique hneg]
  have hslope := hhas.tendsto_slope_zero_right
  rw [hd_zero] at hslope
  obtain ⟨t, ht_lt, ht_pos⟩ :=
    ((hslope.eventually (Iio_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
  have ht_pos' : 0 < t := ht_pos
  simp only [zero_add, abs_zero, sub_zero, abs_of_pos ht_pos', smul_eq_mul,
    inv_mul_cancel₀ ht_pos'.ne', lt_self_iff_false] at ht_lt

/-! ### Ivanov's flat-valley bi-objective example (`s = 1, n = 2`) -/

section IvanovExample

/-- First coordinate objective `f₁ : ℝ → ℝ` of Ivanov's bi-objective example, equal to `(t + 1)²`
for `t < -1`, `0` on `[-1, 1]`, and `(t - 1)²` for `t > 1`. -/
noncomputable def ivanovExampleCoord1 (t : ℝ) : ℝ :=
  if t < -1 then (t + 1) ^ 2 else if t ≤ 1 then 0 else (t - 1) ^ 2

/-- Definitional equality for `Papers.«arxiv-2509.01108».ivanovExampleCoord1`. -/
theorem ivanovExampleCoord1_def (t : ℝ) :
    ivanovExampleCoord1 t =
      if t < -1 then (t + 1) ^ 2 else if t ≤ 1 then 0 else (t - 1) ^ 2 :=
  rfl

/-- Second coordinate objective `f₂ : ℝ → ℝ` of Ivanov's bi-objective example, equal to `(t + 1)⁴`
for `t < -1`, `0` on `[-1, 1]`, and `(t - 1)⁴` for `t > 1`. -/
noncomputable def ivanovExampleCoord2 (t : ℝ) : ℝ :=
  if t < -1 then (t + 1) ^ 4 else if t ≤ 1 then 0 else (t - 1) ^ 4

/-- Definitional equality for `Papers.«arxiv-2509.01108».ivanovExampleCoord2`. -/
theorem ivanovExampleCoord2_def (t : ℝ) :
    ivanovExampleCoord2 t =
      if t < -1 then (t + 1) ^ 4 else if t ≤ 1 then 0 else (t - 1) ^ 4 :=
  rfl

/-- Algebraic identity `f₂(t) = (f₁(t))²` for Ivanov's bi-objective example. -/
@[simp, grind =]
theorem ivanovExampleCoord2_eq_sq (t : ℝ) :
    ivanovExampleCoord2 t = (ivanovExampleCoord1 t) ^ 2 := by
  rw [ivanovExampleCoord1_def, ivanovExampleCoord2_def]
  split_ifs <;> ring

/-- Vector objective `f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ` of Ivanov's bi-objective example. -/
noncomputable def ivanovExampleObj (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![ivanovExampleCoord1 (x 0), ivanovExampleCoord2 (x 0)]

/-- Definitional equality for `Papers.«arxiv-2509.01108».ivanovExampleObj`. -/
theorem ivanovExampleObj_def (x : EuclideanSpace ℝ (Fin 1)) :
    ivanovExampleObj x = ![ivanovExampleCoord1 (x 0), ivanovExampleCoord2 (x 0)] := rfl

@[simp, grind =]
theorem ivanovExampleObj_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ivanovExampleObj x 0 = ivanovExampleCoord1 (x 0) := rfl

@[simp, grind =]
theorem ivanovExampleObj_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    ivanovExampleObj x 1 = ivanovExampleCoord2 (x 0) := rfl

theorem ivanovExampleCoord1_nonneg (t : ℝ) : 0 ≤ ivanovExampleCoord1 t := by
  rw [ivanovExampleCoord1_def]
  split_ifs <;> positivity

@[simp, grind =]
theorem ivanovExampleCoord1_eq_zero_iff {t : ℝ} :
    ivanovExampleCoord1 t = 0 ↔ t ∈ Set.Icc (-1) 1 := by
  rw [ivanovExampleCoord1_def, Set.mem_Icc]
  split_ifs with h1 h2
  · exact ⟨fun hsq ↦ by nlinarith, fun ⟨hle, _⟩ ↦ by linarith⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨fun hsq ↦ by nlinarith [not_le.mp h2], fun ⟨_, hle⟩ ↦ by linarith [not_le.mp h2]⟩

theorem ivanovExampleCoord1_pos_iff {t : ℝ} :
    0 < ivanovExampleCoord1 t ↔ t ∉ Set.Icc (-1) 1 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, ivanovExampleCoord1_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ivanovExampleCoord1_nonneg t, h⟩⟩

private noncomputable def ivanovDeriv1 (t : ℝ) : ℝ :=
  if t < -1 then 2 * (t + 1) else if t ≤ 1 then 0 else 2 * (t - 1)

private lemma hasDerivAt_ivanovExampleCoord1 (t : ℝ) :
    HasDerivAt ivanovExampleCoord1 (ivanovDeriv1 t) t := by
  rcases lt_trichotomy t (-1) with hlt | rfl | hgt
  · rw [show ivanovDeriv1 t = 2 * (t + 1) by simp [ivanovDeriv1, hlt]]
    have hbase : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (t + 1)) t := by
      simpa [mul_one] using ((hasDerivAt_id t).add_const (1 : ℝ)).fun_pow 2
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s (hs : s < -1)
    simp [ivanovExampleCoord1_def, hs]
  · rw [show ivanovDeriv1 (-1) = 0 by simp [ivanovDeriv1], ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (-1 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have hbase : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) 0 (-1) := by
        simpa using ((hasDerivAt_id (-1 : ℝ)).add_const (1 : ℝ)).fun_pow 2
      refine hbase.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [ivanovExampleCoord1])
      rw [ivanovExampleCoord1_def]
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hs) with hs_lt | rfl
      · simp [hs_lt]
      · norm_num
    · refine (hasDerivWithinAt_const (-1 : ℝ) (Set.Ici (-1)) (0 : ℝ)).congr_of_eventuallyEq ?_
        (by simp [ivanovExampleCoord1])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
        self_mem_nhdsWithin] with s (hs_lt : s < 1) (hs_ge : -1 ≤ s)
      simp [ivanovExampleCoord1_def, not_lt.mpr hs_ge, hs_lt.le]
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · rw [show ivanovDeriv1 t = 0 by simp [ivanovDeriv1, not_lt.mpr hgt.le, hlt1.le]]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with s hs
      simp [ivanovExampleCoord1_def, not_lt.mpr hs.1.le, hs.2.le]
    · rw [show ivanovDeriv1 1 = 0 by simp [ivanovDeriv1], ← hasDerivWithinAt_univ,
        ← Set.Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr_of_eventuallyEq ?_
          (by simp [ivanovExampleCoord1])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
          self_mem_nhdsWithin] with s (hs_gt : -1 < s) (hs_le : s ≤ 1)
        simp [ivanovExampleCoord1_def, not_lt.mpr hs_gt.le, hs_le]
      · have hbase : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) 0 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).fun_pow 2
        refine hbase.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [ivanovExampleCoord1])
        rw [ivanovExampleCoord1_def]
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_gt
        · norm_num
        · simp [not_lt.mpr (by linarith : -1 ≤ s), not_le.mpr hs_gt]
    · rw [show ivanovDeriv1 t = 2 * (t - 1) by
        simp [ivanovDeriv1, not_lt.mpr (by linarith : -1 ≤ t), not_le.mpr hgt1]]
      have hbase : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
        simpa [mul_one] using ((hasDerivAt_id t).sub_const (1 : ℝ)).fun_pow 2
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with s (hs : 1 < s)
      simp [ivanovExampleCoord1_def, not_lt.mpr (by linarith : -1 ≤ s), not_le.mpr hs]

/-- Global differentiability of `ivanovExampleCoord1` on `ℝ`. -/
theorem differentiable_ivanovExampleCoord1 : Differentiable ℝ ivanovExampleCoord1 :=
  fun t ↦ (hasDerivAt_ivanovExampleCoord1 t).differentiableAt

private lemma hasDerivAt_ivanovExampleCoord2 (t : ℝ) :
    HasDerivAt ivanovExampleCoord2 (2 * ivanovExampleCoord1 t * ivanovDeriv1 t) t := by
  have heq : ivanovExampleCoord2 = fun s ↦ (ivanovExampleCoord1 s) ^ 2 :=
    funext ivanovExampleCoord2_eq_sq
  rw [heq]
  simpa [pow_one] using (hasDerivAt_ivanovExampleCoord1 t).fun_pow 2

/-- Global differentiability of `ivanovExampleCoord2` on `ℝ`. -/
theorem differentiable_ivanovExampleCoord2 : Differentiable ℝ ivanovExampleCoord2 :=
  fun t ↦ (hasDerivAt_ivanovExampleCoord2 t).differentiableAt

/-- Global Fréchet differentiability of `ivanovExampleObj` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem differentiable_ivanovExampleObj : Differentiable ℝ ivanovExampleObj := by
  rw [differentiable_pi]
  intro i
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  fin_cases i
  · exact differentiable_ivanovExampleCoord1.comp p₀.differentiable
  · exact differentiable_ivanovExampleCoord2.comp p₀.differentiable

/-- Convexity of `ivanovExampleCoord1` on `Set.univ`. -/
theorem convexOn_ivanovExampleCoord1 : ConvexOn ℝ Set.univ ivanovExampleCoord1 := by
  have hderiv : deriv ivanovExampleCoord1 = ivanovDeriv1 :=
    funext fun t ↦ (hasDerivAt_ivanovExampleCoord1 t).deriv
  refine Monotone.convexOn_univ_of_deriv differentiable_ivanovExampleCoord1 ?_
  rw [hderiv]
  intro a b hab
  dsimp [ivanovDeriv1]
  split_ifs <;> linarith

/-- Convexity of `ivanovExampleCoord2` on `Set.univ`. -/
theorem convexOn_ivanovExampleCoord2 : ConvexOn ℝ Set.univ ivanovExampleCoord2 := by
  have hderiv : deriv ivanovExampleCoord2 = fun t ↦ 2 * ivanovExampleCoord1 t * ivanovDeriv1 t :=
    funext fun t ↦ (hasDerivAt_ivanovExampleCoord2 t).deriv
  have hle0 (t : ℝ) (ht : t ≤ 1) : 2 * ivanovExampleCoord1 t * ivanovDeriv1 t ≤ 0 := by
    have hf1 := ivanovExampleCoord1_nonneg t
    have hd1 : ivanovDeriv1 t ≤ 0 := by dsimp [ivanovDeriv1]; split_ifs <;> linarith
    nlinarith
  have hge0 (t : ℝ) (ht : -1 ≤ t) : 0 ≤ 2 * ivanovExampleCoord1 t * ivanovDeriv1 t := by
    have hf1 := ivanovExampleCoord1_nonneg t
    have hd1 : 0 ≤ ivanovDeriv1 t := by dsimp [ivanovDeriv1]; split_ifs <;> linarith
    nlinarith
  refine Monotone.convexOn_univ_of_deriv differentiable_ivanovExampleCoord2 ?_
  rw [hderiv]
  intro a b hab
  by_cases hb : b < -1
  · have ha : a < -1 := lt_of_le_of_lt hab hb
    simp only [ivanovExampleCoord1_def, ivanovDeriv1, ha, hb, ↓reduceIte]
    nlinarith [sq_nonneg (a + 1), sq_nonneg (b + 1), sq_nonneg (a + b + 2)]
  · by_cases ha : 1 < a
    · have hb1 : 1 < b := lt_of_lt_of_le ha hab
      have ha1 : ¬ a < -1 := not_lt.mpr (by linarith)
      have hb_not_lt : ¬ b < -1 := hb
      simp only [ivanovExampleCoord1_def, ivanovDeriv1, ha1, hb_not_lt,
        not_le.mpr ha, not_le.mpr hb1, ↓reduceIte]
      nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a + b - 2)]
    · exact (hle0 a (not_lt.mp ha)).trans (hge0 b (not_lt.mp hb))

/-- `ivanovExampleObj` is invex on `Set.univ`. -/
theorem isInvexOn_ivanovExampleObj : IsInvexOn Set.univ ivanovExampleObj := by
  refine isInvexOn_of_convexOn isOpen_univ differentiable_ivanovExampleObj.differentiableOn ?_
  intro i
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  fin_cases i
  · exact convexOn_ivanovExampleCoord1.comp_linearMap p₀.toLinearMap
  · exact convexOn_ivanovExampleCoord2.comp_linearMap p₀.toLinearMap

private lemma jacobianMatrix_ivanovExampleObj_zero (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix ivanovExampleObj x 0 0 = ivanovDeriv1 (x 0) := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf : HasFDerivAt (ivanovExampleCoord1 ∘ p₀) (ivanovDeriv1 (p₀ x) • p₀) x :=
    (hasDerivAt_ivanovExampleCoord1 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
  rw [jacobianMatrix_apply]
  change fderiv ℝ (ivanovExampleCoord1 ∘ p₀) x (EuclideanSpace.single 0 1) = _
  rw [hf.fderiv]
  simp [p₀]

private lemma jacobianMatrix_ivanovExampleObj_one (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix ivanovExampleObj x 1 0 =
      2 * ivanovExampleCoord1 (x 0) * ivanovDeriv1 (x 0) := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf : HasFDerivAt (ivanovExampleCoord2 ∘ p₀)
      ((2 * ivanovExampleCoord1 (p₀ x) * ivanovDeriv1 (p₀ x)) • p₀) x :=
    (hasDerivAt_ivanovExampleCoord2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
  rw [jacobianMatrix_apply]
  change fderiv ℝ (ivanovExampleCoord2 ∘ p₀) x (EuclideanSpace.single 0 1) = _
  rw [hf.fderiv]
  simp [p₀]

/-- The weakly efficient points of `ivanovExampleObj` on `Set.univ` are precisely the points `x`
with `x 0 ∈ [-1, 1]`. -/
theorem weaklyEfficient_ivanovExampleObj_iff {x : EuclideanSpace ℝ (Fin 1)} :
    IsWeaklyEfficient Set.univ ivanovExampleObj x ↔ x 0 ∈ Set.Icc (-1) 1 := by
  rw [isWeaklyEfficient_univ_iff]
  constructor
  · intro h
    by_contra hx
    have hpos1 : 0 < ivanovExampleCoord1 (x 0) := ivanovExampleCoord1_pos_iff.mpr hx
    refine h 0 (stronglyDominates_fin_two.mpr ?_)
    have hc0 : ivanovExampleCoord1 0 = 0 :=
      ivanovExampleCoord1_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    simp [hc0, hpos1, sq_pos_of_pos hpos1]
  · intro hx y hdom
    have h0 := (stronglyDominates_fin_two.mp hdom).1
    simp only [ivanovExampleObj_apply_zero, ivanovExampleCoord1_eq_zero_iff.mpr hx] at h0
    exact not_lt_of_ge (ivanovExampleCoord1_nonneg (y 0)) h0

/-- The vector critical points of `ivanovExampleObj` on `Set.univ` are precisely the points `x`
with `x 0 ∈ [-1, 1]`. -/
theorem exists_isVectorCriticalPoint_ivanovExampleObj_iff {x : EuclideanSpace ℝ (Fin 1)} :
    (∃ lam : Fin 2 → ℝ, IsVectorCriticalPoint Set.univ ivanovExampleObj x lam) ↔
      x 0 ∈ Set.Icc (-1) 1 := by
  constructor
  · rintro ⟨lam, hcrit⟩
    have hvec := congrFun hcrit.vecMul_jacobianMatrix_eq_zero 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
      jacobianMatrix_ivanovExampleObj_zero, jacobianMatrix_ivanovExampleObj_one] at hvec
    by_contra hx
    have hpos_f1 : 0 < ivanovExampleCoord1 (x 0) := ivanovExampleCoord1_pos_iff.mpr hx
    have hd_ne : ivanovDeriv1 (x 0) ≠ 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt <;> dsimp [ivanovDeriv1] <;> split_ifs <;> linarith
    have hfac : (lam 0 + 2 * ivanovExampleCoord1 (x 0) * lam 1) * ivanovDeriv1 (x 0) = 0 := by
      linarith
    have hlin := (mul_eq_zero.mp hfac).resolve_right hd_ne
    have hl0_nn : 0 ≤ lam 0 := hcrit.nonneg 0
    have hl1_nn : 0 ≤ lam 1 := hcrit.nonneg 1
    have hl0 : lam 0 = 0 := by nlinarith
    have hl1 : lam 1 = 0 := by nlinarith
    exact hcrit.ne_zero (by ext i; fin_cases i <;> simp [hl0, hl1])
  · intro hx
    have hd1 : ivanovDeriv1 (x 0) = 0 := by simp [ivanovDeriv1, not_lt.mpr hx.1, hx.2]
    refine ⟨![1, 0], Set.mem_univ x, fun i ↦ by fin_cases i <;> norm_num,
      fun h0 ↦ by have h1 := congrFun h0 0; norm_num at h1, ?_⟩
    ext k; rw [Subsingleton.elim k 0]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
      jacobianMatrix_ivanovExampleObj_zero, jacobianMatrix_ivanovExampleObj_one, hd1]
    ring

/-- For every semi-positive weight vector `0 < lam` (`0 ≤ lam` and `lam ≠ 0`), the set of global
solutions of the weighting problem `(P_λ)` for `ivanovExampleObj` on `Set.univ` equals
`{x | x 0 ∈ Set.Icc (-1) 1}`. -/
theorem weightingGlobalSol_ivanovExampleObj_eq {lam : Fin 2 → ℝ} (hlam : 0 < lam) :
    {x | IsWeightingGlobalSol Set.univ ivanovExampleObj lam x} =
      {x | x 0 ∈ Set.Icc (-1) 1} := by
  obtain ⟨hlam0, hlam_ne⟩ := pos_iff_nonneg_and_ne_zero.mp hlam
  have hl0_nn : 0 ≤ lam 0 := hlam0 0
  have hl1_nn : 0 ≤ lam 1 := hlam0 1
  have hc0 : ivanovExampleCoord1 0 = 0 :=
    ivanovExampleCoord1_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  have hw0 : weightedObj lam ivanovExampleObj 0 = 0 := by rw [weightedObj_fin_two]; simp [hc0]
  ext x
  simp only [Set.mem_ofPred_eq, isWeightingGlobalSol_iff_forall_le, Set.mem_univ, true_and,
    forall_const]
  constructor
  · intro hmin
    have hle0 : weightedObj lam ivanovExampleObj x ≤ 0 := hw0 ▸ hmin 0
    rw [weightedObj_fin_two, ivanovExampleObj_apply_zero, ivanovExampleObj_apply_one,
      ivanovExampleCoord2_eq_sq] at hle0
    by_contra hx
    have hf1 : 0 < ivanovExampleCoord1 (x 0) := ivanovExampleCoord1_pos_iff.mpr hx
    have hl0 : lam 0 = 0 := by nlinarith [sq_pos_of_pos hf1]
    have hl1 : lam 1 = 0 := by nlinarith [sq_pos_of_pos hf1]
    exact hlam_ne (by ext i; fin_cases i <;> simp [hl0, hl1])
  · intro hx y
    have hwx : weightedObj lam ivanovExampleObj x = 0 := by
      rw [weightedObj_fin_two]; simp [ivanovExampleCoord1_eq_zero_iff.mpr hx]
    rw [hwx, weightedObj_fin_two, ivanovExampleObj_apply_zero, ivanovExampleObj_apply_one,
      ivanovExampleCoord2_eq_sq]
    exact add_nonneg (mul_nonneg hl0_nn (ivanovExampleCoord1_nonneg (y 0)))
      (mul_nonneg hl1_nn (sq_nonneg _))

/-- At `xBar = 0` and any `x` with `x 0 ∈ [-1, 1]` (such as `x = EuclideanSpace.single 0 1 ≠ 0`),
`jacobianMatrix ivanovExampleObj 0 = 0`, `ivanovExampleObj x - ivanovExampleObj 0 = 0`, and the
homogeneous strict Gordan system `\eqref{2}` has no solution `(η, ξ)`. -/
theorem not_exists_gordan_system_ivanovExampleObj {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ Set.Icc (-1) 1) :
    jacobianMatrix ivanovExampleObj 0 = 0 ∧
      ivanovExampleObj x - ivanovExampleObj 0 = 0 ∧
      ¬ ∃ (η : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ),
        ξ < 0 ∧ ∀ i : Fin 2,
          (jacobianMatrix ivanovExampleObj 0 *ᵥ η.ofLp) i +
            ξ * (ivanovExampleObj x i - ivanovExampleObj 0 i) < 0 := by
  have hz0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
  have hd0 : ivanovDeriv1 0 = 0 := by simp [ivanovDeriv1]
  have hc0 : ivanovExampleCoord1 0 = 0 :=
    ivanovExampleCoord1_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  have hjac : jacobianMatrix ivanovExampleObj 0 = 0 := by
    ext i k; rw [Subsingleton.elim k 0]; fin_cases i
    · change jacobianMatrix ivanovExampleObj 0 0 0 = 0
      rw [jacobianMatrix_ivanovExampleObj_zero, hz0, hd0]
    · change jacobianMatrix ivanovExampleObj 0 1 0 = 0
      rw [jacobianMatrix_ivanovExampleObj_one, hz0, hd0, mul_zero]
  have hdiff : ivanovExampleObj x - ivanovExampleObj 0 = 0 := by
    ext i; fin_cases i <;> simp [ivanovExampleCoord1_eq_zero_iff.mpr hx, hc0]
  refine ⟨hjac, hdiff, ?_⟩
  rintro ⟨η, ξ, -, hlt⟩
  have h0 := hlt 0
  rw [hjac, show ivanovExampleObj x 0 - ivanovExampleObj 0 0 = 0 from congrFun hdiff 0] at h0
  simp at h0

end IvanovExample

/-! ### Strictly invex vector functions -/

section StrictlyInvex

variable {s n : ℕ} {S : Set (EuclideanSpace ℝ (Fin s))}
  {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}

/-- A vector function `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ` is *strictly invex* on `S` if `S`
is open, `f` is Fréchet differentiable on `S`, and for all `x ∈ S` and `y ∈ S` with `y ≠ x` there
exists `η : EuclideanSpace ℝ (Fin s)` such that
`StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x)`. -/
def IsStrictlyInvexOn (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) : Prop :=
  IsOpen S ∧ DifferentiableOn ℝ f S ∧
    ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ∃ η : EuclideanSpace ℝ (Fin s),
      StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x)

/-- Definitional equality for `Papers.«arxiv-2509.01108».IsStrictlyInvexOn`. -/
theorem isStrictlyInvexOn_def (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ) :
    IsStrictlyInvexOn S f = (IsOpen S ∧ DifferentiableOn ℝ f S ∧
      ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ∃ η : EuclideanSpace ℝ (Fin s),
        StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x)) := rfl

@[simp, grind =]
theorem isStrictlyInvexOn_iff : IsStrictlyInvexOn S f ↔ IsOpen S ∧ DifferentiableOn ℝ f S ∧
    ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ∃ η : EuclideanSpace ℝ (Fin s),
      StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x) := Iff.rfl

/-- Openness projection for `IsStrictlyInvexOn`. -/
theorem IsStrictlyInvexOn.isOpen (h : IsStrictlyInvexOn S f) : IsOpen S := h.1

/-- Fréchet differentiability projection for `IsStrictlyInvexOn`. -/
theorem IsStrictlyInvexOn.differentiableOn (h : IsStrictlyInvexOn S f) :
    DifferentiableOn ℝ f S := h.2.1

/-- Strict kernel-vector existence projection for `IsStrictlyInvexOn`. -/
theorem IsStrictlyInvexOn.exists_eta (h : IsStrictlyInvexOn S f)
    {x y : EuclideanSpace ℝ (Fin s)} (hx : x ∈ S) (hy : y ∈ S) (hyx : y ≠ x) :
    ∃ η : EuclideanSpace ℝ (Fin s),
      StronglyDominates (jacobianMatrix f x *ᵥ η.ofLp) (f y - f x) :=
  h.2.2 x hx y hy hyx

/-- Equivalence between `IsStrictlyInvexOn` and existence of an explicit kernel map
`η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)`. -/
theorem isStrictlyInvexOn_iff_exists_kernel :
    IsStrictlyInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∃ η : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s),
          ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
            StronglyDominates (jacobianMatrix f x *ᵥ (η x y).ofLp) (f y - f x) := by
  classical
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ?_, fun ⟨η, hη⟩ x hx y hy hyx ↦ ⟨η x y, hη x hx y hy hyx⟩⟩
  refine ⟨fun x y ↦
    if hx : x ∈ S then if hy : y ∈ S then if hyx : y ≠ x then
      (h x hx y hy hyx).choose else 0 else 0 else 0, fun x hx y hy hyx ↦ ?_⟩
  simpa [hx, hy, hyx] using (h x hx y hy hyx).choose_spec

/-- Coordinate Fréchet-derivative characterization of `IsStrictlyInvexOn`. -/
theorem isStrictlyInvexOn_iff_fderiv :
    IsStrictlyInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ∃ η : EuclideanSpace ℝ (Fin s),
          ∀ i : Fin n, fderiv ℝ (fun z ↦ f z i) x η < f y i - f x i := by
  simp only [isStrictlyInvexOn_iff, stronglyDominates_iff, jacobianMatrix_mulVec_ofLp,
    Pi.sub_apply]

/-- Coordinate gradient characterization of `IsStrictlyInvexOn`. -/
theorem isStrictlyInvexOn_iff_gradient :
    IsStrictlyInvexOn S f ↔
      IsOpen S ∧ DifferentiableOn ℝ f S ∧
        ∀ x ∈ S, ∀ y ∈ S, y ≠ x → ∃ η : EuclideanSpace ℝ (Fin s),
          ∀ i : Fin n, ⟪gradient (fun z ↦ f z i) x, η⟫ < f y i - f x i := by
  simp only [isStrictlyInvexOn_iff, stronglyDominates_iff,
    jacobianMatrix_mulVec_ofLp_eq_inner_gradient, Pi.sub_apply]

/-- Every strictly invex vector function on `S` is invex on `S`. -/
theorem IsStrictlyInvexOn.isInvexOn (h : IsStrictlyInvexOn S f) : IsInvexOn S f := by
  refine ⟨h.isOpen, h.differentiableOn, fun x hx y hy ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx; exact ⟨0, by simp⟩
  · obtain ⟨η, hη⟩ := h.exists_eta hx hy hyx
    exact ⟨η, hη.le⟩

/-- Every Fréchet differentiable vector function on an open set `S` whose coordinate functions are
strictly convex on `S` is strictly invex on `S` (with kernel `η(x, y) = y - x`). -/
theorem isStrictlyInvexOn_of_strictConvexOn (hS : IsOpen S) (hf : DifferentiableOn ℝ f S)
    (hconv : ∀ i : Fin n, StrictConvexOn ℝ S (fun x ↦ f x i)) :
    IsStrictlyInvexOn S f := by
  rw [isStrictlyInvexOn_iff_fderiv]
  refine ⟨hS, hf, fun x hx y hy hyx ↦ ⟨y - x, fun i ↦ ?_⟩⟩
  let A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin s) := AffineMap.lineMap x y
  have hA : Function.Injective A := AffineMap.lineMap_injective ℝ hyx.symm
  have hs := StrictConvexOn.comp_affineMap_of_injective (hconv i) A hA
  have h0 : (0 : ℝ) ∈ A ⁻¹' S := by simpa [A] using hx
  have h1 : (1 : ℝ) ∈ A ⁻¹' S := by simpa [A] using hy
  have hd : DifferentiableAt ℝ (fun z ↦ f z i) x :=
    differentiableAt_pi.mp (hf.differentiableAt (hS.mem_nhds hx)) i
  have hD : HasDerivAt ((fun z ↦ f z i) ∘ A) (fderiv ℝ (fun z ↦ f z i) x (y - x)) 0 := by
    have hA0 : A 0 = x := AffineMap.lineMap_apply_zero x y
    have hvA : HasFDerivAt (fun z ↦ f z i) (fderiv ℝ (fun z ↦ f z i) x) (A 0) :=
      hA0.symm ▸ hd.hasFDerivAt
    exact hvA.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  simpa [slope_def_field, A] using hs.lt_slope_of_hasDerivAt h0 h1 zero_lt_one hD

/-- If `f` is strictly invex on `S` and `(x, lam)` is a vector critical point for `f` on `S`, then
`x` is the unique global solution of the weighting scalar problem `(P_λ)` on `S`. -/
theorem IsStrictlyInvexOn.isUniqueWeightingGlobalSol_of_isVectorCriticalPoint
    {x : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (hsinv : IsStrictlyInvexOn S f) (hcrit : IsVectorCriticalPoint S f x lam) :
    IsUniqueWeightingGlobalSol S f lam x := by
  rw [isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos]
  refine ⟨hcrit.mem, fun y hy hyx ↦ ?_⟩
  obtain ⟨η, hdom⟩ := hsinv.exists_eta hcrit.mem hy hyx
  obtain ⟨i₀, hi₀⟩ := hcrit.exists_pos
  have hlt : lam ⬝ᵥ (jacobianMatrix f x *ᵥ η.ofLp) < lam ⬝ᵥ (f y - f x) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hdom i).le (hcrit.nonneg i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hdom i₀) hi₀⟩
  rwa [← vecMul_jacobianMatrix_dotProduct_ofLp, hcrit.vecMul_jacobianMatrix_eq_zero,
    zero_dotProduct] at hlt

end StrictlyInvex

/-- `ivanovExampleObj` is invex on `Set.univ` yet not strictly invex on `Set.univ`. -/
theorem not_isStrictlyInvexOn_ivanovExampleObj :
    ¬ IsStrictlyInvexOn Set.univ ivanovExampleObj := by
  intro hsinv
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy0 : y ≠ 0 := by
    intro h0
    have hv : y 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun z ↦ z 0) h0
    simp [y] at hv
  have hy_mem : y 0 ∈ Set.Icc (-1 : ℝ) 1 := by simp [y]
  obtain ⟨hjac, hdiff, -⟩ := not_exists_gordan_system_ivanovExampleObj hy_mem
  obtain ⟨η, hdom⟩ := hsinv.exists_eta (Set.mem_univ 0) (Set.mem_univ y) hy0
  have hlt := hdom 0
  rw [hjac, hdiff] at hlt
  simp at hlt

/-! ### Characterizations of invexity and strict invexity via the weighting scalar problem -/

section MainTheorems

variable {s n : ℕ} {S : Set (EuclideanSpace ℝ (Fin s))}
  {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}

/-- **Characterization of strict invexity via unique weighting scalar optimality.** For an open set
`S ⊆ EuclideanSpace ℝ (Fin s)` and Fréchet differentiable `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ`
on `S`, every vector critical point `(x, lam)` is the unique global solution of `(P_λ)` with the
same multiplier `lam` if and only if `f` is strictly invex on `S`. -/
theorem forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S) :
    (∀ x lam, IsVectorCriticalPoint S f x lam → IsUniqueWeightingGlobalSol S f lam x) ↔
      IsStrictlyInvexOn S f := by
  constructor
  · intro h
    refine ⟨hS, hf, fun xBar hxBar x hx hne ↦ ?_⟩
    have hex : ∃ v : Fin s → ℝ, ∀ i : Fin n,
        (jacobianMatrix f xBar *ᵥ v) i < (f x - f xBar) i := by
      rw [(jacobianMatrix f xBar).exists_forall_mulVec_lt_iff (f x - f xBar)]
      intro lam hlam0 hJ hdot
      by_contra hlam_ne
      have hcrit : IsVectorCriticalPoint S f xBar lam :=
        ⟨hxBar, hlam0, hlam_ne, by rwa [← Matrix.mulVec_transpose]⟩
      have hpos : 0 < lam ⬝ᵥ (f x - f xBar) :=
        (isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos.mp (h xBar lam hcrit)).2 x hx hne
      rw [dotProduct_comm] at hpos
      exact not_lt_of_ge hdot hpos
    obtain ⟨v, hv⟩ := hex
    exact ⟨WithLp.toLp 2 v, hv⟩
  · exact fun hsinv _ _ hcrit ↦ hsinv.isUniqueWeightingGlobalSol_of_isVectorCriticalPoint hcrit

/-- Simplex-normalized variant of the strict invexity characterization (`lam ∈ stdSimplexSet n`). -/
theorem forall_stdSimplex_isVectorCriticalPoint_isUniqueSol_iff_isStrictlyInvexOn
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S) :
    (∀ x, ∀ lam ∈ stdSimplexSet n,
      IsVectorCriticalPoint S f x lam → IsUniqueWeightingGlobalSol S f lam x) ↔
      IsStrictlyInvexOn S f := by
  rw [← forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn hS hf]
  refine ⟨fun h x lam hcrit ↦ ?_, fun h x lam _ hcrit ↦ h x lam hcrit⟩
  obtain ⟨i₀, hi₀⟩ := hcrit.exists_pos
  have hsum_pos : 0 < ∑ i, lam i :=
    Finset.sum_pos' (fun i _ ↦ hcrit.nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact (isUniqueWeightingGlobalSol_smul_iff (inv_pos.mpr hsum_pos)).mp
    (h x _ hcrit.normalize_mem_stdSimplexSet hcrit.smul_inv_sum)

/-- **Characterization of invexity via weighting scalar optimality.** For an open set
`S ⊆ EuclideanSpace ℝ (Fin s)` and Fréchet differentiable `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ`
on `S`, every vector critical point `(x, lam)` is a global solution of `(P_λ)` with the same
multiplier `lam` if and only if `f` is invex on `S`. -/
theorem forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S) :
    (∀ x lam, IsVectorCriticalPoint S f x lam → IsWeightingGlobalSol S f lam x) ↔
      IsInvexOn S f := by
  constructor
  · intro h
    refine ⟨hS, hf, fun xBar hxBar x hx ↦ ?_⟩
    have hex : ∃ v : Fin s → ℝ, jacobianMatrix f xBar *ᵥ v ≤ f x - f xBar := by
      rw [(jacobianMatrix f xBar).exists_mulVec_le_iff_not_exists_dual (f x - f xBar)]
      rintro ⟨lam, hlam0, hJ, hdot_lt⟩
      have hcrit : IsVectorCriticalPoint S f xBar lam :=
        ⟨hxBar, hlam0, fun h0 ↦ by simp [h0] at hdot_lt, by rwa [← Matrix.mulVec_transpose]⟩
      exact not_lt_of_ge
        ((isWeightingGlobalSol_iff_dotProduct_sub_nonneg.mp (h xBar lam hcrit)).2 x hx) hdot_lt
    obtain ⟨v, hv⟩ := hex
    exact ⟨WithLp.toLp 2 v, hv⟩
  · exact fun hinv _ _ hcrit ↦ hinv.isWeightingGlobalSol_of_isVectorCriticalPoint hcrit

/-- Simplex-normalized variant of the invexity characterization (`lam ∈ stdSimplexSet n`). -/
theorem forall_stdSimplex_isVectorCriticalPoint_isGlobalSol_iff_isInvexOn
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S) :
    (∀ x, ∀ lam ∈ stdSimplexSet n,
      IsVectorCriticalPoint S f x lam → IsWeightingGlobalSol S f lam x) ↔
      IsInvexOn S f := by
  rw [← forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn hS hf]
  refine ⟨fun h x lam hcrit ↦ ?_, fun h x lam _ hcrit ↦ h x lam hcrit⟩
  obtain ⟨i₀, hi₀⟩ := hcrit.exists_pos
  have hsum_pos : 0 < ∑ i, lam i :=
    Finset.sum_pos' (fun i _ ↦ hcrit.nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact (isWeightingGlobalSol_smul_iff (inv_pos.mpr hsum_pos)).mp
    (h x _ hcrit.normalize_mem_stdSimplexSet hcrit.smul_inv_sum)

/-- **Same-multiplier equivalence for weak efficiency and weighting scalar optimality.** For an
open set `S ⊆ EuclideanSpace ℝ (Fin s)` and Fréchet differentiable `f` on `S`, every vector
critical point `(x, lam)` is weakly efficient on `S` and solves `(P_λ)` with the same multiplier
`lam` if and only if `f` is invex on `S`. -/
theorem forall_isVectorCriticalPoint_isWeaklyEfficient_and_isWeightingGlobalSol_iff_isInvexOn
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S) :
    (∀ x lam, IsVectorCriticalPoint S f x lam →
      IsWeaklyEfficient S f x ∧ IsWeightingGlobalSol S f lam x) ↔
      IsInvexOn S f := by
  rw [← forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn hS hf]
  refine ⟨fun h x lam hcrit ↦ (h x lam hcrit).2, fun h x lam hcrit ↦ ?_⟩
  exact ⟨isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero
    hcrit.nonneg hcrit.ne_zero (h x lam hcrit), h x lam hcrit⟩

end MainTheorems

/-- **Multiplier-mismatch counterexample (`f x = ![0, -(x 0) ^ 2]`).** There exists a smooth
bi-objective map `f` on `Set.univ` that is *not* invex, yet every vector critical point `(x, lam)`
is weakly efficient and solves `(P_{lam'})` for *some* simplex weight `lam' ∈ stdSimplexSet 2`,
demonstrating why the weighting multiplier in the invexity characterization must match `lam`. -/
theorem exists_not_isInvexOn_forall_isVectorCriticalPoint_exists_other_lam :
    ∃ f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ,
      DifferentiableOn ℝ f Set.univ ∧
      (∀ x lam, IsVectorCriticalPoint Set.univ f x lam →
        IsWeaklyEfficient Set.univ f x ∧
        ∃ lam' ∈ stdSimplexSet 2, IsWeightingGlobalSol Set.univ f lam' x) ∧
      ¬ IsInvexOn Set.univ f := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![0, -(p₀ x) ^ 2]
  have hf : Differentiable ℝ f := differentiable_pi.mpr fun i ↦ by fin_cases i <;> simp [f]
  refine ⟨f, hf.differentiableOn, fun x lam hcrit ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [isWeaklyEfficient_univ_iff]
    intro y hdom; have h0 := (stronglyDominates_fin_two.mp hdom).1; simp [f] at h0
  · refine ⟨![1, 0], mem_stdSimplexSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩, ?_⟩
    rw [isWeightingGlobalSol_iff, isMinOn_univ_iff]
    exact ⟨hcrit.mem, fun y ↦ by rw [weightedObj_fin_two, weightedObj_fin_two]; simp [f]⟩
  · intro hinv
    let z0 : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    obtain ⟨η, hη⟩ := (isInvexOn_iff_fderiv.mp hinv).2.2 z0 (Set.mem_univ z0) y (Set.mem_univ y)
    have hderiv1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(p₀ z) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z0 := by
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (p₀ z) ^ 2)
          ((2 * p₀ z0) • p₀) z0 := by
        simpa [Function.comp_def, pow_one] using
          (hasDerivAt_pow 2 (p₀ z0)).comp_hasFDerivAt z0 p₀.hasFDerivAt
      simpa [z0] using hsq.fun_neg
    have h1 := hη 1
    have hf1_eq : (fun z ↦ f z 1) = fun z ↦ -(p₀ z) ^ 2 := rfl
    rw [hf1_eq, hderiv1.fderiv] at h1
    simp [f, p₀, z0, y] at h1
    linarith

/-! ### Non-convex multi-dimensional (`s = 2, n = 2`) strictly invex witness -/

section NonconvexStrictlyInvexWitness

private def cubicPhi (t : ℝ) : ℝ := t + t ^ 3

private lemma hasDerivAt_cubicPhi (t : ℝ) :
    HasDerivAt cubicPhi (1 + 3 * t ^ 2) t := by
  unfold cubicPhi
  simpa [mul_one] using (hasDerivAt_id t).fun_add ((hasDerivAt_id t).fun_pow 3)

private lemma cubicPhi_injective : Function.Injective cubicPhi := by
  intro a b hab
  unfold cubicPhi at hab
  by_contra hne
  have hfac : (a - b) * (1 + (a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hsub | hpos
  · exact hne (sub_eq_zero.mp hsub)
  · nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]

/-- Non-convex multi-dimensional (`s = 2, n = 2`) strictly invex witness constructed via
`φ(t) = t + t³`: exhibits a smooth bi-objective map `f` on `EuclideanSpace ℝ (Fin 2)` whose first
coordinate is genuinely non-convex on `Set.univ`, yet `f` is strictly invex (and hence invex) on
`Set.univ`, and at `xStar = (1/2, 0)` and `lam = (5/16, 11/16) ∈ stdSimplexSet 2` simultaneously
satisfies vector criticality, unique global weighting scalar optimality, Pareto efficiency, and
weak Pareto efficiency. -/
theorem exists_nonconvex_isStrictlyInvexOn_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ),
      ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) ∧
      IsStrictlyInvexOn Set.univ f ∧
      IsInvexOn Set.univ f ∧
      lam ∈ stdSimplexSet 2 ∧
      IsVectorCriticalPoint Set.univ f xStar lam ∧
      IsUniqueWeightingGlobalSol Set.univ f lam xStar ∧
      IsWeightingGlobalSol Set.univ f lam xStar ∧
      IsEfficient Set.univ f xStar ∧
      IsWeaklyEfficient Set.univ f xStar := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦
    if i = 0 then (cubicPhi (p₀ x) - 2) ^ 2 + (cubicPhi (p₁ x)) ^ 2
    else (cubicPhi (p₀ x)) ^ 2 + (cubicPhi (p₁ x)) ^ 2
  let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  let lam : Fin 2 → ℝ := ![5 / 16, 11 / 16]
  have hf_d0 (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun z ↦ f z 0)
        ((2 * (cubicPhi (p₀ x) - 2) * (1 + 3 * (p₀ x) ^ 2)) • p₀ +
          (2 * cubicPhi (p₁ x) * (1 + 3 * (p₁ x) ^ 2)) • p₁) x := by
    have hc0 := (hasDerivAt_cubicPhi (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hc1 := (hasDerivAt_cubicPhi (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt
    refine (?_ : HasFDerivAt (fun z ↦ (cubicPhi (p₀ z) - 2) ^ 2) _ x).fun_add
      (?_ : HasFDerivAt (fun z ↦ (cubicPhi (p₁ z)) ^ 2) _ x)
    · simpa [Function.comp_def, pow_one, smul_smul, mul_assoc] using
        (hasDerivAt_pow 2 (cubicPhi (p₀ x) - 2)).comp_hasFDerivAt x (hc0.sub_const (2 : ℝ))
    · simpa [Function.comp_def, pow_one, smul_smul, mul_assoc] using
        (hasDerivAt_pow 2 (cubicPhi (p₁ x))).comp_hasFDerivAt x hc1
  have hf_d1 (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun z ↦ f z 1)
        ((2 * cubicPhi (p₀ x) * (1 + 3 * (p₀ x) ^ 2)) • p₀ +
          (2 * cubicPhi (p₁ x) * (1 + 3 * (p₁ x) ^ 2)) • p₁) x := by
    have hc0 := (hasDerivAt_cubicPhi (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hc1 := (hasDerivAt_cubicPhi (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt
    refine (?_ : HasFDerivAt (fun z ↦ (cubicPhi (p₀ z)) ^ 2) _ x).fun_add
      (?_ : HasFDerivAt (fun z ↦ (cubicPhi (p₁ z)) ^ 2) _ x)
    · simpa [Function.comp_def, pow_one, smul_smul, mul_assoc] using
        (hasDerivAt_pow 2 (cubicPhi (p₀ x))).comp_hasFDerivAt x hc0
    · simpa [Function.comp_def, pow_one, smul_smul, mul_assoc] using
        (hasDerivAt_pow 2 (cubicPhi (p₁ x))).comp_hasFDerivAt x hc1
  have hf_diff : Differentiable ℝ f :=
    differentiable_pi.mpr <| Fin.forall_fin_two.mpr
      ⟨fun x ↦ (hf_d0 x).differentiableAt, fun x ↦ (hf_d1 x).differentiableAt⟩
  have hnonconv : ¬ ConvexOn ℝ Set.univ (fun x ↦ f x 0) := by
    intro hconv
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 4)
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 4)
    have hmid := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm0 : p₀ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 1 / 2 := by simp [a, b, p₀]; norm_num
    have hm1 : p₁ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 0 := by simp [a, b, p₁]
    dsimp [f] at hmid
    rw [hm0, hm1, show p₀ a = 1 / 4 by simp [a, p₀], show p₁ a = 0 by simp [a, p₁],
      show p₀ b = 3 / 4 by simp [b, p₀], show p₁ b = 0 by simp [b, p₁]] at hmid
    norm_num [cubicPhi] at hmid
  have hsinv : IsStrictlyInvexOn Set.univ f := by
    rw [isStrictlyInvexOn_iff_fderiv]
    refine ⟨isOpen_univ, hf_diff.differentiableOn, fun x _ y _ hyx ↦ ?_⟩
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k ↦
      (cubicPhi (y k) - cubicPhi (x k)) / (1 + 3 * (x k) ^ 2)
    have hη0 : (1 + 3 * (p₀ x) ^ 2) * p₀ η = cubicPhi (p₀ y) - cubicPhi (p₀ x) :=
      mul_div_cancel₀ _ (by positivity)
    have hη1 : (1 + 3 * (p₁ x) ^ 2) * p₁ η = cubicPhi (p₁ y) - cubicPhi (p₁ x) :=
      mul_div_cancel₀ _ (by positivity)
    have hsum_sq_pos : 0 < (cubicPhi (p₀ y) - cubicPhi (p₀ x)) ^ 2 +
        (cubicPhi (p₁ y) - cubicPhi (p₁ x)) ^ 2 := by
      by_contra! hle
      have he0 : cubicPhi (p₀ y) = cubicPhi (p₀ x) := by
        nlinarith [sq_nonneg (cubicPhi (p₀ y) - cubicPhi (p₀ x)),
          sq_nonneg (cubicPhi (p₁ y) - cubicPhi (p₁ x))]
      have he1 : cubicPhi (p₁ y) = cubicPhi (p₁ x) := by
        nlinarith [sq_nonneg (cubicPhi (p₀ y) - cubicPhi (p₀ x)),
          sq_nonneg (cubicPhi (p₁ y) - cubicPhi (p₁ x))]
      apply hyx; ext k; fin_cases k
      · exact cubicPhi_injective he0
      · exact cubicPhi_injective he1
    refine ⟨η, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [(hf_d0 x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, f, ↓reduceIte]
      rw [mul_assoc (2 * (cubicPhi (p₀ x) - 2)), hη0, mul_assoc (2 * cubicPhi (p₁ x)), hη1]
      nlinarith [hsum_sq_pos]
    · rw [(hf_d1 x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, f, one_ne_zero, ↓reduceIte]
      rw [mul_assoc (2 * cubicPhi (p₀ x)), hη0, mul_assoc (2 * cubicPhi (p₁ x)), hη1]
      nlinarith [hsum_sq_pos]
  have hlam_mem : lam ∈ stdSimplexSet 2 := by
    rw [mem_stdSimplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [lam], by norm_num [lam, Fin.sum_univ_two]⟩
  have hcrit : IsVectorCriticalPoint Set.univ f xStar lam := by
    rw [isVectorCriticalPoint_iff_fderiv]
    refine ⟨Set.mem_univ xStar, (mem_stdSimplexSet_iff.mp hlam_mem).1, ?_, ?_⟩
    · intro h0; have hv := congrFun h0 0; norm_num [lam] at hv
    · rw [Fin.sum_univ_two, (hf_d0 xStar).fderiv, (hf_d1 xStar).fderiv]
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, zero_apply,
        show p₀ xStar = 1 / 2 by simp [xStar, p₀], show p₁ xStar = 0 by simp [xStar, p₁],
        lam, cubicPhi, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have huniq := hsinv.isUniqueWeightingGlobalSol_of_isVectorCriticalPoint hcrit
  exact ⟨f, xStar, lam, hnonconv, hsinv, hsinv.isInvexOn, hlam_mem, hcrit, huniq,
    huniq.isWeightingGlobalSol,
    isEfficient_of_isUniqueWeightingGlobalSol (mem_stdSimplexSet_iff.mp hlam_mem).1 huniq,
    isWeaklyEfficient_of_isWeightingGlobalSol hlam_mem huniq.isWeightingGlobalSol⟩

end NonconvexStrictlyInvexWitness

end Papers.arxiv_2509_01108
