module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_09568.Metrics
public import Papers.arxiv_2509_09568.PhaseSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Lorentz Generators, Quadratic Invariants `(u, v, z)`, and Invariant Chain Rule

This module formalizes the canonical Lorentz generators `M_{μν} = ȳ_μ ξ̄_ν - ȳ_ν ξ̄_μ`, the
quadratic Lorentz invariants `u = (1/2) ȳ_μ ȳ^μ`, `v = (1/2) ξ̄_μ ξ̄^μ`, `z = ȳ^μ ξ̄_μ`, their
Poisson algebra relations `{u, v} = z`, `{u, z} = 2 u`, `{v, z} = -2 v`, and the invariant
chain-rule predicate `HasInvariantPartials` together with its closure properties and master
bracket formula from Sections 1 and 2 of `arXiv:2509.09568v1`.

## Main declarations

- `Papers.arxiv_2509_09568.lorentzGen`: canonical Lorentz generator
  `M_{μν}(w) = ȳ_μ(w) ξ̄_ν(w) - ȳ_ν(w) ξ̄_μ(w)`.
- `Papers.arxiv_2509_09568.canonicalBracket_lorentzGen_lorentzGen`,
  `Papers.arxiv_2509_09568.canonicalBracket_lorentzGen_coordYCov`,
  `Papers.arxiv_2509_09568.canonicalBracket_lorentzGen_coordXi`: Lorentz algebra and vector
  transformation laws.
- `Papers.arxiv_2509_09568.invU`, `Papers.arxiv_2509_09568.invV`,
  `Papers.arxiv_2509_09568.invZ`, `Papers.arxiv_2509_09568.invTriple`: Lorentz invariants
  `(u, v, z)` and their Poisson brackets.
- `Papers.arxiv_2509_09568.HasInvariantPartials`: chain-rule characterization of functions of
  `(u, v, z)`, closure under arithmetic/composition/`Real.sqrt`, Lorentz invariance
  `{M_{μν}, f} = 0`, and `{a, b}` bracket expansion.

## Source correspondence

- Section 1, Eqs.– (lines 544–545):
  `canonicalBracket_lorentzGen_lorentzGen`, `canonicalBracket_lorentzGen_coordYCov`,
  `canonicalBracket_lorentzGen_coordXi`.
- Section 2, Eq. (line 598) and Eqs. (2.13)–(2.14) (lines 641–647):
  `lorentzGen`, `invU`, `invV`, `invZ`, `canonicalBracket_invU_invV`,
  `canonicalBracket_invU_invZ`, `canonicalBracket_invV_invZ`,
  `HasInvariantPartials.canonicalBracket_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace

/-! ### 1. Lorentz Generators and Quadratic Invariants -/

section LorentzAndInvariants

variable {ι : Type*} [Fintype ι]

/-- Canonical Lorentz generator `M_{μν}(w) = ȳ_μ(w) ξ̄_ν(w) - ȳ_ν(w) ξ̄_μ(w)` on `PhaseSpace ι`. -/
def lorentzGen (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) : ℝ :=
  coordYCov η μ w * coordXi ν w - coordYCov η ν w * coordXi μ w

theorem lorentzGen_def (η : Matrix ι ι ℝ) (μ ν : ι) :
    lorentzGen η μ ν =
      fun w : PhaseSpace ι ↦ coordYCov η μ w * coordXi ν w - coordYCov η ν w * coordXi μ w :=
  funext fun w ↦ by rw [lorentzGen]

@[grind =] theorem lorentzGen_apply (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    lorentzGen η μ ν w = coordYCov η μ w * coordXi ν w - coordYCov η ν w * coordXi μ w := by
  rw [lorentzGen_def]

/-- Antisymmetry of the Lorentz generators `M_{μν} = -M_{νμ}`. -/
theorem lorentzGen_skew (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    lorentzGen η μ ν w = -lorentzGen η ν μ w := by
  simp only [lorentzGen_apply]; ring

/-- Vanishing of the diagonal Lorentz generators `M_{μμ} = 0`. -/
@[simp] theorem lorentzGen_self (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    lorentzGen η μ μ w = 0 := by
  simp [lorentzGen_apply]

/-- The Lorentz generator `lorentzGen η μ ν` is differentiable on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_lorentzGen (η : Matrix ι ι ℝ) (μ ν : ι) :
    Differentiable ℝ (lorentzGen η μ ν) := by
  rw [lorentzGen_def]
  exact ((differentiable_coordYCov η μ).mul (differentiable_coordXi ν)).sub
    ((differentiable_coordYCov η ν).mul (differentiable_coordXi μ))

@[simp, fun_prop]
theorem differentiableAt_lorentzGen (η : Matrix ι ι ℝ) (μ ν : ι) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (lorentzGen η μ ν) w := (differentiable_lorentzGen η μ ν) w

/-- Quadratic position Lorentz invariant `u(w) = (1/2) ∑ μ, ȳ_μ(w) ȳ^μ(w)`. -/
noncomputable def invU (η : Matrix ι ι ℝ) (w : PhaseSpace ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ, coordYCov η μ w * coordY μ w

theorem invU_def (η : Matrix ι ι ℝ) :
    invU η = fun w : PhaseSpace ι ↦ (1 / 2 : ℝ) * ∑ μ, coordYCov η μ w * coordY μ w :=
  funext fun w ↦ by rw [invU]

@[grind =] theorem invU_apply (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    invU η w = (1 / 2 : ℝ) * ∑ μ, coordYCov η μ w * coordY μ w := by
  rw [invU_def]

theorem invU_eq_minkowskiNormSq (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    invU η w = (1 / 2 : ℝ) * minkowskiNormSq η w.1 := by
  rw [invU_apply, minkowskiNormSq_def, ← inner_lowerVec_right, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordYCov_apply, coordY_apply]

/-- Quadratic momentum Lorentz invariant `v(w) = (1/2) ∑ μ, ξ̄_μ(w) ξ̄^μ(w)`. -/
noncomputable def invV (η : Matrix ι ι ℝ) (w : PhaseSpace ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ, coordXi μ w * coordXiCon η μ w

theorem invV_def (η : Matrix ι ι ℝ) :
    invV η = fun w : PhaseSpace ι ↦ (1 / 2 : ℝ) * ∑ μ, coordXi μ w * coordXiCon η μ w :=
  funext fun w ↦ by rw [invV]

@[grind =] theorem invV_apply (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    invV η w = (1 / 2 : ℝ) * ∑ μ, coordXi μ w * coordXiCon η μ w := by
  rw [invV_def]

theorem invV_eq_minkowskiNormSq (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    invV η w = (1 / 2 : ℝ) * minkowskiNormSq η w.2 := by
  rw [invV_apply, minkowskiNormSq_def, ← inner_raiseVec_right, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordXi_apply, coordXiCon_apply, mul_comm]

/-- Bilinear position-momentum Lorentz invariant `z(w) = ∑ μ, ȳ^μ(w) ξ̄_μ(w)`. -/
def invZ (w : PhaseSpace ι) : ℝ := ∑ μ, coordY μ w * coordXi μ w

theorem invZ_def : invZ = fun w : PhaseSpace ι ↦ ∑ μ, coordY μ w * coordXi μ w :=
  funext fun w ↦ by rw [invZ]

@[grind =] theorem invZ_apply (w : PhaseSpace ι) :
    invZ w = ∑ μ, coordY μ w * coordXi μ w := by
  rw [invZ_def]

theorem invZ_eq_inner (w : PhaseSpace ι) : invZ w = ⟪w.1, w.2⟫_ℝ := by
  rw [invZ_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordY_apply, coordXi_apply, mul_comm]

/-- Bundled Lorentz-invariant triple `(u(w), v(w), z(w)) : ℝ × ℝ × ℝ`. -/
noncomputable def invTriple (η : Matrix ι ι ℝ) (w : PhaseSpace ι) : ℝ × ℝ × ℝ :=
  (invU η w, invV η w, invZ w)

theorem invTriple_def (η : Matrix ι ι ℝ) :
    invTriple η = fun w : PhaseSpace ι ↦ (invU η w, invV η w, invZ w) :=
  funext fun w ↦ by rw [invTriple]

@[grind =] theorem invTriple_apply (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    invTriple η w = (invU η w, invV η w, invZ w) := by
  rw [invTriple_def]

/-- Differentiability of `invU η` on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_invU (η : Matrix ι ι ℝ) : Differentiable ℝ (invU η) := by
  rw [invU_def]
  exact (Differentiable.fun_sum fun μ _ ↦
    (differentiable_coordYCov η μ).mul (differentiable_coordY μ)).const_mul (1 / 2 : ℝ)

@[simp, fun_prop] theorem differentiableAt_invU (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (invU η) w := (differentiable_invU η) w

/-- Differentiability of `invV η` on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_invV (η : Matrix ι ι ℝ) : Differentiable ℝ (invV η) := by
  rw [invV_def]
  exact (Differentiable.fun_sum fun μ _ ↦
    (differentiable_coordXi μ).mul (differentiable_coordXiCon η μ)).const_mul (1 / 2 : ℝ)

@[simp, fun_prop] theorem differentiableAt_invV (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    DifferentiableAt ℝ (invV η) w := (differentiable_invV η) w

/-- Differentiability of `invZ` on `PhaseSpace ι`. -/
@[fun_prop] theorem differentiable_invZ : Differentiable ℝ (invZ (ι := ι)) := by
  rw [invZ_def]
  exact Differentiable.fun_sum fun μ _ ↦ (differentiable_coordY μ).mul (differentiable_coordXi μ)

@[simp, fun_prop] theorem differentiableAt_invZ (w : PhaseSpace ι) :
    DifferentiableAt ℝ (invZ (ι := ι)) w := differentiable_invZ w

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Equality `∑ μ, ȳ_μ ξ̄^μ = z` under `IsMinkowskiMetric η`. -/
theorem invZ_eq_cov_con (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    (∑ μ, coordYCov η μ w * coordXiCon η μ w) = invZ w := by
  have h := inner_lowerVec_raiseVec hη w.1 w.2
  rw [← invZ_eq_inner] at h
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordYCov_apply, coordXiCon_apply, mul_comm]

@[simp] theorem partialY_lorentzGen (η : Matrix ι ι ℝ) (ρ μ ν : ι) (w : PhaseSpace ι) :
    partialY ρ (lorentzGen η μ ν) w = η μ ρ * coordXi ν w - η ν ρ * coordXi μ w := by
  rw [lorentzGen_def, partialY_sub ρ
      ((differentiableAt_coordYCov η μ w).fun_mul (differentiableAt_coordXi ν w))
      ((differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordXi μ w)),
    partialY_mul ρ (differentiableAt_coordYCov η μ w) (differentiableAt_coordXi ν w),
    partialY_mul ρ (differentiableAt_coordYCov η ν w) (differentiableAt_coordXi μ w)]
  simp only [partialY_coordXi, mul_zero, partialY_coordYCov, zero_add]; ring

@[simp] theorem partialXi_lorentzGen (η : Matrix ι ι ℝ) (ρ μ ν : ι) (w : PhaseSpace ι) :
    partialXi ρ (lorentzGen η μ ν) w =
      (if ν = ρ then 1 else 0) * coordYCov η μ w -
        (if μ = ρ then 1 else 0) * coordYCov η ν w := by
  rw [lorentzGen_def, partialXi_sub ρ
      ((differentiableAt_coordYCov η μ w).fun_mul (differentiableAt_coordXi ν w))
      ((differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordXi μ w)),
    partialXi_mul ρ (differentiableAt_coordYCov η μ w) (differentiableAt_coordXi ν w),
    partialXi_mul ρ (differentiableAt_coordYCov η ν w) (differentiableAt_coordXi μ w)]
  simp only [partialXi_coordXi, partialXi_coordYCov, mul_zero, add_zero]; ring

/-- Vector transformation law `{M_{μν}, ȳ_ρ} = η_{μρ} ȳ_ν - η_{νρ} ȳ_μ`. -/
theorem canonicalBracket_lorentzGen_coordYCov (hη : IsMinkowskiMetric η)
    (μ ν ρ : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) (coordYCov η ρ) w =
      η μ ρ * coordYCov η ν w - η ν ρ * coordYCov η μ w := by
  simp only [canonicalBracket_eq_sum, partialY_lorentzGen, partialXi_lorentzGen,
    partialY_coordYCov, partialXi_coordYCov, mul_zero, zero_sub, sub_mul, ite_mul, one_mul,
    zero_mul]
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [hη.apply_symm ρ ν, hη.apply_symm ρ μ]; ring

omit [DecidableEq ι] in
/-- Vector transformation law `{M_{μν}, ξ̄_ρ} = η_{μρ} ξ̄_ν - η_{νρ} ξ̄_μ`. -/
theorem canonicalBracket_lorentzGen_coordXi (η : Matrix ι ι ℝ)
    (μ ν ρ : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) (coordXi ρ) w =
      η μ ρ * coordXi ν w - η ν ρ * coordXi μ w := by
  classical
  simp [canonicalBracket_eq_sum]

/-- Canonical Lorentz Lie-Poisson algebra relation
`{M_{μν}, M_{ρσ}} = η_{μρ} M_{νσ} - η_{μσ} M_{νρ} - η_{νρ} M_{μσ} + η_{νσ} M_{μρ}`. -/
theorem canonicalBracket_lorentzGen_lorentzGen (hη : IsMinkowskiMetric η)
    (μ ν ρ σ : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) (lorentzGen η ρ σ) w =
      η μ ρ * lorentzGen η ν σ w - η μ σ * lorentzGen η ν ρ w -
        η ν ρ * lorentzGen η μ σ w + η ν σ * lorentzGen η μ ρ w := by
  rw [lorentzGen_def η ρ σ, canonicalBracket_sub_right _
      ((differentiableAt_coordYCov η ρ w).fun_mul (differentiableAt_coordXi σ w))
      ((differentiableAt_coordYCov η σ w).fun_mul (differentiableAt_coordXi ρ w)),
    canonicalBracket_leibniz _ (differentiableAt_coordYCov η ρ w) (differentiableAt_coordXi σ w),
    canonicalBracket_leibniz _ (differentiableAt_coordYCov η σ w) (differentiableAt_coordXi ρ w),
    canonicalBracket_lorentzGen_coordYCov hη, canonicalBracket_lorentzGen_coordYCov hη,
    canonicalBracket_lorentzGen_coordXi, canonicalBracket_lorentzGen_coordXi]
  simp only [lorentzGen_apply]; ring

@[simp] theorem partialY_invU (hη : IsMinkowskiMetric η) (μ : ι) (w : PhaseSpace ι) :
    partialY μ (invU η) w = coordYCov η μ w := by
  rw [invU_def, partialY_const_mul μ (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordY ν w)),
    partialY_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordY ν w))]
  have h : ∀ ν, partialY μ (fun w' ↦ coordYCov η ν w' * coordY ν w') w =
      (if ν = μ then coordYCov η ν w else 0) + η μ ν * coordY ν w := fun ν ↦ by
    rw [partialY_mul μ (differentiableAt_coordYCov η ν w) (differentiableAt_coordY ν w),
      partialY_coordY, partialY_coordYCov, hη.apply_symm ν μ]
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← coordYCov_eq_sum]
  ring

@[simp] theorem partialXi_invU (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    partialXi μ (invU η) w = 0 := by
  rw [invU_def, partialXi_const_mul μ (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordY ν w)),
    partialXi_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordYCov η ν w).fun_mul (differentiableAt_coordY ν w))]
  have h : ∀ ν, partialXi μ (fun w' ↦ coordYCov η ν w' * coordY ν w') w = 0 := fun ν ↦ by
    rw [partialXi_mul μ (differentiableAt_coordYCov η ν w) (differentiableAt_coordY ν w)]; simp
  simp [h]

@[simp] theorem partialY_invV (η : Matrix ι ι ℝ) (μ : ι) (w : PhaseSpace ι) :
    partialY μ (invV η) w = 0 := by
  rw [invV_def, partialY_const_mul μ (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_coordXi ν w).fun_mul (differentiableAt_coordXiCon η ν w)),
    partialY_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordXi ν w).fun_mul (differentiableAt_coordXiCon η ν w))]
  have h : ∀ ν, partialY μ (fun w' ↦ coordXi ν w' * coordXiCon η ν w') w = 0 := fun ν ↦ by
    rw [partialY_mul μ (differentiableAt_coordXi ν w) (differentiableAt_coordXiCon η ν w)]; simp
  simp [h]

@[simp] theorem partialXi_invV (hη : IsMinkowskiMetric η) (μ : ι) (w : PhaseSpace ι) :
    partialXi μ (invV η) w = coordXiCon η μ w := by
  rw [invV_def, partialXi_const_mul μ (1 / 2 : ℝ) (DifferentiableAt.fun_sum fun ν _ ↦
      (differentiableAt_coordXi ν w).fun_mul (differentiableAt_coordXiCon η ν w)),
    partialXi_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordXi ν w).fun_mul (differentiableAt_coordXiCon η ν w))]
  have h : ∀ ν, partialXi μ (fun w' ↦ coordXi ν w' * coordXiCon η ν w') w =
      η μ ν * coordXi ν w + (if ν = μ then coordXiCon η ν w else 0) := fun ν ↦ by
    rw [partialXi_mul μ (differentiableAt_coordXi ν w) (differentiableAt_coordXiCon η ν w),
      partialXi_coordXi, partialXi_coordXiCon, hη.apply_symm ν μ]
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← coordXiCon_eq_sum]
  ring

@[simp] theorem partialY_invZ (μ : ι) (w : PhaseSpace ι) :
    partialY μ invZ w = coordXi μ w := by
  rw [invZ_def, partialY_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordY ν w).fun_mul (differentiableAt_coordXi ν w))]
  have h : ∀ ν, partialY μ (fun w' ↦ coordY ν w' * coordXi ν w') w =
      if ν = μ then coordXi ν w else 0 := fun ν ↦ by
    rw [partialY_mul μ (differentiableAt_coordY ν w) (differentiableAt_coordXi ν w),
      partialY_coordY, partialY_coordXi]
    split_ifs <;> ring
  simp [h]

@[simp] theorem partialXi_invZ (μ : ι) (w : PhaseSpace ι) :
    partialXi μ invZ w = coordY μ w := by
  rw [invZ_def, partialXi_finset_sum μ Finset.univ (fun ν _ ↦
      (differentiableAt_coordY ν w).fun_mul (differentiableAt_coordXi ν w))]
  have h : ∀ ν, partialXi μ (fun w' ↦ coordY ν w' * coordXi ν w') w =
      if ν = μ then coordY ν w else 0 := fun ν ↦ by
    rw [partialXi_mul μ (differentiableAt_coordY ν w) (differentiableAt_coordXi ν w),
      partialXi_coordY, partialXi_coordXi]
    split_ifs <;> ring
  simp [h]

/-- Canonical Poisson bracket `{u, v} = z` of the quadratic Lorentz invariants. -/
theorem canonicalBracket_invU_invV (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    canonicalBracket (invU η) (invV η) w = invZ w := by
  simp only [canonicalBracket_eq_sum, partialY_invU hη, partialXi_invU, partialY_invV,
    partialXi_invV hη, mul_zero, sub_zero]
  exact invZ_eq_cov_con hη w

/-- Canonical Poisson bracket `{u, z} = 2 u` of the Lorentz invariants. -/
theorem canonicalBracket_invU_invZ (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    canonicalBracket (invU η) invZ w = 2 * invU η w := by
  simp only [canonicalBracket_eq_sum, partialY_invU hη, partialXi_invU, partialY_invZ,
    partialXi_invZ, zero_mul, sub_zero, invU_apply]; ring

/-- Canonical Poisson bracket `{v, z} = -2 v` of the Lorentz invariants. -/
theorem canonicalBracket_invV_invZ (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    canonicalBracket (invV η) invZ w = -2 * invV η w := by
  simp only [canonicalBracket_eq_sum, partialY_invV, partialXi_invV hη, partialY_invZ,
    partialXi_invZ, zero_mul, zero_sub, Finset.sum_neg_distrib, invV_apply]
  have h : (∑ μ, coordXiCon η μ w * coordXi μ w) = ∑ μ, coordXi μ w * coordXiCon η μ w :=
    Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
  rw [h]; ring

end LorentzAndInvariants

/-! ### 2. Invariant Chain-Rule Predicate and Bracket Formula -/

section InvariantPartials

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Predicate recording that a scalar function `f : PhaseSpace ι → ℝ` is differentiable at `w`
and its phase-space partial derivatives at `w` have the Lorentz-invariant chain-rule form
`∂f/∂ȳ^μ = du · ȳ_μ + dz · ξ̄_μ` and `∂f/∂ξ̄_μ = dv · ξ̄^μ + dz · ȳ^μ`. -/
structure HasInvariantPartials (η : Matrix ι ι ℝ) (f : PhaseSpace ι → ℝ) (w : PhaseSpace ι)
    (du dv dz : ℝ) : Prop where
  /-- Differentiability of `f` at `w`. -/
  diff : DifferentiableAt ℝ f w
  /-- Chain-rule expansion of `∂f/∂ȳ^μ` at `w`. -/
  partialY_eq : ∀ μ, partialY μ f w = du * coordYCov η μ w + dz * coordXi μ w
  /-- Chain-rule expansion of `∂f/∂ξ̄_μ` at `w`. -/
  partialXi_eq : ∀ μ, partialXi μ f w = dv * coordXiCon η μ w + dz * coordY μ w

/-- Constant functions satisfy `HasInvariantPartials` with `(du, dv, dz) = (0, 0, 0)`. -/
theorem hasInvariantPartials_const (η : Matrix ι ι ℝ) (c : ℝ) (w : PhaseSpace ι) :
    HasInvariantPartials η (fun _ ↦ c) w 0 0 0 where
  diff := differentiableAt_const c
  partialY_eq μ := by simp
  partialXi_eq μ := by simp

/-- The quadratic invariant `invU η` satisfies `HasInvariantPartials` with `(1, 0, 0)`. -/
theorem hasInvariantPartials_invU (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    HasInvariantPartials η (invU η) w 1 0 0 where
  diff := differentiableAt_invU η w
  partialY_eq μ := by simp [partialY_invU hη]
  partialXi_eq μ := by simp

/-- The quadratic invariant `invV η` satisfies `HasInvariantPartials` with `(0, 1, 0)`. -/
theorem hasInvariantPartials_invV (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    HasInvariantPartials η (invV η) w 0 1 0 where
  diff := differentiableAt_invV η w
  partialY_eq μ := by simp
  partialXi_eq μ := by simp [partialXi_invV hη]

/-- The bilinear invariant `invZ` satisfies `HasInvariantPartials` with `(0, 0, 1)`. -/
theorem hasInvariantPartials_invZ (η : Matrix ι ι ℝ) (w : PhaseSpace ι) :
    HasInvariantPartials η invZ w 0 0 1 where
  diff := differentiableAt_invZ w
  partialY_eq μ := by simp
  partialXi_eq μ := by simp

/-- Any differentiable function `F : ℝ × ℝ × ℝ → ℝ` of the invariant triple `(u, v, z)` satisfies
`HasInvariantPartials` via the Fréchet chain rule. -/
theorem hasInvariantPartials_comp_invTriple (hη : IsMinkowskiMetric η)
    {F : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace ι} (hF : DifferentiableAt ℝ F (invTriple η w)) :
    HasInvariantPartials η (fun w' ↦ F (invTriple η w')) w
      (fderiv ℝ F (invTriple η w) (1, 0, 0))
      (fderiv ℝ F (invTriple η w) (0, 1, 0))
      (fderiv ℝ F (invTriple η w) (0, 0, 1)) := by
  have hT : DifferentiableAt ℝ (invTriple η) w := by
    rw [invTriple_def]
    exact (differentiableAt_invU η w).prodMk
      ((differentiableAt_invV η w).prodMk (differentiableAt_invZ w))
  have hfderivT : ∀ dir : PhaseSpace ι,
      fderiv ℝ (invTriple η) w dir =
        (fderiv ℝ (invU η) w dir, fderiv ℝ (invV η) w dir, fderiv ℝ invZ w dir) := fun dir ↦ by
    have hTdef : invTriple η = fun w' ↦ (invU η w', (invV η w', invZ w')) := invTriple_def η
    rw [hTdef, (differentiableAt_invU η w).fderiv_prodMk
        ((differentiableAt_invV η w).prodMk (differentiableAt_invZ w)),
      (differentiableAt_invV η w).fderiv_prodMk (differentiableAt_invZ w)]
    rfl
  have hdecomp : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (a b c : ℝ),
      L (a, b, c) = a * L (1, 0, 0) + b * L (0, 1, 0) + c * L (0, 0, 1) := fun L a b c ↦ by
    have heq : ((a, b, c) : ℝ × ℝ × ℝ) =
        a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) +
          c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [heq]
    simp only [map_add, map_smul, smul_eq_mul]
  refine ⟨hF.comp w hT, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [partialY_def]
    change fderiv ℝ (F ∘ invTriple η) w (dirY μ) = _
    rw [fderiv_comp w hF hT, ContinuousLinearMap.comp_apply, hfderivT (dirY μ),
      ← partialY_def, ← partialY_def, ← partialY_def, hdecomp,
      partialY_invU hη, partialY_invV, partialY_invZ]
    ring
  · rw [partialXi_def]
    change fderiv ℝ (F ∘ invTriple η) w (dirXi μ) = _
    rw [fderiv_comp w hF hT, ContinuousLinearMap.comp_apply, hfderivT (dirXi μ),
      ← partialXi_def, ← partialXi_def, ← partialXi_def, hdecomp,
      partialXi_invU, partialXi_invV hη, partialXi_invZ]
    ring

/-- Closure of `HasInvariantPartials` under pointwise addition. -/
theorem HasInvariantPartials.add {f g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {duf dvf dzf dug dvg dzg : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf)
    (hg : HasInvariantPartials η g w dug dvg dzg) :
    HasInvariantPartials η (fun w' ↦ f w' + g w') w
      (duf + dug) (dvf + dvg) (dzf + dzg) where
  diff := hf.diff.add hg.diff
  partialY_eq μ := by rw [partialY_add μ hf.diff hg.diff, hf.partialY_eq, hg.partialY_eq]; ring
  partialXi_eq μ := by rw [partialXi_add μ hf.diff hg.diff, hf.partialXi_eq, hg.partialXi_eq]; ring

/-- Closure of `HasInvariantPartials` under pointwise subtraction. -/
theorem HasInvariantPartials.sub {f g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {duf dvf dzf dug dvg dzg : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf)
    (hg : HasInvariantPartials η g w dug dvg dzg) :
    HasInvariantPartials η (fun w' ↦ f w' - g w') w
      (duf - dug) (dvf - dvg) (dzf - dzg) where
  diff := hf.diff.sub hg.diff
  partialY_eq μ := by rw [partialY_sub μ hf.diff hg.diff, hf.partialY_eq, hg.partialY_eq]; ring
  partialXi_eq μ := by rw [partialXi_sub μ hf.diff hg.diff, hf.partialXi_eq, hg.partialXi_eq]; ring

/-- Closure of `HasInvariantPartials` under scalar multiplication. -/
theorem HasInvariantPartials.const_mul (c : ℝ) {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {du dv dz : ℝ} (hf : HasInvariantPartials η f w du dv dz) :
    HasInvariantPartials η (fun w' ↦ c * f w') w (c * du) (c * dv) (c * dz) where
  diff := hf.diff.const_mul c
  partialY_eq μ := by rw [partialY_const_mul μ c hf.diff, hf.partialY_eq]; ring
  partialXi_eq μ := by rw [partialXi_const_mul μ c hf.diff, hf.partialXi_eq]; ring

/-- Closure of `HasInvariantPartials` under pointwise multiplication. -/
theorem HasInvariantPartials.mul {f g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {duf dvf dzf dug dvg dzg : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf)
    (hg : HasInvariantPartials η g w dug dvg dzg) :
    HasInvariantPartials η (fun w' ↦ f w' * g w') w
      (f w * dug + g w * duf) (f w * dvg + g w * dvf) (f w * dzg + g w * dzf) where
  diff := hf.diff.fun_mul hg.diff
  partialY_eq μ := by rw [partialY_mul μ hf.diff hg.diff, hf.partialY_eq, hg.partialY_eq]; ring
  partialXi_eq μ := by rw [partialXi_mul μ hf.diff hg.diff, hf.partialXi_eq, hg.partialXi_eq]; ring

/-- Closure of `HasInvariantPartials` under pointwise division where `g w ≠ 0`. -/
theorem HasInvariantPartials.div {f g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {duf dvf dzf dug dvg dzg : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf)
    (hg : HasInvariantPartials η g w dug dvg dzg) (hw : g w ≠ 0) :
    HasInvariantPartials η (fun w' ↦ f w' / g w') w
      ((duf * g w - f w * dug) / (g w) ^ 2)
      ((dvf * g w - f w * dvg) / (g w) ^ 2)
      ((dzf * g w - f w * dzg) / (g w) ^ 2) where
  diff := by
    have hdiv : (fun w' ↦ f w' / g w') = fun w' ↦ f w' * (g w')⁻¹ :=
      funext fun w' ↦ div_eq_mul_inv (f w') (g w')
    rw [hdiv]
    exact hf.diff.fun_mul (hg.diff.fun_inv hw)
  partialY_eq μ := by
    rw [partialY_div μ hf.diff hg.diff hw, hf.partialY_eq, hg.partialY_eq]; ring
  partialXi_eq μ := by
    rw [partialXi_div μ hf.diff hg.diff hw, hf.partialXi_eq, hg.partialXi_eq]; ring

/-- Closure of `HasInvariantPartials` under composition with `Real.sqrt` where `f w ≠ 0`. -/
theorem HasInvariantPartials.sqrt {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {du dv dz : ℝ} (hf : HasInvariantPartials η f w du dv dz) (hw : f w ≠ 0) :
    HasInvariantPartials η (fun w' ↦ Real.sqrt (f w')) w
      (du / (2 * Real.sqrt (f w)))
      (dv / (2 * Real.sqrt (f w)))
      (dz / (2 * Real.sqrt (f w))) where
  diff := hf.diff.sqrt hw
  partialY_eq μ := by rw [partialY_sqrt μ hf.diff hw, hf.partialY_eq]; ring
  partialXi_eq μ := by rw [partialXi_sqrt μ hf.diff hw, hf.partialXi_eq]; ring

/-- Metric contraction of `∂f/∂ξ̄_ρ` with `η_{μρ}` for a function satisfying
`HasInvariantPartials`. -/
theorem HasInvariantPartials.sum_eta_mul_partialXi (hη : IsMinkowskiMetric η)
    {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {du dv dz : ℝ}
    (hf : HasInvariantPartials η f w du dv dz) (μ : ι) :
    (∑ ρ, η μ ρ * partialXi ρ f w) = dv * coordXi μ w + dz * coordYCov η μ w := by
  have h1 : (∑ ρ, η μ ρ * partialXi ρ f w) =
      dv * (∑ ρ, η μ ρ * coordXiCon η ρ w) + dz * (∑ ρ, η μ ρ * coordY ρ w) := by
    simp only [hf.partialXi_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have h2 : (∑ ρ, η μ ρ * coordXiCon η ρ w) = coordXi μ w := by
    have h' := lowerVec_raiseVec_apply hη w.2 μ
    simpa only [lowerVec_apply, coordXiCon_apply, coordXi_apply] using h'
  rw [h1, h2, ← coordYCov_eq_sum]

/-- Every function `f` satisfying `HasInvariantPartials` is Lorentz-invariant:
`{M_{μν}, f} = 0`. -/
theorem HasInvariantPartials.canonicalBracket_lorentzGen (hη : IsMinkowskiMetric η)
    {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {du dv dz : ℝ}
    (hf : HasInvariantPartials η f w du dv dz) (μ ν : ι) :
    canonicalBracket (lorentzGen η μ ν) f w = 0 := by
  simp only [canonicalBracket_eq_sum, partialY_lorentzGen, partialXi_lorentzGen]
  have h : (∑ ρ, ((η μ ρ * coordXi ν w - η ν ρ * coordXi μ w) * partialXi ρ f w -
      ((if ν = ρ then 1 else 0) * coordYCov η μ w -
        (if μ = ρ then 1 else 0) * coordYCov η ν w) * partialY ρ f w)) =
      coordXi ν w * (∑ ρ, η μ ρ * partialXi ρ f w) -
      coordXi μ w * (∑ ρ, η ν ρ * partialXi ρ f w) -
      coordYCov η μ w * (∑ ρ, (if ν = ρ then 1 else 0) * partialY ρ f w) +
      coordYCov η ν w * (∑ ρ, (if μ = ρ then 1 else 0) * partialY ρ f w) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [h, hf.sum_eta_mul_partialXi hη μ, hf.sum_eta_mul_partialXi hη ν]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    hf.partialY_eq]
  ring

/-- Lorentz invariance `{M_{μν}, u} = 0`. -/
@[simp] theorem canonicalBracket_lorentzGen_invU (hη : IsMinkowskiMetric η)
    (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) (invU η) w = 0 :=
  (hasInvariantPartials_invU hη w).canonicalBracket_lorentzGen hη μ ν

/-- Lorentz invariance `{M_{μν}, v} = 0`. -/
@[simp] theorem canonicalBracket_lorentzGen_invV (hη : IsMinkowskiMetric η)
    (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) (invV η) w = 0 :=
  (hasInvariantPartials_invV hη w).canonicalBracket_lorentzGen hη μ ν

/-- Lorentz invariance `{M_{μν}, z} = 0`. -/
@[simp] theorem canonicalBracket_lorentzGen_invZ (hη : IsMinkowskiMetric η)
    (μ ν : ι) (w : PhaseSpace ι) :
    canonicalBracket (lorentzGen η μ ν) invZ w = 0 :=
  (hasInvariantPartials_invZ η w).canonicalBracket_lorentzGen hη μ ν

/-- General Poisson bracket formula for two functions of the Lorentz invariants `(u, v, z)`:
`{a, b} = 2 u (∂_u a ∂_z b - ∂_z a ∂_u b) + 2 v (∂_z a ∂_v b - ∂_v a ∂_z b)
+ z (∂_u a ∂_v b - ∂_v a ∂_u b)`. -/
theorem HasInvariantPartials.canonicalBracket_eq (hη : IsMinkowskiMetric η)
    {a b : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dua dva dza dub dvb dzb : ℝ}
    (ha : HasInvariantPartials η a w dua dva dza)
    (hb : HasInvariantPartials η b w dub dvb dzb) :
    canonicalBracket a b w =
      2 * invU η w * (dua * dzb - dza * dub) +
        2 * invV η w * (dza * dvb - dva * dzb) +
        invZ w * (dua * dvb - dva * dub) := by
  simp only [canonicalBracket_eq_sum, ha.partialY_eq, ha.partialXi_eq,
    hb.partialY_eq, hb.partialXi_eq]
  have h : (∑ μ, ((dua * coordYCov η μ w + dza * coordXi μ w) *
        (dvb * coordXiCon η μ w + dzb * coordY μ w) -
      (dva * coordXiCon η μ w + dza * coordY μ w) *
        (dub * coordYCov η μ w + dzb * coordXi μ w))) =
      (dua * dzb - dza * dub) * (∑ μ, coordYCov η μ w * coordY μ w) +
      (dza * dvb - dva * dzb) * (∑ μ, coordXi μ w * coordXiCon η μ w) +
      (dua * dvb - dva * dub) * (∑ μ, coordYCov η μ w * coordXiCon η μ w) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [h, invZ_eq_cov_con hη w, invU_apply, invV_apply]; ring

end InvariantPartials

end Papers.arxiv_2509_09568
end
