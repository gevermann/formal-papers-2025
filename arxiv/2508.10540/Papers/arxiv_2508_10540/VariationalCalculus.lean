module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2508_10540.JetCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Data.Fin.Basic

/-!
# Tensor Symmetrization, Integration by Parts, and Variational Jet Extraction

This module provides total index symmetrization, traceless remainder decomposition, compact-support
integration by parts, ball localization, the fundamental lemma of the calculus of variations, and
pointwise jet-coefficient extraction for the formalization of Nuno Barros e Sá, *"Improper currents
in theories with local invariance"* (`arXiv:2508.10540v1`), verified under standard Lean axioms.

## Main Definitions and Theorems

* `symmetrizeTensor`, `IsTotallySymmetric`, `IsPrefixSymmetric`, and `remainderTensor`: total index
  symmetrization projector, trace-free remainder decomposition, contraction identities, and
  off-shell vanishing of contracted iterated derivatives
  (`sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero`).
* `integral_partialDeriv_eq_zero_of_hasCompactSupport`,
  `integral_spacetimeDiv_eq_zero_of_hasCompactSupport`, `integral_mul_partialDeriv_eq_neg`, and
  `integral_mul_iteratedPartial_eq_signed`: compact-support integration by parts to arbitrary
  order.
* `eq_zero_of_forall_setIntegral_ball_eq_zero`,
  `eq_zero_of_forall_integral_mul_compactSupport_eq_zero`, and
  `symmetrizeTensor_eq_zero_of_forall_jet_expansion_eq_zero`: ball localization, the fundamental
  lemma of the calculus of variations, and smooth jet-interpolation coefficient vanishing.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

/-! ### 1. Total Tensor Symmetrization and Remainder Decomposition -/

/-- Total symmetrization `T^{(μ_1 … μ_k)} = (1 / k!) ∑_{σ ∈ S_k} T(μ ∘ σ)` of a `k`-index
spacetime tensor. -/
noncomputable def symmetrizeTensor {D k : ℕ} (T : (Fin k → Fin D) → ℝ)
    (μ : Fin k → Fin D) : ℝ :=
  ((Nat.factorial k : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (μ ∘ σ)

/-- Unfolding equation for `symmetrizeTensor`. -/
theorem symmetrizeTensor_apply {D k : ℕ} (T : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    symmetrizeTensor T μ = ((Nat.factorial k : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (μ ∘ σ) :=
  rfl

/-- A `k`-index tensor is totally symmetric if it is invariant under all permutations of its
indices. -/
def IsTotallySymmetric {D k : ℕ} (T : (Fin k → Fin D) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (μ : Fin k → Fin D), T (μ ∘ σ) = T μ

/-- A `(k + 1)`-index tensor is prefix-symmetric if it is invariant under all permutations of its
first `k` indices while fixing the last index. -/
def IsPrefixSymmetric {D k : ℕ} (T : (Fin (k + 1) → Fin D) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (μ : Fin k → Fin D) (ν : Fin D),
    T (Fin.snoc (μ ∘ σ) ν) = T (Fin.snoc μ ν)

/-- Remainder part `R = T - T^{(…)}` with vanishing total symmetrization. -/
noncomputable def remainderTensor {D k : ℕ} (T : (Fin k → Fin D) → ℝ)
    (μ : Fin k → Fin D) : ℝ :=
  T μ - symmetrizeTensor T μ

/-- Unfolding equation for `remainderTensor`. -/
theorem remainderTensor_apply {D k : ℕ} (T : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    remainderTensor T μ = T μ - symmetrizeTensor T μ :=
  rfl

/-- `symmetrizeTensor T` is always totally symmetric. -/
theorem isTotallySymmetric_symmetrizeTensor {D k : ℕ} (T : (Fin k → Fin D) → ℝ) :
    IsTotallySymmetric (symmetrizeTensor T) := by
  intro τ μ
  simp only [symmetrizeTensor_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

/-- Total symmetrization fixes totally symmetric tensors. -/
theorem symmetrizeTensor_eq_self {D k : ℕ} {T : (Fin k → Fin D) → ℝ}
    (hT : IsTotallySymmetric T) (μ : Fin k → Fin D) :
    symmetrizeTensor T μ = T μ := by
  simp only [symmetrizeTensor_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin k), T (μ ∘ σ) = (Nat.factorial k : ℝ) * T μ := by
    calc
      ∑ σ : Equiv.Perm (Fin k), T (μ ∘ σ) = ∑ _ : Equiv.Perm (Fin k), T μ :=
        Finset.sum_congr rfl fun σ _ ↦ hT σ μ
      _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * T μ := by simp
      _ = (Nat.factorial k : ℝ) * T μ := by simp [Fintype.card_perm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Total symmetrization is idempotent. -/
@[simp]
theorem symmetrizeTensor_idem {D k : ℕ} (T : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    symmetrizeTensor (symmetrizeTensor T) μ = symmetrizeTensor T μ :=
  symmetrizeTensor_eq_self (isTotallySymmetric_symmetrizeTensor T) μ

/-- Total symmetrization of the zero tensor is zero. -/
@[simp]
theorem symmetrizeTensor_zero {D k : ℕ} (μ : Fin k → Fin D) :
    symmetrizeTensor (0 : (Fin k → Fin D) → ℝ) μ = 0 := by
  simp [symmetrizeTensor_apply]

/-- Total symmetrization is additive. -/
theorem symmetrizeTensor_add {D k : ℕ} (T₁ T₂ : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    symmetrizeTensor (fun ν ↦ T₁ ν + T₂ ν) μ =
      symmetrizeTensor T₁ μ + symmetrizeTensor T₂ μ := by
  simp [symmetrizeTensor_apply, Finset.sum_add_distrib, mul_add]

/-- Total symmetrization commutes with subtraction. -/
theorem symmetrizeTensor_sub {D k : ℕ} (T₁ T₂ : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    symmetrizeTensor (fun ν ↦ T₁ ν - T₂ ν) μ =
      symmetrizeTensor T₁ μ - symmetrizeTensor T₂ μ := by
  simp [symmetrizeTensor_apply, Finset.sum_sub_distrib, mul_sub]

/-- Total symmetrization commutes with negation. -/
@[simp]
theorem symmetrizeTensor_neg {D k : ℕ} (T : (Fin k → Fin D) → ℝ) (μ : Fin k → Fin D) :
    symmetrizeTensor (fun ν ↦ -T ν) μ = -symmetrizeTensor T μ := by
  simp [symmetrizeTensor_apply, Finset.sum_neg_distrib]

/-- Total symmetrization commutes with scalar multiplication. -/
theorem symmetrizeTensor_const_mul {D k : ℕ} (c : ℝ) (T : (Fin k → Fin D) → ℝ)
    (μ : Fin k → Fin D) :
    symmetrizeTensor (fun ν ↦ c * T ν) μ = c * symmetrizeTensor T μ := by
  simp [symmetrizeTensor_apply, ← Finset.mul_sum]
  ring

/-- The remainder part has identically vanishing total symmetrization. -/
@[simp]
theorem symmetrizeTensor_remainderTensor {D k : ℕ} (T : (Fin k → Fin D) → ℝ)
    (μ : Fin k → Fin D) :
    symmetrizeTensor (remainderTensor T) μ = 0 := by
  change symmetrizeTensor (fun ν ↦ T ν - symmetrizeTensor T ν) μ = 0
  rw [symmetrizeTensor_sub, symmetrizeTensor_idem, sub_self]

/-- Every tensor decomposes into its totally symmetric part plus its traceless remainder. -/
theorem symmetrizeTensor_add_remainderTensor {D k : ℕ} (T : (Fin k → Fin D) → ℝ)
    (μ : Fin k → Fin D) :
    symmetrizeTensor T μ + remainderTensor T μ = T μ := by
  rw [remainderTensor_apply]
  ring

/-- Every totally symmetric `(k + 1)`-index tensor is prefix-symmetric. -/
theorem isPrefixSymmetric_of_isTotallySymmetric {D k : ℕ} {T : (Fin (k + 1) → Fin D) → ℝ}
    (hT : IsTotallySymmetric T) :
    IsPrefixSymmetric T := by
  intro σ μ ν
  let σ' : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ i).castSucc)
      invFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ.symm i).castSucc)
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
  have hcomp : Fin.snoc (μ ∘ σ) ν = Fin.snoc μ ν ∘ σ' := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [σ']
    · simp [σ']
  rw [hcomp, hT σ' (Fin.snoc μ ν)]

/-- The remainder of a prefix-symmetric tensor remains prefix-symmetric. -/
theorem isPrefixSymmetric_remainderTensor {D k : ℕ} {T : (Fin (k + 1) → Fin D) → ℝ}
    (hT : IsPrefixSymmetric T) :
    IsPrefixSymmetric (remainderTensor T) := by
  intro σ μ ν
  simp only [remainderTensor_apply]
  rw [hT σ μ ν, isPrefixSymmetric_of_isTotallySymmetric (isTotallySymmetric_symmetrizeTensor T)
    σ μ ν]

/-- Contracting any tensor against a totally symmetric tensor depends only on its total
symmetrization. -/
theorem sum_symmetrizeTensor_mul_of_isTotallySymmetric {D k : ℕ}
    (T S : (Fin k → Fin D) → ℝ) (hS : IsTotallySymmetric S) :
    ∑ μ : Fin k → Fin D, symmetrizeTensor T μ * S μ = ∑ μ : Fin k → Fin D, T μ * S μ := by
  simp only [symmetrizeTensor_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      ∑ μ : Fin k → Fin D, T (μ ∘ σ) * S μ = ∑ μ : Fin k → Fin D, T μ * S μ := by
    intro σ
    let e : (Fin k → Fin D) ≃ (Fin k → Fin D) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin D))
    refine Fintype.sum_equiv e _ _ fun μ ↦ ?_
    have he : e μ = μ ∘ σ := rfl
    rw [he, ← hS σ μ]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Contracting a tensor with vanishing total symmetrization against a totally symmetric tensor
yields zero. -/
theorem sum_mul_eq_zero_of_symmetrizeTensor_eq_zero {D k : ℕ}
    {T S : (Fin k → Fin D) → ℝ}
    (hT : ∀ μ, symmetrizeTensor T μ = 0) (hS : IsTotallySymmetric S) :
    ∑ μ : Fin k → Fin D, T μ * S μ = 0 := by
  rw [← sum_symmetrizeTensor_mul_of_isTotallySymmetric T S hS]
  simp [hT]

/-- Coordinate partial differentiation commutes with total tensor symmetrization. -/
theorem partialDeriv_symmetrizeTensor {D k : ℕ} (ν : Fin D)
    {T : (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ μ, ContDiff ℝ ∞ (T μ))
    (μ : Fin k → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ symmetrizeTensor (fun α ↦ T α y) μ) x =
      symmetrizeTensor (fun α ↦ partialDeriv ν (T α) x) μ := by
  simp only [symmetrizeTensor_apply]
  rw [partialDeriv_const_mul,
    partialDeriv_sum ν (f := fun σ : Equiv.Perm (Fin k) ↦ T (μ ∘ σ)) Finset.univ
      fun σ _ ↦ (hT (μ ∘ σ)).differentiable (by simp) x]

/-- Contracted iterated partial derivatives of a smooth tensor whose total symmetrization vanishes
identically are zero off-shell. -/
theorem sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero {D k : ℕ}
    {T : (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ μ, ContDiff ℝ ∞ (T μ))
    (hsym : ∀ x μ, symmetrizeTensor (fun α ↦ T α x) μ = 0)
    (x : EuclideanSpace ℝ (Fin D)) :
    ∑ μ : Fin k → Fin D, iteratedPartial μ (T μ) x = 0 := by
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      ∑ μ : Fin k → Fin D, iteratedPartial μ (T μ) x =
        ∑ μ : Fin k → Fin D, iteratedPartial μ (T (μ ∘ σ)) x := by
    intro σ
    let e : (Fin k → Fin D) ≃ (Fin k → Fin D) := Equiv.arrowCongr σ (Equiv.refl (Fin D))
    refine Fintype.sum_equiv e _ _ fun μ ↦ ?_
    have he : e μ = μ ∘ σ.symm := rfl
    have hcomp : (μ ∘ σ.symm) ∘ σ = μ := by
      ext i
      simp
    rw [he, hcomp, iteratedPartial_comp_perm μ σ.symm (hT μ) x]
  have havg : (Nat.factorial k : ℝ) * ∑ μ : Fin k → Fin D, iteratedPartial μ (T μ) x =
      ∑ μ : Fin k → Fin D, ∑ σ : Equiv.Perm (Fin k), iteratedPartial μ (T (μ ∘ σ)) x := by
    rw [Finset.sum_comm]
    calc
      (Nat.factorial k : ℝ) * ∑ μ : Fin k → Fin D, iteratedPartial μ (T μ) x
          = ∑ _ : Equiv.Perm (Fin k), ∑ μ : Fin k → Fin D, iteratedPartial μ (T μ) x := by
            simp [Fintype.card_perm]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ μ : Fin k → Fin D, iteratedPartial μ (T (μ ∘ σ)) x :=
            Finset.sum_congr rfl fun σ _ ↦ hperm σ
  have hzero : ∀ μ : Fin k → Fin D,
      ∑ σ : Equiv.Perm (Fin k), iteratedPartial μ (T (μ ∘ σ)) x = 0 := by
    intro μ
    rw [← iteratedPartial_sum μ (f := fun σ : Equiv.Perm (Fin k) ↦ T (μ ∘ σ)) Finset.univ
      (fun σ _ ↦ hT (μ ∘ σ)) x]
    have hfun : (fun y ↦ ∑ σ : Equiv.Perm (Fin k), T (μ ∘ σ) y) = 0 := by
      ext y
      have hy := hsym y μ
      simp only [symmetrizeTensor_apply] at hy
      exact (mul_eq_zero.mp hy).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    rw [hfun, iteratedPartial_zero]
  simp only [hzero, Finset.sum_const_zero] at havg
  exact (mul_eq_zero.mp havg).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-! ### 2. Integration by Parts, Localization, and Smooth Jet Extraction -/

/-- The integral over spacetime of a coordinate partial derivative of a `C^1` compactly supported
function vanishes. -/
theorem integral_partialDeriv_eq_zero_of_hasCompactSupport {D : ℕ} (μ : Fin D)
    {u : EuclideanSpace ℝ (Fin D) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ∫ x, partialDeriv μ u x = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hu hsupp (EuclideanSpace.single μ 1)

/-- The integral over spacetime of the divergence of a `C^1` compactly supported vector field
vanishes. -/
theorem integral_spacetimeDiv_eq_zero_of_hasCompactSupport {D : ℕ}
    {V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hV : ∀ μ, ContDiff ℝ 1 (V μ)) (hsupp : ∀ μ, HasCompactSupport (V μ)) :
    ∫ x, spacetimeDiv V x = 0 := by
  simp only [spacetimeDiv_apply]
  rw [integral_finsetSum Finset.univ fun μ _ ↦
    (continuous_partialDeriv μ (hV μ)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv μ (hsupp μ))]
  exact Finset.sum_eq_zero fun μ _ ↦
    integral_partialDeriv_eq_zero_of_hasCompactSupport μ (hV μ) (hsupp μ)

/-- Compact-support integration by parts for a single coordinate partial derivative. -/
theorem integral_mul_partialDeriv_eq_neg {D : ℕ} (μ : Fin D)
    {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * partialDeriv μ g x = -∫ x, partialDeriv μ f x * g x := by
  have hprod_cd : ContDiff ℝ 1 (fun y ↦ f y * g y) := hf.mul hg
  have hprod_supp : HasCompactSupport (fun y ↦ f y * g y) := hg_supp.mul_left
  have hzero : ∫ x, partialDeriv μ (fun y ↦ f y * g y) x = 0 :=
    integral_partialDeriv_eq_zero_of_hasCompactSupport μ hprod_cd hprod_supp
  have hleib : (fun x ↦ partialDeriv μ (fun y ↦ f y * g y) x) =
      fun x ↦ partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
    ext x
    exact partialDeriv_mul μ (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  have hint1 : Integrable (fun x ↦ partialDeriv μ f x * g x) :=
    ((continuous_partialDeriv μ hf).mul hg.continuous).integrable_of_hasCompactSupport
      hg_supp.mul_left
  have hint2 : Integrable (fun x ↦ f x * partialDeriv μ g x) :=
    (hf.continuous.mul (continuous_partialDeriv μ hg)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv μ hg_supp).mul_left
  rw [hleib, integral_add hint1 hint2] at hzero
  linarith

/-- Repeated compact-support integration by parts for iterated coordinate partial derivatives of
arbitrary order `k`. -/
theorem integral_mul_iteratedPartial_eq_signed {D k : ℕ} (μ : Fin k → Fin D)
    {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∫ x, f x * iteratedPartial μ g x =
      (-1 : ℝ) ^ k * ∫ x, iteratedPartial μ f x * g x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hstep : ∫ x, f x * partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) g) x =
        -∫ x, partialDeriv (μ 0) f x * iteratedPartial (Fin.tail μ) g x :=
      integral_mul_partialDeriv_eq_neg (μ 0)
        (hf.of_le (by simp))
        ((contDiff_top_iteratedPartial (Fin.tail μ) hg).of_le (by simp))
        (hasCompactSupport_iteratedPartial (Fin.tail μ) hg_supp)
    change ∫ x, f x * partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) g) x = _
    rw [hstep, ih (Fin.tail μ) (contDiff_top_partialDeriv (μ 0) hf)]
    have hcomm : iteratedPartial (Fin.tail μ) (partialDeriv (μ 0) f) =
        iteratedPartial μ f := by
      ext y
      rw [← iteratedPartial_snoc]
      have hsnoc : Fin.snoc (Fin.tail μ) (μ 0) = μ ∘ finRotate (k + 1) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc, Fin.tail]
      rw [hsnoc, iteratedPartial_comp_perm μ (finRotate (k + 1)) hf y]
    rw [hcomm, pow_succ]
    ring

/-- Localization on open balls: a continuous function whose integral over every open ball vanishes
is identically zero. -/
theorem eq_zero_of_forall_setIntegral_ball_eq_zero {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f)
    (hball : ∀ (x₀ : EuclideanSpace ℝ (Fin D)) (r : ℝ), 0 < r →
      ∫ x in Metric.ball x₀ r, f x = 0)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    f x₀ = 0 := by
  have hpos : ∀ {g : EuclideanSpace ℝ (Fin D) → ℝ}, Continuous g →
      (∀ (x : EuclideanSpace ℝ (Fin D)) (r : ℝ), 0 < r → ∫ y in Metric.ball x r, g y = 0) →
      g x₀ ≤ 0 := by
    intro g hg hgball
    by_contra hgt
    push Not at hgt
    obtain ⟨r, hr, hball_gt⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x₀ / 2) (by linarith)
    have hge : ∀ x ∈ Metric.ball x₀ r, g x₀ / 2 ≤ g x := by
      intro x hx
      have hdist := hball_gt hx
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    have hint_g : IntegrableOn g (Metric.ball x₀ r) :=
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    have hvol_lt : volume (Metric.ball x₀ r) < ⊤ := measure_ball_lt_top
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin D) ↦ g x₀ / 2) (Metric.ball x₀ r) :=
      integrableOn_const hvol_lt.ne
    have hle : ∫ _ in Metric.ball x₀ r, (g x₀ / 2) ≤ ∫ x in Metric.ball x₀ r, g x :=
      setIntegral_mono_on hint_c hint_g measurableSet_ball hge
    rw [setIntegral_const, smul_eq_mul, hgball x₀ r hr] at hle
    have hmeas_pos : 0 < volume.real (Metric.ball x₀ r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne' hvol_lt.ne
    nlinarith
  have h1 : f x₀ ≤ 0 := hpos hf hball
  have h2 : (-f) x₀ ≤ 0 := hpos hf.neg fun x r hr ↦ by
    change ∫ y in Metric.ball x r, -f y = 0
    rw [integral_neg, hball x r hr, neg_zero]
  simp only [Pi.neg_apply] at h2
  linarith

/-- Fundamental lemma of the calculus of variations: a continuous function orthogonal to all
compactly supported `C^∞` test functions vanishes identically. -/
theorem eq_zero_of_forall_integral_mul_compactSupport_eq_zero {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f)
    (h : ∀ η : EuclideanSpace ℝ (Fin D) → ℝ, ContDiff ℝ ∞ η →
      HasCompactSupport η → ∫ x, f x * η x = 0)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    f x₀ = 0 := by
  have hle : ∀ {g : EuclideanSpace ℝ (Fin D) → ℝ}, Continuous g →
      (∀ η : EuclideanSpace ℝ (Fin D) → ℝ, ContDiff ℝ ∞ η →
        HasCompactSupport η → ∫ x, g x * η x = 0) →
      g x₀ ≤ 0 := by
    intro g hg hgn
    by_contra hgt
    push Not at hgt
    obtain ⟨r, hr, hball_gt⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x₀ / 2) (by linarith)
    have hK : Metric.closedBall x₀ (r / 2) ⊆ Metric.ball x₀ r :=
      Metric.closedBall_subset_ball (by linarith)
    obtain ⟨η, hη_cd, hη_rng, hη_one, hη_supp, hη_tsupp⟩ :=
      (isCompact_closedBall x₀ (r / 2)).exists_contDiff_cutoff_eventuallyEq_one
        Metric.isOpen_ball hK
    have hη_nonneg : ∀ x, 0 ≤ η x := fun x ↦ (hη_rng ⟨x, rfl⟩).1
    have hprod_nonneg : ∀ x, 0 ≤ g x * η x := by
      intro x
      by_cases hx : x ∈ Metric.ball x₀ r
      · have hdist := hball_gt hx
        rw [Real.dist_eq] at hdist
        exact mul_nonneg (by linarith [(abs_lt.mp hdist).1]) (hη_nonneg x)
      · have hxnot : x ∉ tsupport η := fun hmem ↦ hx (hη_tsupp hmem)
        rw [image_eq_zero_of_notMem_tsupport hxnot, mul_zero]
    have hint_prod : Integrable (fun x ↦ g x * η x) :=
      (hg.mul hη_cd.continuous).integrable_of_hasCompactSupport hη_supp.mul_left
    have hset_le : ∫ x in Metric.ball x₀ (r / 2), g x * η x ≤ ∫ x, g x * η x :=
      setIntegral_le_integral hint_prod (Eventually.of_forall hprod_nonneg)
    have hge_inner : ∀ x ∈ Metric.ball x₀ (r / 2), g x₀ / 2 ≤ g x * η x := by
      intro x hx
      have hmem : x ∈ Metric.closedBall x₀ (r / 2) := Metric.ball_subset_closedBall hx
      have hη1 : η x = 1 := mem_of_mem_nhds (hη_one x hmem)
      have hdist := hball_gt (hK hmem)
      rw [Real.dist_eq] at hdist
      rw [hη1, mul_one]
      linarith [(abs_lt.mp hdist).1]
    have hvol_lt : volume (Metric.ball x₀ (r / 2)) < ⊤ := measure_ball_lt_top
    have hconst_le : ∫ _ in Metric.ball x₀ (r / 2), (g x₀ / 2) ≤
        ∫ x in Metric.ball x₀ (r / 2), g x * η x :=
      setIntegral_mono_on (integrableOn_const hvol_lt.ne) hint_prod.integrableOn
        measurableSet_ball hge_inner
    rw [setIntegral_const, smul_eq_mul] at hconst_le
    rw [hgn η hη_cd hη_supp] at hset_le
    have hmeas_pos : 0 < volume.real (Metric.ball x₀ (r / 2)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by linarith)).ne' hvol_lt.ne
    nlinarith
  have h1 : f x₀ ≤ 0 := hle hf h
  have h2 : (-f) x₀ ≤ 0 := hle hf.neg fun η hη_cd hη_supp ↦ by
    change ∫ x, (-f x) * η x = 0
    simp only [neg_mul, integral_neg, h η hη_cd hη_supp, neg_zero]
  simp only [Pi.neg_apply] at h2
  linarith

private theorem contDiff_top_coord_sub {D : ℕ} (d : Fin D) (x₀ : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin D) ↦ y d - x₀ d) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff).sub contDiff_const

private theorem contDiff_top_finset_prod {D : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin D) ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hcongr : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem iteratedPartial_monomial_finset {D : ℕ} {ι : Type*} [DecidableEq ι]
    {j : ℕ} (μ : Fin j → Fin D) (s : Finset ι) (μ₀ : ι → Fin D)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (fun y ↦ ∏ i ∈ s, (y (μ₀ i) - x₀ (μ₀ i))) x₀ =
      if j = s.card then
        ∑ e : Fin j ≃ s, if ∀ a, μ₀ (e a) = μ a then (1 : ℝ) else 0
      else 0 := by
  induction j generalizing s with
  | zero =>
    by_cases hs : s.card = 0
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse
      have : Unique (Fin 0 ≃ (∅ : Finset ι)) :=
        { default :=
            { toFun := Fin.elim0
              invFun := fun y ↦ False.elim (Finset.notMem_empty y.1 y.2)
              left_inv := fun a ↦ Fin.elim0 a
              right_inv := fun y ↦ False.elim (Finset.notMem_empty y.1 y.2) }
          uniq := fun e ↦ by ext a; exact Fin.elim0 a }
      simp
    · have hne : (0 : ℕ) ≠ s.card := fun h ↦ hs h.symm
      obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hs
      simp only [iteratedPartial_zero_order, hne, ↓reduceIte]
      exact Finset.prod_eq_zero hi (sub_self _)
  | succ j ih =>
    have hdiff : ∀ y, partialDeriv (μ 0) (fun z ↦ ∏ i ∈ s, (z (μ₀ i) - x₀ (μ₀ i))) y =
        ∑ i ∈ s, (if μ 0 = μ₀ i then (1 : ℝ) else 0) *
          ∏ l ∈ s.erase i, (y (μ₀ l) - x₀ (μ₀ l)) := by
      intro y
      rw [partialDeriv_finset_prod (μ 0) s fun i _ ↦
        (contDiff_top_coord_sub (μ₀ i) x₀).differentiable (by simp) y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : partialDeriv (μ 0) (fun z : EuclideanSpace ℝ (Fin D) ↦ z (μ₀ i) - x₀ (μ₀ i)) y =
          if μ 0 = μ₀ i then 1 else 0 := by
        rw [partialDeriv_sub (μ 0) (f := fun z : EuclideanSpace ℝ (Fin D) ↦ z (μ₀ i))
          ((EuclideanSpace.proj (𝕜 := ℝ) (μ₀ i)).differentiableAt)
          (differentiableAt_const _), partialDeriv_coord, partialDeriv_const, sub_zero]
      rw [hsub]
    have houter : iteratedPartial μ (fun y ↦ ∏ i ∈ s, (y (μ₀ i) - x₀ (μ₀ i))) x₀ =
        iteratedPartial (Fin.tail μ)
          (partialDeriv (μ 0) (fun z ↦ ∏ i ∈ s, (z (μ₀ i) - x₀ (μ₀ i)))) x₀ := by
      rw [← iteratedPartial_snoc]
      have hsnoc : Fin.snoc (Fin.tail μ) (μ 0) = μ ∘ finRotate (j + 1) := by
        ext a
        refine Fin.lastCases ?_ (fun b ↦ ?_) a
        · simp [Fin.snoc]
        · simp [Fin.snoc, Fin.tail]
      rw [hsnoc]
      exact (iteratedPartial_comp_perm μ (finRotate (j + 1))
        (contDiff_top_finset_prod s fun i _ ↦ contDiff_top_coord_sub (μ₀ i) x₀) x₀).symm
    rw [houter, show partialDeriv (μ 0) (fun z ↦ ∏ i ∈ s, (z (μ₀ i) - x₀ (μ₀ i))) =
      fun y ↦ ∑ i ∈ s, (if μ 0 = μ₀ i then (1 : ℝ) else 0) *
        ∏ l ∈ s.erase i, (y (μ₀ l) - x₀ (μ₀ l)) from funext hdiff]
    rw [iteratedPartial_sum (Fin.tail μ) s (fun i _ ↦ contDiff_const.mul
      (contDiff_top_finset_prod (s.erase i) fun l _ ↦ contDiff_top_coord_sub (μ₀ l) x₀)) x₀]
    simp_rw [iteratedPartial_const_mul, ih (Fin.tail μ)]
    by_cases hcard : j + 1 = s.card
    · simp only [hcard, ↓reduceIte]
      have herase : ∀ i ∈ s, j = (s.erase i).card := fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi]; omega
      have hrew : ∑ i ∈ s, (if μ 0 = μ₀ i then (1 : ℝ) else 0) *
          (if j = (s.erase i).card then
            ∑ e : Fin j ≃ ↥(s.erase i), if ∀ a, μ₀ (e a) = Fin.tail μ a then (1 : ℝ) else 0
          else 0) =
          ∑ i : s, ∑ e : Fin j ≃ ↥(s.erase i.1),
            if μ₀ i.1 = μ 0 ∧ ∀ a, μ₀ (e a) = Fin.tail μ a then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := herase i.1 i.2
        simp only [hi, ↓reduceIte]
        by_cases h0 : μ₀ i.1 = μ 0
        · simp [h0]
        · have h0' : μ 0 ≠ μ₀ i.1 := Ne.symm h0
          simp [h0, h0']
      rw [hrew]
      rw [← Fintype.sum_sigma (f := fun p : (i : s) × (Fin j ≃ ↥(s.erase i.1)) ↦
        if μ₀ p.1.1 = μ 0 ∧ ∀ a, μ₀ (p.2 a).1 = Fin.tail μ a then (1 : ℝ) else 0)]
      let equivSig : (Fin (j + 1) ≃ s) ≃ (i : s) × (Fin j ≃ ↥(s.erase i.1)) :=
        { toFun := fun e ↦
            ⟨e 0,
              { toFun := fun a ↦ ⟨(e a.succ).1, Finset.mem_erase.mpr
                  ⟨fun h ↦ Fin.succ_ne_zero a (e.injective (Subtype.ext h)), (e a.succ).2⟩⟩
                invFun := fun y ↦ Fin.pred (e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
                  (fun h ↦ (Finset.mem_erase.mp y.2).1 (by
                    have := congrArg (fun t ↦ (e t).1) h
                    simpa using this))
                left_inv := fun a ↦ by simp
                right_inv := fun y ↦ Subtype.ext (by simp) }⟩
          invFun := fun p ↦
            { toFun := Fin.cases p.1 (fun a ↦ ⟨(p.2 a).1, Finset.mem_of_mem_erase (p.2 a).2⟩)
              invFun := fun y ↦
                if hy : y = p.1 then 0
                else (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨fun h ↦ hy (Subtype.ext h), y.2⟩⟩).succ
              left_inv := fun a ↦ Fin.cases (by simp) (fun b ↦ by
                have hne : (⟨(p.2 b).1, Finset.mem_of_mem_erase (p.2 b).2⟩ : s) ≠ p.1 :=
                  fun h ↦ (Finset.mem_erase.mp (p.2 b).2).1 (congrArg Subtype.val h)
                simp [hne]) a
              right_inv := fun y ↦ by
                by_cases hy : y = p.1
                · simp [hy]
                · simp [hy] }
          left_inv := fun e ↦ by
            ext a
            exact Fin.cases rfl (fun _ ↦ rfl) a
          right_inv := fun p ↦ by
            refine Sigma.ext rfl (heq_of_eq ?_)
            ext a
            rfl }
      symm
      refine Fintype.sum_equiv equivSig _ _ fun e ↦ ?_
      have hiff : (∀ a : Fin (j + 1), μ₀ (e a) = μ a) ↔
          (μ₀ (e 0).1 = μ 0 ∧ ∀ a : Fin j, μ₀ ((equivSig e).2 a).1 = Fin.tail μ a) := by
        constructor
        · intro hall
          exact ⟨hall 0, fun a ↦ hall a.succ⟩
        · rintro ⟨h0, htail⟩ a
          exact Fin.cases h0 htail a
      simp only [equivSig, Equiv.coe_fn_mk] at hiff ⊢
      by_cases hcond : ∀ a, μ₀ (e a) = μ a
      · simp [hcond, Fin.tail]
      · have hcond' : ¬(μ₀ (e 0).1 = μ 0 ∧ ∀ a : Fin j, μ₀ (e a.succ).1 = Fin.tail μ a) :=
          fun hc ↦ hcond (hiff.mpr hc)
        simp [hcond, hcond']
    · simp only [hcard, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : j ≠ (s.erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      simp [hne]

/-- Pointwise jet-interpolation lemma: if a finite linear combination of iterated partial
derivatives up to order `P` at `x₀` vanishes for every compactly supported `C^∞` test function,
then the total symmetrization of every coefficient tensor vanishes. -/
theorem symmetrizeTensor_eq_zero_of_forall_jet_expansion_eq_zero {D P : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (c : (k : Fin (P + 1)) → (Fin k → Fin D) → ℝ)
    (h : ∀ ε : EuclideanSpace ℝ (Fin D) → ℝ, ContDiff ℝ ∞ ε → HasCompactSupport ε →
      ∑ k : Fin (P + 1), ∑ μ : Fin k → Fin D, c k μ * iteratedPartial μ ε x₀ = 0)
    (k : Fin (P + 1)) (μ₀ : Fin k → Fin D) :
    symmetrizeTensor (c k) μ₀ = 0 := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, _⟩ :=
    (isCompact_singleton (x := x₀)).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_univ (Set.subset_univ _)
  let mono : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ ∏ i : Fin k, (y (μ₀ i) - x₀ (μ₀ i))
  let ε : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ χ y * mono y
  have hmono_cd : ContDiff ℝ ∞ mono :=
    contDiff_top_finset_prod Finset.univ fun i _ ↦ contDiff_top_coord_sub (μ₀ i) x₀
  have hε_cd : ContDiff ℝ ∞ ε := hχ_cd.mul hmono_cd
  have hε_supp : HasCompactSupport ε := hχ_supp.mul_right
  have hε_eq : ε =ᶠ[𝓝 x₀] mono := by
    filter_upwards [hχ_one x₀ rfl] with y hy
    simp [ε, hy]
  have h0 := h ε hε_cd hε_supp
  have hterm : ∀ (j : Fin (P + 1)) (μ : Fin j → Fin D),
      iteratedPartial μ ε x₀ =
        if (j : ℕ) = (k : ℕ) then
          ∑ e : Fin j ≃ (Finset.univ : Finset (Fin k)),
            if ∀ a, μ₀ (e a) = μ a then (1 : ℝ) else 0
        else 0 := by
    intro j μ
    rw [iteratedPartial_congr_of_eventuallyEq μ hε_eq]
    simpa [mono] using iteratedPartial_monomial_finset μ (Finset.univ : Finset (Fin k)) μ₀ x₀
  have hother : ∀ j : Fin (P + 1), j ≠ k →
      ∑ μ : Fin j → Fin D, c j μ * iteratedPartial μ ε x₀ = 0 := by
    intro j hjk
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hjne : (j : ℕ) ≠ (k : ℕ) := fun heq ↦ hjk (Fin.ext heq)
    rw [hterm j μ]
    simp [hjne]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ hother j hjk) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    at h0
  have hperm_eval : ∑ μ : Fin k → Fin D, c k μ * iteratedPartial μ ε x₀ =
      ∑ σ : Equiv.Perm (Fin k), c k (μ₀ ∘ σ) := by
    let eFinset : ↥(Finset.univ : Finset (Fin k)) ≃ Fin k :=
      { toFun := fun y ↦ y.1
        invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eUniv : (Fin k ≃ (Finset.univ : Finset (Fin k))) ≃ Equiv.Perm (Fin k) :=
      Equiv.equivCongr (Equiv.refl (Fin k)) eFinset
    calc
      ∑ μ : Fin k → Fin D, c k μ * iteratedPartial μ ε x₀
          = ∑ μ : Fin k → Fin D, c k μ *
              ∑ σ : Equiv.Perm (Fin k), if μ₀ ∘ σ = μ then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [hterm k μ]
            simp only [↓reduceIte]
            congr 1
            refine Fintype.sum_equiv eUniv _ _ fun e ↦ ?_
            have hcond : (∀ a, μ₀ (e a).1 = μ a) ↔ μ₀ ∘ eUniv e = μ := by
              constructor
              · intro ha; ext a; exact congrArg Fin.val (ha a)
              · intro ha a; exact congrFun ha a
            by_cases hc : ∀ a, μ₀ (e a).1 = μ a
            · simp [hc, hcond.mp hc]
            · have hc' : ¬(μ₀ ∘ eUniv e = μ) := fun h' ↦ hc (hcond.mpr h')
              simp [hc, hc']
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ μ : Fin k → Fin D,
            if μ₀ ∘ σ = μ then c k μ else 0 := by
            simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
            exact Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin k), c k (μ₀ ∘ σ) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp
  rw [hperm_eval] at h0
  simp [symmetrizeTensor_apply, h0]

end Papers.arxiv_2508_10540
