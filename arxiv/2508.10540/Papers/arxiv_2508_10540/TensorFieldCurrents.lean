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

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Section 5 (Part III): Tensor-Field Diffeomorphism Variations and Equation-of-Motion Currents

This module formalizes the general `(s_I, r_I)`-tensor-field computation of the equation-of-motion
current term `Ψ_ν^μ` in General Relativity from Section 5 of Nuno Barros e Sá, *"Improper currents
in theories with local invariance"* (`arXiv:2508.10540v1`), verified under standard Lean axioms.

## Main Definitions and Theorems

* `extendRest`, `splitAtSlotEquiv`, `sum_ite_slot_eq`, `sum_filter_slot_eq`: index-slot
  insertion and complement-tuple summation bijections matching Einstein summation over the
  remaining `s_I - 1` contravariant or `r_I - 1` covariant indices after slot replacement.
* `tensorLieDeriv` and `tensorDiffeoVariation`: coordinate Lie derivative `𝓛_ξ T` and
  diffeomorphism variation `δT = -𝓛_ξ T` of a smooth `(s, r)`-tensor field along a vector field `ξ`
  (`tensorDiffeoVariation_eq`).
* `tensorDiffeoCoeff0`, `tensorDiffeoCoeff1`, `tensorDiffeoVariation_eq_coeff_expansion`, and
  `localSymmetryVariation_tensorMatterSymmetryCoeffs`: decomposition `δφ_I = f_{Iν} ξ^ν +
  f_{Iν}^μ ∂_μ ξ^ν` and bridge to `localSymmetryVariation` (`m = 1`, `A = D`).
* `tensorOnShellCurrentFromCoeffs`, `tensorOnShellCurrentExplicit`,
  `tensorOnShellCurrentFromCoeffs_eq_explicit`, and
  `sum_eulerLagrangeExpr_mul_tensorMatterSymmetryCoeffs`: exact derivation of the index-replacement
  formula `\eqref{sup}` from `Ψ_ν^μ = ∑_I Ψ^I f_{Iν}^μ`, plus on-shell vanishing
  (`tensorOnShellCurrent_eq_zero_of_isOnShell`).
* `tensorOnShellCurrent_eq_zero_of_scalars`, `tensorOnShellCurrent_vector`,
  `tensorOnShellCurrent_covector`, `exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero`,
  `tensorOnShellCurrent_forall_eq_zero_iff_scalars`, and
  `tensorOnShellCurrent_oneDim_eq_zero_of_eq_rank`: scalar vanishing, vector and 1-form
  specializations, non-vanishing for every non-scalar rank in dimension `D ≥ 2`, and `D = 1`
  dimensional sharpness.

## Source Correspondence

* `main.tex:315-320`: `tensorOnShellCurrentFromCoeffs`,
  `sum_eulerLagrangeExpr_mul_tensorMatterSymmetryCoeffs`,
  `tensorOnShellCurrent_eq_zero_of_isOnShell`.
* `main.tex:348-351`: `tensorLieDeriv`, `tensorDiffeoVariation`, `tensorDiffeoVariation_eq`,
  `tensorDiffeoCoeff0`, `tensorDiffeoCoeff1`, `tensorDiffeoVariation_eq_coeff_expansion`,
  `localSymmetryVariation_tensorMatterSymmetryCoeffs`.
* `main.tex:352-357` (`\eqref{sup}`): `tensorOnShellCurrentExplicit`,
  `tensorOnShellCurrentFromCoeffs_eq_explicit`, `tensorOnShellCurrentFromCoeffs_eq_filter_update`,
  `tensorOnShellCurrent_eq_zero_of_scalars`,
  `exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero`,
  `tensorOnShellCurrent_forall_eq_zero_iff_scalars`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open scoped ContDiff

/-! ### 1. Slot-Replacement and Complement-Tuple Combinatorics -/

/-- Insert spacetime index `μ` into slot `i : Fin k` while filling all remaining slots `j ≠ i`
from `rest`. This represents `β_1 … (β_i → μ) … β_k` as a function of the `k - 1` contracted
indices `rest`. -/
def extendRest {k D : ℕ} (i : Fin k) (μ : Fin D)
    (rest : {j : Fin k // j ≠ i} → Fin D) : Fin k → Fin D :=
  fun j ↦ if h : j = i then μ else rest ⟨j, h⟩

/-- Pointwise evaluation equation for `extendRest`. -/
theorem extendRest_apply {k D : ℕ} (i : Fin k) (μ : Fin D)
    (rest : {j : Fin k // j ≠ i} → Fin D) (j : Fin k) :
    extendRest i μ rest j = if h : j = i then μ else rest ⟨j, h⟩ :=
  rfl

/-- Evaluating `extendRest i μ rest` at the distinguished slot `i` returns `μ`. -/
@[simp]
theorem extendRest_self {k D : ℕ} (i : Fin k) (μ : Fin D)
    (rest : {j : Fin k // j ≠ i} → Fin D) :
    extendRest i μ rest i = μ := by
  simp [extendRest]

/-- Evaluating `extendRest i μ rest` away from slot `i` reads `rest`. -/
@[simp]
theorem extendRest_ne {k D : ℕ} (i : Fin k) (μ : Fin D)
    (rest : {j : Fin k // j ≠ i} → Fin D) {j : Fin k} (hj : j ≠ i) :
    extendRest i μ rest j = rest ⟨j, hj⟩ := by
  simp [extendRest, hj]

/-- Updating `extendRest i μ rest` at slot `i` replaces `μ` by `ν`. -/
@[simp]
theorem update_extendRest {k D : ℕ} (i : Fin k) (μ ν : Fin D)
    (rest : {j : Fin k // j ≠ i} → Fin D) :
    Function.update (extendRest i μ rest) i ν = extendRest i ν rest := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Reassembling a multi-index `β` from its value at `i` and its restriction away from `i`
recovers `β`. -/
theorem extendRest_restrict {k D : ℕ} (β : Fin k → Fin D) (i : Fin k) :
    extendRest i (β i) (fun j : {j : Fin k // j ≠ i} ↦ β j.1) = β := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- `Function.update β i μ` coincides with `extendRest` applied to the complement restriction of
`β`. -/
theorem update_eq_extendRest_restrict {k D : ℕ} (β : Fin k → Fin D) (i : Fin k) (μ : Fin D) :
    Function.update β i μ = extendRest i μ (fun j : {j : Fin k // j ≠ i} ↦ β j.1) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Canonical equivalence splitting a `k`-tuple `β : Fin k → Fin D` into its `i`-th coordinate
`β i` and the `(k - 1)`-tuple of remaining coordinates. -/
def splitAtSlotEquiv {k D : ℕ} (i : Fin k) :
    (Fin k → Fin D) ≃ Fin D × ({j : Fin k // j ≠ i} → Fin D) where
  toFun β := (β i, fun j ↦ β j.1)
  invFun p := extendRest i p.1 p.2
  left_inv β := extendRest_restrict β i
  right_inv := fun ⟨μ, rest⟩ ↦
    Prod.ext (extendRest_self i μ rest) (funext fun j ↦ extendRest_ne i μ rest j.2)

/-- Fubini decomposition of a sum over `Fin k → Fin D` into slot `i` and the remaining `k - 1`
slots. -/
theorem sum_eq_sum_extendRest {k D : ℕ} (i : Fin k) (F : (Fin k → Fin D) → ℝ) :
    (∑ β : Fin k → Fin D, F β) =
      ∑ τ : Fin D, ∑ rest : {j : Fin k // j ≠ i} → Fin D, F (extendRest i τ rest) := by
  rw [← Equiv.sum_comp (splitAtSlotEquiv i).symm F, Fintype.sum_prod_type]
  rfl

/-- Summing a Kronecker-delta-filtered expression `if β i = ν then F β else 0` over all `k`-tuples
collapses slot `i` to `ν` and sums over the remaining `k - 1` indices. -/
theorem sum_ite_slot_eq {k D : ℕ} (i : Fin k) (ν : Fin D) (F : (Fin k → Fin D) → ℝ) :
    (∑ β : Fin k → Fin D, if β i = ν then F β else 0) =
      ∑ rest : {j : Fin k // j ≠ i} → Fin D, F (extendRest i ν rest) := by
  rw [sum_eq_sum_extendRest i]
  simp only [extendRest_self]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro τ _ hτ
    simp [hτ]
  · intro h
    exact absurd (Finset.mem_univ ν) h

/-- Equivalence between summing over `{β : Fin k → Fin D | β i = ν}` and summing over the
complement `(k - 1)`-tuples via `extendRest i ν`. -/
theorem sum_filter_slot_eq {k D : ℕ} (i : Fin k) (ν : Fin D) (F : (Fin k → Fin D) → ℝ) :
    (∑ β ∈ Finset.univ.filter (fun β : Fin k → Fin D ↦ β i = ν), F β) =
      ∑ rest : {j : Fin k // j ≠ i} → Fin D, F (extendRest i ν rest) := by
  rw [Finset.sum_filter, sum_ite_slot_eq]

/-! ### 2. Lie Derivative and Diffeomorphism Variation of an `(s, r)`-Tensor Field -/

/-- Coordinate Lie derivative `𝓛_ξ T` of an `(s, r)`-tensor field `T` (with `s` contravariant
indices `β` and `r` covariant indices `α`) along a vector field `ξ` on
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable def tensorLieDeriv {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) +
    (∑ i : Fin r, ∑ μ : Fin D,
      T β (Function.update α i μ) x * partialDeriv (α i) (ξ μ) x) -
    (∑ i : Fin s, ∑ μ : Fin D,
      T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x)

/-- Pointwise evaluation equation for `tensorLieDeriv`. -/
theorem tensorLieDeriv_apply {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorLieDeriv T ξ β α x =
      (∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) +
        (∑ i : Fin r, ∑ μ : Fin D,
          T β (Function.update α i μ) x * partialDeriv (α i) (ξ μ) x) -
        (∑ i : Fin s, ∑ μ : Fin D,
          T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x) :=
  rfl

/-- Infinitesimal diffeomorphism variation `δT = -𝓛_ξ T` (the additive inverse of the Lie
derivative) of an `(s, r)`-tensor field along `ξ`. -/
noncomputable def tensorDiffeoVariation {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -tensorLieDeriv T ξ β α x

/-- Pointwise evaluation equation for `tensorDiffeoVariation`. -/
theorem tensorDiffeoVariation_apply {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation T ξ β α x = -tensorLieDeriv T ξ β α x :=
  rfl

/-- Explicit coordinate formula for the diffeomorphism variation of an `(s, r)`-tensor field:
`δT_α^β = -ξ^μ ∂_μ T_α^β - ∑_i T_{α_1 … (α_i → μ) … α_r}^β ∂_{α_i} ξ^μ +
∑_i T_α^{β_1 … (β_i → μ) … β_s} ∂_μ ξ^{β_i}`. -/
theorem tensorDiffeoVariation_eq {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation T ξ β α x =
      -(∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) -
        (∑ i : Fin r, ∑ μ : Fin D,
          T β (Function.update α i μ) x * partialDeriv (α i) (ξ μ) x) +
        (∑ i : Fin s, ∑ μ : Fin D,
          T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x) := by
  simp only [tensorDiffeoVariation_apply, tensorLieDeriv_apply]
  ring

/-- The coordinate Lie derivative of a smooth tensor field along a smooth vector field is `C^∞`. -/
theorem contDiff_top_tensorLieDeriv {D s r : ℕ}
    {T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ β α, ContDiff ℝ ∞ (T β α)) (hξ : ∀ μ, ContDiff ℝ ∞ (ξ μ))
    (β : Fin s → Fin D) (α : Fin r → Fin D) :
    ContDiff ℝ ∞ (tensorLieDeriv T ξ β α) := by
  rw [show tensorLieDeriv T ξ β α = fun x ↦
      (∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) +
        (∑ i : Fin r, ∑ μ : Fin D,
          T β (Function.update α i μ) x * partialDeriv (α i) (ξ μ) x) -
        (∑ i : Fin s, ∑ μ : Fin D,
          T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x) from rfl]
  refine ((ContDiff.sum fun μ _ ↦ (hξ μ).mul (contDiff_top_partialDeriv μ (hT β α))).add
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun μ _ ↦
      (hT β (Function.update α i μ)).mul (contDiff_top_partialDeriv (α i) (hξ μ)))).sub
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun μ _ ↦
      (hT (Function.update β i μ) α).mul (contDiff_top_partialDeriv μ (hξ (β i))))

/-- The diffeomorphism variation of a smooth tensor field along a smooth vector field is `C^∞`. -/
theorem contDiff_top_tensorDiffeoVariation {D s r : ℕ}
    {T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ β α, ContDiff ℝ ∞ (T β α)) (hξ : ∀ μ, ContDiff ℝ ∞ (ξ μ))
    (β : Fin s → Fin D) (α : Fin r → Fin D) :
    ContDiff ℝ ∞ (tensorDiffeoVariation T ξ β α) :=
  (contDiff_top_tensorLieDeriv hT hξ β α).neg

/-- Zeroth-order symmetry coefficient `f_{Iν} = -∂_ν T_α^β` multiplying `ξ^ν` in the
diffeomorphism variation of an `(s, r)`-tensor field. -/
noncomputable def tensorDiffeoCoeff0 {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -partialDeriv ν (T β α) x

/-- Pointwise evaluation equation for `tensorDiffeoCoeff0`. -/
theorem tensorDiffeoCoeff0_apply {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoCoeff0 T β α ν x = -partialDeriv ν (T β α) x :=
  rfl

/-- First-order symmetry coefficient `f_{Iν}^μ` multiplying `∂_μ ξ^ν` in the diffeomorphism
variation of an `(s, r)`-tensor field. -/
def tensorDiffeoCoeff1 {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ i : Fin s, if β i = ν then T (Function.update β i μ) α x else 0) -
    (∑ i : Fin r, if α i = μ then T β (Function.update α i ν) x else 0)

/-- Pointwise evaluation equation for `tensorDiffeoCoeff1`. -/
theorem tensorDiffeoCoeff1_apply {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoCoeff1 T β α ν μ x =
      (∑ i : Fin s, if β i = ν then T (Function.update β i μ) α x else 0) -
        (∑ i : Fin r, if α i = μ then T β (Function.update α i ν) x else 0) :=
  rfl

/-- `tensorDiffeoCoeff0` is `C^∞` for smooth tensor fields. -/
theorem contDiff_top_tensorDiffeoCoeff0 {D s r : ℕ}
    {T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ β α, ContDiff ℝ ∞ (T β α))
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν : Fin D) :
    ContDiff ℝ ∞ (tensorDiffeoCoeff0 T β α ν) :=
  (contDiff_top_partialDeriv ν (hT β α)).neg

/-- `tensorDiffeoCoeff1` is `C^∞` for smooth tensor fields. -/
theorem contDiff_top_tensorDiffeoCoeff1 {D s r : ℕ}
    {T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : ∀ β α, ContDiff ℝ ∞ (T β α))
    (β : Fin s → Fin D) (α : Fin r → Fin D) (ν μ : Fin D) :
    ContDiff ℝ ∞ (tensorDiffeoCoeff1 T β α ν μ) := by
  rw [show tensorDiffeoCoeff1 T β α ν μ = fun x ↦
      (∑ i : Fin s, if β i = ν then T (Function.update β i μ) α x else 0) -
        (∑ i : Fin r, if α i = μ then T β (Function.update α i ν) x else 0) from rfl]
  refine (ContDiff.sum fun i _ ↦ ?_).sub (ContDiff.sum fun i _ ↦ ?_)
  · split_ifs
    · exact hT (Function.update β i μ) α
    · exact contDiff_const
  · split_ifs
    · exact hT β (Function.update α i ν)
    · exact contDiff_const

/-- Order-1 local-symmetry expansion of `tensorDiffeoVariation`:
`δT_α^β = ∑_ν f_{0,ν} ξ^ν + ∑_{ν,μ} f_{1,ν}^μ ∂_μ ξ^ν`. -/
theorem tensorDiffeoVariation_eq_coeff_expansion {D s r : ℕ}
    (T : (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin s → Fin D) (α : Fin r → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation T ξ β α x =
      (∑ ν : Fin D, tensorDiffeoCoeff0 T β α ν x * ξ ν x) +
        (∑ ν : Fin D, ∑ μ : Fin D,
          tensorDiffeoCoeff1 T β α ν μ x * partialDeriv μ (ξ ν) x) := by
  rw [tensorDiffeoVariation_eq]
  have h0 : -(∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) =
      ∑ ν : Fin D, tensorDiffeoCoeff0 T β α ν x * ξ ν x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [tensorDiffeoCoeff0_apply]
    ring
  have hcov : (∑ i : Fin r, ∑ ν : Fin D,
        T β (Function.update α i ν) x * partialDeriv (α i) (ξ ν) x) =
      ∑ ν : Fin D, ∑ μ : Fin D,
        (∑ i : Fin r, if α i = μ then T β (Function.update α i ν) x else 0) *
          partialDeriv μ (ξ ν) x := by
    trans (∑ ν : Fin D, ∑ i : Fin r,
      T β (Function.update α i ν) x * partialDeriv (α i) (ξ ν) x)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hinner : ∀ i : Fin r,
          T β (Function.update α i ν) x * partialDeriv (α i) (ξ ν) x =
            ∑ μ : Fin D,
              (if α i = μ then T β (Function.update α i ν) x else 0) *
                partialDeriv μ (ξ ν) x := by
        intro i
        symm
        rw [Finset.sum_eq_single (α i)]
        · simp
        · intro μ _ hμ
          simp [hμ.symm]
        · intro h
          exact absurd (Finset.mem_univ (α i)) h
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ (Finset.sum_mul _ _ _).symm
  have hcon : (∑ i : Fin s, ∑ μ : Fin D,
        T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x) =
      ∑ ν : Fin D, ∑ μ : Fin D,
        (∑ i : Fin s, if β i = ν then T (Function.update β i μ) α x else 0) *
          partialDeriv μ (ξ ν) x := by
    have hinner : ∀ (i : Fin s) (μ : Fin D),
        T (Function.update β i μ) α x * partialDeriv μ (ξ (β i)) x =
          ∑ ν : Fin D,
            (if β i = ν then T (Function.update β i μ) α x else 0) *
              partialDeriv μ (ξ ν) x := by
      intro i μ
      symm
      rw [Finset.sum_eq_single (β i)]
      · simp
      · intro ν _ hν
        simp [hν.symm]
      · intro h
        exact absurd (Finset.mem_univ (β i)) h
    simp_rw [hinner]
    trans (∑ i : Fin s, ∑ ν : Fin D, ∑ μ : Fin D,
      (if β i = ν then T (Function.update β i μ) α x else 0) * partialDeriv μ (ξ ν) x)
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ (Finset.sum_mul _ _ _).symm
  have hdiff :
      (∑ ν : Fin D, ∑ μ : Fin D,
          (∑ i : Fin s, if β i = ν then T (Function.update β i μ) α x else 0) *
            partialDeriv μ (ξ ν) x) -
        (∑ ν : Fin D, ∑ μ : Fin D,
          (∑ i : Fin r, if α i = μ then T β (Function.update α i ν) x else 0) *
            partialDeriv μ (ξ ν) x) =
      ∑ ν : Fin D, ∑ μ : Fin D,
        tensorDiffeoCoeff1 T β α ν μ x * partialDeriv μ (ξ ν) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [tensorDiffeoCoeff1_apply]
    ring
  rw [h0, hcov, hcon]
  linarith

/-- Dependent component index `(I, β, α)` for `N_m` tensor matter species of ranks `(s I, r I)` on
`D`-dimensional spacetime. -/
abbrev TensorMatterIndex (D N_m : ℕ) (s r : Fin N_m → ℕ) : Type :=
  Σ I : Fin N_m, (Fin (s I) → Fin D) × (Fin (r I) → Fin D)

/-- Total scalar component count `∑ I, D^(s I) * D^(r I)` of a multi-species tensor matter
multiplet. -/
abbrev tensorMatterCard (D N_m : ℕ) (s r : Fin N_m → ℕ) : ℕ :=
  Fintype.card (TensorMatterIndex D N_m s r)

/-- Explicit formula `∑ I, D^(s I) * D^(r I)` for `tensorMatterCard`. -/
theorem tensorMatterCard_eq (D N_m : ℕ) (s r : Fin N_m → ℕ) :
    tensorMatterCard D N_m s r = ∑ I : Fin N_m, D ^ s I * D ^ r I := by
  simp [tensorMatterCard, TensorMatterIndex]

/-- Canonical bijection flattening `TensorMatterIndex D N_m s r` onto
`Fin (tensorMatterCard D N_m s r)` for direct interoperability with `JetFiber`. -/
noncomputable def tensorMatterEquivFin {D N_m : ℕ} (s r : Fin N_m → ℕ) :
    TensorMatterIndex D N_m s r ≃ Fin (tensorMatterCard D N_m s r) :=
  Fintype.equivFin (TensorMatterIndex D N_m s r)

/-- Non-dependent evaluation of a multi-species tensor configuration at a bundled component index
`idx : TensorMatterIndex D N_m s r`. -/
def evalTensorMatter {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (idx : TensorMatterIndex D N_m s r) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Φ idx.1 idx.2.1 idx.2.2 x

/-- Flatten a multi-species tensor matter configuration `Φ` into a
`Fin (tensorMatterCard D N_m s r)`-indexed field tuple. -/
noncomputable def flattenTensorMatter {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (J : Fin (tensorMatterCard D N_m s r)) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  evalTensorMatter Φ ((tensorMatterEquivFin s r).symm J) x

/-- Evaluating `flattenTensorMatter Φ` at the encoded index `(I, β, α)` recovers `Φ I β α`. -/
@[simp]
theorem flattenTensorMatter_equiv {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    flattenTensorMatter Φ (tensorMatterEquivFin s r ⟨I, β, α⟩) x = Φ I β α x := by
  change evalTensorMatter Φ
    ((tensorMatterEquivFin s r).symm (tensorMatterEquivFin s r ⟨I, β, α⟩)) x = Φ I β α x
  rw [Equiv.symm_apply_apply]
  rfl

/-- Smoothness of `Φ` transfers to every component of `flattenTensorMatter Φ`. -/
theorem contDiff_top_flattenTensorMatter {D N_m : ℕ} {s r : Fin N_m → ℕ}
    {Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΦ : ∀ I β α, ContDiff ℝ ∞ (Φ I β α)) (J : Fin (tensorMatterCard D N_m s r)) :
    ContDiff ℝ ∞ (flattenTensorMatter Φ J) :=
  hΦ _ _ _

/-- Non-dependent evaluation of `tensorDiffeoCoeff0` at `idx : TensorMatterIndex D N_m s r`. -/
noncomputable def evalTensorCoeff0 {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (idx : TensorMatterIndex D N_m s r) (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  tensorDiffeoCoeff0 (Φ idx.1) idx.2.1 idx.2.2 ν x

/-- Non-dependent evaluation of `tensorDiffeoCoeff1` at `idx : TensorMatterIndex D N_m s r`. -/
def evalTensorCoeff1 {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (idx : TensorMatterIndex D N_m s r) (ν μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  tensorDiffeoCoeff1 (Φ idx.1) idx.2.1 idx.2.2 ν μ x

/-- Order-`1` (`m = 1`, `A = D`) local symmetry coefficient family packaging `tensorDiffeoCoeff0`
and `tensorDiffeoCoeff1` into the `localSymmetryVariation` interface. -/
noncomputable def tensorMatterSymmetryCoeffs {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (J : Fin (tensorMatterCard D N_m s r)) (ν : Fin D) :
    (k : Fin 2) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ
  | ⟨0, _⟩, _, x => evalTensorCoeff0 Φ ((tensorMatterEquivFin s r).symm J) ν x
  | ⟨1, _⟩, μ, x => evalTensorCoeff1 Φ ((tensorMatterEquivFin s r).symm J) ν (μ 0) x

/-- Zeroth-order component of `tensorMatterSymmetryCoeffs` at encoded index `(I, β, α)`. -/
@[simp]
theorem tensorMatterSymmetryCoeffs_zero_equiv {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (ν : Fin D) (μ : Fin ((0 : Fin 2) : ℕ) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorMatterSymmetryCoeffs Φ (tensorMatterEquivFin s r ⟨I, β, α⟩) ν 0 μ x =
      tensorDiffeoCoeff0 (Φ I) β α ν x := by
  change evalTensorCoeff0 Φ
    ((tensorMatterEquivFin s r).symm (tensorMatterEquivFin s r ⟨I, β, α⟩)) ν x = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- First-order component of `tensorMatterSymmetryCoeffs` at encoded index `(I, β, α)`. -/
@[simp]
theorem tensorMatterSymmetryCoeffs_one_equiv {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (ν : Fin D) (μ : Fin ((1 : Fin 2) : ℕ) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorMatterSymmetryCoeffs Φ (tensorMatterEquivFin s r ⟨I, β, α⟩) ν 1 μ x =
      tensorDiffeoCoeff1 (Φ I) β α ν (μ ⟨0, Nat.zero_lt_one⟩) x := by
  change evalTensorCoeff1 Φ
    ((tensorMatterEquivFin s r).symm (tensorMatterEquivFin s r ⟨I, β, α⟩)) ν
    (μ ⟨0, Nat.zero_lt_one⟩) x = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Smoothness of `Φ` ensures smoothness of all `tensorMatterSymmetryCoeffs Φ` components. -/
theorem contDiff_top_tensorMatterSymmetryCoeffs {D N_m : ℕ} {s r : Fin N_m → ℕ}
    {Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΦ : ∀ I β α, ContDiff ℝ ∞ (Φ I β α))
    (J : Fin (tensorMatterCard D N_m s r)) (ν : Fin D) (k : Fin 2) (μ : Fin k → Fin D) :
    ContDiff ℝ ∞ (tensorMatterSymmetryCoeffs Φ J ν k μ) := by
  rcases k with ⟨_ | _ | k, hk⟩
  · exact contDiff_top_tensorDiffeoCoeff0 (hΦ _) _ _ ν
  · exact contDiff_top_tensorDiffeoCoeff1 (hΦ _) _ _ ν (μ 0)
  · omega

/-- `localSymmetryVariation` (`m = 1`, `A = D`) applied to `tensorMatterSymmetryCoeffs Φ` and a
vector field `ξ` reproduces the negative Lie derivative `tensorDiffeoVariation (Φ I) ξ β α`. -/
theorem localSymmetryVariation_tensorMatterSymmetryCoeffs {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    localSymmetryVariation (tensorMatterSymmetryCoeffs Φ) ξ
        (tensorMatterEquivFin s r ⟨I, β, α⟩) x =
      tensorDiffeoVariation (Φ I) ξ β α x := by
  rw [localSymmetryVariation_apply, tensorDiffeoVariation_eq_coeff_expansion,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : (∑ μ : Fin ((0 : Fin 2) : ℕ) → Fin D,
        tensorMatterSymmetryCoeffs Φ (tensorMatterEquivFin s r ⟨I, β, α⟩) ν 0 μ x *
          iteratedPartial μ (ξ ν) x) =
      tensorDiffeoCoeff0 (Φ I) β α ν x * ξ ν x := by
    simp only [tensorMatterSymmetryCoeffs_zero_equiv]
    change (∑ μ : Fin 0 → Fin D, tensorDiffeoCoeff0 (Φ I) β α ν x * iteratedPartial μ (ξ ν) x) = _
    rw [Finset.univ_unique, Finset.sum_singleton, iteratedPartial_zero_order]
  have h1 : (∑ μ : Fin ((1 : Fin 2) : ℕ) → Fin D,
        tensorMatterSymmetryCoeffs Φ (tensorMatterEquivFin s r ⟨I, β, α⟩) ν 1 μ x *
          iteratedPartial μ (ξ ν) x) =
      ∑ μ : Fin D, tensorDiffeoCoeff1 (Φ I) β α ν μ x * partialDeriv μ (ξ ν) x := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun μ ↦ ?_
    simp
  rw [h0, h1]

/-! ### 3. Exact Equation-of-Motion Current `Ψ_ν^μ` for Multi-Species Tensor Matter -/

/-- General-Relativity equation-of-motion current term `Ψ_ν^μ = ∑_I Ψ^I f_{Iν}^μ` specialized to
multi-species `(s_I, r_I)`-tensor matter fields `Φ` and Euler–Lagrange tensors `Ψ_el`. -/
def tensorOnShellCurrentFromCoeffs {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ I : Fin N_m, ∑ β : Fin (s I) → Fin D, ∑ α : Fin (r I) → Fin D,
    Ψ_el I β α x * tensorDiffeoCoeff1 (Φ I) β α ν μ x

/-- Pointwise evaluation equation for `tensorOnShellCurrentFromCoeffs`. -/
theorem tensorOnShellCurrentFromCoeffs_apply {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x =
      ∑ I : Fin N_m, ∑ β : Fin (s I) → Fin D, ∑ α : Fin (r I) → Fin D,
        Ψ_el I β α x * tensorDiffeoCoeff1 (Φ I) β α ν μ x :=
  rfl

/-- Explicit index-replacement formula for `Ψ_ν^μ`:
for each species `I`, contravariant slots replace `β_i → μ` in `Φ` and `β_i → ν` in `Ψ_el` with
positive sign, while covariant slots replace `α_i → ν` in `Φ` and `α_i → μ` in `Ψ_el` with
negative sign, summing over all remaining repeated indices. -/
def tensorOnShellCurrentExplicit {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ I : Fin N_m,
    ((∑ i : Fin (s I), ∑ rest : {j : Fin (s I) // j ≠ i} → Fin D, ∑ α : Fin (r I) → Fin D,
        Φ I (extendRest i μ rest) α x * Ψ_el I (extendRest i ν rest) α x) -
      (∑ i : Fin (r I), ∑ β : Fin (s I) → Fin D, ∑ rest : {j : Fin (r I) // j ≠ i} → Fin D,
        Φ I β (extendRest i ν rest) x * Ψ_el I β (extendRest i μ rest) x))

/-- Pointwise evaluation equation for `tensorOnShellCurrentExplicit`. -/
theorem tensorOnShellCurrentExplicit_apply {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentExplicit Φ Ψ_el μ ν x =
      ∑ I : Fin N_m,
        ((∑ i : Fin (s I), ∑ rest : {j : Fin (s I) // j ≠ i} → Fin D, ∑ α : Fin (r I) → Fin D,
            Φ I (extendRest i μ rest) α x * Ψ_el I (extendRest i ν rest) α x) -
          (∑ i : Fin (r I), ∑ β : Fin (s I) → Fin D, ∑ rest : {j : Fin (r I) // j ≠ i} → Fin D,
            Φ I β (extendRest i ν rest) x * Ψ_el I β (extendRest i μ rest) x)) :=
  rfl

/-- **Exact Tensor-Field Equation-of-Motion Current Identity**: contracting the Euler–Lagrange
expressions with the first-order diffeomorphism variation coefficients yields the explicit
index-replacement formula `tensorOnShellCurrentExplicit`. -/
theorem tensorOnShellCurrentFromCoeffs_eq_explicit {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x =
      tensorOnShellCurrentExplicit Φ Ψ_el μ ν x := by
  rw [tensorOnShellCurrentFromCoeffs_apply, tensorOnShellCurrentExplicit_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp only [tensorDiffeoCoeff1_apply, mul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (Sub.sub (α := ℝ)) ?_ ?_
  · simp only [Finset.mul_sum, mul_ite, mul_zero]
    trans (∑ β : Fin (s I) → Fin D, ∑ i : Fin (s I), ∑ α : Fin (r I) → Fin D,
      if β i = ν then Ψ_el I β α x * Φ I (Function.update β i μ) α x else 0)
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      trans (∑ α : Fin (r I) → Fin D, ∑ rest : {j : Fin (s I) // j ≠ i} → Fin D,
        Φ I (extendRest i μ rest) α x * Ψ_el I (extendRest i ν rest) α x)
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [sum_ite_slot_eq i ν]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [update_extendRest, mul_comm]
      · exact Finset.sum_comm
  · simp only [Finset.mul_sum, mul_ite, mul_zero]
    trans (∑ β : Fin (s I) → Fin D, ∑ i : Fin (r I), ∑ α : Fin (r I) → Fin D,
      if α i = μ then Ψ_el I β α x * Φ I β (Function.update α i ν) x else 0)
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [sum_ite_slot_eq i μ]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      rw [update_extendRest, mul_comm]

/-- Equivalent formulation of the exact `Ψ_ν^μ` formula directly in terms of `Function.update`
over the slice `{β | β i = ν}` and `{α | α i = μ}`. -/
theorem tensorOnShellCurrentFromCoeffs_eq_filter_update {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x =
      ∑ I : Fin N_m,
        ((∑ i : Fin (s I),
            ∑ β ∈ Finset.univ.filter (fun β : Fin (s I) → Fin D ↦ β i = ν),
            ∑ α : Fin (r I) → Fin D,
              Φ I (Function.update β i μ) α x * Ψ_el I (Function.update β i ν) α x) -
          (∑ i : Fin (r I),
            ∑ β : Fin (s I) → Fin D,
            ∑ α ∈ Finset.univ.filter (fun α : Fin (r I) → Fin D ↦ α i = μ),
              Φ I β (Function.update α i ν) x * Ψ_el I β (Function.update α i μ) x)) := by
  rw [tensorOnShellCurrentFromCoeffs_eq_explicit, tensorOnShellCurrentExplicit_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  refine congrArg₂ (Sub.sub (α := ℝ)) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    rw [sum_filter_slot_eq i ν]
    refine Finset.sum_congr rfl fun rest _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    symm
    rw [sum_filter_slot_eq i μ]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    simp

/-- `tensorOnShellCurrentFromCoeffs` is `C^∞` for smooth tensor fields `Φ` and smooth
Euler–Lagrange expressions `Ψ_el`. -/
theorem contDiff_top_tensorOnShellCurrentFromCoeffs {D N_m : ℕ} {s r : Fin N_m → ℕ}
    {Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΦ : ∀ I β α, ContDiff ℝ ∞ (Φ I β α)) (hΨ : ∀ I β α, ContDiff ℝ ∞ (Ψ_el I β α))
    (μ ν : Fin D) :
    ContDiff ℝ ∞ (tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν) :=
  ContDiff.sum fun I _ ↦ ContDiff.sum fun β _ ↦ ContDiff.sum fun α _ ↦
    (hΨ I β α).mul (contDiff_top_tensorDiffeoCoeff1 (hΦ I) β α ν μ)

/-- Component Euler–Lagrange functional derivative `δL_m / δφ_{α_1 … α_{r_I}}^{β_1 … β_{s_I}}`
of an arbitrary-order local matter Lagrangian `L_m` evaluated along `Φ`. -/
noncomputable def tensorEulerLagrangeExpr {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    (L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ)
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  eulerLagrangeExpr L_m (flattenTensorMatter Φ) (tensorMatterEquivFin s r ⟨I, β, α⟩) x

/-- Pointwise evaluation equation for `tensorEulerLagrangeExpr`. -/
theorem tensorEulerLagrangeExpr_apply {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    (L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ)
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    tensorEulerLagrangeExpr L_m Φ I β α x =
      eulerLagrangeExpr L_m (flattenTensorMatter Φ) (tensorMatterEquivFin s r ⟨I, β, α⟩) x :=
  rfl

/-- `tensorEulerLagrangeExpr` is `C^∞` for smooth `L_m` and smooth tensor fields `Φ`. -/
theorem contDiff_top_tensorEulerLagrangeExpr {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    {L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ} (hL : ContDiff ℝ ∞ L_m)
    {Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΦ : ∀ I β α, ContDiff ℝ ∞ (Φ I β α))
    (I : Fin N_m) (β : Fin (s I) → Fin D) (α : Fin (r I) → Fin D) :
    ContDiff ℝ ∞ (tensorEulerLagrangeExpr L_m Φ I β α) :=
  contDiff_top_eulerLagrangeExpr hL (contDiff_top_flattenTensorMatter hΦ) _

/-- Contracting the flattened Euler–Lagrange expressions `eulerLagrangeExpr L_m` with the
first-order diffeomorphism coefficients `tensorMatterSymmetryCoeffs Φ` produces
`tensorOnShellCurrentExplicit Φ (tensorEulerLagrangeExpr L_m Φ)`. -/
theorem sum_eulerLagrangeExpr_mul_tensorMatterSymmetryCoeffs {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    (L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ)
    (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    (∑ J : Fin (tensorMatterCard D N_m s r),
        eulerLagrangeExpr L_m (flattenTensorMatter Φ) J x *
          tensorMatterSymmetryCoeffs Φ J ν 1 (fun _ ↦ μ) x) =
      tensorOnShellCurrentExplicit Φ (tensorEulerLagrangeExpr L_m Φ) μ ν x := by
  rw [← tensorOnShellCurrentFromCoeffs_eq_explicit, tensorOnShellCurrentFromCoeffs_apply,
    ← Equiv.sum_comp (tensorMatterEquivFin s r)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun α _ ↦ ?_
  simp [tensorEulerLagrangeExpr_apply]

/-- On-shell vanishing: whenever `flattenTensorMatter Φ` satisfies the Euler–Lagrange equations
`IsOnShell L_m`, the current term `Ψ_ν^μ` vanishes identically. -/
theorem tensorOnShellCurrent_eq_zero_of_isOnShell {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    {L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ}
    {Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hon : IsOnShell L_m (flattenTensorMatter Φ)) (μ ν : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentExplicit Φ (tensorEulerLagrangeExpr L_m Φ) μ ν x = 0 := by
  rw [← tensorOnShellCurrentFromCoeffs_eq_explicit, tensorOnShellCurrentFromCoeffs_apply]
  refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun β _ ↦
    Finset.sum_eq_zero fun α _ ↦ ?_
  rw [tensorEulerLagrangeExpr_apply, hon _ x, zero_mul]

/-! ### 4. Scalar Vanishing, Rank-1 Specializations, and Non-Scalar Non-Vanishing -/

/-- For a `(0, 0)` scalar field, `tensorDiffeoVariation` reduces to pure directional transport
`-∑_μ ξ^μ ∂_μ φ`. -/
theorem tensorDiffeoVariation_scalar {D : ℕ}
    (T : (Fin 0 → Fin D) → (Fin 0 → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin 0 → Fin D) (α : Fin 0 → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation T ξ β α x = -(∑ μ : Fin D, ξ μ x * partialDeriv μ (T β α) x) := by
  simp [tensorDiffeoVariation_eq]

/-- For a `(0, 0)` scalar field, the first-order diffeomorphism coefficient `f_{Iν}^μ` vanishes
identically. -/
@[simp]
theorem tensorDiffeoCoeff1_scalar {D : ℕ}
    (T : (Fin 0 → Fin D) → (Fin 0 → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin 0 → Fin D) (α : Fin 0 → Fin D) (ν μ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoCoeff1 T β α ν μ x = 0 := by
  simp [tensorDiffeoCoeff1_apply]

/-- **Scalar Vanishing**: if every matter species is a scalar (`s I = 0` and `r I = 0`), then
`tensorOnShellCurrentFromCoeffs` vanishes identically even off-shell. -/
theorem tensorOnShellCurrent_eq_zero_of_scalars {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (hscal : ∀ I : Fin N_m, s I = 0 ∧ r I = 0)
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x = 0 := by
  rw [tensorOnShellCurrentFromCoeffs_eq_explicit, tensorOnShellCurrentExplicit_apply]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  obtain ⟨hs, hr⟩ := hscal I
  have h1 : (∑ i : Fin (s I), ∑ rest : {j : Fin (s I) // j ≠ i} → Fin D,
      ∑ α : Fin (r I) → Fin D,
        Φ I (extendRest i μ rest) α x * Ψ_el I (extendRest i ν rest) α x) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact absurd i.2 (by simp [hs])
  have h2 : (∑ i : Fin (r I), ∑ β : Fin (s I) → Fin D,
      ∑ rest : {j : Fin (r I) // j ≠ i} → Fin D,
        Φ I β (extendRest i ν rest) x * Ψ_el I β (extendRest i μ rest) x) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact absurd i.2 (by simp [hr])
  rw [h1, h2, sub_self]

/-- **Scalar Vanishing (Explicit Form)**: if every matter species is a scalar (`s I = 0` and
`r I = 0`), then `tensorOnShellCurrentExplicit` vanishes identically even off-shell. -/
theorem tensorOnShellCurrentExplicit_eq_zero_of_scalars {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (hscal : ∀ I : Fin N_m, s I = 0 ∧ r I = 0)
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentExplicit Φ Ψ_el μ ν x = 0 := by
  rw [← tensorOnShellCurrentFromCoeffs_eq_explicit]
  exact tensorOnShellCurrent_eq_zero_of_scalars hscal Φ Ψ_el μ ν x

/-- For a `(1, 0)` contravariant vector field `V^λ`, `tensorDiffeoVariation` equals
`-∑_μ ξ^μ ∂_μ V^λ + ∑_μ V^μ ∂_μ ξ^λ`. -/
theorem tensorDiffeoVariation_vector {D : ℕ}
    (V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (κ : Fin D) (α : Fin 0 → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation (s := 1) (r := 0) (fun β _ y ↦ V (β 0) y) ξ (fun _ ↦ κ) α x =
      -(∑ μ : Fin D, ξ μ x * partialDeriv μ (V κ) x) +
        ∑ μ : Fin D, V μ x * partialDeriv μ (ξ κ) x := by
  simp [tensorDiffeoVariation_eq]

/-- **Contravariant Vector Specialization (`s = 1, r = 0`)**: for a single contravariant vector
field `V^β`, `Ψ_ν^μ = V^μ (δL_m / δV^ν)`. -/
theorem tensorOnShellCurrent_vector {D : ℕ}
    (V ΨV : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs (N_m := 1) (s := fun _ ↦ 1) (r := fun _ ↦ 0)
        (fun _ β _ y ↦ V (β 0) y) (fun _ β _ y ↦ ΨV (β 0) y) μ ν x =
      V μ x * ΨV ν x := by
  rw [tensorOnShellCurrentFromCoeffs_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, tensorDiffeoCoeff1_apply,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  trans (∑ b : Fin D, ΨV b x * if b = ν then V μ x else 0)
  · refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun β ↦ ?_
    simp
  · rw [Finset.sum_eq_single ν]
    · simp [mul_comm]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ ν) h

/-- For a `(0, 1)` covariant 1-form field `A_κ`, `tensorDiffeoVariation` equals
`-∑_μ ξ^μ ∂_μ A_κ - ∑_μ A_μ ∂_κ ξ^μ`. -/
theorem tensorDiffeoVariation_covector {D : ℕ}
    (A : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (β : Fin 0 → Fin D) (κ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDiffeoVariation (s := 0) (r := 1) (fun _ α y ↦ A (α 0) y) ξ β (fun _ ↦ κ) x =
      -(∑ μ : Fin D, ξ μ x * partialDeriv μ (A κ) x) -
        ∑ μ : Fin D, A μ x * partialDeriv κ (ξ μ) x := by
  simp [tensorDiffeoVariation_eq]

/-- **Covariant 1-Form Specialization (`s = 0, r = 1`)**: for a single covariant vector / 1-form
field `A_α`, `Ψ_ν^μ = -A_ν (δL_m / δA_μ)`, matching the electromagnetic equation-of-motion term
in Belinfante's relation. -/
theorem tensorOnShellCurrent_covector {D : ℕ}
    (A ΨA : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorOnShellCurrentFromCoeffs (N_m := 1) (s := fun _ ↦ 0) (r := fun _ ↦ 1)
        (fun _ _ α y ↦ A (α 0) y) (fun _ _ α y ↦ ΨA (α 0) y) μ ν x =
      -(A ν x * ΨA μ x) := by
  rw [tensorOnShellCurrentFromCoeffs_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, tensorDiffeoCoeff1_apply,
    Finset.univ_eq_empty, Finset.sum_empty, zero_sub]
  trans (∑ a : Fin D, ΨA a x * -(if a = μ then A ν x else 0))
  · refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ fun α ↦ ?_
    simp
  · rw [Finset.sum_eq_single μ]
    · simp [mul_comm]
    · intro a _ ha
      simp [ha]
    · intro h
      exact absurd (Finset.mem_univ μ) h

/-- Continuous linear evaluation functional reading the `0`-jet coordinate of component `J` on
`JetFiber D N n`. -/
private noncomputable def jetZeroCoordCLM {D N n : ℕ} (J : Fin N) :
    JetFiber D N n →L[ℝ] ℝ :=
  let p₁ : JetFiber D N n →L[ℝ] ((k : Fin (n + 1)) → (Fin k → Fin D) → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ (k : Fin (n + 1)) → (Fin k → Fin D) → ℝ) J
  let p₂ : ((k : Fin (n + 1)) → (Fin k → Fin D) → ℝ) →L[ℝ]
      ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin D) → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin (n + 1) ↦ (Fin k → Fin D) → ℝ) 0
  let p₃ : ((Fin 0 → Fin D) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 0 → Fin D ↦ ℝ) Fin.elim0
  p₃.comp (p₂.comp p₁)

/-- Pointwise evaluation equation for `jetZeroCoordCLM`. -/
@[simp]
private theorem jetZeroCoordCLM_apply {D N n : ℕ} (J : Fin N) (j : JetFiber D N n) :
    jetZeroCoordCLM J j = j J 0 Fin.elim0 :=
  rfl

/-- Smooth homogeneous quadratic Lagrangian coupling two distinct `0`-jet components `J₀` and
`J₁`. -/
private noncomputable def pairCouplingLagrangian {D N n : ℕ} (J₀ J₁ : Fin N)
    (j : JetFiber D N n) : ℝ :=
  jetZeroCoordCLM J₀ j * jetZeroCoordCLM J₁ j

/-- Constant unit field configuration supported on component `J₀`. -/
private def constUnitField {D N : ℕ} (J₀ : Fin N) :
    Fin N → EuclideanSpace ℝ (Fin D) → ℝ :=
  fun J _ ↦ if J = J₀ then 1 else 0

/-- Iterated partial derivative of positive order on the zero function vanishes. -/
private theorem iteratedPartial_const_zero_of_pos {D k : ℕ} (hk : 0 < k) (ν : Fin k → Fin D)
    (z : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial ν (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) z = 0 := by
  induction k generalizing z with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => exact partialDeriv_const (ν 0) 0 z
    | succ k'' =>
      change partialDeriv (ν 0) (iteratedPartial (Fin.tail ν) (fun _ ↦ (0 : ℝ))) z = 0
      have htail : iteratedPartial (Fin.tail ν) (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
        funext fun w ↦ ih (Nat.succ_pos k'') (Fin.tail ν) w
      rw [htail]
      exact partialDeriv_const (ν 0) 0 z

/-- Along `constUnitField J₀` with `J₀ ≠ J₁`, the Euler–Lagrange derivative of
`pairCouplingLagrangian J₀ J₁` isolates component `J₁`. -/
private theorem eulerLagrangeExpr_pairCouplingLagrangian {D N n : ℕ}
    {J₀ J₁ : Fin N} (hne : J₀ ≠ J₁) (J : Fin N) (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr (n := n) (pairCouplingLagrangian J₀ J₁) (constUnitField J₀) J x =
      if J = J₁ then 1 else 0 := by
  let ℓ₀ : JetFiber D N n →L[ℝ] ℝ := jetZeroCoordCLM J₀
  let ℓ₁ : JetFiber D N n →L[ℝ] ℝ := jetZeroCoordCLM J₁
  have hfd : ∀ (y : EuclideanSpace ℝ (Fin D)) (k : Fin (n + 1)) (α : Fin k → Fin D),
      fderiv ℝ (pairCouplingLagrangian (D := D) (n := n) J₀ J₁)
          (jetProlongation (n := n) (constUnitField J₀) y) (jetUnit J k α) =
        ℓ₁ (jetUnit J k α) := by
    intro y k α
    have hmul : pairCouplingLagrangian (D := D) (n := n) J₀ J₁ = ⇑ℓ₀ * ⇑ℓ₁ := rfl
    rw [hmul, fderiv_mul ℓ₀.differentiableAt ℓ₁.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul, ℓ₀.fderiv, ℓ₁.fderiv]
    have hval0 : ℓ₀ (jetProlongation (n := n) (constUnitField J₀) y) = 1 := by
      change constUnitField J₀ J₀ y = 1
      simp [constUnitField]
    have hval1 : ℓ₁ (jetProlongation (n := n) (constUnitField J₀) y) = 0 := by
      change constUnitField J₀ J₁ y = 0
      simp [constUnitField, hne.symm]
    rw [hval0, hval1]
    ring
  rw [eulerLagrangeExpr_apply, Fin.sum_univ_succ]
  have hzero : (-1 : ℝ) ^ ((0 : Fin (n + 1)) : ℕ) *
      (∑ μ : Fin ((0 : Fin (n + 1)) : ℕ) → Fin D,
        iteratedPartial μ (fun y ↦
          lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J 0 μ
            (jetProlongation (constUnitField J₀) y)) x) =
      if J = J₁ then 1 else 0 := by
    have hpart : ∀ (μ : Fin ((0 : Fin (n + 1)) : ℕ) → Fin D) (y : EuclideanSpace ℝ (Fin D)),
        lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J 0 μ
            (jetProlongation (constUnitField J₀) y) =
          if J = J₁ then 1 else 0 := by
      intro μ y
      rw [lagrangianJetPartial_apply]
      have hconst : (fun α : Fin ((0 : Fin (n + 1)) : ℕ) → Fin D ↦
          fderiv ℝ (pairCouplingLagrangian (D := D) (n := n) J₀ J₁)
            (jetProlongation (constUnitField J₀) y) (jetUnit J 0 α)) =
          fun _ ↦ if J = J₁ then 1 else 0 := by
        ext α
        rw [hfd y 0 α]
        change jetUnit J 0 α J₁ 0 Fin.elim0 = if J = J₁ then 1 else 0
        have hα : α = Fin.elim0 := funext fun z ↦ absurd z.2 (Nat.not_lt_zero z.1)
        by_cases hJ' : J₁ = J
        · subst hJ' hα
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          refine (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).trans ?_
          simp
        · have hJ'' : J ≠ J₁ := Ne.symm hJ'
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ'']
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hJ'
      rw [hconst]
      exact symmetrizeTensor_eq_self (fun _ _ ↦ rfl) μ
    change (-1 : ℝ) ^ 0 *
      (∑ μ : Fin 0 → Fin D,
        iteratedPartial μ (fun y ↦
          lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J 0 μ
            (jetProlongation (constUnitField J₀) y)) x) = _
    rw [Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul, iteratedPartial_zero_order]
    exact hpart Fin.elim0 x
  have hsucc : (∑ m : Fin n, (-1 : ℝ) ^ (m.succ : ℕ) *
      ∑ μ : Fin (m.succ : ℕ) → Fin D,
        iteratedPartial μ (fun y ↦
          lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J m.succ μ
            (jetProlongation (constUnitField J₀) y)) x) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    suffices hinner : (∑ μ : Fin (m.succ : ℕ) → Fin D,
        iteratedPartial μ (fun y ↦
          lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J m.succ μ
            (jetProlongation (constUnitField J₀) y)) x) = 0 by
      rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hpart0 : (fun y ↦
        lagrangianJetPartial (pairCouplingLagrangian J₀ J₁) J m.succ μ
          (jetProlongation (constUnitField J₀) y)) = fun _ ↦ 0 := by
      ext y
      rw [lagrangianJetPartial_apply]
      have hzero_unit : (fun α : Fin (m.succ : ℕ) → Fin D ↦
          fderiv ℝ (pairCouplingLagrangian (D := D) (n := n) J₀ J₁)
            (jetProlongation (constUnitField J₀) y) (jetUnit J m.succ α)) = fun _ ↦ 0 := by
        ext α
        rw [hfd y m.succ α]
        change jetUnit J m.succ α J₁ 0 Fin.elim0 = 0
        by_cases hJ' : J₁ = J
        · subst hJ'
          refine (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).trans ?_
          simp [(Fin.succ_ne_zero m).symm]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hJ'
      rw [hzero_unit]
      exact symmetrizeTensor_eq_self (fun _ _ ↦ rfl) μ
    rw [hpart0]
    exact iteratedPartial_const_zero_of_pos (by simp) μ x
  rw [hzero, hsucc, add_zero]

/-- Constant multi-species tensor configuration equal to `1` at `p₀` and `0` elsewhere. -/
private def basisTensorMatter {D N_m : ℕ} {s r : Fin N_m → ℕ}
    (p₀ : TensorMatterIndex D N_m s r) :
    ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ :=
  fun I β α _ ↦ if (⟨I, β, α⟩ : TensorMatterIndex D N_m s r) = p₀ then 1 else 0

/-- Given two distinct component indices `p₀ ≠ ⟨I₀, β₁, α₁⟩`, constructs a smooth homogeneous
quadratic Lagrangian whose Euler–Lagrange contraction against `basisTensorMatter p₀` isolates
`tensorDiffeoCoeff1` at `(I₀, β₁, α₁)`. -/
private theorem exists_lagrangian_for_basis_pair {D N_m n : ℕ} {s r : Fin N_m → ℕ}
    {p₀ : TensorMatterIndex D N_m s r} {I₀ : Fin N_m}
    {β₁ : Fin (s I₀) → Fin D} {α₁ : Fin (r I₀) → Fin D}
    (hp : p₀ ≠ ⟨I₀, β₁, α₁⟩) (μ ν : Fin D) :
    ∃ L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ,
      ContDiff ℝ ∞ L_m ∧ L_m 0 = 0 ∧
      (∀ I β α, ContDiff ℝ ∞ (basisTensorMatter p₀ I β α)) ∧
      ∀ x : EuclideanSpace ℝ (Fin D),
        tensorOnShellCurrentFromCoeffs (basisTensorMatter p₀)
          (tensorEulerLagrangeExpr L_m (basisTensorMatter p₀)) μ ν x =
        tensorDiffeoCoeff1 (basisTensorMatter p₀ I₀) β₁ α₁ ν μ x := by
  let J₀ := tensorMatterEquivFin s r p₀
  let J₁ := tensorMatterEquivFin s r ⟨I₀, β₁, α₁⟩
  have hJ : J₀ ≠ J₁ := (tensorMatterEquivFin s r).injective.ne hp
  have hflat : flattenTensorMatter (basisTensorMatter p₀) = constUnitField J₀ := by
    ext J _
    simp only [flattenTensorMatter, evalTensorMatter, constUnitField, basisTensorMatter, J₀]
    have heq : ((tensorMatterEquivFin s r).symm J = p₀) ↔ (J = tensorMatterEquivFin s r p₀) :=
      ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply], fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩
    simp [heq]
  refine ⟨pairCouplingLagrangian (n := n) J₀ J₁,
    (jetZeroCoordCLM J₀).contDiff.mul (jetZeroCoordCLM J₁).contDiff,
    mul_zero 0, fun _ _ _ ↦ contDiff_const, fun x ↦ ?_⟩
  have hel : ∀ I β α,
      tensorEulerLagrangeExpr (n := n) (pairCouplingLagrangian (n := n) J₀ J₁)
          (basisTensorMatter p₀) I β α x =
        if (⟨I, β, α⟩ : TensorMatterIndex D N_m s r) = ⟨I₀, β₁, α₁⟩ then 1 else 0 := by
    intro I β α
    rw [tensorEulerLagrangeExpr_apply, hflat, eulerLagrangeExpr_pairCouplingLagrangian hJ,
      show J₁ = tensorMatterEquivFin s r ⟨I₀, β₁, α₁⟩ from rfl]
    simp only [Equiv.apply_eq_iff_eq]
  rw [tensorOnShellCurrentFromCoeffs_apply, Finset.sum_eq_single I₀]
  · rw [Finset.sum_eq_single β₁]
    · rw [Finset.sum_eq_single α₁]
      · simp [hel]
      · intro α _ hα
        have hne : (⟨I₀, β₁, α⟩ : TensorMatterIndex D N_m s r) ≠ ⟨I₀, β₁, α₁⟩ := by
          intro h; injection h with _ hp'; exact hα (congrArg Prod.snd hp')
        simp [hel, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro β _ hβ
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (⟨I₀, β, α⟩ : TensorMatterIndex D N_m s r) ≠ ⟨I₀, β₁, α₁⟩ := by
        intro h; injection h with _ hp'; exact hβ (congrArg Prod.fst hp')
      simp [hel, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro I _ hI
    refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : (⟨I, β, α⟩ : TensorMatterIndex D N_m s r) ≠ ⟨I₀, β₁, α₁⟩ := by
      intro h; exact hI (congrArg Sigma.fst h)
    simp [hel, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Non-Scalar Non-Vanishing (Multi-Species)**: in spacetime dimension `D ≥ 2`, whenever at
least one matter species `I₀` has positive tensor rank `0 < s I₀ + r I₀`, there exist a smooth
homogeneous local Lagrangian `L_m` (`L_m 0 = 0`), a smooth tensor configuration `Φ`, and spacetime
indices `μ, ν` such that `Ψ_ν^μ` is everywhere non-zero. -/
theorem exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero_multi
    {D N_m n : ℕ} (hD : 2 ≤ D) {s r : Fin N_m → ℕ}
    (hrank : ∃ I : Fin N_m, 0 < s I + r I) :
    ∃ (L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ)
      (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
        EuclideanSpace ℝ (Fin D) → ℝ)
      (μ ν : Fin D),
      ContDiff ℝ ∞ L_m ∧ L_m 0 = 0 ∧
      (∀ I β α, ContDiff ℝ ∞ (Φ I β α)) ∧
      ∀ x : EuclideanSpace ℝ (Fin D),
        tensorOnShellCurrentFromCoeffs Φ (tensorEulerLagrangeExpr L_m Φ) μ ν x ≠ 0 := by
  obtain ⟨I₀, hI₀⟩ := hrank
  let μ : Fin D := ⟨0, by omega⟩
  let ν : Fin D := ⟨1, by omega⟩
  have hμν : μ ≠ ν := fun h ↦ by have hv := congrArg Fin.val h; simp [μ, ν] at hv
  have hcases : 0 < s I₀ ∨ 0 < r I₀ := by omega
  rcases hcases with hs | hr
  · let i₀ : Fin (s I₀) := ⟨0, hs⟩
    let β₀ : Fin (s I₀) → Fin D := fun _ ↦ μ
    let β₁ : Fin (s I₀) → Fin D := Function.update β₀ i₀ ν
    let α₀ : Fin (r I₀) → Fin D := fun _ ↦ μ
    have hβ : β₀ ≠ β₁ := fun h ↦ by have hi := congrFun h i₀; simp [β₀, β₁, hμν] at hi
    let p₀ : TensorMatterIndex D N_m s r := ⟨I₀, β₀, α₀⟩
    have hp : p₀ ≠ ⟨I₀, β₁, α₀⟩ := by
      intro h; injection h with _ hpair; exact hβ (congrArg Prod.fst hpair)
    obtain ⟨L_m, hL, hL0, hΦ, hval⟩ := exists_lagrangian_for_basis_pair (n := n) hp μ ν
    refine ⟨L_m, basisTensorMatter p₀, μ, ν, hL, hL0, hΦ, fun x ↦ ?_⟩
    rw [hval x, tensorDiffeoCoeff1_apply]
    have hpart1 : (∑ i : Fin (s I₀),
          if β₁ i = ν then basisTensorMatter p₀ I₀ (Function.update β₁ i μ) α₀ x else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · have hupd : Function.update β₁ i₀ μ = β₀ := by
          simp [β₁, β₀, Function.update_idem, Function.update_eq_self]
        simp [β₁, hupd, basisTensorMatter, p₀]
      · intro i _ hi
        have hbi : β₁ i ≠ ν := by simp [β₁, β₀, Function.update_of_ne hi, hμν]
        simp [hbi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpart2 : (∑ i : Fin (r I₀),
          if α₀ i = μ then basisTensorMatter p₀ I₀ β₁ (Function.update α₀ i ν) x else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne_p : (⟨I₀, β₁, Function.update α₀ i ν⟩ : TensorMatterIndex D N_m s r) ≠ p₀ := by
        intro h; injection h with _ hp'; exact hβ.symm (congrArg Prod.fst hp')
      simp [basisTensorMatter, hne_p]
    rw [hpart1, hpart2]
    norm_num
  · let k₀ : Fin (r I₀) := ⟨0, hr⟩
    let β₀ : Fin (s I₀) → Fin D := fun _ ↦ μ
    let α₀ : Fin (r I₀) → Fin D := fun _ ↦ ν
    let α₁ : Fin (r I₀) → Fin D := Function.update α₀ k₀ μ
    have hα : α₀ ≠ α₁ := fun h ↦ by have hk := congrFun h k₀; simp [α₀, α₁, hμν.symm] at hk
    let p₀ : TensorMatterIndex D N_m s r := ⟨I₀, β₀, α₀⟩
    have hp : p₀ ≠ ⟨I₀, β₀, α₁⟩ := by
      intro h; injection h with _ hpair; exact hα (congrArg Prod.snd hpair)
    obtain ⟨L_m, hL, hL0, hΦ, hval⟩ := exists_lagrangian_for_basis_pair (n := n) hp μ ν
    refine ⟨L_m, basisTensorMatter p₀, μ, ν, hL, hL0, hΦ, fun x ↦ ?_⟩
    rw [hval x, tensorDiffeoCoeff1_apply]
    have hpart1 : (∑ i : Fin (s I₀),
          if β₀ i = ν then basisTensorMatter p₀ I₀ (Function.update β₀ i μ) α₁ x else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [β₀, hμν]
    have hpart2 : (∑ k : Fin (r I₀),
          if α₁ k = μ then basisTensorMatter p₀ I₀ β₀ (Function.update α₁ k ν) x else 0) = 1 := by
      rw [Finset.sum_eq_single k₀]
      · have hupd : Function.update α₁ k₀ ν = α₀ := by
          simp [α₁, α₀, Function.update_idem, Function.update_eq_self]
        simp [α₁, hupd, basisTensorMatter, p₀]
      · intro k _ hk
        have hak : α₁ k ≠ μ := by simp [α₁, α₀, Function.update_of_ne hk, hμν.symm]
        simp [hak]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpart1, hpart2]
    norm_num

/-- **Non-Scalar Non-Vanishing (Single Species)**: for any non-scalar tensor rank `(s, r)` with
`0 < s + r` on a spacetime of dimension `D ≥ 2`, there exist a smooth homogeneous local Lagrangian
`L_m` and a smooth `(s, r)`-tensor field `Φ` for which `Ψ_ν^μ` is everywhere non-zero. -/
theorem exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero
    {D s r n : ℕ} (hD : 2 ≤ D) (hrank : 0 < s + r) :
    ∃ (L_m : JetFiber D (tensorMatterCard D 1 (fun _ ↦ s) (fun _ ↦ r)) n → ℝ)
      (Φ : ∀ _ : Fin 1, (Fin s → Fin D) → (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
      (μ ν : Fin D),
      ContDiff ℝ ∞ L_m ∧ L_m 0 = 0 ∧
      (∀ I β α, ContDiff ℝ ∞ (Φ I β α)) ∧
      ∀ x : EuclideanSpace ℝ (Fin D),
        tensorOnShellCurrentExplicit Φ (tensorEulerLagrangeExpr L_m Φ) μ ν x ≠ 0 := by
  obtain ⟨L_m, Φ, μ, ν, hL, hL0, hΦ, hne⟩ :=
    exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero_multi (n := n) hD
      (s := fun _ : Fin 1 ↦ s) (r := fun _ : Fin 1 ↦ r) ⟨0, hrank⟩
  refine ⟨L_m, Φ, μ, ν, hL, hL0, hΦ, fun x ↦ ?_⟩
  rw [← tensorOnShellCurrentFromCoeffs_eq_explicit]
  exact hne x

/-- **Complete Rank Characterization (`D ≥ 2`)**: the equation-of-motion current `Ψ_ν^μ` vanishes
identically across all smooth Lagrangians and smooth tensor configurations if and only if every
species is a scalar (`s I = 0 ∧ r I = 0`). -/
theorem tensorOnShellCurrent_forall_eq_zero_iff_scalars
    {D N_m n : ℕ} (hD : 2 ≤ D) {s r : Fin N_m → ℕ} :
    (∀ (L_m : JetFiber D (tensorMatterCard D N_m s r) n → ℝ), ContDiff ℝ ∞ L_m →
      ∀ (Φ : ∀ I : Fin N_m, (Fin (s I) → Fin D) → (Fin (r I) → Fin D) →
          EuclideanSpace ℝ (Fin D) → ℝ),
        (∀ I β α, ContDiff ℝ ∞ (Φ I β α)) →
        ∀ (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)),
          tensorOnShellCurrentFromCoeffs Φ (tensorEulerLagrangeExpr L_m Φ) μ ν x = 0) ↔
      (∀ I : Fin N_m, s I = 0 ∧ r I = 0) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨I₀, hI₀⟩ := hnot
    have hpos : 0 < s I₀ + r I₀ := by
      by_cases hs0 : s I₀ = 0
      · have hr0 := hI₀ hs0
        omega
      · omega
    obtain ⟨L_m, Φ, μ, ν, hL, _, hΦ, hne⟩ :=
      exists_smooth_lagrangian_tensorOnShellCurrent_ne_zero_multi (n := n) hD ⟨I₀, hpos⟩
    exact hne 0 (hall L_m hL Φ hΦ μ ν 0)
  · intro hscal _ _ Φ _ μ ν x
    exact tensorOnShellCurrent_eq_zero_of_scalars hscal Φ _ μ ν x

/-- **One-Dimensional Formula**: in `D = 1` spacetime, every species `I` contributes
`(s I - r I) * Φ_I * Ψ_I`, because all spacetime indices collapse to `0 : Fin 1`. -/
theorem tensorOnShellCurrent_oneDim_eq {N_m : ℕ} {s r : Fin N_m → ℕ}
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin 1) → (Fin (r I) → Fin 1) →
      EuclideanSpace ℝ (Fin 1) → ℝ)
    (μ ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x =
      ∑ I : Fin N_m, ((s I : ℝ) - (r I : ℝ)) *
        (Φ I (fun _ ↦ 0) (fun _ ↦ 0) x * Ψ_el I (fun _ ↦ 0) (fun _ ↦ 0) x) := by
  rcases Subsingleton.elim μ 0 with rfl
  rcases Subsingleton.elim ν 0 with rfl
  rw [tensorOnShellCurrentFromCoeffs_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_unique, Finset.sum_singleton]
  have hdef_s : (default : Fin (s I) → Fin 1) = fun _ ↦ 0 := Subsingleton.elim _ _
  have hdef_r : (default : Fin (r I) → Fin 1) = fun _ ↦ 0 := Subsingleton.elim _ _
  rw [hdef_s, hdef_r, tensorDiffeoCoeff1_apply]
  simp only [↓reduceIte, Function.update_eq_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Dimensional Sharpness of `D ≥ 2`**: in `D = 1` spacetime, any mixed tensor multiplet with
equal contravariant and covariant ranks `s I = r I` (for instance `s I = r I = 1`) has
identically vanishing `Ψ_ν^μ`, demonstrating that `2 ≤ D` is sharp for general non-scalar
tensors. -/
theorem tensorOnShellCurrent_oneDim_eq_zero_of_eq_rank {N_m : ℕ} {s r : Fin N_m → ℕ}
    (heq : ∀ I : Fin N_m, s I = r I)
    (Φ Ψ_el : ∀ I : Fin N_m, (Fin (s I) → Fin 1) → (Fin (r I) → Fin 1) →
      EuclideanSpace ℝ (Fin 1) → ℝ)
    (μ ν : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    tensorOnShellCurrentFromCoeffs Φ Ψ_el μ ν x = 0 := by
  rw [tensorOnShellCurrent_oneDim_eq]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hsub : ((s I : ℝ) - (r I : ℝ)) = 0 := by simp [heq I]
  rw [hsub, zero_mul]

end Papers.arxiv_2508_10540
