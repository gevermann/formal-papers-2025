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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_09568.CanonicalAnsatz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yang Model Realization and Relaxed `a d ≠ 1` Ansatz

This module formalizes Section 2.5 ("Yang model") of `arXiv:2509.09568v1` under standard Lean
axioms:

1. **`b = c = 0` reduction and obstruction**: reduction of `AreAnsatzCoefficients`
   for `b = c = 0` to `-a ∂_v a = β^2`, `-d ∂_u d = α^2`, and `a d = 1`; expanded algebraic
   equivalence `yang_sq_mul_eq`; and non-existence of separated solutions
   `k_1(u, z)`, `k_2(v, z)` when `α ≠ 0` and `β ≠ 0`.
2. **Relaxed `a d ≠ 1` Yang ansatz and ODE reduction**: Lorentz generator identity
   `M_{μν} = (x_μ p_ν - x_ν p_μ) / (a d)`, full `IsYangBrackets` realization from `{a, d} + ∂_z(a d)
   = 0`, exact cancellation of `u` and `v` terms in `{a, d} + ∂_z(a d)` for
   `a = √(k_1(z) - 2 β^2 v)` and `d = √(k_2(z) - 2 α^2 u)`, equivalence with
   `d/dz (k_1(z) k_2(z) - α^2 β^2 z^2) = 0`, and integration to `k_1(z) k_2(z) = α^2 β^2 z^2 + C`.
3. **Born-reciprocal Yang realization and singular-limit obstructions**: choice
   `k_1(z) = k_2(z) = √(1 + α^2 β^2 z^2)`, coordinate maps `(yangX, yangP)`, scalar generator
   `yangH = a d = √(1 - α^2 x^2 - β^2 p^2 - (α^2 β^2 / 2) M^2)` via `lorentzNormSq`, full
   `IsYangBrackets` verification, and failure to recover the Snyder algebra at `α = 0` or the
   projective de Sitter algebra at `β = 0`.

## Main declarations

- `Papers.arxiv_2509_09568.areAnsatzCoefficients_b_zero_c_zero_iff`,
  `Papers.arxiv_2509_09568.yang_sq_mul_eq`,
  `Papers.arxiv_2509_09568.not_exists_yang_ad_one_of_alpha_beta_ne_zero`: `b = c = 0` reduction
  and `\label{M7}` obstruction.
- `Papers.arxiv_2509_09568.lorentzGen_eq_yang_div`,
  `Papers.arxiv_2509_09568.canonicalBracket_ansatzX_ansatzP_of_yangRelaxed`,
  `Papers.arxiv_2509_09568.isYangBrackets_of_relaxedAnsatz`,
  `Papers.arxiv_2509_09568.yangSqrtA`, `Papers.arxiv_2509_09568.yangSqrtD`,
  `Papers.arxiv_2509_09568.yangSqrt_q1_eq`,
  `Papers.arxiv_2509_09568.yang_ode_iff_deriv_eq_zero`,
  `Papers.arxiv_2509_09568.yang_ode_eq_const`: relaxed ansatz and `\label{q1}` ODE integration.
- `Papers.arxiv_2509_09568.yangK`, `Papers.arxiv_2509_09568.yangA`,
  `Papers.arxiv_2509_09568.yangD`, `Papers.arxiv_2509_09568.yangX`,
  `Papers.arxiv_2509_09568.yangP`, `Papers.arxiv_2509_09568.yangXVec`,
  `Papers.arxiv_2509_09568.yangPVec`, `Papers.arxiv_2509_09568.yangH`,
  `Papers.arxiv_2509_09568.lorentzNormSq`,
  `Papers.arxiv_2509_09568.lorentzNormSq_lorentzGen`,
  `Papers.arxiv_2509_09568.yangH_eq_sqrt`, `Papers.arxiv_2509_09568.yangH_eq_sqrt_xp`,
  `Papers.arxiv_2509_09568.isYangBrackets_yang`,
  `Papers.arxiv_2509_09568.not_isSnyderBrackets_yang_alpha_zero`,
  `Papers.arxiv_2509_09568.not_isDeSitterBrackets_yang_beta_zero`: Born-reciprocal Yang
  realization and flat/commutative limit obstructions.

## Source correspondence

- Section 2.5, Eq.: `areAnsatzCoefficients_b_zero_c_zero_iff`, `yang_sq_mul_eq`,
  `yang_sqrt_mul_eq_one_iff`, `not_exists_yang_ad_one_of_alpha_beta_ne_zero`.
- Section 2.5, Eq.: `lorentzGen_eq_yang_div`,
  `canonicalBracket_ansatzX_ansatzP_of_yangRelaxed`, `isYangBrackets_of_relaxedAnsatz`,
  `yangSqrtA`, `yangSqrtD`, `yangSqrt_q1_eq`, `yang_ode_iff_deriv_eq_zero`, `yang_ode_eq_const`,
  `yang_ode_eq_const_on`, `isYangBrackets_yangSqrt`.
- Section 2.5, Born-reciprocal Yang realization: `yangK`, `yangA`, `yangD`, `yangX`, `yangP`,
  `yangXVec`, `yangPVec`, `yangH`, `lorentzNormSq`, `lorentzNormSq_lorentzGen`,
  `yangH_eq_sqrt`, `yangH_eq_sqrt_xp`, `isYangBrackets_yang`,
  `not_isSnyderBrackets_yang_alpha_zero`, `not_isDeSitterBrackets_yang_beta_zero`.

## Formalization Notes

- In Section 2.5, Eq., the third term prints `k_2(u, z)` as a typographical slip
  for `k_2(v, z)` (since `d^2 = k_2(v, z) - 2 α^2 u`).
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace

/-! ### 0. Internal Calculus and Bilinear Helpers -/

section InternalHelpers

variable {ι : Type*} [Fintype ι]

private theorem lowerVec_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    lowerVec η (c • v) = c • lowerVec η v := by
  ext μ
  simp only [lowerVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

private theorem minkowskiInner_smul_left (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η (c • u) v = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, ← inner_lowerVec_right, real_inner_smul_left]

private theorem minkowskiInner_smul_right (η : Matrix ι ι ℝ) (c : ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η u (c • v) = c * minkowskiInner η u v := by
  rw [← inner_lowerVec_right, lowerVec_smul, real_inner_smul_right, inner_lowerVec_right]

private theorem minkowskiNormSq_smul (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  rw [minkowskiNormSq_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiNormSq_def]
  ring

private theorem sum4_mul (η : Matrix ι ι ℝ) (u₁ u₂ v₁ v₂ : ι → ℝ) :
    (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ * (u₁ μ * v₁ ν) * (u₂ ρ * v₂ σ)) =
      (∑ μ, ∑ ρ, η μ ρ * u₁ μ * u₂ ρ) * (∑ ν, ∑ σ, η ν σ * v₁ ν * v₂ σ) := by
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

private theorem minkowskiInner_lowerVec_fst_snd (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    minkowskiInner η (lowerVec η w.1) w.2 = invZ w := by
  have h1 : minkowskiInner η w.1 (raiseVec η w.2) = invZ w := by
    rw [← inner_lowerVec_right, lowerVec_raiseVec hη, ← invZ_eq_inner]
  have h2 := minkowskiInner_lowerVec_lowerVec hη w.1 (raiseVec η w.2)
  rw [lowerVec_raiseVec hη, h1] at h2
  exact h2

private theorem hasInvariantPartials_comp {g : PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    {dug dvg dzg : ℝ} (hg : HasInvariantPartials η g w dug dvg dzg)
    {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g w)) :
    HasInvariantPartials η (fun w' ↦ φ (g w')) w (φ' * dug) (φ' * dvg) (φ' * dzg) := by
  have hcomp : HasFDerivAt (fun w' ↦ φ (g w'))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ').comp (fderiv ℝ g w)) w :=
    hφ.hasFDerivAt.comp w hg.diff.hasFDerivAt
  refine ⟨hcomp.differentiableAt, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [partialY_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      ← partialY_def, hg.partialY_eq]
    ring
  · rw [partialXi_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      ← partialXi_def, hg.partialXi_eq]
    ring

private theorem canonicalBracket_coordYCov_of_hasInvariantPartials (hη : IsMinkowskiMetric η)
    {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {duf dvf dzf : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf) (μ : ι) :
    canonicalBracket f (coordYCov η μ) w = -(dvf * coordXi μ w + dzf * coordYCov η μ w) := by
  rw [canonicalBracket_eq_sum]
  simp only [partialXi_coordYCov, partialY_coordYCov, mul_zero, zero_sub, Finset.sum_neg_distrib]
  have hsum : (∑ ρ, partialXi ρ f w * η μ ρ) = ∑ ρ, η μ ρ * partialXi ρ f w :=
    Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
  rw [hsum, hf.sum_eta_mul_partialXi hη μ]

private theorem canonicalBracket_coordXi_of_hasInvariantPartials
    {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {duf dvf dzf : ℝ}
    (hf : HasInvariantPartials η f w duf dvf dzf) (μ : ι) :
    canonicalBracket f (coordXi μ) w = duf * coordYCov η μ w + dzf * coordXi μ w := by
  rw [canonicalBracket_eq_sum]
  simp only [partialXi_coordXi, partialY_coordXi, mul_zero, sub_zero, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hf.partialY_eq]

end InternalHelpers

/-! ### 1. `b = c = 0` Reduction and Functional Equation `\label{M7}` -/

section BCZeroReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- When `b = 0` and `c = 0`, the master system `AreAnsatzCoefficients` reduces to
`-a ∂_v a = β^2`, `-d ∂_u d = α^2`, and `a d = 1`. -/
theorem areAnsatzCoefficients_b_zero_c_zero_iff {α β : ℝ} {a d : PhaseSpace ι → ℝ}
    {w : PhaseSpace ι} {dua dva dza dud dvd dzd : ℝ}
    (ha : HasInvariantPartials η a w dua dva dza)
    (hd : HasInvariantPartials η d w dud dvd dzd) :
    AreAnsatzCoefficients η α β a (fun _ ↦ 0) (fun _ ↦ 0) d w
        dua dva dza 0 0 0 0 0 0 dud dvd dzd ↔
      -a w * dva = β ^ 2 ∧ -d w * dud = α ^ 2 ∧ a w * d w = 1 := by
  constructor
  · rintro ⟨_, _, _, _, hs1, hs2, hs3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hs1, hs2, hs3⟩
    exact ⟨ha, hasInvariantPartials_const η 0 w, hasInvariantPartials_const η 0 w, hd,
      by linarith, by linarith, by linarith⟩

/-- Pointwise square of a function satisfying `HasInvariantPartials` satisfies
`HasInvariantPartials` with scaled partials, relating `-a ∂_v a = β^2` to
`∂_v (a^2) = -2 β^2`. -/
theorem hasInvariantPartials_sq {f : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {du dv dz : ℝ}
    (hf : HasInvariantPartials η f w du dv dz) :
    HasInvariantPartials η (fun w' ↦ f w' ^ 2) w
      (2 * f w * du) (2 * f w * dv) (2 * f w * dz) := by
  have heq : (fun w' ↦ f w' ^ 2) = fun w' ↦ f w' * f w' := funext fun w' ↦ sq (f w')
  rw [heq]
  convert hf.mul hf using 1 <;> ring

end BCZeroReduction

/-- Algebraic equivalence between `(k₁ - 2 β^2 v)(k₂ - 2 α^2 u) = 1` and its
expanded polynomial form `k₁ k₂ - 2 α^2 u k₁ - 2 β^2 v k₂ + 4 α^2 β^2 u v = 1`. Note that the
printed equation in the source writes `k₂(u, z)` as a typographical slip for `k₂(v, z)` in its
third term. -/
theorem yang_sq_mul_eq (k₁ k₂ α β u v : ℝ) :
    (k₁ - 2 * β ^ 2 * v) * (k₂ - 2 * α ^ 2 * u) = 1 ↔
      k₁ * k₂ - 2 * α ^ 2 * u * k₁ - 2 * β ^ 2 * v * k₂ +
        4 * α ^ 2 * β ^ 2 * u * v = 1 := by
  have h : (k₁ - 2 * β ^ 2 * v) * (k₂ - 2 * α ^ 2 * u) =
      k₁ * k₂ - 2 * α ^ 2 * u * k₁ - 2 * β ^ 2 * v * k₂ +
        4 * α ^ 2 * β ^ 2 * u * v := by ring
  rw [h]

/-- Equivalence between `√(k₁ - 2 β^2 v) * √(k₂ - 2 α^2 u) = 1` and the functional equation
`\label{M7}` when `0 ≤ k₁ - 2 β^2 v`. -/
theorem yang_sqrt_mul_eq_one_iff {k₁ k₂ α β u v : ℝ} (hk₁ : 0 ≤ k₁ - 2 * β ^ 2 * v) :
    Real.sqrt (k₁ - 2 * β ^ 2 * v) * Real.sqrt (k₂ - 2 * α ^ 2 * u) = 1 ↔
      k₁ * k₂ - 2 * α ^ 2 * u * k₁ - 2 * β ^ 2 * v * k₂ +
        4 * α ^ 2 * β ^ 2 * u * v = 1 := by
  rw [← Real.sqrt_mul hk₁, Real.sqrt_eq_one, yang_sq_mul_eq]

/-- Non-existence of separated solutions `k₁(u)`, `k₂(v)` (at fixed `z`) to
`(k₁(u) - 2 β^2 v)(k₂(v) - 2 α^2 u) = 1` when `α ≠ 0` and `β ≠ 0`, even on a `3 × 2` grid
`{u₀, u₁, u₂} × {v₀, v₁}` of pairwise distinct `uᵢ` and distinct `vⱼ`. -/
theorem not_exists_yang_ad_one_of_alpha_beta_ne_zero {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {u₀ u₁ u₂ v₀ v₁ : ℝ} (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂) (hv : v₀ ≠ v₁) :
    ¬ ∃ k₁ k₂ : ℝ → ℝ,
      ∀ u ∈ ({u₀, u₁, u₂} : Set ℝ), ∀ v ∈ ({v₀, v₁} : Set ℝ),
        (k₁ u - 2 * β ^ 2 * v) * (k₂ v - 2 * α ^ 2 * u) = 1 := by
  rintro ⟨k₁, k₂, h⟩
  let A : ℝ → ℝ := fun u ↦ k₁ u - 2 * β ^ 2 * v₀
  let B : ℝ → ℝ := fun u ↦ k₁ u - 2 * β ^ 2 * v₁
  let Δ : ℝ := 2 * β ^ 2 * (v₁ - v₀)
  let δ : ℝ := k₂ v₀ - k₂ v₁
  have hΔ : Δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hβ)) (sub_ne_zero.mpr hv.symm)
  have hA0 : A u₀ * (k₂ v₀ - 2 * α ^ 2 * u₀) = 1 := h u₀ (by simp) v₀ (by simp)
  have hA1 : A u₁ * (k₂ v₀ - 2 * α ^ 2 * u₁) = 1 := h u₁ (by simp) v₀ (by simp)
  have hA2 : A u₂ * (k₂ v₀ - 2 * α ^ 2 * u₂) = 1 := h u₂ (by simp) v₀ (by simp)
  have hB0 : B u₀ * (k₂ v₁ - 2 * α ^ 2 * u₀) = 1 := h u₀ (by simp) v₁ (by simp)
  have hB1 : B u₁ * (k₂ v₁ - 2 * α ^ 2 * u₁) = 1 := h u₁ (by simp) v₁ (by simp)
  have hB2 : B u₂ * (k₂ v₁ - 2 * α ^ 2 * u₂) = 1 := h u₂ (by simp) v₁ (by simp)
  have hdiffA : ∀ {u u' : ℝ}, u ≠ u' →
      A u * (k₂ v₀ - 2 * α ^ 2 * u) = 1 → A u' * (k₂ v₀ - 2 * α ^ 2 * u') = 1 →
      A u ≠ A u' := by
    intro u u' huu' hu hu' hAA
    rw [hAA] at hu
    have hlin : A u' * (2 * α ^ 2 * (u' - u)) = 0 := by linear_combination hu - hu'
    rcases mul_eq_zero.mp hlin with hAz | hux
    · rw [hAz, zero_mul] at hu'
      exact one_ne_zero hu'.symm
    · have h0 : u' - u = 0 :=
        (mul_eq_zero.mp hux).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hα))
      exact huu' (sub_eq_zero.mp h0).symm
  have hA01 : A u₀ ≠ A u₁ := hdiffA hu01 hA0 hA1
  have hA02 : A u₀ ≠ A u₂ := hdiffA hu02 hA0 hA2
  have hA12 : A u₁ ≠ A u₂ := hdiffA hu12 hA1 hA2
  have hrel : ∀ {u : ℝ}, A u * (k₂ v₀ - 2 * α ^ 2 * u) = 1 →
      B u * (k₂ v₁ - 2 * α ^ 2 * u) = 1 → δ * (A u * B u) = -Δ := by
    intro u hAu hBu
    have hAB : A u - B u = Δ := by dsimp [A, B, Δ]; ring
    linear_combination -A u * hBu + B u * hAu + hAB
  have hr0 := hrel hA0 hB0
  have hr1 := hrel hA1 hB1
  have hr2 := hrel hA2 hB2
  have hδ : δ ≠ 0 := by
    intro hδ0
    rw [hδ0, zero_mul] at hr0
    exact hΔ (neg_eq_zero.mp hr0.symm)
  have hAB01 : A u₀ * B u₀ = A u₁ * B u₁ := by
    have hmul : δ * (A u₀ * B u₀ - A u₁ * B u₁) = 0 := by linear_combination hr0 - hr1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hδ)
  have hAB02 : A u₀ * B u₀ = A u₂ * B u₂ := by
    have hmul : δ * (A u₀ * B u₀ - A u₂ * B u₂) = 0 := by linear_combination hr0 - hr2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hδ)
  have hB_eq : ∀ u, B u = A u - Δ := fun u ↦ by dsimp [A, B, Δ]; ring
  rw [hB_eq u₀, hB_eq u₁] at hAB01
  rw [hB_eq u₀, hB_eq u₂] at hAB02
  have hf1 : (A u₀ - A u₁) * (A u₀ + A u₁ - Δ) = 0 := by linear_combination hAB01
  have hf2 : (A u₀ - A u₂) * (A u₀ + A u₂ - Δ) = 0 := by linear_combination hAB02
  have hs1 : A u₀ + A u₁ - Δ = 0 := (mul_eq_zero.mp hf1).resolve_left (sub_ne_zero.mpr hA01)
  have hs2 : A u₀ + A u₂ - Δ = 0 := (mul_eq_zero.mp hf2).resolve_left (sub_ne_zero.mpr hA02)
  exact hA12 (by linarith)

/-! ### 2. Relaxed `a d ≠ 1` Yang Ansatz and ODE Integration -/

section RelaxedYangAnsatz

variable {ι : Type*} [Fintype ι]

/-- Under `b = c = 0` and `a d ≠ 0`, the Lorentz generator satisfies
`M_{μν} = (x_μ p_ν - x_ν p_μ) / (a d)`. -/
theorem lorentzGen_eq_yang_div (η : Matrix ι ι ℝ) (a d : PhaseSpace ι → ℝ)
    (μ ν : ι) (w : PhaseSpace ι) (had : a w * d w ≠ 0) :
    lorentzGen η μ ν w =
      (ansatzX η a (fun _ ↦ 0) μ w * ansatzP η (fun _ ↦ 0) d ν w -
        ansatzX η a (fun _ ↦ 0) ν w * ansatzP η (fun _ ↦ 0) d μ w) / (a w * d w) := by
  simpa using lorentzGen_eq_ansatz_div η a (fun _ ↦ 0) (fun _ ↦ 0) d μ ν w (by simpa using had)

/-- General square-root position factor `a = √(k₁(z) - 2 β^2 v)` for the relaxed `b = c = 0`
Yang ansatz. -/
noncomputable def yangSqrtA (η : Matrix ι ι ℝ) (k₁ : ℝ → ℝ) (β : ℝ) (w : PhaseSpace ι) : ℝ :=
  Real.sqrt (k₁ (invZ w) - 2 * β ^ 2 * invV η w)

theorem yangSqrtA_def (η : Matrix ι ι ℝ) (k₁ : ℝ → ℝ) (β : ℝ) :
    yangSqrtA (ι := ι) η k₁ β = fun w ↦ Real.sqrt (k₁ (invZ w) - 2 * β ^ 2 * invV η w) :=
  funext fun w ↦ by rw [yangSqrtA]

@[simp, grind =] theorem yangSqrtA_apply (η : Matrix ι ι ℝ) (k₁ : ℝ → ℝ) (β : ℝ)
    (w : PhaseSpace ι) :
    yangSqrtA η k₁ β w = Real.sqrt (k₁ (invZ w) - 2 * β ^ 2 * invV η w) := by
  rw [yangSqrtA_def]

/-- General square-root momentum factor `d = √(k₂(z) - 2 α^2 u)` for the relaxed `b = c = 0`
Yang ansatz. -/
noncomputable def yangSqrtD (η : Matrix ι ι ℝ) (k₂ : ℝ → ℝ) (α : ℝ) (w : PhaseSpace ι) : ℝ :=
  Real.sqrt (k₂ (invZ w) - 2 * α ^ 2 * invU η w)

theorem yangSqrtD_def (η : Matrix ι ι ℝ) (k₂ : ℝ → ℝ) (α : ℝ) :
    yangSqrtD (ι := ι) η k₂ α = fun w ↦ Real.sqrt (k₂ (invZ w) - 2 * α ^ 2 * invU η w) :=
  funext fun w ↦ by rw [yangSqrtD]

@[simp, grind =] theorem yangSqrtD_apply (η : Matrix ι ι ℝ) (k₂ : ℝ → ℝ) (α : ℝ)
    (w : PhaseSpace ι) :
    yangSqrtD η k₂ α w = Real.sqrt (k₂ (invZ w) - 2 * α ^ 2 * invU η w) := by
  rw [yangSqrtD_def]

/-- At the phase-space origin `w = 0`, the unit normalization `h(0) = a(0) d(0) = 1` selects the
integration constant `C = k₁(0) k₂(0) = 1` when `0 ≤ k₁(0)`. -/
theorem yangSqrt_origin_eq_one_iff (η : Matrix ι ι ℝ) {k₁ k₂ : ℝ → ℝ} {α β : ℝ}
    (hk₁ : 0 ≤ k₁ 0) :
    yangSqrtA η k₁ β 0 * yangSqrtD η k₂ α 0 = 1 ↔ k₁ 0 * k₂ 0 = 1 := by
  have hz : invZ (0 : PhaseSpace ι) = 0 := by simp [invZ_apply, coordY_apply, coordXi_apply]
  have hu : invU η (0 : PhaseSpace ι) = 0 := by simp [invU_apply, coordY_apply]
  have hv : invV η (0 : PhaseSpace ι) = 0 := by simp [invV_apply, coordXi_apply]
  rw [yangSqrtA_apply, yangSqrtD_apply, hz, hu, hv, mul_zero, mul_zero, sub_zero, sub_zero,
    ← Real.sqrt_mul hk₁, Real.sqrt_eq_one]

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Mixed Poisson bracket `{x_μ, p_ν} = η_{μν} a d` for the relaxed `b = c = 0` ansatz with
`∂_u a = 0`, `∂_v d = 0`, and `{a, d} + ∂_z(a d) = 0`. -/
theorem canonicalBracket_ansatzX_ansatzP_of_yangRelaxed (hη : IsMinkowskiMetric η)
    {a d : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dva dza dud dzd : ℝ}
    (ha : HasInvariantPartials η a w 0 dva dza)
    (hd : HasInvariantPartials η d w dud 0 dzd)
    (hq1 : canonicalBracket a d w + (a w * dzd + d w * dza) = 0) (μ ν : ι) :
    canonicalBracket (ansatzX η a (fun _ ↦ 0) μ) (ansatzP η (fun _ ↦ 0) d ν) w =
      η μ ν * (a w * d w) := by
  have hb := hasInvariantPartials_const η 0 w
  have hc := hasInvariantPartials_const η 0 w
  rw [canonicalBracket_ansatzX_ansatzP hη ha hb hc hd μ ν]
  simp only [mul_zero, sub_zero, zero_mul, add_zero]
  have h1 : canonicalBracket a (fun _ ↦ (0 : ℝ)) w = 0 := by rw [ha.canonicalBracket_eq hη hb]; ring
  have h2 : canonicalBracket (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) w = 0 := canonicalBracket_self _ _
  have h3 : canonicalBracket (fun _ ↦ (0 : ℝ)) d w = 0 := by rw [hb.canonicalBracket_eq hη hd]; ring
  rw [h1, h2, h3]
  simp only [mul_zero, add_zero]
  linear_combination (coordYCov η μ w * coordXi ν w) * hq1

/-- Full `IsYangBrackets` algebra realization for the relaxed `b = c = 0` canonical ansatz
`x_μ = a ȳ_μ`, `p_μ = d ξ̄_μ`, `M_{μν} = ȳ_μ ξ̄_ν - ȳ_ν ξ̄_μ`, and `h = a d` when
`-a ∂_v a = β^2`, `-d ∂_u d = α^2`, and `{a, d} + ∂_z(a d) = 0`. -/
theorem isYangBrackets_of_relaxedAnsatz (hη : IsMinkowskiMetric η)
    {α β : ℝ} {a d : PhaseSpace ι → ℝ} {w : PhaseSpace ι} {dva dza dud dzd : ℝ}
    (ha : HasInvariantPartials η a w 0 dva dza)
    (hd : HasInvariantPartials η d w dud 0 dzd)
    (ha_eq : -a w * dva = β ^ 2)
    (hd_eq : -d w * dud = α ^ 2)
    (hq1 : canonicalBracket a d w + (a w * dzd + d w * dza) = 0) :
    IsYangBrackets η α β (ansatzX η a (fun _ ↦ 0)) (ansatzP η (fun _ ↦ 0) d)
      (lorentzGen η) (fun w' ↦ a w' * d w') w where
  MM μ ν ρ σ := canonicalBracket_lorentzGen_lorentzGen hη μ ν ρ σ w
  Mx μ ν ρ := canonicalBracket_lorentzGen_ansatzX hη ha (hasInvariantPartials_const η 0 w) μ ν ρ
  Mp μ ν ρ := canonicalBracket_lorentzGen_ansatzP hη (hasInvariantPartials_const η 0 w) hd μ ν ρ
  xx μ ν := by
    have hb := hasInvariantPartials_const η 0 w
    rw [canonicalBracket_ansatzX_ansatzX hη ha hb μ ν]
    have hbr : canonicalBracket a (fun _ ↦ (0 : ℝ)) w = 0 := by
      rw [ha.canonicalBracket_eq hη hb]; ring
    rw [hbr]
    linear_combination (lorentzGen η μ ν w) * ha_eq
  pp μ ν := by
    have hc := hasInvariantPartials_const η 0 w
    rw [canonicalBracket_ansatzP_ansatzP hη hc hd μ ν]
    have hbr : canonicalBracket (fun _ ↦ (0 : ℝ)) d w = 0 := by
      rw [hc.canonicalBracket_eq hη hd]; ring
    rw [hbr]
    linear_combination (lorentzGen η μ ν w) * hd_eq
  xp μ ν := canonicalBracket_ansatzX_ansatzP_of_yangRelaxed hη ha hd hq1 μ ν
  hx μ := by
    have hx_eq : ansatzX η a (fun _ ↦ 0) μ = fun w' ↦ a w' * coordYCov η μ w' := by
      ext w'; simp [ansatzX_apply]
    have hp_eq : ansatzP η (fun _ ↦ 0) d μ w = d w * coordXi μ w := by
      simp [ansatzP_apply]
    rw [hx_eq, hp_eq, canonicalBracket_leibniz_left _ ha.diff hd.diff,
      canonicalBracket_leibniz d ha.diff (differentiableAt_coordYCov η μ w),
      canonicalBracket_leibniz a ha.diff (differentiableAt_coordYCov η μ w),
      canonicalBracket_self, mul_zero, add_zero,
      canonicalBracket_symm d a,
      canonicalBracket_coordYCov_of_hasInvariantPartials hη ha μ,
      canonicalBracket_coordYCov_of_hasInvariantPartials hη hd μ]
    linear_combination (a w * coordYCov η μ w) * (-hq1) + (d w * coordXi μ w) * ha_eq
  hp μ := by
    have hp_eq : ansatzP η (fun _ ↦ 0) d μ = fun w' ↦ d w' * coordXi μ w' := by
      ext w'; simp [ansatzP_apply]
    have hx_eq : ansatzX η a (fun _ ↦ 0) μ w = a w * coordYCov η μ w := by
      simp [ansatzX_apply]
    rw [hp_eq, hx_eq, canonicalBracket_leibniz_left _ ha.diff hd.diff,
      canonicalBracket_leibniz d hd.diff (differentiableAt_coordXi μ w),
      canonicalBracket_leibniz a hd.diff (differentiableAt_coordXi μ w),
      canonicalBracket_self, mul_zero, add_zero,
      canonicalBracket_coordXi_of_hasInvariantPartials ha μ,
      canonicalBracket_coordXi_of_hasInvariantPartials hd μ]
    linear_combination (d w * coordXi μ w) * hq1 + (a w * coordYCov η μ w) * (-hd_eq)
  hM μ ν := by
    rw [canonicalBracket_symm, (ha.mul hd).canonicalBracket_lorentzGen hη μ ν, neg_zero]

/-- Invariant chain-rule partials for `yangSqrtA η k₁ β` when `k₁` is differentiable at `z`. -/
theorem hasInvariantPartials_yangSqrtA (hη : IsMinkowskiMetric η)
    {k₁ : ℝ → ℝ} {β k₁' : ℝ} {w : PhaseSpace ι}
    (hk₁ : HasDerivAt k₁ k₁' (invZ w)) (hdom : 0 < k₁ (invZ w) - 2 * β ^ 2 * invV η w) :
    HasInvariantPartials η (yangSqrtA η k₁ β) w
      0 (-(β ^ 2) / yangSqrtA η k₁ β w) (k₁' / (2 * yangSqrtA η k₁ β w)) := by
  have h1 := hasInvariantPartials_comp (hasInvariantPartials_invZ η w) hk₁
  have h2 := h1.sub ((hasInvariantPartials_invV hη w).const_mul (2 * β ^ 2))
  have h3 := h2.sqrt hdom.ne'
  rw [yangSqrtA_def]
  convert h3 using 1 <;> (try dsimp only) <;> ring

/-- Invariant chain-rule partials for `yangSqrtD η k₂ α` when `k₂` is differentiable at `z`. -/
theorem hasInvariantPartials_yangSqrtD (hη : IsMinkowskiMetric η)
    {k₂ : ℝ → ℝ} {α k₂' : ℝ} {w : PhaseSpace ι}
    (hk₂ : HasDerivAt k₂ k₂' (invZ w)) (hdom : 0 < k₂ (invZ w) - 2 * α ^ 2 * invU η w) :
    HasInvariantPartials η (yangSqrtD η k₂ α) w
      (-(α ^ 2) / yangSqrtD η k₂ α w) 0 (k₂' / (2 * yangSqrtD η k₂ α w)) := by
  have h1 := hasInvariantPartials_comp (hasInvariantPartials_invZ η w) hk₂
  have h2 := h1.sub ((hasInvariantPartials_invU hη w).const_mul (2 * α ^ 2))
  have h3 := h2.sqrt hdom.ne'
  rw [yangSqrtD_def]
  convert h3 using 1 <;> (try dsimp only) <;> ring

/-- Exact cancellation of `u` and `v` terms in `{a, d} + ∂_z(a d)` for
`a = √(k₁(z) - 2 β^2 v)` and `d = √(k₂(z) - 2 α^2 u)`:
`{a, d} + (a ∂_z d + d ∂_z a) = (k₁(z) k₂'(z) + k₂(z) k₁'(z) - 2 α^2 β^2 z) / (2 a d)`. -/
theorem yangSqrt_q1_eq (hη : IsMinkowskiMetric η)
    {k₁ k₂ : ℝ → ℝ} {α β k₁' k₂' : ℝ} {w : PhaseSpace ι}
    (hk₁ : HasDerivAt k₁ k₁' (invZ w)) (hk₂ : HasDerivAt k₂ k₂' (invZ w))
    (hdom₁ : 0 < k₁ (invZ w) - 2 * β ^ 2 * invV η w)
    (hdom₂ : 0 < k₂ (invZ w) - 2 * α ^ 2 * invU η w) :
    canonicalBracket (yangSqrtA η k₁ β) (yangSqrtD η k₂ α) w +
      (yangSqrtA η k₁ β w * (k₂' / (2 * yangSqrtD η k₂ α w)) +
        yangSqrtD η k₂ α w * (k₁' / (2 * yangSqrtA η k₁ β w))) =
      (k₁ (invZ w) * k₂' + k₂ (invZ w) * k₁' - 2 * α ^ 2 * β ^ 2 * invZ w) /
        (2 * yangSqrtA η k₁ β w * yangSqrtD η k₂ α w) := by
  have ha := hasInvariantPartials_yangSqrtA hη hk₁ hdom₁
  have hd := hasInvariantPartials_yangSqrtD hη hk₂ hdom₂
  have ha_ne : yangSqrtA η k₁ β w ≠ 0 := by
    rw [yangSqrtA_apply]; exact (Real.sqrt_pos.mpr hdom₁).ne'
  have hd_ne : yangSqrtD η k₂ α w ≠ 0 := by
    rw [yangSqrtD_apply]; exact (Real.sqrt_pos.mpr hdom₂).ne'
  have ha_sq : yangSqrtA η k₁ β w ^ 2 = k₁ (invZ w) - 2 * β ^ 2 * invV η w := by
    rw [yangSqrtA_apply, Real.sq_sqrt hdom₁.le]
  have hd_sq : yangSqrtD η k₂ α w ^ 2 = k₂ (invZ w) - 2 * α ^ 2 * invU η w := by
    rw [yangSqrtD_apply, Real.sq_sqrt hdom₂.le]
  rw [ha.canonicalBracket_eq hη hd]
  field_simp
  linear_combination k₂' * ha_sq + k₁' * hd_sq

end RelaxedYangAnsatz

/-- Derivative computation `d/dt (k₁(t) k₂(t) - α^2 β^2 t^2) = k₁(z) k₂' + k₂(z) k₁' - 2 α^2 β^2 z`
at `z`. -/
theorem hasDerivAt_yangOde {k₁ k₂ : ℝ → ℝ} {α β z k₁' k₂' : ℝ}
    (hk₁ : HasDerivAt k₁ k₁' z) (hk₂ : HasDerivAt k₂ k₂' z) :
    HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2)
      (k₁ z * k₂' + k₂ z * k₁' - 2 * α ^ 2 * β ^ 2 * z) z := by
  have h1 := (hk₁.mul hk₂).sub (((hasDerivAt_pow 2 z).const_mul (α ^ 2 * β ^ 2)))
  convert h1 using 1
  ring

/-- Equivalence between the algebraic ODE `k₁(z) k₂' + k₂(z) k₁' - 2 α^2 β^2 z = 0` and
`HasDerivAt (fun t ↦ k₁(t) k₂(t) - α^2 β^2 t^2) 0 z`. -/
theorem yang_ode_iff_deriv_eq_zero {k₁ k₂ : ℝ → ℝ} {α β z k₁' k₂' : ℝ}
    (hk₁ : HasDerivAt k₁ k₁' z) (hk₂ : HasDerivAt k₂ k₂' z) :
    k₁ z * k₂' + k₂ z * k₁' - 2 * α ^ 2 * β ^ 2 * z = 0 ↔
      HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2) 0 z := by
  have hd := hasDerivAt_yangOde (α := α) (β := β) hk₁ hk₂
  exact ⟨fun h ↦ h ▸ hd, fun h0 ↦ hd.unique h0⟩

/-- Global integration of the Yang ODE: if `d/dt (k₁(t) k₂(t) - α^2 β^2 t^2) = 0` everywhere on `ℝ`,
then `k₁(z) k₂(z) = α^2 β^2 z^2 + k₁(0) k₂(0)` for all `z : ℝ`. -/
theorem yang_ode_eq_const {k₁ k₂ : ℝ → ℝ} {α β : ℝ}
    (hz : ∀ z : ℝ, HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2) 0 z) (z : ℝ) :
    k₁ z * k₂ z = α ^ 2 * β ^ 2 * z ^ 2 + k₁ 0 * k₂ 0 := by
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hz t).differentiableAt)
    (fun t ↦ (hz t).deriv) z 0
  linarith

/-- Open-domain integration of the Yang ODE: if `d/dt (k₁(t) k₂(t) - α^2 β^2 t^2) = 0` on an open
preconnected set `s : Set ℝ`, then there exists a constant `C : ℝ` such that
`k₁(z) k₂(z) = α^2 β^2 z^2 + C` for all `z ∈ s`. -/
theorem yang_ode_eq_const_on {k₁ k₂ : ℝ → ℝ} {α β : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (hz : ∀ z ∈ s, HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2) 0 z) :
    ∃ C : ℝ, ∀ z ∈ s, k₁ z * k₂ z = α ^ 2 * β ^ 2 * z ^ 2 + C := by
  obtain ⟨C, hC⟩ := hs.exists_is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hz t ht).deriv)
  exact ⟨C, fun z hz ↦ by have h := hC z hz; linarith⟩

section RelaxedYangConsequences

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Equivalence between `{a, d} + ∂_z(a d) = 0` for `(yangSqrtA, yangSqrtD)` and the zero
derivative condition on `k₁ k₂ - α^2 β^2 z^2`. -/
theorem yangSqrt_q1_eq_zero_iff (hη : IsMinkowskiMetric η)
    {k₁ k₂ : ℝ → ℝ} {α β k₁' k₂' : ℝ} {w : PhaseSpace ι}
    (hk₁ : HasDerivAt k₁ k₁' (invZ w)) (hk₂ : HasDerivAt k₂ k₂' (invZ w))
    (hdom₁ : 0 < k₁ (invZ w) - 2 * β ^ 2 * invV η w)
    (hdom₂ : 0 < k₂ (invZ w) - 2 * α ^ 2 * invU η w) :
    canonicalBracket (yangSqrtA η k₁ β) (yangSqrtD η k₂ α) w +
      (yangSqrtA η k₁ β w * (k₂' / (2 * yangSqrtD η k₂ α w)) +
        yangSqrtD η k₂ α w * (k₁' / (2 * yangSqrtA η k₁ β w))) = 0 ↔
      HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2) 0 (invZ w) := by
  have ha_ne : yangSqrtA η k₁ β w ≠ 0 := by
    rw [yangSqrtA_apply]; exact (Real.sqrt_pos.mpr hdom₁).ne'
  have hd_ne : yangSqrtD η k₂ α w ≠ 0 := by
    rw [yangSqrtD_apply]; exact (Real.sqrt_pos.mpr hdom₂).ne'
  rw [yangSqrt_q1_eq hη hk₁ hk₂ hdom₁ hdom₂, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (mul_ne_zero two_ne_zero ha_ne) hd_ne),
    yang_ode_iff_deriv_eq_zero hk₁ hk₂]

/-- Any solution `(k₁, k₂)` of `d/dt (k₁(t) k₂(t) - α^2 β^2 t^2) = 0` yields an `IsYangBrackets`
realization via `(yangSqrtA, yangSqrtD)` on the positivity domain. -/
theorem isYangBrackets_yangSqrt (hη : IsMinkowskiMetric η)
    {k₁ k₂ : ℝ → ℝ} {α β k₁' k₂' : ℝ} {w : PhaseSpace ι}
    (hk₁ : HasDerivAt k₁ k₁' (invZ w)) (hk₂ : HasDerivAt k₂ k₂' (invZ w))
    (hdom₁ : 0 < k₁ (invZ w) - 2 * β ^ 2 * invV η w)
    (hdom₂ : 0 < k₂ (invZ w) - 2 * α ^ 2 * invU η w)
    (hode : HasDerivAt (fun t ↦ k₁ t * k₂ t - α ^ 2 * β ^ 2 * t ^ 2) 0 (invZ w)) :
    IsYangBrackets η α β
      (ansatzX η (yangSqrtA η k₁ β) (fun _ ↦ 0))
      (ansatzP η (fun _ ↦ 0) (yangSqrtD η k₂ α))
      (lorentzGen η) (fun w' ↦ yangSqrtA η k₁ β w' * yangSqrtD η k₂ α w') w := by
  have ha := hasInvariantPartials_yangSqrtA hη hk₁ hdom₁
  have hd := hasInvariantPartials_yangSqrtD hη hk₂ hdom₂
  have ha_ne : yangSqrtA η k₁ β w ≠ 0 := by
    rw [yangSqrtA_apply]; exact (Real.sqrt_pos.mpr hdom₁).ne'
  have hd_ne : yangSqrtD η k₂ α w ≠ 0 := by
    rw [yangSqrtD_apply]; exact (Real.sqrt_pos.mpr hdom₂).ne'
  have hq1 := (yangSqrt_q1_eq_zero_iff hη hk₁ hk₂ hdom₁ hdom₂).mpr hode
  refine isYangBrackets_of_relaxedAnsatz hη ha hd ?_ ?_ hq1
  · field_simp
  · field_simp

end RelaxedYangConsequences

/-! ### 3. Born-Reciprocal Yang Realization and Singular Limits -/

section BornReciprocalYang

/-- Born-reciprocal radial function `k(z) = √(1 + α^2 β^2 z^2)` solving `k(z)^2 = 1 + α^2 β^2 z^2`.
-/
noncomputable def yangK (α β z : ℝ) : ℝ := Real.sqrt (1 + α ^ 2 * β ^ 2 * z ^ 2)

theorem yangK_def (α β : ℝ) : yangK α β = fun z ↦ Real.sqrt (1 + α ^ 2 * β ^ 2 * z ^ 2) :=
  funext fun z ↦ by rw [yangK]

@[simp, grind =] theorem yangK_apply (α β z : ℝ) :
    yangK α β z = Real.sqrt (1 + α ^ 2 * β ^ 2 * z ^ 2) := by rw [yangK_def]

/-- Strict positivity `0 < yangK α β z` for all `α, β, z : ℝ`. -/
theorem yangK_pos (α β z : ℝ) : 0 < yangK α β z := by
  rw [yangK_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square identity `yangK α β z ^ 2 = 1 + α^2 β^2 z^2`. -/
theorem yangK_sq (α β z : ℝ) : yangK α β z ^ 2 = 1 + α ^ 2 * β ^ 2 * z ^ 2 := by
  rw [yangK_apply, Real.sq_sqrt (by positivity)]

/-- Born-reciprocity exchange symmetry `yangK α β z = yangK β α z`. -/
theorem yangK_symm (α β z : ℝ) : yangK α β z = yangK β α z := by
  simp only [yangK_apply]; ring_nf

/-- At `α = 0`, `yangK` equals `1`. -/
theorem yangK_alpha_zero (β z : ℝ) : yangK 0 β z = 1 := by simp [yangK_apply]

/-- At `β = 0`, `yangK` equals `1`. -/
theorem yangK_beta_zero (α z : ℝ) : yangK α 0 z = 1 := by simp [yangK_apply]

/-- Derivative `d/dz yangK(z) = α^2 β^2 z / yangK(z)`. -/
theorem hasDerivAt_yangK (α β z : ℝ) :
    HasDerivAt (yangK α β) (α ^ 2 * β ^ 2 * z / yangK α β z) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + α ^ 2 * β ^ 2 * t ^ 2) (2 * α ^ 2 * β ^ 2 * z) z := by
    have h1 := ((hasDerivAt_pow 2 z).const_mul (α ^ 2 * β ^ 2)).const_add 1
    convert h1 using 1
    ring
  have hsqrt := harg.sqrt (by positivity)
  rw [yangK_def]
  convert hsqrt using 1
  dsimp only
  have hne : Real.sqrt (1 + α ^ 2 * β ^ 2 * z ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- The choice `k₁ = k₂ = yangK α β` solves the Yang ODE `d/dt (k₁ k₂ - α^2 β^2 t^2) = 0`. -/
theorem hasDerivAt_yangK_mul_self (α β z : ℝ) :
    HasDerivAt (fun t ↦ yangK α β t * yangK α β t - α ^ 2 * β ^ 2 * t ^ 2) 0 z := by
  have hk := hasDerivAt_yangK α β z
  rw [← yang_ode_iff_deriv_eq_zero hk hk]
  have hne : yangK α β z ≠ 0 := (yangK_pos α β z).ne'
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- Born-reciprocal Yang position coefficient `a(w) = √(√(1 + α^2 β^2 z^2) - β^2 ξ̄^2)`. -/
noncomputable def yangA (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : ℝ :=
  Real.sqrt (yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)

theorem yangA_def (η : Matrix ι ι ℝ) (α β : ℝ) :
    yangA η α β = fun w ↦ Real.sqrt (yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [yangA]

@[simp, grind =] theorem yangA_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangA η α β w = Real.sqrt (yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [yangA_def]

/-- Born-reciprocal Yang momentum coefficient `d(w) = √(√(1 + α^2 β^2 z^2) - α^2 ȳ^2)`. -/
noncomputable def yangD (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : ℝ :=
  Real.sqrt (yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1)

theorem yangD_def (η : Matrix ι ι ℝ) (α β : ℝ) :
    yangD η α β = fun w ↦ Real.sqrt (yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :=
  funext fun w ↦ by rw [yangD]

@[simp, grind =] theorem yangD_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangD η α β w = Real.sqrt (yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) := by
  rw [yangD_def]

/-- Identification `yangA η α β = yangSqrtA η (yangK α β) β`. -/
theorem yangA_eq_yangSqrtA (η : Matrix ι ι ℝ) (α β : ℝ) :
    yangA η α β = yangSqrtA η (yangK α β) β := by
  ext w
  rw [yangA_apply, yangSqrtA_apply, invV_eq_minkowskiNormSq]
  ring_nf

/-- Identification `yangD η α β = yangSqrtD η (yangK α β) α`. -/
theorem yangD_eq_yangSqrtD (η : Matrix ι ι ℝ) (α β : ℝ) :
    yangD η α β = yangSqrtD η (yangK α β) α := by
  ext w
  rw [yangD_apply, yangSqrtD_apply, invU_eq_minkowskiNormSq]
  ring_nf

/-- Born reciprocity relation `yangD η α β w = yangA η β α (w.2, w.1)` exchanging position and
momentum variables alongside `(α, β)`. -/
theorem yangD_eq_yangA_swap (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangD η α β w = yangA η β α (w.2, w.1) := by
  have hz : invZ (w.2, w.1) = invZ w := by
    rw [invZ_eq_inner, invZ_eq_inner, real_inner_comm]
  rw [yangD_apply, yangA_apply, hz, yangK_symm]

/-- At `α = 0`, `yangD` equals `1`. -/
theorem yangD_alpha_zero (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    yangD η 0 β w = 1 := by simp [yangD_apply]

/-- At `β = 0`, `yangA` equals `1`. -/
theorem yangA_beta_zero (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) :
    yangA η α 0 w = 1 := by simp [yangA_apply]

/-- Covariant position coordinate `x_μ = ȳ_μ √(√(1 + α^2 β^2 z^2) - β^2 ξ̄^2)` of the
Born-reciprocal Yang realization. -/
noncomputable def yangX (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzX η (yangA η α β) (fun _ ↦ 0) μ w

theorem yangX_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    yangX η α β μ = ansatzX η (yangA η α β) (fun _ ↦ 0) μ :=
  funext fun w ↦ by rw [yangX]

@[simp, grind =] theorem yangX_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    yangX η α β μ w = yangA η α β w * coordYCov η μ w := by
  rw [yangX_def, ansatzX_apply, zero_mul, add_zero]

/-- Covariant momentum coordinate `p_μ = ξ̄_μ √(√(1 + α^2 β^2 z^2) - α^2 ȳ^2)` of the
Born-reciprocal Yang realization. -/
noncomputable def yangP (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  ansatzP η (fun _ ↦ 0) (yangD η α β) μ w

theorem yangP_def (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) :
    yangP η α β μ = ansatzP η (fun _ ↦ 0) (yangD η α β) μ :=
  funext fun w ↦ by rw [yangP]

@[simp, grind =] theorem yangP_apply (η : Matrix ι ι ℝ) (α β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    yangP η α β μ w = yangD η α β w * coordXi μ w := by
  rw [yangP_def, ansatzP_apply, zero_mul, zero_add]

/-- Bundled covariant position vector `x_μ(w)` of the Born-reciprocal Yang realization. -/
noncomputable def yangXVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ yangX η α β μ w

theorem yangXVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangXVec η α β w = WithLp.toLp 2 fun μ ↦ yangX η α β μ w := by rw [yangXVec]

@[simp, grind =] theorem yangXVec_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι)
    (μ : ι) : yangXVec η α β w μ = yangX η α β μ w := by rw [yangXVec_def]

/-- Bundled covariant momentum vector `p_μ(w)` of the Born-reciprocal Yang realization. -/
noncomputable def yangPVec (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ yangP η α β μ w

theorem yangPVec_def (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangPVec η α β w = WithLp.toLp 2 fun μ ↦ yangP η α β μ w := by rw [yangPVec]

@[simp, grind =] theorem yangPVec_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι)
    (μ : ι) : yangPVec η α β w μ = yangP η α β μ w := by rw [yangPVec_def]

/-- Scalar Yang generator `h = a d` of the Born-reciprocal Yang realization. -/
noncomputable def yangH (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) : ℝ :=
  yangA η α β w * yangD η α β w

theorem yangH_def (η : Matrix ι ι ℝ) (α β : ℝ) :
    yangH η α β = fun w ↦ yangA η α β w * yangD η α β w :=
  funext fun w ↦ by rw [yangH]

@[simp, grind =] theorem yangH_apply (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι) :
    yangH η α β w = yangA η α β w * yangD η α β w := by rw [yangH_def]

/-- At `α = 0`, `yangP` reduces to `coordXi`. -/
theorem yangP_alpha_zero (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) :
    yangP η 0 β μ w = coordXi μ w := by simp [yangP_apply]

/-- At `β = 0`, `yangX` reduces to `coordYCov`. -/
theorem yangX_beta_zero (η : Matrix ι ι ℝ) (α : ℝ) (μ : ι) (w : PhaseSpace ι) :
    yangX η α 0 μ w = coordYCov η μ w := by simp [yangX_apply]

/-- At `α = 0`, `yangH` reduces to `yangA`. -/
theorem yangH_alpha_zero (η : Matrix ι ι ℝ) (β : ℝ) (w : PhaseSpace ι) :
    yangH η 0 β w = yangA η 0 β w := by simp [yangH_apply]

/-- At `β = 0`, `yangH` reduces to `yangD`. -/
theorem yangH_beta_zero (η : Matrix ι ι ℝ) (α : ℝ) (w : PhaseSpace ι) :
    yangH η α 0 w = yangD η α 0 w := by simp [yangH_apply]

/-- Strict positivity `0 < yangH η α β w` on the square-root domain. -/
theorem yangH_pos (η : Matrix ι ι ℝ) (α β : ℝ) (w : PhaseSpace ι)
    (ha : 0 < yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    (hd : 0 < yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :
    0 < yangH η α β w := by
  rw [yangH_apply, yangA_apply, yangD_apply]
  exact mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hd)

/-- Representation of the Lorentz generator `M_{μν} = (x_μ p_ν - x_ν p_μ) / h` in terms of
`(yangX, yangP, yangH)`. -/
theorem lorentzGen_eq_yang_xp (η : Matrix ι ι ℝ) (α β : ℝ) (μ ν : ι) (w : PhaseSpace ι)
    (ha : 0 < yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    (hd : 0 < yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :
    lorentzGen η μ ν w =
      (yangX η α β μ w * yangP η α β ν w - yangX η α β ν w * yangP η α β μ w) /
        yangH η α β w := by
  have hH_ne : yangH η α β w ≠ 0 := (yangH_pos η α β w ha hd).ne'
  rw [yangH_apply] at hH_ne ⊢
  simpa only [yangX_def, yangP_def] using lorentzGen_eq_yang_div η (yangA η α β) (yangD η α β)
    μ ν w hH_ne

/-- Minkowski quadratic contraction `M^2 = ∑_{μ,ν,ρ,σ} η_{μρ} η_{νσ} M_{μν} M_{ρσ}` of a
rank-2 tensor `M : ι → ι → ℝ`. -/
def lorentzNormSq (η : Matrix ι ι ℝ) (M : ι → ι → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ * M μ ν * M ρ σ

theorem lorentzNormSq_def (η : Matrix ι ι ℝ) (M : ι → ι → ℝ) :
    lorentzNormSq η M = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ * M μ ν * M ρ σ := by
  rw [lorentzNormSq]

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Contraction identity `M^2 = 2 (ȳ^2 ξ̄^2 - z^2)` for the Lorentz generator
`M_{μν} = ȳ_μ ξ̄_ν - ȳ_ν ξ̄_μ`. -/
theorem lorentzNormSq_lorentzGen (hη : IsMinkowskiMetric η) (w : PhaseSpace ι) :
    lorentzNormSq η (fun μ ν ↦ lorentzGen η μ ν w) =
      2 * (minkowskiNormSq η w.1 * minkowskiNormSq η w.2 - invZ w ^ 2) := by
  rw [lorentzNormSq_def]
  have hsplit : (∑ μ, ∑ ν, ∑ ρ, ∑ σ,
      η μ ρ * η ν σ * lorentzGen η μ ν w * lorentzGen η ρ σ w) =
      (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η μ w * coordXi ν w) * (coordYCov η ρ w * coordXi σ w)) -
      (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η μ w * coordXi ν w) * (coordYCov η σ w * coordXi ρ w)) -
      (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η ρ w * coordXi σ w)) +
      (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η σ w * coordXi ρ w)) := by
    simp only [lorentzGen_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hsplit]
  have ht1 : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η μ w * coordXi ν w) * (coordYCov η ρ w * coordXi σ w)) =
      minkowskiNormSq η w.1 * minkowskiNormSq η w.2 := by
    rw [sum4_mul η (fun μ ↦ coordYCov η μ w) (fun ρ ↦ coordYCov η ρ w)
      (fun ν ↦ coordXi ν w) (fun σ ↦ coordXi σ w)]
    have hy : (∑ μ, ∑ ρ, η μ ρ * coordYCov η μ w * coordYCov η ρ w) = minkowskiNormSq η w.1 := by
      simpa [minkowskiNormSq_def, minkowskiInner_def, coordYCov_apply] using
        minkowskiNormSq_lowerVec hη w.1
    have hx : (∑ ν, ∑ σ, η ν σ * coordXi ν w * coordXi σ w) = minkowskiNormSq η w.2 := by
      simp [minkowskiNormSq_def, minkowskiInner_def, coordXi_apply]
    rw [hy, hx]
  have ht2 : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η μ w * coordXi ν w) * (coordYCov η σ w * coordXi ρ w)) = invZ w ^ 2 := by
    have hrew : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η μ w * coordXi ν w) * (coordYCov η σ w * coordXi ρ w)) =
        ∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
          (coordYCov η μ w * coordXi ν w) * (coordXi ρ w * coordYCov η σ w) :=
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hrew, sum4_mul η (fun μ ↦ coordYCov η μ w) (fun ρ ↦ coordXi ρ w)
      (fun ν ↦ coordXi ν w) (fun σ ↦ coordYCov η σ w)]
    have hzx : (∑ μ, ∑ ρ, η μ ρ * coordYCov η μ w * coordXi ρ w) = invZ w := by
      simpa [minkowskiInner_def, coordYCov_apply, coordXi_apply] using
        minkowskiInner_lowerVec_fst_snd hη w
    have hxz : (∑ ν, ∑ σ, η ν σ * coordXi ν w * coordYCov η σ w) = invZ w := by
      have hcomm := minkowskiInner_comm hη (lowerVec η w.1) w.2
      rw [minkowskiInner_lowerVec_fst_snd hη w] at hcomm
      simpa [minkowskiInner_def, coordYCov_apply, coordXi_apply] using hcomm.symm
    rw [hzx, hxz, sq]
  have ht3 : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η ρ w * coordXi σ w)) = invZ w ^ 2 := by
    have hrew : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η ρ w * coordXi σ w)) =
        ∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
          (coordXi μ w * coordYCov η ν w) * (coordYCov η ρ w * coordXi σ w) :=
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hrew, sum4_mul η (fun μ ↦ coordXi μ w) (fun ρ ↦ coordYCov η ρ w)
      (fun ν ↦ coordYCov η ν w) (fun σ ↦ coordXi σ w)]
    have hxz : (∑ μ, ∑ ρ, η μ ρ * coordXi μ w * coordYCov η ρ w) = invZ w := by
      have hcomm := minkowskiInner_comm hη (lowerVec η w.1) w.2
      rw [minkowskiInner_lowerVec_fst_snd hη w] at hcomm
      simpa [minkowskiInner_def, coordYCov_apply, coordXi_apply] using hcomm.symm
    have hzx : (∑ ν, ∑ σ, η ν σ * coordYCov η ν w * coordXi σ w) = invZ w := by
      simpa [minkowskiInner_def, coordYCov_apply, coordXi_apply] using
        minkowskiInner_lowerVec_fst_snd hη w
    rw [hxz, hzx, sq]
  have ht4 : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η σ w * coordXi ρ w)) =
      minkowskiNormSq η w.1 * minkowskiNormSq η w.2 := by
    have hrew : (∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
        (coordYCov η ν w * coordXi μ w) * (coordYCov η σ w * coordXi ρ w)) =
        ∑ μ, ∑ ν, ∑ ρ, ∑ σ, η μ ρ * η ν σ *
          (coordXi μ w * coordYCov η ν w) * (coordXi ρ w * coordYCov η σ w) :=
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hrew, sum4_mul η (fun μ ↦ coordXi μ w) (fun ρ ↦ coordXi ρ w)
      (fun ν ↦ coordYCov η ν w) (fun σ ↦ coordYCov η σ w)]
    have hx : (∑ μ, ∑ ρ, η μ ρ * coordXi μ w * coordXi ρ w) = minkowskiNormSq η w.2 := by
      simp [minkowskiNormSq_def, minkowskiInner_def, coordXi_apply]
    have hy : (∑ ν, ∑ σ, η ν σ * coordYCov η ν w * coordYCov η σ w) = minkowskiNormSq η w.1 := by
      simpa [minkowskiNormSq_def, minkowskiInner_def, coordYCov_apply] using
        minkowskiNormSq_lowerVec hη w.1
    rw [hx, hy, mul_comm]
  rw [ht1, ht2, ht3, ht4]
  ring

/-- Exact identity `h = √(1 - α^2 x^2 - β^2 p^2 - (α^2 β^2 / 2) M^2)` for the Born-reciprocal
Yang realization on the positivity domain. -/
theorem yangH_eq_sqrt (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (ha : 0 < yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    (hd : 0 < yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :
    yangH η α β w = Real.sqrt (1 - α ^ 2 * minkowskiNormSq η (yangXVec η α β w) -
      β ^ 2 * minkowskiNormSq η (yangPVec η α β w) -
      (α ^ 2 * β ^ 2 / 2) * lorentzNormSq η fun μ ν ↦ lorentzGen η μ ν w) := by
  have hx_vec : yangXVec η α β w = yangA η α β w • lowerVec η w.1 := by
    ext μ; simp [yangXVec_apply, yangX_apply, coordYCov_apply]
  have hp_vec : yangPVec η α β w = yangD η α β w • w.2 := by
    ext μ; simp [yangPVec_apply, yangP_apply, coordXi_apply]
  have hx_sq : minkowskiNormSq η (yangXVec η α β w) =
      yangA η α β w ^ 2 * minkowskiNormSq η w.1 := by
    rw [hx_vec, minkowskiNormSq_smul, minkowskiNormSq_lowerVec hη]
  have hp_sq : minkowskiNormSq η (yangPVec η α β w) =
      yangD η α β w ^ 2 * minkowskiNormSq η w.2 := by
    rw [hp_vec, minkowskiNormSq_smul]
  have ha_sq : yangA η α β w ^ 2 = yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2 := by
    rw [yangA_apply, Real.sq_sqrt ha.le]
  have hd_sq : yangD η α β w ^ 2 = yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1 := by
    rw [yangD_apply, Real.sq_sqrt hd.le]
  have hk_sq : yangK α β (invZ w) ^ 2 = 1 + α ^ 2 * β ^ 2 * invZ w ^ 2 := yangK_sq α β (invZ w)
  have hH_sq : yangH η α β w ^ 2 =
      1 - α ^ 2 * minkowskiNormSq η (yangXVec η α β w) -
        β ^ 2 * minkowskiNormSq η (yangPVec η α β w) -
        (α ^ 2 * β ^ 2 / 2) * lorentzNormSq η fun μ ν ↦ lorentzGen η μ ν w := by
    rw [yangH_apply, mul_pow, ha_sq, hd_sq, hx_sq, hp_sq, ha_sq, hd_sq,
      lorentzNormSq_lorentzGen hη w]
    linear_combination hk_sq
  rw [← Real.sqrt_sq (yangH_pos η α β w ha hd).le, hH_sq]

/-- Physical-coordinate form of `yangH_eq_sqrt` expressing `M_{μν}` as
`(x_μ p_ν - x_ν p_μ) / h`. -/
theorem yangH_eq_sqrt_xp (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (ha : 0 < yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    (hd : 0 < yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :
    yangH η α β w = Real.sqrt (1 - α ^ 2 * minkowskiNormSq η (yangXVec η α β w) -
      β ^ 2 * minkowskiNormSq η (yangPVec η α β w) -
      (α ^ 2 * β ^ 2 / 2) * lorentzNormSq η fun μ ν ↦
        (yangX η α β μ w * yangP η α β ν w - yangX η α β ν w * yangP η α β μ w) /
          yangH η α β w) := by
  have hM : (fun μ ν ↦
      (yangX η α β μ w * yangP η α β ν w - yangX η α β ν w * yangP η α β μ w) / yangH η α β w) =
      fun μ ν ↦ lorentzGen η μ ν w := by
    ext μ ν
    exact (lorentzGen_eq_yang_xp η α β μ ν w ha hd).symm
  rw [hM]
  exact yangH_eq_sqrt hη α β w ha hd

/-- Full Yang Poisson algebra verification `IsYangBrackets` for the Born-reciprocal realization
`(yangX, yangP, lorentzGen, yangH)` on the positivity domain. -/
theorem isYangBrackets_yang (hη : IsMinkowskiMetric η) (α β : ℝ) (w : PhaseSpace ι)
    (ha : 0 < yangK α β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    (hd : 0 < yangK α β (invZ w) - α ^ 2 * minkowskiNormSq η w.1) :
    IsYangBrackets η α β (yangX η α β) (yangP η α β) (lorentzGen η) (yangH η α β) w := by
  have ha' : 0 < yangK α β (invZ w) - 2 * β ^ 2 * invV η w := by
    rw [invV_eq_minkowskiNormSq]; linarith
  have hd' : 0 < yangK α β (invZ w) - 2 * α ^ 2 * invU η w := by
    rw [invU_eq_minkowskiNormSq]; linarith
  have hk := hasDerivAt_yangK α β (invZ w)
  have hode := hasDerivAt_yangK_mul_self α β (invZ w)
  have hy := isYangBrackets_yangSqrt hη hk hk ha' hd' hode
  have hx_eq : yangX η α β = ansatzX η (yangSqrtA η (yangK α β) β) (fun _ ↦ 0) :=
    funext fun μ ↦ by rw [yangX_def, yangA_eq_yangSqrtA]
  have hp_eq : yangP η α β = ansatzP η (fun _ ↦ 0) (yangSqrtD η (yangK α β) α) :=
    funext fun μ ↦ by rw [yangP_def, yangD_eq_yangSqrtD]
  have hH_eq : yangH η α β = fun w' ↦ yangSqrtA η (yangK α β) β w' *
      yangSqrtD η (yangK α β) α w' := by
    rw [yangH_def, yangA_eq_yangSqrtA, yangD_eq_yangSqrtD]
  rw [hx_eq, hp_eq, hH_eq]
  exact hy

/-- Failure of the flat limit (`α = 0`): for any `β ≠ 0` and nonzero momentum `w.2 ≠ 0` in the
domain `0 < 1 - β^2 ξ̄^2`, the Born-reciprocal Yang realization at `α = 0` does not satisfy the
Snyder Poisson algebra `IsSnyderBrackets`. -/
theorem not_isSnyderBrackets_yang_alpha_zero (hη : IsMinkowskiMetric η) {β : ℝ} (hβ : β ≠ 0)
    {w : PhaseSpace ι} (hdom : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) (hw2 : w.2 ≠ 0) :
    ¬ IsSnyderBrackets η β (yangX η 0 β) (yangP η 0 β) w := by
  intro hs
  have ha : 0 < yangK 0 β (invZ w) - β ^ 2 * minkowskiNormSq η w.2 := by
    simpa [yangK_alpha_zero] using hdom
  have hd : 0 < yangK 0 β (invZ w) - 0 ^ 2 * minkowskiNormSq η w.1 := by simp
  have hy := isYangBrackets_yang hη 0 β w ha hd
  set S : ℝ := yangA η 0 β w
  have hS_pos : 0 < S := by
    change 0 < Real.sqrt (yangK 0 β (invZ w) - β ^ 2 * minkowskiNormSq η w.2)
    exact Real.sqrt_pos.mpr ha
  have hS_sq : S ^ 2 = 1 - β ^ 2 * minkowskiNormSq η w.2 := by
    change Real.sqrt (yangK 0 β (invZ w) - β ^ 2 * minkowskiNormSq η w.2) ^ 2 = _
    rw [Real.sq_sqrt ha.le, yangK_alpha_zero]
  have hxp : ∀ μ ν, η μ ν * (S - 1) = β ^ 2 * w.2 μ * w.2 ν := fun μ ν ↦ by
    have hy_xp := hy.xp μ ν
    have hs_xp := hs.xp μ ν
    simp only [yangH_alpha_zero, yangP_alpha_zero, coordXi_apply] at hy_xp hs_xp
    linear_combination hs_xp - hy_xp
  have hsum : (Fintype.card ι : ℝ) * (S - 1) = 1 - S ^ 2 := by
    have hcon := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun ν (_ : ν ∈ Finset.univ) ↦
        congr_arg (fun t ↦ η μ ν * t) (hxp μ ν)
    have hdiag : ∀ μ, (∑ ν, η μ ν * η μ ν) = 1 := fun μ ↦ by rw [hη.sum_mul_right]; simp
    have hlhs : (∑ μ, ∑ ν, η μ ν * (η μ ν * (S - 1))) = (Fintype.card ι : ℝ) * (S - 1) := by
      have h1 : (∑ μ, ∑ ν, η μ ν * (η μ ν * (S - 1))) =
          (∑ μ, (∑ ν, η μ ν * η μ ν)) * (S - 1) := by
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [h1]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hrhs : (∑ μ, ∑ ν, η μ ν * (β ^ 2 * w.2 μ * w.2 ν)) = 1 - S ^ 2 := by
      have h1 : (∑ μ, ∑ ν, η μ ν * (β ^ 2 * w.2 μ * w.2 ν)) =
          β ^ 2 * minkowskiNormSq η w.2 := by
        rw [minkowskiNormSq_def, minkowskiInner_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [h1]
      linarith
    rw [hlhs, hrhs] at hcon
    exact hcon
  have hfac : (S - 1) * (S + 1 + (Fintype.card ι : ℝ)) = 0 := by linear_combination hsum
  have hpos : 0 < S + 1 + (Fintype.card ι : ℝ) := by positivity
  have hS1 : S = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  apply hw2
  ext μ
  have h0 := hxp μ μ
  rw [hS1, sub_self, mul_zero] at h0
  have hw0 : w.2 μ ^ 2 = 0 := by
    have : β ^ 2 * w.2 μ ^ 2 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hβ)
  exact sq_eq_zero_iff.mp hw0

/-- Failure of the commutative limit (`β = 0`): for any `α ≠ 0` and nonzero position `w.1 ≠ 0` in
the domain `0 < 1 - α^2 ȳ^2`, the Born-reciprocal Yang realization at `β = 0` does not satisfy
the projective de Sitter Poisson algebra `IsDeSitterBrackets`. -/
theorem not_isDeSitterBrackets_yang_beta_zero (hη : IsMinkowskiMetric η) {α : ℝ} (hα : α ≠ 0)
    {w : PhaseSpace ι} (hdom : 0 < 1 - α ^ 2 * minkowskiNormSq η w.1) (hw1 : w.1 ≠ 0) :
    ¬ IsDeSitterBrackets η α (yangX η α 0) (yangP η α 0) w := by
  intro hdS
  have ha : 0 < yangK α 0 (invZ w) - 0 ^ 2 * minkowskiNormSq η w.2 := by simp
  have hd : 0 < yangK α 0 (invZ w) - α ^ 2 * minkowskiNormSq η w.1 := by
    simpa [yangK_beta_zero] using hdom
  have hy := isYangBrackets_yang hη α 0 w ha hd
  set S : ℝ := yangD η α 0 w
  have hS_pos : 0 < S := by
    change 0 < Real.sqrt (yangK α 0 (invZ w) - α ^ 2 * minkowskiNormSq η w.1)
    exact Real.sqrt_pos.mpr hd
  have hS_sq : S ^ 2 = 1 - α ^ 2 * minkowskiNormSq η w.1 := by
    change Real.sqrt (yangK α 0 (invZ w) - α ^ 2 * minkowskiNormSq η w.1) ^ 2 = _
    rw [Real.sq_sqrt hd.le, yangK_beta_zero]
  have hxp : ∀ μ ν, η μ ν * (S - 1) = α ^ 2 * coordYCov η μ w * coordYCov η ν w := fun μ ν ↦ by
    have hy_xp := hy.xp μ ν
    have hd_xp := hdS.xp μ ν
    simp only [yangH_beta_zero, yangX_beta_zero] at hy_xp hd_xp
    linear_combination hd_xp - hy_xp
  have hsum : (Fintype.card ι : ℝ) * (S - 1) = 1 - S ^ 2 := by
    have hcon := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun ν (_ : ν ∈ Finset.univ) ↦
        congr_arg (fun t ↦ η μ ν * t) (hxp μ ν)
    have hdiag : ∀ μ, (∑ ν, η μ ν * η μ ν) = 1 := fun μ ↦ by rw [hη.sum_mul_right]; simp
    have hlhs : (∑ μ, ∑ ν, η μ ν * (η μ ν * (S - 1))) = (Fintype.card ι : ℝ) * (S - 1) := by
      have h1 : (∑ μ, ∑ ν, η μ ν * (η μ ν * (S - 1))) =
          (∑ μ, (∑ ν, η μ ν * η μ ν)) * (S - 1) := by
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [h1]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hrhs : (∑ μ, ∑ ν, η μ ν * (α ^ 2 * coordYCov η μ w * coordYCov η ν w)) = 1 - S ^ 2 := by
      have h1 : (∑ μ, ∑ ν, η μ ν * (α ^ 2 * coordYCov η μ w * coordYCov η ν w)) =
          α ^ 2 * minkowskiNormSq η w.1 := by
        rw [← minkowskiNormSq_lowerVec hη w.1, minkowskiNormSq_def, minkowskiInner_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by simp only [coordYCov_apply]; ring
      rw [h1]
      linarith
    rw [hlhs, hrhs] at hcon
    exact hcon
  have hfac : (S - 1) * (S + 1 + (Fintype.card ι : ℝ)) = 0 := by linear_combination hsum
  have hpos : 0 < S + 1 + (Fintype.card ι : ℝ) := by positivity
  have hS1 : S = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have hlow0 : lowerVec η w.1 = 0 := by
    ext μ
    have h0 := hxp μ μ
    rw [hS1, sub_self, mul_zero] at h0
    have hy0 : coordYCov η μ w ^ 2 = 0 := by
      have : α ^ 2 * coordYCov η μ w ^ 2 = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hα)
    simpa [coordYCov_apply] using sq_eq_zero_iff.mp hy0
  apply hw1
  have hraise := congr_arg (raiseVec η) hlow0
  have hr0 : raiseVec η (0 : EuclideanSpace ℝ ι) = 0 := by
    ext μ; simp [raiseVec_apply]
  rwa [raiseVec_lowerVec hη, hr0] at hraise

/-- Intended-domain non-vacuity check on `minkowskiMetric4`: at the timelike phase-space point
`w₀ = (e₀, e₀ + (1/2) e₁)` (`w₀.1 ≠ 0`, `w₀.2 ≠ 0`, `lorentzGen minkowskiMetric4 0 1 w₀ ≠ 0`),
the Yang domain positivity conditions hold for all `α, β : ℝ`, yielding a non-degenerate
`IsYangBrackets` realization. -/
theorem yang_nonvacuous_minkowskiMetric4 (α β : ℝ) :
    let w₀ : PhaseSpace (Fin 4) :=
      (EuclideanSpace.single 0 1,
        EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1)
    w₀.1 ≠ 0 ∧ w₀.2 ≠ 0 ∧ lorentzGen minkowskiMetric4 0 1 w₀ ≠ 0 ∧
      (0 < yangK α β (invZ w₀) - β ^ 2 * minkowskiNormSq minkowskiMetric4 w₀.2 ∧
        0 < yangK α β (invZ w₀) - α ^ 2 * minkowskiNormSq minkowskiMetric4 w₀.1) ∧
      IsYangBrackets minkowskiMetric4 α β (yangX minkowskiMetric4 α β)
        (yangP minkowskiMetric4 α β) (lorentzGen minkowskiMetric4)
        (yangH minkowskiMetric4 α β) w₀ := by
  intro w₀
  have hw1 : w₀.1 ≠ 0 := by
    intro h0
    have hc : w₀.1 0 = 0 := by rw [h0]; rfl
    simp [w₀] at hc
  have hw2 : w₀.2 ≠ 0 := by
    intro h0
    have hc : w₀.2 0 = 0 := by rw [h0]; rfl
    simp [w₀, PiLp.add_apply, PiLp.smul_apply] at hc
  have hM : lorentzGen minkowskiMetric4 0 1 w₀ ≠ 0 := by
    simp only [w₀, lorentzGen_apply, coordYCov_eq_sum, coordY_apply, coordXi_apply,
      Fin.sum_univ_four, minkowskiMetric4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    norm_num
  have hn1 : minkowskiNormSq minkowskiMetric4 w₀.1 = -1 := by
    simp only [w₀, minkowskiNormSq_def, minkowskiInner_def, Fin.sum_univ_four,
      minkowskiMetric4_apply, PiLp.single_apply]
    norm_num
  have hn2 : minkowskiNormSq minkowskiMetric4 w₀.2 = -(3 / 4 : ℝ) := by
    simp only [w₀, minkowskiNormSq_def, minkowskiInner_def, Fin.sum_univ_four,
      minkowskiMetric4_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    norm_num
  have hk : 0 < yangK α β (invZ w₀) := yangK_pos α β (invZ w₀)
  have ha : 0 < yangK α β (invZ w₀) - β ^ 2 * minkowskiNormSq minkowskiMetric4 w₀.2 := by
    rw [hn2]
    have : 0 ≤ β ^ 2 * (3 / 4 : ℝ) := by positivity
    linarith
  have hd : 0 < yangK α β (invZ w₀) - α ^ 2 * minkowskiNormSq minkowskiMetric4 w₀.1 := by
    rw [hn1]
    have : 0 ≤ α ^ 2 := sq_nonneg α
    linarith
  exact ⟨hw1, hw2, hM, ⟨ha, hd⟩,
    isYangBrackets_yang isMinkowskiMetric_minkowskiMetric4 α β w₀ ha hd⟩

end BornReciprocalYang

end Papers.arxiv_2509_09568
end
