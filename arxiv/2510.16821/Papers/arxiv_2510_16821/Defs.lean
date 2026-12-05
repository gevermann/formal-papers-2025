module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Plato, Bernd Hofmann, "Sparse
   variational regularization with oversmoothing penalty term in the scale of sequence spaces
   *", arXiv:2510.16821, https://arxiv.org/abs/2510.16821, DOI:
   https://doi.org/10.1088/1361-6420/ae57d4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.SequenceSpace.LpScale

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Foundational Definitions for Oversmoothing Variational Regularization in Sequence Spaces

This module develops the sequence-scale properties, Nashed ill-posedness predicates, conditional
stability extensions, oversmoothing Tikhonov functionals, and rate parameters along `ℓ_s(ℕ, ℝ)`
(`0 ≤ s < ∞`), proved under standard Lean axioms in `namespace Papers.arxiv_2510_16821`:

1. **Sequence scale & Radon–Riesz**: `powerGauge_ofReal_eq`, `norm_inclusion_ofReal_le`,
   `tendsto_norm_rpow_nhdsGT_zero`, `sequence_interpolation_ineq`, `radon_riesz_lp`,
   `inclusion_chain_parameters`.
2. **Nashed classification & strict singularity**: `IsNashedWellPosed`, `IsNashedIllPosed`,
   `IsNashedIllPosedTypeI`, `IsNashedIllPosedTypeII`,
   `isStrictlySingular_iff_no_closed_inf_isomorphism`,
   `isStrictlySingular_iff_not_isClosed_range_and_injective`.
3. **Conditional stability & scale extension**: `fact_one_le_ofReal`,
   `one_le_of_fact_one_le_ofReal`, `HasTwoSidedStability`, `stabilityExtension`,
   `stabilityExtensionRangeEquiv`, `scaleOperator`.
4. **Tikhonov regularization, rates & hard thresholding**: `tikhonovFunctional`,
   `tikhonovExtended`, `IsTikhonovMinimizer`, `convRateGamma1`, `stabRateGamma2`, `aprioriAlpha`,
   `auxDenomN`, `auxThresholdBeta`, `auxExponentKappa`, `postProcBeta`, `auxElement`,
   `postProcElement`.

## Source correspondence

* `arXiv:2510.16821` (`main.tex`):
  - `\label{eq:monoton}`,
    `\label{eq:parameters}`: Section 1 sequence-scale & Radon–Riesz theorems.
  - `\label{def:type}`, `\label{def:strictlysingular}`: Nashed classification & strict singularity.
  - `\label{eq:twosided}`, `\label{lem:basics}`: `HasTwoSidedStability`, `stabilityExtension`,
    `stabilityExtensionRangeEquiv`, `scaleOperator`.
  - `\label{eq:Tik}`, `\label{pro:well}`: `tikhonovFunctional`, `tikhonovExtended`,
    `IsTikhonovMinimizer`, `iInf_tikhonovExtended_eq`.
  - `\label{eq:gamma}`, `\label{th:postproc}`: rate exponents, thresholds, and elements.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_16821

open Filter Set Topology SequenceSpace
open scoped ENNReal NNReal lp

/-! ### 1. Real Sequence-Space Scale and Radon–Riesz Property -/

section SequenceScale

/-- Penalty gauge `ℛ_p(u)` on `ℓ_p(ℕ, ℝ)`: `‖u‖_p^p` for `0 < p` and `‖u‖_0` at `p = 0`. -/
theorem powerGauge_ofReal_eq {p : ℝ} (hp : 0 ≤ p) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    lp.powerGauge u = if 0 < p then ‖u‖ ^ p else ‖u‖ := by
  rw [lp.powerGauge_def, ENNReal.toReal_ofReal hp]

/-- Norm monotonicity `‖u‖_t ≤ ‖u‖_s` along `ℓ_s(ℕ, ℝ)` for `0 < s ≤ t`. -/
theorem norm_inclusion_ofReal_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (u : ℓ^(ENNReal.ofReal s)(ℕ, ℝ)) :
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal hst) u‖ ≤ ‖u‖ :=
  lp.norm_inclusion_le (ENNReal.ofReal_pos.mpr hs).ne' (ENNReal.ofReal_le_ofReal hst) u

/-- Zero-exponent limit `lim_{p → 0⁺} ‖u‖_p^p = ‖u‖_0` for every sparse sequence `u ∈ ℓ_0(ℕ, ℝ)`. -/
theorem tendsto_norm_rpow_nhdsGT_zero (u : ℓ⁰(ℕ, ℝ)) :
    Tendsto (fun p : ℝ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) u‖ ^ p)
      (𝓝[>] 0) (𝓝 ‖u‖) :=
  lp.tendsto_norm_inclusion_rpow_nhdsGT_zero u

/-- Interpolation `‖u‖_r^r ≤ ℛ_p(u)^θ * ‖u‖_a^{a(1 - θ)}` (`θ = (a - r)/(a - p)`, `0 ≤ p ≤ r < a`).
-/
theorem sequence_interpolation_ineq {p r a : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r) (hr0 : 0 < r)
    (hra : r < a) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u‖ ^ r ≤
      lp.powerGauge u ^ ((a - r) / (a - p)) *
        ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpr.trans hra.le)) u‖ ^
          (a * (1 - (a - r) / (a - p))) :=
  lp.norm_inclusion_ofReal_rpow_le_interpolation hp0 hpr hr0 hra u

/-- Radon–Riesz (Kadec–Klee) property on `ℓ_p(ℕ, ℝ)` (`0 < p < ∞`): coordinatewise convergence and
norm convergence `‖u_n‖_p → ‖u‖_p` imply `‖u_n - u‖_p → 0`. -/
theorem radon_riesz_lp {p : ℝ} (hp : 0 < p) {u_n : ℕ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    {u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hcoord : ∀ k : ℕ, Tendsto (fun n ↦ u_n n k) atTop (𝓝 (u k)))
    (hnorm : Tendsto (fun n ↦ ‖u_n n‖) atTop (𝓝 ‖u‖)) :
    Tendsto (fun n ↦ ‖u_n n - u‖) atTop (𝓝 0) :=
  lp.tendsto_norm_sub_of_tendsto_coord_of_tendsto_norm
    (by rw [ENNReal.toReal_ofReal hp.le]; exact hp) hcoord hnorm

/-- Compatibility of `lp.inclusion` across `p ≤ q ≤ r ≤ a` (`ℓ_p ↪ ℓ_q ↪ ℓ_r ↪ ℓ_a`). -/
theorem inclusion_chain_parameters {p q r a : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) (hra : r ≤ a)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    lp.inclusion (ENNReal.ofReal_le_ofReal hra)
      (lp.inclusion (ENNReal.ofReal_le_ofReal hqr)
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpq) u)) =
      lp.inclusion (ENNReal.ofReal_le_ofReal ((hpq.trans hqr).trans hra)) u := by
  simp only [lp.inclusion_inclusion]

end SequenceScale

/-! ### 2. Nashed's Well-Posedness and Ill-Posedness Classification -/

section NashedClassification
variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- `T : X →L[𝕜] Y` is well-posed in the sense of Nashed if `T.range` is closed in `Y`. -/
def IsNashedWellPosed (T : X →L[𝕜] Y) : Prop := IsClosed (T.range : Set Y)
@[simp, grind =] theorem isNashedWellPosed_iff (T : X →L[𝕜] Y) :
    IsNashedWellPosed T ↔ IsClosed (T.range : Set Y) := (Iff.rfl)
alias isNashedWellPosed_def := isNashedWellPosed_iff
theorem isNashedWellPosed_iff_isClosed_range (T : X →L[𝕜] Y) :
    IsNashedWellPosed T ↔ IsClosed (Set.range T) := by
  rw [isNashedWellPosed_def, LinearMap.coe_range, ContinuousLinearMap.coe_coe]

/-- `T : X →L[𝕜] Y` is ill-posed in the sense of Nashed if `T.range` is not closed in `Y`. -/
def IsNashedIllPosed (T : X →L[𝕜] Y) : Prop := ¬ IsClosed (T.range : Set Y)
@[simp, grind =] theorem isNashedIllPosed_iff (T : X →L[𝕜] Y) :
    IsNashedIllPosed T ↔ ¬ IsClosed (T.range : Set Y) := (Iff.rfl)
alias isNashedIllPosed_def := isNashedIllPosed_iff
theorem isNashedIllPosed_iff_not_isNashedWellPosed (T : X →L[𝕜] Y) :
    IsNashedIllPosed T ↔ ¬ IsNashedWellPosed T := by
  rw [isNashedIllPosed_def, isNashedWellPosed_def]
theorem not_isNashedIllPosed_iff (T : X →L[𝕜] Y) : ¬ IsNashedIllPosed T ↔ IsNashedWellPosed T := by
  rw [isNashedIllPosed_def, isNashedWellPosed_def, not_not]

/-- `T : X →L[𝕜] Y` is ill-posed of type I if `T.range` is non-closed and contains an
infinite-dimensional closed subspace of `Y`. -/
def IsNashedIllPosedTypeI (T : X →L[𝕜] Y) : Prop :=
  IsNashedIllPosed T ∧ ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z
@[simp, grind =] theorem isNashedIllPosedTypeI_iff (T : X →L[𝕜] Y) :
    IsNashedIllPosedTypeI T ↔ IsNashedIllPosed T ∧
      ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z := (Iff.rfl)
alias isNashedIllPosedTypeI_def := isNashedIllPosedTypeI_iff

/-- `T : X →L[𝕜] Y` is ill-posed of type II if `T.range` is non-closed and contains no
infinite-dimensional closed subspace of `Y`. -/
def IsNashedIllPosedTypeII (T : X →L[𝕜] Y) : Prop :=
  IsNashedIllPosed T ∧
    ¬ ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z
@[simp, grind =] theorem isNashedIllPosedTypeII_iff (T : X →L[𝕜] Y) :
    IsNashedIllPosedTypeII T ↔ IsNashedIllPosed T ∧
      ¬ ∃ Z : Submodule 𝕜 Y, Z ≤ T.range ∧ IsClosed (Z : Set Y) ∧ ¬ Module.Finite 𝕜 Z := (Iff.rfl)
alias isNashedIllPosedTypeII_def := isNashedIllPosedTypeII_iff

theorem IsNashedIllPosedTypeI.isNashedIllPosed {T : X →L[𝕜] Y} (h : IsNashedIllPosedTypeI T) :
    IsNashedIllPosed T := h.1
theorem IsNashedIllPosedTypeII.isNashedIllPosed {T : X →L[𝕜] Y} (h : IsNashedIllPosedTypeII T) :
    IsNashedIllPosed T := h.1
theorem not_isNashedIllPosedTypeI_and_typeII (T : X →L[𝕜] Y) :
    ¬ (IsNashedIllPosedTypeI T ∧ IsNashedIllPosedTypeII T) := fun ⟨hI, hII⟩ ↦ hII.2 hI.2
theorem isNashedIllPosed_iff_typeI_or_typeII (T : X →L[𝕜] Y) :
    IsNashedIllPosed T ↔ IsNashedIllPosedTypeI T ∨ IsNashedIllPosedTypeII T := by
  rw [isNashedIllPosedTypeI_def, isNashedIllPosedTypeII_def, ← and_or_left]
  exact (and_iff_left (em _)).symm

end NashedClassification

section StrictlySingularIsomorphism
variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a Banach domain `X`, `T : X →L[𝕜] Y` is strictly singular iff on every closed
infinite-dimensional subspace `M ≤ X`, `T` never restricts to an isomorphism onto a closed `Z ≤ Y`.
-/
theorem isStrictlySingular_iff_no_closed_inf_isomorphism [CompleteSpace X] (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ¬ ∃ (Z : Submodule 𝕜 Y) (_ : IsClosed (Z : Set Y)) (e : M ≃L[𝕜] Z),
          ∀ x : M, (e x : Y) = T x := by
  refine ⟨fun hT M hM_closed hM_inf ⟨Z, hZ_closed, e, he⟩ ↦ ?_,
    fun h M hM_closed hM_inf ⟨c, hc, hbd⟩ ↦ ?_⟩
  · have hcomp : ⇑(T.comp M.subtypeL) = (Subtype.val : Z → Y) ∘ ⇑e := by ext x; exact (he x).symm
    have hemb : Topology.IsClosedEmbedding (T.comp M.subtypeL) :=
      hcomp ▸ hZ_closed.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
    exact (ContinuousLinearMap.isStrictlySingular_iff_not_isClosedEmbedding T).mp hT M hM_closed
      hM_inf hemb
  · have : CompleteSpace M := hM_closed.completeSpace_coe
    let S : M →L[𝕜] Y := T.comp M.subtypeL
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) S :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
        calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          _ ≤ c⁻¹ * ‖S (x - y)‖ := mul_le_mul_of_nonneg_left (hbd (x - y)) (inv_nonneg.mpr hc.le)
    have hZ_closed : IsClosed (S.range : Set Y) := by
      rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
      exact (hanti.isClosedEmbedding S.uniformContinuous).isClosed_range
    let eAlg : M ≃ₗ[𝕜] S.range := LinearEquiv.ofInjective S.toLinearMap hanti.injective
    let invCLM : S.range →L[𝕜] M := eAlg.symm.mkContinuous c⁻¹ fun y ↦ by
      obtain ⟨x, hx⟩ := y.2; have hy : eAlg x = y := Subtype.ext hx
      rw [← hy, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖S x‖ := mul_le_mul_of_nonneg_left (hbd x) (inv_nonneg.mpr hc.le)
        _ = c⁻¹ * ‖eAlg x‖ := rfl
    exact h M hM_closed hM_inf ⟨S.range, hZ_closed, ContinuousLinearEquiv.equivOfInverse
      S.rangeRestrict invCLM eAlg.symm_apply_apply eAlg.apply_symm_apply, fun _ ↦ rfl⟩

/-- Between Banach spaces `X` and `Y`, `T : X →L[𝕜] Y` is strictly singular iff for every closed
infinite-dimensional subspace `M ≤ X`, `T.comp M.subtypeL` is never injective with closed range. -/
theorem isStrictlySingular_iff_not_isClosed_range_and_injective
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    T.IsStrictlySingular ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ¬ (IsClosed ((T.comp M.subtypeL).range : Set Y) ∧
          Function.Injective (T.comp M.subtypeL)) := by
  rw [isStrictlySingular_iff_no_closed_inf_isomorphism]
  refine forall₃_congr fun M hM_closed _ ↦ not_congr ⟨fun ⟨Z, hZ_closed, e, he⟩ ↦ ?_,
    fun ⟨hclosed, hinj⟩ ↦ ?_⟩
  · have hrange : (T.comp M.subtypeL).range = Z := by
      ext y; refine ⟨by rintro ⟨x, rfl⟩; change T x ∈ Z; rw [← he x]; exact (e x).2, fun hy ↦ ?_⟩
      exact ⟨e.symm ⟨y, hy⟩, by
        rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          ← he, e.apply_symm_apply]⟩
    refine ⟨hrange ▸ hZ_closed, fun x₁ x₂ hx ↦ e.injective (Subtype.ext ?_)⟩
    rw [he x₁, he x₂]; exact hx
  · have : CompleteSpace M := hM_closed.completeSpace_coe
    have hclosed' : IsClosed (Set.range (T.comp M.subtypeL)) := by
      simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hclosed
    exact ⟨(T.comp M.subtypeL).range, hclosed,
      (T.comp M.subtypeL).equivRange hinj hclosed', fun _ ↦ rfl⟩

end StrictlySingularIsomorphism

/-! ### 3. Two-Sided Conditional Stability & Canonical Extension `B : ℓ_a →L[ℝ] V` -/

lemma fact_one_le_ofReal {s : ℝ} (hs : 1 ≤ s) : Fact (1 ≤ ENNReal.ofReal s) :=
  ⟨ENNReal.one_le_ofReal.mpr hs⟩
lemma one_le_of_fact_one_le_ofReal (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] : 1 ≤ r :=
  ENNReal.one_le_ofReal.mp Fact.out

section TwoSidedStability
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two-sided conditional stability `0 < d₁ ≤ d₂` and `d₁ * ‖u‖_a ≤ ‖A u‖ ≤ d₂ * ‖u‖_a` on
`ℓ_r(ℕ, ℝ)` (`r ≤ a`). -/
def HasTwoSidedStability {r a : ℝ} (hra : r ≤ a) (d₁ d₂ : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) : Prop :=
  0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
    d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖ ≤ ‖A u‖ ∧
      ‖A u‖ ≤ d₂ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖
@[simp, grind =] theorem hasTwoSidedStability_iff {r a : ℝ} (hra : r ≤ a) (d₁ d₂ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal r)] (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) :
    HasTwoSidedStability hra d₁ d₂ A ↔ 0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖ ≤ ‖A u‖ ∧
        ‖A u‖ ≤ d₂ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖ := (Iff.rfl)
alias hasTwoSidedStability_def := hasTwoSidedStability_iff

section Accessors
variable {r a d₁ d₂ : ℝ} (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)]
  {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}

theorem HasTwoSidedStability.d1_pos (hA : HasTwoSidedStability hra d₁ d₂ A) : 0 < d₁ := hA.1
theorem HasTwoSidedStability.d1_le_d2 (hA : HasTwoSidedStability hra d₁ d₂ A) : d₁ ≤ d₂ := hA.2.1
theorem HasTwoSidedStability.d2_pos (hA : HasTwoSidedStability hra d₁ d₂ A) : 0 < d₂ :=
  (hA.d1_pos hra).trans_le (hA.d1_le_d2 hra)
theorem HasTwoSidedStability.lower_bound (hA : HasTwoSidedStability hra d₁ d₂ A)
    (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
    d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖ ≤ ‖A u‖ := (hA.2.2 u).1
theorem HasTwoSidedStability.upper_bound (hA : HasTwoSidedStability hra d₁ d₂ A)
    (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
    ‖A u‖ ≤ d₂ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) u‖ := (hA.2.2 u).2

/-- Any operator satisfying two-sided conditional stability is injective. -/
theorem HasTwoSidedStability.injective (hA : HasTwoSidedStability hra d₁ d₂ A) :
    Function.Injective A := by
  have : Fact (1 ≤ ENNReal.ofReal a) :=
    ⟨(Fact.out : 1 ≤ ENNReal.ofReal r).trans (ENNReal.ofReal_le_ofReal hra)⟩
  intro u v huv
  have hle : d₁ * ‖lp.inclusion (ENNReal.ofReal_le_ofReal hra) (u - v)‖ ≤ 0 := by
    simpa [map_sub, huv] using hA.lower_bound hra (u - v)
  have hinc0 : lp.inclusion (ENNReal.ofReal_le_ofReal hra) (u - v) = 0 :=
    norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (hA.d1_pos hra))
  exact sub_eq_zero.mp (lp.inclusion_injective (ENNReal.ofReal_le_ofReal hra)
    (hinc0.trans (map_zero _).symm))

end Accessors
end TwoSidedStability

section StabilityExtension
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private def stabilityExtensionSubspaceCLM {r a : ℝ} (hra : r ≤ a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A) :
    LinearMap.range (lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra)) →L[ℝ] V :=
  let e := lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra)
  let eqv := LinearEquiv.ofInjective e (lp.inclusionLM_injective (ENNReal.ofReal_le_ofReal hra))
  (A.toLinearMap.comp eqv.symm.toLinearMap).mkContinuous d₂ fun y ↦ by
    obtain ⟨u, hu⟩ := y.2; have hy : eqv u = y := Subtype.ext hu
    have hy_val : (y : ℓ^(ENNReal.ofReal a)(ℕ, ℝ)) =
        lp.inclusion (ENNReal.ofReal_le_ofReal hra) u := by rw [← hu, lp.inclusionLM_apply]
    rw [← hy, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe, hy, ← Submodule.norm_coe, hy_val]
    exact hA.upper_bound hra u

private lemma denseRange_subtypeL_inclusionLM {r a : ℝ} (hra : r ≤ a)
    [Fact (1 ≤ ENNReal.ofReal a)] :
    DenseRange (LinearMap.range
      (lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra))).subtypeL := by
  rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype]
  change Dense (LinearMap.range (lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra)) :
    Set ℓ^(ENNReal.ofReal a)(ℕ, ℝ))
  rw [LinearMap.coe_range, lp.coe_inclusionLM]
  exact lp.denseRange_inclusion ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hra)

section ExtensionAPI
variable {r a : ℝ} (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
  {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A)

/-- The unique continuous linear extension `B : ℓ_a(ℕ, ℝ) →L[ℝ] V` of `A` into Banach `V`. -/
def stabilityExtension : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V :=
  (stabilityExtensionSubspaceCLM hra hA).extend
    (LinearMap.range (lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra))).subtypeL

@[simp, grind =] theorem stabilityExtension_inclusion (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
    stabilityExtension hra hA (lp.inclusion (ENNReal.ofReal_le_ofReal hra) u) = A u := by
  let e := lp.inclusionLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra)
  let eqv := LinearEquiv.ofInjective e (lp.inclusionLM_injective (ENNReal.ofReal_le_ofReal hra))
  have h := ContinuousLinearMap.extend_eq (stabilityExtensionSubspaceCLM hra hA)
    (denseRange_subtypeL_inclusionLM hra) isUniformEmbedding_subtype_val.isUniformInducing (eqv u)
  have heqv : (LinearMap.range e).subtypeL (eqv u) =
      lp.inclusion (ENNReal.ofReal_le_ofReal hra) u := by
    simp only [Submodule.subtypeL_apply, eqv, LinearEquiv.ofInjective_apply, e,
      lp.inclusionLM_apply]
  rw [← heqv]
  simpa only [stabilityExtension, stabilityExtensionSubspaceCLM, e, eqv,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe] using h

theorem stabilityExtension_comp_inclusionCLM :
    (stabilityExtension hra hA).comp
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hra)) = A := by
  ext u
  rw [ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply, stabilityExtension_inclusion]

/-- Uniqueness of `stabilityExtension` among operators `B' : ℓ_a(ℕ, ℝ) →L[ℝ] V` extending `A`. -/
theorem stabilityExtension_unique {B' : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) →L[ℝ] V}
    (hB' : ∀ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ),
      B' (lp.inclusion (ENNReal.ofReal_le_ofReal hra) u) = A u) :
    B' = stabilityExtension hra hA := by
  ext w
  refine (lp.denseRange_inclusion ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hra)).induction_on
    w (isClosed_eq B'.continuous (stabilityExtension hra hA).continuous) fun u ↦ ?_
  rw [hB' u, stabilityExtension_inclusion]

theorem stabilityExtension_lower_bound (w : ℓ^(ENNReal.ofReal a)(ℕ, ℝ)) :
    d₁ * ‖w‖ ≤ ‖stabilityExtension hra hA w‖ := by
  refine (lp.denseRange_inclusion ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hra)).induction_on
    w (isClosed_le (continuous_const.mul continuous_norm)
      (continuous_norm.comp (stabilityExtension hra hA).continuous)) fun u ↦ ?_
  rw [stabilityExtension_inclusion]; exact hA.lower_bound hra u

theorem stabilityExtension_upper_bound (w : ℓ^(ENNReal.ofReal a)(ℕ, ℝ)) :
    ‖stabilityExtension hra hA w‖ ≤ d₂ * ‖w‖ := by
  refine (lp.denseRange_inclusion ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hra)).induction_on
    w (isClosed_le (continuous_norm.comp (stabilityExtension hra hA).continuous)
      (continuous_const.mul continuous_norm)) fun u ↦ ?_
  rw [stabilityExtension_inclusion]; exact hA.upper_bound hra u

theorem norm_stabilityExtension_le : ‖stabilityExtension hra hA‖ ≤ d₂ :=
  (stabilityExtension hra hA).opNorm_le_bound (hA.d2_pos hra).le
    (stabilityExtension_upper_bound hra hA)

theorem stabilityExtension_injective : Function.Injective (stabilityExtension hra hA) := by
  intro w₁ w₂ hw
  have hle : d₁ * ‖w₁ - w₂‖ ≤ 0 := by
    simpa [map_sub, hw] using stabilityExtension_lower_bound hra hA (w₁ - w₂)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (hA.d1_pos hra)))

theorem ker_stabilityExtension : (stabilityExtension hra hA).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (stabilityExtension_injective hra hA)

theorem antilipschitz_stabilityExtension :
    AntilipschitzWith (Real.toNNReal d₁⁻¹) (stabilityExtension hra hA) :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub,
      Real.coe_toNNReal _ (inv_nonneg.mpr (hA.d1_pos hra).le)]
    calc ‖x - y‖ = d₁⁻¹ * (d₁ * ‖x - y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hA.d1_pos hra).ne', one_mul]
      _ ≤ d₁⁻¹ * ‖stabilityExtension hra hA (x - y)‖ :=
          mul_le_mul_of_nonneg_left (stabilityExtension_lower_bound hra hA (x - y))
            (inv_nonneg.mpr (hA.d1_pos hra).le)

theorem isClosedEmbedding_stabilityExtension :
    Topology.IsClosedEmbedding (stabilityExtension hra hA) :=
  (antilipschitz_stabilityExtension hra hA).isClosedEmbedding
    (stabilityExtension hra hA).uniformContinuous

theorem isClosed_range_stabilityExtension :
    IsClosed ((stabilityExtension hra hA).range : Set V) := by
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact (isClosedEmbedding_stabilityExtension hra hA).isClosed_range

theorem isNashedWellPosed_stabilityExtension : IsNashedWellPosed (stabilityExtension hra hA) :=
  isClosed_range_stabilityExtension hra hA

/-- Continuous linear equivalence `ℓ_a(ℕ, ℝ) ≃L[ℝ] (stabilityExtension hra hA).range`. -/
def stabilityExtensionRangeEquiv :
    ℓ^(ENNReal.ofReal a)(ℕ, ℝ) ≃L[ℝ] (stabilityExtension hra hA).range :=
  have : CompleteSpace (stabilityExtension hra hA).range :=
    (isClosed_range_stabilityExtension hra hA).completeSpace_coe
  ContinuousLinearEquiv.ofBijective (stabilityExtension hra hA).rangeRestrict
    (by rw [ContinuousLinearMap.ker_codRestrict, ker_stabilityExtension])
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict _))
@[simp, grind =] theorem coe_stabilityExtensionRangeEquiv_apply (w : ℓ^(ENNReal.ofReal a)(ℕ, ℝ)) :
    (stabilityExtensionRangeEquiv hra hA w : V) = stabilityExtension hra hA w := (rfl)

/-- Norm bound `‖B⁻¹‖ ≤ d₁⁻¹` for the inverse of `stabilityExtension` on its range. -/
theorem norm_stabilityExtensionRangeEquiv_symm_le :
    ‖((stabilityExtensionRangeEquiv hra hA).symm :
      (stabilityExtension hra hA).range →L[ℝ] ℓ^(ENNReal.ofReal a)(ℕ, ℝ))‖ ≤ d₁⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (hA.d1_pos hra).le) fun y ↦ ?_
  let w := (stabilityExtensionRangeEquiv hra hA).symm y
  have hw : stabilityExtension hra hA w = (y : V) :=
    (ContinuousLinearEquiv.apply_symm_apply (stabilityExtensionRangeEquiv hra hA) y).symm ▸ rfl
  calc ‖w‖ = d₁⁻¹ * (d₁ * ‖w‖) := by rw [← mul_assoc, inv_mul_cancel₀ (hA.d1_pos hra).ne', one_mul]
    _ ≤ d₁⁻¹ * ‖stabilityExtension hra hA w‖ :=
        mul_le_mul_of_nonneg_left (stabilityExtension_lower_bound hra hA w)
          (inv_nonneg.mpr (hA.d1_pos hra).le)
    _ = d₁⁻¹ * ‖y‖ := by rw [hw]; rfl

end ExtensionAPI

@[simp] theorem stabilityExtension_self {r : ℝ} (hrr : r ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hrr d₁ d₂ A) : stabilityExtension hrr hA = A :=
  (stabilityExtension_unique hrr hA fun u ↦ by simp).symm

section ScaleOperator
variable {r a s : ℝ} (hra : r ≤ a) (hsa : s ≤ a)
  [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)] [Fact (1 ≤ ENNReal.ofReal s)]
  {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A)

/-- Uniquely determined restriction/extension of `A` along `ℓ_s(ℕ, ℝ)` (`1 ≤ s ≤ a`). -/
def scaleOperator : ℓ^(ENNReal.ofReal s)(ℕ, ℝ) →L[ℝ] V :=
  (stabilityExtension hra hA).comp
    (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hsa))
theorem scaleOperator_def :
    scaleOperator hra hsa hA = (stabilityExtension hra hA).comp
      (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hsa)) := (rfl)
@[simp, grind =] theorem scaleOperator_apply (u : ℓ^(ENNReal.ofReal s)(ℕ, ℝ)) :
    scaleOperator hra hsa hA u =
      stabilityExtension hra hA (lp.inclusion (ENNReal.ofReal_le_ofReal hsa) u) := by
  rw [scaleOperator_def, ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply]

theorem scaleOperator_eq_comp_of_le (hsr : s ≤ r) :
    scaleOperator hra hsa hA =
      A.comp (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hsr)) := by
  ext u
  rw [scaleOperator_apply, ContinuousLinearMap.comp_apply, lp.scaleInclusionCLM_apply,
    ← stabilityExtension_inclusion hra hA (lp.inclusion (ENNReal.ofReal_le_ofReal hsr) u),
    lp.inclusion_inclusion]

theorem norm_scaleOperator_le : ‖scaleOperator hra hsa hA‖ ≤ d₂ :=
  ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_stabilityExtension_le hra hA) (lp.norm_scaleInclusionCLM_le_one _)
      (norm_nonneg _) (hA.d2_pos hra).le)).trans_eq (mul_one d₂)

end ScaleOperator

@[simp] theorem scaleOperator_self {r a : ℝ} (hra : r ≤ a) (hra' : r ≤ a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra d₁ d₂ A) : scaleOperator hra hra' hA = A := by
  rw [scaleOperator_eq_comp_of_le hra hra' hA le_rfl, lp.scaleInclusionCLM_refl,
    ContinuousLinearMap.comp_id]

@[simp] theorem scaleOperator_top {r a : ℝ} (hra : r ≤ a) (haa : a ≤ a)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {d₁ d₂ : ℝ} {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra d₁ d₂ A) :
    scaleOperator hra haa hA = stabilityExtension hra hA := by
  rw [scaleOperator_def, lp.scaleInclusionCLM_refl, ContinuousLinearMap.comp_id]

end StabilityExtension

/-! ### 4. Oversmoothing Tikhonov Functional `T_α^δ` and Minimizers -/

section TikhonovFunctional
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section RealFunctional
variable {p r : ℝ} (hpr : p ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
  (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) (vδ : V) (σ : ℝ)

/-- The real-valued Tikhonov functional `T_α^δ(u) = ‖A u - v^δ‖^σ + α ℛ_p(u)` on `ℓ_p(ℕ, ℝ)`. -/
def tikhonovFunctional (α : ℝ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) : ℝ :=
  ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u) - vδ‖ ^ σ + α * lp.powerGauge u
theorem tikhonovFunctional_def (α : ℝ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    tikhonovFunctional hpr A vδ σ α u =
      ‖A (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u) - vδ‖ ^ σ + α * lp.powerGauge u := (rfl)
@[simp, grind =] theorem tikhonovFunctional_zero (α : ℝ) :
    tikhonovFunctional hpr A vδ σ α 0 = ‖vδ‖ ^ σ := by simp [tikhonovFunctional]
theorem tikhonovFunctional_nonneg {α : ℝ} (hα : 0 ≤ α) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    0 ≤ tikhonovFunctional hpr A vδ σ α u :=
  add_nonneg (Real.rpow_nonneg (norm_nonneg _) σ) (mul_nonneg hα (lp.powerGauge_nonneg u))
theorem bddBelow_range_tikhonovFunctional {α : ℝ} (hα : 0 ≤ α) :
    BddBelow (Set.range (tikhonovFunctional hpr A vδ σ α)) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact tikhonovFunctional_nonneg hpr A vδ σ hα u⟩

end RealFunctional

/-- Extended `[0, ∞]`-valued Tikhonov functional `T_α^δ` on `ℓ_r(ℕ, ℝ)` (`⊤` outside `ℓ_p`). -/
def tikhonovExtended (p : ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) (vδ : V) (σ α : ℝ)
    (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) : ℝ≥0∞ := by
  classical
  exact if h : Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p) then
    ENNReal.ofReal (‖A u - vδ‖ ^ σ + α * lp.powerGauge (⟨u, h⟩ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)))
  else ⊤

section ExtendedAPI
variable (p : ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
  (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) (vδ : V) (σ α : ℝ)

theorem tikhonovExtended_of_memℓp {u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)}
    (hu : Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p)) :
    tikhonovExtended p A vδ σ α u = ENNReal.ofReal
      (‖A u - vδ‖ ^ σ + α * lp.powerGauge (⟨u, hu⟩ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ))) := by
  simp [tikhonovExtended, hu]
theorem tikhonovExtended_eq_top_of_not_memℓp {u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)}
    (hu : ¬ Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p)) : tikhonovExtended p A vδ σ α u = ⊤ := by
  simp [tikhonovExtended, hu]
@[simp, grind =] theorem tikhonovExtended_lt_top_iff (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
    tikhonovExtended p A vδ σ α u < ⊤ ↔ Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p) := by
  by_cases hu : Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p)
  · simp [tikhonovExtended_of_memℓp p A vδ σ α hu, hu]
  · simp [tikhonovExtended_eq_top_of_not_memℓp p A vδ σ α hu, hu]
theorem tikhonovExtended_ne_top_iff (u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
    tikhonovExtended p A vδ σ α u ≠ ⊤ ↔ Memℓp (u : ℕ → ℝ) (ENNReal.ofReal p) := by
  rw [← lt_top_iff_ne_top, tikhonovExtended_lt_top_iff]

end ExtendedAPI

section Minimizers
variable {p r : ℝ} (hpr : p ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
  (A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V) (vδ : V) (σ : ℝ)

@[simp, grind =] theorem tikhonovExtended_inclusion (α : ℝ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    tikhonovExtended p A vδ σ α (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u) =
      ENNReal.ofReal (tikhonovFunctional hpr A vδ σ α u) := by
  have hu : Memℓp ((lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ)) :
      ℕ → ℝ) (ENNReal.ofReal p) := by rw [lp.coeFn_inclusion]; exact u.2
  have heq : (⟨lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u, hu⟩ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) =
      u := by ext i; exact lp.inclusion_apply _ u i
  rw [tikhonovExtended_of_memℓp p A vδ σ α hu, heq, tikhonovFunctional_def]

/-- For `0 ≤ α` and `p ≤ r`, the infimum of `tikhonovExtended` over `ℓ_r` matches that on `ℓ_p`. -/
theorem iInf_tikhonovExtended_eq {α : ℝ} (hα : 0 ≤ α) :
    (⨅ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ), tikhonovExtended p A vδ σ α u) =
      ENNReal.ofReal (⨅ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), tikhonovFunctional hpr A vδ σ α u) := by
  let f := tikhonovFunctional hpr A vδ σ α
  have hbdd : BddBelow (Set.range f) := bddBelow_range_tikhonovFunctional hpr A vδ σ hα
  have hm_nonneg : 0 ≤ ⨅ u, f u :=
    Real.iInf_nonneg fun u ↦ tikhonovFunctional_nonneg hpr A vδ σ hα u
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (le_iInf fun w ↦ ?_)
  · obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ u, f u) (NNReal.coe_pos.mpr hε))
    calc (⨅ w : ℓ^(ENNReal.ofReal r)(ℕ, ℝ), tikhonovExtended p A vδ σ α w)
        ≤ tikhonovExtended p A vδ σ α (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u) := iInf_le _ _
      _ = ENNReal.ofReal (f u) := tikhonovExtended_inclusion hpr A vδ σ α u
      _ ≤ ENNReal.ofReal ((⨅ u, f u) + ε) := ENNReal.ofReal_le_ofReal hu.le
      _ = ENNReal.ofReal (⨅ u, f u) + ε := by
          rw [ENNReal.ofReal_add hm_nonneg (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  · by_cases hw : Memℓp (w : ℕ → ℝ) (ENNReal.ofReal p)
    · let u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) := ⟨w, hw⟩
      have hwu : lp.inclusion (ENNReal.ofReal_le_ofReal hpr) u = w := by ext i; simp [u]
      rw [← hwu, tikhonovExtended_inclusion hpr]
      exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd u)
    · rw [tikhonovExtended_eq_top_of_not_memℓp p A vδ σ α hw]; exact le_top

/-- Predicate asserting that `uMin ∈ ℓ_p(ℕ, ℝ)` minimizes `tikhonovFunctional hpr A vδ σ α`. -/
def IsTikhonovMinimizer (α : ℝ) (uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) : Prop :=
  ∀ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ),
    tikhonovFunctional hpr A vδ σ α uMin ≤ tikhonovFunctional hpr A vδ σ α u
@[simp, grind =] theorem isTikhonovMinimizer_iff (α : ℝ) (uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    IsTikhonovMinimizer hpr A vδ σ α uMin ↔ ∀ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ),
      tikhonovFunctional hpr A vδ σ α uMin ≤ tikhonovFunctional hpr A vδ σ α u := (Iff.rfl)
alias isTikhonovMinimizer_def := isTikhonovMinimizer_iff

theorem isTikhonovMinimizer_iff_eq_iInf {α : ℝ} (hα : 0 ≤ α) (uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    IsTikhonovMinimizer hpr A vδ σ α uMin ↔
      tikhonovFunctional hpr A vδ σ α uMin =
        ⨅ u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ), tikhonovFunctional hpr A vδ σ α u := by
  have hbdd := bddBelow_range_tikhonovFunctional hpr A vδ σ hα
  refine ⟨fun h ↦ le_antisymm (le_ciInf h) (ciInf_le hbdd uMin), fun heq u ↦ ?_⟩
  rw [heq]; exact ciInf_le hbdd u

theorem isTikhonovMinimizer_iff_tikhonovExtended_eq_iInf {α : ℝ} (hα : 0 ≤ α)
    (uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    IsTikhonovMinimizer hpr A vδ σ α uMin ↔
      tikhonovExtended p A vδ σ α (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) =
        ⨅ u : ℓ^(ENNReal.ofReal r)(ℕ, ℝ), tikhonovExtended p A vδ σ α u := by
  rw [isTikhonovMinimizer_iff_eq_iInf hpr A vδ σ hα, tikhonovExtended_inclusion,
    iInf_tikhonovExtended_eq hpr A vδ σ hα]
  exact (ENNReal.ofReal_eq_ofReal_iff (tikhonovFunctional_nonneg hpr A vδ σ hα uMin)
    (Real.iInf_nonneg fun u ↦ tikhonovFunctional_nonneg hpr A vδ σ hα u)).symm

end Minimizers

theorem IsTikhonovMinimizer.le {p r : ℝ} (hpr : p ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} {vδ : V} {σ α : ℝ}
    {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)} (hMin : IsTikhonovMinimizer hpr A vδ σ α uMin)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    tikhonovFunctional hpr A vδ σ α uMin ≤ tikhonovFunctional hpr A vδ σ α u := hMin u

end TikhonovFunctional

/-! ### 5. Convergence Rates, A Priori Choice, Auxiliaries, and Post-Processing -/

section RegularizationRates

/-- Convergence rate exponent `γ₁ = (a / r) * ((r - q) / (a - q))` for `‖u_{α_δ}^δ - u^†‖_r`. -/
def convRateGamma1 (q r a : ℝ) : ℝ := (a / r) * ((r - q) / (a - q))
theorem convRateGamma1_def (q r a : ℝ) :
    convRateGamma1 q r a = (a / r) * ((r - q) / (a - q)) := (rfl)

/-- Conditional stability rate exponent `γ₂ = (q - p) * a / (a - q)` for `ℛ_p(u_{α_δ}^δ)`. -/
def stabRateGamma2 (p q a : ℝ) : ℝ := (q - p) * a / (a - q)
theorem stabRateGamma2_def (p q a : ℝ) : stabRateGamma2 p q a = (q - p) * a / (a - q) := (rfl)

/-- A priori regularization parameter choice `α_δ = δ^{σ + (q - p) * a / (a - q)}`. -/
def aprioriAlpha (p q a σ δ : ℝ) : ℝ := δ ^ (σ + (q - p) * a / (a - q))
theorem aprioriAlpha_def (p q a σ δ : ℝ) :
    aprioriAlpha p q a σ δ = δ ^ (σ + (q - p) * a / (a - q)) := (rfl)
theorem aprioriAlpha_eq_rpow_add_stabRateGamma2 (p q a σ δ : ℝ) :
    aprioriAlpha p q a σ δ = δ ^ (σ + stabRateGamma2 p q a) := (rfl)

/-- Auxiliary exponent denominator `N = (a - q) * σ + (q - p) * a`. -/
def auxDenomN (p q a σ : ℝ) : ℝ := (a - q) * σ + (q - p) * a
theorem auxDenomN_def (p q a σ : ℝ) : auxDenomN p q a σ = (a - q) * σ + (q - p) * a := (rfl)

/-- Auxiliary hard-thresholding level `β(α) = α^{a / N}`. -/
def auxThresholdBeta (p q a σ α : ℝ) : ℝ := α ^ (a / auxDenomN p q a σ)
theorem auxThresholdBeta_def (p q a σ α : ℝ) :
    auxThresholdBeta p q a σ α = α ^ (a / auxDenomN p q a σ) := (rfl)

/-- Auxiliary Tikhonov upper-bound exponent `κ = (a - q) * σ / N`. -/
def auxExponentKappa (p q a σ : ℝ) : ℝ := (a - q) * σ / auxDenomN p q a σ
theorem auxExponentKappa_def (p q a σ : ℝ) :
    auxExponentKappa p q a σ = (a - q) * σ / auxDenomN p q a σ := (rfl)

/-- Post-processing hard-thresholding level `β_δ = δ^{a / (a - q)}`. -/
def postProcBeta (q a δ : ℝ) : ℝ := δ ^ (a / (a - q))
theorem postProcBeta_def (q a δ : ℝ) : postProcBeta q a δ = δ ^ (a / (a - q)) := (rfl)

theorem convRateGamma1_nonneg {q r a : ℝ} (hr : 0 < r) (hqr : q ≤ r) (hra : r ≤ a) (hqa : q < a) :
    0 ≤ convRateGamma1 q r a := by
  rw [convRateGamma1_def]
  exact mul_nonneg (div_nonneg (hr.trans_le hra).le hr.le)
    (div_nonneg (sub_nonneg.mpr hqr) (sub_pos.mpr hqa).le)
theorem convRateGamma1_le_one {q r a : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hra : r ≤ a) (hqa : q < a) :
    convRateGamma1 q r a ≤ 1 := by
  rw [convRateGamma1_def, div_mul_div_comm, div_le_one (mul_pos hr (sub_pos.mpr hqa))]; nlinarith
@[simp] theorem convRateGamma1_zero_left {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    convRateGamma1 0 r a = 1 := by rw [convRateGamma1_def]; field_simp [hr.ne', ha.ne']; ring
@[simp] theorem convRateGamma1_self_right {q a : ℝ} (ha : 0 < a) (hqa : q < a) :
    convRateGamma1 q a a = 1 := by
  rw [convRateGamma1_def]; field_simp [ha.ne', (sub_pos.mpr hqa).ne']

theorem stabRateGamma2_nonneg {p q a : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a) :
    0 ≤ stabRateGamma2 p q a := by
  rw [stabRateGamma2_def]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) ((hp0.trans hpq).trans_lt hqa).le)
    (sub_pos.mpr hqa).le
@[simp] theorem stabRateGamma2_self (p a : ℝ) : stabRateGamma2 p p a = 0 := by simp [stabRateGamma2]

theorem auxDenomN_pos {p q a σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a) (hσ : 0 < σ) :
    0 < auxDenomN p q a σ := by
  rw [auxDenomN_def]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hqa) hσ)
    (mul_nonneg (sub_nonneg.mpr hpq) ((hp0.trans hpq).trans_lt hqa).le)
theorem auxThresholdBeta_pos (p q a σ : ℝ) {α : ℝ} (hα : 0 < α) : 0 < auxThresholdBeta p q a σ α :=
  Real.rpow_pos_of_pos hα _
theorem auxThresholdBeta_rpow (p q a σ : ℝ) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    auxThresholdBeta p q a σ α ^ t = α ^ (a * t / auxDenomN p q a σ) := by
  rw [auxThresholdBeta_def, ← Real.rpow_mul hα, div_mul_eq_mul_div]

theorem auxExponentKappa_pos {p q a σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a)
    (hσ : 0 < σ) : 0 < auxExponentKappa p q a σ :=
  div_pos (mul_pos (sub_pos.mpr hqa) hσ) (auxDenomN_pos hp0 hpq hqa hσ)
theorem auxExponentKappa_le_one {p q a σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a)
    (hσ : 0 < σ) : auxExponentKappa p q a σ ≤ 1 := by
  rw [auxExponentKappa_def, div_le_one (auxDenomN_pos hp0 hpq hqa hσ), auxDenomN_def]
  linarith [mul_nonneg (sub_nonneg.mpr hpq) ((hp0.trans hpq).trans_lt hqa).le]
theorem auxExponentKappa_sub_one {p q a σ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqa : q < a)
    (hσ : 0 < σ) : auxExponentKappa p q a σ - 1 = -(q - p) * a / auxDenomN p q a σ := by
  rw [auxExponentKappa_def]; field_simp [(auxDenomN_pos hp0 hpq hqa hσ).ne']
  rw [auxDenomN_def]; ring

theorem aprioriAlpha_pos (p q a σ : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < aprioriAlpha p q a σ δ :=
  Real.rpow_pos_of_pos hδ _
theorem aprioriAlpha_eq_rpow_auxDenomN (p : ℝ) {q a : ℝ} (hqa : q < a) (σ δ : ℝ) :
    aprioriAlpha p q a σ δ = δ ^ (auxDenomN p q a σ / (a - q)) := by
  rw [aprioriAlpha_def, auxDenomN_def]; congr 1; field_simp [(sub_pos.mpr hqa).ne']

theorem aprioriAlpha_rpow_auxExponentKappa_sub_one {p q a σ δ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqa : q < a) (hσ : 0 < σ) (hδ : 0 < δ) :
    aprioriAlpha p q a σ δ ^ (auxExponentKappa p q a σ - 1) = δ ^ (-stabRateGamma2 p q a) := by
  rw [aprioriAlpha_eq_rpow_auxDenomN p hqa σ δ, auxExponentKappa_sub_one hp0 hpq hqa hσ,
    ← Real.rpow_mul hδ.le, stabRateGamma2_def]
  congr 1; field_simp [(auxDenomN_pos hp0 hpq hqa hσ).ne', (sub_pos.mpr hqa).ne']

theorem rpow_sigma_div_aprioriAlpha (p q a σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    δ ^ σ / aprioriAlpha p q a σ δ = δ ^ (-stabRateGamma2 p q a) := by
  rw [aprioriAlpha_eq_rpow_add_stabRateGamma2, ← Real.rpow_sub hδ]; congr 1; ring

theorem aprioriAlpha_rpow_sub_div_auxDenomN {p q a σ δ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqa : q < a) (hσ : 0 < σ) (hδ : 0 < δ) :
    aprioriAlpha p q a σ δ ^ ((a - q) / auxDenomN p q a σ) = δ := by
  rw [aprioriAlpha_eq_rpow_auxDenomN p hqa σ δ, ← Real.rpow_mul hδ.le]
  have hexp : auxDenomN p q a σ / (a - q) * ((a - q) / auxDenomN p q a σ) = 1 := by
    field_simp [(auxDenomN_pos hp0 hpq hqa hσ).ne', (sub_pos.mpr hqa).ne']
  rw [hexp, Real.rpow_one]

theorem aprioriAlpha_rpow_mul_div_auxDenomN {p q r a σ δ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hqa : q < a) (hr : 0 < r) (hσ : 0 < σ) (hδ : 0 < δ) :
    aprioriAlpha p q a σ δ ^ ((r - q) * a / auxDenomN p q a σ) =
      δ ^ (convRateGamma1 q r a * r) := by
  rw [aprioriAlpha_eq_rpow_auxDenomN p hqa σ δ, ← Real.rpow_mul hδ.le, convRateGamma1_def]
  congr 1; field_simp [(auxDenomN_pos hp0 hpq hqa hσ).ne', (sub_pos.mpr hqa).ne', hr.ne']

theorem interpolation_exponent_eq {p q r a : ℝ} (hpq : p ≤ q) (hqa : q < a) (hr : 0 < r) :
    -stabRateGamma2 p q a * ((a - r) / (a - p)) + a * (1 - (a - r) / (a - p)) =
      convRateGamma1 q r a * r := by
  rw [stabRateGamma2_def, convRateGamma1_def]
  field_simp [(sub_pos.mpr hqa).ne', (sub_pos.mpr (hpq.trans_lt hqa)).ne', hr.ne']; ring

theorem postProcBeta_pos (q a : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < postProcBeta q a δ :=
  Real.rpow_pos_of_pos hδ _

theorem postProcBeta_rpow_mul_rpow_neg_stabRateGamma2 {p q r a δ : ℝ} (hqa : q < a) (hr : 0 < r)
    (hδ : 0 < δ) :
    postProcBeta q a δ ^ (r - p) * δ ^ (-stabRateGamma2 p q a) =
      δ ^ (convRateGamma1 q r a * r) := by
  rw [postProcBeta_def, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, stabRateGamma2_def,
    convRateGamma1_def]
  congr 1; field_simp [(sub_pos.mpr hqa).ne', hr.ne']; ring

/-- Bundled hard-thresholded auxiliary element `û_α = H_{β(α)}(u^†) ∈ ℓ_p(ℕ, ℝ)`. -/
def auxElement (p : ℝ) {q : ℝ} (a σ : ℝ) {α : ℝ} (hα : 0 < α)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) : ℓ^(ENNReal.ofReal p)(ℕ, ℝ) :=
  lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top (auxThresholdBeta_pos p q a σ hα) uDag
theorem auxElement_def (p : ℝ) {q : ℝ} (a σ : ℝ) {α : ℝ} (hα : 0 < α)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    auxElement p a σ hα uDag = lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top
      (auxThresholdBeta_pos p q a σ hα) uDag := (rfl)
@[simp, grind =] theorem auxElement_apply (p : ℝ) {q : ℝ} (a σ : ℝ) {α : ℝ} (hα : 0 < α)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) (i : ℕ) :
    auxElement p a σ hα uDag i = hardThreshold (auxThresholdBeta p q a σ α) uDag i := by
  rw [auxElement_def, lp.hardThresholdLp_apply]

/-- Bundled sparse post-processed element `v_{β_δ}^δ = H_{β_δ}(u) ∈ ℓ_0(ℕ, ℝ)`. -/
def postProcElement {p : ℝ} (q a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) : ℓ⁰(ℕ, ℝ) :=
  lp.hardThresholdLp0 ENNReal.ofReal_ne_top (postProcBeta_pos q a hδ) u
theorem postProcElement_def {p : ℝ} (q a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    postProcElement q a hδ u =
      lp.hardThresholdLp0 ENNReal.ofReal_ne_top (postProcBeta_pos q a hδ) u := (rfl)
@[simp, grind =] theorem postProcElement_apply {p : ℝ} (q a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) (i : ℕ) :
    postProcElement q a hδ u i = hardThreshold (postProcBeta q a δ) u i := by
  rw [postProcElement_def, lp.hardThresholdLp0_apply]

end RegularizationRates

end Papers.arxiv_2510_16821
