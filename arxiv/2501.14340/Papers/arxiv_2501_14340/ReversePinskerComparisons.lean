module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_14340.PinskerBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Comparisons to Hirche–Tomamichel and Audenaert–Eisert Reverse Pinsker Bounds

This module formalizes Sections III.C and III.D of Dimitri Lanier, Julien Béguinot, and Olivier
Rioul (`arXiv:2501.14340v1`):

1. **Comparison to Hirche–Tomamichel's bound (Section III.C)**:
   - Max-relative entropy identities `exp_maxRelativeEntropy_eq_maxEigenvalue` and
     `exp_neg_maxRelativeEntropy_eq_minEigenvalue`.
   - Integral factor `hircheTomamichelZeta`, change-of-variables identity
     `hircheTomamichel_second_integral_eq`, integration-by-parts identities
     `hircheTomamichel_ibp_left` and `hircheTomamichel_ibp_right`, and exact coincidence
     `hircheTomamichelZeta_eq_binette` with the reverse Pinsker factor.
2. **Comparison to Audenaert–Eisert's bound for $f(x) = x \log x$ (Section III.D)**:
   - Specializations `maxFDivergence_mul_log_reverse_pinsker`, `thm_QrevPinskerbound_mul_log`, and
     `relativeEntropy_le_binette_of_commute`.
   - Audenaert–Eisert bound `audenaertEisertBound`, universal dominance theorem
     `binette_mul_log_le_audenaertEisert` showing that Binette's expression (Eq. (50)) is always
     at most Audenaert–Eisert's bound (Eq. (56)) for all density matrices `ρ, σ` with `σ > 0`,
     and an explicit commuting qutrit witness `binette_mul_log_lt_audenaertEisert_witness` where
     the inequality is strict.

## Main declarations

- `Papers.arxiv_2501_14340.exp_maxRelativeEntropy_eq_maxEigenvalue`,
  `Papers.arxiv_2501_14340.exp_neg_maxRelativeEntropy_eq_minEigenvalue`,
  `Papers.arxiv_2501_14340.hircheTomamichelZeta`,
  `Papers.arxiv_2501_14340.hircheTomamichelZeta_def`,
  `Papers.arxiv_2501_14340.hircheTomamichel_second_integral_eq`,
  `Papers.arxiv_2501_14340.hircheTomamichel_ibp_left`,
  `Papers.arxiv_2501_14340.hircheTomamichel_ibp_right`,
  `Papers.arxiv_2501_14340.hircheTomamichelZeta_eq_binette`,
  `Papers.arxiv_2501_14340.hircheTomamichelZeta_eq_binette_of_posDef`.
- `Papers.arxiv_2501_14340.maxFDivergence_mul_log_reverse_pinsker`,
  `Papers.arxiv_2501_14340.thm_QrevPinskerbound_mul_log`,
  `Papers.arxiv_2501_14340.relativeEntropy_eq_maxFDivergence_mul_log_of_commute`,
  `Papers.arxiv_2501_14340.relativeEntropy_le_binette_of_commute`,
  `Papers.arxiv_2501_14340.audenaertEisertBound`,
  `Papers.arxiv_2501_14340.audenaertEisertBound_def`,
  `Papers.arxiv_2501_14340.audenaertEisertBound_eq_of_minEigenvalue_zero`,
  `Papers.arxiv_2501_14340.binette_mul_log_le_audenaertEisert`,
  `Papers.arxiv_2501_14340.binette_mul_log_lt_audenaertEisert_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2501.14340v1`):
- Section III.C (Eq. (52) `\label{eq:identificationDmax}`, unnumbered `\notag` display on lines
  696–701, Eq. (54) `\label{eq:chgvar}`, Eq. (55) `\label{eq:ipp}`, lines 674–720):
  `exp_maxRelativeEntropy_eq_maxEigenvalue`, `exp_neg_maxRelativeEntropy_eq_minEigenvalue`,
  `hircheTomamichelZeta`, `hircheTomamichel_second_integral_eq`, `hircheTomamichel_ibp_left`,
  `hircheTomamichel_ibp_right`, `hircheTomamichelZeta_eq_binette`.
- Section III.D (Eq. (56) `\label{eq:AEbound}`, lines 732–752): `thm_QrevPinskerbound_mul_log`,
  `audenaertEisertBound`, `binette_mul_log_le_audenaertEisert`,
  `binette_mul_log_lt_audenaertEisert_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_14340

open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder

/-! ### Section III.C: Comparison to Hirche–Tomamichel's Bound -/

section HircheTomamichel

/-- Max-relative entropy identity `exp(D_max(ρ ‖ σ)) = λ_max(σ^{-1/2} ρ σ^{-1/2}) = M`. -/
theorem exp_maxRelativeEntropy_eq_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) :
    Real.exp (maxRelativeEntropy ρ σ hρ.posSemidef) =
      (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue := by
  have hM_pos : 0 < (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue := by
    by_cases heq : ρ = σ
    · subst heq
      have hrel1 : relOp ρ ρ = 1 := (relOp_eq_one_iff hσ_pos).mpr rfl
      rw [maxEigenvalue_congr hrel1 _ Matrix.isHermitian_one,
        Matrix.IsHermitian.maxEigenvalue_one]
      exact zero_lt_one
    · exact zero_lt_one.trans (relOp_minEigenvalue_lt_one_lt_maxEigenvalue hρ hσ hσ_pos heq).2.2
  rw [maxRelativeEntropy_def, Real.exp_log hM_pos]

private lemma inv_relOp_eq_sqrt_inv_sigma {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (hσ_pos : σ.PosDef) :
    (relOp ρ σ)⁻¹ = (CFC.sqrt σ) * ρ⁻¹ * (CFC.sqrt σ) := by
  refine Matrix.inv_eq_right_inv ?_
  calc relOp ρ σ * (CFC.sqrt σ * ρ⁻¹ * CFC.sqrt σ)
      = ((CFC.sqrt σ)⁻¹ * ρ * ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ)) * ρ⁻¹ * CFC.sqrt σ := by
        rw [relOp_def]; simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt σ)⁻¹ * (ρ * ρ⁻¹)) * CFC.sqrt σ := by
        rw [cfc_sqrt_inv_mul hσ_pos, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt σ)⁻¹ * CFC.sqrt σ := by
        rw [Matrix.mul_nonsing_inv ρ ((Matrix.isUnit_iff_isUnit_det ρ).mp hρ_pos.isUnit),
          Matrix.mul_one]
    _ = 1 := cfc_sqrt_inv_mul hσ_pos

/-- Reverse max-relative entropy identity
`exp(-D_max(σ ‖ ρ)) = λ_min(σ^{-1/2} ρ σ^{-1/2}) = m` whenever both `ρ` and `σ` are positive
definite. -/
theorem exp_neg_maxRelativeEntropy_eq_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ρ σ : Matrix n n ℂ} (hρ_pos : ρ.PosDef) (hσ_pos : σ.PosDef) :
    Real.exp (-maxRelativeEntropy σ ρ hσ_pos.posSemidef) =
      (relOp_posSemidef hρ_pos.posSemidef σ).isHermitian.minEigenvalue := by
  have hh_inv_sqrt : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian
  have hinv_u : IsUnit ((CFC.sqrt σ)⁻¹) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_nonsing_inv_det _
        ((Matrix.isUnit_iff_isUnit_det _).mp hσ_pos.isStrictlyPositive.isUnit_cfcSqrt))
  have hrel_pd : (relOp ρ σ).PosDef := by
    have heq : relOp ρ σ = ((CFC.sqrt σ)⁻¹)ᴴ * ρ * (CFC.sqrt σ)⁻¹ := by
      rw [relOp_def, hh_inv_sqrt.eq]
    rw [heq]
    exact hρ_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hinv_u)
  have hm_pos : 0 < hrel_pd.isHermitian.minEigenvalue := hrel_pd.minEigenvalue_pos
  have hnorm_eq :
      (Matrix.isHermitian_sqrt_mul_mul_sqrt σ hρ_pos.inv.isHermitian).maxEigenvalue =
        hrel_pd.inv.isHermitian.maxEigenvalue :=
    maxEigenvalue_congr (inv_relOp_eq_sqrt_inv_sigma hρ_pos hσ_pos).symm _ _
  rw [maxRelativeEntropy_eq_log_maxEigenvalue_sqrt_inv_sqrt hσ_pos.posSemidef hρ_pos,
    hnorm_eq, hrel_pd.maxEigenvalue_inv, Real.exp_neg, Real.exp_log (inv_pos.mpr hm_pos), inv_inv]

/-- Hirche–Tomamichel integral factor `ζ₁` parameterized by `f''`, `m`, and `M`. -/
noncomputable def hircheTomamichelZeta (f'' : ℝ → ℝ) (m M : ℝ) : ℝ :=
  (∫ γ in (1 : ℝ)..M, ((M - γ) / (M - 1)) * f'' γ) +
    ∫ γ in (1 : ℝ)..(1 / m), (((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹)

/-- Definitional unfolding of `hircheTomamichelZeta`. -/
theorem hircheTomamichelZeta_def (f'' : ℝ → ℝ) (m M : ℝ) :
    hircheTomamichelZeta f'' m M =
      (∫ γ in (1 : ℝ)..M, ((M - γ) / (M - 1)) * f'' γ) +
        ∫ γ in (1 : ℝ)..(1 / m), (((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹) := rfl

private lemma intervalIntegrable_continuousOn_of_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) : IntervalIntegrable g MeasureTheory.volume a b :=
  hg.intervalIntegrable_of_Icc hab

/-- Change of variables `γ ↦ γ⁻¹` in the second integral of `hircheTomamichelZeta`,
transforming `∫_{1}^{1/m}` into `∫_{m}^{1} ((γ - m)/(1 - m)) f''(γ) dγ`. -/
theorem hircheTomamichel_second_integral_eq {f f' f'' : ℝ → ℝ} {m : ℝ} (hm_pos : 0 < m)
    (hm1 : m < 1) (hf' : ∀ x ∈ Set.Icc m 1, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc m 1, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc m 1)) :
    (∫ γ in (1 : ℝ)..(1 / m), (((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹)) =
      ∫ γ in m..1, ((γ - m) / (1 - m)) * f'' γ := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  have h1m_ne : (1 - m : ℝ) ≠ 0 := h1m_pos.ne'
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have h1m_inv_gt : 1 < 1 / m := one_lt_one_div hm_pos hm1
  have hinv_Icc : ∀ γ ∈ Set.Icc (1 : ℝ) (1 / m), γ⁻¹ ∈ Set.Icc m 1 := by
    intro γ hγ
    have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ.1
    refine ⟨?_, inv_le_one_of_one_le₀ hγ.1⟩
    rw [le_inv_comm₀ hm_pos hγ_pos]
    simpa [one_div] using hγ.2
  have hint_lhs : IntervalIntegrable
      (fun γ ↦ ((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹)
      MeasureTheory.volume 1 (1 / m) := by
    refine intervalIntegrable_continuousOn_of_le h1m_inv_gt.le ?_
    refine (((continuousOn_const.sub continuousOn_id).div_const _).mul ?_).mul ?_
    · exact continuousOn_id.zpow₀ (-3) fun γ hγ ↦ Or.inl (lt_of_lt_of_le zero_lt_one hγ.1).ne'
    · exact hf''_cont.comp
        (continuousOn_inv₀.mono fun γ hγ ↦ (lt_of_lt_of_le zero_lt_one hγ.1).ne') hinv_Icc
  have hint_rhs : IntervalIntegrable (fun γ ↦ ((γ - m) / (1 - m)) * f'' γ)
      MeasureTheory.volume m 1 :=
    intervalIntegrable_continuousOn_of_le hm1.le
      (((continuousOn_id.sub continuousOn_const).div_const _).mul hf''_cont)
  let F₂ : ℝ → ℝ := fun γ ↦ (f γ⁻¹ - (γ⁻¹ - m) * f' γ⁻¹) / (1 - m)
  have hF₂_deriv : ∀ γ ∈ Set.uIcc (1 : ℝ) (1 / m),
      HasDerivAt F₂ (((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹) γ := by
    intro γ hγ
    rw [Set.uIcc_of_le h1m_inv_gt.le] at hγ
    have hγ_ne : γ ≠ 0 := (lt_of_lt_of_le zero_lt_one hγ.1).ne'
    have hinv_mem : γ⁻¹ ∈ Set.Icc m 1 := hinv_Icc γ hγ
    have hinv_deriv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(γ ^ (-2 : ℤ))) γ := by
      simpa [zpow_neg, zpow_two, div_eq_mul_inv] using hasDerivAt_inv hγ_ne
    have hderiv_F₂ :=
      (((hf' γ⁻¹ hinv_mem).comp γ hinv_deriv).sub
        ((hinv_deriv.sub_const m).mul ((hf'' γ⁻¹ hinv_mem).comp γ hinv_deriv))).div_const (1 - m)
    refine hderiv_F₂.congr_deriv ?_
    have hzpow : γ ^ (-3 : ℤ) = γ⁻¹ * γ ^ (-2 : ℤ) := by
      rw [show (-3 : ℤ) = -1 + (-2 : ℤ) by rfl, zpow_add₀ hγ_ne, zpow_neg_one]
    have h1m_inv : (1 / m - 1) ≠ 0 := sub_ne_zero.mpr h1m_inv_gt.ne'
    calc (f' γ⁻¹ * -(γ ^ (-2 : ℤ)) -
            (-(γ ^ (-2 : ℤ)) * f' γ⁻¹ + (γ⁻¹ - m) * (f'' γ⁻¹ * -(γ ^ (-2 : ℤ))))) / (1 - m)
        = ((γ⁻¹ - m) / (1 - m)) * γ ^ (-2 : ℤ) * f'' γ⁻¹ := by ring
      _ = ((1 / m - γ) / (1 / m - 1)) * γ ^ (-3 : ℤ) * f'' γ⁻¹ := by
          rw [hzpow]
          field_simp [hm_ne, hγ_ne, h1m_ne, h1m_inv]
  let F₃ : ℝ → ℝ := fun γ ↦ ((γ - m) * f' γ - f γ) / (1 - m)
  have hF₃_deriv : ∀ γ ∈ Set.uIcc m 1, HasDerivAt F₃ (((γ - m) / (1 - m)) * f'' γ) γ := by
    intro γ hγ
    rw [Set.uIcc_of_le hm1.le] at hγ
    have h1 := ((hasDerivAt_id γ).sub_const m).mul (hf'' γ hγ)
    refine ((h1.sub (hf' γ hγ)).div_const (1 - m)).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv hint_lhs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₃_deriv hint_rhs]
  dsimp only [F₂, F₃]
  rw [one_div, inv_inv, inv_one, sub_self, zero_mul, sub_zero]
  ring

/-- Left integration by parts:
`∫_{1}^{M} ((M - γ)/(M - 1)) f''(γ) dγ = f(M)/(M - 1) - f'(1)` when `f(1) = 0`. -/
theorem hircheTomamichel_ibp_left {f f' f'' : ℝ → ℝ} (hf1 : f 1 = 0) {M : ℝ} (h1M : 1 < M)
    (hf' : ∀ x ∈ Set.Icc 1 M, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc 1 M, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc 1 M)) :
    (∫ γ in (1 : ℝ)..M, ((M - γ) / (M - 1)) * f'' γ) = f M / (M - 1) - f' 1 := by
  have hM1_ne : (M - 1 : ℝ) ≠ 0 := (sub_pos.mpr h1M).ne'
  let F₁ : ℝ → ℝ := fun γ ↦ ((M - γ) * f' γ + f γ) / (M - 1)
  have hF₁_deriv : ∀ γ ∈ Set.uIcc (1 : ℝ) M, HasDerivAt F₁ (((M - γ) / (M - 1)) * f'' γ) γ := by
    intro γ hγ
    rw [Set.uIcc_of_le h1M.le] at hγ
    have h1 := ((hasDerivAt_id γ).const_sub M).mul (hf'' γ hγ)
    refine ((h1.add (hf' γ hγ)).div_const (M - 1)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun γ ↦ ((M - γ) / (M - 1)) * f'' γ) MeasureTheory.volume 1 M :=
    intervalIntegrable_continuousOn_of_le h1M.le
      (((continuousOn_const.sub continuousOn_id).div_const _).mul hf''_cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv hint]
  dsimp only [F₁]
  rw [sub_self, zero_mul, zero_add, hf1, add_zero]
  field_simp [hM1_ne]

/-- Right integration by parts:
`∫_{m}^{1} ((γ - m)/(1 - m)) f''(γ) dγ = f(m)/(1 - m) + f'(1)` when `f(1) = 0`. -/
theorem hircheTomamichel_ibp_right {f f' f'' : ℝ → ℝ} (hf1 : f 1 = 0) {m : ℝ} (hm1 : m < 1)
    (hf' : ∀ x ∈ Set.Icc m 1, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc m 1, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc m 1)) :
    (∫ γ in m..1, ((γ - m) / (1 - m)) * f'' γ) = f m / (1 - m) + f' 1 := by
  have h1m_ne : (1 - m : ℝ) ≠ 0 := (sub_pos.mpr hm1).ne'
  let F₃ : ℝ → ℝ := fun γ ↦ ((γ - m) * f' γ - f γ) / (1 - m)
  have hF₃_deriv : ∀ γ ∈ Set.uIcc m 1, HasDerivAt F₃ (((γ - m) / (1 - m)) * f'' γ) γ := by
    intro γ hγ
    rw [Set.uIcc_of_le hm1.le] at hγ
    have h1 := ((hasDerivAt_id γ).sub_const m).mul (hf'' γ hγ)
    refine ((h1.sub (hf' γ hγ)).div_const (1 - m)).congr_deriv ?_
    simp only [id_eq, one_mul]
    ring
  have hint : IntervalIntegrable (fun γ ↦ ((γ - m) / (1 - m)) * f'' γ) MeasureTheory.volume m 1 :=
    intervalIntegrable_continuousOn_of_le hm1.le
      (((continuousOn_id.sub continuousOn_const).div_const _).mul hf''_cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₃_deriv hint]
  dsimp only [F₃]
  rw [sub_self, zero_mul, zero_sub, hf1, sub_zero]
  field_simp [h1m_ne]
  ring

/-- **Exact equivalence of Hirche–Tomamichel's and Binette's reverse Pinsker factors**:
for `0 < m < 1 < M` and twice continuously differentiable `f` on `[m, M]` with `f 1 = 0`,
`hircheTomamichelZeta f'' m M = f m / (1 - m) + f M / (M - 1)`. -/
theorem hircheTomamichelZeta_eq_binette {f f' f'' : ℝ → ℝ} (hf1 : f 1 = 0) {m M : ℝ}
    (hm_pos : 0 < m) (hm1 : m < 1) (h1M : 1 < M)
    (hf' : ∀ x ∈ Set.Icc m M, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc m M, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc m M)) :
    hircheTomamichelZeta f'' m M = f m / (1 - m) + f M / (M - 1) := by
  have hm_sub : Set.Icc m 1 ⊆ Set.Icc m M := Set.Icc_subset_Icc_right h1M.le
  have hM_sub : Set.Icc 1 M ⊆ Set.Icc m M := Set.Icc_subset_Icc_left hm1.le
  rw [hircheTomamichelZeta_def,
    hircheTomamichel_second_integral_eq hm_pos hm1 (fun x hx ↦ hf' x (hm_sub hx))
      (fun x hx ↦ hf'' x (hm_sub hx)) (hf''_cont.mono hm_sub),
    hircheTomamichel_ibp_left hf1 h1M (fun x hx ↦ hf' x (hM_sub hx))
      (fun x hx ↦ hf'' x (hM_sub hx)) (hf''_cont.mono hM_sub),
    hircheTomamichel_ibp_right hf1 hm1 (fun x hx ↦ hf' x (hm_sub hx))
      (fun x hx ↦ hf'' x (hm_sub hx)) (hf''_cont.mono hm_sub)]
  ring

/-- Specialization of `hircheTomamichelZeta_eq_binette` to `m = exp(-D_max(σ ‖ ρ))` and
`M = exp(D_max(ρ ‖ σ))` for distinct positive-definite density matrices `ρ ≠ σ`. -/
theorem hircheTomamichelZeta_eq_binette_of_posDef {f f' f'' : ℝ → ℝ} (hf1 : f 1 = 0)
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hρ_pos : ρ.PosDef) (hσ_pos : σ.PosDef) (hne : ρ ≠ σ)
    (hf' : ∀ x ∈ Set.Icc (Real.exp (-maxRelativeEntropy σ ρ hσ_pos.posSemidef))
      (Real.exp (maxRelativeEntropy ρ σ hρ.posSemidef)), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc (Real.exp (-maxRelativeEntropy σ ρ hσ_pos.posSemidef))
      (Real.exp (maxRelativeEntropy ρ σ hρ.posSemidef)), HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Icc (Real.exp (-maxRelativeEntropy σ ρ hσ_pos.posSemidef))
      (Real.exp (maxRelativeEntropy ρ σ hρ.posSemidef)))) :
    let m := Real.exp (-maxRelativeEntropy σ ρ hσ_pos.posSemidef)
    let M := Real.exp (maxRelativeEntropy ρ σ hρ.posSemidef)
    hircheTomamichelZeta f'' m M = f m / (1 - m) + f M / (M - 1) := by
  intro m M
  have hm_eq : m = (relOp_posSemidef hρ_pos.posSemidef σ).isHermitian.minEigenvalue :=
    exp_neg_maxRelativeEntropy_eq_minEigenvalue hρ_pos hσ_pos
  have hM_eq : M = (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue :=
    exp_maxRelativeEntropy_eq_maxEigenvalue hρ hσ hσ_pos
  have hm_pos : 0 < m := Real.exp_pos _
  have hmM := relOp_minEigenvalue_lt_one_lt_maxEigenvalue hρ hσ hσ_pos hne
  have hm1 : m < 1 := by simpa only [hm_eq] using hmM.2.1
  have h1M : 1 < M := by simpa only [hM_eq] using hmM.2.2
  exact hircheTomamichelZeta_eq_binette hf1 hm_pos hm1 h1M hf' hf'' hf''_cont

end HircheTomamichel

/-! ### Section III.D: Comparison to Audenaert–Eisert's Bound -/

section AudenaertEisert

/-- **Unconditional reverse Pinsker bound for $f(x) = x \log x$**:
for any quantum $(x \log x)$-divergence `D` and density matrices `ρ, σ` with `σ` positive definite,
`D ρ σ ≤ (D_{|x - 1|}^{max}(ρ ‖ σ) / 2) * (m log m / (1 - m) + M log M / (M - 1))`. -/
theorem maxFDivergence_mul_log_reverse_pinsker.{u}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} (fun x ↦ x * Real.log x) D)
    {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ (maxFDivergence (fun x ↦ |x - 1|) ρ σ / 2) *
      (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) :=
  maxFDivergence_reverse_pinsker Real.convexOn_mul_log (by simp) hD ρ σ hρ hσ hσ_pos

/-- **Repaired reverse Pinsker bound for $f(x) = x \log x$**: under Matsumoto's coincidence
condition `D_{|x - 1|}^{max}(ρ ‖ σ) = ‖ρ - σ‖₁`,
`D ρ σ ≤ (‖ρ - σ‖₁ / 2) * (m log m / (1 - m) + M log M / (M - 1))`. -/
theorem thm_QrevPinskerbound_mul_log.{u}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} (fun x ↦ x * Real.log x) D)
    {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hmats : maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ ((ρ - σ).traceNorm / 2) * (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) :=
  thm_QrevPinskerbound_repaired Real.convexOn_mul_log (by simp) hD ρ σ hρ hσ hσ_pos hmats

private lemma cfc_eq_sum_rankOneProj_of_eig {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p : n → ℝ)
    (hp : ∀ i, A.toEuclideanLin (u i) = (p i : ℂ) • u i) (f : ℝ → ℝ) :
    cfc f A = ∑ i, (f (p i) : ℂ) • rankOneProj (u i) :=
  eq_sum_rankOneProj_of_eig (cfc f A) u (fun i ↦ f (p i)) fun j ↦
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hp j)

private lemma mul_sum_rankOneProj_local {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (a b : n → ℝ) :
    (∑ i, (a i : ℂ) • rankOneProj (u i)) * (∑ j, (b j : ℂ) • rankOneProj (u j)) =
      ∑ i, ((a i * b i : ℝ) : ℂ) • rankOneProj (u i) := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · have hu1 : ⟪u i, u i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rankOneProj_mul_self (u i), hu1, one_smul,
      ← Complex.ofReal_mul]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      rankOneProj_mul_of_inner_eq_zero (u.orthonormal.2 (Ne.symm hji)), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- On commuting density matrices `ρ, σ` with `σ` positive definite, Umegaki relative entropy
`Matrix.relativeEntropy ρ σ` coincides with
`(maxFDivergence (fun x ↦ x * Real.log x) ρ σ : EReal)`. -/
theorem relativeEntropy_eq_maxFDivergence_mul_log_of_commute
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) (hcomm : Commute ρ σ) :
    Matrix.relativeEntropy ρ σ = (maxFDivergence (fun x ↦ x * Real.log x) ρ σ : EReal) := by
  obtain ⟨u, p, q, hp, hq⟩ :=
    exists_orthonormalBasis_eigenvectors_of_commute hρ.isHermitian hσ_pos.isHermitian hcomm
  have hq_pos := posDef_eigenvalues_pos hσ_pos u q hq
  have hmax := maxFDivergence_eq_classicalFDiv_of_commute (fun x ↦ x * Real.log x)
    hρ.isHermitian hσ_pos u p q hp hq
  have hρ_sum := eq_sum_rankOneProj_of_eig ρ u p hp
  have hlogρ : cfc Real.log ρ = ∑ i, (Real.log (p i) : ℂ) • rankOneProj (u i) :=
    cfc_eq_sum_rankOneProj_of_eig hρ.isHermitian u p hp Real.log
  have hlogσ : cfc Real.log σ = ∑ i, (Real.log (q i) : ℂ) • rankOneProj (u i) :=
    cfc_eq_sum_rankOneProj_of_eig hσ_pos.isHermitian u q hq Real.log
  have hdiff_log : cfc Real.log ρ - cfc Real.log σ =
      ∑ i, ((Real.log (p i) - Real.log (q i) : ℝ) : ℂ) • rankOneProj (u i) := by
    rw [hlogρ, hlogσ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, Complex.ofReal_sub]
  have hmul_sum : ρ * (cfc Real.log ρ - cfc Real.log σ) =
      ∑ i, ((p i * (Real.log (p i) - Real.log (q i)) : ℝ) : ℂ) • rankOneProj (u i) := by
    rw [hdiff_log, hρ_sum, mul_sum_rankOneProj_local u]
  have htr : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
    rw [hmul_sum, trace_sum_rankOneProj u, RCLike.re_to_complex, Complex.ofReal_re]
  have hclass : ∑ i, p i * (Real.log (p i) - Real.log (q i)) =
      classicalFDiv (fun x ↦ x * Real.log x) p q := by
    rw [classicalFDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp_nn : 0 ≤ p i := by
      have hre : 0 ≤ RCLike.re ⟪u i, ρ.toEuclideanLin (u i)⟫_ℂ := by
        rw [(EuclideanSpace.inner_eq_star_dotProduct (u i) (ρ.toEuclideanLin (u i))).trans
          (dotProduct_comm _ _)]
        exact hρ.posSemidef.re_dotProduct_nonneg _
      have hu1 : ⟪u i, u i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
      simpa [hp i, inner_smul_right, hu1] using hre
    rcases eq_or_lt_of_le hp_nn with hpi0 | hpi_pos
    · simp [← hpi0]
    · rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']
      field_simp [(hq_pos i).ne']
  rw [Matrix.relativeEntropy_of_posDef hσ_pos, htr, hclass, hmax]

/-- On commuting density matrices `ρ, σ` with `σ` positive definite, Umegaki relative entropy
satisfies Binette's reverse Pinsker bound. -/
theorem relativeEntropy_le_binette_of_commute {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hcomm : Commute ρ σ) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    Matrix.relativeEntropy ρ σ ≤
      ((((ρ - σ).traceNorm / 2) *
        (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) : ℝ) : EReal) := by
  intro hrel m M
  have h1 := maxFDivergence_le_reverse_pinsker Real.convexOn_mul_log (by simp) ρ σ hρ hσ hσ_pos
  have h2 := maxFDivergence_abs_sub_one_eq_traceNorm_of_commute hρ hσ hσ_pos hcomm
  rw [h2] at h1
  rw [relativeEntropy_eq_maxFDivergence_mul_log_of_commute hρ hσ_pos hcomm, EReal.coe_le_coe_iff]
  exact h1

/-- **Audenaert–Eisert upper bound** for quantum relative entropy:
`(β + d/2) log(1 + d/(2β)) - α log(1 + d/(2α))` where `α = λ_min(ρ)`, `β = λ_min(σ)`, and
`d = ‖ρ - σ‖₁` (with Lean's `0 * _ = 0` matching the convention at `α = 0`). -/
noncomputable def audenaertEisertBound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  let α := hρ.minEigenvalue
  let β := hσ.minEigenvalue
  let d := (ρ - σ).traceNorm
  (β + d / 2) * Real.log (1 + d / (2 * β)) - α * Real.log (1 + d / (2 * α))

/-- Definitional unfolding of `audenaertEisertBound`. -/
theorem audenaertEisertBound_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    audenaertEisertBound hρ hσ =
      (hσ.minEigenvalue + (ρ - σ).traceNorm / 2) *
          Real.log (1 + (ρ - σ).traceNorm / (2 * hσ.minEigenvalue)) -
        hρ.minEigenvalue * Real.log (1 + (ρ - σ).traceNorm / (2 * hρ.minEigenvalue)) := rfl

/-- When `λ_min(ρ) = 0`, the second term in `audenaertEisertBound` vanishes identically. -/
theorem audenaertEisertBound_eq_of_minEigenvalue_zero {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hα : hρ.minEigenvalue = 0) :
    audenaertEisertBound hρ hσ =
      (hσ.minEigenvalue + (ρ - σ).traceNorm / 2) *
        Real.log (1 + (ρ - σ).traceNorm / (2 * hσ.minEigenvalue)) := by
  rw [audenaertEisertBound_def, hα, zero_mul, sub_zero]

private lemma traceNorm_pos_of_ne {n : Type*} [Fintype n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hne : ρ ≠ σ) :
    0 < (ρ - σ).traceNorm := by
  classical
  have hΔ : (ρ - σ).IsHermitian := hρ.sub hσ
  have hnn : 0 ≤ (ρ - σ).traceNorm := Matrix.traceNorm_nonneg (ρ - σ)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hsum0 : ∑ i, |hΔ.eigenvalues i| = 0 := by
      rw [← hΔ.traceNorm_eq_sum_abs_eigenvalues, ← h0]
    have hall0 : ∀ i, hΔ.eigenvalues i = 0 := fun i ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg _)).mp hsum0 i
        (Finset.mem_univ i))
    have hΔ0 : ρ - σ = 0 := by
      rw [isHermitian_eq_sum_rankOneProj hΔ]
      simp [hall0]
    exact hne (sub_eq_zero.mp hΔ0)
  · exact hpos

private lemma re_inner_sub_bounds_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (v : EuclideanSpace ℂ n) :
    -((ρ - σ).traceNorm / 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (ρ - σ).toEuclideanLin v⟫_ℂ ∧
      RCLike.re ⟪v, (ρ - σ).toEuclideanLin v⟫_ℂ ≤ ((ρ - σ).traceNorm / 2) * ‖v‖ ^ 2 := by
  have hΔ : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hsum_eig : ∑ i, hΔ.eigenvalues i = 0 := by
    have htr : RCLike.re (ρ - σ).trace = 0 := by
      rw [Matrix.trace_sub, map_sub, hρ.re_trace, hσ.re_trace, sub_self]
    have htr_sum : RCLike.re (ρ - σ).trace = ∑ i, hΔ.eigenvalues i := by
      conv_lhs => rw [isHermitian_eq_sum_rankOneProj hΔ]
      rw [trace_sum_rankOneProj hΔ.eigenvectorBasis, RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  have hsum_abs : ∑ i, |hΔ.eigenvalues i| = (ρ - σ).traceNorm :=
    hΔ.traceNorm_eq_sum_abs_eigenvalues.symm
  have hmax_le : hΔ.maxEigenvalue ≤ (ρ - σ).traceNorm / 2 := by
    obtain ⟨k, hk⟩ := hΔ.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hk]
    have h1 : hΔ.eigenvalues k ≤ (hΔ.eigenvalues k + |hΔ.eigenvalues k|) / 2 := by
      linarith [le_abs_self (hΔ.eigenvalues k)]
    have h2 : (hΔ.eigenvalues k + |hΔ.eigenvalues k|) / 2 ≤
        ∑ i, (hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2 :=
      Finset.single_le_sum (f := fun i ↦ (hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2)
        (fun i _ ↦ by linarith [neg_abs_le (hΔ.eigenvalues i)]) (Finset.mem_univ k)
    have h3 : (∑ i, (hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2) = (ρ - σ).traceNorm / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_eig, hsum_abs, zero_add]
    linarith
  have hmin_ge : -((ρ - σ).traceNorm / 2) ≤ hΔ.minEigenvalue := by
    obtain ⟨k, hk⟩ := hΔ.isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hk]
    have h1 : -hΔ.eigenvalues k ≤ (-hΔ.eigenvalues k + |hΔ.eigenvalues k|) / 2 := by
      linarith [neg_le_abs (hΔ.eigenvalues k)]
    have h2 : (-hΔ.eigenvalues k + |hΔ.eigenvalues k|) / 2 ≤
        ∑ i, (-hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2 :=
      Finset.single_le_sum (f := fun i ↦ (-hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2)
        (fun i _ ↦ by linarith [le_abs_self (hΔ.eigenvalues i)]) (Finset.mem_univ k)
    have h3 : (∑ i, (-hΔ.eigenvalues i + |hΔ.eigenvalues i|) / 2) = (ρ - σ).traceNorm / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_eig, hsum_abs,
        neg_zero, zero_add]
    linarith
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg ‖v‖)).trans
      (hΔ.minEigenvalue_mul_norm_sq_le_re_inner v)
  · exact (hΔ.re_inner_le_maxEigenvalue_mul_norm_sq v).trans
      (mul_le_mul_of_nonneg_right hmax_le (sq_nonneg ‖v‖))

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext a
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_sqrtInv_sigma_self {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ_pos : σ.PosDef) (x : EuclideanSpace ℂ n) :
    let v := (CFC.sqrt σ)⁻¹.toEuclideanLin x
    ⟪v, σ.toEuclideanLin v⟫_ℂ = ⟪x, x⟫_ℂ := by
  intro v
  have hSinv_h : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian
  have hprod : (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹ = 1 := by
    calc (CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹
        = (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * CFC.sqrt σ) * (CFC.sqrt σ)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]
      _ = ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cfc_sqrt_inv_mul hσ_pos, cfc_sqrt_mul_inv hσ_pos, Matrix.mul_one]
  calc ⟪v, σ.toEuclideanLin v⟫_ℂ
      = ⟪x, ((CFC.sqrt σ)⁻¹)ᴴ.toEuclideanLin (σ.toEuclideanLin v)⟫_ℂ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    _ = ⟪x, ((CFC.sqrt σ)⁻¹ * σ * (CFC.sqrt σ)⁻¹).toEuclideanLin x⟫_ℂ := by
        rw [hSinv_h.eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    _ = ⟪x, x⟫_ℂ := by rw [hprod]; simp

private lemma inner_sqrtInv_rho_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (x : EuclideanSpace ℂ n) :
    let v := (CFC.sqrt σ)⁻¹.toEuclideanLin x
    ⟪v, ρ.toEuclideanLin v⟫_ℂ = ⟪x, (relOp ρ σ).toEuclideanLin x⟫_ℂ := by
  intro v
  have hSinv_h : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian
  calc ⟪v, ρ.toEuclideanLin v⟫_ℂ
      = ⟪x, ((CFC.sqrt σ)⁻¹)ᴴ.toEuclideanLin (ρ.toEuclideanLin v)⟫_ℂ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    _ = ⟪x, (relOp ρ σ).toEuclideanLin x⟫_ℂ := by
        rw [hSinv_h.eq, relOp_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

private lemma monotoneOn_mul_log_div_sub_one :
    MonotoneOn (fun t : ℝ ↦ t * Real.log t / (t - 1)) (Set.Ioi 1) := by
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun x : ℝ ↦ x * Real.log x / (x - 1))
        ((t - 1 - Real.log t) / (t - 1) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht).ne'
    have hnum : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      refine h.congr_deriv ?_
      simp [mul_inv_cancel₀ ht0, add_comm]
    have hden : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    refine (hnum.div hden ht1).congr_deriv ?_
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
  · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hderiv t ht).deriv]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)))
      (sq_nonneg _)

private lemma antitoneOn_mul_log_div_one_sub :
    AntitoneOn (fun t : ℝ ↦ t * Real.log t / (1 - t)) (Set.Ioo 0 1) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x * Real.log x / (1 - x))
        ((Real.log t + 1 - t) / (1 - t) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hnum : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      refine h.congr_deriv ?_
      simp [mul_inv_cancel₀ ht0, add_comm]
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    refine (hnum.div hden ht1).congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    rw [(hderiv t ht).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hlog := Real.log_le_sub_one_of_pos ht.1
    linarith

/-- **Universal comparison between Binette's reverse-Pinsker expression and the Audenaert–Eisert
bound**: for every pair of density matrices `ρ, σ` with `σ` positive definite,
`(‖ρ - σ‖₁ / 2) (m log m / (1 - m) + M log M / (M - 1)) ≤ audenaertEisertBound hρ hσ`. -/
theorem binette_mul_log_le_audenaertEisert {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    ((ρ - σ).traceNorm / 2) * (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) ≤
      audenaertEisertBound hρ.isHermitian hσ.isHermitian := by
  intro hrel m M
  by_cases heq : ρ = σ
  · subst heq
    rw [sub_self, Matrix.traceNorm_zero, audenaertEisertBound_def, sub_self, Matrix.traceNorm_zero]
    simp
  set d := (ρ - σ).traceNorm
  set α := hρ.isHermitian.minEigenvalue
  set β := hσ.isHermitian.minEigenvalue
  have hd_pos : 0 < d := traceNorm_pos_of_ne hρ.isHermitian hσ.isHermitian heq
  have hβ_pos : 0 < β := hσ_pos.minEigenvalue_pos
  have hα_nn : 0 ≤ α := hρ.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hρ.posSemidef
  have hmM := relOp_minEigenvalue_lt_one_lt_maxEigenvalue hρ hσ hσ_pos heq
  have hm_nn : 0 ≤ m := hmM.1
  have hm_lt : m < 1 := hmM.2.1
  have hM_gt : 1 < M := hmM.2.2
  have hM_le : M ≤ 1 + d / (2 * β) := by
    obtain ⟨k, hk⟩ := hrel.isGreatest_range_eigenvalues_maxEigenvalue.1
    let x := hrel.eigenvectorBasis k
    let v := (CFC.sqrt σ)⁻¹.toEuclideanLin x
    have hx_norm : ‖x‖ = 1 := hrel.eigenvectorBasis.orthonormal.1 k
    have hx_eig : (relOp ρ σ).toEuclideanLin x = (M : ℂ) • x := by
      have h := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hrel k
      rw [hk] at h; exact h
    have hinner_σ : RCLike.re ⟪v, σ.toEuclideanLin v⟫_ℂ = 1 := by
      rw [inner_sqrtInv_sigma_self hσ_pos x, inner_self_eq_norm_sq_to_K, hx_norm]; simp
    have hinner_ρ : RCLike.re ⟪v, ρ.toEuclideanLin v⟫_ℂ = M := by
      rw [inner_sqrtInv_rho_self ρ x, hx_eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hx_norm]
      simp
    have hβ_norm : β * ‖v‖ ^ 2 ≤ 1 := by
      have h := hσ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
      linarith
    have hdiff_le : M - 1 ≤ (d / 2) * ‖v‖ ^ 2 := by
      have hsub : RCLike.re ⟪v, (ρ - σ).toEuclideanLin v⟫_ℂ = M - 1 := by
        rw [map_sub Matrix.toEuclideanLin ρ σ, LinearMap.sub_apply, inner_sub_right, map_sub,
          hinner_ρ, hinner_σ]
      have hub := (re_inner_sub_bounds_of_isDensityMatrix hρ hσ v).2
      linarith
    have hmul : β * (M - 1) ≤ d / 2 := by
      calc β * (M - 1) ≤ β * ((d / 2) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le hβ_pos.le
        _ = (d / 2) * (β * ‖v‖ ^ 2) := by ring
        _ ≤ (d / 2) * 1 := mul_le_mul_of_nonneg_left hβ_norm (by linarith)
        _ = d / 2 := mul_one _
    have hdiv : M - 1 ≤ d / (2 * β) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hupper : (d / 2) * (M * Real.log M / (M - 1)) ≤
      (β + d / 2) * Real.log (1 + d / (2 * β)) := by
    set M₀ := 1 + d / (2 * β)
    have hM₀_gt : 1 < M₀ := by
      have : 0 < d / (2 * β) := by positivity
      linarith
    have hmono := monotoneOn_mul_log_div_sub_one hM_gt hM₀_gt hM_le
    have hM₀_eq : (d / 2) * (M₀ * Real.log M₀ / (M₀ - 1)) =
        (β + d / 2) * Real.log (1 + d / (2 * β)) := by
      dsimp only [M₀]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      field_simp [hd_ne, hβ_ne]
      ring
    calc (d / 2) * (M * Real.log M / (M - 1))
        ≤ (d / 2) * (M₀ * Real.log M₀ / (M₀ - 1)) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = (β + d / 2) * Real.log (1 + d / (2 * β)) := hM₀_eq
  have hlower : (d / 2) * (m * Real.log m / (1 - m)) ≤
      -(α * Real.log (1 + d / (2 * α))) := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · rw [← hα0, zero_mul, neg_zero]
      have hmlog_le : m * Real.log m ≤ 0 := by
        rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
        · simp [← hm0]
        · exact mul_nonpos_of_nonneg_of_nonpos hm_nn (Real.log_nonpos hm_nn hm_lt.le)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg hmlog_le (sub_nonneg.mpr hm_lt.le))
    · have hm_ge : (1 + d / (2 * α))⁻¹ ≤ m := by
        obtain ⟨k, hk⟩ := hrel.isLeast_range_eigenvalues_minEigenvalue.1
        let x := hrel.eigenvectorBasis k
        let v := (CFC.sqrt σ)⁻¹.toEuclideanLin x
        have hx_norm : ‖x‖ = 1 := hrel.eigenvectorBasis.orthonormal.1 k
        have hx_eig : (relOp ρ σ).toEuclideanLin x = (m : ℂ) • x := by
          have h := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hrel k
          rw [hk] at h; exact h
        have hinner_σ : RCLike.re ⟪v, σ.toEuclideanLin v⟫_ℂ = 1 := by
          rw [inner_sqrtInv_sigma_self hσ_pos x, inner_self_eq_norm_sq_to_K, hx_norm]; simp
        have hinner_ρ : RCLike.re ⟪v, ρ.toEuclideanLin v⟫_ℂ = m := by
          rw [inner_sqrtInv_rho_self ρ x, hx_eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
            hx_norm]
          simp
        have hα_norm : α * ‖v‖ ^ 2 ≤ m := by
          have h := hρ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
          linarith
        have hdiff_le : 1 - m ≤ (d / 2) * ‖v‖ ^ 2 := by
          have hsub : RCLike.re ⟪v, (ρ - σ).toEuclideanLin v⟫_ℂ = m - 1 := by
            rw [map_sub Matrix.toEuclideanLin ρ σ, LinearMap.sub_apply, inner_sub_right, map_sub,
              hinner_ρ, hinner_σ]
          have hlb := (re_inner_sub_bounds_of_isDensityMatrix hρ hσ v).1
          linarith
        have hmul : α * (1 - m) ≤ (d / 2) * m := by
          calc α * (1 - m) ≤ α * ((d / 2) * ‖v‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hdiff_le hα_pos.le
            _ = (d / 2) * (α * ‖v‖ ^ 2) := by ring
            _ ≤ (d / 2) * m := mul_le_mul_of_nonneg_left hα_norm (by linarith)
        have hden_pos : 0 < 1 + d / (2 * α) := by positivity
        rw [inv_le_iff_one_le_mul₀' hden_pos]
        have hden_eq : (1 + d / (2 * α)) * m = ((α + d / 2) * m) / α := by
          field_simp [hα_pos.ne']
        rw [hden_eq, one_le_div hα_pos]
        linarith
      set m₀ := (1 + d / (2 * α))⁻¹
      have hm₀_pos : 0 < m₀ := inv_pos.mpr (by positivity)
      have hm₀_lt : m₀ < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (by positivity))
      have hm_pos : 0 < m := hm₀_pos.trans_le hm_ge
      have hanti := antitoneOn_mul_log_div_one_sub ⟨hm₀_pos, hm₀_lt⟩ ⟨hm_pos, hm_lt⟩ hm_ge
      have hm₀_eq : (d / 2) * (m₀ * Real.log m₀ / (1 - m₀)) =
          -(α * Real.log (1 + d / (2 * α))) := by
        dsimp only [m₀]
        rw [Real.log_inv]
        have hpos_den : (1 + d / (2 * α)) ≠ 0 := by positivity
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hα_ne : α ≠ 0 := hα_pos.ne'
        field_simp [hpos_den, hd_ne, hα_ne]
        ring
      calc (d / 2) * (m * Real.log m / (1 - m))
          ≤ (d / 2) * (m₀ * Real.log m₀ / (1 - m₀)) :=
            mul_le_mul_of_nonneg_left hanti (by linarith)
        _ = -(α * Real.log (1 + d / (2 * α))) := hm₀_eq
  rw [audenaertEisertBound_def]
  change (d / 2) * (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) ≤
    (β + d / 2) * Real.log (1 + d / (2 * β)) - α * Real.log (1 + d / (2 * α))
  linarith

/-- **Strict-improvement witness (`Binette < Audenaert–Eisert`)**: for the commuting diagonal
qutrit density matrices `ρ = diag(1/10, 5/10, 4/10)` and `σ = diag(1/10, 4/10, 5/10)`
(so `α = β = 1/10`, `‖ρ - σ‖₁ = 1/5`, `m = 4/5`, `M = 5/4`), Binette's bound equals
`(1/10) log(5/4)`, which is strictly smaller than Audenaert–Eisert's bound `(1/10) log 2`. -/
theorem binette_mul_log_lt_audenaertEisert_witness :
    let p : Fin 3 → ℝ := ![1 / 10, 5 / 10, 4 / 10]
    let q : Fin 3 → ℝ := ![1 / 10, 4 / 10, 5 / 10]
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (p i : ℂ)
    let σ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (q i : ℂ)
    ∃ (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix),
      σ.PosDef ∧
      Commute ρ σ ∧
      (let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
       let m := hrel.minEigenvalue
       let M := hrel.maxEigenvalue
       ((ρ - σ).traceNorm / 2) * (m * Real.log m / (1 - m) + M * Real.log M / (M - 1)) <
         audenaertEisertBound hρ.isHermitian hσ.isHermitian) := by
  intro p q ρ σ
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal hp_nn (by rw [Fin.sum_univ_three]; norm_num [p])
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal (fun i ↦ (hq_pos i).le) (by rw [Fin.sum_univ_three]; norm_num [q])
  have hσ_pos : σ.PosDef := posDef_diagonal hq_pos
  have hcomm : Commute ρ σ := by
    rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hα : hρ.isHermitian.minEigenvalue = 1 / 10 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr rfl hρ.isHermitian (isHermitian_diagonal_ofReal p),
      diagonal_minEigenvalue_eq_inf']
    refine le_antisymm (Finset.inf'_le p (Finset.mem_univ 0)) ?_
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i <;> norm_num [p]
  have hβ : hσ.isHermitian.minEigenvalue = 1 / 10 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr rfl hσ.isHermitian (isHermitian_diagonal_ofReal q),
      diagonal_minEigenvalue_eq_inf']
    refine le_antisymm (Finset.inf'_le q (Finset.mem_univ 0)) ?_
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i <;> norm_num [q]
  have htn : (ρ - σ).traceNorm = 1 / 5 := by
    have hdiff : ρ - σ = Matrix.diagonal fun i ↦ ((p i - q i : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [ρ, σ, hij, Complex.ofReal_sub]
    rw [hdiff, Matrix.traceNorm_diagonal, Fin.sum_univ_three]
    simp only [Complex.norm_real, Real.norm_eq_abs, p, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hrel_diag : relOp ρ σ = Matrix.diagonal fun i ↦ ((p i / q i : ℝ) : ℂ) :=
    relOp_diagonal_eq hq_pos
  have hm : (relOp_posSemidef hρ.posSemidef σ).isHermitian.minEigenvalue = 4 / 5 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr hrel_diag
      (relOp_posSemidef hρ.posSemidef σ).isHermitian
      (isHermitian_diagonal_ofReal (fun i ↦ p i / q i)), diagonal_minEigenvalue_eq_inf']
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i ↦ p i / q i) (Finset.mem_univ 2)).trans (by norm_num [p, q])
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p, q]
  have hM : (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue = 5 / 4 := by
    rw [maxEigenvalue_congr hrel_diag
      (relOp_posSemidef hρ.posSemidef σ).isHermitian
      (isHermitian_diagonal_ofReal (fun i ↦ p i / q i)), diagonal_maxEigenvalue_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num [p, q]
    · exact le_trans (by norm_num [p, q])
        (Finset.le_sup' (fun i ↦ p i / q i) (Finset.mem_univ 1))
  refine ⟨hρ, hσ, hσ_pos, hcomm, ?_⟩
  dsimp only
  rw [hm, hM, audenaertEisertBound_def, hα, hβ, htn]
  have hbin_eq :
      ((1 / 5 : ℝ) / 2) *
          ((4 / 5) * Real.log (4 / 5) / (1 - 4 / 5) + (5 / 4) * Real.log (5 / 4) / (5 / 4 - 1)) =
        (1 / 10 : ℝ) * Real.log (5 / 4) := by
    rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hae_eq :
      (1 / 10 + (1 / 5 : ℝ) / 2) * Real.log (1 + (1 / 5) / (2 * (1 / 10))) -
          (1 / 10) * Real.log (1 + (1 / 5) / (2 * (1 / 10))) =
        (1 / 10 : ℝ) * Real.log 2 := by
    have h1 : (1 + (1 / 5 : ℝ) / (2 * (1 / 10))) = 2 := by norm_num
    rw [h1]; ring
  rw [hbin_eq, hae_eq]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)

end AudenaertEisert

end Papers.arxiv_2501_14340
