module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15602.CrraDemo

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Closed-Form CRRA Bernoulli ODE Solution and Unconditional Verification

Exact closed-form solution and uniqueness for the constant-coefficient CRRA Bernoulli ODE from
Appendix D.1 (`\label{optcv}`, `GPI2.tex:1053-1074`) of Patrick
Cheridito, Jean-Loup Dupret, and Donatien Hainaut, *"Deep Learning for Continuous-Time Stochastic
Control with Jumps"* (`arXiv:2505.15602v3`), together with one-dimensional portfolio first-order
condition root existence and uniqueness and unconditional HJB and verification theorems removing
the ODE existence hypotheses, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Following Appendix D.1, the CRRA utility exponent is `δ = 1 - γ < 1`, `δ ≠ 0` (covering both
`0 < δ < 1` and `δ < 0` for relative risk aversion `γ > 0`, `γ ≠ 1`), with asset volatility
vector `σVec` (`σ = diag(σ¹, ..., σⁿ)`) and positive semidefinite correlation matrix `Σ`. Because
the control domain `A = ℝ₊^{n+1}` imposes no upper bound on consumption,
`c*(t) = A(t)^{1 / (δ - 1)} > 0` holds unconditionally on `t ≤ T` from `crraJumpClosedFormA_pos`,
so the closed-form HJB and verification theorems hold without any threshold restriction on
`crraJumpOdeCoeff`.

## Main declarations

* `crraJumpClosedFormB`, `crraJumpClosedFormB_terminal`, `crraJumpClosedFormB_pos`,
  `crraJumpClosedFormB_gt_one_iff`, `hasDerivAt_crraJumpClosedFormB`.
* `crraJumpClosedFormA`, `crraJumpClosedFormA_terminal`, `crraJumpClosedFormA_pos`,
  `crraJumpClosedFormA_gt_one_iff`, `hasDerivAt_crraJumpClosedFormA`,
  `deriv_crraJumpClosedFormA_div`, `crraJumpClosedFormA_unique`,
  `crraDemoA_eq_crraJumpClosedFormA`.
* `crraJumpOdeCoeff`, `isJumpCtrlHJBSolution_crraJumpClosedForm`,
  `isJumpCtrlHJBSolution_crraJumpClosedForm_of_zero_lam`,
  `crraJump_closedForm_verification_theorem`,
  `crraJump_closedForm_verification_theorem_of_zero_lam`.
* `exists_unique_crraJumpPortfolioFoc_oneDim`.
* Non-degenerate joint-hypothesis witnesses (`δ = -1 < 0`):
  `crraJumpClosedForm_n2_negDelta_hjb_witness`,
  `exists_unique_crraJumpPortfolioFoc_oneDim_witness`,
  `crraJumpClosedForm_negDelta_verification_witness`.

## Source correspondence

* `GPI2.tex` (`arXiv:2505.15602v3`):
  * Appendix D.1 (`\label{optcv}`, lines 1053–1074): closed-form
    solution `A(t) = B(t)^{1 - δ}` of the constant-coefficient Bernoulli ODE `A'(t) / A(t) = K -
    (1 - δ) A(t)^{1 / (δ - 1)}` with `A(T) = 1`, uniqueness, 1D portfolio FOC root existence and
    uniqueness on `(0, R)` for any `R > 0`, and unconditional HJB and verification theorems over
    `crraJumpSolventActionSet` (and full `crraJumpActionSet` when `lam = 0`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Linearized Bernoulli ODE solution `B(t)` -/

section ClosedFormODE

/-- Closed-form solution `B(t)` of the linearized terminal-value ODE `B'(t) = κ B(t) - 1` with
`B(T) = 1`: equals `1 + (T - t)` when `κ = 0`, and `exp(-κ (T - t)) + (1 - exp(-κ (T - t))) / κ`
when `κ ≠ 0`. -/
def crraJumpClosedFormB (κ T t : ℝ) : ℝ :=
  if κ = 0 then 1 + (T - t)
  else Real.exp (-κ * (T - t)) + (1 - Real.exp (-κ * (T - t))) / κ

theorem crraJumpClosedFormB_def (κ T : ℝ) :
    crraJumpClosedFormB κ T = fun t ↦
      if κ = 0 then 1 + (T - t)
      else Real.exp (-κ * (T - t)) + (1 - Real.exp (-κ * (T - t))) / κ := by rfl

@[simp, grind =]
theorem crraJumpClosedFormB_apply (κ T t : ℝ) :
    crraJumpClosedFormB κ T t =
      if κ = 0 then 1 + (T - t)
      else Real.exp (-κ * (T - t)) + (1 - Real.exp (-κ * (T - t))) / κ := by rfl

private lemma one_sub_exp_div_nonneg {κ u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-κ * u)) / κ := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hκ.le) hu))) hκ.le
  · simp
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hu))) hκ.le

private lemma one_sub_exp_div_pos {κ u : ℝ} (hκ : κ ≠ 0) (hu : 0 < u) :
    0 < (1 - Real.exp (-κ * u)) / κ := by
  rcases hκ.lt_or_gt with hκ_neg | hκ_pos
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hκ_neg) hu))) hκ_neg
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hκ_pos) hu))) hκ_pos

/-- Terminal boundary condition `B(T) = 1` for `crraJumpClosedFormB`. -/
theorem crraJumpClosedFormB_terminal (κ T : ℝ) : crraJumpClosedFormB κ T T = 1 := by
  rw [crraJumpClosedFormB_apply]
  split_ifs <;> simp

/-- Strict positivity of `crraJumpClosedFormB κ T t` for every `t ≤ T`. -/
theorem crraJumpClosedFormB_pos {κ T t : ℝ} (ht : t ≤ T) :
    0 < crraJumpClosedFormB κ T t := by
  rw [crraJumpClosedFormB_apply]
  split_ifs with hκ
  · linarith
  · linarith [Real.exp_pos (-κ * (T - t)), one_sub_exp_div_nonneg (κ := κ) (sub_nonneg.mpr ht)]

/-- Characterization of when `crraJumpClosedFormB κ T t > 1` on `t < T`: holds if and only if
`κ < 1`. -/
theorem crraJumpClosedFormB_gt_one_iff {κ T t : ℝ} (ht : t < T) :
    1 < crraJumpClosedFormB κ T t ↔ κ < 1 := by
  rw [crraJumpClosedFormB_apply]
  split_ifs with hκ
  · subst hκ; constructor <;> intro _ <;> linarith
  · have hfrac : 0 < (1 - Real.exp (-κ * (T - t))) / κ :=
      one_sub_exp_div_pos hκ (sub_pos.mpr ht)
    have hfact :
        Real.exp (-κ * (T - t)) + (1 - Real.exp (-κ * (T - t))) / κ - 1 =
          ((1 - Real.exp (-κ * (T - t))) / κ) * (1 - κ) := by
      field_simp [hκ]; ring
    rw [← sub_pos, hfact, mul_pos_iff_of_pos_left hfrac, sub_pos]

/-- Exact derivative `HasDerivAt` of `crraJumpClosedFormB κ T`, verifying the linear ODE
`B'(t) = κ B(t) - 1`. -/
theorem hasDerivAt_crraJumpClosedFormB (κ T t : ℝ) :
    HasDerivAt (crraJumpClosedFormB κ T) (κ * crraJumpClosedFormB κ T t - 1) t := by
  rw [crraJumpClosedFormB_def]
  dsimp only
  by_cases hκ : κ = 0
  · subst hκ
    simp only [↓reduceIte, zero_mul, zero_sub]
    exact ((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_const t T).sub (hasDerivAt_id' t))).congr_deriv (by ring)
  · simp only [hκ, ↓reduceIte]
    have harg : HasDerivAt (fun s : ℝ ↦ -κ * (T - s)) κ t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-κ)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ * (T - s)))
        (Real.exp (-κ * (T - t)) * κ) t := harg.exp
    have hfrac : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-κ * (T - s))) / κ)
        (-(Real.exp (-κ * (T - t)) * κ) / κ) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const κ).congr_deriv (by ring)
    refine (hexp.add hfrac).congr_deriv ?_
    field_simp [hκ]; ring

/-! ### Exact Bernoulli ODE solution `A(t) = B(t)^{1 - δ}` and uniqueness -/

/-- Closed-form solution `A(t) = B(K / (1 - δ), T, t)^{1 - δ}` of the constant-coefficient CRRA
Bernoulli ODE `A'(t) / A(t) = K - (1 - δ) A(t)^{1 / (δ - 1)}` with `A(T) = 1`, for CRRA power
exponent `δ = 1 - γ < 1`. -/
def crraJumpClosedFormA (δ K T t : ℝ) : ℝ :=
  (crraJumpClosedFormB (K / (1 - δ)) T t) ^ (1 - δ)

theorem crraJumpClosedFormA_def (δ K T : ℝ) :
    crraJumpClosedFormA δ K T =
      fun t ↦ (crraJumpClosedFormB (K / (1 - δ)) T t) ^ (1 - δ) := by rfl

@[simp, grind =]
theorem crraJumpClosedFormA_apply (δ K T t : ℝ) :
    crraJumpClosedFormA δ K T t = (crraJumpClosedFormB (K / (1 - δ)) T t) ^ (1 - δ) := by rfl

/-- Terminal boundary condition `A(T) = 1` for `crraJumpClosedFormA`. -/
theorem crraJumpClosedFormA_terminal {δ K T : ℝ} : crraJumpClosedFormA δ K T T = 1 := by
  rw [crraJumpClosedFormA_apply, crraJumpClosedFormB_terminal, Real.one_rpow]

/-- Strict positivity of `crraJumpClosedFormA δ K T t` for every `t ≤ T`. -/
theorem crraJumpClosedFormA_pos {δ K T t : ℝ} (ht : t ≤ T) :
    0 < crraJumpClosedFormA δ K T t :=
  Real.rpow_pos_of_pos (crraJumpClosedFormB_pos ht) _

/-- Sharp parameter characterization for `1 < crraJumpClosedFormA δ K T t` on `t < T` when
`δ < 1` (covering both `0 < δ < 1` and `δ < 0`): holds if and only if `K < 1 - δ`. -/
theorem crraJumpClosedFormA_gt_one_iff {δ K T t : ℝ} (hδ1 : δ < 1) (ht : t < T) :
    1 < crraJumpClosedFormA δ K T t ↔ K < 1 - δ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hBpos : 0 < crraJumpClosedFormB (K / (1 - δ)) T t := crraJumpClosedFormB_pos ht.le
  rw [crraJumpClosedFormA_apply]
  have hrpow_iff : 1 < (crraJumpClosedFormB (K / (1 - δ)) T t) ^ (1 - δ) ↔
      1 < crraJumpClosedFormB (K / (1 - δ)) T t :=
    ⟨fun h ↦ by
        by_contra hle
        exact not_lt_of_ge (Real.rpow_le_one hBpos.le (not_lt.mp hle) h1δ.le) h,
      fun h ↦ Real.one_lt_rpow h h1δ⟩
  rw [hrpow_iff, crraJumpClosedFormB_gt_one_iff ht, div_lt_one h1δ]

/-- Exact derivative `HasDerivAt` of `crraJumpClosedFormA δ K T` for `δ < 1` and `t ≤ T`. -/
theorem hasDerivAt_crraJumpClosedFormA {δ K T t : ℝ} (hδ1 : δ < 1) (ht : t ≤ T) :
    HasDerivAt (crraJumpClosedFormA δ K T)
      (K * crraJumpClosedFormA δ K T t -
        (1 - δ) * (crraJumpClosedFormA δ K T t) ^ (δ / (δ - 1))) t := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hδsub : δ - 1 ≠ 0 := (sub_neg.mpr hδ1).ne
  set κ : ℝ := K / (1 - δ)
  set B : ℝ := crraJumpClosedFormB κ T t
  have hBpos : 0 < B := crraJumpClosedFormB_pos ht
  have hAder : HasDerivAt (crraJumpClosedFormA δ K T)
      ((κ * B - 1) * (1 - δ) * B ^ ((1 - δ) - 1)) t := by
    rw [crraJumpClosedFormA_def]
    exact (hasDerivAt_crraJumpClosedFormB κ T t).rpow_const (Or.inl hBpos.ne')
  refine hAder.congr_deriv ?_
  have hexp1 : B ^ ((1 - δ) - 1) * B = B ^ (1 - δ) := by
    rw [← Real.rpow_add_one hBpos.ne', sub_add_cancel]
  have hexp2 : (B ^ (1 - δ)) ^ (δ / (δ - 1)) = B ^ ((1 - δ) - 1) := by
    rw [← Real.rpow_mul hBpos.le]; congr 1; field_simp [hδsub]; ring
  rw [crraJumpClosedFormA_apply, hexp2]
  have hκ : (1 - δ) * κ = K := mul_div_cancel₀ K h1δ
  calc
    (κ * B - 1) * (1 - δ) * B ^ ((1 - δ) - 1) =
        ((1 - δ) * κ) * (B ^ ((1 - δ) - 1) * B) - (1 - δ) * B ^ ((1 - δ) - 1) := by ring
    _ = K * B ^ (1 - δ) - (1 - δ) * B ^ ((1 - δ) - 1) := by rw [hκ, hexp1]

/-- Logarithmic-derivative Bernoulli ODE identity satisfied by `crraJumpClosedFormA δ K T` for
`δ < 1` and `t ≤ T`. -/
theorem deriv_crraJumpClosedFormA_div {δ K T t : ℝ} (hδ1 : δ < 1) (ht : t ≤ T) :
    deriv (crraJumpClosedFormA δ K T) t / crraJumpClosedFormA δ K T t =
      K - (1 - δ) * (crraJumpClosedFormA δ K T t) ^ (1 / (δ - 1)) := by
  have hApos : 0 < crraJumpClosedFormA δ K T t := crraJumpClosedFormA_pos ht
  have hδsub : δ - 1 ≠ 0 := (sub_neg.mpr hδ1).ne
  rw [(hasDerivAt_crraJumpClosedFormA hδ1 ht).deriv]
  have hrpow : (crraJumpClosedFormA δ K T t) ^ (δ / (δ - 1)) =
      (crraJumpClosedFormA δ K T t) ^ (1 / (δ - 1)) * crraJumpClosedFormA δ K T t := by
    rw [← Real.rpow_add_one hApos.ne']; congr 1; field_simp [hδsub]; ring
  rw [hrpow]; field_simp [hApos.ne']

/-- Uniqueness of positive solutions to the CRRA Bernoulli terminal-value ODE on `[a, T]`: any
continuous positive function `A₁` on `[a, T]` solving `A₁'(s) / A₁(s) = K - (1 - δ)
A₁(s)^{1 / (δ - 1)}` on `(a, T)` with `A₁(T) = 1` coincides with `crraJumpClosedFormA δ K T`
throughout `[a, T]`, for all `δ < 1`. -/
theorem crraJumpClosedFormA_unique {δ K a T : ℝ} {A₁ : ℝ → ℝ} (hδ1 : δ < 1)
    (hcont : ContinuousOn A₁ (Set.Icc a T))
    (hdiff : ∀ s ∈ Set.Ioo a T, DifferentiableAt ℝ A₁ s)
    (hode : ∀ s ∈ Set.Ioo a T,
      deriv A₁ s / A₁ s = K - (1 - δ) * (A₁ s) ^ (1 / (δ - 1)))
    (hpos : ∀ s ∈ Set.Icc a T, 0 < A₁ s)
    (hAT : A₁ T = 1) :
    ∀ t ∈ Set.Icc a T, A₁ t = crraJumpClosedFormA δ K T t := by
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hδsub : δ - 1 ≠ 0 := (sub_neg.mpr hδ1).ne
  set κ : ℝ := K / (1 - δ)
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-κ * s) * ((A₁ s) ^ (1 / (1 - δ)) - crraJumpClosedFormB κ T s)
  have hg_cont : ContinuousOn g (Set.Icc a T) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ Real.exp (-κ * s)) (Set.Icc a T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 : ContinuousOn (fun s : ℝ ↦ (A₁ s) ^ (1 / (1 - δ))) (Set.Icc a T) :=
      fun s hs ↦ (hcont s hs).rpow_const (Or.inl (hpos s hs).ne')
    have h3 : ContinuousOn (crraJumpClosedFormB κ T) (Set.Icc a T) :=
      fun s _ ↦ (hasDerivAt_crraJumpClosedFormB κ T s).continuousAt.continuousWithinAt
    exact h1.mul (h2.sub h3)
  have hg_deriv : ∀ s ∈ Set.Ioo a T, HasDerivAt g 0 s := by
    intro s hs
    have hAs_pos : 0 < A₁ s := hpos s (Set.Ioo_subset_Icc_self hs)
    have hB1_d : HasDerivAt (fun τ ↦ (A₁ τ) ^ (1 / (1 - δ)))
        (κ * (A₁ s) ^ (1 / (1 - δ)) - 1) s := by
      refine ((hdiff s hs).hasDerivAt.rpow_const (Or.inl hAs_pos.ne')).congr_deriv ?_
      have hda : deriv A₁ s = A₁ s * (K - (1 - δ) * (A₁ s) ^ (1 / (δ - 1))) := by
        have h0 := hode s hs; rw [div_eq_iff hAs_pos.ne'] at h0; linarith
      have hpow1 : (A₁ s) ^ (1 / (1 - δ) - 1) * A₁ s = (A₁ s) ^ (1 / (1 - δ)) := by
        rw [← Real.rpow_add_one hAs_pos.ne', sub_add_cancel]
      have hpow2 : (A₁ s) ^ (1 / (1 - δ)) * (A₁ s) ^ (1 / (δ - 1)) = 1 := by
        rw [← Real.rpow_add hAs_pos,
          show 1 / (1 - δ) + 1 / (δ - 1) = 0 by field_simp [h1δ, hδsub]; ring, Real.rpow_zero]
      rw [hda]
      calc
        A₁ s * (K - (1 - δ) * (A₁ s) ^ (1 / (δ - 1))) * (1 / (1 - δ)) *
            (A₁ s) ^ (1 / (1 - δ) - 1) =
          1 / (1 - δ) * ((A₁ s) ^ (1 / (1 - δ) - 1) * A₁ s) * K -
            (1 / (1 - δ) * (1 - δ)) *
              (((A₁ s) ^ (1 / (1 - δ) - 1) * A₁ s) * (A₁ s) ^ (1 / (δ - 1))) := by ring
        _ = 1 / (1 - δ) * (A₁ s) ^ (1 / (1 - δ)) * K - 1 * 1 := by
          rw [hpow1, hpow2, one_div_mul_cancel h1δ]
        _ = κ * (A₁ s) ^ (1 / (1 - δ)) - 1 := by simp only [κ]; field_simp [h1δ]
    have hdiff_d : HasDerivAt (fun τ ↦ (A₁ τ) ^ (1 / (1 - δ)) - crraJumpClosedFormB κ T τ)
        (κ * ((A₁ s) ^ (1 / (1 - δ)) - crraJumpClosedFormB κ T s)) s :=
      (hB1_d.sub (hasDerivAt_crraJumpClosedFormB κ T s)).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-κ * τ)) (-κ * Real.exp (-κ * s)) s := by
      have hmul : HasDerivAt (fun τ : ℝ ↦ -κ * τ) (-κ) s := by
        simpa using (hasDerivAt_id' s).const_mul (-κ)
      exact hmul.exp.congr_deriv (by ring)
    exact (hexp_d.mul hdiff_d).congr_deriv (by ring)
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [hAT, crraJumpClosedFormA_terminal]
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_lt
      (hg_cont.mono (Set.Icc_subset_Icc_left ht.1))
      (fun s hs ↦ hg_deriv s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)
    have hgT : g T = 0 := by simp [g, hAT]
    have hgt : g t = 0 := by
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_lt.ne')
      linarith
    have hB_eq : (A₁ t) ^ (1 / (1 - δ)) = crraJumpClosedFormB κ T t := by
      have h0 := (mul_eq_zero.mp hgt).resolve_left (Real.exp_pos _).ne'
      linarith
    rw [crraJumpClosedFormA_apply]
    calc
      A₁ t = ((A₁ t) ^ (1 / (1 - δ))) ^ (1 - δ) := by
        rw [← Real.rpow_mul (hpos t ht).le, one_div_mul_cancel h1δ, Real.rpow_one]
      _ = (crraJumpClosedFormB κ T t) ^ (1 - δ) := by rw [hB_eq]

/-- Exact identification of the `n = 1` demonstration witness `crraDemoA` from `CrraDemo.lean`
with the general closed-form solution `crraJumpClosedFormA (1 / 2) (-1) 1`. -/
theorem crraDemoA_eq_crraJumpClosedFormA {t : ℝ} (ht : t ≤ 1) :
    crraDemoA t = crraJumpClosedFormA (1 / 2) (-1) 1 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · rw [crraDemoA_one, crraJumpClosedFormA_terminal]
  · have hdemo_pos : 0 < crraDemoA t := zero_lt_one.trans (crraDemoA_gt_one ht_lt)
    have hcf_pos : 0 < crraJumpClosedFormA (1 / 2) (-1) 1 t := crraJumpClosedFormA_pos ht
    have hB_eq : crraJumpClosedFormB ((-1 : ℝ) / (1 - 1 / 2)) 1 t =
        (3 * Real.exp (2 * (1 - t)) - 1) / 2 := by
      rw [crraJumpClosedFormB_apply, show (-1 : ℝ) / (1 - 1 / 2) = -2 by norm_num]
      simp only [show (-2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, neg_neg]; ring
    have hcf_sq : (crraJumpClosedFormA (1 / 2) (-1) 1 t) ^ 2 =
        (3 * Real.exp (2 * (1 - t)) - 1) / 2 := by
      have hBpos : 0 < crraJumpClosedFormB ((-1 : ℝ) / (1 - 1 / 2)) 1 t :=
        crraJumpClosedFormB_pos ht
      rw [crraJumpClosedFormA_apply, ← Real.rpow_natCast, ← Real.rpow_mul hBpos.le,
        show (1 - (1 / 2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, hB_eq]
    have hsq : crraDemoA t ^ 2 = (crraJumpClosedFormA (1 / 2) (-1) 1 t) ^ 2 := by
      rw [crraDemoA_sq (by linarith), hcf_sq]
    nlinarith

end ClosedFormODE

/-! ### Unconditional CRRA HJB and verification theorems -/

section UnconditionalCrraVerification

variable {n : ℕ}

/-- Scalar Bernoulli ODE drift coefficient `K = ρ - δ Φ_port(p*)` for the constant-coefficient
CRRA problem with jumps, with CRRA exponent `δ = 1 - γ < 1`, `δ ≠ 0`, volatility vector `σVec`,
and correlation matrix `Σ`. -/
def crraJumpOdeCoeff {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ) (ρ r δ : ℝ)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (pStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ - δ * crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ pStar

theorem crraJumpOdeCoeff_def {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ) (ρ r δ : ℝ)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) :
    crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ = fun pStar ↦
      ρ - δ * crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ pStar := by rfl

@[simp, grind =]
theorem crraJumpOdeCoeff_apply {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ) (ρ r δ : ℝ)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin n → ΩZ → ℝ) (pStar : EuclideanSpace ℝ (Fin n)) :
    crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar =
      ρ - δ * crraJumpPortfolioObj μZ r δ μ lam σVec Sigma ψ pStar := by rfl

private lemma crraJumpOdeCoeff_expand {ΩZ : Type*} [MeasurableSpace ΩZ] (μZ : Measure ΩZ)
    (ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (μ lam σVec : EuclideanSpace ℝ (Fin n))
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (ψ : Fin n → ΩZ → ℝ)
    (pStar : EuclideanSpace ℝ (Fin n)) :
    crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar =
      ρ - δ * (r + ⟪pStar, μ - r • crraJumpOnes n⟫_ℝ +
          (1 / 2 : ℝ) * (δ - 1) *
            ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ) -
        ∑ i : Fin n, lam i * ∫ z, ((1 + pStar i * ψ i z) ^ δ - 1) ∂μZ := by
  rw [crraJumpOdeCoeff_apply, crraJumpPortfolioObj_apply, crraJumpPortfolioDiffObj_apply]
  field_simp [hδ0]; ring

/-- Unconditional classical HJB solution theorem using the exact closed-form solution
`crraJumpClosedFormA`: eliminates the ODE existence hypotheses `A`, `hA`, `hAT`, `hode` with no
threshold restriction on `crraJumpOdeCoeff`, holding for all `δ < 1`, `δ ≠ 0` (covering both
`0 < δ < 1` and `δ < 0`) and any PSD correlation matrix `Σ` over
`crraJumpSolventActionSet lam ψ`. -/
theorem isJumpCtrlHJBSolution_crraJumpClosedForm {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ) (hlam : ∀ i : Fin n, 0 ≤ lam i)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ) :
    IsJumpCtrlHJBSolution (crraJumpMeasure μZ lam) T crraJumpDomain
      (crraJumpSolventActionSet lam ψ) (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ)
      (crraJumpDiscAnsatz ρ
        (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar) T) δ) := by
  set K : ℝ := crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar
  refine isJumpCtrlHJBSolution_crraJumpDiscAnsatz μZ T ρ r hδ0 hδ1 μ lam σVec hSigma ψ
    (crraJumpClosedFormA δ K T) hlam
    (fun t ht ↦ ⟨(hasDerivAt_crraJumpClosedFormA hδ1 ht.2.le).differentiableAt,
      crraJumpClosedFormA_pos ht.2.le⟩)
    crraJumpClosedFormA_terminal pStar hpStar_pos hpStar_solv hfoc hψ_meas hintP hintDeriv
    (fun t ht ↦ ?_)
  rw [deriv_crraJumpClosedFormA_div hδ1 ht.2.le,
    show K = _ from crraJumpOdeCoeff_expand μZ ρ r hδ0 μ lam σVec Sigma ψ pStar]
  ring

/-- Corollary of `isJumpCtrlHJBSolution_crraJumpClosedForm` for zero jump intensity (`lam = 0`),
holding over the full action set `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem isJumpCtrlHJBSolution_crraJumpClosedForm_of_zero_lam {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ < 1)
    (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ)
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ 0 σVec Sigma ψ pStar = 0) :
    IsJumpCtrlHJBSolution (crraJumpMeasure μZ 0) T crraJumpDomain (crraJumpActionSet n)
      (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T) (crraJumpDrift r μ)
      (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ)
      (crraJumpDiscAnsatz ρ
        (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar) T) δ) := by
  set K : ℝ := crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar
  refine isJumpCtrlHJBSolution_crraJumpDiscAnsatz_of_zero_lam μZ T ρ r hδ0 hδ1 μ σVec hSigma ψ
    (crraJumpClosedFormA δ K T)
    (fun t ht ↦ ⟨(hasDerivAt_crraJumpClosedFormA hδ1 ht.2.le).differentiableAt,
      crraJumpClosedFormA_pos ht.2.le⟩)
    crraJumpClosedFormA_terminal pStar hpStar_pos hfoc (fun t ht ↦ ?_)
  rw [deriv_crraJumpClosedFormA_div hδ1 ht.2.le,
    show K = _ from crraJumpOdeCoeff_expand μZ ρ r hδ0 μ 0 σVec Sigma ψ pStar]
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  ring

/-- Unconditional finite-horizon CRRA verification theorem using `crraJumpClosedFormA`:
eliminates the ODE existence hypotheses `A`, `hA`, `hAT`, `hode` with no threshold restriction
on `crraJumpOdeCoeff`, holding for all `δ < 1`, `δ ≠ 0` (covering both `0 < δ < 1` and `δ < 0`)
and any PSD correlation matrix `Σ` over `crraJumpSolventActionSet lam ψ`. -/
theorem crraJump_closedForm_verification_theorem {ΩZ Ω : Type*} [MeasurableSpace ΩZ]
    [MeasurableSpace Ω] {P : Measure Ω} (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ1 : δ < 1) (μ lam σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)} (pStar : EuclideanSpace ℝ (Fin n))
    (hvD : crraJumpDiscAnsatz ρ
      (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar) T) δ ∈ 𝒟)
    (hlam : ∀ i : Fin n, 0 ≤ lam i) (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hpStar_solv : ∀ i : Fin n, 0 < lam i → ∀ z : ΩZ, 0 < 1 + pStar i * ψ i z)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ pStar = 0)
    (hψ_meas : ∀ i : Fin n, 0 < lam i → Measurable (ψ i))
    (hintP : ∀ i : Fin n, 0 < lam i → ∀ q : ℝ, 0 < q → (∀ z : ΩZ, 0 < 1 + q * ψ i z) →
      Integrable (fun z ↦ (1 + q * ψ i z) ^ δ - 1) μZ)
    (hintDeriv : ∀ i : Fin n, 0 < lam i →
      Integrable (fun z ↦ ψ i z * (1 + pStar i * ψ i z) ^ (δ - 1)) μZ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin 1)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ lam) T crraJumpDomain
      (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption
        (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar) T) δ s, pStar))
      t x) :
    let A := crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar) T
    crraJumpReward P T ρ δ (fun s ω ↦ XHat s ω 0)
        (fun s _ ↦ crraJumpOptimalConsumption A δ s) t = crraJumpValueAnsatz A δ t (x 0) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Ω → ℝ)
        (π : ℝ → Ω → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleJumpControl P (crraJumpMeasure μZ lam) T crraJumpDomain
        (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) X
        (fun s ω ↦ (c s ω, π s ω)) t x →
      crraJumpReward P T ρ δ (fun s ω ↦ X s ω 0) c t ≤ crraJumpValueAnsatz A δ t (x 0)) ∧
    crraJumpValueAnsatz A δ t (x 0) = Real.exp (ρ * t) *
      jumpCtrlValueFunction P (crraJumpMeasure μZ lam) T crraJumpDomain
        (crraJumpSolventActionSet lam ψ) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) t x := by
  set K : ℝ := crraJumpOdeCoeff μZ ρ r δ μ lam σVec Sigma ψ pStar
  refine crraJump_verification_theorem μZ T ρ r hδ0 hδ1 μ lam σVec hSigma ψ
    (crraJumpClosedFormA δ K T) hvD hlam
    (fun s hs ↦ ⟨(hasDerivAt_crraJumpClosedFormA hδ1 hs.2.le).differentiableAt,
      crraJumpClosedFormA_pos hs.2.le⟩)
    crraJumpClosedFormA_terminal pStar hpStar_pos hpStar_solv hfoc hψ_meas hintP hintDeriv
    (fun s hs ↦ ?_) ht hAdmHat
  rw [deriv_crraJumpClosedFormA_div hδ1 hs.2.le,
    show K = _ from crraJumpOdeCoeff_expand μZ ρ r hδ0 μ lam σVec Sigma ψ pStar]
  ring

/-- Corollary of `crraJump_closedForm_verification_theorem` for zero jump intensity (`lam = 0`),
holding over the full action set `crraJumpActionSet n = ℝ₊^{n+1}`. -/
theorem crraJump_closedForm_verification_theorem_of_zero_lam {ΩZ Ω : Type*} [MeasurableSpace ΩZ]
    [MeasurableSpace Ω] {P : Measure Ω} (μZ : Measure ΩZ) (T ρ r : ℝ) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ1 : δ < 1) (μ σVec : EuclideanSpace ℝ (Fin n)) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) (ψ : Fin n → ΩZ → ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)} (pStar : EuclideanSpace ℝ (Fin n))
    (hvD : crraJumpDiscAnsatz ρ
      (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar) T) δ ∈ 𝒟)
    (hpStar_pos : ∀ i : Fin n, 0 < pStar i)
    (hfoc : crraJumpPortfolioFocVec μZ r δ μ 0 σVec Sigma ψ pStar = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin 1)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) T crraJumpDomain
      (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
      (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption
        (crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar) T) δ s, pStar))
      t x) :
    let A := crraJumpClosedFormA δ (crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar) T
    crraJumpReward P T ρ δ (fun s ω ↦ XHat s ω 0)
        (fun s _ ↦ crraJumpOptimalConsumption A δ s) t = crraJumpValueAnsatz A δ t (x 0) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Ω → ℝ)
        (π : ℝ → Ω → EuclideanSpace ℝ (Fin n)),
      IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) T crraJumpDomain
        (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) X
        (fun s ω ↦ (c s ω, π s ω)) t x →
      crraJumpReward P T ρ δ (fun s ω ↦ X s ω 0) c t ≤ crraJumpValueAnsatz A δ t (x 0)) ∧
    crraJumpValueAnsatz A δ t (x 0) = Real.exp (ρ * t) *
      jumpCtrlValueFunction P (crraJumpMeasure μZ 0) T crraJumpDomain
        (crraJumpActionSet n) 𝒟 (crraJumpRunReward ρ δ) (crraJumpTermReward ρ δ T)
        (crraJumpDrift r μ) (crraJumpVol σVec Sigma) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) t x := by
  set K : ℝ := crraJumpOdeCoeff μZ ρ r δ μ 0 σVec Sigma ψ pStar
  refine crraJump_verification_theorem_of_zero_lam μZ T ρ r hδ0 hδ1 μ σVec hSigma ψ
    (crraJumpClosedFormA δ K T) hvD
    (fun s hs ↦ ⟨(hasDerivAt_crraJumpClosedFormA hδ1 hs.2.le).differentiableAt,
      crraJumpClosedFormA_pos hs.2.le⟩)
    crraJumpClosedFormA_terminal pStar hpStar_pos hfoc (fun s hs ↦ ?_) ht hAdmHat
  rw [deriv_crraJumpClosedFormA_div hδ1 hs.2.le,
    show K = _ from crraJumpOdeCoeff_expand μZ ρ r hδ0 μ 0 σVec Sigma ψ pStar]
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  ring

end UnconditionalCrraVerification

/-! ### One-dimensional portfolio FOC existence and uniqueness -/

section OneDimPortfolioFoc

private lemma crraJumpPortfolioFocVec_oneDim_eval {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r δ : ℝ) (μ lam σVec : EuclideanSpace ℝ (Fin 1))
    (Sigma : Matrix (Fin 1) (Fin 1) ℝ) (ψ : Fin 1 → ΩZ → ℝ) (q : ℝ) :
    crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![q]) 0 =
      (μ 0 - r) + (δ - 1) * ((σVec 0) ^ 2 * Sigma 0 0) * q +
        lam 0 * ∫ z, ψ 0 z * (1 + q * ψ 0 z) ^ (δ - 1) ∂μZ := by
  rw [crraJumpPortfolioFocVec_apply]
  have hmat : crraJumpMatVec (crraJumpCovMatrix σVec Sigma) (WithLp.toLp 2 ![q]) 0 =
      (σVec 0) ^ 2 * Sigma 0 0 * q := by
    simp [crraJumpMatVec_apply, crraJumpCovMatrix_mulVec, sq]
    ring
  rw [hmat]; simp only [Matrix.cons_val_zero]; ring

private lemma crraJumpFocIntegrand_antitone {δ a q₁ q₂ : ℝ} (hδ1 : δ < 1) (hq : q₁ < q₂)
    (h1 : 0 < 1 + q₁ * a) (h2 : 0 < 1 + q₂ * a) :
    a * (1 + q₂ * a) ^ (δ - 1) ≤ a * (1 + q₁ * a) ^ (δ - 1) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · exact (mul_lt_mul_of_neg_left
      (Real.rpow_lt_rpow_of_neg h2 (by nlinarith) (sub_neg.mpr hδ1)) ha_neg).le
  · simp
  · exact (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg h1 (by nlinarith) (sub_neg.mpr hδ1)) ha_pos).le

/-- Existence and uniqueness of a solution `p ∈ (0, R)` (for any `R > 0`) to the one-dimensional
CRRA jump-portfolio first-order condition `crraJumpPortfolioFocVec ... (WithLp.toLp 2 ![p]) = 0`
for all `δ < 1` (covering both `0 < δ < 1` and `δ < 0`), under nonzero volatility `σVec 0 ≠ 0`,
positive correlation `Sigma 0 0 > 0`, dominated integrability, and opposite boundary signs at `0`
and `R`. -/
theorem exists_unique_crraJumpPortfolioFoc_oneDim {ΩZ : Type*} [MeasurableSpace ΩZ]
    (μZ : Measure ΩZ) (r : ℝ) {δ : ℝ} (hδ1 : δ < 1)
    (μ lam σVec : EuclideanSpace ℝ (Fin 1)) (Sigma : Matrix (Fin 1) (Fin 1) ℝ)
    (ψ : Fin 1 → ΩZ → ℝ) (hlam : 0 ≤ lam 0) (hσ : σVec 0 ≠ 0) (hSigma : 0 < Sigma 0 0)
    (R : ℝ) (hR : 0 < R) (hψ_meas : Measurable (ψ 0))
    (hψ_pos : ∀ q ∈ Set.Icc (0 : ℝ) R, ∀ z : ΩZ, 0 < 1 + q * ψ 0 z)
    (bound : ΩZ → ℝ) (hbound_int : Integrable bound μZ)
    (hbound : ∀ q ∈ Set.Icc (0 : ℝ) R, ∀ z : ΩZ,
      ‖ψ 0 z * (1 + q * ψ 0 z) ^ (δ - 1)‖ ≤ bound z)
    (h0 : 0 < crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ 0 0)
    (hR_neg : crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![R]) 0 < 0) :
    ∃! p : ℝ, p ∈ Set.Ioo (0 : ℝ) R ∧
      crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![p]) = 0 := by
  let F : ℝ → ΩZ → ℝ := fun q z ↦ ψ 0 z * (1 + q * ψ 0 z) ^ (δ - 1)
  let f : ℝ → ℝ :=
    fun q ↦ crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![q]) 0
  have hF_meas : ∀ q : ℝ, Measurable (F q) := fun q ↦
    hψ_meas.mul ((measurable_const.add (measurable_const.mul hψ_meas)).pow_const (δ - 1))
  have hF_int : ∀ q ∈ Set.Icc (0 : ℝ) R, Integrable (F q) μZ := fun q hq ↦
    hbound_int.mono' (hF_meas q).aestronglyMeasurable (.of_forall (hbound q hq))
  have hint_cont : ContinuousOn (fun q : ℝ ↦ ∫ z, F q z ∂μZ) (Set.Icc (0 : ℝ) R) := by
    refine continuousOn_of_dominated (bound := bound)
      (fun q _ ↦ (hF_meas q).aestronglyMeasurable)
      (fun q hq ↦ .of_forall (hbound q hq)) hbound_int (.of_forall fun z q hq ↦ ?_)
    have hlin : ContinuousAt (fun x : ℝ ↦ 1 + x * ψ 0 z) q :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact (continuousAt_const.mul
      (hlin.rpow_const (Or.inl (hψ_pos q hq z).ne'))).continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) R) := by
    rw [show f = fun q : ℝ ↦ (μ 0 - r) + (δ - 1) * ((σVec 0) ^ 2 * Sigma 0 0) * q +
        lam 0 * ∫ z, F q z ∂μZ from
      funext fun q ↦ crraJumpPortfolioFocVec_oneDim_eval μZ r δ μ lam σVec Sigma ψ q]
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.add
      (continuousOn_const.mul hint_cont)
  have hf0 : 0 < f 0 := by
    have hzero : (WithLp.toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i; fin_cases i; simp
    change 0 < crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![0]) 0
    rwa [hzero]
  have hanti : StrictAntiOn f (Set.Icc (0 : ℝ) R) := by
    intro q₁ hq₁ q₂ hq₂ hlt
    dsimp only [f]
    rw [crraJumpPortfolioFocVec_oneDim_eval, crraJumpPortfolioFocVec_oneDim_eval]
    have hcoef : (δ - 1) * ((σVec 0) ^ 2 * Sigma 0 0) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hδ1) (mul_pos (sq_pos_of_ne_zero hσ) hSigma)
    have hint_le : (∫ z, F q₂ z ∂μZ) ≤ ∫ z, F q₁ z ∂μZ :=
      integral_mono (hF_int q₂ hq₂) (hF_int q₁ hq₁) fun z ↦
        crraJumpFocIntegrand_antitone hδ1 hlt (hψ_pos q₁ hq₁ z) (hψ_pos q₂ hq₂ z)
    have hlam_le := mul_le_mul_of_nonneg_left hint_le hlam
    nlinarith
  obtain ⟨p, hp_icc, hfp⟩ := intermediate_value_Icc' hR.le hf_cont ⟨hR_neg.le, hf0.le⟩
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) R := by
    refine ⟨lt_of_le_of_ne hp_icc.1 ?_, lt_of_le_of_ne hp_icc.2 ?_⟩ <;>
      · intro hpeq; subst hpeq; linarith
  have hfoc_iff : ∀ q : ℝ,
      crraJumpPortfolioFocVec μZ r δ μ lam σVec Sigma ψ (WithLp.toLp 2 ![q]) = 0 ↔ f q = 0 :=
    fun q ↦ ⟨fun h ↦ by dsimp only [f]; rw [h]; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩
  refine ⟨p, ⟨hp_ioo, (hfoc_iff p).2 hfp⟩, fun q ⟨hq_ioo, hq_foc⟩ ↦ ?_⟩
  exact hanti.injOn (Set.Ioo_subset_Icc_self hq_ioo) hp_icc
    (((hfoc_iff q).1 hq_foc).trans hfp.symm)

end OneDimPortfolioFoc

/-! ### Unconditional non-degenerate `δ < 0` joint-hypothesis witnesses -/

section JointWitnesses

private lemma crraJumpClosedFormB_lt_one_of_gt {κ T t : ℝ} (hκ : 1 < κ) (ht : t < T) :
    crraJumpClosedFormB κ T t < 1 := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans hκ).ne'
  rw [crraJumpClosedFormB_apply]
  simp only [hκ0, ↓reduceIte]
  have hfrac : 0 < (1 - Real.exp (-κ * (T - t))) / κ :=
    one_sub_exp_div_pos hκ0 (sub_pos.mpr ht)
  have hfact :
      Real.exp (-κ * (T - t)) + (1 - Real.exp (-κ * (T - t))) / κ - 1 =
        ((1 - Real.exp (-κ * (T - t))) / κ) * (1 - κ) := by
    field_simp [hκ0]; ring
  linarith [mul_neg_of_pos_of_neg hfrac (sub_neg.mpr hκ)]

private lemma crraJumpClosedFormA_lt_one_of_gt {δ K T t : ℝ} (hδ1 : δ < 1) (hK : 1 - δ < K)
    (ht : t < T) : crraJumpClosedFormA δ K T t < 1 := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hB_pos : 0 ≤ crraJumpClosedFormB (K / (1 - δ)) T t := (crraJumpClosedFormB_pos ht.le).le
  have hB_lt : crraJumpClosedFormB (K / (1 - δ)) T t < 1 :=
    crraJumpClosedFormB_lt_one_of_gt ((one_lt_div h1δ).2 hK) ht
  rw [crraJumpClosedFormA_apply]
  exact Real.rpow_lt_one hB_pos hB_lt h1δ

/-- Unconditional (`0`-binder) non-degenerate `n = 2`, `δ = -1 < 0` (RRA `γ = 2`) HJB witness
instantiating `isJumpCtrlHJBSolution_crraJumpClosedForm` with nonzero volatility `σVec = ![1, 1]`,
`Σ = I₂`, active jump channels `λ = ![1, 1]`, Dirac log-jump measure `Measure.dirac (log 2)`,
and Bernoulli drift `K = 11 / 2 ≥ 2 = 1 - δ`. -/
theorem crraJumpClosedForm_n2_negDelta_hjb_witness :
    let μZ : Measure ℝ := Measure.dirac (Real.log 2)
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 7 / 4]
    let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let σVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ψ : Fin 2 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let K : ℝ := crraJumpOdeCoeff μZ 3 0 (-1) μ lam σVec Sigma ψ pStar
    σVec ≠ 0 ∧ (∀ i : Fin 2, 0 < lam i) ∧ K = 11 / 2 ∧
    1 - (-1 : ℝ) ≤ K ∧
    (∀ t < (1 : ℝ), crraJumpClosedFormA (-1) K 1 t < 1) ∧
    IsJumpCtrlHJBSolution (crraJumpMeasure μZ lam) 1 crraJumpDomain
      (crraJumpSolventActionSet lam ψ) (crraJumpRunReward 3 (-1))
      (crraJumpTermReward 3 (-1) 1) (crraJumpDrift 0 μ) (crraJumpVol σVec Sigma)
      (fun _ _ _ ↦ 1) (crraJumpAmp ψ)
      (crraJumpDiscAnsatz 3 (crraJumpClosedFormA (-1) K 1) (-1)) := by
  intro μZ μ lam σVec Sigma ψ pStar K
  have hσ_ne : σVec ≠ 0 := by
    intro h0
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [σVec] at heq
  have hlam_pos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hp_pos : ∀ i : Fin 2, 0 < pStar i := fun i ↦ by fin_cases i <;> norm_num [pStar]
  have hp_solv : ∀ i : Fin 2, 0 < lam i → ∀ z : ℝ, 0 < 1 + pStar i * ψ i z := by
    intro i _ z
    have hpi : pStar i = 1 := by fin_cases i <;> rfl
    simp [ψ, hpi, Real.exp_pos]
  have hexp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hK : K = 11 / 2 := by
    dsimp only [K]
    rw [crraJumpOdeCoeff_expand μZ 3 0 (by norm_num : (-1 : ℝ) ≠ 0) μ lam σVec Sigma ψ pStar]
    have hinner1 : ⟪pStar, μ - (0 : ℝ) • crraJumpOnes 2⟫_ℝ = 7 / 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, pStar, μ]; norm_num
    have hinner2 : ⟪pStar, crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar⟫_ℝ = 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, crraJumpMatVec_apply, crraJumpCovMatrix_mulVec,
        pStar, σVec, Sigma]; norm_num
    have hjmp : ∀ i : Fin 2,
        (∫ z, ((1 + pStar i * ψ i z) ^ (-1 : ℝ) - 1) ∂μZ) = -(1 / 2 : ℝ) := fun i ↦ by
      rw [integral_dirac]
      have hpi : pStar i = 1 := by fin_cases i <;> rfl
      simp only [ψ, hpi, one_mul, hexp_log2, add_sub_cancel]
      norm_num
    rw [hinner1, hinner2, Fin.sum_univ_two, hjmp 0, hjmp 1]
    have hlam0 : lam 0 = 1 := rfl
    have hlam1 : lam 1 = 1 := rfl
    rw [hlam0, hlam1]
    norm_num
  have hfoc : crraJumpPortfolioFocVec μZ 0 (-1) μ lam σVec Sigma ψ pStar = 0 := by
    ext i
    rw [crraJumpPortfolioFocVec_apply]
    have hmat : crraJumpMatVec (crraJumpCovMatrix σVec Sigma) pStar i = 1 := by
      fin_cases i <;> simp [crraJumpMatVec_apply, crraJumpCovMatrix_mulVec, pStar, σVec, Sigma]
    have hjmp : (∫ z, ψ i z * (1 + pStar i * ψ i z) ^ (-1 - 1 : ℝ) ∂μZ) = 1 / 4 := by
      rw [integral_dirac]
      have hpi : pStar i = 1 := by fin_cases i <;> rfl
      simp only [ψ, hpi, one_mul, hexp_log2, add_sub_cancel]
      norm_num
    rw [hmat, hjmp]
    fin_cases i <;> · simp [μ, lam]; norm_num
  have hhjb := isJumpCtrlHJBSolution_crraJumpClosedForm μZ 1 3 0 (by norm_num) (by norm_num)
    μ lam σVec Matrix.PosSemidef.one ψ (fun i ↦ (hlam_pos i).le) pStar hp_pos hp_solv hfoc
    (fun _ _ ↦ by fun_prop) (fun _ _ _ _ _ ↦ integrable_dirac eNorm_lt_top)
    (fun _ _ ↦ integrable_dirac eNorm_lt_top)
  refine ⟨hσ_ne, hlam_pos, hK, by linarith, fun t ht ↦ ?_, hhjb⟩
  exact crraJumpClosedFormA_lt_one_of_gt (by norm_num) (by linarith) ht

/-- Unconditional (`0`-binder) non-degenerate `n = 1`, `δ = -1 < 0` portfolio FOC root existence
and uniqueness witness on `(0, 2)` (with unique root `p = 1`), instantiating
`exists_unique_crraJumpPortfolioFoc_oneDim`. -/
theorem exists_unique_crraJumpPortfolioFoc_oneDim_witness :
    let μZ : Measure ℝ := Measure.dirac (Real.log 2)
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![7 / 4]
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Sigma : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ψ : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    σVec ≠ 0 ∧ 0 < Sigma 0 0 ∧ 0 < lam 0 ∧
    ((1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      crraJumpPortfolioFocVec μZ 0 (-1) μ lam σVec Sigma ψ (WithLp.toLp 2 ![1]) = 0) ∧
    (∃! p : ℝ, p ∈ Set.Ioo (0 : ℝ) 2 ∧
      crraJumpPortfolioFocVec μZ 0 (-1) μ lam σVec Sigma ψ (WithLp.toLp 2 ![p]) = 0) := by
  intro μZ μ lam σVec Sigma ψ
  have hσ_ne : σVec ≠ 0 := by
    intro h0
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [σVec] at heq
  have hSigma_pos : 0 < Sigma 0 0 := by norm_num [Sigma]
  have hlam_pos : 0 < lam 0 := by norm_num [lam]
  have hσ0 : σVec 0 ≠ 0 := by norm_num [σVec]
  let z₀ : Set.Ici (0 : ℝ) := ⟨Real.log 2, Real.log_nonneg (by norm_num)⟩
  let μZ' : Measure (Set.Ici (0 : ℝ)) := Measure.dirac z₀
  let ψ' : Fin 1 → Set.Ici (0 : ℝ) → ℝ := fun _ z ↦ Real.exp (z : ℝ) - 1
  have hfoc_eq : ∀ q : ℝ,
      crraJumpPortfolioFocVec μZ 0 (-1) μ lam σVec Sigma ψ (WithLp.toLp 2 ![q]) =
        crraJumpPortfolioFocVec μZ' 0 (-1) μ lam σVec Sigma ψ' (WithLp.toLp 2 ![q]) := fun q ↦ by
    ext i; obtain rfl := Fin.eq_zero i
    rw [crraJumpPortfolioFocVec_oneDim_eval, crraJumpPortfolioFocVec_oneDim_eval,
      integral_dirac, integral_dirac]
  have hexp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hψ'_nonneg : ∀ z : Set.Ici (0 : ℝ), 0 ≤ ψ' 0 z := fun z ↦
    sub_nonneg.mpr (Real.one_le_exp z.2)
  have hψ'_pos : ∀ q ∈ Set.Icc (0 : ℝ) 2, ∀ z : Set.Ici (0 : ℝ), 0 < 1 + q * ψ' 0 z :=
    fun q hq z ↦ by linarith [mul_nonneg hq.1 (hψ'_nonneg z)]
  have hbound : ∀ q ∈ Set.Icc (0 : ℝ) 2, ∀ z : Set.Ici (0 : ℝ),
      ‖ψ' 0 z * (1 + q * ψ' 0 z) ^ (-1 - 1 : ℝ)‖ ≤ ψ' 0 z := fun q hq z ↦ by
    have hbase : 1 ≤ 1 + q * ψ' 0 z := by linarith [mul_nonneg hq.1 (hψ'_nonneg z)]
    have hrpow_pos : 0 < (1 + q * ψ' 0 z) ^ (-1 - 1 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hrpow_le : (1 + q * ψ' 0 z) ^ (-1 - 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
    have hprod_nonneg : 0 ≤ ψ' 0 z * (1 + q * ψ' 0 z) ^ (-1 - 1 : ℝ) :=
      mul_nonneg (hψ'_nonneg z) hrpow_pos.le
    rw [Real.norm_of_nonneg hprod_nonneg]
    exact mul_le_of_le_one_right (hψ'_nonneg z) hrpow_le
  have h0_pos : 0 < crraJumpPortfolioFocVec μZ' 0 (-1) μ lam σVec Sigma ψ' 0 0 := by
    have hzero : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![0] := by
      ext i; fin_cases i; simp
    rw [hzero, crraJumpPortfolioFocVec_oneDim_eval, integral_dirac]
    simp [ψ', z₀, hexp_log2, μ, lam]; norm_num
  have h2_neg :
      crraJumpPortfolioFocVec μZ' 0 (-1) μ lam σVec Sigma ψ' (WithLp.toLp 2 ![2]) 0 < 0 := by
    rw [crraJumpPortfolioFocVec_oneDim_eval, integral_dirac]
    simp [ψ', z₀, hexp_log2, μ, lam, σVec, Sigma]; norm_num
  have huniq' := exists_unique_crraJumpPortfolioFoc_oneDim μZ' 0 (by norm_num : (-1 : ℝ) < 1)
    μ lam σVec Sigma ψ' hlam_pos.le hσ0 hSigma_pos 2 (by norm_num)
    ((Real.continuous_exp.comp continuous_subtype_val).sub continuous_const).measurable
    hψ'_pos (fun z ↦ ψ' 0 z) (integrable_dirac eNorm_lt_top) hbound h0_pos h2_neg
  have h1_foc : crraJumpPortfolioFocVec μZ 0 (-1) μ lam σVec Sigma ψ (WithLp.toLp 2 ![1]) = 0 := by
    ext i; obtain rfl := Fin.eq_zero i
    rw [crraJumpPortfolioFocVec_oneDim_eval, integral_dirac]
    simp [ψ, hexp_log2, μ, lam, σVec, Sigma]; norm_num
  refine ⟨hσ_ne, hSigma_pos, hlam_pos, ⟨by norm_num, h1_foc⟩, ?_⟩
  simpa [hfoc_eq] using huniq'

/-- Unconditional (`0`-binder) non-degenerate `δ = -1 < 0`, `lam = 0`, `K = 3 ≥ 2 = 1 - δ`
verification witness on the full `C²` test class `𝒟`, where `A(t) = B(3 / 2, 1, t)^2 < 1` and
`c*(t) = 1 / B(3 / 2, 1, t) > 1` on `[0, 1)`, instantiating
`crraJump_closedForm_verification_theorem_of_zero_lam`. -/
theorem crraJumpClosedForm_negDelta_verification_witness :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure Unit := Measure.dirac ()
    let μZ : Measure ℝ := Measure.dirac (0 : ℝ)
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let ψ : Fin 1 → ℝ → ℝ := fun _ z ↦ Real.exp z - 1
    let pStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let K : ℝ := crraJumpOdeCoeff μZ 3 0 (-1) μ 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) ψ pStar
    let A : ℝ → ℝ := crraJumpClosedFormA (-1) K 1
    let YHat : ℝ → ℝ := fun s ↦ Real.exp (-(3 / 2) * s) *
      (crraJumpClosedFormB (3 / 2) 1 s / crraJumpClosedFormB (3 / 2) 1 0)
    let XHat : ℝ → Unit → EuclideanSpace ℝ (Fin 1) := fun s _ ↦ YHat s • e₀
    let cHat : ℝ → Unit → ℝ := fun s _ ↦ crraJumpOptimalConsumption A (-1) s
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {w | ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ crraJumpDomain, ContDiffAt ℝ 2 w p}
    K = 3 ∧ 1 - (-1 : ℝ) ≤ K ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      A t < 1 ∧ 1 < crraJumpOptimalConsumption A (-1) t) ∧
    crraJumpDiscAnsatz 3 A (-1) ∈ 𝒟 ∧
    IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
      (crraJumpRunReward 3 (-1)) (crraJumpTermReward 3 (-1) 1) (crraJumpDrift 0 μ)
      (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (crraJumpOptimalConsumption A (-1) s, pStar)) 0 e₀ ∧
    crraJumpReward P 1 3 (-1) (fun s ω ↦ XHat s ω 0) cHat 0 =
      crraJumpValueAnsatz A (-1) 0 1 ∧
    (∀ (X : ℝ → Unit → EuclideanSpace ℝ (Fin 1)) (c : ℝ → Unit → ℝ)
        (π : ℝ → Unit → EuclideanSpace ℝ (Fin 1)),
      IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
        (crraJumpRunReward 3 (-1)) (crraJumpTermReward 3 (-1) 1) (crraJumpDrift 0 μ)
        (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) X (fun s ω ↦ (c s ω, π s ω)) 0 e₀ →
      crraJumpReward P 1 3 (-1) (fun s ω ↦ X s ω 0) c 0 ≤ crraJumpValueAnsatz A (-1) 0 1) ∧
    crraJumpValueAnsatz A (-1) 0 1 =
      jumpCtrlValueFunction P (crraJumpMeasure μZ 0) 1 crraJumpDomain (crraJumpActionSet 1) 𝒟
        (crraJumpRunReward 3 (-1)) (crraJumpTermReward 3 (-1) 1) (crraJumpDrift 0 μ)
        (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) 0 e₀ := by
  intro e₀ P μZ μ ψ pStar K A YHat XHat cHat 𝒟
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hμ_zero : μ = 0 := by ext i; fin_cases i; simp [μ]
  have hK : K = 3 := by
    dsimp only [K]
    rw [crraJumpOdeCoeff_expand μZ 3 0 (by norm_num : (-1 : ℝ) ≠ 0) μ 0 0 0 ψ pStar, hμ_zero]
    simp [PiLp.inner_apply, crraJumpMatVec_apply]
  have hB_formula : ∀ s : ℝ, crraJumpClosedFormB (3 / 2) 1 s =
      (2 + Real.exp (-(3 / 2) * (1 - s))) / 3 := fun s ↦ by
    rw [crraJumpClosedFormB_apply]
    simp only [show (3 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  have hB_pos_all : ∀ s : ℝ, 0 < crraJumpClosedFormB (3 / 2) 1 s := fun s ↦ by
    rw [hB_formula s]
    linarith [Real.exp_pos (-(3 / 2) * (1 - s))]
  have hA_eq_Bsq : ∀ s : ℝ, A s = (crraJumpClosedFormB (3 / 2) 1 s) ^ 2 := fun s ↦ by
    dsimp only [A]
    rw [hK, crraJumpClosedFormA_apply, show (3 : ℝ) / (1 - (-1 : ℝ)) = 3 / 2 by norm_num,
      show (1 - (-1 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hc_eq_inv : ∀ s : ℝ,
      crraJumpOptimalConsumption A (-1) s = (crraJumpClosedFormB (3 / 2) 1 s)⁻¹ := fun s ↦ by
    rw [crraJumpOptimalConsumption_apply, hA_eq_Bsq s, ← Real.rpow_natCast,
      ← Real.rpow_mul (hB_pos_all s).le,
      show (2 : ℕ) * (1 / ((-1 : ℝ) - 1)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hA_bounds : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      A t < 1 ∧ 1 < crraJumpOptimalConsumption A (-1) t := fun t ht ↦ by
    have hAlt : A t < 1 := by
      dsimp only [A]
      rw [hK]
      exact crraJumpClosedFormA_lt_one_of_gt (by norm_num) (by norm_num) ht.2
    have hBlt : crraJumpClosedFormB (3 / 2) 1 t < 1 :=
      crraJumpClosedFormB_lt_one_of_gt (by norm_num) ht.2
    refine ⟨hAlt, ?_⟩
    rw [hc_eq_inv t, one_lt_inv₀ (hB_pos_all t)]
    exact hBlt
  have hB_contDiff : ContDiff ℝ 2 (crraJumpClosedFormB (3 / 2) 1) := by
    rw [show crraJumpClosedFormB (3 / 2) 1 = fun s ↦ (2 + Real.exp (-(3 / 2) * (1 - s))) / 3 from
      funext hB_formula]
    exact (contDiff_const.add
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).exp)).div_const 3
  have hvD : crraJumpDiscAnsatz 3 A (-1) ∈ 𝒟 := fun ⟨t, q⟩ ⟨_, hq⟩ ↦ by
    rw [mem_crraJumpDomain_iff] at hq
    rw [crraJumpDiscAnsatz_def]
    simp_rw [crraJumpValueAnsatz_apply]
    have hexp : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-3 * p.1))
        (t, q) := (contDiff_const.mul contDiff_fst).exp.contDiffAt
    have hA_cd : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A p.1) (t, q) := by
      have hA_fun : A = fun s ↦ (crraJumpClosedFormB (3 / 2) 1 s) ^ 2 := funext hA_eq_Bsq
      rw [hA_fun]
      exact (hB_contDiff.pow 2).contDiffAt.comp (t, q) contDiffAt_fst
    have hpow : ContDiffAt ℝ 2
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.2 0) ^ (-1 : ℝ) / (-1 : ℝ)) (t, q) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp (t, q)
        contDiffAt_snd).rpow_const_of_ne (show q 0 ≠ 0 from hq.ne')).div_const _
    exact hexp.mul (hA_cd.mul hpow)
  have hy_pos : ∀ s : ℝ, 0 < YHat s := fun s ↦
    mul_pos (Real.exp_pos _) (div_pos (hB_pos_all s) (hB_pos_all 0))
  have hy_0 : YHat 0 = 1 := by
    dsimp only [YHat]
    rw [mul_zero, Real.exp_zero, one_mul, div_self (hB_pos_all 0).ne']
  have hy_deriv : ∀ s : ℝ, HasDerivAt YHat (-cHat s () * YHat s) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(3 / 2) * τ))
        (-(3 / 2) * Real.exp (-(3 / 2) * s)) s := by
      have hmul : HasDerivAt (fun τ : ℝ ↦ -(3 / 2) * τ) (-(3 / 2)) s := by
        simpa using (hasDerivAt_id' s).const_mul (-(3 / 2))
      exact hmul.exp.congr_deriv (by ring)
    have hB_div : HasDerivAt
        (fun τ : ℝ ↦ crraJumpClosedFormB (3 / 2) 1 τ / crraJumpClosedFormB (3 / 2) 1 0)
        (((3 / 2) * crraJumpClosedFormB (3 / 2) 1 s - 1) / crraJumpClosedFormB (3 / 2) 1 0) s :=
      (hasDerivAt_crraJumpClosedFormB (3 / 2) 1 s).div_const _
    refine (hexp.mul hB_div).congr_deriv ?_
    dsimp only [cHat, YHat]
    rw [hc_eq_inv s]
    have hBs0 := (hB_pos_all s).ne'
    have hB00 := (hB_pos_all 0).ne'
    field_simp [hBs0, hB00]
    ring
  have hc_cont : Continuous (fun s : ℝ ↦ cHat s ()) := by
    rw [show (fun s : ℝ ↦ cHat s ()) = fun s ↦ (crraJumpClosedFormB (3 / 2) 1 s)⁻¹ from
      funext hc_eq_inv]
    exact hB_contDiff.continuous.inv₀ fun s ↦ (hB_pos_all s).ne'
  have hY_cont : Continuous YHat := continuous_iff_continuousAt.2 fun s ↦ (hy_deriv s).continuousAt
  have hc_pos : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < cHat s () := fun s _ ↦ by
    dsimp only [cHat]; rw [hc_eq_inv s]; exact inv_pos.mpr (hB_pos_all s)
  have hp_pos : ∀ i : Fin 1, 0 < pStar i := fun i ↦ by fin_cases i; norm_num [pStar]
  have hmeas0 : crraJumpMeasure μZ (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
    crraJumpMeasure_zero μZ
  have hdrift : ∀ s : ℝ, crraJumpDrift 0 μ s (XHat s ()) (cHat s (), pStar) =
      (-cHat s () * YHat s) • e₀ := fun s ↦ by
    rw [crraJumpDrift_apply, hμ_zero]
    simp [XHat, e₀]
  have hdyn : SolvesJumpDiffusionDynkin P (crraJumpMeasure μZ 0) 1 crraJumpDomain
      (crraJumpActionSet 1) 𝒟 (crraJumpDrift 0 μ)
      (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat (fun s _ ↦ (cHat s (), pStar)) 0 e₀ := by
    have hX_pos : ∀ s : ℝ, XHat s () ∈ crraJumpDomain := fun s ↦
      mem_crraJumpDomain_iff.2 (by
        dsimp only [XHat]
        rw [PiLp.smul_apply, smul_eq_mul, he₀0, mul_one]
        exact hy_pos s)
    refine (solvesJumpDiffusionDynkin_iff ..).2
      ⟨.of_forall fun _ ↦ by simp only [XHat, hy_0, one_smul],
      .of_forall fun _ s hs ↦ ⟨hX_pos s, mem_crraJumpActionSet_iff.2 ⟨hc_pos s hs, hp_pos⟩⟩,
      .of_forall fun _ ↦ hX_pos 1, fun w hw ↦ ?_⟩
    let vVec : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ ((1 : ℝ), (-cHat s () * YHat s) • e₀)
    have hgen_formula : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        jumpCtrlGenerator (crraJumpMeasure μZ 0) (crraJumpDrift 0 μ)
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar) =
        fderiv ℝ w (s, XHat s ()) (vVec s) := fun s hs ↦ by
      have hdiff : DifferentiableAt ℝ w (s, XHat s ()) :=
        (hw (s, XHat s ()) ⟨hs, hX_pos s⟩).differentiableAt (by decide)
      have hdt : jumpCtrlTimeDeriv w s (XHat s ()) = fderiv ℝ w (s, XHat s ()) ((1 : ℝ), 0) := by
        rw [jumpCtrlTimeDeriv_apply, ← fderiv_apply_one_eq_deriv, TauCeti.fderiv_slice_left hdiff]
        rfl
      have hgrad : ⟪crraJumpDrift 0 μ s (XHat s ()) (cHat s (), pStar),
            jumpCtrlSpaceGrad w s (XHat s ())⟫_ℝ =
          fderiv ℝ w (s, XHat s ()) (0, (-cHat s () * YHat s) • e₀) := by
        rw [jumpCtrlSpaceGrad_apply, real_inner_comm, inner_gradient_left,
          TauCeti.fderiv_slice_right hdiff, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, hdrift s]
      have hjmp : jumpCtrlJumpIntegral (crraJumpMeasure μZ 0) (crraJumpAmp ψ) w s (XHat s ())
          (cHat s (), pStar) = 0 := by
        rw [jumpCtrlJumpIntegral_apply, hmeas0, integral_zero_measure]
      have hvol : Matrix.trace ((crraJumpVol (0 : EuclideanSpace ℝ (Fin 1))
          (0 : Matrix (Fin 1) (Fin 1) ℝ) s (XHat s ()) (cHat s (), pStar) *
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ)
            s (XHat s ()) (cHat s (), pStar))ᵀ) *
          jumpCtrlSpaceHessian w s (XHat s ())) = 0 := by
        rw [crraJumpVol_zero_sigma]; simp
      rw [jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply, hvol, mul_zero, add_zero, hjmp,
        mul_zero, add_zero, hdt, hgrad, ← map_add]
      congr 1; simp [vVec]
    have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ w (τ, XHat τ ()))
        (jumpCtrlGenerator (crraJumpMeasure μZ 0) (crraJumpDrift 0 μ)
          (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) s := fun s hs ↦ by
      have hdiff : DifferentiableAt ℝ w (s, XHat s ()) :=
        (hw (s, XHat s ()) ⟨hs, hX_pos s⟩).differentiableAt (by decide)
      have hX_der : HasDerivAt (fun τ ↦ XHat τ ()) ((-cHat s () * YHat s) • e₀) s := by
        simpa [XHat] using (hy_deriv s).smul_const e₀
      rw [hgen_formula s hs]
      exact hdiff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hX_der)
    have hcont : ContinuousOn (fun s ↦ jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 0 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar))
        (Set.Icc (0 : ℝ) 1) := fun s hs ↦ by
      have hw_cont : ContinuousAt (fderiv ℝ w) (s, XHat s ()) :=
        (hw (s, XHat s ()) ⟨hs, hX_pos s⟩).continuousAt_fderiv (by norm_num)
      have hX_cont : ContinuousAt (fun τ ↦ (τ, XHat τ ())) s :=
        continuousAt_id.prodMk (hY_cont.continuousAt.smul continuousAt_const)
      have hv_cont : ContinuousAt vVec s :=
        continuousAt_const.prodMk
          (((hc_cont.continuousAt.neg).mul hY_cont.continuousAt).smul continuousAt_const)
      have hf_cont : ContinuousWithinAt (fun τ ↦ fderiv ℝ w (τ, XHat τ ()) (vVec τ))
          (Set.Icc (0 : ℝ) 1) s :=
        ((ContinuousAt.comp' (f := fun τ ↦ (τ, XHat τ ())) hw_cont hX_cont).clm_apply
          hv_cont).continuousWithinAt
      exact hf_cont.congr (fun τ hτ ↦ hgen_formula τ hτ) (hgen_formula s hs)
    have hint_gen : IntervalIntegrable (fun s ↦ jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 0 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc : (∫ s in (0 : ℝ)..1, jumpCtrlGenerator (crraJumpMeasure μZ 0)
        (crraJumpDrift 0 μ)
        (crraJumpVol (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ _ _ ↦ 1) (crraJumpAmp ψ) w s (XHat s ()) (cHat s (), pStar)) =
        w (1, XHat 1 ()) - w (0, XHat 0 ()) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs; exact hder s hs) hint_gen
    refine ⟨.of_forall fun _ ↦ hint_gen, integrable_dirac eNorm_lt_top,
      integrable_dirac eNorm_lt_top, ?_⟩
    rw [integral_dirac, integral_dirac, hftc]
    simp only [XHat, hy_0, one_smul, add_sub_cancel]
  have hrun_int : IntervalIntegrable (fun s ↦ crraJumpRunReward 3 (-1) s (XHat s ())
      (cHat s (), pStar)) volume 0 1 := by
    have hcont : Continuous
        (fun s : ℝ ↦ -(crraJumpClosedFormB (3 / 2) 1 0) * Real.exp (-(3 / 2) * s)) := by
      fun_prop
    refine (hcont.intervalIntegrable 0 1).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s _ ↦ ?_)
    have hprod : cHat s () * YHat s =
        Real.exp (-(3 / 2) * s) / crraJumpClosedFormB (3 / 2) 1 0 := by
      dsimp only [cHat, YHat]
      rw [hc_eq_inv s]
      calc
        (crraJumpClosedFormB (3 / 2) 1 s)⁻¹ *
            (Real.exp (-(3 / 2) * s) *
              (crraJumpClosedFormB (3 / 2) 1 s / crraJumpClosedFormB (3 / 2) 1 0)) =
            ((crraJumpClosedFormB (3 / 2) 1 s)⁻¹ * crraJumpClosedFormB (3 / 2) 1 s) *
              (Real.exp (-(3 / 2) * s) / crraJumpClosedFormB (3 / 2) 1 0) := by ring
        _ = Real.exp (-(3 / 2) * s) / crraJumpClosedFormB (3 / 2) 1 0 := by
          rw [inv_mul_cancel₀ (hB_pos_all s).ne', one_mul]
    have hinv_exp : (Real.exp (-(3 / 2) * s) / crraJumpClosedFormB (3 / 2) 1 0) ^ (-1 : ℝ) =
        crraJumpClosedFormB (3 / 2) 1 0 * Real.exp ((3 / 2) * s) := by
      rw [Real.rpow_neg_one, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm]
    have hexp_mul : Real.exp (-3 * s) * Real.exp ((3 / 2) * s) = Real.exp (-(3 / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only
    rw [crraJumpRunReward_apply, crraJumpUtility_apply,
      show XHat s () 0 = YHat s by simp [XHat, he₀0], hprod, hinv_exp]
    calc
      -(crraJumpClosedFormB (3 / 2) 1 0) * Real.exp (-(3 / 2) * s) =
          -(crraJumpClosedFormB (3 / 2) 1 0) * (Real.exp (-3 * s) * Real.exp ((3 / 2) * s)) := by
        rw [hexp_mul]
      _ = Real.exp (-3 * s) *
          (crraJumpClosedFormB (3 / 2) 1 0 * Real.exp ((3 / 2) * s) / (-1)) := by ring
  have hAdmHat : IsAdmissibleJumpControl P (crraJumpMeasure μZ 0) 1 crraJumpDomain
      (crraJumpActionSet 1) 𝒟 (crraJumpRunReward 3 (-1)) (crraJumpTermReward 3 (-1) 1)
      (crraJumpDrift 0 μ) (crraJumpVol 0 0) (fun _ _ _ ↦ 1) (crraJumpAmp ψ) XHat
      (fun s _ ↦ (cHat s (), pStar)) 0 e₀ :=
    (isAdmissibleJumpControl_iff ..).2 ⟨hdyn, .of_forall fun _ ↦ hrun_int,
      integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩
  have hfoc : crraJumpPortfolioFocVec μZ 0 (-1) μ 0
      (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ) ψ pStar = 0 := by
    ext i; fin_cases i; simp [crraJumpPortfolioFocVec_apply, hμ_zero, crraJumpMatVec_apply]
  have hver := crraJump_closedForm_verification_theorem_of_zero_lam μZ 1 3 0
    (by norm_num) (by norm_num) μ (0 : EuclideanSpace ℝ (Fin 1))
    (Matrix.PosSemidef.zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef) ψ pStar
    hvD hp_pos hfoc (t := 0) (by norm_num) (x := e₀) hAdmHat
  have h1 := hver.1
  have h2 := hver.2.1
  have hval := hver.2.2
  rw [he₀0] at h1 h2 hval
  rw [mul_zero, Real.exp_zero, one_mul] at hval
  exact ⟨hK, by linarith, hA_bounds, hvD, hAdmHat, h1, h2, hval⟩

end JointWitnesses

end Papers.arxiv_2505_15602

end
