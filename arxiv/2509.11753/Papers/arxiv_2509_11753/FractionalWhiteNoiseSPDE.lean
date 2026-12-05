module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "A
   note on Tricomi-type partial differential equations with white noise initial condition",
   arXiv:2509.11753v1, https://arxiv.org/abs/2509.11753v1, DOI:
   https://doi.org/10.1016/j.jde.2026.114176. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2509_11753.DeterministicComparison
public import Papers.arxiv_2509_11753.FractionalNoiseSpace
public import Papers.arxiv_2509_11753.MollifierNoise
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import PaperLib.Probability.ParabolicSPDE.DalangRegularity
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fractional White Noise Perturbed Tricomi SPDE (Corollary 1.6)

This module formalizes Corollary 1.6 (`\label{corollary}`, `\eqref{SPDE frac}`) from Section 1 and
Section 3 of Bernardi–Lanconelli (`arXiv:2509.11753`, `tricomiARXIV.tex` lines 292–303, 520–532,
and 595–619):

1. **Continuous two-sided fractional Brownian motion (`IsContinuousTwoSidedFBM`)**:
   construction of a continuous modification `B_H(x) := W_H(1_{[0,x]})` via Kolmogorov–Chentsov
   regularity (`isKolmogorovProcess_of_hasLaw_gaussianReal` and
   `exists_locallyHolder_modification_nnreal`) together with its one-sided
   `IsFractionalBrownianMotion` identifications.
2. **Mollified fractional white noise and fractional Stochastic Fubini**:
   smoothness of `mollifiedWhiteNoise ρ B_H n x om`, fractional Wiener integration by parts
   `integral_neg_deriv_mul_BH_ae_eq`, `mollifiedFracWhiteNoise_ae_eq`, and the fractional
   Stochastic Fubini identity `integral_mul_mollifiedFracWhiteNoise_ae_eq`.
3. **Well-posedness of `\eqref{SPDE frac}` (Corollary 1.6)**:
   solution concept `SolvesTricomiPerturbedFracSPDE`, explicit kernel integral solution
   `tricomiPerturbedFracSol`, `L^2(Ω)` convergence via Hardy–Littlewood–Sobolev embedding and
   Selberg kernel finiteness, uniqueness, Gaussian random field / Selberg variance identity, and
   joint intended-domain non-vacuity `corollary_1_6_nonvacuity`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_11753

/-! ### 1. Continuous Two-Sided Fractional Brownian Motion -/

section TwoSidedFBM

/-- A continuous two-sided fractional Brownian motion associated with a fractional Gaussian white
noise `W_H` with Hurst parameter `H ∈ (1 / 2, 1)` on `(Ω, P)` is an everywhere-continuous process
`B_H : ℝ → Ω → ℝ` starting at `0` whose slices `B_H x` are measurable and agree `P`-almost
surely with `W_H (fracIndicator H x)` (`tricomiARXIV.tex:520–524`). -/
def IsContinuousTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω]
    (H : Set.Ioo (1 / 2 : ℝ) 1) (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B_H : ℝ → Ω → ℝ) : Prop :=
  (∀ om, Continuous (fun x ↦ B_H x om)) ∧
    (∀ om, B_H 0 om = 0) ∧
    (∀ x, Measurable (B_H x)) ∧
    (∀ x, B_H x =ᵐ[P] W_H (fracIndicator H x))

/-- Definitional expansion of `IsContinuousTwoSidedFBM`. -/
theorem isContinuousTwoSidedFBM_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Set.Ioo (1 / 2 : ℝ) 1) (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B_H : ℝ → Ω → ℝ) :
    IsContinuousTwoSidedFBM H W_H P B_H =
      ((∀ om, Continuous (fun x ↦ B_H x om)) ∧
        (∀ om, B_H 0 om = 0) ∧
        (∀ x, Measurable (B_H x)) ∧
        (∀ x, B_H x =ᵐ[P] W_H (fracIndicator H x))) := by rfl

/-- Equivalence characterization of `IsContinuousTwoSidedFBM`. -/
@[simp]
theorem isContinuousTwoSidedFBM_iff {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B_H : ℝ → Ω → ℝ} :
    IsContinuousTwoSidedFBM H W_H P B_H ↔
      ((∀ om, Continuous (fun x ↦ B_H x om)) ∧
        (∀ om, B_H 0 om = 0) ∧
        (∀ x, Measurable (B_H x)) ∧
        (∀ x, B_H x =ᵐ[P] W_H (fracIndicator H x))) := by rfl

namespace IsContinuousTwoSidedFBM

variable {Ω : Type*} [MeasurableSpace Ω] {H : Set.Ioo (1 / 2 : ℝ) 1}
  {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B_H : ℝ → Ω → ℝ}

/-- Pathwise continuity of a continuous two-sided fBM. -/
theorem continuous (hB : IsContinuousTwoSidedFBM H W_H P B_H) (om : Ω) :
    Continuous (fun x ↦ B_H x om) :=
  hB.1 om

/-- A continuous two-sided fBM vanishes identically at `x = 0`. -/
theorem eval_zero (hB : IsContinuousTwoSidedFBM H W_H P B_H) (om : Ω) : B_H 0 om = 0 :=
  hB.2.1 om

/-- Measurability of each time/space slice `B_H x`. -/
theorem measurable (hB : IsContinuousTwoSidedFBM H W_H P B_H) (x : ℝ) : Measurable (B_H x) :=
  hB.2.2.1 x

/-- Almost-sure identification `B_H x =ᵐ[P] W_H (fracIndicator H x)`. -/
theorem ae_eq (hB : IsContinuousTwoSidedFBM H W_H P B_H) (x : ℝ) :
    B_H x =ᵐ[P] W_H (fracIndicator H x) :=
  hB.2.2.2 x

/-- Joint measurability of `Function.uncurry B_H`. -/
theorem measurable_uncurry (hB : IsContinuousTwoSidedFBM H W_H P B_H) :
    Measurable (Function.uncurry B_H) :=
  measurable_uncurry_of_continuous_of_measurable hB.continuous hB.measurable

private lemma covariance_eval_eq (hW : IsFractionalWhiteNoise H W_H P)
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) (x y : ℝ) :
    ProbabilityTheory.covariance (B_H x) (B_H y) P =
      ⟪fracIndicator H x, fracIndicator H y⟫ := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hx_mem : MemLp (B_H x) 2 P :=
    (hW.memLp (fracIndicator H x) (by norm_num)).ae_eq (hB.ae_eq x).symm
  have hy_mem : MemLp (B_H y) 2 P :=
    (hW.memLp (fracIndicator H y) (by norm_num)).ae_eq (hB.ae_eq y).symm
  have hx0 : ∫ om, B_H x om ∂P = 0 := by
    rw [integral_congr_ae (hB.ae_eq x), hW.integral_eq_zero]
  have hy0 : ∫ om, B_H y om ∂P = 0 := by
    rw [integral_congr_ae (hB.ae_eq y), hW.integral_eq_zero]
  rw [ProbabilityTheory.covariance_eq_sub hx_mem hy_mem, hx0, hy0, mul_zero, sub_zero,
    integral_congr_ae ((hB.ae_eq x).mul (hB.ae_eq y))]
  simp only [Pi.mul_apply, hW.integral_mul]

/-- Restriction of a continuous two-sided fBM to `ℝ≥0` is a fractional Brownian motion with
Hurst parameter `H.1`. -/
theorem isFractionalBrownianMotion_nonneg (hW : IsFractionalWhiteNoise H W_H P)
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) :
    ProbabilityTheory.IsFractionalBrownianMotion H.1 (fun t : ℝ≥0 ↦ B_H (t : ℝ)) P where
  isGaussianProcess :=
    (hW.isGaussianProcess (fun t : ℝ≥0 ↦ fracIndicator H (t : ℝ))).congr
      (fun t ↦ (hB.ae_eq (t : ℝ)).symm)
  integral_eval t := by
    rw [integral_congr_ae (hB.ae_eq (t : ℝ)), hW.integral_eq_zero]
  covariance_eval s t := by
    rw [covariance_eval_eq hW hB (s : ℝ) (t : ℝ), inner_fracIndicator,
      abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, abs_sub_comm,
      ProbabilityTheory.fbmCov_apply]
    ring
  ae_continuous := .of_forall fun om ↦ (hB.continuous om).comp continuous_subtype_val

/-- Reflected restriction `t ↦ B_H (-t)` on `ℝ≥0` is also a fractional Brownian motion with
Hurst parameter `H.1`. -/
theorem isFractionalBrownianMotion_neg (hW : IsFractionalWhiteNoise H W_H P)
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) :
    ProbabilityTheory.IsFractionalBrownianMotion H.1 (fun t : ℝ≥0 ↦ B_H (-(t : ℝ))) P where
  isGaussianProcess :=
    (hW.isGaussianProcess (fun t : ℝ≥0 ↦ fracIndicator H (-(t : ℝ)))).congr
      (fun t ↦ (hB.ae_eq (-(t : ℝ))).symm)
  integral_eval t := by
    rw [integral_congr_ae (hB.ae_eq (-(t : ℝ))), hW.integral_eq_zero]
  covariance_eval s t := by
    rw [covariance_eval_eq hW hB (-(s : ℝ)) (-(t : ℝ)), inner_fracIndicator,
      abs_neg, abs_neg, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg,
      show -(s : ℝ) - -(t : ℝ) = (t : ℝ) - (s : ℝ) by ring, ProbabilityTheory.fbmCov_apply]
    ring
  ae_continuous := .of_forall fun om ↦ (hB.continuous om).comp continuous_subtype_val.neg

end IsContinuousTwoSidedFBM

private def ratApprox (x : ℝ) (k : ℕ) : ℚ :=
  (⌊x * ((k : ℝ) + 1)⌋ : ℚ) / ((k : ℚ) + 1)

private lemma tendsto_ratApprox (x : ℝ) :
    Tendsto (fun k ↦ (ratApprox x k : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : (ratApprox x k : ℝ) = (⌊x * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) := by
    simp [ratApprox]
  rw [Real.dist_eq, hcast]
  have h1 : (⌊x * ((k : ℝ) + 1)⌋ : ℝ) ≤ x * ((k : ℝ) + 1) := Int.floor_le _
  have h2 : x * ((k : ℝ) + 1) - 1 < (⌊x * ((k : ℝ) + 1)⌋ : ℝ) := Int.sub_one_lt_floor _
  have hdiff : |(⌊x * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) - x| < 1 / ((k : ℝ) + 1) := by
    rw [abs_sub_lt_iff]
    constructor <;> [nlinarith [div_mul_cancel₀ (⌊x * ((k : ℝ) + 1)⌋ : ℝ) hk_pos.ne',
      div_mul_cancel₀ (1 : ℝ) hk_pos.ne'];
      nlinarith [div_mul_cancel₀ (⌊x * ((k : ℝ) + 1)⌋ : ℝ) hk_pos.ne',
      div_mul_cancel₀ (1 : ℝ) hk_pos.ne']]
  have hk1 : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have hN' : 1 / ε < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ k + 1))
    nlinarith [(div_lt_iff₀ hε).mp hN']
  linarith

/-- Existence of a continuous two-sided fractional Brownian motion associated with any fractional
Gaussian white noise `W_H` with `H ∈ (1 / 2, 1)` on `(Ω, P)`. -/
theorem exists_isContinuousTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) :
    ∃ B_H, IsContinuousTwoSidedFBM H W_H P B_H := by
  classical
  have hW_iso := hW.isIsonormalProcess
  have : IsProbabilityMeasure P := hW_iso.isProbabilityMeasure
  have hH_pos : 0 < H.1 := by linarith [H.2.1]
  have hq : 1 < (2 : ℝ) * H.1 := by linarith [H.2.1]
  let X_plus : ℝ≥0 → Ω → ℝ := fun t om ↦ W_H (fracIndicator H (t : ℝ)) om
  let X_minus : ℝ≥0 → Ω → ℝ := fun t om ↦ W_H (fracIndicator H (-(t : ℝ))) om
  have hKol_plus : ProbabilityTheory.IsKolmogorovProcess X_plus P (2 : ℝ) ((2 : ℝ) * H.1)
      (ProbabilityTheory.gaussianKolmogorovConst 1 2) := by
    refine ProbabilityTheory.isKolmogorovProcess_of_hasLaw_gaussianReal
      (fun t ↦ hW.measurable _) hH_pos (K := (1 : ℝ≥0))
      (v := fun s t : ℝ≥0 ↦ ‖fracIndicator H (s : ℝ) - fracIndicator H (t : ℝ)‖₊ ^ 2)
      (fun s t ↦ ?_) (fun s t ↦ ?_) (by decide : 1 ≤ 2)
    · have hsub : (fun om ↦ X_plus s om - X_plus t om) =
          W_H (fracIndicator H (s : ℝ) - fracIndicator H (t : ℝ)) := by
        ext om; simp [X_plus, map_sub]
      rw [hsub]
      exact hW_iso.hasLaw _
    · push_cast
      rw [norm_sq_fracIndicator_sub, NNReal.dist_eq, one_mul]
  have hKol_minus : ProbabilityTheory.IsKolmogorovProcess X_minus P (2 : ℝ) ((2 : ℝ) * H.1)
      (ProbabilityTheory.gaussianKolmogorovConst 1 2) := by
    refine ProbabilityTheory.isKolmogorovProcess_of_hasLaw_gaussianReal
      (fun t ↦ hW.measurable _) hH_pos (K := (1 : ℝ≥0))
      (v := fun s t : ℝ≥0 ↦ ‖fracIndicator H (-(s : ℝ)) - fracIndicator H (-(t : ℝ))‖₊ ^ 2)
      (fun s t ↦ ?_) (fun s t ↦ ?_) (by decide : 1 ≤ 2)
    · have hsub : (fun om ↦ X_minus s om - X_minus t om) =
          W_H (fracIndicator H (-(s : ℝ)) - fracIndicator H (-(t : ℝ))) := by
        ext om; simp [X_minus, map_sub]
      rw [hsub]
      exact hW_iso.hasLaw _
    · push_cast
      rw [norm_sq_fracIndicator_sub, NNReal.dist_eq, one_mul,
        show -(s : ℝ) - -(t : ℝ) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]
  obtain ⟨B_plus, hMod_plus, hCont_plus, _, _, _⟩ :=
    hKol_plus.IsAEKolmogorovProcess.exists_locallyHolder_modification_nnreal hq
  obtain ⟨B_minus, hMod_minus, hCont_minus, _, _, _⟩ :=
    hKol_minus.IsAEKolmogorovProcess.exists_locallyHolder_modification_nnreal hq
  let B₀ : ℝ → Ω → ℝ := fun x om ↦
    (B_plus (Real.toNNReal x) om - B_plus 0 om) +
      (B_minus (Real.toNNReal (-x)) om - B_minus 0 om)
  have hB₀_cont (om : Ω) : Continuous (fun x ↦ B₀ x om) :=
    (((hCont_plus om).comp continuous_real_toNNReal).sub continuous_const).add
      (((hCont_minus om).comp (continuous_real_toNNReal.comp continuous_neg)).sub
        continuous_const)
  have hB₀_ae (x : ℝ) : B₀ x =ᵐ[P] W_H (fracIndicator H x) := by
    have h0_plus : B_plus 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hMod_plus 0).symm] with om hom
      simpa [X_plus] using hom
    have h0_minus : B_minus 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hMod_minus 0).symm] with om hom
      simpa [X_minus] using hom
    by_cases hx : 0 ≤ x
    · have hnn : Real.toNNReal (-x) = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr hx)
      filter_upwards [(hMod_plus (Real.toNNReal x)).symm, h0_plus, h0_minus] with
        om h1 h2 h3
      have hx_coe : ((Real.toNNReal x : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
      dsimp only [B₀]
      rw [hnn, h2, h3, sub_zero, sub_zero, add_zero, h1]
      dsimp only [X_plus]
      rw [hx_coe]
    · have hx_lt : x < 0 := not_le.mp hx
      have hnn : Real.toNNReal x = 0 := Real.toNNReal_of_nonpos hx_lt.le
      filter_upwards [(hMod_minus (Real.toNNReal (-x))).symm, h0_plus, h0_minus] with
        om h1 h2 h3
      have hx_coe : -((Real.toNNReal (-x) : ℝ≥0) : ℝ) = x := by
        rw [Real.coe_toNNReal (-x) (neg_nonneg.mpr hx_lt.le), neg_neg]
      dsimp only [B₀]
      rw [hnn, h2, h3, sub_zero, sub_zero, zero_add, h1]
      dsimp only [X_minus]
      rw [hx_coe]
  let N : Set Ω := ⋃ q : ℚ, {om | B₀ (q : ℝ) om ≠ W_H (fracIndicator H (q : ℝ)) om}
  have hN_null : P N = 0 := measure_iUnion_null fun q ↦ ae_iff.mp (hB₀_ae (q : ℝ))
  obtain ⟨E, hNE, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hN_null
  let g (x : ℝ) (k : ℕ) (om : Ω) : EReal :=
    if om ∈ E then 0 else (W_H (fracIndicator H (ratApprox x k : ℝ)) om : EReal)
  let B_H (x : ℝ) (om : Ω) : ℝ := (Filter.liminf (fun k ↦ g x k om) atTop).toReal
  have hB_eq_of_notMem {om : Ω} (hom : om ∉ E) (x : ℝ) : B_H x om = B₀ x om := by
    have hg_eq : (fun k ↦ g x k om) = fun k ↦ (B₀ (ratApprox x k : ℝ) om : EReal) := by
      ext k
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hom]
      have hq' : B₀ (ratApprox x k : ℝ) om = W_H (fracIndicator H (ratApprox x k : ℝ)) om := by
        by_contra hne
        exact hom (hNE (Set.mem_iUnion.mpr ⟨ratApprox x k, hne⟩))
      rw [hq']
    have htend : Tendsto (fun k ↦ (B₀ (ratApprox x k : ℝ) om : EReal)) atTop
        (𝓝 (B₀ x om : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (((hB₀_cont om).tendsto x).comp (tendsto_ratApprox x))
    dsimp only [B_H]
    rw [hg_eq, htend.liminf_eq, EReal.toReal_coe]
  refine ⟨B_H, ?_, ?_, ?_, ?_⟩
  · intro om
    by_cases hom : om ∈ E
    · have hconst : (fun x ↦ B_H x om) = fun _ ↦ 0 := funext fun x ↦ by
        have hg0 : (fun k ↦ g x k om) = fun _ ↦ (0 : EReal) :=
          funext fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd hom h
        dsimp only [B_H]
        rw [hg0, Filter.liminf_const, EReal.toReal_zero]
      rw [hconst]; exact continuous_const
    · have heq : (fun x ↦ B_H x om) = fun x ↦ B₀ x om := funext (hB_eq_of_notMem hom)
      rw [heq]; exact hB₀_cont om
  · intro om
    by_cases hom : om ∈ E
    · have hg0 : (fun k ↦ g 0 k om) = fun _ ↦ (0 : EReal) :=
        funext fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd hom h
      dsimp only [B_H]
      rw [hg0, Filter.liminf_const, EReal.toReal_zero]
    · have hr0 : ∀ k, ratApprox 0 k = 0 := fun k ↦ by simp [ratApprox]
      have hg0 : (fun k ↦ g 0 k om) = fun _ ↦ (0 : EReal) := funext fun k ↦ by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hom, hr0, Rat.cast_zero,
          fracIndicator_zero, map_zero, Pi.zero_apply, EReal.coe_zero]
      dsimp only [B_H]
      rw [hg0, Filter.liminf_const, EReal.toReal_zero]
  · intro x
    refine measurable_ereal_toReal.comp (Measurable.liminf fun k ↦ ?_)
    refine Measurable.ite hE_meas measurable_const ?_
    exact continuous_coe_real_ereal.measurable.comp (hW_iso.measurable _)
  · intro x
    filter_upwards [compl_mem_ae_iff.mpr hE_null, hB₀_ae x] with om hom hom_eq
    rw [hB_eq_of_notMem hom x, hom_eq]

end TwoSidedFBM

/-! ### 2. Mollified Fractional White Noise and Fractional Stochastic Fubini -/

section MollifiedFracNoise

private lemma mollifiedWhiteNoise_eq_convolution {Ω : Type*} (ρ : ℕ → ℝ → ℝ) (B : ℝ → Ω → ℝ)
    (n : ℕ) (om : Ω) :
    (fun x ↦ mollifiedWhiteNoise ρ B n x om) =
      (fun y ↦ B y om) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] deriv (ρ n) := by
  ext x
  simp [mollifiedWhiteNoise_apply, convolution, ContinuousLinearMap.lsmul_apply, mul_comm]

/-- For every sample path `om`, `x ↦ mollifiedWhiteNoise ρ B_H n x om` is `C^∞`. -/
theorem mollifiedFracWhiteNoise_contDiff {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) (n : ℕ) (om : Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ mollifiedWhiteNoise ρ B_H n x om) := by
  rw [mollifiedWhiteNoise_eq_convolution]
  have hderiv_diff : ContDiff ℝ (⊤ : ℕ∞) (deriv (ρ n)) :=
    (contDiff_infty_iff_deriv.mp (hρ.contDiff n)).2
  have hderiv_supp : HasCompactSupport (deriv (ρ n)) := (hρ.hasCompactSupport n).deriv
  exact hderiv_supp.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (hB.continuous om).locallyIntegrable hderiv_diff

/-- For every sample path `om`, `x ↦ mollifiedWhiteNoise ρ B_H n x om` is `C^2`. -/
theorem mollifiedFracWhiteNoise_contDiff_two {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) (n : ℕ) (om : Ω) :
    ContDiff ℝ 2 (fun x ↦ mollifiedWhiteNoise ρ B_H n x om) :=
  (mollifiedFracWhiteNoise_contDiff hρ hB n om).of_le (by simp)

/-- Every shifted mollifier `y ↦ ρ n (x - y)` belongs to `MemFracSpace H.1`. -/
theorem memFracSpace_mollifier_sub (H : Set.Ioo (1 / 2 : ℝ) 1) {ρ : ℕ → ℝ → ℝ}
    (hρ : IsMollifierSeq ρ) (n : ℕ) (x : ℝ) :
    MemFracSpace H.1 (fun y ↦ ρ n (x - y)) :=
  memFracSpace_of_memLp H
    (((hρ.continuous n).comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      ((hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)))

/-- Every mollified compactly supported integrable kernel belongs to `MemFracSpace H.1`. -/
theorem memFracSpace_mollifyKernel (H : Set.Ioo (1 / 2 : ℝ) 1) {ρ : ℕ → ℝ → ℝ}
    (hρ : IsMollifierSeq ρ) (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k volume)
    (hkc : HasCompactSupport k) :
    MemFracSpace H.1 (mollifyKernel k (ρ n)) :=
  memFracSpace_of_memLp H
    (mollifyKernel_memLp (ENNReal.ofReal (1 / H.1)) hk hkc (hρ.contDiff n)
      (hρ.hasCompactSupport n))

private lemma integral_neg_deriv_mul_inner_fracIndicator (H : Set.Ioo (1 / 2 : ℝ) 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : FracSpace H) :
    ∫ z, (-deriv g z) * inner ℝ (fracIndicator H z) v =
      inner ℝ (toFracSpace H g
        (memFracSpace_of_memLp H (hg.continuous.memLp_of_hasCompactSupport hgc))) v := by
  obtain ⟨φ, hφ, rfl⟩ := exists_rep_fracSpace H v
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hR_gt : R₀ < R := by simp only [R]; linarith [le_max_left R₀ 1]
  have hsupp_g : tsupport g ⊆ Set.Ioo (-R) R := fun z hz ↦ by
    have hdist : |z| ≤ R₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hz)
    exact abs_lt.mp (hdist.trans_lt hR_gt)
  have hsupp_dg : tsupport (deriv g) ⊆ Set.Ioo (-R) R := (tsupport_deriv_subset).trans hsupp_g
  have hg_zero_pos : g R = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    (hsupp_g hmem).2.ne rfl
  have hg_zero_neg : g (-R) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
    (hsupp_g hmem).1.ne rfl
  have hdg_zero_out :
      ∀ z ∉ Set.Ioc (-R) R, (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ) =
        0 := by
    intro z hz
    have hz_tsupp : z ∉ tsupport (deriv g) := fun hmem ↦
      hz ⟨(hsupp_dg hmem).1, (hsupp_dg hmem).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hz_tsupp]
  have hg_zero_out :
      ∀ p : ℝ × ℝ, p.1 ∉ Set.Ioc (-R) R → g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 = 0 := by
    intro ⟨u, y⟩ hu
    have hu_tsupp : u ∉ tsupport g := fun hmem ↦
      hu ⟨(hsupp_g hmem).1, (hsupp_g hmem).2.le⟩
    simp [image_eq_zero_of_notMem_tsupport hu_tsupp]
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let I : Set ℝ := Set.Icc (-R) R
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont.neg.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ z ∈ I, ‖-deriv g z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 0)
  have hI_mem : MemFracSpace H.1 (I.indicator (fun _ ↦ (1 : ℝ))) :=
    memFracSpace_indicator_Icc H (-R) R
  let K_env : ℝ × ℝ → ℝ := fun p ↦
    I.indicator (fun _ ↦ (1 : ℝ)) p.1 * |φ p.2| * fracKernel H.1 p.1 p.2
  have hK_env_int : Integrable K_env (volume.prod volume) :=
    hI_mem.integrable_mul_kernel H.2 hφ.abs
  have hfracK_meas : Measurable (fun p : ℝ × ℝ ↦ fracKernel H.1 p.1 p.2) := by
    simp only [fracKernel_def]
    exact measurable_const.mul
      ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)
  let μ_pos : Measure ℝ := volume.restrict (Set.Ioc 0 R)
  have : IsFiniteMeasure μ_pos := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F_pos : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    if q.2.1 ≤ q.1 then
      (-deriv g q.1) * ((Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) q.2.1 *
        φ q.2.2 * fracKernel H.1 q.2.1 q.2.2)
    else 0
  have hF_pos_meas : AEStronglyMeasurable F_pos (μ_pos.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ -deriv g q.1)
        (μ_pos.prod (volume.prod volume)) :=
      (hdg_cont.neg.measurable.comp measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun q : ℝ × (ℝ × ℝ) ↦ (Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) q.2.1)
        (μ_pos.prod (volume.prod volume)) :=
      ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_fst.comp measurable_snd)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ φ q.2.2)
        (μ_pos.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    have h4 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ fracKernel H.1 q.2.1 q.2.2)
        (μ_pos.prod (volume.prod volume)) :=
      (hfracK_meas.comp measurable_snd).aestronglyMeasurable
    have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ≤ q.1} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
    exact ((h1.mul ((h2.mul h3).mul h4)).indicator hset).congr (.of_forall fun q ↦ by
      simp [F_pos, Set.indicator])
  have hF_pos_int : Integrable F_pos (μ_pos.prod (volume.prod volume)) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ C * K_env q.2)
        (μ_pos.prod (volume.prod volume)) :=
      (integrable_const (μ := μ_pos) C).mul_prod hK_env_int
    refine hdom.mono' hF_pos_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hq1
    have hq1_I : q.1 ∈ I := ⟨by linarith [hq1.1], hq1.2⟩
    have hK_nn : 0 ≤ K_env q.2 :=
      mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
        (fracKernel_nonneg H.2.1 _ _)
    by_cases hle : q.2.1 ≤ q.1
    · simp only [F_pos, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        abs_of_nonneg (fracKernel_nonneg H.2.1 _ _)]
      have h_ind_le : (Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) q.2.1 ≤
          I.indicator (fun _ ↦ (1 : ℝ)) q.2.1 :=
        Set.indicator_le_indicator_of_subset
          (fun u (hu : u ∈ Set.Ioc 0 R) ↦ (⟨by linarith [hu.1], hu.2⟩ : u ∈ Set.Icc (-R) R))
          (fun _ ↦ zero_le_one) q.2.1
      have hdg_le : |-deriv g q.1| ≤ C := by
        simpa [Real.norm_eq_abs] using hC_bd q.1 hq1_I
      have hfk : 0 ≤ fracKernel H.1 q.2.1 q.2.2 := fracKernel_nonneg H.2.1 _ _
      calc |-deriv g q.1| * ((Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) q.2.1 *
              |φ q.2.2| * fracKernel H.1 q.2.1 q.2.2)
          ≤ C * (I.indicator (fun _ ↦ (1 : ℝ)) q.2.1 * |φ q.2.2| *
              fracKernel H.1 q.2.1 q.2.2) := by
            gcongr
            exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (abs_nonneg _)) hfk
        _ = C * K_env q.2 := rfl
    · simp only [F_pos, ite_eq_right_iff.mpr (fun h ↦ absurd h hle), norm_zero]
      exact mul_nonneg hC_nonneg hK_nn
  have hpos_slice (z : ℝ) (hz : z ∈ Set.Ioc 0 R) :
      ∫ p : ℝ × ℝ, F_pos (z, p) ∂(volume.prod volume) =
        (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ) := by
    rw [fracIndicator_of_nonneg H hz.1.le, inner_toFracSpace, Measure.volume_eq_prod,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ⟨u, y⟩ ↦ ?_)
    by_cases huz : u ≤ z
    · have heq : (Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) u =
          (Set.Ioc 0 z).indicator (fun _ ↦ (1 : ℝ)) u := by
        by_cases hu0 : 0 < u
        · simp [Set.indicator, Set.mem_Ioc, hu0, huz, huz.trans hz.2]
        · simp [Set.indicator, Set.mem_Ioc, hu0]
      simp [F_pos, huz, heq]
    · simp [F_pos, huz]
  have hpos_rhs (p : ℝ × ℝ) :
      ∫ z : ℝ, F_pos (z, p) ∂μ_pos =
        (Set.Ioc 0 R).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
    rcases p with ⟨u, y⟩
    have hfac : (fun z : ℝ ↦ F_pos (z, (u, y))) = fun z ↦
        (if u ≤ z then -deriv g z else 0) *
          ((Set.Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) u * φ y * fracKernel H.1 u y) := by
      ext z; by_cases huz : u ≤ z <;> simp [F_pos, huz]
    rw [hfac, integral_mul_const]
    by_cases hu : u ∈ Set.Ioc 0 R
    · have h_ind : (fun z : ℝ ↦ if u ≤ z then -deriv g z else 0) =
          (Set.Ici u).indicator (fun z ↦ -deriv g z) := by
        ext z; by_cases huz : u ≤ z <;> simp [Set.indicator, huz]
      have hinter : Set.Ioc 0 R ∩ Set.Ici u = Set.Icc u R := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, hzR⟩, huz⟩ ↦ ⟨huz, hzR⟩,
          fun ⟨huz, hzR⟩ ↦ ⟨⟨hu.1.trans_le huz, hzR⟩, huz⟩⟩
      have hint_g : ∫ z in Set.Ioc 0 R, (if u ≤ z then -deriv g z else 0) = g u := by
        rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Ici, hinter,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2,
          intervalIntegral.integral_neg,
          intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
            hdg_cont.continuousOn.intervalIntegrable,
          hg_zero_pos, zero_sub, neg_neg]
      rw [hint_g, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      simp only [one_mul]
      ring
    · simp [Set.indicator_of_notMem hu]
  have hLHS_int_pos :
      IntegrableOn (fun z ↦ (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ))
        (Set.Ioc 0 R) volume := by
    refine Integrable.congr hF_pos_int.integral_prod_left ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hpos_slice z hz
  have hR_pos_piece :
      ∫ z in Set.Ioc 0 R, (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ) =
        ∫ p : ℝ × ℝ, (Set.Ioc 0 R).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
    calc ∫ z in Set.Ioc 0 R, (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ)
        = ∫ z, ∫ p : ℝ × ℝ, F_pos (z, p) ∂(volume.prod volume) ∂μ_pos :=
          setIntegral_congr_fun measurableSet_Ioc (fun z hz ↦ (hpos_slice z hz).symm)
      _ = ∫ p : ℝ × ℝ, ∫ z, F_pos (z, p) ∂μ_pos ∂(volume.prod volume) := by
          rw [← MeasureTheory.integral_prod _ hF_pos_int,
            MeasureTheory.integral_prod_symm _ hF_pos_int]
      _ = ∫ p : ℝ × ℝ, (Set.Ioc 0 R).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
          rw [← Measure.volume_eq_prod]
          exact integral_congr_ae (.of_forall hpos_rhs)
  let μ_neg : Measure ℝ := volume.restrict (Set.Ioc (-R) 0)
  have : IsFiniteMeasure μ_neg := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F_neg : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    if q.1 < q.2.1 then
      (-deriv g q.1) * (-((Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) q.2.1 *
        φ q.2.2 * fracKernel H.1 q.2.1 q.2.2))
    else 0
  have hF_neg_meas : AEStronglyMeasurable F_neg (μ_neg.prod (volume.prod volume)) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ -deriv g q.1)
        (μ_neg.prod (volume.prod volume)) :=
      (hdg_cont.neg.measurable.comp measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun q : ℝ × (ℝ × ℝ) ↦ (Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) q.2.1)
        (μ_neg.prod (volume.prod volume)) :=
      ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_fst.comp measurable_snd)).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ φ q.2.2)
        (μ_neg.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    have h4 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ fracKernel H.1 q.2.1 q.2.2)
        (μ_neg.prod (volume.prod volume)) :=
      (hfracK_meas.comp measurable_snd).aestronglyMeasurable
    have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 < q.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    exact ((h1.mul ((h2.mul h3).mul h4).neg).indicator hset).congr (.of_forall fun q ↦ by
      simp [F_neg, Set.indicator])
  have hF_neg_int : Integrable F_neg (μ_neg.prod (volume.prod volume)) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ C * K_env q.2)
        (μ_neg.prod (volume.prod volume)) :=
      (integrable_const (μ := μ_neg) C).mul_prod hK_env_int
    refine hdom.mono' hF_neg_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with q hq1
    have hq1_I : q.1 ∈ I := ⟨hq1.1.le, by linarith [hq1.2]⟩
    have hK_nn : 0 ≤ K_env q.2 :=
      mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
        (fracKernel_nonneg H.2.1 _ _)
    by_cases hlt : q.1 < q.2.1
    · simp only [F_neg, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        abs_of_nonneg (fracKernel_nonneg H.2.1 _ _)]
      have h_ind_le : (Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) q.2.1 ≤
          I.indicator (fun _ ↦ (1 : ℝ)) q.2.1 :=
        Set.indicator_le_indicator_of_subset
          (fun u (hu : u ∈ Set.Ioc (-R) 0) ↦ (⟨hu.1.le, by linarith [hu.2]⟩ : u ∈ Set.Icc (-R) R))
          (fun _ ↦ zero_le_one) q.2.1
      have hdg_le : |deriv g q.1| ≤ C := by
        simpa [Real.norm_eq_abs] using hC_bd q.1 hq1_I
      have hfk : 0 ≤ fracKernel H.1 q.2.1 q.2.2 := fracKernel_nonneg H.2.1 _ _
      calc |deriv g q.1| * ((Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) q.2.1 *
              |φ q.2.2| * fracKernel H.1 q.2.1 q.2.2)
          ≤ C * (I.indicator (fun _ ↦ (1 : ℝ)) q.2.1 * |φ q.2.2| *
              fracKernel H.1 q.2.1 q.2.2) := by
            gcongr
            exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (abs_nonneg _)) hfk
        _ = C * K_env q.2 := rfl
    · simp only [F_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), norm_zero]
      exact mul_nonneg hC_nonneg hK_nn
  have hneg_slice (z : ℝ) (hz : z ∈ Set.Ioc (-R) 0) :
      ∫ p : ℝ × ℝ, F_neg (z, p) ∂(volume.prod volume) =
        (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ) := by
    rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · simp only [fracIndicator_zero, inner_zero_left, mul_zero]
      have h0 : ∀ p : ℝ × ℝ, F_neg (0, p) = 0 := fun ⟨u, y⟩ ↦ by
        by_cases h0u : (0 : ℝ) < u
        · simp [F_neg, h0u]
        · simp [F_neg, h0u]
      simp [h0]
    · rw [fracIndicator_of_neg H hz_lt, inner_neg_left, inner_toFracSpace, Measure.volume_eq_prod,
        ← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ⟨u, y⟩ ↦ ?_)
      by_cases hzu : z < u
      · have heq : (Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) u =
            (Set.Ioc z 0).indicator (fun _ ↦ (1 : ℝ)) u := by
          by_cases hu0 : u ≤ 0
          · simp [Set.indicator, Set.mem_Ioc, hzu, hu0, hz.1.trans hzu]
          · simp [Set.indicator, Set.mem_Ioc, hu0]
        simp only [F_neg, hzu, ↓reduceIte, heq]
      · simp [F_neg, hzu]
  have hneg_rhs (p : ℝ × ℝ) :
      ∫ z : ℝ, F_neg (z, p) ∂μ_neg =
        (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
    rcases p with ⟨u, y⟩
    have hfac : (fun z : ℝ ↦ F_neg (z, (u, y))) = fun z ↦
        (if z < u then -deriv g z else 0) *
          (-((Set.Ioc (-R) 0).indicator (fun _ ↦ (1 : ℝ)) u * φ y * fracKernel H.1 u y)) := by
      ext z; by_cases hzu : z < u <;> simp [F_neg, hzu]
    rw [hfac, integral_mul_const]
    by_cases hu : u ∈ Set.Ioc (-R) 0
    · have h_ind : (fun z : ℝ ↦ if z < u then -deriv g z else 0) =
          (Set.Iio u).indicator (fun z ↦ -deriv g z) := by
        ext z; by_cases hzu : z < u <;> simp [Set.indicator, hzu]
      have hinter : Set.Ioc (-R) 0 ∩ Set.Iio u = Set.Ioo (-R) u := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨⟨hzR, _⟩, hzu⟩ ↦ ⟨hzR, hzu⟩,
          fun ⟨hzR, hzu⟩ ↦ ⟨⟨hzR, hzu.le.trans hu.2⟩, hzu⟩⟩
      have hint_g : ∫ z in Set.Ioc (-R) 0, (if z < u then -deriv g z else 0) = -g u := by
        rw [h_ind, MeasureTheory.setIntegral_indicator measurableSet_Iio, hinter,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1.le,
          intervalIntegral.integral_neg,
          intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
            hdg_cont.continuousOn.intervalIntegrable,
          hg_zero_neg, sub_zero]
      rw [hint_g, Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      simp only [one_mul]
      ring
    · simp [Set.indicator_of_notMem hu]
  have hLHS_int_neg :
      IntegrableOn (fun z ↦ (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ))
        (Set.Ioc (-R) 0) volume := by
    refine Integrable.congr hF_neg_int.integral_prod_left ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hneg_slice z hz
  have hR_neg_piece :
      ∫ z in Set.Ioc (-R) 0, (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ) =
        ∫ p : ℝ × ℝ, (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
    calc ∫ z in Set.Ioc (-R) 0, (-deriv g z) * inner ℝ (fracIndicator H z) (toFracSpace H φ hφ)
        = ∫ z, ∫ p : ℝ × ℝ, F_neg (z, p) ∂(volume.prod volume) ∂μ_neg :=
          setIntegral_congr_fun measurableSet_Ioc (fun z hz ↦ (hneg_slice z hz).symm)
      _ = ∫ p : ℝ × ℝ, ∫ z, F_neg (z, p) ∂μ_neg ∂(volume.prod volume) := by
          rw [← MeasureTheory.integral_prod _ hF_neg_int,
            MeasureTheory.integral_prod_symm _ hF_neg_int]
      _ = ∫ p : ℝ × ℝ, (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
          rw [← Measure.volume_eq_prod]
          exact integral_congr_ae (.of_forall hneg_rhs)
  have h_union : Set.Ioc (-R) 0 ∪ Set.Ioc 0 R = Set.Ioc (-R) R :=
    Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR_pos.le) hR_pos.le
  have h_disj : Disjoint (Set.Ioc (-R) 0) (Set.Ioc 0 R) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hsum_int :
      (∫ p : ℝ × ℝ, (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2) +
          (∫ p : ℝ × ℝ, (Set.Ioc 0 R).indicator g p.1 * φ p.2 * fracKernel H.1 p.1 p.2) =
        ∫ p : ℝ × ℝ, g p.1 * φ p.2 * fracKernel H.1 p.1 p.2 := by
    have hint_neg_p :
        Integrable (fun p : ℝ × ℝ ↦ (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 *
          fracKernel H.1 p.1 p.2) volume := by
      have : (fun p : ℝ × ℝ ↦ (Set.Ioc (-R) 0).indicator g p.1 * φ p.2 *
          fracKernel H.1 p.1 p.2) = fun p ↦ ∫ z, F_neg (z, p) ∂μ_neg := (funext hneg_rhs).symm
      rw [this, Measure.volume_eq_prod]
      exact hF_neg_int.integral_prod_right
    have hint_pos_p :
        Integrable (fun p : ℝ × ℝ ↦ (Set.Ioc 0 R).indicator g p.1 * φ p.2 *
          fracKernel H.1 p.1 p.2) volume := by
      have : (fun p : ℝ × ℝ ↦ (Set.Ioc 0 R).indicator g p.1 * φ p.2 *
          fracKernel H.1 p.1 p.2) = fun p ↦ ∫ z, F_pos (z, p) ∂μ_pos := (funext hpos_rhs).symm
      rw [this, Measure.volume_eq_prod]
      exact hF_pos_int.integral_prod_right
    rw [← integral_add hint_neg_p hint_pos_p]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ Set.Ioc (-R) R
    · rcases le_or_gt p.1 0 with hp0 | hp0
      · have h1 : p.1 ∈ Set.Ioc (-R) 0 := ⟨hp.1, hp0⟩
        have h2 : p.1 ∉ Set.Ioc 0 R := fun h ↦ hp0.not_gt h.1
        simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      · have h1 : p.1 ∉ Set.Ioc (-R) 0 := fun h ↦ hp0.not_ge h.2
        have h2 : p.1 ∈ Set.Ioc 0 R := ⟨hp0, hp.2⟩
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
    · have h1 : p.1 ∉ Set.Ioc (-R) 0 := fun h ↦ hp ⟨h.1, h.2.trans hR_pos.le⟩
      have h2 : p.1 ∉ Set.Ioc 0 R := fun h ↦ hp ⟨(neg_lt_zero.mpr hR_pos).trans h.1, h.2⟩
      dsimp only
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp only [zero_mul, add_zero, hg_zero_out p hp]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdg_zero_out, ← h_union,
    setIntegral_union h_disj measurableSet_Ioc hLHS_int_neg hLHS_int_pos,
    hR_neg_piece, hR_pos_piece, hsum_int, inner_toFracSpace]

private lemma lintegral_enorm_mul_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f u v : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf_bd : ∀ om, ‖f om‖ ≤ c * (|u om| * |v om|))
    (hu : Integrable (fun om ↦ u om ^ 2) P) (hv : Integrable (fun om ↦ v om ^ 2) P) :
    ∫⁻ om, ‖f om‖ₑ ∂P ≤ ENNReal.ofReal (c * (∫ om, u om ^ 2 ∂P + ∫ om, v om ^ 2 ∂P)) := by
  have hdom_int : Integrable (fun om ↦ c * (u om ^ 2 + v om ^ 2)) P := (hu.add hv).const_mul c
  have hdom_le : ∀ om, ‖f om‖ₑ ≤ ENNReal.ofReal (c * (u om ^ 2 + v om ^ 2)) := fun om ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((hf_bd om).trans (mul_le_mul_of_nonneg_left ?_ hc))
    nlinarith [sq_nonneg (|u om| - |v om|), sq_abs (u om), sq_abs (v om),
      abs_nonneg (u om), abs_nonneg (v om)]
  have hdom_eq : ∫⁻ om, ENNReal.ofReal (c * (u om ^ 2 + v om ^ 2)) ∂P =
      ENNReal.ofReal (c * (∫ om, u om ^ 2 ∂P + ∫ om, v om ^ 2 ∂P)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_int
        (.of_forall fun _ ↦ mul_nonneg hc (by positivity)),
      integral_const_mul, integral_add hu hv]
  exact (lintegral_mono hdom_le).trans hdom_eq.le

/-- Fractional Wiener integration by parts: for any compactly supported `C^1` function `g : ℝ → ℝ`
and continuous two-sided fBM `B_H` associated with `W_H`,
`∫ (-g'(z)) B_H(z) dz =ᵐ[P] W_H(g)`. -/
theorem integral_neg_deriv_mul_BH_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    (fun om ↦ ∫ z, (-deriv g z) * B_H z om) =ᵐ[P]
      W_H (toFracSpace H g
        (memFracSpace_of_memLp H (hg.continuous.memLp_of_hasCompactSupport hgc))) := by
  have hW_iso := hW.isIsonormalProcess
  have : IsProbabilityMeasure P := hW_iso.isProbabilityMeasure
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  let I : Set ℝ := Set.Icc (-R) R
  have hsupp_dg : tsupport (deriv g) ⊆ I := fun z hz ↦ by
    have hz1 : z ∈ tsupport g := tsupport_deriv_subset hz
    have hdist : |z| ≤ R₀ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR₀ hz1)
    exact abs_le.mp (hdist.trans (by simp only [R]; linarith [le_max_left R₀ 1]))
  let gFrac : FracSpace H :=
    toFracSpace H g (memFracSpace_of_memLp H (hg.continuous.memLp_of_hasCompactSupport hgc))
  let X (om : Ω) : ℝ := ∫ z, (-deriv g z) * B_H z om
  let Y (om : Ω) : ℝ := W_H gFrac om
  have hsetInt (F : ℝ → ℝ) : ∫ z in I, (-deriv g z) * F z = ∫ z, (-deriv g z) * F z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hsupp_dg hmem))]
  let μI : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hX_eq (om : Ω) : X om = ∫ z, (-deriv g z) * B_H z om ∂μI :=
    (hsetInt (fun z ↦ B_H z om)).symm
  have hdg_cont : Continuous (fun z ↦ -deriv g z) := (hg.continuous_deriv le_rfl).neg
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hC_bd : ∀ z ∈ I, ‖-deriv g z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 0)
  have hB_mul_ae (z₁ z₂ : ℝ) : (fun om ↦ B_H z₁ om * B_H z₂ om) =ᵐ[P]
      fun om ↦ W_H (fracIndicator H z₁) om * W_H (fracIndicator H z₂) om :=
    (hB.ae_eq z₁).mul (hB.ae_eq z₂)
  have hB_int_mul (z₁ z₂ : ℝ) : Integrable (fun om ↦ B_H z₁ om * B_H z₂ om) P :=
    (hW_iso.integrable_mul _ _).congr (hB_mul_ae z₁ z₂).symm
  have hB_sq_int_ble (z : ℝ) : Integrable (fun om ↦ B_H z om ^ 2) P :=
    (hB_int_mul z z).congr (.of_forall fun om ↦ by simp [sq])
  have hY_sq_int : Integrable (fun om ↦ Y om ^ 2) P :=
    (hW_iso.integrable_mul gFrac gFrac).congr (.of_forall fun om ↦ by simp [Y, sq])
  have hY_sq_eq : ∫ om, Y om ^ 2 ∂P = ‖gFrac‖ ^ 2 := by
    dsimp only [Y]; exact hW_iso.integral_sq gFrac
  have hB_sq_int (z : ℝ) : ∫ om, B_H z om ^ 2 ∂P = |z| ^ (2 * H.1) := by
    have hsq_ae : (fun om ↦ B_H z om ^ 2) =ᵐ[P] fun om ↦ W_H (fracIndicator H z) om ^ 2 :=
      (hB.ae_eq z).mono fun _ h ↦ by dsimp only; rw [h]
    rw [integral_congr_ae hsq_ae, hW_iso.integral_sq, norm_sq_fracIndicator]
  have hB_mul_eq (z₁ z₂ : ℝ) :
      ∫ om, B_H z₁ om * B_H z₂ om ∂P = inner ℝ (fracIndicator H z₁) (fracIndicator H z₂) := by
    rw [integral_congr_ae (hB_mul_ae z₁ z₂), hW_iso.integral_mul]
  have hBY_mul_eq (z : ℝ) :
      ∫ om, B_H z om * Y om ∂P = inner ℝ (fracIndicator H z) gFrac := by
    have hmul_ae : (fun om ↦ B_H z om * Y om) =ᵐ[P]
        fun om ↦ W_H (fracIndicator H z) om * W_H gFrac om :=
      (hB.ae_eq z).mono fun _ h ↦ by dsimp only [Y]; rw [h]
    rw [integral_congr_ae hmul_ae, hW_iso.integral_mul]
  let fXY (p : ℝ × Ω) : ℝ := (-deriv g p.1) * B_H p.1 p.2 * Y p.2
  have hfXY_meas : Measurable fXY :=
    ((hdg_cont.measurable.comp measurable_fst).mul
      hB.measurable_uncurry).mul ((hW_iso.measurable gFrac).comp measurable_snd)
  have hfXY_fin : ∫⁻ p, ‖fXY p‖ₑ ∂(μI.prod P) < ⊤ := by
    rw [MeasureTheory.lintegral_prod _ hfXY_meas.eNorm.aemeasurable]
    have hle : ∀ᵐ z ∂μI, ∫⁻ om, ‖fXY (z, om)‖ₑ ∂P ≤
        ENNReal.ofReal (C * (R ^ (2 * H.1) + ‖gFrac‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      refine (lintegral_enorm_mul_le_of_bound hC_nonneg (fun om ↦ ?_) (hB_sq_int_ble z)
        hY_sq_int).trans (ENNReal.ofReal_le_ofReal ?_)
      · simpa [fXY, norm_mul, Real.norm_eq_abs, mul_assoc] using
          mul_le_mul_of_nonneg_right (hC_bd z hz) (by positivity : 0 ≤ |B_H z om| * |Y om|)
      · rw [hB_sq_int z, hY_sq_eq]
        have hrpow : |z| ^ (2 * H.1) ≤ R ^ (2 * H.1) :=
          Real.rpow_le_rpow (abs_nonneg z) (abs_le.mpr hz) (by linarith [H.2.1])
        exact mul_le_mul_of_nonneg_left (add_le_add hrpow le_rfl) hC_nonneg
    calc ∫⁻ z, ∫⁻ om, ‖fXY (z, om)‖ₑ ∂P ∂μI
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C * (R ^ (2 * H.1) + ‖gFrac‖ ^ 2)) ∂μI :=
          lintegral_mono_ae hle
      _ = ENNReal.ofReal (C * (R ^ (2 * H.1) + ‖gFrac‖ ^ 2)) * μI Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μI _)
  have hfXY_int : Integrable fXY (μI.prod P) := ⟨hfXY_meas.aestronglyMeasurable, hfXY_fin⟩
  let fXX (p : (ℝ × ℝ) × Ω) : ℝ :=
    ((-deriv g p.1.1) * B_H p.1.1 p.2) * ((-deriv g p.1.2) * B_H p.1.2 p.2)
  have hfXX_meas : Measurable fXX :=
    ((hdg_cont.measurable.comp (measurable_fst.comp measurable_fst)).mul
      (hB.measurable_uncurry.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      ((hdg_cont.measurable.comp (measurable_snd.comp measurable_fst)).mul
        (hB.measurable_uncurry.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hfXX_fin : ∫⁻ p, ‖fXX p‖ₑ ∂((μI.prod μI).prod P) < ⊤ := by
    rw [MeasureTheory.lintegral_prod _ hfXX_meas.eNorm.aemeasurable]
    have hae : ∀ᵐ p ∂(μI.prod μI), p ∈ I ×ˢ I := by
      simp only [μI, MeasureTheory.Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hle : ∀ᵐ p ∂(μI.prod μI),
        ∫⁻ om, ‖fXX (p, om)‖ₑ ∂P ≤ ENNReal.ofReal (C * C * (R ^ (2 * H.1) + R ^ (2 * H.1))) := by
      filter_upwards [hae] with p hp
      refine (lintegral_enorm_mul_le_of_bound (mul_nonneg hC_nonneg hC_nonneg) (fun om ↦ ?_)
        (hB_sq_int_ble p.1) (hB_sq_int_ble p.2)).trans (ENNReal.ofReal_le_ofReal ?_)
      · rw [show ‖fXX (p, om)‖ = (‖-deriv g p.1‖ * ‖-deriv g p.2‖) *
            (|B_H p.1 om| * |B_H p.2 om|) by simp only [fXX, norm_mul, Real.norm_eq_abs]; ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hC_bd p.1 hp.1) (hC_bd p.2 hp.2) (norm_nonneg _) hC_nonneg)
          (by positivity)
      · rw [hB_sq_int p.1, hB_sq_int p.2]
        have hr1 : |p.1| ^ (2 * H.1) ≤ R ^ (2 * H.1) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hp.1) (by linarith [H.2.1])
        have hr2 : |p.2| ^ (2 * H.1) ≤ R ^ (2 * H.1) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hp.2) (by linarith [H.2.1])
        exact mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) (mul_nonneg hC_nonneg hC_nonneg)
    calc ∫⁻ p, ∫⁻ om, ‖fXX (p, om)‖ₑ ∂P ∂(μI.prod μI)
        ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (C * C * (R ^ (2 * H.1) + R ^ (2 * H.1)))
            ∂(μI.prod μI) := lintegral_mono_ae hle
      _ = ENNReal.ofReal (C * C * (R ^ (2 * H.1) + R ^ (2 * H.1))) *
            (μI.prod μI) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μI.prod μI) _)
  have hfXX_int : Integrable fXX ((μI.prod μI).prod P) :=
    ⟨hfXX_meas.aestronglyMeasurable, hfXX_fin⟩
  have hXY_int : Integrable (fun om ↦ X om * Y om) P := by
    have hint := hfXY_int.integral_prod_right
    have heq : (fun om ↦ ∫ z, fXY (z, om) ∂μI) = fun om ↦ X om * Y om := by
      ext om; simp only [fXY, integral_mul_const, hX_eq om]
    rwa [heq] at hint
  have hXX_int : Integrable (fun om ↦ X om * X om) P := by
    have hint := hfXX_int.integral_prod_right
    have heq : (fun om ↦ ∫ p, fXX (p, om) ∂(μI.prod μI)) = fun om ↦ X om * X om := by
      ext om; simp only [fXX]
      rw [MeasureTheory.integral_prod_mul (fun z ↦ -deriv g z * B_H z om)
        (fun z ↦ -deriv g z * B_H z om), hX_eq om]
    rwa [heq] at hint
  have hYY_int : Integrable (fun om ↦ Y om * Y om) P := hW_iso.integrable_mul gFrac gFrac
  have hXY_eq : ∫ om, X om * Y om ∂P = ‖gFrac‖ ^ 2 := by
    have heq1 : ∫ om, X om * Y om ∂P = ∫ om, ∫ z, fXY (z, om) ∂μI ∂P := by
      congr 1; ext om; simp only [fXY, integral_mul_const, hX_eq om]
    rw [heq1, ← MeasureTheory.integral_prod_symm _ hfXY_int,
      MeasureTheory.integral_prod _ hfXY_int]
    have heq2 : (fun z ↦ ∫ om, fXY (z, om) ∂P) =
        fun z ↦ (-deriv g z) * inner ℝ (fracIndicator H z) gFrac := by
      ext z; simp only [fXY, mul_assoc, integral_const_mul, hBY_mul_eq z]
    rw [heq2, hsetInt, integral_neg_deriv_mul_inner_fracIndicator H hg hgc gFrac,
      real_inner_self_eq_norm_sq]
  have hXX_eq : ∫ om, X om * X om ∂P = ‖gFrac‖ ^ 2 := by
    have heq1 : ∫ om, X om * X om ∂P = ∫ om, ∫ p, fXX (p, om) ∂(μI.prod μI) ∂P := by
      congr 1; ext om; simp only [fXX]
      rw [MeasureTheory.integral_prod_mul (fun z ↦ -deriv g z * B_H z om)
        (fun z ↦ -deriv g z * B_H z om), hX_eq om]
    rw [heq1, ← MeasureTheory.integral_prod_symm _ hfXX_int,
      MeasureTheory.integral_prod _ hfXX_int,
      MeasureTheory.integral_prod _ hfXX_int.integral_prod_left]
    have hinner1 : (fun z₁ ↦ ∫ z₂, ∫ om, fXX ((z₁, z₂), om) ∂P ∂μI) =
        fun z₁ ↦ (-deriv g z₁) * inner ℝ (fracIndicator H z₁) gFrac := by
      ext z₁
      have heq_z2 : (fun z₂ ↦ ∫ om, fXX ((z₁, z₂), om) ∂P) =
          fun z₂ ↦ (-deriv g z₁) * ((-deriv g z₂) *
            inner ℝ (fracIndicator H z₂) (fracIndicator H z₁)) := by
        ext z₂
        have hfac : (fun om ↦ fXX ((z₁, z₂), om)) =
            fun om ↦ (-deriv g z₁ * -deriv g z₂) * (B_H z₁ om * B_H z₂ om) := by
          ext om; simp only [fXX]; ring
        rw [hfac, integral_const_mul, hB_mul_eq z₁ z₂, real_inner_comm]
        ring
      rw [heq_z2, integral_const_mul, hsetInt,
        integral_neg_deriv_mul_inner_fracIndicator H hg hgc (fracIndicator H z₁),
        real_inner_comm]
    rw [hinner1, hsetInt, integral_neg_deriv_mul_inner_fracIndicator H hg hgc gFrac,
      real_inner_self_eq_norm_sq]
  have hdiff_eq : (fun om ↦ (X om - Y om) ^ 2) =
      fun om ↦ X om * X om - 2 * (X om * Y om) + Y om * Y om := by ext om; ring
  have hXY2_int : Integrable (fun om ↦ X om * X om - 2 * (X om * Y om)) P :=
    hXX_int.sub (hXY_int.const_mul 2)
  have hdiff_int : Integrable (fun om ↦ (X om - Y om) ^ 2) P := by
    rw [hdiff_eq]; exact hXY2_int.add hYY_int
  have hdiff_zero : ∫ om, (X om - Y om) ^ 2 ∂P = 0 := by
    rw [hdiff_eq, integral_add hXY2_int hYY_int, integral_sub hXX_int (hXY_int.const_mul 2),
      integral_const_mul, hXX_eq, hXY_eq,
      show ∫ om, Y om * Y om ∂P = ‖gFrac‖ ^ 2 by simpa [sq] using hY_sq_eq]
    ring
  have hae_sq : (fun om ↦ (X om - Y om) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun om ↦ sq_nonneg _) hdiff_int).mp hdiff_zero
  filter_upwards [hae_sq] with om hom
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)

/-- Mollified fractional white noise agrees almost surely with evaluating `W_H` on the shifted
mollifier. -/
theorem mollifiedFracWhiteNoise_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) (n : ℕ) (x : ℝ) :
    (fun om ↦ mollifiedWhiteNoise ρ B_H n x om) =ᵐ[P]
      W_H (toFracSpace H (fun y ↦ ρ n (x - y)) (memFracSpace_mollifier_sub H hρ n x)) := by
  let g : ℝ → ℝ := fun y ↦ ρ n (x - y)
  have hg : ContDiff ℝ 1 g :=
    ((hρ.contDiff n).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g :=
    (hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft x)
  have hderiv : ∀ y, -deriv g y = deriv (ρ n) (x - y) := fun y ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := (hasDerivAt_id y).const_sub x
    have hd2 : HasDerivAt (ρ n) (deriv (ρ n) (x - y)) (x - y) :=
      ((hρ.contDiff n).differentiable (by simp) (x - y)).hasDerivAt
    have hd : HasDerivAt g (deriv (ρ n) (x - y) * (-1)) y := hd2.comp y hd1
    rw [hd.deriv]
    ring
  have h_eq :
      (fun om ↦ mollifiedWhiteNoise ρ B_H n x om) = fun om ↦ ∫ y, (-deriv g y) * B_H y om := by
    ext om
    simp only [mollifiedWhiteNoise_apply, hderiv]
  rw [h_eq]
  exact integral_neg_deriv_mul_BH_ae_eq hW hB hg hgc

/-- **Fractional Stochastic Fubini**: integrating a compactly supported `L^1` kernel `k` against
mollified fractional white noise agrees `P`-almost surely with `W_H (mollifyKernel k (ρ n))`
(`tricomiARXIV.tex:603–605`). -/
theorem integral_mul_mollifiedFracWhiteNoise_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ)
    {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) (n : ℕ) {k : ℝ → ℝ} (hk : Integrable k volume)
    (hkc : HasCompactSupport k) :
    (fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B_H n y om) =ᵐ[P]
      W_H (toFracSpace H (mollifyKernel k (ρ n))
        (memFracSpace_mollifyKernel H hρ n hk hkc)) := by
  have hmoll_diff : ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel k (ρ n)) :=
    (mollifyKernel_contDiff hk hkc (hρ.contDiff n) (hρ.hasCompactSupport n)).1
  have hmoll_supp : HasCompactSupport (mollifyKernel k (ρ n)) :=
    (mollifyKernel_contDiff hk hkc (hρ.contDiff n) (hρ.hasCompactSupport n)).2
  have hmoll_eq_conv :
      mollifyKernel k (ρ n) = k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun u ↦ ρ n (-u)) := by
    ext z
    simp [mollifyKernel_apply, convolution, ContinuousLinearMap.lsmul_apply]
  have hderiv_moll (z : ℝ) :
      -deriv (mollifyKernel k (ρ n)) z = ∫ y, k y * deriv (ρ n) (y - z) := by
    let ρneg : ℝ → ℝ := fun u ↦ ρ n (-u)
    have hρneg_c1 : ContDiff ℝ 1 ρneg :=
      ((hρ.contDiff n).of_le (by simp)).comp contDiff_neg
    have hρneg_supp : HasCompactSupport ρneg :=
      (hρ.hasCompactSupport n).comp_homeomorph (Homeomorph.neg ℝ)
    have hconv_deriv := HasCompactSupport.hasDerivAt_convolution_right
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      hk.locallyIntegrable hρneg_supp hρneg_c1 z
    rw [← hmoll_eq_conv] at hconv_deriv
    have hρneg_deriv (w : ℝ) : deriv ρneg w = -deriv (ρ n) (-w) := by
      have hd : HasDerivAt (ρ n) (deriv (ρ n) (-w)) (-w) :=
        ((hρ.contDiff n).differentiable (by simp) (-w)).hasDerivAt
      have hd' : HasDerivAt ρneg (deriv (ρ n) (-w) * (-1)) w := hd.comp w (hasDerivAt_neg w)
      rw [hd'.deriv]
      ring
    rw [hconv_deriv.deriv]
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hρneg_deriv, mul_neg,
      neg_sub, integral_neg, neg_neg]
  obtain ⟨R₁, hR₁⟩ := hkc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR₁_pos : 0 < max R₁ 1 := by positivity
  have hk_ball : tsupport k ⊆ Metric.closedBall 0 (max R₁ 1) :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left R₁ 1))
  have hderiv_supp : HasCompactSupport (deriv (ρ n)) := (hρ.hasCompactSupport n).deriv
  obtain ⟨R₂, hR₂⟩ := hderiv_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hR₂_pos : 0 < max R₂ 1 := by positivity
  have hd_ball : tsupport (deriv (ρ n)) ⊆ Metric.closedBall 0 (max R₂ 1) :=
    hR₂.trans (Metric.closedBall_subset_closedBall (le_max_left R₂ 1))
  have hd_cont : Continuous (deriv (ρ n)) := (hρ.contDiff n).continuous_deriv (by simp)
  obtain ⟨C₁₀, hC₁₀⟩ :=
    (isCompact_closedBall (0 : ℝ) (max R₂ 1)).exists_bound_of_continuousOn hd_cont.continuousOn
  let C₁ : ℝ := max C₁₀ 0
  have hC₁_nonneg : 0 ≤ C₁ := le_max_right C₁₀ 0
  have hC₁_bd : ∀ w, ‖deriv (ρ n) w‖ ≤ C₁ := fun w ↦ by
    by_cases hw : w ∈ Metric.closedBall (0 : ℝ) (max R₂ 1)
    · exact (hC₁₀ w hw).trans (le_max_left C₁₀ 0)
    · have hw_tsupp : w ∉ tsupport (deriv (ρ n)) := fun hmem ↦ hw (hd_ball hmem)
      simp [image_eq_zero_of_notMem_tsupport hw_tsupp, hC₁_nonneg]
  let M : ℝ := max R₁ 1 + max R₂ 1
  have hpath (om : Ω) :
      ∫ y, k y * mollifiedWhiteNoise ρ B_H n y om =
        ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B_H z om := by
    obtain ⟨C₂₀, hC₂₀⟩ :=
      (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn
        (hB.continuous om).continuousOn
    let C₂ : ℝ := max C₂₀ 0
    have hC₂_nonneg : 0 ≤ C₂ := le_max_right C₂₀ 0
    let F (p : ℝ × ℝ) : ℝ := k p.1 * (deriv (ρ n) (p.1 - p.2) * B_H p.2 om)
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ k p.1) (volume.prod volume) :=
        hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : Continuous (fun p : ℝ × ℝ ↦ deriv (ρ n) (p.1 - p.2) * B_H p.2 om) :=
        (hd_cont.comp (continuous_fst.sub continuous_snd)).mul
          ((hB.continuous om).comp continuous_snd)
      exact hm1.mul hm2.aestronglyMeasurable
    have hdom_int :
        Integrable (fun p : ℝ × ℝ ↦
          (‖k p.1‖ * (C₁ * C₂)) *
            (Metric.closedBall (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ)) p.2)
          (volume.prod volume) := by
      refine (hk.norm.mul_const (C₁ * C₂)).mul_prod ?_
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : ℝ) M)
    have hF_bd : ∀ p : ℝ × ℝ, ‖F p‖ ≤
        (‖k p.1‖ * (C₁ * C₂)) *
          (Metric.closedBall (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      intro ⟨y, z⟩
      by_cases hy : y ∈ tsupport k
      · by_cases hyz : y - z ∈ tsupport (deriv (ρ n))
        · have hz_mem : z ∈ Metric.closedBall (0 : ℝ) M := by
            have h1 : |y| ≤ max R₁ 1 := by
              simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hk_ball hy)
            have h2 : |y - z| ≤ max R₂ 1 := by
              simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hd_ball hyz)
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            calc |z| = |y - (y - z)| := by ring_nf
              _ ≤ |y| + |y - z| := abs_sub _ _
              _ ≤ M := add_le_add h1 h2
          rw [Set.indicator_of_mem hz_mem, mul_one]
          have hB_le : ‖B_H z om‖ ≤ C₂ := (hC₂₀ z hz_mem).trans (le_max_left C₂₀ 0)
          calc ‖F (y, z)‖ = ‖k y‖ * (‖deriv (ρ n) (y - z)‖ * ‖B_H z om‖) := by
                simp only [F, norm_mul]
            _ ≤ ‖k y‖ * (C₁ * C₂) := by
                gcongr
                exact hC₁_bd (y - z)
        · have hzero : deriv (ρ n) (y - z) = 0 := image_eq_zero_of_notMem_tsupport hyz
          simp only [F, hzero, zero_mul, mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hC₁_nonneg hC₂_nonneg))
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      · have hzero : k y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [F, hzero]
    have hF_int : Integrable F (volume.prod volume) :=
      hdom_int.mono' hF_meas (.of_forall hF_bd)
    calc ∫ y, k y * mollifiedWhiteNoise ρ B_H n y om
        = ∫ y, ∫ z, F (y, z) := by
          congr 1; ext y
          simp only [mollifiedWhiteNoise_apply, F, integral_const_mul]
      _ = ∫ z, ∫ y, F (y, z) := by
          rw [← MeasureTheory.integral_prod _ hF_int, MeasureTheory.integral_prod_symm _ hF_int]
      _ = ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B_H z om := by
          congr 1; ext z
          simp only [F, ← mul_assoc, integral_mul_const, hderiv_moll z]
  have heq_fn : (fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B_H n y om) =
      fun om ↦ ∫ z, (-deriv (mollifyKernel k (ρ n)) z) * B_H z om :=
    funext hpath
  rw [heq_fn]
  exact integral_neg_deriv_mul_BH_ae_eq hW hB (hmoll_diff.of_le (by simp)) hmoll_supp

end MollifiedFracNoise

/-! ### 3. Corollary 1.6 (`\label{corollary}`, `\eqref{SPDE frac}`) -/

section Corollary16

/-- Solution predicate for the perturbed Tricomi SPDE `\eqref{SPDE frac}` with fractional Gaussian
white noise initial velocity `W_H` (`H ∈ (1 / 2, 1)`) in the sense of Definition 1.2
(`tricomiARXIV.tex:223–241, 292–303`). -/
def SolvesTricomiPerturbedFracSPDE {Ω : Type*} [MeasurableSpace Ω]
    (H : Set.Ioo (1 / 2 : ℝ) 1) (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ))
    (P : Measure Ω) (B_H : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) : Prop :=
  IsContinuousTwoSidedFBM H W_H P B_H ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
      (Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ →
          ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
            (∀ n om, IsClassicalTricomiPerturbedSol
              (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om)) →
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)

/-- Definitional expansion of `SolvesTricomiPerturbedFracSPDE`. -/
theorem solvesTricomiPerturbedFracSPDE_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Set.Ioo (1 / 2 : ℝ) 1) (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ))
    (P : Measure Ω) (B_H : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) :
    SolvesTricomiPerturbedFracSPDE H W_H P B_H V =
      (IsContinuousTwoSidedFBM H W_H P B_H ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
          (Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
            ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ →
              ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
                (∀ n om, IsClassicalTricomiPerturbedSol
                  (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om)) →
                Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `SolvesTricomiPerturbedFracSPDE`. -/
@[simp]
theorem solvesTricomiPerturbedFracSPDE_iff {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)}
    {P : Measure Ω} {B_H : ℝ → Ω → ℝ} {V : ℝ → ℝ → Ω → ℝ} :
    SolvesTricomiPerturbedFracSPDE H W_H P B_H V ↔
      (IsContinuousTwoSidedFBM H W_H P B_H ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ,
          (Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
            ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ →
              ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
                (∀ n om, IsClassicalTricomiPerturbedSol
                  (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om)) →
                Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Explicit Wiener integral solution `\eqref{zq}` to the perturbed Tricomi SPDE
`\eqref{SPDE frac}` with fractional Gaussian white noise `W_H`. -/
def tricomiPerturbedFracSol {Ω : Type*} (H : Set.Ioo (1 / 2 : ℝ) 1)
    (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) : ℝ :=
  W_H (toFracSpace H (tricomiPerturbedKernel t x) (tricomiPerturbedKernel_memFracSpace H t x)) om

/-- Definitional expansion of `tricomiPerturbedFracSol`. -/
theorem tricomiPerturbedFracSol_def {Ω : Type*} (H : Set.Ioo (1 / 2 : ℝ) 1)
    (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) :
    tricomiPerturbedFracSol H W_H t x =
      W_H (toFracSpace H (tricomiPerturbedKernel t x)
        (tricomiPerturbedKernel_memFracSpace H t x)) := by rfl

/-- Pointwise evaluation of `tricomiPerturbedFracSol`. -/
@[simp]
theorem tricomiPerturbedFracSol_apply {Ω : Type*} (H : Set.Ioo (1 / 2 : ℝ) 1)
    (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    tricomiPerturbedFracSol H W_H t x om =
      W_H (toFracSpace H (tricomiPerturbedKernel t x)
        (tricomiPerturbedKernel_memFracSpace H t x)) om := by rfl

private lemma tricomiPerturbedFracSol_sub_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Vn : ℕ → ℝ → ℝ → Ω → ℝ}
    (hVn : ∀ n om, IsClassicalTricomiPerturbedSol
      (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om)) (n : ℕ) :
    let hk := tricomiPerturbedKernel_integrable t x
    let hkc := tricomiPerturbedKernel_hasCompactSupport t x
    let hkn := memFracSpace_mollifyKernel H hρ n hk hkc
    let hk0 := tricomiPerturbedKernel_memFracSpace H t x
    let hdiff := hkn.sub H.2 hk0
    (fun om ↦ Vn n t x om - tricomiPerturbedFracSol H W_H t x om) =ᵐ[P]
      W_H (toFracSpace H
        (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
          tricomiPerturbedKernel t x z) hdiff) := by
  have hk := tricomiPerturbedKernel_integrable t x
  have hkc := tricomiPerturbedKernel_hasCompactSupport t x
  have hVn_eq (om : Ω) :
      Vn n t x om = ∫ y, tricomiPerturbedKernel t x y * mollifiedWhiteNoise ρ B_H n y om := by
    have huniq := isClassicalTricomiPerturbedSol_unique (hVn n om)
      (tricomiPerturbedSol_isClassical (mollifiedFracWhiteNoise_contDiff_two hρ hB n om)) t ht x
    rw [huniq, tricomiPerturbedSol_eq_integral _ ht x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    ring
  have hVn_ae : (fun om ↦ Vn n t x om) =ᵐ[P]
      W_H (toFracSpace H (mollifyKernel (tricomiPerturbedKernel t x) (ρ n))
        (memFracSpace_mollifyKernel H hρ n hk hkc)) := by
    rw [funext hVn_eq]
    exact integral_mul_mollifiedFracWhiteNoise_ae_eq hρ hW hB n hk hkc
  filter_upwards [hVn_ae] with om hom
  rw [hom, tricomiPerturbedFracSol_apply, ← Pi.sub_apply, ← map_sub,
    ← toFracSpace_sub H (memFracSpace_mollifyKernel H hρ n hk hkc)
      (tricomiPerturbedKernel_memFracSpace H t x)]
  rfl

private lemma tendsto_norm_mollify_tricomiPerturbedKernel (H : Set.Ioo (1 / 2 : ℝ) 1)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) (t x : ℝ) :
    let hk := tricomiPerturbedKernel_integrable t x
    let hkc := tricomiPerturbedKernel_hasCompactSupport t x
    let hk0 := tricomiPerturbedKernel_memFracSpace H t x
    Tendsto (fun n ↦ ‖toFracSpace H
      (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
        tricomiPerturbedKernel t x z) ((memFracSpace_mollifyKernel H hρ n hk hkc).sub H.2 hk0)‖)
      atTop (𝓝 0) := by
  have hk := tricomiPerturbedKernel_integrable t x
  have hkc := tricomiPerturbedKernel_hasCompactSupport t x
  have hk0 := tricomiPerturbedKernel_memFracSpace H t x
  have hp1 : 1 ≤ 1 / H.1 := (one_le_div (by linarith [H.2.1])).mpr H.2.2.le
  have hp2 : 1 / H.1 < 2 := by rw [div_lt_iff₀ (by linarith [H.2.1])]; linarith [H.2.1]
  have hp_enn1 : 1 ≤ ENNReal.ofReal (1 / H.1) := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_top : ENNReal.ofReal (1 / H.1) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hk_lp : MemLp (tricomiPerturbedKernel t x) (ENNReal.ofReal (1 / H.1)) volume :=
    tricomiPerturbedKernel_memLp t x hp1 hp2
  have h_tend_lp := mollifyKernel_tendsto_eLpNorm hρ hp_enn1 hp_top hk_lp
  have h_tend_real : Tendsto (fun n ↦ hlsConst H *
      (eLpNorm (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
        tricomiPerturbedKernel t x z) (ENNReal.ofReal (1 / H.1)) volume).toReal)
      atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend_lp
    simpa [ENNReal.toReal_zero, mul_zero] using h0.const_mul (hlsConst H)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_tend_real
  have hkn_lp : MemLp (mollifyKernel (tricomiPerturbedKernel t x) (ρ n))
      (ENNReal.ofReal (1 / H.1)) volume :=
    mollifyKernel_memLp (ENNReal.ofReal (1 / H.1)) hk hkc (hρ.contDiff n)
      (hρ.hasCompactSupport n)
  exact norm_toFracSpace_le_of_memLp H (hkn_lp.sub hk_lp) _

/-- Explicit `L^2(Ω)` second-moment convergence of the mollified solutions to
`tricomiPerturbedFracSol` (`tricomiARXIV.tex:603–619`). -/
theorem tricomiPerturbedFracSol_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Vn : ℕ → ℝ → ℝ → Ω → ℝ}
    (hVn : ∀ n om, IsClassicalTricomiPerturbedSol
      (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om)) :
    Tendsto (fun n ↦ ∫ om, (Vn n t x om - tricomiPerturbedFracSol H W_H t x om) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hk := tricomiPerturbedKernel_integrable t x
  have hkc := tricomiPerturbedKernel_hasCompactSupport t x
  have hk0 := tricomiPerturbedKernel_memFracSpace H t x
  have heq (n : ℕ) :
      ∫ om, (Vn n t x om - tricomiPerturbedFracSol H W_H t x om) ^ 2 ∂P =
        ‖toFracSpace H (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
          tricomiPerturbedKernel t x z)
          ((memFracSpace_mollifyKernel H hρ n hk hkc).sub H.2 hk0)‖ ^ 2 := by
    have hae := tricomiPerturbedFracSol_sub_ae_eq hW hB ht x hρ hVn n
    have hae_sq : (fun om ↦ (Vn n t x om - tricomiPerturbedFracSol H W_H t x om) ^ 2) =ᵐ[P]
        fun om ↦ W_H (toFracSpace H
          (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
            tricomiPerturbedKernel t x z)
          ((memFracSpace_mollifyKernel H hρ n hk hkc).sub H.2 hk0)) om ^ 2 :=
      hae.mono fun om h ↦ by dsimp only at h ⊢; rw [h]
    rw [integral_congr_ae hae_sq, hW.integral_sq]
  simp_rw [heq]
  have ht0 := tendsto_norm_mollify_tricomiPerturbedKernel H hρ t x
  simpa using ht0.pow 2

/-- **Corollary 1.6 (Existence, `tricomiARXIV.tex:292–303`)**: `tricomiPerturbedFracSol` solves
`\eqref{SPDE frac}` in the sense of Definition 1.2 for every `H ∈ (1 / 2, 1)`. -/
theorem tricomiPerturbedFracSol_solves {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {B_H : ℝ → Ω → ℝ}
    (hB : IsContinuousTwoSidedFBM H W_H P B_H) :
    SolvesTricomiPerturbedFracSPDE H W_H P B_H (tricomiPerturbedFracSol H W_H) := by
  refine ⟨hB, fun t ht x ↦ ?_⟩
  refine ⟨⟨hW.measurable _, hW.memLp _ (by norm_num)⟩, fun ρ hρ Vn hVn ↦ ?_⟩
  have hk := tricomiPerturbedKernel_integrable t x
  have hkc := tricomiPerturbedKernel_hasCompactSupport t x
  have hk0 := tricomiPerturbedKernel_memFracSpace H t x
  have heLp (n : ℕ) :
      eLpNorm (fun om ↦ Vn n t x om - tricomiPerturbedFracSol H W_H t x om) 2 P =
        ENNReal.ofReal ‖toFracSpace H
          (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
            tricomiPerturbedKernel t x z)
          ((memFracSpace_mollifyKernel H hρ n hk hkc).sub H.2 hk0)‖ := by
    let v := toFracSpace H
      (fun z ↦ mollifyKernel (tricomiPerturbedKernel t x) (ρ n) z -
        tricomiPerturbedKernel t x z) ((memFracSpace_mollifyKernel H hρ n hk hkc).sub H.2 hk0)
    have hae := tricomiPerturbedFracSol_sub_ae_eq hW hB ht x hρ hVn n
    rw [eLpNorm_congr_ae hae]
    have htoReal : (eLpNorm (W_H v) 2 P).toReal = ‖v‖ := by
      have hnorm : ‖hW.isIsonormalProcess.toL2Isometry v‖ = ‖v‖ :=
        hW.isIsonormalProcess.norm_toL2Isometry v
      rw [← hnorm, Lp.norm_def,
        eLpNorm_congr_ae (hW.isIsonormalProcess.coeFn_toL2Isometry v)]
    rw [← htoReal, ENNReal.ofReal_toReal (hW.memLp v (by norm_num)).eLpNorm_lt_top.ne]
  simp_rw [heLp]
  simpa using ENNReal.tendsto_ofReal (tendsto_norm_mollify_tricomiPerturbedKernel H hρ t x)

/-- **Corollary 1.6 (Uniqueness, `tricomiARXIV.tex:292–303`)**: any two solutions to
`\eqref{SPDE frac}` agree `P`-almost surely at every `(t, x)` with `t ≥ 0`. -/
theorem solvesTricomiPerturbedFracSPDE_unique {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B_H : ℝ → Ω → ℝ} {V₁ V₂ : ℝ → ℝ → Ω → ℝ}
    (h₁ : SolvesTricomiPerturbedFracSPDE H W_H P B_H V₁)
    (h₂ : SolvesTricomiPerturbedFracSPDE H W_H P B_H V₂) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, V₁ t x =ᵐ[P] V₂ t x := by
  have hB : IsContinuousTwoSidedFBM H W_H P B_H := h₁.1
  obtain ⟨ρ, hρ⟩ := exists_isMollifierSeq
  let Vn : ℕ → ℝ → ℝ → Ω → ℝ := fun n s z om ↦
    tricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) s z
  have hVn : ∀ n om, IsClassicalTricomiPerturbedSol
      (fun y ↦ mollifiedWhiteNoise ρ B_H n y om) (fun s z ↦ Vn n s z om) :=
    fun n om ↦ tricomiPerturbedSol_isClassical (mollifiedFracWhiteNoise_contDiff_two hρ hB n om)
  intro t ht x
  obtain ⟨_, htend1⟩ := h₁.2 t ht x
  obtain ⟨_, htend2⟩ := h₂.2 t ht x
  have hl1 := htend1 ρ hρ Vn hVn
  have hl2 := htend2 ρ hρ Vn hVn
  have hsum : Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V₁ t x om) 2 P +
      eLpNorm (fun om ↦ Vn n t x om - V₂ t x om) 2 P) atTop (𝓝 0) := by
    simpa using hl1.add hl2
  have hle (n : ℕ) :
      eLpNorm (fun om ↦ V₁ t x om - V₂ t x om) 2 P ≤
        eLpNorm (fun om ↦ Vn n t x om - V₁ t x om) 2 P +
          eLpNorm (fun om ↦ Vn n t x om - V₂ t x om) 2 P := by
    have hsub_eq : (fun om ↦ V₁ t x om - V₂ t x om) =
        (fun om ↦ V₁ t x om - Vn n t x om) + (fun om ↦ Vn n t x om - V₂ t x om) := by
      ext om; simp only [Pi.add_apply]; ring
    have htri :
        eLpNorm ((fun om ↦ V₁ t x om - Vn n t x om) + (fun om ↦ Vn n t x om - V₂ t x om)) 2 P ≤
          eLpNorm (fun om ↦ V₁ t x om - Vn n t x om) 2 P +
            eLpNorm (fun om ↦ Vn n t x om - V₂ t x om) 2 P :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hneg : eLpNorm (fun om ↦ V₁ t x om - Vn n t x om) 2 P =
        eLpNorm (fun om ↦ Vn n t x om - V₁ t x om) 2 P := by
      rw [show (fun om ↦ V₁ t x om - Vn n t x om) = -(fun om ↦ Vn n t x om - V₁ t x om) from
        funext fun om ↦ by simp, eLpNorm_neg]
    rw [hsub_eq, ← hneg]
    exact htri
  have hzero : eLpNorm (fun om ↦ V₁ t x om - V₂ t x om) 2 P = 0 :=
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hsum (.of_forall hle))
  have hae := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
  exact hae.mono fun om h ↦ sub_eq_zero.mp h

/-- The fractional SPDE solution `tricomiPerturbedFracSol` is a centered Gaussian random field on
`ℝ × ℝ`. -/
theorem tricomiPerturbedFracSol_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) :
    ProbabilityTheory.IsGaussianProcess
      (fun p : ℝ × ℝ ↦ tricomiPerturbedFracSol H W_H p.1 p.2) P :=
  hW.isGaussianProcess (fun p : ℝ × ℝ ↦
    toFracSpace H (tricomiPerturbedKernel p.1 p.2)
      (tricomiPerturbedKernel_memFracSpace H p.1 p.2))

/-- Exact `L^2(Ω)` second moment of `tricomiPerturbedFracSol` via the Selberg-type Beta integral
(`tricomiARXIV.tex:607–611`). -/
theorem tricomiPerturbedFracSol_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ om, tricomiPerturbedFracSol H W_H t x om ^ 2 ∂P =
      (H.1 / 2) * (t ^ 2) ^ (2 * H.1 - 1) * ProbabilityTheory.beta (1 / 2) (2 * H.1 - 1) := by
  rw [tricomiPerturbedFracSol_def, hW.integral_sq, norm_sq_toFracSpace]
  have hfac : (fun p : ℝ × ℝ ↦ tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
      fracKernel H.1 p.1 p.2) = fun p ↦ (H.1 * (2 * H.1 - 1)) *
      (tricomiPerturbedKernel t x p.1 * tricomiPerturbedKernel t x p.2 *
        |p.1 - p.2| ^ (2 * H.1 - 2)) := by
    ext p; rw [fracKernel_apply]; ring
  rw [hfac, integral_const_mul, tricomiPerturbedKernel_selberg_integral_eq H ht x]
  field_simp [show H.1 * 2 - 1 ≠ 0 by linarith [H.2.1]]

/-- Exact variance identity for `tricomiPerturbedFracSol` (`t ≥ 0`, `x : ℝ`). -/
theorem tricomiPerturbedFracSol_variance {Ω : Type*} [MeasurableSpace Ω]
    {H : Set.Ioo (1 / 2 : ℝ) 1} {W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsFractionalWhiteNoise H W_H P) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ProbabilityTheory.variance (tricomiPerturbedFracSol H W_H t x) P =
      (H.1 / 2) * (t ^ 2) ^ (2 * H.1 - 1) * ProbabilityTheory.beta (1 / 2) (2 * H.1 - 1) := by
  have h0 : ∫ om, tricomiPerturbedFracSol H W_H t x om ∂P = 0 := by
    rw [tricomiPerturbedFracSol_def]; exact hW.integral_eq_zero _
  have hm : AEMeasurable (tricomiPerturbedFracSol H W_H t x) P := by
    rw [tricomiPerturbedFracSol_def]; exact (hW.measurable _).aemeasurable
  rw [ProbabilityTheory.variance_of_integral_eq_zero hm h0]
  exact tricomiPerturbedFracSol_integral_sq hW ht x

/-- **Joint intended-domain non-vacuity witness for Corollary 1.6**: for every Hurst parameter
`H ∈ (1 / 2, 1)`, there exist a probability space `(Ω, P)`, a fractional Gaussian white noise
`W_H`, a continuous two-sided fractional Brownian motion `B_H`, and a solution `V` to
`\eqref{SPDE frac}` in the sense of Definition 1.2. -/
theorem corollary_1_6_nonvacuity :
    ∀ H : Set.Ioo (1 / 2 : ℝ) 1,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (W_H : FracSpace H →ₗ[ℝ] (Ω → ℝ)) (B_H : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ),
        IsFractionalWhiteNoise H W_H P ∧
          IsContinuousTwoSidedFBM H W_H P B_H ∧
          SolvesTricomiPerturbedFracSPDE H W_H P B_H V := by
  intro H
  obtain ⟨Ω, mΩ, P, W_H, hW⟩ := exists_isFractionalWhiteNoise H
  obtain ⟨B_H, hB⟩ := exists_isContinuousTwoSidedFBM hW
  exact ⟨Ω, mΩ, P, W_H, B_H, tricomiPerturbedFracSol H W_H, hW, hB,
    tricomiPerturbedFracSol_solves hW hB⟩

end Corollary16

end Papers.arxiv_2509_11753

end
