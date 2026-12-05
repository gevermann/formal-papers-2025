module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17760.Defs
public import Papers.arxiv_2502_17760.DualFrames
public import Papers.arxiv_2502_17760.PushforwardPotentials
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Probabilistic Dual Frame Potentials and Higher-Order Bounds

This module formalizes the general probabilistic dual frame potential lower bound, the
counterexample and sharp equality characterizations for both arbitrary and optimal frame bounds,
the tight-frame specialization, and the strict $2p$-potential and essential-supremum bounds for
arbitrary probabilistic dual frames, all proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `probDualFramePotential_ge_ratio_mul_finrank`: general lower bound
  $\mathrm{PDFP}_\mu(\nu) \ge (A / B) \dim_{\mathbb{R}} E$.
- `theorem_3_7_literal_iff_counterexample`: genuine-carrier counterexample showing that for
  arbitrary non-optimal bounds $0 < A < B$, tightness plus canonical duality does not saturate
  $(A / B) \dim_{\mathbb{R}} E$.
- `probDualFramePotential_eq_ratio_mul_finrank_iff`: sharp equality characterization under
  arbitrary frame bounds $0 < A \le B$ on a nontrivial finite-dimensional space.
- `probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal`: sharp equality characterization
  under optimal frame bounds $(A, B)$ on a nontrivial finite-dimensional space.
- `probDualFramePotential_ge_finrank_of_isTight`,
  `probDualFramePotential_eq_finrank_iff_of_isTight`: tight-frame specialization.
- `probDualFramePotentialENN_ge_ratio_rpow`, `probDualFramePotentialENN_gt_ratio_rpow`,
  `essSup_dual_gt_ratio_rpow`, `probDualFramePotential_rpow_ge_ratio_rpow`,
  `probDualFramePotential_rpow_gt_ratio_rpow`: higher-order $2p$-potential and essential-supremum
  lower bounds for general probabilistic dual frames.

## Source correspondence

- Theorem 3.7 (`dualframepotential2`, `JFAA_25034FIN.tex:618-675`, `arXiv:2502.17760`):
  `probDualFramePotential_ge_ratio_mul_finrank`, `theorem_3_7_literal_iff_counterexample`,
  `probDualFramePotential_eq_ratio_mul_finrank_iff`,
  `probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal`,
  `probDualFramePotential_ge_finrank_of_isTight`,
  `probDualFramePotential_eq_finrank_iff_of_isTight`.
- Corollary 3.8 (`pPotential`, `JFAA_25034FIN.tex:680-706`, `arXiv:2502.17760`):
  `probDualFramePotentialENN_ge_ratio_rpow`, `probDualFramePotentialENN_gt_ratio_rpow`,
  `essSup_dual_gt_ratio_rpow`, `probDualFramePotential_rpow_ge_ratio_rpow`,
  `probDualFramePotential_rpow_gt_ratio_rpow`.

## Formalization Notes

In `JFAA_25034FIN.tex:618-624`, the converse equality condition of `dualframepotential2`
states that $\mathrm{PDFP}_\mu(\nu) = (A / B) n$ holds whenever $\mu$ is tight and
$\nu = (S_\mu^{-1})_\# \mu$; for non-optimal bounds $0 < A < B$, a tight frame satisfies
$\mathrm{PDFP}_\mu((S_\mu^{-1})_\# \mu) = n > (A / B) n$ (`theorem_3_7_literal_iff_counterexample`).
Both sharp repairs (`A = B` under arbitrary bounds and `IsOptimalProbFrameBounds A B μ`) are
proved here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section GeneralDualFramePotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lower frame bound integrated against `ν` gives `A * M_2(ν) ≤ PDFP_μ(ν)`. -/
private theorem lower_mul_secondMoment_le_pdfp {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) :
    A * secondMoment ν ≤ probDualFramePotential μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hint_lhs : Integrable (fun y : E ↦ A * ‖y‖ ^ 2) ν :=
    (integrable_norm_sq_of_hasFiniteMoment hγ.hasFiniteMoment_right).const_mul A
  have hint_rhs : Integrable (fun y : E ↦ ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ) ν :=
    (integrable_inner_sq_prod hμ.hasFiniteMoment hγ.hasFiniteMoment_right).integral_prod_right
  calc
    A * secondMoment ν = ∫ y, A * ‖y‖ ^ 2 ∂ν := by
      rw [secondMoment_def, integral_const_mul]
    _ ≤ ∫ y, ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ ∂ν := by
      refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
      have hlow := hμ.lower_bound y
      simpa only [real_inner_comm] using hlow
    _ = probDualFramePotential μ ν := (probDualFramePotential_def μ ν).symm

/-- Integrability and exact expansion of `∫ ‖q.2 - t • q.1‖ ^ 2 ∂γ` for any scalar `t : ℝ`. -/
private theorem integrable_and_integral_norm_sub_smul_sq {μ ν : Measure E} {γ : Measure (E × E)}
    (hγ : IsProbDualFrameWrt μ ν γ) (t : ℝ) :
    Integrable (fun q : E × E ↦ ‖q.2 - t • q.1‖ ^ 2) γ ∧
      ∫ q, ‖q.2 - t • q.1‖ ^ 2 ∂γ =
        secondMoment ν - 2 * t * (Module.finrank ℝ E : ℝ) + t ^ 2 * secondMoment μ := by
  have : IsProbabilityMeasure μ := hγ.isProbFrame.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hf1 : Integrable (fun q : E × E ↦ ‖q.1‖ ^ 2) γ :=
    hγ.isCoupling.integrable_comp_fst
      (integrable_norm_sq_of_hasFiniteMoment hγ.isProbFrame.hasFiniteMoment)
  have hf2 : Integrable (fun q : E × E ↦ ‖q.2‖ ^ 2) γ :=
    hγ.isCoupling.integrable_comp_snd
      (integrable_norm_sq_of_hasFiniteMoment hγ.hasFiniteMoment_right)
  have hfin : Integrable (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) γ :=
    integrable_inner_of_isCoupling hγ.isProbFrame.hasFiniteMoment
      hγ.hasFiniteMoment_right hγ.isCoupling
  have hpt : ∀ q : E × E,
      ‖q.2 - t • q.1‖ ^ 2 = ‖q.2‖ ^ 2 - 2 * t * ⟪q.1, q.2⟫_ℝ + t ^ 2 * ‖q.1‖ ^ 2 := fun q ↦ by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm q.2 q.1]
    ring
  have hsub_int : Integrable (fun q : E × E ↦ ‖q.2‖ ^ 2 - 2 * t * ⟪q.1, q.2⟫_ℝ) γ :=
    hf2.sub (hfin.const_mul (2 * t))
  have hsum_int :
      Integrable (fun q : E × E ↦ ‖q.2‖ ^ 2 - 2 * t * ⟪q.1, q.2⟫_ℝ + t ^ 2 * ‖q.1‖ ^ 2) γ :=
    hsub_int.add (hf1.const_mul (t ^ 2))
  refine ⟨hsum_int.congr (ae_of_all _ fun q ↦ (hpt q).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hsub_int (hf1.const_mul (t ^ 2)),
    integral_sub hf2 (hfin.const_mul (2 * t)), integral_const_mul, integral_const_mul]
  have h1 : ∫ q, ‖q.1‖ ^ 2 ∂γ = secondMoment μ := by
    rw [secondMoment_def]
    exact hγ.isCoupling.integral_comp_fst (continuous_norm.pow 2).aestronglyMeasurable
  have h2 : ∫ q, ‖q.2‖ ^ 2 ∂γ = secondMoment ν := by
    rw [secondMoment_def]
    exact hγ.isCoupling.integral_comp_snd (continuous_norm.pow 2).aestronglyMeasurable
  rw [h1, h2, integral_inner_eq_finrank hγ]

/-- Lower bound `B⁻¹ * finrank ≤ secondMoment ν` from Cauchy-Schwarz and the upper frame bound. -/
private theorem inv_upper_mul_finrank_le_secondMoment {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) :
    B⁻¹ * (Module.finrank ℝ E : ℝ) ≤ secondMoment ν := by
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have hB : 0 < B := hμ.upper_pos
  have hexp := (integrable_and_integral_norm_sub_smul_sq hγ B⁻¹).2
  have hnn : 0 ≤ ∫ q, ‖q.2 - B⁻¹ • q.1‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  have hMμ : secondMoment μ ≤ (Module.finrank ℝ E : ℝ) * B := by
    rw [secondMoment_def]
    exact hμ.integral_norm_sq_le
  have hterm : B⁻¹ ^ 2 * secondMoment μ ≤ B⁻¹ * (Module.finrank ℝ E : ℝ) := by
    calc
      B⁻¹ ^ 2 * secondMoment μ ≤ B⁻¹ ^ 2 * ((Module.finrank ℝ E : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hMμ (sq_nonneg _)
      _ = B⁻¹ * (Module.finrank ℝ E : ℝ) := by field_simp [hB.ne']
  linarith

/-- For any probabilistic frame $\mu$ with frame bounds $0 < A \le B$ and any probabilistic dual
frame $\nu$ of $\mu$, the probabilistic dual frame potential satisfies
$\mathrm{PDFP}_\mu(\nu) \ge (A / B) \dim_{\mathbb{R}} E$. -/
theorem probDualFramePotential_ge_ratio_mul_finrank {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) :
    (A / B) * (Module.finrank ℝ E : ℝ) ≤ probDualFramePotential μ ν := by
  have h1 := lower_mul_secondMoment_le_pdfp hμ hν
  have h2 := inv_upper_mul_finrank_le_secondMoment hμ hν
  have hmul : A * (B⁻¹ * (Module.finrank ℝ E : ℝ)) ≤ A * secondMoment ν :=
    mul_le_mul_of_nonneg_left h2 hμ.lower_pos.le
  have hrew : (A / B) * (Module.finrank ℝ E : ℝ) = A * (B⁻¹ * (Module.finrank ℝ E : ℝ)) := by
    rw [div_eq_mul_inv, mul_assoc]
  linarith

/-- Saturation of the lower bound `(A / B) * finrank` always forces `IsTightProbFrame B μ` and
`ν = canonicalDualProbFrame μ` (even without `[Nontrivial E]`). -/
private theorem probDualFramePotential_eq_ratio_implies {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν)
    (heq : probDualFramePotential μ ν = (A / B) * (Module.finrank ℝ E : ℝ)) :
    IsTightProbFrame B μ ∧ ν = canonicalDualProbFrame μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hA : 0 < A := hμ.lower_pos
  have hB : 0 < B := hμ.upper_pos
  have hlow := lower_mul_secondMoment_le_pdfp hμ hν
  have hMν_ge := inv_upper_mul_finrank_le_secondMoment hμ hν
  have hMν_eq : secondMoment ν = B⁻¹ * (Module.finrank ℝ E : ℝ) := by
    have hmul_le : A * secondMoment ν ≤ A * (B⁻¹ * (Module.finrank ℝ E : ℝ)) := by
      have : (A / B) * (Module.finrank ℝ E : ℝ) = A * (B⁻¹ * (Module.finrank ℝ E : ℝ)) := by
        rw [div_eq_mul_inv, mul_assoc]
      linarith
    exact le_antisymm (le_of_mul_le_mul_left hmul_le hA) hMν_ge
  have ⟨hint, hexp⟩ := integrable_and_integral_norm_sub_smul_sq hγ B⁻¹
  have hMμ : secondMoment μ ≤ (Module.finrank ℝ E : ℝ) * B := by
    rw [secondMoment_def]
    exact hμ.integral_norm_sq_le
  have hterm : B⁻¹ ^ 2 * secondMoment μ ≤ B⁻¹ * (Module.finrank ℝ E : ℝ) := by
    calc
      B⁻¹ ^ 2 * secondMoment μ ≤ B⁻¹ ^ 2 * ((Module.finrank ℝ E : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hMμ (sq_nonneg _)
      _ = B⁻¹ * (Module.finrank ℝ E : ℝ) := by field_simp [hB.ne']
  have hzero : ∫ q, ‖q.2 - B⁻¹ • q.1‖ ^ 2 ∂γ = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae0 : (fun q : E × E ↦ ‖q.2 - B⁻¹ • q.1‖ ^ 2) =ᵐ[γ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
  set L : E →L[ℝ] E := B⁻¹ • (1 : E →L[ℝ] E)
  have hae_eq : ∀ᵐ q ∂γ, q.2 = L q.1 := by
    filter_upwards [hae0] with q hq
    dsimp only [Pi.zero_apply] at hq
    have hsub : q.2 - B⁻¹ • q.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
    simpa only [L, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hsub
  have hγ_eq : γ = TauCeti.graphPlan L μ := by
    have h1 := TauCeti.eq_graphPlan_of_ae_snd_eq
      (T := L) (π := γ) L.continuous.measurable.aemeasurable hae_eq
    simpa only [hγ.isCoupling.fst_eq] using h1
  have hν_map : ν = μ.map L := by
    rw [← hγ.isCoupling.snd_eq, hγ_eq, TauCeti.snd_graphPlan L.continuous.measurable.aemeasurable]
  have hLadj : L.adjoint = L := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp [L]
  have hcross : probFrameOp μ ∘L L = 1 := by
    have h1 := hγ.crossFrameOp_eq_one
    rw [hγ_eq, crossFrameOp_graphPlan_clm hμ.hasFiniteMoment L, hLadj] at h1
    exact h1
  have hS : probFrameOp μ = B • (1 : E →L[ℝ] E) := by
    have hcomp : B⁻¹ • probFrameOp μ = 1 := by
      ext x
      have hx := congrArg (fun T : E →L[ℝ] E ↦ T x) hcross
      simpa only [L, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
        map_smul] using hx
    calc
      probFrameOp μ = B • (B⁻¹ • probFrameOp μ) := by rw [smul_inv_smul₀ hB.ne']
      _ = B • (1 : E →L[ℝ] E) := by rw [hcomp]
  have hBtight : IsTightProbFrame B μ :=
    isTightProbFrame_iff_probFrameOp_eq_smul_one.mpr ⟨inferInstance, hμ.hasFiniteMoment, hB, hS⟩
  have hcan : canonicalDualOp μ = L := canonicalDualOp_eq_smul_one_of_isTight hBtight
  exact ⟨hBtight, by rw [hν_map, ← hcan, canonicalDualProbFrame_def]⟩

/-- Counterexample showing that for arbitrary non-optimal frame bounds $0 < A < B$, a tight
probabilistic frame $\mu$ together with its canonical dual $(S_\mu^{-1})_\# \mu$ does not attain
the lower bound $(A / B) \dim_{\mathbb{R}} E$. -/
theorem theorem_3_7_literal_iff_counterexample :
    HasProbFrameBounds (1 : ℝ) 2 (Measure.dirac (1 : ℝ)) ∧
      IsProbDualFrame (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
      IsTightProbFrame (1 : ℝ) (Measure.dirac (1 : ℝ)) ∧
      Measure.dirac (1 : ℝ) = canonicalDualProbFrame (Measure.dirac (1 : ℝ)) ∧
      probDualFramePotential (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) ≠
        (1 / 2 : ℝ) * (Module.finrank ℝ ℝ : ℝ) := by
  have h1 : IsTightProbFrame (1 : ℝ) (Measure.dirac (1 : ℝ)) := by
    rw [isTightProbFrame_iff]
    refine ⟨Measure.dirac.isProbabilityMeasure, TauCeti.hasFiniteMoment_dirac 2 (1 : ℝ),
      zero_lt_one, fun x ↦ ?_⟩
    simp [Real.norm_eq_abs]
  have hbounds : HasProbFrameBounds (1 : ℝ) 2 (Measure.dirac (1 : ℝ)) :=
    h1.hasProbFrameBounds.mono zero_lt_one le_rfl (by norm_num)
  have hcan : Measure.dirac (1 : ℝ) = canonicalDualProbFrame (Measure.dirac (1 : ℝ)) := by
    rw [canonicalDualProbFrame_def, canonicalDualOp_eq_smul_one_of_isTight h1]
    simp
  have hdual : IsProbDualFrame (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) := by
    conv_rhs => rw [hcan]
    exact isProbDualFrame_canonicalDual h1.isProbFrame
  have hpdfp : probDualFramePotential (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    have hcan_pdfp := probDualFramePotential_canonicalDual h1.isProbFrame
    rw [← hcan, Module.finrank_self, Nat.cast_one] at hcan_pdfp
    exact hcan_pdfp
  refine ⟨hbounds, hdual, h1, hcan, ?_⟩
  rw [hpdfp, Module.finrank_self, Nat.cast_one]
  norm_num

/-- Sharp equality characterization for the general probabilistic dual frame potential lower bound
under arbitrary frame bounds $0 < A \le B$ on a nontrivial finite-dimensional space: equality
holds if and only if $A = B$, $\mu$ is an $A$-tight probabilistic frame, and $\nu$ is the
canonical dual frame of $\mu$. -/
theorem probDualFramePotential_eq_ratio_mul_finrank_iff [Nontrivial E] {A B : ℝ}
    {μ ν : Measure E} (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) :
    probDualFramePotential μ ν = (A / B) * (Module.finrank ℝ E : ℝ) ↔
      A = B ∧ IsTightProbFrame A μ ∧ ν = canonicalDualProbFrame μ := by
  constructor
  · intro heq
    rcases probDualFramePotential_eq_ratio_implies hμ hν heq with ⟨hBtight, hν_eq⟩
    have hpdfp : probDualFramePotential μ ν = (Module.finrank ℝ E : ℝ) := by
      rw [hν_eq, probDualFramePotential_canonicalDual hμ.isProbFrame]
    have hfin_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    have hdiv : A / B = 1 := by
      have h1 : (A / B) * (Module.finrank ℝ E : ℝ) = 1 * (Module.finrank ℝ E : ℝ) := by
        linarith
      exact mul_right_cancel₀ hfin_pos.ne' h1
    have hAB : A = B := (div_eq_one_iff_eq hμ.upper_pos.ne').mp hdiv
    refine ⟨hAB, ?_, hν_eq⟩
    simpa only [← hAB] using hBtight
  · rintro ⟨hAB, _, hν_eq⟩
    rw [hν_eq, probDualFramePotential_canonicalDual hμ.isProbFrame, hAB,
      div_self hμ.upper_pos.ne', one_mul]

/-- Sharp equality characterization for the general probabilistic dual frame potential lower bound
under optimal frame bounds $(A, B)$ on a nontrivial finite-dimensional space: equality holds if
and only if $\mu$ is a tight probabilistic frame and $\nu$ is the canonical dual frame of $\mu$. -/
theorem probDualFramePotential_eq_ratio_mul_finrank_iff_of_optimal [Nontrivial E] {A B : ℝ}
    {μ ν : Measure E} (hopt : IsOptimalProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) :
    probDualFramePotential μ ν = (A / B) * (Module.finrank ℝ E : ℝ) ↔
      (∃ C : ℝ, IsTightProbFrame C μ) ∧ ν = canonicalDualProbFrame μ := by
  have hbounds : HasProbFrameBounds A B μ := ((isOptimalProbFrameBounds_iff A B μ).mp hopt).1
  rw [probDualFramePotential_eq_ratio_mul_finrank_iff hbounds hν]
  constructor
  · rintro ⟨_, hAtight, hν_eq⟩
    exact ⟨⟨A, hAtight⟩, hν_eq⟩
  · rintro ⟨htight, hν_eq⟩
    have hAB : A = B := (isOptimalProbFrameBounds_tight_iff_eq hopt).mp htight
    refine ⟨hAB, ?_, hν_eq⟩
    rw [isTightProbFrame_iff_hasProbFrameBounds]
    simpa only [hAB] using hbounds

/-- For a tight probabilistic frame $\mu$, every probabilistic dual frame $\nu$ satisfies
$\mathrm{PDFP}_\mu(\nu) \ge \dim_{\mathbb{R}} E$. -/
theorem probDualFramePotential_ge_finrank_of_isTight {A : ℝ} {μ ν : Measure E}
    (hμ : IsTightProbFrame A μ) (hν : IsProbDualFrame μ ν) :
    (Module.finrank ℝ E : ℝ) ≤ probDualFramePotential μ ν := by
  have h := probDualFramePotential_ge_ratio_mul_finrank hμ.hasProbFrameBounds hν
  simpa only [div_self hμ.bound_pos.ne', one_mul] using h

/-- For a tight probabilistic frame $\mu$, a probabilistic dual frame $\nu$ achieves
$\mathrm{PDFP}_\mu(\nu) = \dim_{\mathbb{R}} E$ if and only if $\nu$ is the canonical dual frame
$(S_\mu^{-1})_\# \mu$. -/
theorem probDualFramePotential_eq_finrank_iff_of_isTight {A : ℝ} {μ ν : Measure E}
    (hμ : IsTightProbFrame A μ) (hν : IsProbDualFrame μ ν) :
    probDualFramePotential μ ν = (Module.finrank ℝ E : ℝ) ↔ ν = canonicalDualProbFrame μ := by
  constructor
  · intro heq
    have heq' : probDualFramePotential μ ν = (A / A) * (Module.finrank ℝ E : ℝ) := by
      simpa only [div_self hμ.bound_pos.ne', one_mul] using heq
    exact (probDualFramePotential_eq_ratio_implies hμ.hasProbFrameBounds hν heq').2
  · intro hν_eq
    rw [hν_eq, probDualFramePotential_canonicalDual hμ.isProbFrame]

end GeneralDualFramePotential

section HigherOrderGeneralPotentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tangent-line inequality for $t \mapsto t^p$ at $m > 0$ when $p > 1$. -/
private theorem rpow_tangent_ge {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ p + p * m ^ (p - 1) * (t - m) ≤ t ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp.le
  have hw : 1 / p + (1 - 1 / p) = 1 := by ring
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ht p) (Real.rpow_nonneg hm.le p) hw
  have h1 : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h2 : (m ^ p) ^ (1 - 1 / p) = m ^ (p - 1) := by
    rw [← Real.rpow_mul hm.le]
    congr 1
    field_simp [hp0.ne']
  rw [h1, h2] at h
  have hmul := mul_le_mul_of_nonneg_left h hp0.le
  have hmp : m ^ (p - 1) * m = m ^ p := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hrhs : p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) = t ^ p + (p - 1) * m ^ p := by
    field_simp [hp0.ne']
  rw [hrhs] at hmul
  nlinarith [hmp]

/-- Strict equality case of the tangent-line inequality for $t \mapsto t^p$ when $p > 1$. -/
private theorem rpow_tangent_eq_iff {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ p + p * m ^ (p - 1) * (t - m) = t ^ p ↔ t = m := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 < 1 / p := by positivity
  have hw2 : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  have hw : 1 / p + (1 - 1 / p) = 1 := by ring
  have hiff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (Real.rpow_nonneg ht p) (Real.rpow_nonneg hm.le p) hw
  have h1 : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h2 : (m ^ p) ^ (1 - 1 / p) = m ^ (p - 1) := by
    rw [← Real.rpow_mul hm.le]
    congr 1
    field_simp [hp0.ne']
  rw [h1, h2] at hiff
  have hmp : m ^ (p - 1) * m = m ^ p := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hrhs : p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) = t ^ p + (p - 1) * m ^ p := by
    field_simp [hp0.ne']
  constructor
  · intro heq
    have hmul : p * (t * m ^ (p - 1)) = p * (1 / p * t ^ p + (1 - 1 / p) * m ^ p) := by
      rw [hrhs]
      nlinarith [hmp]
    have htp : t ^ p = m ^ p := hiff.mp (mul_left_cancel₀ hp0.ne' hmul)
    exact (Real.rpow_left_inj ht hm.le hp0.ne').mp htp
  · intro htm
    subst htm
    ring

omit [BorelSpace E] in
/-- Either `2 ≤ finrank ℝ E` or `3 ≤ (Measure.support μ).encard` forces `0 < finrank ℝ E`. -/
private theorem finrank_pos_of_support_or_finrank {μ : Measure E}
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    0 < Module.finrank ℝ E := by
  by_contra h0
  have hfr : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos h0
  rcases hcond with h2 | h3
  · omega
  · have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    have hle : (Measure.support μ).encard ≤ 1 := by
      calc
        (Measure.support μ).encard ≤ (Set.univ : Set E).encard :=
          Set.encard_le_encard (Set.subset_univ _)
        _ ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_univ
    have hlt : (1 : ℕ∞) < 3 := by decide
    exact not_lt_of_ge (hle.trans' h3) hlt

/-- Algebraic identity `((A / B) * n) ^ p = n ^ p * (A ^ p / B ^ p)`. -/
private theorem ratio_mul_finrank_rpow {A B p : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    ((A / B) * (n : ℝ)) ^ p = (n : ℝ) ^ p * (A ^ p / B ^ p) := by
  rw [Real.mul_rpow (div_nonneg hA.le hB.le) (Nat.cast_nonneg n),
    Real.div_rpow hA.le hB.le, mul_comm]

/-- Simultaneous saturation of `PDFP_μ(ν) = (A / B) * n` and `⟪x, y⟫ ^ 2 = (A / B) * n`
`(μ ⊗ ν)`-a.e. is impossible when `dim E ≥ 2` or `|supp(μ)| ≥ 3`. -/
private theorem not_eq_and_ae_sq_eq_ratio_mul_finrank {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard)
    (hm_eq : probDualFramePotential μ ν = (A / B) * (Module.finrank ℝ E : ℝ))
    (hae : ∀ᵐ z ∂(μ.prod ν), ⟪z.1, z.2⟫_ℝ ^ 2 = (A / B) * (Module.finrank ℝ E : ℝ)) :
    False := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have : Nontrivial E := Module.finrank_pos_iff.mp (finrank_pos_of_support_or_finrank hcond)
  rcases (probDualFramePotential_eq_ratio_mul_finrank_iff hμ hν).mp hm_eq with ⟨hAB, _, hν_eq⟩
  have hae_n : ∀ᵐ z ∂(μ.prod ν), ⟪z.1, z.2⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ) := by
    simpa only [hAB, div_self hμ.upper_pos.ne', one_mul] using hae
  have hgt := probDualFramePotentialENN_pushforward_gt
    (isPushforwardProbDualFrame_canonicalDualOp hμ.isProbFrame)
    (by norm_num : (1 : ℝ) < 2) hcond
  have heq_pot :
      probDualFramePotentialENN (2 * (2 : ℝ)) μ (μ.map (canonicalDualOp μ)) =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ (2 : ℝ)) := by
    rw [← canonicalDualProbFrame_def, ← hν_eq, probDualFramePotentialENN_def]
    have hcongr :
        (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ (2 * (2 : ℝ)))) =ᵐ[μ.prod ν]
          fun _ ↦ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ (2 : ℝ)) := by
      filter_upwards [hae_n] with z hz
      rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two (|⟪z.1, z.2⟫_ℝ|), sq_abs, hz]
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  rw [heq_pot] at hgt
  exact lt_irrefl _ hgt

/-- Combined lower bound and equality consequence for the extended-nonnegative $2p$-potential
when $p > 1$. -/
private theorem lintegral_rpow_dual_ge_and_eq {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p)) ≤
      probDualFramePotentialENN (2 * p) μ ν ∧
    (probDualFramePotentialENN (2 * p) μ ν =
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p)) →
      probDualFramePotential μ ν = (A / B) * (Module.finrank ℝ E : ℝ) ∧
        ∀ᵐ z ∂(μ.prod ν), ⟪z.1, z.2⟫_ℝ ^ 2 = (A / B) * (Module.finrank ℝ E : ℝ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  set n : ℕ := Module.finrank ℝ E
  set c : ℝ := (A / B) * (n : ℝ)
  set g : E × E → ℝ := fun z ↦ ⟪z.1, z.2⟫_ℝ ^ 2
  set m : ℝ := probDualFramePotential μ ν
  have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg hμ.lower_pos.le hμ.upper_pos.le) (Nat.cast_nonneg n)
  have hcp : c ^ p = (n : ℝ) ^ p * (A ^ p / B ^ p) :=
    ratio_mul_finrank_rpow hμ.lower_pos hμ.upper_pos n
  have hg_nn : ∀ z : E × E, 0 ≤ g z := fun _ ↦ sq_nonneg _
  have hg_rpow : ∀ z : E × E, |⟪z.1, z.2⟫_ℝ| ^ (2 * p) = (g z) ^ p := fun z ↦ by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  have hpot_eq : probDualFramePotentialENN (2 * p) μ ν =
      ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod ν) := by
    rw [probDualFramePotentialENN_def]
    exact lintegral_congr fun z ↦ by rw [hg_rpow z]
  have hm_ge : c ≤ m := probDualFramePotential_ge_ratio_mul_finrank hμ hν
  have hm_eq : m = ∫ z, g z ∂(μ.prod ν) :=
    probDualFramePotential_eq_integral_prod hμ.hasFiniteMoment hγ.hasFiniteMoment_right
  have hg_int : Integrable g (μ.prod ν) :=
    integrable_inner_sq_prod hμ.hasFiniteMoment hγ.hasFiniteMoment_right
  by_cases hm0 : m = 0
  · have hc0 : c = 0 := le_antisymm (hm0 ▸ hm_ge) hc_nn
    have hn0 : n = 0 := by
      rcases mul_eq_zero.mp hc0 with hAB0 | hn_cast
      · exact absurd hAB0 (div_pos hμ.lower_pos hμ.upper_pos).ne'
      · exact Nat.cast_eq_zero.mp hn_cast
    have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    refine ⟨?_, fun _ ↦ ⟨by rw [show m = probDualFramePotential μ ν from rfl] at hm0; linarith,
      ae_of_all _ fun z ↦ ?_⟩⟩
    · rw [← hcp, hc0, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
      exact zero_le
    · rw [hc0, Subsingleton.elim z.1 0, inner_zero_left, zero_pow two_ne_zero]
  · have hm_pos : 0 < m := lt_of_le_of_ne (le_trans hc_nn hm_ge) (Ne.symm hm0)
    by_cases htop : ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod ν) = ⊤
    · refine ⟨by rw [hpot_eq, htop]; exact le_top, fun heq ↦ ?_⟩
      rw [hpot_eq, htop] at heq
      exact False.elim (ENNReal.top_ne_ofReal heq)
    · have hmeas_gp : Measurable (fun z : E × E ↦ (g z) ^ p) :=
        ((continuous_inner.measurable.comp
          (measurable_fst.prodMk measurable_snd)).pow_const 2).pow_const p
      have hgp_nn : ∀ z : E × E, 0 ≤ (g z) ^ p := fun z ↦ Real.rpow_nonneg (hg_nn z) p
      have hgp_int : Integrable (fun z : E × E ↦ (g z) ^ p) (μ.prod ν) := by
        refine ⟨hmeas_gp.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq_enorm : ∫⁻ z, ‖(g z) ^ p‖ₑ ∂(μ.prod ν) =
            ∫⁻ z, ENNReal.ofReal ((g z) ^ p) ∂(μ.prod ν) := by
          refine lintegral_congr fun z ↦ ?_
          rw [Real.eNorm_eq_ofReal (hgp_nn z)]
        rw [heq_enorm]
        exact lt_top_iff_ne_top.mpr htop
      have hofReal : probDualFramePotentialENN (2 * p) μ ν =
          ENNReal.ofReal (∫ z, (g z) ^ p ∂(μ.prod ν)) := by
        rw [hpot_eq, ofReal_integral_eq_lintegral_ofReal hgp_int (ae_of_all _ hgp_nn)]
      set h : E × E → ℝ := fun z ↦ (g z) ^ p - (m ^ p + p * m ^ (p - 1) * (g z - m))
      have hh_nn : ∀ z : E × E, 0 ≤ h z := fun z ↦
        sub_nonneg.mpr (rpow_tangent_ge hp hm_pos (hg_nn z))
      have hlin2 : Integrable (fun z : E × E ↦ p * m ^ (p - 1) * (g z - m)) (μ.prod ν) :=
        (hg_int.sub (integrable_const _)).const_mul _
      have hlin : Integrable (fun z : E × E ↦ m ^ p + p * m ^ (p - 1) * (g z - m)) (μ.prod ν) :=
        (integrable_const _).add hlin2
      have hh_int : Integrable h (μ.prod ν) := hgp_int.sub hlin
      have hh_eval : ∫ z, h z ∂(μ.prod ν) = (∫ z, (g z) ^ p ∂(μ.prod ν)) - m ^ p := by
        rw [integral_sub hgp_int hlin, integral_add (integrable_const _) hlin2,
          integral_const, integral_const_mul, integral_sub hg_int (integrable_const _),
          integral_const]
        simp only [probReal_univ, one_smul, ← hm_eq, sub_self, mul_zero, add_zero]
      have hjensen : m ^ p ≤ ∫ z, (g z) ^ p ∂(μ.prod ν) := by
        have h0 : 0 ≤ ∫ z, h z ∂(μ.prod ν) := integral_nonneg hh_nn
        linarith
      have hcp_le : c ^ p ≤ m ^ p :=
        Real.rpow_le_rpow hc_nn hm_ge (by linarith)
      have hle_real : c ^ p ≤ ∫ z, (g z) ^ p ∂(μ.prod ν) := le_trans hcp_le hjensen
      refine ⟨by rw [hofReal, ← hcp]; exact ENNReal.ofReal_le_ofReal hle_real, fun heq ↦ ?_⟩
      rw [hofReal, ← hcp] at heq
      have hreal_eq : ∫ z, (g z) ^ p ∂(μ.prod ν) = c ^ p :=
        (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hgp_nn)
          (Real.rpow_nonneg hc_nn p)).mp heq
      have hmp_eq : m ^ p = c ^ p := le_antisymm (by linarith) hcp_le
      have hm_eq_c : m = c :=
        (Real.rpow_left_inj hm_pos.le hc_nn (by linarith)).mp hmp_eq
      have hh0 : ∫ z, h z ∂(μ.prod ν) = 0 := by linarith
      have hhae : h =ᵐ[μ.prod ν] 0 :=
        (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hh0
      refine ⟨hm_eq_c, ?_⟩
      filter_upwards [hhae] with z hz
      dsimp only [Pi.zero_apply] at hz
      have hg_eq : g z = m :=
        (rpow_tangent_eq_iff hp hm_pos (hg_nn z)).mp (sub_eq_zero.mp hz).symm
      simpa only [g, hm_eq_c] using hg_eq

/-- For $p > 1$, a probabilistic frame $\mu$ with bounds $0 < A \le B$, and any probabilistic dual
frame $\nu$ of $\mu$, the extended-nonnegative $2p$-dual frame potential is bounded below by
$(\dim_{\mathbb{R}} E)^p (A^p / B^p)$. -/
theorem probDualFramePotentialENN_ge_ratio_rpow {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p)) ≤
      probDualFramePotentialENN (2 * p) μ ν :=
  (lintegral_rpow_dual_ge_and_eq hμ hν hp).1

/-- For $p > 1$, if $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$, then the
extended-nonnegative $2p$-dual frame potential of any probabilistic dual frame $\nu$ of $\mu$ is
strictly greater than $(\dim_{\mathbb{R}} E)^p (A^p / B^p)$. -/
theorem probDualFramePotentialENN_gt_ratio_rpow {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 < p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p)) <
      probDualFramePotentialENN (2 * p) μ ν := by
  have h := lintegral_rpow_dual_ge_and_eq hμ hν hp
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  rcases h.2 heq.symm with ⟨hm_eq, hae⟩
  exact not_eq_and_ae_sq_eq_ratio_mul_finrank hμ hν hcond hm_eq hae

/-- For $p \ge 1$, if $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$, then the
$(\mu \otimes \nu)$-essential supremum of $|\langle x, y \rangle|^{2p}$ is strictly greater than
$(\dim_{\mathbb{R}} E)^p (A^p / B^p)$. -/
theorem essSup_dual_gt_ratio_rpow {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 ≤ p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p)) <
      essSup (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ (2 * p))) (μ.prod ν) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases (isProbDualFrame_iff μ ν).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  set f : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ (2 * p))
  have hle_ess : probDualFramePotentialENN (2 * p) μ ν ≤ essSup f (μ.prod ν) := by
    rw [probDualFramePotentialENN_def]
    calc
      ∫⁻ z, f z ∂(μ.prod ν) ≤ ∫⁻ _z, essSup f (μ.prod ν) ∂(μ.prod ν) :=
        lintegral_mono_ae (ae_le_essSup (f := f))
      _ = essSup f (μ.prod ν) := by rw [lintegral_const, measure_univ, mul_one]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · set c : ℝ := (A / B) * (Module.finrank ℝ E : ℝ)
    have hc_nn : 0 ≤ c :=
      mul_nonneg (div_nonneg hμ.lower_pos.le hμ.upper_pos.le) (Nat.cast_nonneg _)
    have hc_eq : (Module.finrank ℝ E : ℝ) ^ (1 : ℝ) * (A ^ (1 : ℝ) / B ^ (1 : ℝ)) = c := by
      simp only [Real.rpow_one, c, mul_comm]
    have hpot2 : probDualFramePotentialENN (2 * (1 : ℝ)) μ ν =
        ENNReal.ofReal (probDualFramePotential μ ν) := by
      rw [mul_one]
      exact probDualFramePotentialENN_two_eq hμ.hasFiniteMoment hγ.hasFiniteMoment_right
    have hge : ENNReal.ofReal c ≤ essSup f (μ.prod ν) :=
      (ENNReal.ofReal_le_ofReal (probDualFramePotential_ge_ratio_mul_finrank hμ hν)).trans
        (hpot2 ▸ hle_ess)
    rw [hc_eq]
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    have hpot_eq : probDualFramePotential μ ν = c := by
      have h1 : ENNReal.ofReal (probDualFramePotential μ ν) ≤ ENNReal.ofReal c := by
        rw [← hpot2, heq]
        exact hle_ess
      have h2 : probDualFramePotential μ ν ≤ c := (ENNReal.ofReal_le_ofReal_iff hc_nn).mp h1
      exact le_antisymm h2 (probDualFramePotential_ge_ratio_mul_finrank hμ hν)
    have hae_le : ∀ᵐ z ∂(μ.prod ν), ⟪z.1, z.2⟫_ℝ ^ 2 ≤ c := by
      filter_upwards [ae_le_essSup (f := f)] with z hz
      rw [← heq] at hz
      have hz' : ENNReal.ofReal (⟪z.1, z.2⟫_ℝ ^ 2) ≤ ENNReal.ofReal c := by
        simpa only [f, mul_one, Real.rpow_two, sq_abs] using hz
      exact (ENNReal.ofReal_le_ofReal_iff hc_nn).mp hz'
    have hg_int := integrable_inner_sq_prod hμ.hasFiniteMoment hγ.hasFiniteMoment_right
    have hint_diff : ∫ z, (c - ⟪z.1, z.2⟫_ℝ ^ 2) ∂(μ.prod ν) = 0 := by
      rw [integral_sub (integrable_const _) hg_int, integral_const, probReal_univ, one_smul,
        ← probDualFramePotential_eq_integral_prod hμ.hasFiniteMoment hγ.hasFiniteMoment_right,
        hpot_eq, sub_self]
    have hae_diff : (fun z : E × E ↦ c - ⟪z.1, z.2⟫_ℝ ^ 2) =ᵐ[μ.prod ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [hae_le] with z hz
        dsimp only [Pi.sub_apply, Pi.zero_apply]
        exact sub_nonneg.mpr hz) ((integrable_const _).sub hg_int)).mp hint_diff
    have hae_eq : ∀ᵐ z ∂(μ.prod ν), ⟪z.1, z.2⟫_ℝ ^ 2 = c := by
      filter_upwards [hae_diff] with z hz
      dsimp only [Pi.zero_apply] at hz
      exact (sub_eq_zero.mp hz).symm
    exact not_eq_and_ae_sq_eq_ratio_mul_finrank hμ hν hcond hpot_eq hae_eq
  · exact lt_of_lt_of_le (probDualFramePotentialENN_gt_ratio_rpow hμ hν hgt hcond) hle_ess

/-- Real Bochner-integral $2p$-dual frame potential lower bound under explicit integrability. -/
theorem probDualFramePotential_rpow_ge_ratio_rpow {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 < p)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ (2 * p)) (μ.prod ν)) :
    (Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p) ≤
      ∫ z, |⟪z.1, z.2⟫_ℝ| ^ (2 * p) ∂(μ.prod ν) := by
  have hge := probDualFramePotentialENN_ge_ratio_rpow hμ hν hp
  rw [probDualFramePotentialENN_def,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hge
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hge

/-- Strict real Bochner-integral $2p$-dual frame potential lower bound under explicit integrability
when $\dim_{\mathbb{R}} E \ge 2$ or $|\mathrm{supp}(\mu)| \ge 3$. -/
theorem probDualFramePotential_rpow_gt_ratio_rpow {A B : ℝ} {μ ν : Measure E}
    (hμ : HasProbFrameBounds A B μ) (hν : IsProbDualFrame μ ν) {p : ℝ} (hp : 1 < p)
    (hcond : 2 ≤ Module.finrank ℝ E ∨ 3 ≤ (Measure.support μ).encard)
    (hint : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ (2 * p)) (μ.prod ν)) :
    (Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p) <
      ∫ z, |⟪z.1, z.2⟫_ℝ| ^ (2 * p) ∂(μ.prod ν) := by
  have hgt := probDualFramePotentialENN_gt_ratio_rpow hμ hν hp hcond
  rw [probDualFramePotentialENN_def,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hgt
  have hnn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ p * (A ^ p / B ^ p) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p)
      (div_nonneg (Real.rpow_nonneg hμ.lower_pos.le p) (Real.rpow_nonneg hμ.upper_pos.le p))
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mp hgt

end HigherOrderGeneralPotentials

end Papers.arxiv_2502_17760
