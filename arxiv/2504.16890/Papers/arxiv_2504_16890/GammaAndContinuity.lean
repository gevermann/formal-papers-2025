module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2504_16890.Defs
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import all Papers.arxiv_2504_16890.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Gamma-Convergence, Best-Response Continuity, and Danskin's Theorem

This module proves the variational and envelope results of Section 3.2 (`subsec:danskin`) of
*Computing Optimal Transport Plans via Min-Max Gradient Flows* (`arXiv:2504.16890`):
finiteness and concavity of the best-response dual energy `E_d`, antitonicity and continuity
of the KL residual `V`, Gamma-convergence of `E(\cdot, \Lambda_n)` in both the narrow and
Wasserstein-2 topologies, narrow continuity of the best-response coupling `b[\Lambda]`, and
Danskin's theorem `dE_d/d\Lambda = V(\Lambda)`.

## Main declarations

* `Papers.arxiv_2504_16890.dualEnergyENN_le_otCostENN`,
  `Papers.arxiv_2504_16890.dualEnergyENN_le_integral_prod`,
  `Papers.arxiv_2504_16890.entropicEnergyProb_prod_lt_top`: upper bounds and finiteness of
  `E_d(\Lambda)` via the product coupling `\mu \otimes \nu` and optimal transport cost `c^*`.
* `Papers.arxiv_2504_16890.dualEnergy_eq_integral_cost_add`,
  `Papers.arxiv_2504_16890.dualEnergy_le_add_sub_mul_klResidual`,
  `Papers.arxiv_2504_16890.klResidual_antitoneOn`,
  `Papers.arxiv_2504_16890.continuousOn_dualEnergy`: real-valued decomposition, supergradient
  inequality, antitonicity of `V`, and continuity of `E_d` on `(0, \infty)`.
* `Papers.arxiv_2504_16890.prop_gamma_cv_prob`,
  `Papers.arxiv_2504_16890.prop_gamma_cv`: Gamma-convergence of `E(\cdot, \Lambda_n)` to
  `E(\cdot, \Lambda_0)` in `ProbabilityMeasure` and `TauCeti.WassersteinSpace 2`.
* `Papers.arxiv_2504_16890.entropicEnergyProb_ball_truncation`,
  `Papers.arxiv_2504_16890.iInf_entropicEnergyProb_eq_dualEnergyENN`,
  `Papers.arxiv_2504_16890.eq_bestResponse_of_entropicEnergyProb_le`,
  `Papers.arxiv_2504_16890.tendsto_bestResponse_probabilityMeasure`: ball truncation showing
  `\inf_{\mathcal{P}} E = \inf_{\mathcal{P}_2} E`, uniqueness of narrow minimizers, and narrow
  continuity of `b[\Lambda]`.
* `Papers.arxiv_2504_16890.lem_continuity_V`,
  `Papers.arxiv_2504_16890.thm_danskin`: continuity of `V` on `(0, \infty)` and
  `HasDerivAt (dualEnergy c \mu \nu) (klResidual c \mu \nu huniq \Lambda) \Lambda`.

## Source correspondence

* Section 3.2 (`arxiv.tex:250-266`): `dualEnergy_eq_integral_cost_add`,
  `dualEnergy_le_add_sub_mul_klResidual`, `klResidual_antitoneOn`, `continuousOn_dualEnergy`.
* Lemma `lem:best-response-marginals` (`arxiv.tex:291-322`, sound energy bound):
  `dualEnergyENN_le_otCostENN`, `dualEnergyENN_le_integral_prod`.
* Proposition `prop:gamma_cv` (`arxiv.tex:348-372`): `prop_gamma_cv_prob`, `prop_gamma_cv`.
* Lemma `lem:continuity_b(rho)` (`arxiv.tex:373-379`, narrow topology):
  `entropicEnergyProb_ball_truncation`, `iInf_entropicEnergyProb_eq_dualEnergyENN`,
  `tendsto_bestResponse_probabilityMeasure`.
* Lemma `lem:continuity_V` (`arxiv.tex:380-402`): `lem_continuity_V`.
* Theorem `thm:danskin` (`arxiv.tex:403-417`): `thm_danskin`, `deriv_dualEnergy_eq_klResidual`.

## Formalization Notes

* `lem:best-response-marginals` (`arxiv.tex:291-329`) asserts `b_1[\Lambda] b_2[\Lambda] =
  \sigma[\Lambda]`, which does not hold in general, and `lem:cv_second_moments`
  (`arxiv.tex:330-347`) and `lem:continuity_V` (`arxiv.tex:383-402`) depend on that identity.
  Here `tendsto_bestResponse_probabilityMeasure`, `lem_continuity_V`, and `thm_danskin` are
  proved directly using tightness on KL sublevels, ball truncation, Gamma-convergence, the
  supergradient inequality on `E_d`, and lower semicontinuity.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_16890

/-! ### Private definitional bridges -/

private theorem dualEnergyENN_eq_iInf {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) :
    dualEnergyENN c μ ν lam =
      ⨅ ρ : TauCeti.WassersteinSpace 2
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
        entropicEnergy c μ ν lam ρ :=
  (rfl)

private theorem dualEnergy_eq_toReal {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) :
    dualEnergy c μ ν lam = (dualEnergyENN c μ ν lam).toReal :=
  (rfl)

private theorem klResidualENN_eq_klResidualOf {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) :
    klResidualENN c μ ν huniq lam =
      klResidualOf μ ν (bestResponse c μ ν huniq lam).toProbabilityMeasure :=
  (rfl)

/-! ### Section 1: Finiteness, `E_d` envelope inequality, and concavity -/

/-- `E_d(\Lambda) \le E(\rho, \Lambda)` for every `\rho \in \mathcal{P}_2`. -/
theorem dualEnergyENN_le_entropicEnergy {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ)
    (ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    dualEnergyENN c μ ν lam ≤ entropicEnergy c μ ν lam ρ := by
  rw [dualEnergyENN_eq_iInf]
  exact iInf_le _ ρ

/-- Under Assumption 3.1, the relaxed optimal energy is bounded above by the Kantorovich
optimal transport cost `c^*`. -/
theorem dualEnergyENN_le_otCostENN {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (lam : ℝ) :
    dualEnergyENN c μ ν lam ≤ otCostENN c μ ν := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  rw [otCostENN_def]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let ρ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
    wassersteinOfCoupling γ (by simpa only [hγ.fst_eq] using hadm.mu_moment)
      (by simpa only [hγ.snd_eq] using hadm.nu_moment)
  have h1 : (marginalFst ρ.toProbabilityMeasure).toMeasure = μ := by
    rw [coe_marginalFst, coe_wassersteinOfCoupling, jointOfCoupling_def,
      Measure.map_map (jointProjLeft d_x d_y).continuous.measurable
        (MeasurableEquiv.measurable _)]
    exact hγ.fst_eq
  have h2 : (marginalSnd ρ.toProbabilityMeasure).toMeasure = ν := by
    rw [coe_marginalSnd, coe_wassersteinOfCoupling, jointOfCoupling_def,
      Measure.map_map (jointProjRight d_x d_y).continuous.measurable
        (MeasurableEquiv.measurable _)]
    exact hγ.snd_eq
  have hkl : klResidualOf μ ν ρ.toProbabilityMeasure = 0 := by
    rw [klResidualOf_def, h1, h2, klDiv_self, klDiv_self, add_zero]
  have hm_c : Measurable
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦
        ENNReal.ofReal (c (WithLp.ofLp z))) :=
    hadm.c_lsc.measurable.ennreal_ofReal.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
  have heq : entropicEnergy c μ ν lam ρ = ∫⁻ z, ENNReal.ofReal (c z) ∂γ := by
    rw [entropicEnergy_def, entropicEnergyProb_def, hkl, mul_zero, add_zero,
      coe_wassersteinOfCoupling, jointOfCoupling_def,
      lintegral_map hm_c (MeasurableEquiv.measurable _)]
    rfl
  exact heq ▸ dualEnergyENN_le_entropicEnergy c μ ν lam ρ

/-- Testing `\mu \otimes \nu` yields `E_d(\Lambda) \le \iint c \, d(\mu \otimes \nu)`. -/
theorem dualEnergyENN_le_integral_prod {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (lam : ℝ) :
    dualEnergyENN c μ ν lam ≤ ENNReal.ofReal (∫ z, c z ∂(μ.prod ν)) := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hle : otCostENN c μ ν ≤ ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) := by
    rw [otCostENN_def]
    exact TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _
  have heq : ENNReal.ofReal (∫ z, c z ∂(μ.prod ν)) =
      ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) :=
    ofReal_integral_eq_lintegral_ofReal hadm.c_integrable_prod (ae_of_all _ hadm.c_nonneg)
  exact (dualEnergyENN_le_otCostENN hadm lam).trans (hle.trans_eq heq.symm)

/-- Under Assumption 3.1, the product coupling `\mu \otimes \nu` yields `E_d(\Lambda) < \infty`. -/
theorem entropicEnergyProb_prod_lt_top {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (lam : ℝ) :
    dualEnergyENN c μ ν lam < ⊤ :=
  (dualEnergyENN_le_integral_prod hadm lam).trans_lt ENNReal.ofReal_lt_top

/-- Under Assumptions 3.1 and 3.3, the entropic energy at `b[\Lambda]` is finite for
`\Lambda > 0`. -/
theorem entropicEnergy_bestResponse_lt_top {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    entropicEnergy c μ ν lam (bestResponse c μ ν huniq lam) < ⊤ := by
  rw [← dualEnergyENN_eq_bestResponse huniq hlam]
  exact entropicEnergyProb_prod_lt_top hadm lam

/-- Under Assumptions 3.1 and 3.3, `V(\Lambda) < \infty` (in `ℝ≥0∞`) for `\Lambda > 0`. -/
theorem klResidualENN_lt_top {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    klResidualENN c μ ν huniq lam < ⊤ := by
  have hfin := entropicEnergy_bestResponse_lt_top hadm huniq hlam
  rw [entropicEnergy_def, entropicEnergyProb_def, ← klResidualENN_eq_klResidualOf] at hfin
  have hmul : ENNReal.ofReal lam * klResidualENN c μ ν huniq lam < ⊤ :=
    lt_of_le_of_lt le_add_self hfin
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hlam0] at hmul
  exact lt_irrefl ⊤ hmul

/-- The transport cost `c` is integrable against `b[\Lambda]` for `\Lambda > 0`. -/
theorem integrable_cost_bestResponse {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦
        c (WithLp.ofLp z))
      (bestResponse c μ ν huniq lam).toProbabilityMeasure.toMeasure := by
  have hfin := entropicEnergy_bestResponse_lt_top hadm huniq hlam
  rw [entropicEnergy_def, entropicEnergyProb_def] at hfin
  have hcost : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
      (bestResponse c μ ν huniq lam).toProbabilityMeasure.toMeasure) ≠ ∞ :=
    (lt_of_le_of_lt le_self_add hfin).ne
  have hm : Measurable
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦
        c (WithLp.ofLp z)) :=
    hadm.c_lsc.measurable.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ hadm.c_nonneg (WithLp.ofLp z))).1 hcost

/-- Decomposition `E_d(\Lambda) = \int c \, db[\Lambda] + \Lambda V(\Lambda)` for
`\Lambda > 0`. -/
theorem dualEnergy_eq_integral_cost_add {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    dualEnergy c μ ν lam =
      (∫ z, c (WithLp.ofLp z) ∂
        (bestResponse c μ ν huniq lam).toProbabilityMeasure.toMeasure) +
        lam * klResidual c μ ν huniq lam := by
  rw [dualEnergy_eq_toReal, dualEnergyENN_eq_bestResponse huniq hlam, entropicEnergy_def,
    entropicEnergyProb_def, ← klResidualENN_eq_klResidualOf]
  have hint := integrable_cost_bestResponse hadm huniq hlam
  have hcost_lt : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
      (bestResponse c μ ν huniq lam).toProbabilityMeasure.toMeasure) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hadm.c_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hkl_lt := klResidualENN_lt_top hadm huniq hlam
  have hmul_lt : ENNReal.ofReal lam * klResidualENN c μ ν huniq lam < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkl_lt
  rw [ENNReal.toReal_add hcost_lt.ne hmul_lt.ne,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hadm.c_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ hadm.c_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, klResidual_def]

/-- Envelope / supergradient inequality for `E_d`:
`E_d(\Lambda_2) \le E_d(\Lambda_1) + (\Lambda_2 - \Lambda_1) V(\Lambda_1)` for all
`\Lambda_1, \Lambda_2 > 0`. -/
theorem dualEnergy_le_add_sub_mul_klResidual {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    dualEnergy c μ ν lam₂ ≤
      dualEnergy c μ ν lam₁ + (lam₂ - lam₁) * klResidual c μ ν huniq lam₁ := by
  have hle : dualEnergyENN c μ ν lam₂ ≤
      entropicEnergy c μ ν lam₂ (bestResponse c μ ν huniq lam₁) :=
    dualEnergyENN_le_entropicEnergy c μ ν lam₂ (bestResponse c μ ν huniq lam₁)
  have hint := integrable_cost_bestResponse hadm huniq hlam₁
  have hcost_lt : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
      (bestResponse c μ ν huniq lam₁).toProbabilityMeasure.toMeasure) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hadm.c_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hkl_lt := klResidualENN_lt_top hadm huniq hlam₁
  have hmul_lt : ENNReal.ofReal lam₂ * klResidualENN c μ ν huniq lam₁ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hkl_lt
  have hfin : entropicEnergy c μ ν lam₂ (bestResponse c μ ν huniq lam₁) ≠ ∞ := by
    rw [entropicEnergy_def, entropicEnergyProb_def, ← klResidualENN_eq_klResidualOf]
    exact (ENNReal.add_lt_top.2 ⟨hcost_lt, hmul_lt⟩).ne
  have hreal := ENNReal.toReal_mono hfin hle
  rw [← dualEnergy_eq_toReal, entropicEnergy_def, entropicEnergyProb_def,
    ← klResidualENN_eq_klResidualOf, ENNReal.toReal_add hcost_lt.ne hmul_lt.ne,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hadm.c_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦ hadm.c_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam₂.le, ← klResidual_def] at hreal
  rw [dualEnergy_eq_integral_cost_add hadm huniq hlam₁]
  linarith

/-- The KL residual `V(\Lambda)` is non-increasing on `(0, \infty)`. -/
theorem klResidual_antitoneOn {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν) :
    AntitoneOn (klResidual c μ ν huniq) (Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have h1 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam₁ hlam₂
  have h2 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam₂ hlam₁
  have hmul : (lam₂ - lam₁) * klResidual c μ ν huniq lam₂ ≤
      (lam₂ - lam₁) * klResidual c μ ν huniq lam₁ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.2 hlt)

/-- The best-response dual energy `E_d(\Lambda)` is continuous on `(0, \infty)`. -/
theorem continuousOn_dualEnergy {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν) :
    ContinuousOn (dualEnergy c μ ν) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun ⟨lam₀, hlam₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hhalf : 0 < lam₀ / 2 := half_pos hlam₀
  let M : ℝ := klResidual c μ ν huniq (lam₀ / 2) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (klResidual_nonneg c μ ν huniq _) zero_lt_one
  refine ⟨min (lam₀ / 2) (ε / M), lt_min hhalf (div_pos hε hM), fun ⟨lam, hlam⟩ hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hgt : lam₀ / 2 < lam := by
    have := (abs_lt.1 (hdist.trans_le (min_le_left _ _))).1
    linarith
  have hV_le : klResidual c μ ν huniq lam ≤ M := by
    have := klResidual_antitoneOn hadm huniq hhalf hlam hgt.le
    linarith
  have hV0_le : klResidual c μ ν huniq lam₀ ≤ M := by
    have := klResidual_antitoneOn hadm huniq hhalf hlam₀ (half_le_self hlam₀.le)
    linarith
  have h1 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam₀ hlam
  have h2 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam hlam₀
  have hV_nn := klResidual_nonneg c μ ν huniq lam
  have hV0_nn := klResidual_nonneg c μ ν huniq lam₀
  have hdiff_le : |dualEnergy c μ ν lam - dualEnergy c μ ν lam₀| ≤ M * |lam - lam₀| := by
    rw [abs_le]
    rcases le_total lam₀ lam with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      have hlo : -M * (lam - lam₀) ≤ (lam - lam₀) * klResidual c μ ν huniq lam := by
        have : 0 ≤ (lam - lam₀) * (klResidual c μ ν huniq lam + M) := by positivity
        linarith
      have hhi : (lam - lam₀) * klResidual c μ ν huniq lam₀ ≤ M * (lam - lam₀) := by
        nlinarith [sub_nonneg.2 hle]
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hle)]
      have hlo : -M * -(lam - lam₀) ≤ (lam - lam₀) * klResidual c μ ν huniq lam := by
        nlinarith [sub_nonpos.2 hle]
      have hhi : (lam - lam₀) * klResidual c μ ν huniq lam₀ ≤ M * -(lam - lam₀) := by
        nlinarith [sub_nonpos.2 hle]
      constructor <;> linarith
  have hlt : M * |lam - lam₀| < ε := by
    have hdm : |lam - lam₀| < ε / M := hdist.trans_le (min_le_right _ _)
    calc M * |lam - lam₀| < M * (ε / M) := mul_lt_mul_of_pos_left hdm hM
      _ = ε := mul_div_cancel₀ _ hM.ne'
  exact hdiff_le.trans_lt hlt

/-! ### Section 2: Gamma-convergence of `E(\cdot, \Lambda_n)` -/

private lemma lsc_add_ennreal {X : Type*} [TopologicalSpace X] {f g : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun x ↦ f x + g x := by
  rw [lowerSemicontinuous_iff]
  intro x y hy
  rcases lt_or_ge y (f x) with hyf | hfy
  · exact (hf.lowerSemicontinuousAt x y hyf).mono fun _ hz ↦ hz.trans_le le_self_add
  · have hyne : y ≠ ⊤ := hy.ne_top
    have hsub : y - f x < g x :=
      ENNReal.sub_lt_of_lt_add hfy (add_comm (f x) (g x) ▸ hy)
    obtain ⟨b', hyb', hb'g⟩ := exists_between hsub
    rcases lt_or_ge y b' with hyb | hby
    · exact (hg.lowerSemicontinuousAt x y (hyb.trans hb'g)).mono
        fun _ hz ↦ hz.trans_le le_add_self
    · have hyfb' : y < f x + b' := by
        simpa only [add_comm] using ENNReal.lt_add_of_sub_lt_right (Or.inl hyne) hyb'
      obtain ⟨a', hya', ha'f⟩ := exists_between (ENNReal.sub_lt_of_lt_add hby hyfb')
      have hya'b' : y < a' + b' := ENNReal.lt_add_of_sub_lt_right (Or.inl hyne) hya'
      refine ((hf.lowerSemicontinuousAt x a' ha'f).and
        (hg.lowerSemicontinuousAt x b' hb'g)).mono fun _ ⟨h1, h2⟩ ↦ ?_
      exact hya'b'.trans (ENNReal.add_lt_add h1 h2)

/-- Lower semicontinuity of the KL marginal penalty `klResidualOf \mu \nu` in the narrow
topology on `ProbabilityMeasure`. -/
theorem lowerSemicontinuous_klResidualOf {d_x d_y : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    LowerSemicontinuous
      (klResidualOf μ ν :
        ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) →
          ℝ≥0∞) := by
  have h1 : LowerSemicontinuous fun ρ :
      ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) ↦
      klDiv (marginalFst ρ).toMeasure μ := by
    have hc : Continuous fun ρ :
        ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) ↦
        (marginalFst ρ, μ.toProbabilityMeasure) :=
      (continuous_marginalFst d_x d_y).prodMk continuous_const
    have hcomp := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp hc
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure] using hcomp
  have h2 : LowerSemicontinuous fun ρ :
      ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) ↦
      klDiv (marginalSnd ρ).toMeasure ν := by
    have hc : Continuous fun ρ :
        ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) ↦
        (marginalSnd ρ, ν.toProbabilityMeasure) :=
      (continuous_marginalSnd d_x d_y).prodMk continuous_const
    have hcomp := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp hc
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure] using hcomp
  rw [show (klResidualOf μ ν :
        ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) →
          ℝ≥0∞) =
      fun ρ ↦ klDiv (marginalFst ρ).toMeasure μ + klDiv (marginalSnd ρ).toMeasure ν from
    funext (klResidualOf_def μ ν)]
  exact lsc_add_ennreal h1 h2

/-- Lower semicontinuity of `E(\cdot, \Lambda)` on `ProbabilityMeasure` for every `\Lambda`. -/
theorem lowerSemicontinuous_entropicEnergyProb {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (lam : ℝ) :
    LowerSemicontinuous (entropicEnergyProb c μ ν lam) := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hc_lsc : LowerSemicontinuous
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦
        ENNReal.ofReal (c (WithLp.ofLp z))) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (hadm.c_lsc.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  have hint_lsc := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hc_lsc
  have hkl_lsc : LowerSemicontinuous fun ρ :
      ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) ↦
      ENNReal.ofReal lam * klResidualOf μ ν ρ :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      lowerSemicontinuous_klResidualOf fun _ _ h ↦ mul_le_mul_right h _
  rw [show entropicEnergyProb c μ ν lam = fun ρ ↦
        (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
          ENNReal.ofReal lam * klResidualOf μ ν ρ from
    funext (entropicEnergyProb_def c μ ν lam)]
  exact lsc_add_ennreal hint_lsc hkl_lsc

private lemma limsup_entropicEnergyProb_le {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    {Λ : ℕ → ℝ} {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    (ρ₀ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :
    limsup (fun n ↦ (entropicEnergyProb c μ ν (Λ n) ρ₀ : EReal)) atTop ≤
      (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal) := by
  by_cases htop : entropicEnergyProb c μ ν Λ₀ ρ₀ = ⊤
  · simp [htop]
  rw [entropicEnergyProb_def] at htop
  have hkl_ne : klResidualOf μ ν ρ₀ ≠ ∞ := by
    have hmul_ne : ENNReal.ofReal Λ₀ * klResidualOf μ ν ρ₀ ≠ ∞ :=
      (ENNReal.add_lt_top.1 (lt_top_iff_ne_top.2 htop)).2.ne
    intro hkl
    rw [hkl, ENNReal.mul_top (ENNReal.ofReal_pos.2 hΛ₀).ne'] at hmul_ne
    exact hmul_ne rfl
  have htend : Tendsto (fun n ↦ (entropicEnergyProb c μ ν (Λ n) ρ₀ : EReal)) atTop
      (𝓝 (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal)) := by
    refine continuous_coe_ennreal_ereal.continuousAt.tendsto.comp ?_
    simp only [entropicEnergyProb_def]
    exact tendsto_const_nhds.add
      (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hΛ)
        (Or.inr hkl_ne))
  exact htend.limsup_eq.le

/-- Proposition `prop:gamma_cv` in the narrow topology on `ProbabilityMeasure`: for any sequence
`\Lambda_n \to \Lambda_0 > 0` (automatically positive eventually),
`E(\cdot, \Lambda_n) \xrightarrow{\Gamma} E(\cdot, \Lambda_0)`. -/
theorem prop_gamma_cv_prob {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) {Λ : ℕ → ℝ}
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) :
    TauCeti.TendstoGamma
      (fun n ρ ↦ (entropicEnergyProb c μ ν (Λ n) ρ : EReal))
      (fun ρ ↦ (entropicEnergyProb c μ ν Λ₀ ρ : EReal)) := by
  refine ⟨fun ρ₀ u hu ↦ ?_, fun ρ₀ ↦
    ⟨fun _ ↦ ρ₀, tendsto_const_nhds, limsup_entropicEnergyProb_le hΛ₀ hΛ ρ₀⟩⟩
  have ht_seq : Tendsto (fun k : ℕ ↦ Λ₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 Λ₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := Λ₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  have ht_lt : ∀ k : ℕ, Λ₀ * (1 - 1 / ((k : ℝ) + 2)) < Λ₀ := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self _ (one_div_pos.2 hk)
    exact mul_lt_of_lt_one_right hΛ₀ this
  have hE_lim : Tendsto
      (fun k : ℕ ↦ (entropicEnergyProb c μ ν (Λ₀ * (1 - 1 / ((k : ℝ) + 2))) ρ₀ : EReal))
      atTop (𝓝 (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal)) := by
    refine continuous_coe_ennreal_ereal.continuousAt.tendsto.comp ?_
    simp only [entropicEnergyProb_def]
    refine tendsto_const_nhds.add ?_
    refine ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_seq) ?_
    exact Or.inl (ENNReal.ofReal_pos.2 hΛ₀).ne'
  refine le_of_tendsto hE_lim (Eventually.of_forall fun k ↦ ?_)
  set t := Λ₀ * (1 - 1 / ((k : ℝ) + 2))
  have hev : ∀ᶠ n in atTop, t ≤ Λ n :=
    (hΛ.eventually (lt_mem_nhds (ht_lt k))).mono fun _ h ↦ h.le
  have hlsc : LowerSemicontinuous fun ρ ↦ (entropicEnergyProb c μ ν t ρ : EReal) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_entropicEnergyProb hadm t)
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  have hliminf_t : (entropicEnergyProb c μ ν t ρ₀ : EReal) ≤
      liminf (fun n ↦ (entropicEnergyProb c μ ν t (u n) : EReal)) atTop :=
    (hlsc.le_liminf ρ₀).trans (hu.liminf_le_liminf_comp
      (u := fun ρ ↦ (entropicEnergyProb c μ ν t ρ : EReal)))
  refine hliminf_t.trans (liminf_le_liminf (hev.mono fun n hn ↦ ?_))
  rw [EReal.coe_ennreal_le_coe_ennreal_iff, entropicEnergyProb_def, entropicEnergyProb_def]
  gcongr

/-- Proposition `prop:gamma_cv` (`arxiv.tex:348-351`): for any sequence `\Lambda_n \to \Lambda_0
> 0` (automatically positive eventually), `E(\cdot, \Lambda_n) \xrightarrow{\Gamma}
E(\cdot, \Lambda_0)` in `TauCeti.WassersteinSpace 2`. -/
theorem prop_gamma_cv {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) {Λ : ℕ → ℝ}
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) :
    TauCeti.TendstoGamma
      (fun n ρ ↦ (entropicEnergy c μ ν (Λ n) ρ : EReal))
      (fun ρ ↦ (entropicEnergy c μ ν Λ₀ ρ : EReal)) := by
  have hprob := prop_gamma_cv_prob hadm hΛ₀ hΛ
  refine ⟨fun ρ₀ u hu ↦ ?_, fun ρ₀ ↦ ⟨fun _ ↦ ρ₀, tendsto_const_nhds, ?_⟩⟩
  · have hu' :=
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hu
    simpa only [entropicEnergy_def, Function.comp_def] using hprob.le_liminf hu'
  · simpa only [entropicEnergy_def] using
      limsup_entropicEnergyProb_le hΛ₀ hΛ ρ₀.toProbabilityMeasure

/-! ### Section 3: Ball truncation and narrow continuity of `b` -/

private lemma monotoneOn_klFun_Ici_one : MonotoneOn klFun (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_klFun.continuousOn ?_ ?_
  · rw [interior_Ici]
    intro x hx
    exact (hasDerivAt_klFun (lt_trans zero_lt_one hx).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ici, deriv_klFun]
    intro x hx
    exact Real.log_nonneg (le_of_lt hx)

private lemma klFun_add_le_add_klFun_add {u v δ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    0 ≤ klFun (u + δ) ∧ klFun (u + δ) ≤ 1 + klFun v + v := by
  have hv0 : 0 ≤ v := hu.trans huv
  have hnn : 0 ≤ klFun (u + δ) := klFun_nonneg (add_nonneg hu hδ0)
  refine ⟨hnn, ?_⟩
  rcases le_or_gt (u + δ) 1 with hle1 | hgt1
  · have hle : klFun (u + δ) ≤ 1 := by
      rcases eq_or_lt_of_le (add_nonneg hu hδ0) with h0 | hpos
      · rw [← h0, klFun_zero]
      · rw [klFun_apply]
        have hlog : (u + δ) * Real.log (u + δ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)
        linarith
    linarith [klFun_nonneg hv0]
  · have hmono : klFun (u + δ) ≤ klFun (v + 1) :=
      monotoneOn_klFun_Ici_one (mem_Ici.2 hgt1.le) (mem_Ici.2 (by linarith)) (by linarith)
    have hv1 : klFun (v + 1) ≤ 1 + klFun v + v := by
      rcases eq_or_lt_of_le hv0 with rfl | hvpos
      · simp [klFun_one, klFun_zero]
      · rw [klFun_apply, klFun_apply]
        have hdiv : Real.log (v + 1) - Real.log v ≤ 1 / v := by
          rw [← Real.log_div (by positivity) hvpos.ne']
          have := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < v + 1) hvpos)
          have hsq : (v + 1) / v - 1 = 1 / v := by field_simp; ring
          linarith
        have hvlog : v * (Real.log (v + 1) - Real.log v) ≤ 1 := by
          calc v * (Real.log (v + 1) - Real.log v) ≤ v * (1 / v) :=
                mul_le_mul_of_nonneg_left hdiv hvpos.le
            _ = 1 := mul_one_div_cancel hvpos.ne'
        have hlog1 : Real.log (v + 1) ≤ v := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < v + 1)]
        linarith
    exact hmono.trans hv1

private lemma tendsto_klDiv_map_ball_truncation {E W : Type*}
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace E]
    (ρ : ProbabilityMeasure W) (prodM : Measure W)
    (η : Measure E) [IsProbabilityMeasure η]
    (π : W → E) (hπ : Measurable π) (hprod : prodM.map π = η)
    (hkl : klDiv (ρ.toMeasure.map π) η ≠ ∞) :
    Tendsto
      (fun R : ℕ ↦
        klDiv
          ((ρ.toMeasure.restrict (Metric.closedBall (0 : W) R) +
              (1 - ρ.toMeasure (Metric.closedBall (0 : W) R)) • prodM).map π)
          η)
      atTop (𝓝 (klDiv (ρ.toMeasure.map π) η)) := by
  let A : ℕ → Set W := fun R ↦ Metric.closedBall (0 : W) R
  have hAm : ∀ R : ℕ, MeasurableSet (A R) := fun _ ↦ measurableSet_closedBall
  have hAmono : Monotone A := fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)
  have hAiUnion : ⋃ R : ℕ, A R = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true, A, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖z‖
  let α : ℕ → ℝ≥0∞ := fun R ↦ ρ.toMeasure (A R)
  let β : ℕ → ℝ≥0∞ := fun R ↦ 1 - α R
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    simpa only [Function.comp_def, hAiUnion, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := ρ.toMeasure) hAmono
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    simpa only [tsub_self] using
      ENNReal.Tendsto.sub tendsto_const_nhds hα_lim (Or.inl ENNReal.one_ne_top)
  have hβ_ne : ∀ R, β R ≠ ∞ := fun R ↦ ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hβ_le : ∀ R, (β R).toReal ≤ 1 := fun R ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using tsub_le_self)
  have hβ_real_lim : Tendsto (fun R ↦ (β R).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hβ_lim
  let ρπ : Measure E := ρ.toMeasure.map π
  let σ : ℕ → Measure E := fun R ↦ (ρ.toMeasure.restrict (A R)).map π
  let τ : ℕ → Measure E := fun R ↦ (ρ.toMeasure.restrict (A R)ᶜ).map π
  have hsplit : ∀ R, σ R + τ R = ρπ := fun R ↦ by
    rw [← Measure.map_add _ _ hπ, Measure.restrict_add_restrict_compl (hAm R)]
  have hac_ρ : ρπ ≪ η := (klDiv_ne_top_iff.1 hkl).1
  have hint_kl_ρ : Integrable (fun x ↦ klFun (ρπ.rnDeriv η x).toReal) η :=
    (integrable_klFun_rnDeriv_iff hac_ρ).2 (klDiv_ne_top_iff.1 hkl).2
  have hac_σ : ∀ R, σ R ≪ η := fun R ↦
    (Measure.absolutelyContinuous_of_le (Measure.le_iff.2 fun s _ ↦ by
      rw [← hsplit R]; exact le_self_add)).trans hac_ρ
  have hac_τ : ∀ R, τ R ≪ η := fun R ↦
    (Measure.absolutelyContinuous_of_le (Measure.le_iff.2 fun s _ ↦ by
      rw [← hsplit R]; exact le_add_self)).trans hac_ρ
  have h_rn_split : ∀ R, ρπ.rnDeriv η =ᵐ[η] (σ R).rnDeriv η + (τ R).rnDeriv η := fun R ↦ by
    simpa only [hsplit R] using Measure.rnDeriv_add (σ R) (τ R) η
  have h_rn_anti : ∀ R, (τ (R + 1)).rnDeriv η ≤ᵐ[η] (τ R).rnDeriv η := fun R ↦ by
    have hsub : (A (R + 1))ᶜ ⊆ (A R)ᶜ := compl_subset_compl.2 (hAmono (Nat.le_succ R))
    have hrest : ρ.toMeasure.restrict (A R)ᶜ =
        ρ.toMeasure.restrict (A (R + 1))ᶜ +
          ρ.toMeasure.restrict ((A R)ᶜ \ (A (R + 1))ᶜ) := by
      rw [← Measure.restrict_union disjoint_sdiff_self_right
        ((hAm R).compl.diff (hAm (R + 1)).compl), union_sdiff_cancel hsub]
    have hsum : τ R = τ (R + 1) + (ρ.toMeasure.restrict ((A R)ᶜ \ (A (R + 1))ᶜ)).map π := by
      rw [← Measure.map_add _ _ hπ, ← hrest]
    have hrn := Measure.rnDeriv_add (τ (R + 1))
      ((ρ.toMeasure.restrict ((A R)ᶜ \ (A (R + 1))ᶜ)).map π) η
    rw [← hsum] at hrn
    filter_upwards [hrn] with x hx
    rw [hx]
    exact le_self_add
  let d : ℕ → E → ℝ := fun R x ↦ ((τ R).rnDeriv η x).toReal
  have hd_nn : ∀ R, ∀ᵐ x ∂η, 0 ≤ d R x := fun R ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hd_anti : ∀ᵐ x ∂η, Antitone (fun R ↦ d R x) := by
    have hae : ∀ R, ∀ᵐ x ∂η, d (R + 1) x ≤ d R x := fun R ↦ by
      filter_upwards [h_rn_anti R, Measure.rnDeriv_lt_top (τ R) η] with x hle hlt
      exact ENNReal.toReal_mono hlt.ne hle
    filter_upwards [ae_all_iff.2 hae] with x hx
    exact antitone_nat_of_succ_le hx
  have hd_int : ∀ R, Integrable (d R) η := fun R ↦ Measure.integrable_toReal_rnDeriv
  have hd_meas : ∀ R, AEStronglyMeasurable (d R) η := fun R ↦ (hd_int R).aestronglyMeasurable
  have hd_bound : ∀ R, ∀ᵐ x ∂η, ‖d R x‖ ≤ d 0 x := fun R ↦ by
    filter_upwards [hd_anti, hd_nn R] with x hanti hnn
    rw [Real.norm_of_nonneg hnn]
    exact hanti (Nat.zero_le R)
  let dinf : E → ℝ := fun x ↦ ⨅ R : ℕ, d R x
  have hd_lim_inf : ∀ᵐ x ∂η, Tendsto (fun R ↦ d R x) atTop (𝓝 (dinf x)) := by
    filter_upwards [hd_anti, ae_all_iff.2 hd_nn] with x hanti hnn
    exact tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.2 hnn⟩
  have hint_dinf : Tendsto (fun R ↦ ∫ x, d R x ∂η) atTop (𝓝 (∫ x, dinf x ∂η)) :=
    tendsto_integral_of_dominated_convergence (d 0) hd_meas (hd_int 0) hd_bound hd_lim_inf
  have hint_d_val : ∀ R, ∫ x, d R x ∂η = (β R).toReal := fun R ↦ by
    have hsm : ∫ x, d R x ∂η = ∫ x, (1 : ℝ) ∂(τ R) := by
      simpa [d, smul_eq_mul, mul_one] using
        integral_rnDeriv_smul (hac_τ R) (f := fun _ : E ↦ (1 : ℝ))
    rw [hsm, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.map_apply hπ MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      measure_compl (hAm R) (measure_ne_top _ _), measure_univ]
  have hint_d_zero : Tendsto (fun R ↦ ∫ x, d R x ∂η) atTop (𝓝 0) := by
    simpa only [hint_d_val] using hβ_real_lim
  have hint_dinf_zero : ∫ x, dinf x ∂η = 0 := tendsto_nhds_unique hint_dinf hint_d_zero
  have hdinf_int : Integrable dinf η :=
    (hd_int 0).mono' (aestronglyMeasurable_of_tendsto_ae _ hd_meas hd_lim_inf)
      (by filter_upwards [hd_anti, ae_all_iff.2 hd_nn] with x hanti hnn
          rw [Real.norm_of_nonneg (le_ciInf hnn)]
          exact ciInf_le ⟨0, forall_mem_range.2 hnn⟩ 0)
  have hdinf_ae : dinf =ᵐ[η] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_all_iff.2 hd_nn] with x hnn; exact le_ciInf hnn) hdinf_int).1
      hint_dinf_zero
  have hd_zero : ∀ᵐ x ∂η, Tendsto (fun R ↦ d R x) atTop (𝓝 0) := by
    filter_upwards [hd_lim_inf, hdinf_ae] with x hlim h0
    rw [Pi.zero_apply] at h0
    rwa [h0] at hlim
  let m : ℕ → Measure E := fun R ↦ (ρ.toMeasure.restrict (A R) + β R • prodM).map π
  have hm_eq : ∀ R, m R = σ R + (β R).toNNReal • η := fun R ↦ by
    simp only [m, σ]
    rw [Measure.map_add _ _ hπ, Measure.map_smul _ hπ.aemeasurable, hprod,
      ENNReal.smul_def, ENNReal.coe_toNNReal (hβ_ne R)]
  have hm_ac : ∀ R, m R ≪ η := fun R ↦ by
    rw [hm_eq R]
    exact (hac_σ R).add_left
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _)
  have h_rn_m : ∀ R, (m R).rnDeriv η =ᵐ[η] (σ R).rnDeriv η + fun _ ↦ β R := fun R ↦ by
    have h1 := Measure.rnDeriv_add (σ R) ((β R).toNNReal • η) η
    have h2 := Measure.rnDeriv_smul_left η η (β R).toNNReal
    have h3 := Measure.rnDeriv_self η
    rw [← hm_eq R] at h1
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Pi.add_apply, Pi.smul_apply] at hx1 hx2 hx3 ⊢
    rw [hx1, hx2, hx3, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toNNReal (hβ_ne R)]
  let f : E → ℝ := fun x ↦ (ρπ.rnDeriv η x).toReal
  let g : ℕ → E → ℝ := fun R x ↦ ((σ R).rnDeriv η x).toReal
  let h : ℕ → E → ℝ := fun R x ↦ ((m R).rnDeriv η x).toReal
  have hg_le : ∀ R, ∀ᵐ x ∂η, 0 ≤ g R x ∧ g R x ≤ f x ∧ h R x = g R x + (β R).toReal := fun R ↦ by
    filter_upwards [h_rn_split R, h_rn_m R, Measure.rnDeriv_lt_top ρπ η,
      Measure.rnDeriv_lt_top (σ R) η, Measure.rnDeriv_lt_top (τ R) η]
      with x hsp hm_x hlt_ρ hlt_σ hlt_τ
    simp only [Pi.add_apply] at hsp hm_x
    have hσ_ne : (σ R).rnDeriv η x ≠ ∞ := hlt_σ.ne
    have hτ_ne : (τ R).rnDeriv η x ≠ ∞ := hlt_τ.ne
    have hsp_r : f x = g R x + d R x := by
      dsimp [f, g, d]
      rw [hsp, ENNReal.toReal_add hσ_ne hτ_ne]
    refine ⟨ENNReal.toReal_nonneg, ?_, ?_⟩
    · have : 0 ≤ d R x := ENNReal.toReal_nonneg
      linarith
    · dsimp [h, g]
      rw [hm_x, ENNReal.toReal_add hσ_ne (hβ_ne R)]
  have hF_lim : ∀ᵐ x ∂η, Tendsto (fun R ↦ klFun (h R x)) atTop (𝓝 (klFun (f x))) := by
    filter_upwards [hd_zero, ae_all_iff.2 hg_le, ae_all_iff.2 h_rn_split,
      Measure.rnDeriv_lt_top ρπ η] with x hdx hgx hsp hlt_ρ
    have hlim_g : Tendsto (fun R ↦ g R x) atTop (𝓝 (f x)) := by
      have : ∀ R, g R x = f x - d R x := fun R ↦ by
        have := hsp R
        have hle_σ : (σ R).rnDeriv η x ≤ ρπ.rnDeriv η x := by
          rw [this]; exact le_self_add
        have hlt_σ : (σ R).rnDeriv η x < ∞ := hle_σ.trans_lt hlt_ρ
        have hle_τ : (τ R).rnDeriv η x ≤ ρπ.rnDeriv η x := by
          rw [this]; exact le_add_self
        have hlt_τ : (τ R).rnDeriv η x < ∞ := hle_τ.trans_lt hlt_ρ
        dsimp [f, g, d]
        rw [this, Pi.add_apply, ENNReal.toReal_add hlt_σ.ne hlt_τ.ne]
        ring
      simp_rw [this]
      simpa only [sub_zero] using tendsto_const_nhds.sub hdx
    have hlim_h : Tendsto (fun R ↦ h R x) atTop (𝓝 (f x)) := by
      have : ∀ R, h R x = g R x + (β R).toReal := fun R ↦ (hgx R).2.2
      simp_rw [this]
      simpa only [add_zero] using hlim_g.add hβ_real_lim
    exact continuous_klFun.continuousAt.tendsto.comp hlim_h
  let bound : E → ℝ := fun x ↦ 1 + klFun (f x) + f x
  have hbound_int : Integrable bound η :=
    ((integrable_const (1 : ℝ)).add hint_kl_ρ).add Measure.integrable_toReal_rnDeriv
  have hF_meas : ∀ R, AEStronglyMeasurable (fun x ↦ klFun (h R x)) η := fun R ↦
    (measurable_klFun.comp (Measure.measurable_rnDeriv (m R) η).ennreal_toReal).aestronglyMeasurable
  have hF_bound : ∀ R, ∀ᵐ x ∂η, ‖klFun (h R x)‖ ≤ bound x := fun R ↦ by
    filter_upwards [hg_le R] with x ⟨hg0, hgf, hh_eq⟩
    have hh_bnd := klFun_add_le_add_klFun_add hg0 hgf ENNReal.toReal_nonneg (hβ_le R)
    rw [← hh_eq] at hh_bnd
    rw [Real.norm_of_nonneg hh_bnd.1]
    exact hh_bnd.2
  have hF_int : ∀ R, Integrable (fun x ↦ klFun (h R x)) η := fun R ↦
    hbound_int.mono' (hF_meas R) (hF_bound R)
  have hint_kl_lim : Tendsto (fun R ↦ ∫ x, klFun (h R x) ∂η) atTop
      (𝓝 (∫ x, klFun (f x) ∂η)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hfin_m : ∀ R, IsFiniteMeasure (m R) := fun R ↦ by
    rw [hm_eq R]
    have : IsFiniteMeasure (σ R) := Measure.isFiniteMeasure_map _ _
    infer_instance
  have hkl_m_eq : ∀ R, klDiv (m R) η = ENNReal.ofReal (∫ x, klFun (h R x) ∂η) := fun R ↦ by
    have := hfin_m R
    rw [klDiv_eq_integral_klFun]
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hm_ac R, (integrable_klFun_rnDeriv_iff (hm_ac R)).1 (hF_int R)⟩ hcond
  have hkl_ρ_eq : klDiv ρπ η = ENNReal.ofReal (∫ x, klFun (f x) ∂η) := by
    rw [klDiv_eq_integral_klFun]
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hac_ρ, (klDiv_ne_top_iff.1 hkl).2⟩ hcond
  change Tendsto (fun R ↦ klDiv (m R) η) atTop (𝓝 (klDiv ρπ η))
  simp_rw [hkl_m_eq, hkl_ρ_eq]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_kl_lim

/-- Ball truncation of an arbitrary probability measure `\rho \in \mathcal{P}` with finite
energy produces a sequence in `\mathcal{P}_2` whose energies converge to `E(\rho, \Lambda)`. -/
theorem entropicEnergyProb_ball_truncation {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) {lam : ℝ} (hlam : 0 < lam)
    (ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))))
    (hfin : entropicEnergyProb c μ ν lam ρ < ⊤) :
    ∃ ρseq : ℕ → TauCeti.WassersteinSpace 2
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
      Tendsto (fun n ↦ entropicEnergy c μ ν lam (ρseq n)) atTop
        (𝓝 (entropicEnergyProb c μ ν lam ρ)) := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  let W := WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))
  rw [entropicEnergyProb_def] at hfin
  have hkl_lt : klResidualOf μ ν ρ < ⊤ := by
    have hmul : ENNReal.ofReal lam * klResidualOf μ ν ρ < ⊤ := lt_of_le_of_lt le_add_self hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hlam).ne'] at hmul
    exact lt_irrefl ⊤ hmul
  rw [klResidualOf_def, coe_marginalFst, coe_marginalSnd] at hkl_lt
  have hkl1_ne : klDiv (ρ.toMeasure.map (jointProjLeft d_x d_y)) μ ≠ ∞ :=
    (lt_of_le_of_lt le_self_add hkl_lt).ne
  have hkl2_ne : klDiv (ρ.toMeasure.map (jointProjRight d_x d_y)) ν ≠ ∞ :=
    (lt_of_le_of_lt le_add_self hkl_lt).ne
  let prodM : Measure W := jointOfCoupling (μ.prod ν)
  have : IsProbabilityMeasure prodM := isProbabilityMeasure_jointOfCoupling (μ.prod ν)
  have hprod_mom : TauCeti.HasFiniteMoment 2 prodM := by
    let pProb : ProbabilityMeasure W :=
      ⟨jointOfCoupling (μ.prod ν), isProbabilityMeasure_jointOfCoupling (μ.prod ν)⟩
    have h1 : TauCeti.HasFiniteMoment 2 (marginalFst pProb).toMeasure := by
      rw [marginalFst_jointOfCoupling, Measure.fst_prod]
      exact hadm.mu_moment
    have h2 : TauCeti.HasFiniteMoment 2 (marginalSnd pProb).toMeasure := by
      rw [marginalSnd_jointOfCoupling, Measure.snd_prod]
      exact hadm.nu_moment
    exact (hasFiniteMoment_two_iff_marginals pProb).2 ⟨h1, h2⟩
  let A : ℕ → Set W := fun R ↦ Metric.closedBall (0 : W) R
  let α : ℕ → ℝ≥0∞ := fun R ↦ ρ.toMeasure (A R)
  let β : ℕ → ℝ≥0∞ := fun R ↦ 1 - α R
  let m : ℕ → Measure W := fun R ↦ ρ.toMeasure.restrict (A R) + β R • prodM
  have hm_prob : ∀ R, IsProbabilityMeasure (m R) := fun R ↦ by
    refine ⟨?_⟩
    have hle : α R ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    simp only [m, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact add_tsub_cancel_of_le hle
  have hm_mom : ∀ R, TauCeti.HasFiniteMoment 2 (m R) := fun R ↦ by
    have hrest : TauCeti.HasFiniteMoment 2 (ρ.toMeasure.restrict (A R)) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : W) Metric.isBounded_closedBall
        (ae_restrict_mem measurableSet_closedBall)
    have hβ_ne : β R ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hsmul : TauCeti.HasFiniteMoment 2 (β R • prodM) := hprod_mom.smul_measure hβ_ne
    have : IsFiniteMeasure (β R • prodM) := Measure.smul_finite prodM hβ_ne
    exact hrest.add_measure hsmul
  let ρseq : ℕ → TauCeti.WassersteinSpace 2 W :=
    fun R ↦ TauCeti.WassersteinSpace.mk ⟨m R, hm_prob R⟩ (hm_mom R)
  refine ⟨ρseq, ?_⟩
  have hAmono : Monotone A := fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)
  have hAiUnion : ⋃ R : ℕ, A R = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true, A, Metric.mem_closedBall, dist_zero_right]
    exact exists_nat_ge ‖z‖
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    simpa only [Function.comp_def, hAiUnion, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := ρ.toMeasure) hAmono
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    simpa only [tsub_self] using
      ENNReal.Tendsto.sub tendsto_const_nhds hα_lim (Or.inl ENNReal.one_ne_top)
  let fc : W → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c (WithLp.ofLp z))
  have hfc_m : Measurable fc :=
    hadm.c_lsc.measurable.ennreal_ofReal.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
  have hcost_rest : Tendsto (fun R ↦ ∫⁻ z in A R, fc z ∂ρ.toMeasure) atTop
      (𝓝 (∫⁻ z, fc z ∂ρ.toMeasure)) := by
    have heq : ∀ R, ∫⁻ z in A R, fc z ∂ρ.toMeasure = ∫⁻ z, (A R).indicator fc z ∂ρ.toMeasure :=
      fun R ↦ (lintegral_indicator measurableSet_closedBall _).symm
    simp_rw [heq]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun R ↦ (hfc_m.indicator measurableSet_closedBall).aemeasurable)
      (ae_of_all _ fun z R₁ R₂ hR ↦ by
        by_cases hz : z ∈ A R₁
        · simp [hz, hAmono hR hz]
        · simp [hz])
      (ae_of_all _ fun z ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖z‖
        refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
        have hz : z ∈ A R := Metric.mem_closedBall.2 (by
          simpa only [dist_zero_right] using hR₀.trans (Nat.cast_le.2 hR))
        simp [hz])
  have hcost_prod_lt : (∫⁻ z, fc z ∂prodM) < ⊤ := by
    have heq : (∫⁻ z, fc z ∂prodM) = ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) := by
      rw [show prodM = jointOfCoupling (μ.prod ν) from rfl, jointOfCoupling_def,
        lintegral_map hfc_m (MeasurableEquiv.measurable _)]
      rfl
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hadm.c_integrable_prod
      (ae_of_all _ hadm.c_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hcost_lim : Tendsto (fun R ↦ ∫⁻ z, fc z ∂(m R)) atTop (𝓝 (∫⁻ z, fc z ∂ρ.toMeasure)) := by
    have heq : ∀ R, ∫⁻ z, fc z ∂(m R) =
        (∫⁻ z in A R, fc z ∂ρ.toMeasure) + β R * ∫⁻ z, fc z ∂prodM := fun R ↦ by
      simp only [m, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      rfl
    simp_rw [heq]
    simpa only [zero_mul, add_zero] using hcost_rest.add
      (ENNReal.Tendsto.mul_const hβ_lim (Or.inr hcost_prod_lt.ne))
  have hprod1 : prodM.map (jointProjLeft d_x d_y) = μ := by
    rw [show prodM = jointOfCoupling (μ.prod ν) from rfl, jointOfCoupling_def,
      Measure.map_map (jointProjLeft d_x d_y).continuous.measurable (MeasurableEquiv.measurable _)]
    exact Measure.fst_prod
  have hprod2 : prodM.map (jointProjRight d_x d_y) = ν := by
    rw [show prodM = jointOfCoupling (μ.prod ν) from rfl, jointOfCoupling_def,
      Measure.map_map (jointProjRight d_x d_y).continuous.measurable (MeasurableEquiv.measurable _)]
    exact Measure.snd_prod
  have hkl1_lim := tendsto_klDiv_map_ball_truncation ρ prodM μ (jointProjLeft d_x d_y)
    (jointProjLeft d_x d_y).continuous.measurable hprod1 hkl1_ne
  have hkl2_lim := tendsto_klDiv_map_ball_truncation ρ prodM ν (jointProjRight d_x d_y)
    (jointProjRight d_x d_y).continuous.measurable hprod2 hkl2_ne
  have hE_eq : ∀ R, entropicEnergy c μ ν lam (ρseq R) =
      (∫⁻ z, fc z ∂(m R)) + ENNReal.ofReal lam *
        (klDiv ((m R).map (jointProjLeft d_x d_y)) μ +
          klDiv ((m R).map (jointProjRight d_x d_y)) ν) := fun R ↦ by
    rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, coe_marginalFst,
      coe_marginalSnd]
    have hcoe : (ρseq R).toProbabilityMeasure.toMeasure = m R :=
      (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
        (ProbabilityMeasure.coe_mk _ _)
    rw [hcoe]
  simp_rw [hE_eq, entropicEnergyProb_def, klResidualOf_def, coe_marginalFst, coe_marginalSnd]
  exact hcost_lim.add
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (hkl1_lim.add hkl2_lim))

/-- The infimum of `E(\cdot, \Lambda)` over all probability measures equals its infimum
`E_d(\Lambda)` over `\mathcal{P}_2`. -/
theorem iInf_entropicEnergyProb_eq_dualEnergyENN {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) {lam : ℝ} (hlam : 0 < lam) :
    (⨅ ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
        entropicEnergyProb c μ ν lam ρ) =
      dualEnergyENN c μ ν lam := by
  refine le_antisymm ?_ (le_iInf fun ρ ↦ ?_)
  · rw [dualEnergyENN_eq_iInf]
    refine le_iInf fun ρ ↦ ?_
    rw [entropicEnergy_def]
    exact iInf_le _ ρ.toProbabilityMeasure
  · by_cases htop : entropicEnergyProb c μ ν lam ρ = ⊤
    · simp [htop]
    obtain ⟨ρseq, hlim⟩ := entropicEnergyProb_ball_truncation hadm hlam ρ (lt_top_iff_ne_top.2 htop)
    exact ge_of_tendsto hlim
      (Eventually.of_forall fun n ↦ dualEnergyENN_le_entropicEnergy c μ ν lam (ρseq n))

private lemma klResidualOf_midpoint_lt {d_x d_y : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ b : ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))}
    (h1_ρ : klDiv (marginalFst ρ).toMeasure μ ≠ ∞)
    (h2_ρ : klDiv (marginalSnd ρ).toMeasure ν ≠ ∞)
    (h1_b : klDiv (marginalFst b).toMeasure μ ≠ ∞)
    (h2_b : klDiv (marginalSnd b).toMeasure ν ≠ ∞)
    (hmar : (marginalFst ρ).toMeasure ≠ (marginalFst b).toMeasure ∨
      (marginalSnd ρ).toMeasure ≠ (marginalSnd b).toMeasure) :
    let hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add]
      norm_num
    klResidualOf μ ν (ρ.convexComb hhalf b) <
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klResidualOf μ ν ρ +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klResidualOf μ ν b := by
  intro hhalf
  have hhalf_nn : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
  have hhalf_pos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  let ρm := ρ.convexComb hhalf b
  have hm_eq : ρm.toMeasure =
      (2⁻¹ : ℝ≥0) • ρ.toMeasure + (2⁻¹ : ℝ≥0) • b.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_convexComb]
    rfl
  have hfst_eq : (marginalFst ρm).toMeasure =
      (2⁻¹ : ℝ≥0) • (marginalFst ρ).toMeasure + (2⁻¹ : ℝ≥0) • (marginalFst b).toMeasure := by
    rw [coe_marginalFst, hm_eq, Measure.map_add _ _ (jointProjLeft d_x d_y).continuous.measurable,
      Measure.map_smul _ (jointProjLeft d_x d_y).continuous.measurable.aemeasurable,
      Measure.map_smul _ (jointProjLeft d_x d_y).continuous.measurable.aemeasurable,
      ← coe_marginalFst, ← coe_marginalFst]
  have hsnd_eq : (marginalSnd ρm).toMeasure =
      (2⁻¹ : ℝ≥0) • (marginalSnd ρ).toMeasure + (2⁻¹ : ℝ≥0) • (marginalSnd b).toMeasure := by
    rw [coe_marginalSnd, hm_eq, Measure.map_add _ _ (jointProjRight d_x d_y).continuous.measurable,
      Measure.map_smul _ (jointProjRight d_x d_y).continuous.measurable.aemeasurable,
      Measure.map_smul _ (jointProjRight d_x d_y).continuous.measurable.aemeasurable,
      ← coe_marginalSnd, ← coe_marginalSnd]
  have hle1 : klDiv (marginalFst ρm).toMeasure μ ≤
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst ρ).toMeasure μ +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst b).toMeasure μ := by
    rw [hfst_eq]; exact TauCeti.klDiv_smul_add_smul_le hhalf_nn
  have hle2 : klDiv (marginalSnd ρm).toMeasure ν ≤
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd ρ).toMeasure ν +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd b).toMeasure ν := by
    rw [hsnd_eq]; exact TauCeti.klDiv_smul_add_smul_le hhalf_nn
  have hrhs1_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst ρ).toMeasure μ +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst b).toMeasure μ ≠ ∞ :=
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top h1_ρ.lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top h1_b.lt_top⟩).ne
  have hrhs2_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd ρ).toMeasure ν +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd b).toMeasure ν ≠ ∞ :=
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top h2_ρ.lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top h2_b.lt_top⟩).ne
  have hlhs1_ne : klDiv (marginalFst ρm).toMeasure μ ≠ ∞ :=
    (hle1.trans_lt (lt_top_iff_ne_top.2 hrhs1_ne)).ne
  have hlhs2_ne : klDiv (marginalSnd ρm).toMeasure ν ≠ ∞ :=
    (hle2.trans_lt (lt_top_iff_ne_top.2 hrhs2_ne)).ne
  rw [klResidualOf_def, klResidualOf_def, klResidualOf_def]
  rcases hmar with hne1 | hne2
  · have hlt1 : klDiv (marginalFst ρm).toMeasure μ <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst ρ).toMeasure μ +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst b).toMeasure μ := by
      rw [hfst_eq]; exact TauCeti.klDiv_smul_add_smul_lt hhalf_pos hhalf_pos hhalf_nn h1_ρ h1_b hne1
    calc klDiv (marginalFst ρm).toMeasure μ + klDiv (marginalSnd ρm).toMeasure ν
        < (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst ρ).toMeasure μ +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst b).toMeasure μ) +
          (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd ρ).toMeasure ν +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd b).toMeasure ν) :=
          ENNReal.add_lt_add_of_lt_of_le hlhs2_ne hlt1 hle2
      _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (klDiv (marginalFst ρ).toMeasure μ + klDiv (marginalSnd ρ).toMeasure ν) +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (klDiv (marginalFst b).toMeasure μ + klDiv (marginalSnd b).toMeasure ν) := by ring
  · have hlt2 : klDiv (marginalSnd ρm).toMeasure ν <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd ρ).toMeasure ν +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd b).toMeasure ν := by
      rw [hsnd_eq]; exact TauCeti.klDiv_smul_add_smul_lt hhalf_pos hhalf_pos hhalf_nn h2_ρ h2_b hne2
    calc klDiv (marginalFst ρm).toMeasure μ + klDiv (marginalSnd ρm).toMeasure ν
        = klDiv (marginalSnd ρm).toMeasure ν + klDiv (marginalFst ρm).toMeasure μ := add_comm _ _
      _ < (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd ρ).toMeasure ν +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalSnd b).toMeasure ν) +
          (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst ρ).toMeasure μ +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (marginalFst b).toMeasure μ) :=
          ENNReal.add_lt_add_of_lt_of_le hlhs1_ne hlt2 hle1
      _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (klDiv (marginalFst ρ).toMeasure μ + klDiv (marginalSnd ρ).toMeasure ν) +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (klDiv (marginalFst b).toMeasure μ + klDiv (marginalSnd b).toMeasure ν) := by ring

/-- Any probability measure `\rho \in \mathcal{P}` satisfying
`E(\rho, \Lambda) \le E_d(\Lambda)` automatically lies in `\mathcal{P}_2` and equals
`b[\Lambda]`. -/
theorem eq_bestResponse_of_entropicEnergyProb_le {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ProbabilityMeasure (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))}
    (hρ : entropicEnergyProb c μ ν lam ρ ≤ dualEnergyENN c μ ν lam) :
    ρ = (bestResponse c μ ν huniq lam).toProbabilityMeasure := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  let b := bestResponse c μ ν huniq lam
  have hfin_ρ : entropicEnergyProb c μ ν lam ρ < ⊤ :=
    hρ.trans_lt (entropicEnergyProb_prod_lt_top hadm lam)
  have hkl_ρ_lt : klResidualOf μ ν ρ < ⊤ := by
    rw [entropicEnergyProb_def] at hfin_ρ
    have hmul : ENNReal.ofReal lam * klResidualOf μ ν ρ < ⊤ := lt_of_le_of_lt le_add_self hfin_ρ
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hlam).ne'] at hmul
    exact lt_irrefl ⊤ hmul
  have hkl1_ρ_ne : klDiv (marginalFst ρ).toMeasure μ ≠ ∞ :=
    (lt_of_le_of_lt (by rw [klResidualOf_def]; exact le_self_add) hkl_ρ_lt).ne
  have hkl2_ρ_ne : klDiv (marginalSnd ρ).toMeasure ν ≠ ∞ :=
    (lt_of_le_of_lt (by rw [klResidualOf_def]; exact le_add_self) hkl_ρ_lt).ne
  have hkl_b_lt := klResidualENN_lt_top hadm huniq hlam
  rw [klResidualENN_eq_klResidualOf, klResidualOf_def] at hkl_b_lt
  have hkl1_b_ne : klDiv (marginalFst b.toProbabilityMeasure).toMeasure μ ≠ ∞ :=
    (lt_of_le_of_lt le_self_add hkl_b_lt).ne
  have hkl2_b_ne : klDiv (marginalSnd b.toProbabilityMeasure).toMeasure ν ≠ ∞ :=
    (lt_of_le_of_lt le_add_self hkl_b_lt).ne
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  let ρm := ρ.convexComb hhalf b.toProbabilityMeasure
  have hm_eq : ρm.toMeasure =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • ρ.toMeasure +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • b.toProbabilityMeasure.toMeasure :=
    ProbabilityMeasure.toMeasure_convexComb hhalf ρ b.toProbabilityMeasure
  have hmar : (marginalFst ρ).toMeasure = (marginalFst b.toProbabilityMeasure).toMeasure ∧
      (marginalSnd ρ).toMeasure = (marginalSnd b.toProbabilityMeasure).toMeasure := by
    by_contra hne
    rw [not_and_or] at hne
    have hkl_lt_mix := klResidualOf_midpoint_lt hkl1_ρ_ne hkl2_ρ_ne hkl1_b_ne hkl2_b_ne hne
    have hcost_mix : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρm.toMeasure) =
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂b.toProbabilityMeasure.toMeasure) := by
      rw [hm_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      rfl
    have hcost_ρ_lt : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure) < ⊤ := by
      rw [entropicEnergyProb_def] at hfin_ρ
      exact lt_of_le_of_lt le_self_add hfin_ρ
    have hcost_b_lt :
        (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂b.toProbabilityMeasure.toMeasure) < ⊤ := by
      have hb_fin := entropicEnergy_bestResponse_lt_top hadm huniq hlam
      rw [entropicEnergy_def, entropicEnergyProb_def] at hb_fin
      exact lt_of_le_of_lt le_self_add hb_fin
    have hcost_mix_ne : (∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρm.toMeasure) ≠ ∞ := by
      rw [hcost_mix]
      exact (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hcost_ρ_lt,
        ENNReal.mul_lt_top ENNReal.coe_lt_top hcost_b_lt⟩).ne
    have hEm_lt : entropicEnergyProb c μ ν lam ρm <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * entropicEnergyProb c μ ν lam ρ +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * entropicEnergy c μ ν lam b := by
      rw [entropicEnergyProb_def, entropicEnergyProb_def, entropicEnergy_def,
        entropicEnergyProb_def, hcost_mix]
      have hmul_lt : ENNReal.ofReal lam * klResidualOf μ ν ρm <
          ENNReal.ofReal lam *
            (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klResidualOf μ ν ρ +
              ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * klResidualOf μ ν b.toProbabilityMeasure) := by
        simpa only [mul_comm (ENNReal.ofReal lam)] using
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hlam).ne' ENNReal.ofReal_ne_top hkl_lt_mix
      have hadd_lt := ENNReal.add_lt_add_left (hcost_mix ▸ hcost_mix_ne) hmul_lt
      refine hadd_lt.trans_eq ?_
      ring
    have hrhs_le : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * entropicEnergyProb c μ ν lam ρ +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * entropicEnergy c μ ν lam b ≤ dualEnergyENN c μ ν lam := by
      rw [← dualEnergyENN_eq_bestResponse huniq hlam]
      calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * entropicEnergyProb c μ ν lam ρ +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * dualEnergyENN c μ ν lam
          ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * dualEnergyENN c μ ν lam +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * dualEnergyENN c μ ν lam := by gcongr
        _ = (((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) * dualEnergyENN c μ ν lam := by ring
        _ = dualEnergyENN c μ ν lam := by rw [hhalf, one_mul]
    have hge : dualEnergyENN c μ ν lam ≤ entropicEnergyProb c μ ν lam ρm := by
      rw [← iInf_entropicEnergyProb_eq_dualEnergyENN hadm hlam]
      exact iInf_le _ ρm
    exact (hge.trans_lt (hEm_lt.trans_le hrhs_le)).false
  have hmom_ρ : TauCeti.HasFiniteMoment 2 ρ.toMeasure := by
    have hmom_b := (hasFiniteMoment_two_iff_marginals b.toProbabilityMeasure).1
      (TauCeti.WassersteinSpace.hasFiniteMoment b)
    exact (hasFiniteMoment_two_iff_marginals ρ).2 ⟨hmar.1 ▸ hmom_b.1, hmar.2 ▸ hmom_b.2⟩
  let ρW := TauCeti.WassersteinSpace.mk ρ hmom_ρ
  have hmin : IsMinOn (entropicEnergy c μ ν lam) univ ρW := fun σ _ ↦ by
    rw [entropicEnergy_def, TauCeti.WassersteinSpace.coe_mk]
    exact hρ.trans (dualEnergyENN_le_entropicEnergy c μ ν lam σ)
  have heqW : ρW = b := eq_bestResponse_of_isMinOn huniq hlam hmin
  simpa only [ρW, TauCeti.WassersteinSpace.coe_mk] using
    congrArg TauCeti.WassersteinSpace.toProbabilityMeasure heqW

/-- Sequential narrow continuity of `b[\Lambda]`: if `0 < \Lambda_n` and `\Lambda_n \to
\Lambda_0 > 0`, then `b[\Lambda_n] \to b[\Lambda_0]` narrowly in `ProbabilityMeasure`. -/
theorem tendsto_bestResponse_probabilityMeasure_seq {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ : ℕ → ℝ} (hΛ_pos : ∀ n, 0 < Λ n) {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) :
    Tendsto (fun n ↦ (bestResponse c μ ν huniq (Λ n)).toProbabilityMeasure) atTop
      (𝓝 (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure) := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  have hhalf : 0 < Λ₀ / 2 := half_pos hΛ₀
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.1 ((hΛ.comp hφ).eventually (lt_mem_nhds (half_lt_self hΛ₀)))
  let u : ℕ → ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
    fun k ↦ (bestResponse c μ ν huniq (Λ (φ (k + k₀)))).toProbabilityMeasure
  let Λ' : ℕ → ℝ := fun k ↦ Λ (φ (k + k₀))
  have hΛ'_pos : ∀ k, 0 < Λ' k := fun k ↦ hΛ_pos _
  have hΛ'_ge : ∀ k, Λ₀ / 2 ≤ Λ' k := fun k ↦ (hk₀ (k + k₀) (Nat.le_add_left _ _)).le
  have hΛ'_lim : Tendsto Λ' atTop (𝓝 Λ₀) :=
    (hΛ.comp hφ).comp (tendsto_add_atTop_nat k₀)
  let Cprod : ℝ≥0∞ := ENNReal.ofReal (∫ z, c z ∂(μ.prod ν))
  let C : ℝ≥0∞ := (ENNReal.ofReal (Λ₀ / 2))⁻¹ * Cprod
  have hC_ne : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hhalf).ne') ENNReal.ofReal_ne_top
  have hkl_le : ∀ k, klResidualOf μ ν (u k) ≤ C := fun k ↦ by
    have hE : entropicEnergyProb c μ ν (Λ' k) (u k) ≤ Cprod := by
      change entropicEnergy c μ ν (Λ' k) (bestResponse c μ ν huniq (Λ' k)) ≤ Cprod
      rw [← dualEnergyENN_eq_bestResponse huniq (hΛ'_pos k)]
      exact dualEnergyENN_le_integral_prod hadm (Λ' k)
    have hmul_le : ENNReal.ofReal (Λ₀ / 2) * klResidualOf μ ν (u k) ≤ Cprod := by
      have h1 : ENNReal.ofReal (Λ₀ / 2) * klResidualOf μ ν (u k) ≤
          ENNReal.ofReal (Λ' k) * klResidualOf μ ν (u k) := by
        gcongr; exact hΛ'_ge k
      have h2 : ENNReal.ofReal (Λ' k) * klResidualOf μ ν (u k) ≤
          entropicEnergyProb c μ ν (Λ' k) (u k) := by
        rw [entropicEnergyProb_def]; exact le_add_self
      exact h1.trans (h2.trans hE)
    calc klResidualOf μ ν (u k)
        = (ENNReal.ofReal (Λ₀ / 2))⁻¹ * (ENNReal.ofReal (Λ₀ / 2) * klResidualOf μ ν (u k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hhalf).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ C := mul_le_mul_right hmul_le _
  let S : Set (ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) := range u
  let S_coup : Set (Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
    range fun k ↦ couplingOfJoint (u k).toMeasure
  have htight_μ : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
  have htight_ν : IsTightMeasureSet {ν} := isTightMeasureSet_singleton
  have htight_fst : IsTightMeasureSet (Measure.fst '' S_coup) := by
    refine (TauCeti.isTightMeasureSet_setOf_klDiv_le htight_μ hC_ne).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [couplingOfJoint_fst]
    exact ⟨inferInstance, (le_self_add.trans_eq (klResidualOf_def _ _ _).symm).trans (hkl_le k)⟩
  have htight_snd : IsTightMeasureSet (Measure.snd '' S_coup) := by
    refine (TauCeti.isTightMeasureSet_setOf_klDiv_le htight_ν hC_ne).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [couplingOfJoint_snd]
    exact ⟨inferInstance, (le_add_self.trans_eq (klResidualOf_def _ _ _).symm).trans (hkl_le k)⟩
  have htight_coup : IsTightMeasureSet S_coup := IsTightMeasureSet.prodMk htight_fst htight_snd
  have htight_S : IsTightMeasureSet {m | ∃ ρ ∈ S, ρ.toMeasure = m} := by
    have heq : {m | ∃ ρ ∈ S, ρ.toMeasure = m} =
        Measure.map (MeasurableEquiv.toLp 2 _) '' S_coup := by
      ext m
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨couplingOfJoint (u k).toMeasure, ⟨k, rfl⟩, jointOfCoupling_couplingOfJoint _⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨u k, ⟨k, rfl⟩, (jointOfCoupling_couplingOfJoint _).symm⟩
    rw [heq]
    exact htight_coup.map (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight_S
  obtain ⟨ρ₀, -, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
  have hγ := prop_gamma_cv_prob hadm hΛ₀ (hΛ'_lim.comp hψ_mono.tendsto_atTop)
  have hliminf : (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal) ≤
      liminf (fun k ↦ (entropicEnergyProb c μ ν (Λ' (ψ k)) (u (ψ k)) : EReal)) atTop :=
    hγ.le_liminf hψ_lim
  have hE_le : ∀ k, entropicEnergyProb c μ ν (Λ' (ψ k)) (u (ψ k)) ≤
      entropicEnergy c μ ν (Λ' (ψ k)) (bestResponse c μ ν huniq Λ₀) := fun k ↦ by
    change entropicEnergy c μ ν (Λ' (ψ k)) (bestResponse c μ ν huniq (Λ' (ψ k))) ≤ _
    rw [← dualEnergyENN_eq_bestResponse huniq (hΛ'_pos (ψ k))]
    exact dualEnergyENN_le_entropicEnergy c μ ν (Λ' (ψ k)) (bestResponse c μ ν huniq Λ₀)
  have hrec : limsup (fun k ↦ (entropicEnergy c μ ν (Λ' (ψ k))
      (bestResponse c μ ν huniq Λ₀) : EReal)) atTop ≤
      (dualEnergyENN c μ ν Λ₀ : EReal) := by
    rw [dualEnergyENN_eq_bestResponse huniq hΛ₀]
    simpa only [entropicEnergy_def, Function.comp_def] using
      limsup_entropicEnergyProb_le hΛ₀ (hΛ'_lim.comp hψ_mono.tendsto_atTop)
        (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure
  have hle_dual : (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal) ≤ (dualEnergyENN c μ ν Λ₀ : EReal) :=
    calc (entropicEnergyProb c μ ν Λ₀ ρ₀ : EReal)
        ≤ liminf (fun k ↦ (entropicEnergyProb c μ ν (Λ' (ψ k)) (u (ψ k)) : EReal)) atTop :=
          hliminf
      _ ≤ liminf (fun k ↦ (entropicEnergy c μ ν (Λ' (ψ k))
            (bestResponse c μ ν huniq Λ₀) : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦
            EReal.coe_ennreal_le_coe_ennreal_iff.2 (hE_le k))
      _ ≤ limsup (fun k ↦ (entropicEnergy c μ ν (Λ' (ψ k))
            (bestResponse c μ ν huniq Λ₀) : EReal)) atTop := liminf_le_limsup
      _ ≤ (dualEnergyENN c μ ν Λ₀ : EReal) := hrec
  have hρ₀_eq : ρ₀ = (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure :=
    eq_bestResponse_of_entropicEnergyProb_le hadm huniq hΛ₀
      (EReal.coe_ennreal_le_coe_ennreal_iff.1 hle_dual)
  refine ⟨fun k ↦ ψ k + k₀, ?_⟩
  simpa only [Function.comp_def, u, hρ₀_eq] using hψ_lim

/-- Narrow continuity of `b[\Lambda]` at every `\Lambda_0 > 0` (`lem:continuity_b(rho)`,
narrow topology). -/
theorem tendsto_bestResponse_probabilityMeasure {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) :
    Tendsto (fun lam ↦ (bestResponse c μ ν huniq lam).toProbabilityMeasure) (𝓝 Λ₀)
      (𝓝 (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure) := by
  refine tendsto_iff_seq_tendsto.2 fun Λ hΛ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hΛ.eventually (isOpen_Ioi.mem_nhds hΛ₀))
  have hseq := tendsto_bestResponse_probabilityMeasure_seq hadm huniq
    (Λ := fun k ↦ Λ (k + N₀)) (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left _ _)) hΛ₀
    (hΛ.comp (tendsto_add_atTop_nat N₀))
  exact (tendsto_add_atTop_iff_nat N₀).1 hseq

/-- The best-response map `\Lambda \mapsto b[\Lambda]` is narrowly continuous on `(0, \infty)`. -/
theorem continuousOn_bestResponse_probabilityMeasure {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν) :
    ContinuousOn (fun lam ↦ (bestResponse c μ ν huniq lam).toProbabilityMeasure) (Ioi 0) :=
  fun _ hΛ₀ ↦ (tendsto_bestResponse_probabilityMeasure hadm huniq hΛ₀).mono_left nhdsWithin_le_nhds

/-! ### Section 4: Continuity of `V` and Danskin's theorem -/

/-- Lemma `lem:continuity_V` (`arxiv.tex:380-382`): `V : (0, \infty) \to [0, \infty)` is
continuous. -/
theorem lem_continuity_V {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν) :
    ContinuousOn (klResidual c μ ν huniq) (Ioi 0) := by
  intro Λ₀ hΛ₀
  refine ContinuousAt.continuousWithinAt ?_
  change Tendsto (klResidual c μ ν huniq) (𝓝 Λ₀) (𝓝 (klResidual c μ ν huniq Λ₀))
  refine tendsto_iff_seq_tendsto.2 fun Λ hΛ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hΛ.eventually (isOpen_Ioi.mem_nhds hΛ₀))
  have hpos : ∀ᶠ n in atTop, 0 < Λ n := eventually_atTop.2 ⟨N₀, hN₀⟩
  have hb_lim : Tendsto (fun n ↦ (bestResponse c μ ν huniq (Λ n)).toProbabilityMeasure) atTop
      (𝓝 (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure) :=
    (tendsto_bestResponse_probabilityMeasure hadm huniq hΛ₀).comp hΛ
  have hEd_lim : Tendsto (fun n ↦ dualEnergy c μ ν (Λ n)) atTop (𝓝 (dualEnergy c μ ν Λ₀)) :=
    ((continuousOn_dualEnergy hadm huniq Λ₀ hΛ₀).tendsto.mono_left
      (nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds hΛ₀)).ge).comp hΛ
  have hc_lsc : LowerSemicontinuous
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)) ↦
        ENNReal.ofReal (c (WithLp.ofLp z))) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (hadm.c_lsc.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  have hint_lsc := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hc_lsc
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hkl_lsc := lowerSemicontinuous_klResidualOf (d_x := d_x) (d_y := d_y) (μ := μ) (ν := ν)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo : ∀ᶠ n in atTop, klResidual c μ ν huniq Λ₀ - ε < klResidual c μ ν huniq (Λ n) := by
    by_cases hr0 : klResidual c μ ν huniq Λ₀ - ε < 0
    · exact Eventually.of_forall fun n ↦ hr0.trans_le (klResidual_nonneg _ _ _ _ _)
    push Not at hr0
    have hr_lt : ENNReal.ofReal (klResidual c μ ν huniq Λ₀ - ε) <
        klResidualENN c μ ν huniq Λ₀ := by
      rw [← ENNReal.ofReal_toReal (klResidualENN_lt_top hadm huniq hΛ₀).ne, ← klResidual_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr0 (sub_lt_self _ hε))).2
        (sub_lt_self _ hε)
    have hopen : IsOpen {ρ | ENNReal.ofReal (klResidual c μ ν huniq Λ₀ - ε) <
        klResidualOf μ ν ρ} := hkl_lsc.isOpen_preimage _
    have hmem : (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure ∈
        {ρ | ENNReal.ofReal (klResidual c μ ν huniq Λ₀ - ε) < klResidualOf μ ν ρ} := by
      change ENNReal.ofReal (klResidual c μ ν huniq Λ₀ - ε) <
        klResidualOf μ ν (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure
      rwa [← klResidualENN_eq_klResidualOf]
    have hev := hb_lim.eventually (hopen.mem_nhds hmem)
    filter_upwards [hev, hpos] with n hn hnpos
    rw [← klResidualENN_eq_klResidualOf] at hn
    have hne := (klResidualENN_lt_top hadm huniq hnpos).ne
    rw [← ENNReal.ofReal_toReal hne, ← klResidual_def] at hn
    exact lt_of_not_ge fun hle ↦ hn.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hhi : ∀ᶠ n in atTop, klResidual c μ ν huniq (Λ n) < klResidual c μ ν huniq Λ₀ + ε := by
    let C₀ : ℝ := ∫ z, c (WithLp.ofLp z) ∂
      (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure.toMeasure
    have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun z ↦ hadm.c_nonneg _
    have hEd₀ := dualEnergy_eq_integral_cost_add hadm huniq hΛ₀
    let η₀ : ℝ := (ε * Λ₀) / (4 + 2 * (klResidual c μ ν huniq Λ₀ + ε))
    have hη₀ : 0 < η₀ :=
      div_pos (mul_pos hε hΛ₀) (by linarith [klResidual_nonneg c μ ν huniq Λ₀])
    have hη_lt : η₀ < Λ₀ / 2 := by
      have hV0 := klResidual_nonneg c μ ν huniq Λ₀
      have hden : 4 + 2 * (klResidual c μ ν huniq Λ₀ + ε) > 2 * ε := by linarith
      calc η₀ = (ε * Λ₀) / (4 + 2 * (klResidual c μ ν huniq Λ₀ + ε)) := rfl
        _ < (ε * Λ₀) / (2 * ε) :=
          div_lt_div_of_pos_left (mul_pos hε hΛ₀) (by positivity) hden
        _ = Λ₀ / 2 := by field_simp
    have hev_cost : ∀ᶠ n in atTop,
        C₀ - η₀ < ∫ z, c (WithLp.ofLp z) ∂
          (bestResponse c μ ν huniq (Λ n)).toProbabilityMeasure.toMeasure := by
      by_cases hC_lt : C₀ - η₀ < 0
      · exact Eventually.of_forall fun n ↦ hC_lt.trans_le (integral_nonneg fun z ↦ hadm.c_nonneg _)
      push Not at hC_lt
      have hint₀ := integrable_cost_bestResponse hadm huniq hΛ₀
      have hENN_lt : ENNReal.ofReal (C₀ - η₀) <
          ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
            (bestResponse c μ ν huniq Λ₀).toProbabilityMeasure.toMeasure := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint₀ (ae_of_all _ fun z ↦ hadm.c_nonneg _)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hC_lt (sub_lt_self _ hη₀))).2
          (sub_lt_self _ hη₀)
      have hopen : IsOpen {ρ : ProbabilityMeasure
          (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) |
          ENNReal.ofReal (C₀ - η₀) < ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure} :=
        hint_lsc.isOpen_preimage _
      have hev := hb_lim.eventually (hopen.mem_nhds hENN_lt)
      filter_upwards [hev, hpos] with n hn hnpos
      have hintn := integrable_cost_bestResponse hadm huniq hnpos
      rw [← ofReal_integral_eq_lintegral_ofReal hintn (ae_of_all _ fun z ↦ hadm.c_nonneg _)] at hn
      exact lt_of_not_ge fun hle ↦ hn.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hev_Ed : ∀ᶠ n in atTop, dualEnergy c μ ν (Λ n) < dualEnergy c μ ν Λ₀ + η₀ :=
      hEd_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη₀))
    have hev_lam : ∀ᶠ n in atTop, Λ₀ - η₀ < Λ n :=
      hΛ.eventually (lt_mem_nhds (sub_lt_self _ hη₀))
    filter_upwards [hev_cost, hev_Ed, hev_lam, hpos] with n hcn hEn hlamn hnpos
    have hEdn := dualEnergy_eq_integral_cost_add hadm huniq hnpos
    have hmul_lt : Λ n * klResidual c μ ν huniq (Λ n) <
        Λ₀ * klResidual c μ ν huniq Λ₀ + 2 * η₀ := by linarith
    have hlamn_pos : 0 < Λ₀ - η₀ := sub_pos.2 (hη_lt.trans (half_lt_self hΛ₀))
    have hV0_nn := klResidual_nonneg c μ ν huniq Λ₀
    have hbound1 : (Λ₀ - η₀) * klResidual c μ ν huniq (Λ n) ≤
        Λ n * klResidual c μ ν huniq (Λ n) :=
      mul_le_mul_of_nonneg_right hlamn.le (klResidual_nonneg _ _ _ _ _)
    have hbound2 : Λ₀ * klResidual c μ ν huniq Λ₀ + 2 * η₀ <
        (Λ₀ - η₀) * (klResidual c μ ν huniq Λ₀ + ε) := by
      have : 2 * η₀ + η₀ * (klResidual c μ ν huniq Λ₀ + ε) < ε * Λ₀ := by
        have hden_pos : 0 < 4 + 2 * (klResidual c μ ν huniq Λ₀ + ε) := by positivity
        have hlt_num : (2 + (klResidual c μ ν huniq Λ₀ + ε)) * (ε * Λ₀) <
            (4 + 2 * (klResidual c μ ν huniq Λ₀ + ε)) * (ε * Λ₀) := by
          nlinarith [mul_pos hε hΛ₀]
        calc 2 * η₀ + η₀ * (klResidual c μ ν huniq Λ₀ + ε)
            = (2 + (klResidual c μ ν huniq Λ₀ + ε)) * η₀ := by ring
          _ = ((2 + (klResidual c μ ν huniq Λ₀ + ε)) * (ε * Λ₀)) /
              (4 + 2 * (klResidual c μ ν huniq Λ₀ + ε)) := by dsimp [η₀]; ring
          _ < ((4 + 2 * (klResidual c μ ν huniq Λ₀ + ε)) * (ε * Λ₀)) /
              (4 + 2 * (klResidual c μ ν huniq Λ₀ + ε)) :=
            div_lt_div_of_pos_right hlt_num hden_pos
          _ = ε * Λ₀ := mul_div_cancel_left₀ _ hden_pos.ne'
      linarith
    have hprod_lt := (hbound1.trans_lt hmul_lt).trans hbound2
    exact lt_of_mul_lt_mul_left hprod_lt hlamn_pos.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlo.and hhi)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨h1, h2⟩ := hN n hn
  dsimp only [Function.comp_def]
  exact ⟨by linarith, by linarith⟩

/-- Theorem `thm:danskin` (`arxiv.tex:403-405`): for all `\Lambda > 0`, `E_d` is
differentiable at `\Lambda` with derivative `V(\Lambda)`. -/
theorem thm_danskin {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (dualEnergy c μ ν) (klResidual c μ ν huniq lam) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hV_lim : Tendsto (fun lam' ↦ |klResidual c μ ν huniq lam' - klResidual c μ ν huniq lam|)
      (𝓝[≠] lam) (𝓝 0) := by
    have hcont : ContinuousAt (klResidual c μ ν huniq) lam :=
      (lem_continuity_V hadm huniq).continuousAt (isOpen_Ioi.mem_nhds hlam)
    simpa only [Function.comp_def, sub_self, abs_zero] using
      (continuous_abs.continuousAt.tendsto.comp
        (hcont.tendsto.sub_const (klResidual c μ ν huniq lam))).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_Ioi : ∀ᶠ lam' in 𝓝[≠] lam, lam' ∈ Ioi 0 :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlam)
  have hev_ne : ∀ᶠ lam' in 𝓝[≠] lam, lam' ≠ lam := self_mem_nhdsWithin
  have hev_abs : ∀ᶠ lam' in 𝓝[≠] lam,
      |klResidual c μ ν huniq lam' - klResidual c μ ν huniq lam| < ε :=
    hV_lim.eventually (gt_mem_nhds hε)
  filter_upwards [hev_Ioi, hev_ne, hev_abs] with lam' hlam' hne habs
  have h1 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam hlam'
  have h2 := dualEnergy_le_add_sub_mul_klResidual hadm huniq hlam' hlam
  rw [Real.dist_eq, slope_def_field]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_neg : lam' - lam < 0 := sub_neg.2 hlt
    have hlo : klResidual c μ ν huniq lam ≤
        (dualEnergy c μ ν lam' - dualEnergy c μ ν lam) / (lam' - lam) := by
      rw [le_div_iff_of_neg hsub_neg]
      linarith
    have hhi : (dualEnergy c μ ν lam' - dualEnergy c μ ν lam) / (lam' - lam) ≤
        klResidual c μ ν huniq lam' := by
      rw [div_le_iff_of_neg hsub_neg]
      linarith
    rw [abs_of_nonneg (sub_nonneg.2 hlo)]
    linarith [le_abs_self (klResidual c μ ν huniq lam' - klResidual c μ ν huniq lam)]
  · have hsub_pos : 0 < lam' - lam := sub_pos.2 hgt
    have hlo : klResidual c μ ν huniq lam' ≤
        (dualEnergy c μ ν lam' - dualEnergy c μ ν lam) / (lam' - lam) := by
      rw [le_div_iff₀ hsub_pos]
      linarith
    have hhi : (dualEnergy c μ ν lam' - dualEnergy c μ ν lam) / (lam' - lam) ≤
        klResidual c μ ν huniq lam := by
      rw [div_le_iff₀ hsub_pos]
      linarith
    rw [abs_of_nonpos (sub_nonpos.2 hhi), neg_sub]
    linarith [neg_le_abs (klResidual c μ ν huniq lam' - klResidual c μ ν huniq lam)]

/-- Derivative formula `deriv (dualEnergy c \mu \nu) \Lambda = V(\Lambda)` for
`\Lambda > 0`. -/
theorem deriv_dualEnergy_eq_klResidual {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (dualEnergy c μ ν) lam = klResidual c μ ν huniq lam :=
  (thm_danskin hadm huniq hlam).deriv

end Papers.arxiv_2504_16890

end
