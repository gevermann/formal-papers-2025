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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2504_16890.GammaAndContinuity

import all Papers.arxiv_2504_16890.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Long-Time Behavior of the Best-Response ODE and OT Convergence

This module formalizes Subsection 3.3 (`subsec:long_time_behavior`) of
*Computing Optimal Transport Plans via Min-Max Gradient Flows* (`arXiv:2504.16890`): the
`O(\sqrt{t})` regularization growth bound (`thm:Lambda-upper`), global existence, uniqueness,
and asymptotic vanishing `V(\Lambda(t)) \to 0` for `\dot{\Lambda} = V(\Lambda)`
(`prop:Lambda-properties`, repaired without `lem:V-Lip` using antitonicity of `V` and
separation of variables), and the sound conclusions of the final Corollary (time derivative of
`E_d(\Lambda(t))`, convergence `E_d(\Lambda(t)) \to c^*`, precompactness of `b[\Lambda(t)]`,
and Kantorovich optimality of every narrow cluster point in `\Gamma^*(\mu, \nu)`).

## Main declarations

* `Papers.arxiv_2504_16890.otCostENN_lt_top`,
  `Papers.arxiv_2504_16890.dualEnergy_le_otCost`,
  `Papers.arxiv_2504_16890.klResidual_mul_le_dualEnergy`,
  `Papers.arxiv_2504_16890.klResidual_le_otCost_div`: finiteness of `c^*` and upper bounds
  `E_d(\Lambda) \le c^*`, `\Lambda V(\Lambda) \le E_d(\Lambda) \le c^*`.
* `Papers.arxiv_2504_16890.monotoneOn_of_isBestResponseODECurve`,
  `Papers.arxiv_2504_16890.thm_Lambda_upper_explicit`,
  `Papers.arxiv_2504_16890.thm_Lambda_upper`: monotonicity and `O(\sqrt{t})` growth bound
  `\Lambda(t) \le \sqrt{2 (c^* t + c_0)}` (`thm:Lambda-upper`).
* `Papers.arxiv_2504_16890.eqOn_of_isBestResponseODECurve`,
  `Papers.arxiv_2504_16890.exists_isBestResponseODECurve`,
  `Papers.arxiv_2504_16890.tendsto_klResidual_comp_of_isBestResponseODECurve`,
  `Papers.arxiv_2504_16890.prop_Lambda_properties`: repaired global existence, uniqueness on
  `[0, \infty)`, and asymptotic vanishing `V(\Lambda(t)) \to 0` (`prop:Lambda-properties`).
* `Papers.arxiv_2504_16890.dualEnergy_comp_hasDerivWithinAt`,
  `Papers.arxiv_2504_16890.isCompact_closure_bestResponse_image`,
  `Papers.arxiv_2504_16890.isOptimalOTPlan_of_clusterPt_bestResponse`,
  `Papers.arxiv_2504_16890.cor_narrow_cluster_optimal_of_seq`,
  `Papers.arxiv_2504_16890.tendsto_dualEnergy_comp_otCost`: sound clauses of the final
  Corollary (`dE_d/dt = V^2`, `E_d(\Lambda(t)) \to c^*`, and narrow cluster optimality in
  `\Gamma^*(\mu, \nu)`).

## Source correspondence

* Section 3.3 (`arxiv.tex:420-435`): `monotoneOn_of_isBestResponseODECurve`,
  `thm_Lambda_upper_explicit`, `thm_Lambda_upper` (`thm:Lambda-upper`).
* Section 3.3 (`arxiv.tex:468-495`): `eqOn_of_isBestResponseODECurve`,
  `exists_isBestResponseODECurve`, `tendsto_klResidual_comp_of_isBestResponseODECurve`,
  `tendsto_marginalFst_klDiv_comp_of_isBestResponseODECurve`,
  `tendsto_marginalSnd_klDiv_comp_of_isBestResponseODECurve`, `prop_Lambda_properties`
  (`prop:Lambda-properties`).
* Section 3.3 (`arxiv.tex:497-508`): `dualEnergy_comp_hasDerivWithinAt`,
  `isCompact_closure_bestResponse_image`,
  `exists_tendsto_subseq_bestResponse_of_nonneg`,
  `exists_clusterPt_bestResponse`, `isOptimalOTPlan_of_clusterPt_bestResponse`,
  `cor_narrow_cluster_optimal_of_seq`, `tendsto_dualEnergy_comp_otCost`
  (Final Corollary, sound clauses).

## Formalization Notes

* `lem:dV_dLambda` (`arxiv.tex:437-451`) and `lem:V-Lip` (`arxiv.tex:454-467`) fail in general
  (refuted in `GaussianMarginalErrata.lean`); `prop_Lambda_properties` is proved without them
  via antitonicity of `V` (`klResidual_antitoneOn`) for uniqueness and separation of variables
  `T(x) = \int_{\Lambda_0}^x V(u)^{-1}\,du` for global existence.
* The `\mathcal{W}_2` convergence clause `b[\Lambda(t)] \to \rho^*` in the final Corollary
  (`arxiv.tex:497-508`) fails in general without second-moment convergence (refuted in
  `SecondMomentErrata.lean`); the sound narrow cluster optimality and `E_d(\Lambda(t)) \to c^*`
  clauses are proved here.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_16890

/-! ### Private definitional bridges -/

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

/-! ### Section 1: Bounds on `otCost`, `dualEnergy`, and `klResidual` -/

/-- Under Assumption 3.1, the Kantorovich optimal transport cost `c^*` is finite. -/
theorem otCostENN_lt_top {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) :
    otCostENN c μ ν < ⊤ := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hle : otCostENN c μ ν ≤ ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) := by
    rw [otCostENN_def]
    exact TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _
  have heq : ENNReal.ofReal (∫ z, c z ∂(μ.prod ν)) =
      ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) :=
    ofReal_integral_eq_lintegral_ofReal hadm.c_integrable_prod (ae_of_all _ hadm.c_nonneg)
  exact (hle.trans_eq heq.symm).trans_lt ENNReal.ofReal_lt_top

/-- The real-valued Kantorovich optimal transport cost `c^*` is nonnegative. -/
theorem otCost_nonneg {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y))) :
    0 ≤ otCost c μ ν := by
  rw [otCost_def]
  exact ENNReal.toReal_nonneg

/-- Under Assumption 3.1, `E_d(\Lambda) \le c^*` for every `\Lambda`. -/
theorem dualEnergy_le_otCost {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (lam : ℝ) :
    dualEnergy c μ ν lam ≤ otCost c μ ν := by
  rw [dualEnergy_eq_toReal, otCost_def]
  exact ENNReal.toReal_mono (otCostENN_lt_top hadm).ne (dualEnergyENN_le_otCostENN hadm lam)

/-- The best-response dual energy `E_d(\Lambda)` is nonnegative. -/
theorem dualEnergy_nonneg {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (lam : ℝ) :
    0 ≤ dualEnergy c μ ν lam := by
  rw [dualEnergy_eq_toReal]
  exact ENNReal.toReal_nonneg

/-- Under Assumptions 3.1 and 3.3, `\Lambda V(\Lambda) \le E_d(\Lambda)` for `\Lambda > 0`. -/
theorem klResidual_mul_le_dualEnergy {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * klResidual c μ ν huniq lam ≤ dualEnergy c μ ν lam := by
  rw [dualEnergy_eq_integral_cost_add hadm huniq hlam]
  have hc : 0 ≤ ∫ z, c (WithLp.ofLp z) ∂
      (bestResponse c μ ν huniq lam).toProbabilityMeasure.toMeasure :=
    integral_nonneg fun _ ↦ hadm.c_nonneg _
  linarith

/-- Under Assumptions 3.1 and 3.3, `V(\Lambda) \le c^* / \Lambda` for `\Lambda > 0`. -/
theorem klResidual_le_otCost_div {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {lam : ℝ} (hlam : 0 < lam) :
    klResidual c μ ν huniq lam ≤ otCost c μ ν / lam := by
  have hle : lam * klResidual c μ ν huniq lam ≤ otCost c μ ν :=
    (klResidual_mul_le_dualEnergy hadm huniq hlam).trans (dualEnergy_le_otCost hadm lam)
  exact (le_div_iff₀' hlam).2 hle

/-! ### Section 2: Monotonicity and `O(\sqrt{t})` growth bound (`thm:Lambda-upper`) -/

/-- Any curve `\Lambda` solving `\dot{\Lambda} = V(\Lambda)` on `[0, \infty)` is monotone
nondecreasing on `[0, \infty)`. -/
theorem monotoneOn_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    {huniq : AssumpUniqueMinimizer c μ ν} {Λ₀ : ℝ} {Λ : ℝ → ℝ}
    (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    MonotoneOn Λ (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t ↦ klResidual c μ ν huniq (Λ t)) (convex_Ici 0) hΛ.continuousOn ?_ ?_
  · intro t ht
    exact (hΛ.hasDerivWithinAt t (interior_subset ht)).mono interior_subset
  · intro t _
    exact klResidual_nonneg c μ ν huniq (Λ t)

/-- Explicit quadratic growth bound `\Lambda(t)^2 \le 2 c^* t + \Lambda_0^2` for all
`t \ge 0`. -/
theorem sq_le_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Λ t ^ 2 ≤ 2 * otCost c μ ν * t + Λ₀ ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ Λ s ^ 2 - 2 * otCost c μ ν * s
  have hf_cont : ContinuousOn f (Ici 0) :=
    (hΛ.continuousOn.pow 2).sub (continuousOn_const.mul continuousOn_id)
  have hf_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (2 * Λ s ^ 1 * klResidual c μ ν huniq (Λ s) - 2 * otCost c μ ν * 1)
        (interior (Ici 0)) s := fun s hs ↦ by
    have hΛs := hΛ.hasDerivWithinAt s (interior_subset hs)
    have hmul : HasDerivWithinAt (fun u ↦ 2 * otCost c μ ν * u) (2 * otCost c μ ν * 1)
        (Ici 0) s :=
      (hasDerivWithinAt_id s (Ici 0)).const_mul (2 * otCost c μ ν)
    exact ((hΛs.pow 2).sub hmul).mono interior_subset
  have hf_nonpos : ∀ s ∈ interior (Ici (0 : ℝ)),
      2 * Λ s ^ 1 * klResidual c μ ν huniq (Λ s) - 2 * otCost c μ ν * 1 ≤ 0 := fun s hs ↦ by
    have hpos : 0 < Λ s := hΛ.pos_on s (interior_subset hs)
    have hle : Λ s * klResidual c μ ν huniq (Λ s) ≤ otCost c μ ν :=
      (klResidual_mul_le_dualEnergy hadm huniq hpos).trans (dualEnergy_le_otCost hadm (Λ s))
    nlinarith
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hf_cont hf_deriv hf_nonpos
  have hf_le : f t ≤ f 0 := hanti self_mem_Ici ht ht
  dsimp [f] at hf_le
  rw [hΛ.init_eq] at hf_le
  linarith

/-- Explicit regularization growth bound (`thm:Lambda-upper`, `arxiv.tex:421-427`):
`\Lambda(t) \le \sqrt{2 (c^* t + \Lambda_0^2 / 2)}` for all `t \ge 0`. -/
theorem thm_Lambda_upper_explicit {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    Λ t ≤ Real.sqrt (2 * (otCost c μ ν * t + Λ₀ ^ 2 / 2)) := by
  have hsq := sq_le_of_isBestResponseODECurve hadm huniq hΛ ht
  have hpos : 0 ≤ Λ t := (hΛ.pos_on t ht).le
  calc Λ t = Real.sqrt (Λ t ^ 2) := (Real.sqrt_sq hpos).symm
    _ ≤ Real.sqrt (2 * (otCost c μ ν * t + Λ₀ ^ 2 / 2)) := by
        refine Real.sqrt_le_sqrt ?_
        linarith

/-- Theorem `thm:Lambda-upper` (`arxiv.tex:421-427`): under the best-response ODE
`\dot{\Lambda} = V(\Lambda)`, there exists `c_0 > 0` (explicitly `\Lambda_0^2 / 2`) such that
`\Lambda(t) \le \sqrt{2 (c^* t + c_0)}` for all `t \ge 0`. -/
theorem thm_Lambda_upper {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    ∃ c₀ > 0, ∀ t ≥ (0 : ℝ), Λ t ≤ Real.sqrt (2 * (otCost c μ ν * t + c₀)) := by
  have hΛ₀ : 0 < Λ₀ := hΛ.init_eq ▸ hΛ.pos_on 0 self_mem_Ici
  exact ⟨Λ₀ ^ 2 / 2, by positivity, fun t ht ↦
    thm_Lambda_upper_explicit hadm huniq hΛ (mem_Ici.2 ht)⟩

/-! ### Section 3: Uniqueness, global existence, and `V(\Lambda(t)) \to 0`
(`prop:Lambda-properties`) -/

/-- Uniqueness on `[0, \infty)` for `\dot{\Lambda} = V(\Lambda)` via antitonicity of `V`
(no Lipschitz assumption on `V` required). -/
theorem eqOn_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ₁ Λ₂ : ℝ → ℝ}
    (h₁ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ₁)
    (h₂ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ₂) :
    EqOn Λ₁ Λ₂ (Ici 0) := by
  let g : ℝ → ℝ := fun t ↦ (Λ₁ t - Λ₂ t) ^ 2
  have hg_cont : ContinuousOn g (Ici 0) := (h₁.continuousOn.sub h₂.continuousOn).pow 2
  have hg_deriv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt g
        (2 * (Λ₁ t - Λ₂ t) ^ 1 *
          (klResidual c μ ν huniq (Λ₁ t) - klResidual c μ ν huniq (Λ₂ t)))
        (interior (Ici 0)) t := fun t ht ↦ by
    have hd1 := h₁.hasDerivWithinAt t (interior_subset ht)
    have hd2 := h₂.hasDerivWithinAt t (interior_subset ht)
    exact ((hd1.sub hd2).pow 2).mono interior_subset
  have hg_nonpos : ∀ t ∈ interior (Ici (0 : ℝ)),
      2 * (Λ₁ t - Λ₂ t) ^ 1 *
        (klResidual c μ ν huniq (Λ₁ t) - klResidual c μ ν huniq (Λ₂ t)) ≤ 0 := fun t ht ↦ by
    have ht0 : t ∈ Ici (0 : ℝ) := interior_subset ht
    have hpos1 : (Λ₁ t) ∈ Ioi (0 : ℝ) := h₁.pos_on t ht0
    have hpos2 : (Λ₂ t) ∈ Ioi (0 : ℝ) := h₂.pos_on t ht0
    have hanti := klResidual_antitoneOn hadm huniq
    rcases le_total (Λ₁ t) (Λ₂ t) with hle | hle
    · have hV : klResidual c μ ν huniq (Λ₂ t) ≤ klResidual c μ ν huniq (Λ₁ t) :=
        hanti hpos1 hpos2 hle
      nlinarith
    · have hV : klResidual c μ ν huniq (Λ₁ t) ≤ klResidual c μ ν huniq (Λ₂ t) :=
        hanti hpos2 hpos1 hle
      nlinarith
  have hanti_g : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont hg_deriv hg_nonpos
  intro t ht
  have hle0 : g t ≤ g 0 := hanti_g self_mem_Ici ht ht
  have hg0 : g 0 = 0 := by simp [g, h₁.init_eq, h₂.init_eq]
  have hsq0 : (Λ₁ t - Λ₂ t) ^ 2 ≤ 0 := hg0 ▸ hle0
  have hsq_eq : (Λ₁ t - Λ₂ t) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_eq)

private lemma continuousWithinAt_of_tendsto_nhdsLT_of_tendsto_nhdsGE {f : ℝ → ℝ} {a y : ℝ}
    (hfa : f a = y) (hlt : Tendsto f (𝓝[<] a) (𝓝 y)) (hge : Tendsto f (𝓝[≥] a) (𝓝 y)) :
    ContinuousAt f a := by
  have hIic : ContinuousWithinAt f (Iic a) a := by
    rw [ContinuousWithinAt, hfa, ← Iio_union_right, nhdsWithin_union]
    exact hlt.sup
      (by simpa only [hfa] using (continuousWithinAt_singleton (f := f) (x := a)).tendsto)
  have hIci : ContinuousWithinAt f (Ici a) a := by
    change Tendsto f (𝓝[Ici a] a) (𝓝 (f a))
    rwa [hfa]
  have huniv : ContinuousWithinAt f (Iic a ∪ Ici a) a := hIic.union hIci
  rwa [Iic_union_Ici, continuousWithinAt_univ] at huniv

private lemma continuousAt_invFunOn_of_strictMonoOn {T : ℝ → ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hT_cont : ContinuousOn T S) (hT_mono : StrictMonoOn T S)
    {t : ℝ} (ht : t ∈ T '' S) :
    ContinuousAt (Function.invFunOn T S) t ∧ ∀ᶠ s in 𝓝 t, T (Function.invFunOn T S s) = s := by
  classical
  let g := Function.invFunOn T S
  obtain ⟨x, hxS, rfl⟩ := ht
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS_open x hxS
  have hsub_sub : ∀ ε > 0, ∃ η > 0, Ioo (x - η) (x + η) ⊆ S ∧ η ≤ ε := fun ε hε ↦
    ⟨min (δ / 2) ε, lt_min (half_pos hδ) hε, fun z hz ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (δ / 2) ε
      constructor <;> linarith [hz.1, hz.2]), min_le_right _ _⟩
  have hnbhd : T '' S ∈ 𝓝 (T x) := by
    let x₁ := x - δ / 2
    let x₂ := x + δ / 2
    have hx₁S : x₁ ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> dsimp [x₁] <;> linarith)
    have hx₂S : x₂ ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> dsimp [x₂] <;> linarith)
    have hIcc : Icc x₁ x₂ ⊆ S := fun z hz ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> dsimp [x₁, x₂] at hz <;> linarith [hz.1, hz.2])
    have himg : Ioo (T x₁) (T x₂) ⊆ T '' Ioo x₁ x₂ :=
      intermediate_value_Ioo (by dsimp [x₁, x₂]; linarith) (hT_cont.mono hIcc)
    have hsub_img : Ioo (T x₁) (T x₂) ⊆ T '' S :=
      himg.trans (image_mono (Ioo_subset_Icc_self.trans hIcc))
    have hTx_mem : T x ∈ Ioo (T x₁) (T x₂) :=
      ⟨hT_mono hx₁S hxS (by dsimp [x₁]; linarith), hT_mono hxS hx₂S (by dsimp [x₂]; linarith)⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds hTx_mem) hsub_img
  have hfg : ∀ᶠ s in 𝓝 (T x), T (g s) = s := by
    filter_upwards [hnbhd] with s hs
    exact Function.invFunOn_eq hs
  have hcont : ContinuousAt g (T x) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, hIoo_sub, hηε⟩ := hsub_sub ε hε
    let x₁ := x - η / 2
    let x₂ := x + η / 2
    have hx₁S : x₁ ∈ S := hIoo_sub ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
    have hx₂S : x₂ ∈ S := hIoo_sub ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
    have hIcc : Icc x₁ x₂ ⊆ S := fun z hz ↦
      hIoo_sub ⟨by dsimp [x₁] at hz; linarith [hz.1], by dsimp [x₂] at hz; linarith [hz.2]⟩
    have hTx₁ : T x₁ < T x := hT_mono hx₁S hxS (by dsimp [x₁]; linarith)
    have hTx₂ : T x < T x₂ := hT_mono hxS hx₂S (by dsimp [x₂]; linarith)
    have himg : Ioo (T x₁) (T x₂) ⊆ T '' Ioo x₁ x₂ :=
      intermediate_value_Ioo (by dsimp [x₁, x₂]; linarith) (hT_cont.mono hIcc)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_Ioo (T x) ⟨hTx₁, hTx₂⟩
    refine ⟨r, hr, fun {s} hs ↦ ?_⟩
    have hs_img : s ∈ T '' Ioo x₁ x₂ := himg (hr_sub hs)
    have hsS : s ∈ T '' S := image_mono (Ioo_subset_Icc_self.trans hIcc) hs_img
    have hgs_mem : g s ∈ S := Function.invFunOn_mem hsS
    have hgs_eq : T (g s) = s := Function.invFunOn_eq hsS
    have hgx_eq : g (T x) = x := by
      have hmem : g (T x) ∈ S := Function.invFunOn_mem ⟨x, hxS, rfl⟩
      have heq : T (g (T x)) = T x := Function.invFunOn_eq ⟨x, hxS, rfl⟩
      exact hT_mono.injOn hmem hxS heq
    have hs_mem : s ∈ Ioo (T x₁) (T x₂) := hr_sub hs
    have hx₁_lt : x₁ < g s := by
      by_contra hnot
      push Not at hnot
      have hle : T (g s) ≤ T x₁ := (hT_mono.le_iff_le hgs_mem hx₁S).2 hnot
      linarith [hs_mem.1, hgs_eq]
    have h_lt_x₂ : g s < x₂ := by
      by_contra hnot
      push Not at hnot
      have hle : T x₂ ≤ T (g s) := (hT_mono.le_iff_le hx₂S hgs_mem).2 hnot
      linarith [hs_mem.2, hgs_eq]
    rw [Real.dist_eq, hgx_eq, abs_lt]
    constructor <;> dsimp [x₁, x₂] at hx₁_lt h_lt_x₂ <;> linarith
  exact ⟨hcont, hfg⟩

private lemma exists_isBestResponseODECurve_of_pos {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hV₀ : 0 < klResidual c μ ν huniq Λ₀) :
    ∃ Λ : ℝ → ℝ, IsBestResponseODECurve c μ ν huniq Λ₀ Λ := by
  classical
  let V : ℝ → ℝ := klResidual c μ ν huniq
  have hV_cont : ContinuousOn V (Ioi 0) := lem_continuity_V hadm huniq
  have hV_anti : AntitoneOn V (Ioi 0) := klResidual_antitoneOn hadm huniq
  have hV_nn : ∀ x, 0 ≤ V x := klResidual_nonneg c μ ν huniq
  let S : Set ℝ := {x ∈ Ioi (Λ₀ / 2) | 0 < V x}
  have hS_sub_pos : S ⊆ Ioi 0 := fun x hx ↦ lt_trans (half_pos hΛ₀) hx.1
  have hΛ₀_mem : Λ₀ ∈ S := ⟨half_lt_self hΛ₀, hV₀⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx_pos : x ∈ Ioi 0 := hS_sub_pos hx
    have hcontAt : ContinuousAt V x := hV_cont.continuousAt (isOpen_Ioi.mem_nhds hx_pos)
    exact inter_mem (isOpen_Ioi.mem_nhds hx.1)
      (hcontAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hS_ord : S.OrdConnected := ⟨fun x hx y hy z hz ↦ by
    refine ⟨lt_of_lt_of_le hx.1 hz.1, ?_⟩
    have hz_pos : z ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (hS_sub_pos hx) hz.1
    exact lt_of_lt_of_le hy.2 (hV_anti hz_pos (hS_sub_pos hy) hz.2)⟩
  let T : ℝ → ℝ := fun x ↦ ∫ u in Λ₀..x, (V u)⁻¹
  have hT_zero : T Λ₀ = 0 := intervalIntegral.integral_same
  have hVinv_cont : ContinuousOn (fun u ↦ (V u)⁻¹) S :=
    (hV_cont.mono hS_sub_pos).inv₀ fun u hu ↦ (hu.2).ne'
  have hT_deriv : ∀ x ∈ S, HasDerivAt T ((V x)⁻¹) x := fun x hx ↦ by
    have huIcc : uIcc Λ₀ x ⊆ S := hS_ord.uIcc_subset hΛ₀_mem hx
    have hint : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume Λ₀ x :=
      (hVinv_cont.mono huIcc).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ (V u)⁻¹) (𝓝 x) volume :=
      hVinv_cont.stronglyMeasurableAtFilter hS_open x hx
    have hcat : ContinuousAt (fun u ↦ (V u)⁻¹) x :=
      hVinv_cont.continuousAt (hS_open.mem_nhds hx)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  have hT_cont : ContinuousOn T S := fun x hx ↦ (hT_deriv x hx).continuousAt.continuousWithinAt
  have hT_mono : StrictMonoOn T S := fun x hx y hy hxy ↦ by
    have hIcc : Icc x y ⊆ S := hS_ord.out hx hy
    have hint_lx : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume Λ₀ x :=
      (hVinv_cont.mono (hS_ord.uIcc_subset hΛ₀_mem hx)).intervalIntegrable
    have hint_xy : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume x y :=
      (hVinv_cont.mono (uIcc_of_le hxy.le ▸ hIcc)).intervalIntegrable
    have hsub : T y - T x = ∫ u in x..y, (V u)⁻¹ := by
      dsimp [T]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_lx hint_xy]
      ring
    have hpos : 0 < ∫ u in x..y, (V u)⁻¹ := by
      refine intervalIntegral.integral_pos hxy (hVinv_cont.mono hIcc)
        (fun u hu ↦ inv_nonneg.2 (hV_nn u)) ?_
      exact ⟨x, left_mem_Icc.2 hxy.le, inv_pos.2 hx.2⟩
    linarith
  let Λ_inv := Function.invFunOn T S
  have hΛ_inv_deriv : ∀ {t : ℝ}, t ∈ T '' S →
      HasDerivAt Λ_inv (V (Λ_inv t)) t ∧ Λ_inv t ∈ S ∧ T (Λ_inv t) = t := by
    intro t ht
    obtain ⟨hc, hfg⟩ := continuousAt_invFunOn_of_strictMonoOn hS_open hT_cont hT_mono ht
    have hmem : Λ_inv t ∈ S := Function.invFunOn_mem ht
    have heq : T (Λ_inv t) = t := Function.invFunOn_eq ht
    have hd := HasDerivAt.of_local_left_inverse hc (hT_deriv (Λ_inv t) hmem)
      (inv_pos.2 hmem.2).ne' hfg
    rw [inv_inv] at hd
    exact ⟨hd, hmem, heq⟩
  have h_of_surj : (∀ t ∈ Ici (0 : ℝ), ∃ y ∈ S, Λ₀ ≤ y ∧ t < T y) →
      ∃ Λ : ℝ → ℝ, IsBestResponseODECurve c μ ν huniq Λ₀ Λ := fun hsurj ↦ by
    refine ⟨Λ_inv, ?_, ?_, ?_, ?_⟩
    · refine fun t ht ↦ ?_
      obtain ⟨y, hyS, hΛ₀y, hty⟩ := hsurj t ht
      have hIcc : Icc Λ₀ y ⊆ S := hS_ord.out hΛ₀_mem hyS
      have ht_img : t ∈ T '' S := image_mono hIcc
        (intermediate_value_Icc hΛ₀y (hT_cont.mono hIcc) ⟨hT_zero.le.trans (mem_Ici.1 ht), hty.le⟩)
      exact (hΛ_inv_deriv ht_img).1.continuousAt.continuousWithinAt
    · exact hT_mono.injOn (Function.invFunOn_mem ⟨Λ₀, hΛ₀_mem, hT_zero⟩) hΛ₀_mem
        ((Function.invFunOn_eq ⟨Λ₀, hΛ₀_mem, hT_zero⟩).trans hT_zero.symm)
    · intro t ht
      obtain ⟨y, hyS, hΛ₀y, hty⟩ := hsurj t ht
      have hIcc : Icc Λ₀ y ⊆ S := hS_ord.out hΛ₀_mem hyS
      have ht_img : t ∈ T '' S := image_mono hIcc
        (intermediate_value_Icc hΛ₀y (hT_cont.mono hIcc) ⟨hT_zero.le.trans (mem_Ici.1 ht), hty.le⟩)
      exact hS_sub_pos (hΛ_inv_deriv ht_img).2.1
    · intro t ht
      obtain ⟨y, hyS, hΛ₀y, hty⟩ := hsurj t ht
      have hIcc : Icc Λ₀ y ⊆ S := hS_ord.out hΛ₀_mem hyS
      have ht_img : t ∈ T '' S := image_mono hIcc
        (intermediate_value_Icc hΛ₀y (hT_cont.mono hIcc) ⟨hT_zero.le.trans (mem_Ici.1 ht), hty.le⟩)
      exact (hΛ_inv_deriv ht_img).1.hasDerivWithinAt
  let Z : Set ℝ := {x ∈ Ici Λ₀ | V x = 0}
  by_cases hZ : Z.Nonempty
  · have hZ_closed : IsClosed Z :=
      (hV_cont.mono (Ici_subset_Ioi.2 hΛ₀)).preimage_isClosed_of_isClosed isClosed_Ici
        isClosed_singleton
    let Λ_sup : ℝ := sInf Z
    have hΛ_sup_mem : Λ_sup ∈ Z := hZ_closed.csInf_mem hZ ⟨Λ₀, fun _ hx ↦ hx.1⟩
    have hΛ₀_lt_sup : Λ₀ < Λ_sup := by
      rcases eq_or_lt_of_le hΛ_sup_mem.1 with h_eq | h_lt
      · exfalso
        have : V Λ₀ = 0 := h_eq ▸ hΛ_sup_mem.2
        linarith
      · exact h_lt
    have hIco_sub : Ico Λ₀ Λ_sup ⊆ S := fun x hx ↦ by
      refine ⟨lt_of_lt_of_le (half_lt_self hΛ₀) hx.1, ?_⟩
      by_contra hnot
      push Not at hnot
      have hxV : V x = 0 := le_antisymm hnot (hV_nn x)
      have hxZ : x ∈ Z := ⟨hx.1, hxV⟩
      exact (csInf_le (s := Z) ⟨Λ₀, fun _ hy ↦ hy.1⟩ hxZ).not_gt hx.2
    by_cases hBdd : BddAbove (T '' Ico Λ₀ Λ_sup)
    · let T_sup : ℝ := sSup (T '' Ico Λ₀ Λ_sup)
      have hT_sup_pos : 0 < T_sup := by
        let x₁ := (Λ₀ + Λ_sup) / 2
        have hx₁ : x₁ ∈ Ico Λ₀ Λ_sup := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
        have hlt : T Λ₀ < T x₁ := hT_mono hΛ₀_mem (hIco_sub hx₁) (by dsimp [x₁]; linarith)
        have hle : T x₁ ≤ T_sup := le_csSup hBdd ⟨x₁, hx₁, rfl⟩
        linarith [hT_zero]
      have h_mem_S_of_lt : ∀ {t : ℝ}, 0 ≤ t → t < T_sup →
          t ∈ T '' S ∧ Λ_inv t ∈ Ico Λ₀ Λ_sup := fun {t} ht0 ht_lt ↦ by
        have h_nonempty : (T '' Ico Λ₀ Λ_sup).Nonempty :=
          ⟨T Λ₀, Λ₀, ⟨le_rfl, hΛ₀_lt_sup⟩, rfl⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := exists_lt_of_lt_csSup h_nonempty ht_lt
        have hIcc : Icc Λ₀ y ⊆ Ico Λ₀ Λ_sup := fun z hz ↦ ⟨hz.1, hz.2.trans_lt hy.2⟩
        have ht_img_Icc : t ∈ T '' Icc Λ₀ y :=
          intermediate_value_Icc hy.1 (hT_cont.mono (hIcc.trans hIco_sub))
            ⟨hT_zero.le.trans ht0, hty.le⟩
        obtain ⟨z, hz, hTz⟩ := ht_img_Icc
        have hzS : z ∈ S := hIco_sub (hIcc hz)
        have hz_eq : Λ_inv t = z := by
          have := Function.invFunOn_eq ⟨z, hzS, hTz⟩
          exact hT_mono.injOn (Function.invFunOn_mem ⟨z, hzS, hTz⟩) hzS (this.trans hTz.symm)
        exact ⟨⟨z, hzS, hTz⟩, hz_eq ▸ hIcc hz⟩
      let Λ : ℝ → ℝ := fun t ↦ if t < T_sup then Λ_inv t else Λ_sup
      have hΛ_lim_left : Tendsto Λ (𝓝[<] T_sup) (𝓝 Λ_sup) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let x₀ := max Λ₀ (Λ_sup - ε / 2)
        have hx₀_ge : Λ₀ ≤ x₀ := le_max_left _ _
        have hx₀_lt : x₀ < Λ_sup := max_lt hΛ₀_lt_sup (by linarith)
        have hx₀_mem : x₀ ∈ Ico Λ₀ Λ_sup := ⟨hx₀_ge, hx₀_lt⟩
        let x₁ := (x₀ + Λ_sup) / 2
        have hx₁_mem : x₁ ∈ Ico Λ₀ Λ_sup := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
        have hTx₀_lt : T x₀ < T_sup :=
          (hT_mono (hIco_sub hx₀_mem) (hIco_sub hx₁_mem) (by dsimp [x₁]; linarith)).trans_le
            (le_csSup hBdd ⟨x₁, hx₁_mem, rfl⟩)
        have hev : ∀ᶠ s in 𝓝[<] T_sup, s ∈ Ioo (max 0 (T x₀)) T_sup := by
          have hlo : max 0 (T x₀) < T_sup := max_lt hT_sup_pos hTx₀_lt
          exact inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlo)) self_mem_nhdsWithin
        filter_upwards [hev] with s hs
        have hs0 : 0 ≤ s := (le_max_left 0 (T x₀)).trans hs.1.le
        obtain ⟨hsS, hΛs_mem⟩ := h_mem_S_of_lt hs0 hs.2
        have hT_eq : T (Λ_inv s) = s := Function.invFunOn_eq hsS
        have hx₀_lt_s : x₀ < Λ_inv s := by
          by_contra hnot
          push Not at hnot
          have hle := (hT_mono.le_iff_le (hIco_sub hΛs_mem) (hIco_sub hx₀_mem)).2 hnot
          rw [hT_eq] at hle
          linarith [hs.1, le_max_right 0 (T x₀)]
        have hΛ_eq : Λ s = Λ_inv s := by simp [Λ, hs.2]
        rw [hΛ_eq, Real.dist_eq, abs_lt]
        have h_up : Λ_inv s - Λ_sup < 0 := sub_neg.2 hΛs_mem.2
        have h_lo : -ε < Λ_inv s - Λ_sup := by
          have := le_max_right Λ₀ (Λ_sup - ε / 2)
          dsimp [x₀] at hx₀_lt_s
          linarith
        exact ⟨h_lo, h_up.trans hε⟩
      have hΛ_T_sup_deriv : HasDerivAt Λ 0 T_sup := by
        rw [hasDerivAt_iff_tendsto_slope_left_right]
        refine ⟨?_, ?_⟩
        · have hev : ∀ᶠ s in 𝓝[<] T_sup, s ∈ Ioo 0 T_sup :=
            inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT_sup_pos)) self_mem_nhdsWithin
          have hle_V : ∀ᶠ s in 𝓝[<] T_sup, slope Λ T_sup s ≤ V (Λ s) := by
            filter_upwards [hev] with s hs
            obtain ⟨hsS, hΛs_mem⟩ := h_mem_S_of_lt hs.1.le hs.2
            have hT_eq : T (Λ_inv s) = s := Function.invFunOn_eq hsS
            have hΛ_eq : Λ s = Λ_inv s := by simp [Λ, hs.2]
            have hΛT_eq : Λ T_sup = Λ_sup := by simp [Λ]
            have h_bound : Λ_sup - Λ_inv s ≤ V (Λ_inv s) * (T_sup - s) := by
              by_contra hgt
              push Not at hgt
              let gap := (Λ_sup - Λ_inv s) - V (Λ_inv s) * (T_sup - s)
              have hgap : 0 < gap := sub_pos.2 hgt
              let y := Λ_sup - min ((Λ_sup - Λ_inv s) / 2) (gap / 2)
              have hy_gt : Λ_inv s < y := by
                have := min_le_left ((Λ_sup - Λ_inv s) / 2) (gap / 2)
                dsimp [y]; linarith [hΛs_mem.2]
              have hy_lt : y < Λ_sup := by
                have h1 : 0 < min ((Λ_sup - Λ_inv s) / 2) (gap / 2) :=
                  lt_min (half_pos (sub_pos.2 hΛs_mem.2)) (half_pos hgap)
                dsimp [y]; linarith
              have hy_mem : y ∈ Ico Λ₀ Λ_sup := ⟨hΛs_mem.1.trans hy_gt.le, hy_lt⟩
              have hIcc : Icc (Λ_inv s) y ⊆ S := hS_ord.out (hIco_sub hΛs_mem) (hIco_sub hy_mem)
              have hint1 : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume Λ₀ (Λ_inv s) :=
                (hVinv_cont.mono (hS_ord.uIcc_subset hΛ₀_mem (hIco_sub hΛs_mem))).intervalIntegrable
              have hint2 : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume (Λ_inv s) y :=
                (hVinv_cont.mono (uIcc_of_le hy_gt.le ▸ hIcc)).intervalIntegrable
              have hTy_sub : T y - s = ∫ u in (Λ_inv s)..y, (V u)⁻¹ := by
                have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
                change T (Λ_inv s) + ∫ u in (Λ_inv s)..y, (V u)⁻¹ = T y at hadd
                linarith [hT_eq]
              have hV_le : ∀ u ∈ Icc (Λ_inv s) y, (V (Λ_inv s))⁻¹ ≤ (V u)⁻¹ := fun u hu ↦ by
                have huS : u ∈ S := hIcc hu
                have hVu_le : V u ≤ V (Λ_inv s) :=
                  hV_anti (hS_sub_pos (hIco_sub hΛs_mem)) (hS_sub_pos huS) hu.1
                exact inv_anti₀ huS.2 hVu_le
              have hint_lo : (V (Λ_inv s))⁻¹ * (y - Λ_inv s) ≤ ∫ u in (Λ_inv s)..y, (V u)⁻¹ := by
                calc (V (Λ_inv s))⁻¹ * (y - Λ_inv s)
                    = ∫ _ in (Λ_inv s)..y, (V (Λ_inv s))⁻¹ := by simp [mul_comm]
                  _ ≤ ∫ u in (Λ_inv s)..y, (V u)⁻¹ :=
                      intervalIntegral.integral_mono_on hy_gt.le
                        intervalIntegrable_const hint2 hV_le
              have hTy_le : T y ≤ T_sup := le_csSup hBdd ⟨y, hy_mem, rfl⟩
              have hmul_le : y - Λ_inv s ≤ V (Λ_inv s) * (T_sup - s) := by
                have h0 : (V (Λ_inv s))⁻¹ * (y - Λ_inv s) ≤ T_sup - s := by linarith
                have hVpos := (hIco_sub hΛs_mem).2
                calc y - Λ_inv s = V (Λ_inv s) * ((V (Λ_inv s))⁻¹ * (y - Λ_inv s)) := by
                      rw [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
                  _ ≤ V (Λ_inv s) * (T_sup - s) := mul_le_mul_of_nonneg_left h0 hVpos.le
              have hmin_le : min ((Λ_sup - Λ_inv s) / 2) (gap / 2) ≤ gap / 2 := min_le_right _ _
              dsimp [y, gap] at hmul_le hmin_le
              linarith
            rw [slope_def_field, hΛ_eq, hΛT_eq]
            have hTs_pos : 0 < T_sup - s := sub_pos.2 hs.2
            rw [show (Λ_inv s - Λ_sup) / (s - T_sup) = (Λ_sup - Λ_inv s) / (T_sup - s) by
              rw [show Λ_inv s - Λ_sup = -(Λ_sup - Λ_inv s) by ring,
                show s - T_sup = -(T_sup - s) by ring, neg_div_neg_eq]]
            exact (div_le_iff₀ hTs_pos).2 h_bound
          have h0_le : ∀ᶠ s in 𝓝[<] T_sup, 0 ≤ slope Λ T_sup s := by
            filter_upwards [hev] with s hs
            obtain ⟨_, hΛs_mem⟩ := h_mem_S_of_lt hs.1.le hs.2
            have hΛ_eq : Λ s = Λ_inv s := by simp [Λ, hs.2]
            have hΛT_eq : Λ T_sup = Λ_sup := by simp [Λ]
            rw [slope_def_field, hΛ_eq, hΛT_eq]
            exact div_nonneg_of_nonpos (sub_nonpos.2 hΛs_mem.2.le) (sub_nonpos.2 hs.2.le)
          have hV_lim : Tendsto (fun s ↦ V (Λ s)) (𝓝[<] T_sup) (𝓝 0) := by
            have hV_cat : ContinuousAt V Λ_sup :=
              hV_cont.continuousAt (isOpen_Ioi.mem_nhds (hΛ₀.trans_le hΛ_sup_mem.1))
            simpa only [Function.comp_def, hΛ_sup_mem.2] using hV_cat.tendsto.comp hΛ_lim_left
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_lim h0_le hle_V
        · have hev : ∀ᶠ s in 𝓝[>] T_sup, slope Λ T_sup s = 0 := by
            filter_upwards [self_mem_nhdsWithin] with s (hs : T_sup < s)
            have hΛs : Λ s = Λ_sup := by simp [Λ, hs.not_gt]
            have hΛT : Λ T_sup = Λ_sup := by simp [Λ]
            rw [slope_def_field, hΛs, hΛT, sub_self, zero_div]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      refine ⟨Λ, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases lt_trichotomy t T_sup with hlt | rfl | hgt
        · obtain ⟨hsS, _⟩ := h_mem_S_of_lt (mem_Ici.1 ht) hlt
          have hfeq : Λ_inv =ᶠ[𝓝 t] Λ :=
            eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s (hs : s < T_sup) ↦ by
              simp [Λ, hs]
          exact ((hΛ_inv_deriv hsS).1.continuousAt.congr hfeq).continuousWithinAt
        · refine (continuousWithinAt_of_tendsto_nhdsLT_of_tendsto_nhdsGE (by simp [Λ]) hΛ_lim_left
            ?_).continuousWithinAt
          have hev : ∀ᶠ s in 𝓝[≥] T_sup, Λ s = Λ_sup :=
            eventually_of_mem self_mem_nhdsWithin fun s (hs : T_sup ≤ s) ↦ by
              simp [Λ, hs.not_gt]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hfeq : (fun _ : ℝ ↦ Λ_sup) =ᶠ[𝓝 t] Λ :=
            eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s (hs : T_sup < s) ↦ by
              simp [Λ, hs.not_gt]
          exact (continuousAt_const.congr hfeq).continuousWithinAt
      · rw [show Λ 0 = Λ_inv 0 from by simp [Λ, hT_sup_pos]]
        exact hT_mono.injOn (Function.invFunOn_mem ⟨Λ₀, hΛ₀_mem, hT_zero⟩) hΛ₀_mem
          ((Function.invFunOn_eq ⟨Λ₀, hΛ₀_mem, hT_zero⟩).trans hT_zero.symm)
      · intro t ht
        by_cases hlt : t < T_sup
        · rw [show Λ t = Λ_inv t from by simp [Λ, hlt]]
          exact hΛ₀.trans_le (h_mem_S_of_lt (mem_Ici.1 ht) hlt).2.1
        · rw [show Λ t = Λ_sup from by simp [Λ, hlt]]
          exact hΛ₀.trans_le hΛ_sup_mem.1
      · intro t ht
        rcases lt_trichotomy t T_sup with hlt | rfl | hgt
        · obtain ⟨hsS, _⟩ := h_mem_S_of_lt (mem_Ici.1 ht) hlt
          have hfeq : Λ =ᶠ[𝓝 t] Λ_inv :=
            eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s (hs : s < T_sup) ↦ by
              simp [Λ, hs]
          have hd : HasDerivAt Λ (V (Λ_inv t)) t := (hΛ_inv_deriv hsS).1.congr_of_eventuallyEq hfeq
          simpa [Λ, hlt] using hd.hasDerivWithinAt
        · have hΛT : Λ T_sup = Λ_sup := by simp [Λ]
          have hVT : klResidual c μ ν huniq (Λ T_sup) = 0 := hΛT ▸ hΛ_sup_mem.2
          rw [hVT]
          exact hΛ_T_sup_deriv.hasDerivWithinAt
        · have hΛt : Λ t = Λ_sup := by simp [Λ, hgt.not_gt]
          have hVt : klResidual c μ ν huniq (Λ t) = 0 := hΛt ▸ hΛ_sup_mem.2
          have hfeq : Λ =ᶠ[𝓝 t] fun _ ↦ Λ_sup :=
            eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s (hs : T_sup < s) ↦ by
              simp [Λ, hs.not_gt]
          have hd : HasDerivAt Λ 0 t := (hasDerivAt_const t Λ_sup).congr_of_eventuallyEq hfeq
          rw [hVt]
          exact hd.hasDerivWithinAt
    · exact h_of_surj fun t _ ↦ by
        rw [not_bddAbove_iff] at hBdd
        obtain ⟨_, ⟨y, hy, rfl⟩, hty⟩ := hBdd t
        exact ⟨y, hIco_sub hy, hy.1, hty⟩
  · exact h_of_surj fun t _ ↦ by
      have hIci_sub : Ici Λ₀ ⊆ S := fun x hx ↦ by
        refine ⟨lt_of_lt_of_le (half_lt_self hΛ₀) hx, ?_⟩
        by_contra hnot
        push Not at hnot
        exact hZ ⟨x, hx, le_antisymm hnot (hV_nn x)⟩
      let y := Λ₀ + (max t 0 + 1) * V Λ₀
      have hy_ge : Λ₀ ≤ y :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) (hV_nn Λ₀))
      have hyS : y ∈ S := hIci_sub hy_ge
      have hIcc : Icc Λ₀ y ⊆ S := fun z hz ↦ hIci_sub hz.1
      have hV_le : ∀ u ∈ Icc Λ₀ y, (V Λ₀)⁻¹ ≤ (V u)⁻¹ := fun u hu ↦ by
        have huS : u ∈ S := hIcc hu
        exact inv_anti₀ huS.2 (hV_anti (hS_sub_pos hΛ₀_mem) (hS_sub_pos huS) hu.1)
      have hint : IntervalIntegrable (fun u ↦ (V u)⁻¹) volume Λ₀ y :=
        (hVinv_cont.mono (uIcc_of_le hy_ge ▸ hIcc)).intervalIntegrable
      have hTy : (V Λ₀)⁻¹ * (y - Λ₀) ≤ T y := by
        calc (V Λ₀)⁻¹ * (y - Λ₀) = ∫ _ in Λ₀..y, (V Λ₀)⁻¹ := by simp [mul_comm]
          _ ≤ T y := intervalIntegral.integral_mono_on hy_ge intervalIntegrable_const hint hV_le
      have h_lt : t < T y := by
        have h1 : t < max t 0 + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
        have h2 : (V Λ₀)⁻¹ * (y - Λ₀) = max t 0 + 1 := by
          dsimp [y]
          rw [add_sub_cancel_left, mul_left_comm, inv_mul_cancel₀ (hV₀.ne' : V Λ₀ ≠ 0), mul_one]
        linarith
      exact ⟨y, hyS, hy_ge, h_lt⟩

/-- Global existence of a solution `\Lambda \in C([0, \infty))` to `\dot{\Lambda} = V(\Lambda)`
with `\Lambda(0) = \Lambda_0 > 0` (`prop:Lambda-properties`, repaired without `lem:V-Lip`). -/
theorem exists_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) :
    ∃ Λ : ℝ → ℝ, IsBestResponseODECurve c μ ν huniq Λ₀ Λ := by
  rcases eq_or_lt_of_le (klResidual_nonneg c μ ν huniq Λ₀) with hV₀ | hV₀
  · refine ⟨fun _ ↦ Λ₀, continuousOn_const, rfl, fun _ _ ↦ hΛ₀, fun t _ ↦ ?_⟩
    rw [← hV₀]
    exact hasDerivWithinAt_const t (Ici 0) Λ₀
  · exact exists_isBestResponseODECurve_of_pos hadm huniq hΛ₀ hV₀

/-- Along any solution `\Lambda` of `\dot{\Lambda} = V(\Lambda)`, the KL residual vanishes
asymptotically: `V(\Lambda(t)) \to 0` as `t \to \infty`. -/
theorem tendsto_klResidual_comp_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    Tendsto (fun t ↦ klResidual c μ ν huniq (Λ t)) atTop (𝓝 0) := by
  let V : ℝ → ℝ := klResidual c μ ν huniq
  have hV_anti_t : AntitoneOn (fun t ↦ V (Λ t)) (Ici 0) := fun t₁ ht₁ t₂ ht₂ hle ↦
    klResidual_antitoneOn hadm huniq (hΛ.pos_on t₁ ht₁) (hΛ.pos_on t₂ ht₂)
      (monotoneOn_of_isBestResponseODECurve hΛ ht₁ ht₂ hle)
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hforall⟩ := hnot
  have hge_ε : ∀ t ∈ Ici (0 : ℝ), ε ≤ V (Λ t) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs_ge, hs_dist⟩ := hforall t
    have hs_mem : s ∈ Ici (0 : ℝ) := ht.trans hs_ge
    have hs_le : V (Λ s) ≤ V (Λ t) := hV_anti_t ht hs_mem hs_ge
    have hs_nn : 0 ≤ V (Λ s) := klResidual_nonneg c μ ν huniq (Λ s)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nn] at hs_dist
    linarith
  let g : ℝ → ℝ := fun t ↦ Λ t - ε * t
  have hg_cont : ContinuousOn g (Ici 0) :=
    hΛ.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt g (V (Λ t) - ε * 1) (interior (Ici 0)) t := fun t ht ↦ by
    have h1 := hΛ.hasDerivWithinAt t (interior_subset ht)
    have h2 : HasDerivWithinAt (fun u ↦ ε * u) (ε * 1) (Ici 0) t :=
      (hasDerivWithinAt_id t (Ici 0)).const_mul ε
    exact (h1.sub h2).mono interior_subset
  have hg_nonneg : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ V (Λ t) - ε * 1 := fun t ht ↦ by
    linarith [hge_ε t (interior_subset ht)]
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv hg_nonneg
  let t₀ : ℝ := max 1 ((2 * otCost c μ ν + 1) / ε ^ 2)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht₀_mem : t₀ ∈ Ici (0 : ℝ) := ht₀_pos.le
  have hlin : Λ₀ + ε * t₀ ≤ Λ t₀ := by
    have hle := hg_mono self_mem_Ici ht₀_mem ht₀_pos.le
    dsimp [g] at hle
    rw [hΛ.init_eq, mul_zero, sub_zero] at hle
    linarith
  have hsq_up := sq_le_of_isBestResponseODECurve hadm huniq hΛ ht₀_mem
  have hΛ₀_pos : 0 < Λ₀ := hΛ.init_eq ▸ hΛ.pos_on 0 self_mem_Ici
  have hsq_lo : (Λ₀ + ε * t₀) ^ 2 ≤ Λ t₀ ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hΛ₀_pos.le (mul_nonneg hε.le ht₀_pos.le)) hlin 2
  have hpoly : ε ^ 2 * t₀ ^ 2 < 2 * otCost c μ ν * t₀ := by
    have h1 : 0 < 2 * Λ₀ * ε * t₀ := by positivity
    nlinarith
  have hdiv : ε ^ 2 * t₀ < 2 * otCost c μ ν := by
    have : ε ^ 2 * t₀ * t₀ < 2 * otCost c μ ν * t₀ := by linarith
    exact lt_of_mul_lt_mul_right this ht₀_pos.le
  have hge_t₀ : (2 * otCost c μ ν + 1) / ε ^ 2 ≤ t₀ := le_max_right _ _
  have hmul_t₀ : 2 * otCost c μ ν + 1 ≤ ε ^ 2 * t₀ := by
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hge_t₀
    linarith
  linarith

/-- First marginal KL penalty `\mathrm{KL}(b_1[\Lambda(t)] \mid \mu) \to 0` as `t \to \infty`. -/
theorem tendsto_marginalFst_klDiv_comp_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    Tendsto
      (fun t ↦ klDiv (marginalFst (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure).toMeasure
        μ)
      atTop (𝓝 0) := by
  have hV := tendsto_klResidual_comp_of_isBestResponseODECurve hadm huniq hΛ
  have hENN : Tendsto (fun t ↦ ENNReal.ofReal (klResidual c μ ν huniq (Λ t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hlt : klResidualENN c μ ν huniq (Λ t) < ⊤ :=
    klResidualENN_lt_top hadm huniq (hΛ.pos_on t ht)
  calc klDiv (marginalFst (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure).toMeasure μ
      ≤ klResidualENN c μ ν huniq (Λ t) := by
        rw [klResidualENN_eq_klResidualOf, klResidualOf_def]
        exact le_self_add
    _ = ENNReal.ofReal (klResidual c μ ν huniq (Λ t)) := by
        rw [klResidual_def, ENNReal.ofReal_toReal hlt.ne]

/-- Second marginal KL penalty `\mathrm{KL}(b_2[\Lambda(t)] \mid \nu) \to 0` as `t \to \infty`. -/
theorem tendsto_marginalSnd_klDiv_comp_of_isBestResponseODECurve {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    Tendsto
      (fun t ↦ klDiv (marginalSnd (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure).toMeasure
        ν)
      atTop (𝓝 0) := by
  have hV := tendsto_klResidual_comp_of_isBestResponseODECurve hadm huniq hΛ
  have hENN : Tendsto (fun t ↦ ENNReal.ofReal (klResidual c μ ν huniq (Λ t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hlt : klResidualENN c μ ν huniq (Λ t) < ⊤ :=
    klResidualENN_lt_top hadm huniq (hΛ.pos_on t ht)
  calc klDiv (marginalSnd (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure).toMeasure ν
      ≤ klResidualENN c μ ν huniq (Λ t) := by
        rw [klResidualENN_eq_klResidualOf, klResidualOf_def]
        exact le_add_self
    _ = ENNReal.ofReal (klResidual c μ ν huniq (Λ t)) := by
        rw [klResidual_def, ENNReal.ofReal_toReal hlt.ne]

/-- Proposition `prop:Lambda-properties` (`arxiv.tex:468-470`, repaired without `lem:V-Lip`):
the ODE `\dot{\Lambda} = V(\Lambda)` with `\Lambda(0) = \Lambda_0 > 0` has a unique solution
`\Lambda \in C([0, \infty))`, and `V(\Lambda(t)) \to 0` as `t \to \infty`. -/
theorem prop_Lambda_properties {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) :
    ∃ Λ : ℝ → ℝ,
      IsBestResponseODECurve c μ ν huniq Λ₀ Λ ∧
      (∀ Λ' : ℝ → ℝ, IsBestResponseODECurve c μ ν huniq Λ₀ Λ' → EqOn Λ' Λ (Ici 0)) ∧
      Tendsto (fun t ↦ klResidual c μ ν huniq (Λ t)) atTop (𝓝 0) := by
  obtain ⟨Λ, hΛ⟩ := exists_isBestResponseODECurve hadm huniq hΛ₀
  exact ⟨Λ, hΛ, fun Λ' hΛ' ↦ eqOn_of_isBestResponseODECurve hadm huniq hΛ' hΛ,
    tendsto_klResidual_comp_of_isBestResponseODECurve hadm huniq hΛ⟩

/-! ### Section 4: Dual energy growth, tightness, cluster optimality, and
`E_d(\Lambda(t)) \to c^*` -/

/-- Time derivative of `E_d(\Lambda(t))` along the best-response ODE (`arxiv.tex:503`):
`\frac{d}{dt} E_d(\Lambda(t)) = V(\Lambda(t))^2` for all `t \ge 0`. -/
theorem dualEnergy_comp_hasDerivWithinAt {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ dualEnergy c μ ν (Λ s)) (klResidual c μ ν huniq (Λ t) ^ 2)
      (Ici 0) t := by
  have hd := (thm_danskin hadm huniq (hΛ.pos_on t ht)).comp_hasDerivWithinAt t
    (hΛ.hasDerivWithinAt t ht)
  simpa only [Function.comp_def, ← sq] using hd

/-- The trajectory `{b[\Lambda(t)] : t \ge 0}` is narrowly precompact in `ProbabilityMeasure`. -/
theorem isCompact_closure_bestResponse_image {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    IsCompact (closure
      ((fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) '' Ici (0 : ℝ))) := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hΛ₀ : 0 < Λ₀ := hΛ.init_eq ▸ hΛ.pos_on 0 self_mem_Ici
  let S : Set (ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))) :=
    (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) '' Ici (0 : ℝ)
  let C : ℝ≥0∞ := ENNReal.ofReal (otCost c μ ν / Λ₀)
  have hC_ne : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hkl_le : ∀ ρ ∈ S, klResidualOf μ ν ρ ≤ C := by
    rintro _ ⟨t, ht, rfl⟩
    have hΛ_ge : Λ₀ ≤ Λ t := by
      simpa only [hΛ.init_eq] using
        monotoneOn_of_isBestResponseODECurve hΛ self_mem_Ici ht (mem_Ici.1 ht)
    have hV_le : klResidual c μ ν huniq (Λ t) ≤ otCost c μ ν / Λ₀ := by
      have h1 := klResidual_le_otCost_div hadm huniq (hΛ.pos_on t ht)
      have h2 : otCost c μ ν / Λ t ≤ otCost c μ ν / Λ₀ :=
        div_le_div_of_nonneg_left (otCost_nonneg c μ ν) hΛ₀ hΛ_ge
      exact h1.trans h2
    have hlt := klResidualENN_lt_top hadm huniq (hΛ.pos_on t ht)
    calc klResidualOf μ ν (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure
        = klResidualENN c μ ν huniq (Λ t) := (klResidualENN_eq_klResidualOf _ _ _ _ _).symm
      _ = ENNReal.ofReal (klResidual c μ ν huniq (Λ t)) := by
          rw [klResidual_def, ENNReal.ofReal_toReal hlt.ne]
      _ ≤ C := ENNReal.ofReal_le_ofReal hV_le
  let S_coup : Set (Measure (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) :=
    (fun ρ : ProbabilityMeasure _ ↦ couplingOfJoint ρ.toMeasure) '' S
  have htight_μ : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
  have htight_ν : IsTightMeasureSet {ν} := isTightMeasureSet_singleton
  have htight_fst : IsTightMeasureSet (Measure.fst '' S_coup) := by
    refine (TauCeti.isTightMeasureSet_setOf_klDiv_le htight_μ hC_ne).subset ?_
    rintro _ ⟨_, ⟨ρ, hρS, rfl⟩, rfl⟩
    rw [couplingOfJoint_fst]
    exact ⟨inferInstance, (le_self_add.trans_eq (klResidualOf_def _ _ _).symm).trans (hkl_le ρ hρS)⟩
  have htight_snd : IsTightMeasureSet (Measure.snd '' S_coup) := by
    refine (TauCeti.isTightMeasureSet_setOf_klDiv_le htight_ν hC_ne).subset ?_
    rintro _ ⟨_, ⟨ρ, hρS, rfl⟩, rfl⟩
    rw [couplingOfJoint_snd]
    exact ⟨inferInstance, (le_add_self.trans_eq (klResidualOf_def _ _ _).symm).trans (hkl_le ρ hρS)⟩
  have htight_coup : IsTightMeasureSet S_coup := IsTightMeasureSet.prodMk htight_fst htight_snd
  have htight_S : IsTightMeasureSet {m | ∃ ρ ∈ S, ρ.toMeasure = m} := by
    have heq : {m | ∃ ρ ∈ S, ρ.toMeasure = m} =
        Measure.map (MeasurableEquiv.toLp 2 _) '' S_coup := by
      ext m
      constructor
      · rintro ⟨ρ, hρS, rfl⟩
        exact ⟨couplingOfJoint ρ.toMeasure, ⟨ρ, hρS, rfl⟩, jointOfCoupling_couplingOfJoint _⟩
      · rintro ⟨_, ⟨ρ, hρS, rfl⟩, rfl⟩
        exact ⟨ρ, hρS, (jointOfCoupling_couplingOfJoint _).symm⟩
    rw [heq]
    exact htight_coup.map (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  exact isCompact_closure_of_isTightMeasureSet htight_S

/-- Every sequence `t_k \ge 0` admits a subsequence along which `b[\Lambda(t_k)]` converges
narrowly in `ProbabilityMeasure`. -/
theorem exists_tendsto_subseq_bestResponse_of_nonneg {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    ∃ ρstar : ProbabilityMeasure
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ (bestResponse c μ ν huniq (Λ (t (φ k)))).toProbabilityMeasure)
          atTop (𝓝 ρstar) := by
  have hcomp := isCompact_closure_bestResponse_image hadm huniq hΛ
  obtain ⟨ρstar, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure ⟨t k, ht k, rfl⟩
  exact ⟨ρstar, φ, hφ, hlim⟩

/-- Existence of a narrow cluster point `\rho^*` of `b[\Lambda(t)]` as `t \to \infty`. -/
theorem exists_clusterPt_bestResponse {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    ∃ ρstar : ProbabilityMeasure
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
      ClusterPt ρstar
        (Filter.map (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) atTop) := by
  have hcomp := isCompact_closure_bestResponse_image hadm huniq hΛ
  have hle : Filter.map (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) atTop ≤
      𝓟 (closure
        ((fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) '' Ici (0 : ℝ))) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.2 <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      subset_closure ⟨t, ht, rfl⟩
  obtain ⟨ρstar, -, hclust⟩ := hcomp.exists_clusterPt hle
  exact ⟨ρstar, hclust⟩

/-- Sound optimality clause of the final Corollary (`arxiv.tex:497-508`): every narrow cluster
point `\rho^*` of `b[\Lambda(t)]` as `t \to \infty` has marginals `\mu, \nu`, finite second
moment (`\rho^* \in \mathcal{P}_2`), and defines an optimal Kantorovich transport plan
`\Gamma^*(\mu, \nu)` with cost `c^*`. -/
theorem isOptimalOTPlan_of_clusterPt_bestResponse {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {ρstar : ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))}
    (hclust : ClusterPt ρstar
      (Filter.map (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) atTop)) :
    (marginalFst ρstar).toMeasure = μ ∧
      (marginalSnd ρstar).toMeasure = ν ∧
      TauCeti.HasFiniteMoment 2 ρstar.toMeasure ∧
      IsOptimalOTPlan c μ ν (couplingOfJoint ρstar.toMeasure) ∧
      ∫ z, c (WithLp.ofLp z) ∂ρstar.toMeasure = otCost c μ ν := by
  have := hadm.mu_prob
  have := hadm.nu_prob
  have hkl_zero : klResidualOf μ ν ρstar = 0 := by
    have hV_lim : Tendsto (fun t ↦ klResidualENN c μ ν huniq (Λ t)) atTop (𝓝 0) := by
      have hV := tendsto_klResidual_comp_of_isBestResponseODECurve hadm huniq hΛ
      have hENN : Tendsto (fun t ↦ ENNReal.ofReal (klResidual c μ ν huniq (Λ t))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hV
      refine hENN.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hlt := klResidualENN_lt_top hadm huniq (hΛ.pos_on t ht)
      rw [klResidual_def, ENNReal.ofReal_toReal hlt.ne]
    by_contra hne
    obtain ⟨a, ha0, ha_lt⟩ := exists_between (pos_iff_ne_zero.2 hne)
    let F := {ρ : ProbabilityMeasure
        (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))) |
      klResidualOf μ ν ρ ≤ a}
    have hF_closed : IsClosed F := by
      have hcompl : F = {ρ | a < klResidualOf μ ν ρ}ᶜ := by
        ext ρ
        simp [F]
      rw [hcompl]
      exact (lowerSemicontinuous_klResidualOf.isOpen_preimage a).isClosed_compl
    have hev : ∀ᶠ t in atTop,
        (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure ∈ F := by
      filter_upwards [hV_lim.eventually (gt_mem_nhds ha0)] with t ht
      change klResidualOf μ ν (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure ≤ a
      rw [← klResidualENN_eq_klResidualOf]
      exact ht.le
    have hmem : ρstar ∈ F := by
      have hle : Filter.map (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) atTop ≤
          𝓟 F := Filter.le_principal_iff.2 (Filter.mem_map.2 hev)
      have hmem_clos : ρstar ∈ closure F := mem_closure_iff_clusterPt.2 (hclust.mono hle)
      rwa [hF_closed.closure_eq] at hmem_clos
    exact (hmem.trans_lt ha_lt).false
  rw [klResidualOf_def, add_eq_zero, klDiv_eq_zero_iff, klDiv_eq_zero_iff] at hkl_zero
  obtain ⟨hfst, hsnd⟩ := hkl_zero
  have hmom : TauCeti.HasFiniteMoment 2 ρstar.toMeasure :=
    (hasFiniteMoment_two_iff_marginals ρstar).2
      ⟨hfst.symm ▸ hadm.mu_moment, hsnd.symm ▸ hadm.nu_moment⟩
  let W := WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))
  have hc_lsc : LowerSemicontinuous (fun z : W ↦ ENNReal.ofReal (c (WithLp.ofLp z))) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (hadm.c_lsc.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  let G := {ρ : ProbabilityMeasure W |
    ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure ≤ otCostENN c μ ν}
  have hG_closed : IsClosed G :=
    TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure hc_lsc (otCostENN c μ ν)
  have hev_cost : ∀ᶠ t in atTop,
      (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure ∈ G := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
        (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure.toMeasure ≤ otCostENN c μ ν
    have h1 : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
        (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure.toMeasure ≤
        entropicEnergy c μ ν (Λ t) (bestResponse c μ ν huniq (Λ t)) := by
      rw [entropicEnergy_def, entropicEnergyProb_def]
      exact le_self_add
    have h2 : entropicEnergy c μ ν (Λ t) (bestResponse c μ ν huniq (Λ t)) =
        dualEnergyENN c μ ν (Λ t) :=
      (dualEnergyENN_eq_bestResponse huniq (hΛ.pos_on t ht)).symm
    exact (h1.trans_eq h2).trans (dualEnergyENN_le_otCostENN hadm (Λ t))
  have hcost_le : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure ≤ otCostENN c μ ν := by
    have hle : Filter.map (fun t ↦ (bestResponse c μ ν huniq (Λ t)).toProbabilityMeasure) atTop ≤
        𝓟 G := Filter.le_principal_iff.2 (Filter.mem_map.2 hev_cost)
    have hmem_clos : ρstar ∈ closure G := mem_closure_iff_clusterPt.2 (hclust.mono hle)
    rwa [hG_closed.closure_eq] at hmem_clos
  have hcoup : TauCeti.IsCoupling (couplingOfJoint ρstar.toMeasure) μ ν :=
    ⟨(couplingOfJoint_fst ρstar).trans hfst, (couplingOfJoint_snd ρstar).trans hsnd⟩
  have hcost_ge : otCostENN c μ ν ≤
      ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure := by
    have heq : ∫⁻ z, ENNReal.ofReal (c z) ∂(couplingOfJoint ρstar.toMeasure) =
        ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure := by
      rw [couplingOfJoint_def,
        lintegral_map hadm.c_lsc.measurable.ennreal_ofReal (MeasurableEquiv.measurable _)]
      rfl
    rw [otCostENN_def, ← heq]
    exact TauCeti.transportCost_le_lintegral hcoup _
  have hcost_eq : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure = otCostENN c μ ν :=
    le_antisymm hcost_le hcost_ge
  have hopt : IsOptimalOTPlan c μ ν (couplingOfJoint ρstar.toMeasure) := by
    rw [isOptimalOTPlan_iff]
    refine ⟨hcoup, ?_⟩
    have heq : ∫⁻ z, ENNReal.ofReal (c z) ∂(couplingOfJoint ρstar.toMeasure) =
        ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure := by
      rw [couplingOfJoint_def,
        lintegral_map hadm.c_lsc.measurable.ennreal_ofReal (MeasurableEquiv.measurable _)]
      rfl
    rw [heq, hcost_eq, otCostENN_def]
  have hint_c : Integrable (fun z : W ↦ c (WithLp.ofLp z)) ρstar.toMeasure := by
    have hm : Measurable (fun z : W ↦ c (WithLp.ofLp z)) :=
      hadm.c_lsc.measurable.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
    have hlt_top : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure ≠ ∞ :=
      (hcost_eq.symm ▸ otCostENN_lt_top hadm).ne
    exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ hadm.c_nonneg (WithLp.ofLp z))).1 hlt_top
  have hint_eq : ∫ z, c (WithLp.ofLp z) ∂ρstar.toMeasure = otCost c μ ν := by
    have hENN := ofReal_integral_eq_lintegral_ofReal hint_c
      (ae_of_all _ fun z ↦ hadm.c_nonneg (WithLp.ofLp z))
    rw [hcost_eq] at hENN
    have htoReal := congrArg ENNReal.toReal hENN
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun z ↦ hadm.c_nonneg (WithLp.ofLp z)),
      ← otCost_def] at htoReal
  exact ⟨hfst, hsnd, hmom, hopt, hint_eq⟩

/-- Sequential narrow cluster optimality clause of the final Corollary (`arxiv.tex:497-508`):
if `t_k \to \infty` and `b[\Lambda(t_k)] \to \rho^*` narrowly, then `\rho^*` has marginals
`\mu, \nu`, belongs to `\mathcal{P}_2`, and is an optimal Kantorovich plan in `\Gamma^*(\mu, \nu)`
with cost `c^*`. -/
theorem cor_narrow_cluster_optimal_of_seq {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ρstar : ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y)))}
    (hρ : Tendsto (fun k ↦ (bestResponse c μ ν huniq (Λ (t k))).toProbabilityMeasure)
      atTop (𝓝 ρstar)) :
    (marginalFst ρstar).toMeasure = μ ∧
      (marginalSnd ρstar).toMeasure = ν ∧
      TauCeti.HasFiniteMoment 2 ρstar.toMeasure ∧
      IsOptimalOTPlan c μ ν (couplingOfJoint ρstar.toMeasure) ∧
      ∫ z, c (WithLp.ofLp z) ∂ρstar.toMeasure = otCost c μ ν := by
  have hclust : ClusterPt ρstar
      (Filter.map (fun s ↦ (bestResponse c μ ν huniq (Λ s)).toProbabilityMeasure) atTop) := by
    have hle : Filter.map (fun k ↦ (bestResponse c μ ν huniq (Λ (t k))).toProbabilityMeasure)
        atTop ≤
        𝓝 ρstar ⊓
          Filter.map (fun s ↦ (bestResponse c μ ν huniq (Λ s)).toProbabilityMeasure) atTop :=
      le_inf hρ (by simpa only [Filter.map_map, Function.comp_def] using Filter.map_mono ht)
    exact Filter.neBot_of_le hle
  exact isOptimalOTPlan_of_clusterPt_bestResponse hadm huniq hΛ hclust

/-- Sound energy convergence clause of the final Corollary (`arxiv.tex:497-508`):
`E_d(\Lambda(t)) \to c^*` as `t \to \infty`. -/
theorem tendsto_dualEnergy_comp_otCost {d_x d_y : ℕ}
    {c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d_x))} {ν : Measure (EuclideanSpace ℝ (Fin d_y))}
    (hadm : AssumpAdmissible c μ ν) (huniq : AssumpUniqueMinimizer c μ ν)
    {Λ₀ : ℝ} {Λ : ℝ → ℝ} (hΛ : IsBestResponseODECurve c μ ν huniq Λ₀ Λ) :
    Tendsto (fun t ↦ dualEnergy c μ ν (Λ t)) atTop (𝓝 (otCost c μ ν)) := by
  have hmono : MonotoneOn (fun t ↦ dualEnergy c μ ν (Λ t)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ klResidual c μ ν huniq (Λ t) ^ 2) (convex_Ici 0) ?_ ?_ ?_
    · exact (continuousOn_dualEnergy hadm huniq).comp hΛ.continuousOn fun t ht ↦ hΛ.pos_on t ht
    · intro t ht
      exact (dualEnergy_comp_hasDerivWithinAt hadm huniq hΛ (interior_subset ht)).mono
        interior_subset
    · intro t _
      exact sq_nonneg _
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hforall⟩ := hnot
  have hle_sub : ∀ t ∈ Ici (0 : ℝ), dualEnergy c μ ν (Λ t) ≤ otCost c μ ν - ε := by
    intro t ht
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs_ge, hs_dist⟩ := hforall t
    have hs_mem : s ∈ Ici (0 : ℝ) := ht.trans hs_ge
    have hlt_s : otCost c μ ν - ε < dualEnergy c μ ν (Λ s) :=
      lt_of_lt_of_le hgt (hmono ht hs_mem hs_ge)
    have hle_s : dualEnergy c μ ν (Λ s) ≤ otCost c μ ν := dualEnergy_le_otCost hadm (Λ s)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle_s), neg_sub] at hs_dist
    linarith
  obtain ⟨ρstar, φ, hφ, hsub⟩ :=
    exists_tendsto_subseq_bestResponse_of_nonneg hadm huniq hΛ (t := fun k : ℕ ↦ (k : ℝ))
      fun k ↦ Nat.cast_nonneg k
  have ht_top : Tendsto (fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hopt := cor_narrow_cluster_optimal_of_seq hadm huniq hΛ ht_top hsub
  let W := WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))
  have hc_lsc : LowerSemicontinuous (fun z : W ↦ ENNReal.ofReal (c (WithLp.ofLp z))) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      (hadm.c_lsc.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  let bound : ℝ≥0∞ := ENNReal.ofReal (otCost c μ ν - ε)
  have hle_bound : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure ≤ bound := by
    let K := {ρ : ProbabilityMeasure W |
      ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρ.toMeasure ≤ bound}
    have hK_closed : IsClosed K :=
      TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure hc_lsc bound
    have hpt : ∀ k : ℕ, (bestResponse c μ ν huniq (Λ (φ k))).toProbabilityMeasure ∈ K := fun k ↦ by
      have hk_mem : (φ k : ℝ) ∈ Ici (0 : ℝ) := Nat.cast_nonneg _
      have h1 : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂
          (bestResponse c μ ν huniq (Λ (φ k))).toProbabilityMeasure.toMeasure ≤
          dualEnergyENN c μ ν (Λ (φ k)) := by
        rw [dualEnergyENN_eq_bestResponse huniq (hΛ.pos_on _ hk_mem), entropicEnergy_def,
          entropicEnergyProb_def]
        exact le_self_add
      have h2 : dualEnergyENN c μ ν (Λ (φ k)) ≤ bound := by
        have hlt : dualEnergyENN c μ ν (Λ (φ k)) < ⊤ :=
          (dualEnergyENN_le_otCostENN hadm _).trans_lt (otCostENN_lt_top hadm)
        rw [← ENNReal.ofReal_toReal hlt.ne, ← dualEnergy_eq_toReal]
        exact ENNReal.ofReal_le_ofReal (hle_sub (φ k) hk_mem)
      exact h1.trans h2
    exact hK_closed.mem_of_tendsto hsub (Eventually.of_forall hpt)
  have hENN_eq : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure = otCostENN c μ ν := by
    have hlt_top : ∫⁻ z, ENNReal.ofReal (c (WithLp.ofLp z)) ∂ρstar.toMeasure < ⊤ :=
      hle_bound.trans_lt ENNReal.ofReal_lt_top
    have hm : Measurable (fun z : W ↦ c (WithLp.ofLp z)) :=
      hadm.c_lsc.measurable.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable
    have hint := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ hadm.c_nonneg (WithLp.ofLp z))).1 hlt_top.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ hadm.c_nonneg _),
      hopt.2.2.2.2, otCost_def, ENNReal.ofReal_toReal (otCostENN_lt_top hadm).ne]
  have hlt_bound : bound < otCostENN c μ ν := by
    have h0_le : 0 ≤ otCost c μ ν - ε :=
      (dualEnergy_nonneg c μ ν (Λ 0)).trans (hle_sub 0 self_mem_Ici)
    rw [← ENNReal.ofReal_toReal (otCostENN_lt_top hadm).ne, ← otCost_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt h0_le (sub_lt_self _ hε))).2
      (sub_lt_self _ hε)
  exact lt_irrefl _ (hENN_eq ▸ hle_bound.trans_lt hlt_bound)

end Papers.arxiv_2504_16890

end
