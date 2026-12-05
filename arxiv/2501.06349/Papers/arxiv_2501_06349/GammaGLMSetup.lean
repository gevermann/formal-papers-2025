module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2501_06349.GammaGLMModel
public import Papers.arxiv_2501_06349.TailBounds

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Heavy-Tailed Gamma GLM Outlier Setup, Priors, and Posterior Properness (`arXiv:2501.06349`)

Formalization of the Bayesian setup, sub-exponential prior assumption, likelihood/posterior
definitions, and posterior properness results in Appendix C.2 (`\label{sec:resultGLM}`,
`\label{ass:priorGLM}`, `\label{prop:properGLM}`) of Philippe Gagnon,
*Simple proof of robustness for Bayesian heavy-tailed linear regression models*
(`arXiv:2501.06349`), together with the standard Gaussian product prior instantiation.

## Main declarations

- **Outlier regimes and index sets**:
  `ProbabilityTheory.GammaGLMOutlierKind`, `ProbabilityTheory.GammaGLMOutlierKind.isOutlier`,
  `ProbabilityTheory.GammaGLMOutlierKind.Valid`, `ProbabilityTheory.GammaGLMOutlierKind.obs`,
  `ProbabilityTheory.GammaGLMOutlierKind.obs_pos`, `ProbabilityTheory.gammaGLMOutlierSet`,
  `ProbabilityTheory.gammaGLMNonOutlierSet`.
- **Sub-exponential prior assumption (`ass:priorGLM`)**:
  `ProbabilityTheory.priorMeasureGLM`, `ProbabilityTheory.IsSubExponentialPriorGLM`,
  `ProbabilityTheory.isSubExponentialPriorGLM_iff`,
  `ProbabilityTheory.IsSubExponentialPriorGLM.integrable`,
  `ProbabilityTheory.IsSubExponentialPriorGLM.isProbabilityMeasure`.
- **Likelihood, marginal densities, and posteriors**:
  `ProbabilityTheory.gammaGLMLikelihoodOn`, `ProbabilityTheory.gammaGLMLikelihood`,
  `ProbabilityTheory.gammaGLMMarginal`, `ProbabilityTheory.gammaGLMLimitMarginal`,
  `ProbabilityTheory.gammaGLMPosteriorDensity`, `ProbabilityTheory.gammaGLMLimitPosteriorDensity`,
  `ProbabilityTheory.gammaGLMPosteriorMeasure`, `ProbabilityTheory.gammaGLMLimitPosteriorMeasure`,
  `ProbabilityTheory.gammaGLMPosteriorProbMeasure`,
  `ProbabilityTheory.gammaGLMLimitPosteriorProbMeasure`.
- **Posterior properness (`prop:properGLM`)**:
  `ProbabilityTheory.integrable_gammaGLMLimitUnnormPosterior`,
  `ProbabilityTheory.gammaGLMLimitMarginal_pos`,
  `ProbabilityTheory.gammaGLMLimitMarginal_le`,
  `ProbabilityTheory.integrable_gammaGLMUnnormPosterior`,
  `ProbabilityTheory.gammaGLMMarginal_pos`,
  `ProbabilityTheory.gammaGLMMarginal_le`,
  `ProbabilityTheory.isProbabilityMeasure_gammaGLMPosteriorMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gammaGLMLimitPosteriorMeasure`.
- **Gaussian product prior instantiation**:
  `ProbabilityTheory.gaussianProductPriorGLM`,
  `ProbabilityTheory.isSubExponentialPriorGLM_gaussianProductPriorGLM`.

## Source correspondence

- Appendix C.2 (`\label{sec:resultGLM}`), outlier trajectories and index sets:
  `ProbabilityTheory.GammaGLMOutlierKind`, `ProbabilityTheory.GammaGLMOutlierKind.isOutlier`,
  `ProbabilityTheory.GammaGLMOutlierKind.Valid`, `ProbabilityTheory.GammaGLMOutlierKind.obs`,
  `ProbabilityTheory.gammaGLMOutlierSet`, `ProbabilityTheory.gammaGLMNonOutlierSet`.
- Appendix C.2, Assumption 4 (`\label{ass:priorGLM}`):
  `ProbabilityTheory.priorMeasureGLM`, `ProbabilityTheory.IsSubExponentialPriorGLM`,
  `ProbabilityTheory.isSubExponentialPriorGLM_iff`.
- Appendix C.2 (`\label{sec:resultGLM}`), likelihoods, marginals, and posteriors:
  `ProbabilityTheory.gammaGLMLikelihoodOn`, `ProbabilityTheory.gammaGLMLikelihood`,
  `ProbabilityTheory.gammaGLMMarginal`, `ProbabilityTheory.gammaGLMLimitMarginal`,
  `ProbabilityTheory.gammaGLMPosteriorDensity`, `ProbabilityTheory.gammaGLMLimitPosteriorDensity`,
  `ProbabilityTheory.gammaGLMPosteriorMeasure`, `ProbabilityTheory.gammaGLMLimitPosteriorMeasure`.
- Appendix C.2, Proposition 7 (`\label{prop:properGLM}`):
  `ProbabilityTheory.integrable_gammaGLMLimitUnnormPosterior`,
  `ProbabilityTheory.gammaGLMLimitMarginal_pos`,
  `ProbabilityTheory.gammaGLMLimitMarginal_le`,
  `ProbabilityTheory.integrable_gammaGLMUnnormPosterior`,
  `ProbabilityTheory.gammaGLMMarginal_pos`,
  `ProbabilityTheory.gammaGLMMarginal_le`,
  `ProbabilityTheory.isProbabilityMeasure_gammaGLMPosteriorMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gammaGLMLimitPosteriorMeasure`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Outlier paths and index sets for Gamma GLM -/

/-- Asymptotic trajectory kind of an observation in the heavy-tailed gamma GLM:
a fixed positive non-outlier `a > 0`, a large outlier `b * ω` (`b ≥ 1`), or a small outlier
`(b * ω)⁻¹` (`b ≥ 1`) as `ω → ∞`. -/
inductive GammaGLMOutlierKind
  /-- Non-outlying fixed positive observation `a`. -/
  | nonOutlier (a : ℝ)
  /-- Large outlier growing linearly as `b * ω`. -/
  | largeOutlier (b : ℝ)
  /-- Small outlier decaying as `(b * ω)⁻¹`. -/
  | smallOutlier (b : ℝ)

namespace GammaGLMOutlierKind

/-- Boolean outlier tag: `false` for `nonOutlier`, and `true` for `largeOutlier` or
`smallOutlier`. -/
def isOutlier : GammaGLMOutlierKind → Bool
  | nonOutlier _ => false
  | largeOutlier _ => true
  | smallOutlier _ => true

/-- Unfolding identity for `ProbabilityTheory.GammaGLMOutlierKind.isOutlier`. -/
theorem isOutlier_def (k : GammaGLMOutlierKind) :
    k.isOutlier = match k with
      | nonOutlier _ => false
      | largeOutlier _ => true
      | smallOutlier _ => true := rfl

/-- `nonOutlier a` is tagged with `isOutlier = false`. -/
@[simp, grind =]
theorem isOutlier_nonOutlier (a : ℝ) : (nonOutlier a).isOutlier = false := rfl

/-- `largeOutlier b` is tagged with `isOutlier = true`. -/
@[simp, grind =]
theorem isOutlier_largeOutlier (b : ℝ) : (largeOutlier b).isOutlier = true := rfl

/-- `smallOutlier b` is tagged with `isOutlier = true`. -/
@[simp, grind =]
theorem isOutlier_smallOutlier (b : ℝ) : (smallOutlier b).isOutlier = true := rfl

/-- Parameter validity condition for a gamma GLM observation trajectory: `0 < a` for a non-outlier
and `1 ≤ b` for a large or small outlier. -/
def Valid : GammaGLMOutlierKind → Prop
  | nonOutlier a => 0 < a
  | largeOutlier b => 1 ≤ b
  | smallOutlier b => 1 ≤ b

/-- Unfolding identity for `ProbabilityTheory.GammaGLMOutlierKind.Valid`. -/
theorem valid_def (k : GammaGLMOutlierKind) :
    k.Valid = match k with
      | nonOutlier a => 0 < a
      | largeOutlier b => 1 ≤ b
      | smallOutlier b => 1 ≤ b := rfl

/-- `Valid` on `nonOutlier a` reduces to `0 < a`. -/
@[simp, grind =]
theorem valid_nonOutlier_iff {a : ℝ} : (nonOutlier a).Valid ↔ 0 < a := Iff.rfl

/-- `Valid` on `largeOutlier b` reduces to `1 ≤ b`. -/
@[simp, grind =]
theorem valid_largeOutlier_iff {b : ℝ} : (largeOutlier b).Valid ↔ 1 ≤ b := Iff.rfl

/-- `Valid` on `smallOutlier b` reduces to `1 ≤ b`. -/
@[simp, grind =]
theorem valid_smallOutlier_iff {b : ℝ} : (smallOutlier b).Valid ↔ 1 ≤ b := Iff.rfl

/-- Observation value `y_i(ω)` along the trajectory `k` at scale `ω : ℝ`: `a` for `nonOutlier a`,
`b * ω` for `largeOutlier b`, and `(b * ω)⁻¹` for `smallOutlier b`. -/
def obs (k : GammaGLMOutlierKind) (ω : ℝ) : ℝ :=
  match k with
  | nonOutlier a => a
  | largeOutlier b => b * ω
  | smallOutlier b => (b * ω)⁻¹

/-- Unfolding identity for `ProbabilityTheory.GammaGLMOutlierKind.obs`. -/
theorem obs_def (k : GammaGLMOutlierKind) (ω : ℝ) :
    k.obs ω = match k with
      | nonOutlier a => a
      | largeOutlier b => b * ω
      | smallOutlier b => (b * ω)⁻¹ := rfl

/-- Evaluation of `obs` on `nonOutlier a`. -/
@[simp, grind =]
theorem obs_nonOutlier (a ω : ℝ) : (nonOutlier a).obs ω = a := rfl

/-- Evaluation of `obs` on `largeOutlier b`. -/
@[simp, grind =]
theorem obs_largeOutlier (b ω : ℝ) : (largeOutlier b).obs ω = b * ω := rfl

/-- Evaluation of `obs` on `smallOutlier b`. -/
@[simp, grind =]
theorem obs_smallOutlier (b ω : ℝ) : (smallOutlier b).obs ω = (b * ω)⁻¹ := rfl

/-- When `k.isOutlier = false`, `k.obs ω` does not depend on `ω`. -/
theorem obs_eq_obs_one_of_isOutlier_eq_false {k : GammaGLMOutlierKind}
    (hk : k.isOutlier = false) (ω : ℝ) : k.obs ω = k.obs 1 := by
  cases k <;> simp at hk ⊢

/-- Every valid observation trajectory takes strictly positive values for `ω > 0`. -/
theorem obs_pos {k : GammaGLMOutlierKind} (hk : k.Valid) {ω : ℝ} (hω : 0 < ω) :
    0 < k.obs ω := by
  cases k with
  | nonOutlier a => exact hk
  | largeOutlier b => exact mul_pos (zero_lt_one.trans_le hk) hω
  | smallOutlier b => exact inv_pos.mpr (mul_pos (zero_lt_one.trans_le hk) hω)

end GammaGLMOutlierKind

/-- Index set `O` of outlying observations among `k : Fin n → GammaGLMOutlierKind`. -/
def gammaGLMOutlierSet {n : ℕ} (k : Fin n → GammaGLMOutlierKind) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (k i).isOutlier

/-- Unfolding identity for `ProbabilityTheory.gammaGLMOutlierSet`. -/
theorem gammaGLMOutlierSet_def {n : ℕ} (k : Fin n → GammaGLMOutlierKind) :
    gammaGLMOutlierSet k = Finset.univ.filter fun i ↦ (k i).isOutlier := rfl

/-- Membership characterization for `ProbabilityTheory.gammaGLMOutlierSet`. -/
@[simp, grind =]
theorem mem_gammaGLMOutlierSet {n : ℕ} {k : Fin n → GammaGLMOutlierKind} {i : Fin n} :
    i ∈ gammaGLMOutlierSet k ↔ (k i).isOutlier = true := by
  simp [gammaGLMOutlierSet_def]

/-- Complementary index set `O^c` of non-outlying observations among
`k : Fin n → GammaGLMOutlierKind`. -/
def gammaGLMNonOutlierSet {n : ℕ} (k : Fin n → GammaGLMOutlierKind) : Finset (Fin n) :=
  Finset.univ \ gammaGLMOutlierSet k

/-- Unfolding identity for `ProbabilityTheory.gammaGLMNonOutlierSet`. -/
theorem gammaGLMNonOutlierSet_def {n : ℕ} (k : Fin n → GammaGLMOutlierKind) :
    gammaGLMNonOutlierSet k = Finset.univ \ gammaGLMOutlierSet k := rfl

/-- Membership characterization for `ProbabilityTheory.gammaGLMNonOutlierSet`. -/
@[simp, grind =]
theorem mem_gammaGLMNonOutlierSet {n : ℕ} {k : Fin n → GammaGLMOutlierKind} {i : Fin n} :
    i ∈ gammaGLMNonOutlierSet k ↔ (k i).isOutlier = false := by
  simp [gammaGLMNonOutlierSet_def]

/-- Disjointness of `gammaGLMNonOutlierSet k` and `gammaGLMOutlierSet k`. -/
theorem disjoint_gammaGLMNonOutlierSet_gammaGLMOutlierSet {n : ℕ}
    (k : Fin n → GammaGLMOutlierKind) :
    Disjoint (gammaGLMNonOutlierSet k) (gammaGLMOutlierSet k) := by
  rw [gammaGLMNonOutlierSet_def]
  exact Finset.sdiff_disjoint

/-- Partition of `Finset.univ` into `gammaGLMNonOutlierSet k` and `gammaGLMOutlierSet k`. -/
theorem gammaGLMNonOutlierSet_union_gammaGLMOutlierSet {n : ℕ}
    (k : Fin n → GammaGLMOutlierKind) :
    gammaGLMNonOutlierSet k ∪ gammaGLMOutlierSet k = Finset.univ := by
  rw [gammaGLMNonOutlierSet_def]
  exact Finset.sdiff_union_of_subset (Finset.subset_univ _)

/-- On `gammaGLMNonOutlierSet k`, `(k i).obs ω` coincides with `(k i).obs 1` for all `ω`. -/
theorem obs_eq_obs_one_of_mem_gammaGLMNonOutlierSet {n : ℕ}
    {k : Fin n → GammaGLMOutlierKind} {i : Fin n} (hi : i ∈ gammaGLMNonOutlierSet k) (ω : ℝ) :
    (k i).obs ω = (k i).obs 1 :=
  GammaGLMOutlierKind.obs_eq_obs_one_of_isOutlier_eq_false
    (mem_gammaGLMNonOutlierSet.mp hi) ω

/-! ### 2. Sub-exponential prior assumption (`ass:priorGLM`) -/

/-- Prior measure on `Fin p → ℝ` with Lebesgue density `π`. -/
def priorMeasureGLM {p : ℕ} (π : (Fin p → ℝ) → ℝ) : Measure (Fin p → ℝ) :=
  volume.withDensity fun β ↦ ENNReal.ofReal (π β)

/-- Unfolding identity for `ProbabilityTheory.priorMeasureGLM`. -/
theorem priorMeasureGLM_def {p : ℕ} (π : (Fin p → ℝ) → ℝ) :
    priorMeasureGLM π = volume.withDensity fun β ↦ ENNReal.ofReal (π β) := rfl

/-- Prior regularity and tail assumption for the gamma GLM: `π` is a measurable nonnegative
Lebesgue probability density on `Fin p → ℝ` under which the coordinate projections `β ↦ β j` are
mutually independent and belong to the sub-exponential Orlicz space `L^{ψ₁}`. -/
structure IsSubExponentialPriorGLM {p : ℕ} (π : (Fin p → ℝ) → ℝ) : Prop where
  /-- Borel measurability of the prior density `π`. -/
  measurable : Measurable π
  /-- Pointwise nonnegativity of `π`. -/
  nonneg : ∀ β, 0 ≤ π β
  /-- Normalization `∫ π = 1` with respect to Lebesgue measure on `Fin p → ℝ`. -/
  integral_eq_one : ∫ β : Fin p → ℝ, π β = 1
  /-- Mutual independence of the coordinates `β ↦ β j` under `priorMeasureGLM π`. -/
  indep : iIndepFun (fun (j : Fin p) (β : Fin p → ℝ) ↦ β j)
    (volume.withDensity fun β ↦ ENNReal.ofReal (π β))
  /-- Sub-exponential (`ψ₁`) membership of each coordinate `β ↦ β j` under `priorMeasureGLM π`. -/
  subExp : ∀ j : Fin p, MemOrliczPsi 1 (fun β : Fin p → ℝ ↦ β j)
    (volume.withDensity fun β ↦ ENNReal.ofReal (π β))

/-- Conjunction characterization of `ProbabilityTheory.IsSubExponentialPriorGLM`. -/
theorem isSubExponentialPriorGLM_iff {p : ℕ} (π : (Fin p → ℝ) → ℝ) :
    IsSubExponentialPriorGLM π ↔
      Measurable π ∧ (∀ β, 0 ≤ π β) ∧ (∫ β : Fin p → ℝ, π β = 1) ∧
        iIndepFun (fun (j : Fin p) (β : Fin p → ℝ) ↦ β j)
          (volume.withDensity fun β ↦ ENNReal.ofReal (π β)) ∧
        ∀ j : Fin p, MemOrliczPsi 1 (fun β : Fin p → ℝ ↦ β j)
          (volume.withDensity fun β ↦ ENNReal.ofReal (π β)) :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.integral_eq_one, h.indep, h.subExp⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsSubExponentialPriorGLM

/-- A density satisfying `IsSubExponentialPriorGLM` is Lebesgue integrable on `Fin p → ℝ`. -/
theorem integrable {p : ℕ} {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) :
    Integrable π := by
  by_contra hnot
  have hz : ∫ β : Fin p → ℝ, π β = 0 := integral_undef hnot
  linarith [hπ.integral_eq_one]

/-- Under `IsSubExponentialPriorGLM π`, `priorMeasureGLM π` is a probability measure. -/
theorem isProbabilityMeasure {p : ℕ} {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) :
    IsProbabilityMeasure (priorMeasureGLM π) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal hπ.integrable
    (ae_of_all _ hπ.nonneg) hπ.integral_eq_one

/-- Mutual independence of coordinate projections under `priorMeasureGLM π`. -/
theorem indep_priorMeasureGLM {p : ℕ} {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) :
    iIndepFun (fun (j : Fin p) (β : Fin p → ℝ) ↦ β j) (priorMeasureGLM π) :=
  hπ.indep

/-- Sub-exponential (`ψ₁`) membership of each coordinate under `priorMeasureGLM π`. -/
theorem subExp_priorMeasureGLM {p : ℕ} {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (j : Fin p) :
    MemOrliczPsi 1 (fun β : Fin p → ℝ ↦ β j) (priorMeasureGLM π) :=
  hπ.subExp j

end IsSubExponentialPriorGLM

/-! ### 3. Likelihoods, marginal densities, and posterior distributions -/

/-- Partial likelihood of a subset `s : Finset (Fin n)` of observations in the heavy-tailed gamma
GLM with log-link mean `μ_i = exp (x_i ⬝ᵥ β)`. -/
def gammaGLMLikelihoodOn {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (β : Fin p → ℝ) : ℝ :=
  ∏ i ∈ s, gammaGLMPDF ν c (y i / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β)

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLikelihoodOn`. -/
theorem gammaGLMLikelihoodOn_def {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (β : Fin p → ℝ) :
    gammaGLMLikelihoodOn ν c x y s β =
      ∏ i ∈ s, gammaGLMPDF ν c (y i / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β) := rfl

/-- On the empty index set, `gammaGLMLikelihoodOn` evaluates to `1`. -/
@[simp, grind =]
theorem gammaGLMLikelihoodOn_empty {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    gammaGLMLikelihoodOn ν c x y ∅ β = 1 := by
  simp [gammaGLMLikelihoodOn_def]

/-- Full-sample likelihood `∏ i, f_{ν,c}(y_i / exp(x_i ⬝ᵥ β)) / exp(x_i ⬝ᵥ β)` in the heavy-tailed
gamma GLM. -/
def gammaGLMLikelihood {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) : ℝ :=
  ∏ i : Fin n, gammaGLMPDF ν c (y i / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β)

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLikelihood`. -/
theorem gammaGLMLikelihood_def {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    gammaGLMLikelihood ν c x y β =
      ∏ i : Fin n, gammaGLMPDF ν c (y i / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β) := rfl

/-- `gammaGLMLikelihood` agrees with `gammaGLMLikelihoodOn` over `Finset.univ`. -/
@[simp, grind =]
theorem gammaGLMLikelihoodOn_univ {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    gammaGLMLikelihoodOn ν c x y Finset.univ β = gammaGLMLikelihood ν c x y β := rfl

/-- Factorization of `gammaGLMLikelihood` along non-outlier and outlier index sets. -/
theorem gammaGLMLikelihood_eq_mul_outliers {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) (β : Fin p → ℝ) :
    gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β =
      gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β *
        gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs ω) (gammaGLMOutlierSet k) β := by
  rw [← gammaGLMLikelihoodOn_univ, ← gammaGLMNonOutlierSet_union_gammaGLMOutlierSet k,
    gammaGLMLikelihoodOn_def,
    Finset.prod_union (disjoint_gammaGLMNonOutlierSet_gammaGLMOutlierSet k),
    ← gammaGLMLikelihoodOn_def]
  congr 1
  rw [gammaGLMLikelihoodOn_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [obs_eq_obs_one_of_mem_gammaGLMNonOutlierSet hi ω]

/-- Marginal density `m_ω(y)` of the observations at outlier scale `ω` in the heavy-tailed gamma
GLM. -/
def gammaGLMMarginal {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) : ℝ :=
  ∫ β : Fin p → ℝ, π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β

/-- Unfolding identity for `ProbabilityTheory.gammaGLMMarginal`. -/
theorem gammaGLMMarginal_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) :
    gammaGLMMarginal ν c π x k ω =
      ∫ β : Fin p → ℝ, π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β := rfl

/-- Limiting marginal density `m(y_{O^c})` of the non-outlying observations in the heavy-tailed
gamma GLM. -/
def gammaGLMLimitMarginal {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) : ℝ :=
  ∫ β : Fin p → ℝ,
    π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLimitMarginal`. -/
theorem gammaGLMLimitMarginal_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) :
    gammaGLMLimitMarginal ν c π x k =
      ∫ β : Fin p → ℝ,
        π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β := rfl

/-- Posterior density `π_ω(β ∣ y)` of `β` at outlier scale `ω` in the heavy-tailed gamma GLM. -/
def gammaGLMPosteriorDensity {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) (β : Fin p → ℝ) : ℝ :=
  π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β / gammaGLMMarginal ν c π x k ω

/-- Unfolding identity for `ProbabilityTheory.gammaGLMPosteriorDensity`. -/
theorem gammaGLMPosteriorDensity_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) (β : Fin p → ℝ) :
    gammaGLMPosteriorDensity ν c π x k ω β =
      π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β /
        gammaGLMMarginal ν c π x k ω := rfl

/-- Limiting non-outlier posterior density `π(β ∣ y_{O^c})` in the heavy-tailed gamma GLM. -/
def gammaGLMLimitPosteriorDensity {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) (β : Fin p → ℝ) : ℝ :=
  π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β /
    gammaGLMLimitMarginal ν c π x k

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLimitPosteriorDensity`. -/
theorem gammaGLMLimitPosteriorDensity_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) (β : Fin p → ℝ) :
    gammaGLMLimitPosteriorDensity ν c π x k β =
      π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β /
        gammaGLMLimitMarginal ν c π x k := rfl

/-- Posterior measure on `Fin p → ℝ` at outlier scale `ω` with Lebesgue density
`gammaGLMPosteriorDensity ν c π x k ω`. -/
def gammaGLMPosteriorMeasure {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) : Measure (Fin p → ℝ) :=
  volume.withDensity fun β ↦ ENNReal.ofReal (gammaGLMPosteriorDensity ν c π x k ω β)

/-- Unfolding identity for `ProbabilityTheory.gammaGLMPosteriorMeasure`. -/
theorem gammaGLMPosteriorMeasure_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) :
    gammaGLMPosteriorMeasure ν c π x k ω =
      volume.withDensity fun β ↦ ENNReal.ofReal (gammaGLMPosteriorDensity ν c π x k ω β) := rfl

/-- Limiting non-outlier posterior measure on `Fin p → ℝ` with Lebesgue density
`gammaGLMLimitPosteriorDensity ν c π x k`. -/
def gammaGLMLimitPosteriorMeasure {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) : Measure (Fin p → ℝ) :=
  volume.withDensity fun β ↦ ENNReal.ofReal (gammaGLMLimitPosteriorDensity ν c π x k β)

/-- Unfolding identity for `ProbabilityTheory.gammaGLMLimitPosteriorMeasure`. -/
theorem gammaGLMLimitPosteriorMeasure_def {n p : ℕ} (ν c : ℝ) (π : (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) :
    gammaGLMLimitPosteriorMeasure ν c π x k =
      volume.withDensity fun β ↦ ENNReal.ofReal (gammaGLMLimitPosteriorDensity ν c π x k β) := rfl

/-! ### 4. Properness of finite-sample and limiting posteriors (`prop:properGLM`) -/

private lemma measurable_dotProduct_right {p : ℕ} (v : Fin p → ℝ) :
    Measurable fun β : Fin p → ℝ ↦ v ⬝ᵥ β := by
  have heq : (fun β : Fin p → ℝ ↦ v ⬝ᵥ β) = fun β ↦ ∑ j : Fin p, v j * β j := rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Borel measurability of `gammaGLMLikelihoodOn`. -/
@[fun_prop]
theorem measurable_gammaGLMLikelihoodOn {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (s : Finset (Fin n)) :
    Measurable (gammaGLMLikelihoodOn ν c x y s) := by
  simp only [funext (gammaGLMLikelihoodOn_def ν c x y s)]
  refine Finset.measurable_prod s fun i _ ↦ ?_
  have hexp : Measurable fun β : Fin p → ℝ ↦ Real.exp (x i ⬝ᵥ β) :=
    Real.continuous_exp.measurable.comp (measurable_dotProduct_right (x i))
  exact ((measurable_gammaGLMPDF ν c).comp (measurable_const.div hexp)).div hexp

/-- Borel measurability of `gammaGLMLikelihood`. -/
@[fun_prop]
theorem measurable_gammaGLMLikelihood {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) :
    Measurable (gammaGLMLikelihood ν c x y) := by
  have heq : gammaGLMLikelihood ν c x y = gammaGLMLikelihoodOn ν c x y Finset.univ := rfl
  rw [heq]
  exact measurable_gammaGLMLikelihoodOn ν c x y Finset.univ

/-- Strict positivity of `gammaGLMLikelihoodOn` for `ν > 0`, `c > 0`, and positive responses on
`s`. -/
theorem gammaGLMLikelihoodOn_pos {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (x : Fin n → Fin p → ℝ) {y : Fin n → ℝ} {s : Finset (Fin n)} (hy : ∀ i ∈ s, 0 < y i)
    (β : Fin p → ℝ) :
    0 < gammaGLMLikelihoodOn ν c x y s β := by
  rw [gammaGLMLikelihoodOn_def]
  exact Finset.prod_pos fun i hi ↦
    div_pos (gammaGLMPDF_pos hν hc (div_pos (hy i hi) (Real.exp_pos _))) (Real.exp_pos _)

/-- Nonnegativity of `gammaGLMLikelihoodOn` for `ν > 0` and `c > 0`. -/
theorem gammaGLMLikelihoodOn_nonneg {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (s : Finset (Fin n)) (β : Fin p → ℝ) :
    0 ≤ gammaGLMLikelihoodOn ν c x y s β := by
  rw [gammaGLMLikelihoodOn_def]
  exact Finset.prod_nonneg fun i _ ↦
    div_nonneg (gammaGLMPDF_nonneg hν hc _) (Real.exp_pos _).le

/-- Uniform mode upper bound on `gammaGLMLikelihoodOn` for `ν > 0`, `c > 0`, and positive
responses on `s`. -/
theorem gammaGLMLikelihoodOn_le_mode_prod {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    (x : Fin n → Fin p → ℝ) {y : Fin n → ℝ} {s : Finset (Fin n)} (hy : ∀ i ∈ s, 0 < y i)
    (β : Fin p → ℝ) :
    gammaGLMLikelihoodOn ν c x y s β ≤
      ∏ i ∈ s, (Real.exp (-1) * ν) ^ ν / (y i * Real.Gamma ν) := by
  rw [gammaGLMLikelihoodOn_def]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ div_nonneg (gammaGLMPDF_nonneg hν hc _) (Real.exp_pos _).le)
    (fun i hi ↦ gammaGLMPDF_scale_le hν hc (hy i hi) (Real.exp_pos _))

private lemma integral_pos_of_integrable_pos_on_prior {p : ℕ} {π g : (Fin p → ℝ) → ℝ}
    (hπ : IsSubExponentialPriorGLM π) (hg_int : Integrable fun β ↦ π β * g β)
    (hg_pos : ∀ β, 0 < g β) :
    0 < ∫ β : Fin p → ℝ, π β * g β := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun β ↦ mul_nonneg (hπ.nonneg β) (hg_pos β).le) hg_int]
  have hsupp : Function.support (fun β ↦ π β * g β) = Function.support π := by
    ext β
    simp [(hg_pos β).ne']
  rw [hsupp, ← integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hπ.nonneg) hπ.integrable,
    hπ.integral_eq_one]
  exact zero_lt_one

/-- Integrability of the unnormalized non-outlier posterior density
`β ↦ π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β`. -/
theorem integrable_gammaGLMLimitUnnormPosterior {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Integrable fun β : Fin p → ℝ ↦
      π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β := by
  set M : ℝ := ∏ i ∈ gammaGLMNonOutlierSet k,
    (Real.exp (-1) * ν) ^ ν / ((k i).obs 1 * Real.Gamma ν)
  refine (hπ.integrable.mul_const M).mono'
    (hπ.measurable.mul (measurable_gammaGLMLikelihoodOn _ _ _ _ _)).aestronglyMeasurable
    (ae_of_all _ fun β ↦ ?_)
  have hnn : 0 ≤ π β *
      gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β :=
    mul_nonneg (hπ.nonneg β) (gammaGLMLikelihoodOn_nonneg hν hc _ _ _ β)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left
    (gammaGLMLikelihoodOn_le_mode_prod hν hc x (fun i _ ↦ (k i).obs_pos (hk i) zero_lt_one) β)
    (hπ.nonneg β)

/-- Explicit mode upper bound for the limiting non-outlier marginal `m(y_{O^c})`. -/
theorem gammaGLMLimitMarginal_le {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    gammaGLMLimitMarginal ν c π x k ≤
      ∏ i ∈ gammaGLMNonOutlierSet k,
        (Real.exp (-1) * ν) ^ ν / ((k i).obs 1 * Real.Gamma ν) := by
  set M : ℝ := ∏ i ∈ gammaGLMNonOutlierSet k,
    (Real.exp (-1) * ν) ^ ν / ((k i).obs 1 * Real.Gamma ν)
  rw [gammaGLMLimitMarginal_def]
  calc
    (∫ β : Fin p → ℝ,
        π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β)
        ≤ ∫ β : Fin p → ℝ, π β * M :=
          integral_mono (integrable_gammaGLMLimitUnnormPosterior hν hc hπ x hk)
            (hπ.integrable.mul_const M) fun β ↦
              mul_le_mul_of_nonneg_left
                (gammaGLMLikelihoodOn_le_mode_prod hν hc x
                  (fun i _ ↦ (k i).obs_pos (hk i) zero_lt_one) β)
                (hπ.nonneg β)
    _ = (∫ β : Fin p → ℝ, π β) * M := integral_mul_const M π
    _ = M := by rw [hπ.integral_eq_one, one_mul]

/-- Strict positivity of the limiting non-outlier marginal `m(y_{O^c}) > 0`. -/
theorem gammaGLMLimitMarginal_pos {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    0 < gammaGLMLimitMarginal ν c π x k := by
  rw [gammaGLMLimitMarginal_def]
  exact integral_pos_of_integrable_pos_on_prior hπ
    (integrable_gammaGLMLimitUnnormPosterior hν hc hπ x hk)
    (gammaGLMLikelihoodOn_pos hν hc x fun i _ ↦ (k i).obs_pos (hk i) zero_lt_one)

/-- Integrability of the unnormalized finite-sample posterior density
`β ↦ π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β` for every `ω > 0`. -/
theorem integrable_gammaGLMUnnormPosterior {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω) :
    Integrable fun β : Fin p → ℝ ↦
      π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β := by
  set M : ℝ := ∏ i : Fin n, (Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)
  refine (hπ.integrable.mul_const M).mono'
    (hπ.measurable.mul (measurable_gammaGLMLikelihood _ _ _ _)).aestronglyMeasurable
    (ae_of_all _ fun β ↦ ?_)
  simp only [← gammaGLMLikelihoodOn_univ]
  have hnn : 0 ≤ π β * gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs ω) Finset.univ β :=
    mul_nonneg (hπ.nonneg β) (gammaGLMLikelihoodOn_nonneg hν hc _ _ _ β)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left
    (gammaGLMLikelihoodOn_le_mode_prod hν hc x (fun i _ ↦ (k i).obs_pos (hk i) hω) β)
    (hπ.nonneg β)

/-- Explicit mode upper bound for the finite-sample marginal `m_ω(y)` at `ω > 0`. -/
theorem gammaGLMMarginal_le {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω) :
    gammaGLMMarginal ν c π x k ω ≤
      ∏ i : Fin n, (Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν) := by
  set M : ℝ := ∏ i : Fin n, (Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)
  rw [gammaGLMMarginal_def]
  calc
    (∫ β : Fin p → ℝ, π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β)
        ≤ ∫ β : Fin p → ℝ, π β * M :=
          integral_mono (integrable_gammaGLMUnnormPosterior hν hc hπ x hk hω)
            (hπ.integrable.mul_const M) fun β ↦ by
              rw [← gammaGLMLikelihoodOn_univ]
              exact mul_le_mul_of_nonneg_left
                (gammaGLMLikelihoodOn_le_mode_prod hν hc x (fun i _ ↦ (k i).obs_pos (hk i) hω) β)
                (hπ.nonneg β)
    _ = (∫ β : Fin p → ℝ, π β) * M := integral_mul_const M π
    _ = M := by rw [hπ.integral_eq_one, one_mul]

/-- Strict positivity of the finite-sample marginal `m_ω(y) > 0` for every `ω > 0`. -/
theorem gammaGLMMarginal_pos {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω) :
    0 < gammaGLMMarginal ν c π x k ω := by
  rw [gammaGLMMarginal_def]
  refine integral_pos_of_integrable_pos_on_prior hπ
    (integrable_gammaGLMUnnormPosterior hν hc hπ x hk hω) fun β ↦ ?_
  rw [← gammaGLMLikelihoodOn_univ]
  exact gammaGLMLikelihoodOn_pos hν hc x (fun i _ ↦ (k i).obs_pos (hk i) hω) β

/-- Nonnegativity of `gammaGLMLimitPosteriorDensity`. -/
theorem gammaGLMLimitPosteriorDensity_nonneg {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) (β : Fin p → ℝ) :
    0 ≤ gammaGLMLimitPosteriorDensity ν c π x k β := by
  rw [gammaGLMLimitPosteriorDensity_def]
  exact div_nonneg
    (mul_nonneg (hπ.nonneg β) (gammaGLMLikelihoodOn_nonneg hν hc _ _ _ β))
    (gammaGLMLimitMarginal_pos hν hc hπ x hk).le

/-- Integrability of `gammaGLMLimitPosteriorDensity`. -/
theorem integrable_gammaGLMLimitPosteriorDensity {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Integrable (gammaGLMLimitPosteriorDensity ν c π x k) :=
  (integrable_gammaGLMLimitUnnormPosterior hν hc hπ x hk).div_const _

/-- Normalization `∫ gammaGLMLimitPosteriorDensity = 1`. -/
theorem integral_gammaGLMLimitPosteriorDensity_eq_one {n p : ℕ} {ν c : ℝ} (hν : 0 < ν)
    (hc : 0 < c) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    ∫ β : Fin p → ℝ, gammaGLMLimitPosteriorDensity ν c π x k β = 1 := by
  simp only [gammaGLMLimitPosteriorDensity_def]
  rw [integral_div, ← gammaGLMLimitMarginal_def,
    div_self (gammaGLMLimitMarginal_pos hν hc hπ x hk).ne']

/-- Nonnegativity of `gammaGLMPosteriorDensity` for `ω > 0`. -/
theorem gammaGLMPosteriorDensity_nonneg {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω)
    (β : Fin p → ℝ) :
    0 ≤ gammaGLMPosteriorDensity ν c π x k ω β := by
  rw [gammaGLMPosteriorDensity_def, ← gammaGLMLikelihoodOn_univ]
  exact div_nonneg
    (mul_nonneg (hπ.nonneg β) (gammaGLMLikelihoodOn_nonneg hν hc _ _ _ β))
    (gammaGLMMarginal_pos hν hc hπ x hk hω).le

/-- Integrability of `gammaGLMPosteriorDensity` for `ω > 0`. -/
theorem integrable_gammaGLMPosteriorDensity {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω) :
    Integrable (gammaGLMPosteriorDensity ν c π x k ω) :=
  (integrable_gammaGLMUnnormPosterior hν hc hπ x hk hω).div_const _

/-- Normalization `∫ gammaGLMPosteriorDensity = 1` for `ω > 0`. -/
theorem integral_gammaGLMPosteriorDensity_eq_one {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) {ω : ℝ} (hω : 0 < ω) :
    ∫ β : Fin p → ℝ, gammaGLMPosteriorDensity ν c π x k ω β = 1 := by
  simp only [gammaGLMPosteriorDensity_def]
  rw [integral_div, ← gammaGLMMarginal_def, div_self (gammaGLMMarginal_pos hν hc hπ x hk hω).ne']

/-- `gammaGLMLimitPosteriorMeasure` is a probability measure on `Fin p → ℝ`. -/
theorem isProbabilityMeasure_gammaGLMLimitPosteriorMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν)
    (hc : 0 < c) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    IsProbabilityMeasure (gammaGLMLimitPosteriorMeasure ν c π x k) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (integrable_gammaGLMLimitPosteriorDensity hν hc hπ x hk)
    (ae_of_all _ (gammaGLMLimitPosteriorDensity_nonneg hν hc hπ x hk))
    (integral_gammaGLMLimitPosteriorDensity_eq_one hν hc hπ x hk)

/-- For every `ω > 0`, `gammaGLMPosteriorMeasure` is a probability measure on `Fin p → ℝ`. -/
theorem isProbabilityMeasure_gammaGLMPosteriorMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν)
    (hc : 0 < c) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid)
    {ω : ℝ} (hω : 0 < ω) :
    IsProbabilityMeasure (gammaGLMPosteriorMeasure ν c π x k ω) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (integrable_gammaGLMPosteriorDensity hν hc hπ x hk hω)
    (ae_of_all _ (gammaGLMPosteriorDensity_nonneg hν hc hπ x hk hω))
    (integral_gammaGLMPosteriorDensity_eq_one hν hc hπ x hk hω)

/-- Bundled `ProbabilityMeasure (Fin p → ℝ)` for the finite-sample posterior at `ω > 0`. -/
def gammaGLMPosteriorProbMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) (ω : ℝ) (hω : 0 < ω) :
    ProbabilityMeasure (Fin p → ℝ) :=
  ⟨gammaGLMPosteriorMeasure ν c π x k ω,
    isProbabilityMeasure_gammaGLMPosteriorMeasure hν hc hπ x hk hω⟩

/-- Coercion of `gammaGLMPosteriorProbMeasure` to `Measure (Fin p → ℝ)`. -/
@[simp]
theorem coe_gammaGLMPosteriorProbMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) (ω : ℝ) (hω : 0 < ω) :
    (gammaGLMPosteriorProbMeasure hν hc hπ x hk ω hω : Measure (Fin p → ℝ)) =
      gammaGLMPosteriorMeasure ν c π x k ω := rfl

/-- Bundled `ProbabilityMeasure (Fin p → ℝ)` for the limiting non-outlier posterior. -/
def gammaGLMLimitPosteriorProbMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    ProbabilityMeasure (Fin p → ℝ) :=
  ⟨gammaGLMLimitPosteriorMeasure ν c π x k,
    isProbabilityMeasure_gammaGLMLimitPosteriorMeasure hν hc hπ x hk⟩

/-- Coercion of `gammaGLMLimitPosteriorProbMeasure` to `Measure (Fin p → ℝ)`. -/
@[simp]
theorem coe_gammaGLMLimitPosteriorProbMeasure {n p : ℕ} {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    (gammaGLMLimitPosteriorProbMeasure hν hc hπ x hk : Measure (Fin p → ℝ)) =
      gammaGLMLimitPosteriorMeasure ν c π x k := rfl

/-! ### 5. Standard Gaussian product prior instantiation -/

/-- Product standard Gaussian prior density `β ↦ ∏ j, gaussianPDFReal 0 1 (β j)` on
`Fin p → ℝ`. -/
def gaussianProductPriorGLM (p : ℕ) (β : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, gaussianPDFReal 0 1 (β j)

/-- Unfolding identity for `ProbabilityTheory.gaussianProductPriorGLM`. -/
theorem gaussianProductPriorGLM_def (p : ℕ) (β : Fin p → ℝ) :
    gaussianProductPriorGLM p β = ∏ j : Fin p, gaussianPDFReal 0 1 (β j) := rfl

private lemma priorMeasureGLM_gaussianProductPriorGLM_eq_pi (p : ℕ) :
    priorMeasureGLM (gaussianProductPriorGLM p) =
      Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1) := by
  have h1 : ∀ _ : Fin p, gaussianReal 0 1 =
      (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    fun _ ↦ gaussianReal_of_var_ne_zero 0 one_ne_zero
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [priorMeasureGLM_def, withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_eq : ∀ β : Fin p → ℝ, (Set.univ.pi s).indicator
      (fun u ↦ ENNReal.ofReal (gaussianProductPriorGLM p u)) β =
      ∏ j : Fin p, (s j).indicator (gaussianPDF 0 1) (β j) := fun β ↦ by
    by_cases hβ : β ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hβ, gaussianProductPriorGLM_def,
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ gaussianPDFReal_nonneg 0 1 (β j))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hβ j (Set.mem_univ j)), gaussianPDF]
    · rw [Set.indicator_of_notMem hβ]
      simp only [Set.mem_univ_pi, not_forall] at hβ
      obtain ⟨j₀, hj₀⟩ := hβ
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  have hlhs : ∫⁻ β : Fin p → ℝ in Set.univ.pi s, ENNReal.ofReal (gaussianProductPriorGLM p β) =
      ∫⁻ β : Fin p → ℝ, (Set.univ.pi s).indicator
        (fun u ↦ ENNReal.ofReal (gaussianProductPriorGLM p u)) β :=
    (lintegral_indicator (MeasurableSet.univ_pi hs) _).symm
  rw [hlhs, lintegral_congr hprod_eq]
  have hf_int : ∀ j : Fin p, Integrable
      (fun x : ℝ ↦ ((s j).indicator (gaussianPDFReal 0 1) x)) (volume : Measure ℝ) :=
    fun j ↦ (integrable_gaussianPDFReal 0 1).indicator (hs j)
  have hf_nn : ∀ j : Fin p, ∀ x : ℝ, 0 ≤ (s j).indicator (gaussianPDFReal 0 1) x :=
    fun _ x ↦ Set.indicator_nonneg (fun u _ ↦ gaussianPDFReal_nonneg 0 1 u) x
  have hprod_int : Integrable
      (fun β : Fin p → ℝ ↦ ∏ j : Fin p, (s j).indicator (gaussianPDFReal 0 1) (β j))
      (volume : Measure (Fin p → ℝ)) :=
    MeasureTheory.Integrable.fintype_prod hf_int
  have hprod_nn : 0 ≤ᵐ[volume]
      (fun β : Fin p → ℝ ↦ ∏ j : Fin p, (s j).indicator (gaussianPDFReal 0 1) (β j)) :=
    ae_of_all _ fun β ↦ Finset.prod_nonneg fun j _ ↦ hf_nn j (β j)
  have hind_ofReal : ∀ β : Fin p → ℝ,
      (∏ j : Fin p, (s j).indicator (gaussianPDF 0 1) (β j)) =
      ENNReal.ofReal (∏ j : Fin p, (s j).indicator (gaussianPDFReal 0 1) (β j)) := fun β ↦ by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hf_nn j (β j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : β j ∈ s j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, gaussianPDF]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, ENNReal.ofReal_zero]
  rw [lintegral_congr hind_ofReal, ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn,
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg
      (fun j _ ↦ integral_nonneg (hf_nn j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf_int j) (ae_of_all _ (hf_nn j)),
    h1 j, withDensity_apply _ (hs j), ← lintegral_indicator (hs j)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s j
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, gaussianPDF]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]

private lemma memOrliczPsi_one_id_gaussianReal :
    MemOrliczPsi 1 (id : ℝ → ℝ) (gaussianReal 0 1) := by
  refine (memOrliczPsi_one_iff_exists_integrable_rpow_abs aemeasurable_id.aestronglyMeasurable).mpr
    ⟨Real.exp 1, Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-1 : ℝ) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  refine (h1.add h2).mono'
    ((Real.continuous_const_rpow (Real.exp_pos 1).ne').comp continuous_abs).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Pi.add_apply, one_mul, neg_one_mul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos 1).le _),
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]
    linarith [Real.exp_pos x]

/-- For every dimension `p : ℕ`, the standard Gaussian product density `gaussianProductPriorGLM p`
satisfies `IsSubExponentialPriorGLM`. -/
theorem isSubExponentialPriorGLM_gaussianProductPriorGLM (p : ℕ) :
    IsSubExponentialPriorGLM (gaussianProductPriorGLM p) := by
  have hmeas : Measurable (gaussianProductPriorGLM p) := by
    simp only [funext (gaussianProductPriorGLM_def p)]
    exact Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)
  have hnn : ∀ β : Fin p → ℝ, 0 ≤ gaussianProductPriorGLM p β :=
    fun β ↦ Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg 0 1 (β j)
  have hint1 : ∫ β : Fin p → ℝ, gaussianProductPriorGLM p β = 1 := by
    simp only [gaussianProductPriorGLM_def]
    rw [integral_fintype_prod_volume_eq_prod]
    simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hpi : (volume : Measure (Fin p → ℝ)).withDensity
      (fun β ↦ ENNReal.ofReal (gaussianProductPriorGLM p β)) =
      Measure.pi (fun _ : Fin p ↦ gaussianReal 0 1) :=
    priorMeasureGLM_gaussianProductPriorGLM_eq_pi p
  refine ⟨hmeas, hnn, hint1, ?_, fun j ↦ ?_⟩
  · rw [hpi]
    simpa using iIndepFun_pi (μ := fun _ : Fin p ↦ gaussianReal 0 1)
      (X := fun _ : Fin p ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  · rw [hpi]
    have hmp := measurePreserving_eval (fun _ : Fin p ↦ gaussianReal 0 1) j
    refine (memOrliczPsi_one_iff_exists_integrable_rpow_abs
      (measurable_pi_apply j).aestronglyMeasurable).mpr ?_
    obtain ⟨κ, hκ, hint⟩ := (memOrliczPsi_one_iff_exists_integrable_rpow_abs
      aemeasurable_id.aestronglyMeasurable).mp memOrliczPsi_one_id_gaussianReal
    refine ⟨κ, hκ, ?_⟩
    simpa [Function.comp_def] using hmp.integrable_comp_of_integrable hint

end Papers.arxiv_2501_06349

end
