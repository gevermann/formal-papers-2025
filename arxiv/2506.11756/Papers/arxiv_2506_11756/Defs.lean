module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Integration

/-!
# Linear Structural Causal Models, Multi-Domain Invariance, and Moment Assumptions

Core definitions for Kivva, Akbari, Salehkaleybar, and Kiyavash, *Causal Effect Identification in
Heterogeneous Environments from Higher-Order Moments* (`arXiv:2506.11756v1`).

## Main declarations

- `Papers.arxiv_2506_11756.LinearDAGSCM`, `Papers.arxiv_2506_11756.LinearDAGSCM.doIntervene`:
  general linear structural causal model on a finite directed acyclic graph (`Digraph`),
  formalizing Assumption 1 (`ass:linear SCM`) and `do` interventions.
- `Papers.arxiv_2506_11756.HasFiniteMoments`,
  `Papers.arxiv_2506_11756.HasAnalyticMomentSeries`,
  `Papers.arxiv_2506_11756.HasNonGaussianMoment`: Assumptions 3–4 (`ass:finite moments`,
  `ass:distribution via moments`) and the non-Gaussian cumulant-moment criterion.
- `Papers.arxiv_2506_11756.confDigraph`, `Papers.arxiv_2506_11756.ConfLinearSCM`: the
  three-variable confounding DAG (Figure 1) and linear SCM (Equation 1) with treatment `T`,
  outcome `Y`, and latent confounder `U`.
- `Papers.arxiv_2506_11756.ModelFactor`,
  `Papers.arxiv_2506_11756.nonInvariantFactors`,
  `Papers.arxiv_2506_11756.IdentifiableInClass`: non-invariance set $\mathcal{F}$ and
  observational identifiability (Definition 1).
- `Papers.arxiv_2506_11756.CovariateLinearSCM`: linear SCM with observed covariates
  (Figure 2) and linear residualization reducing it to `ConfLinearSCM`.

## Source correspondence

- `uai2025.tex`: Section 2 (`ass:linear SCM`–`ass:distribution via
  moments`, Definition 1) and Section 3 (Figure 1, Equation 1, Figure 2).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_11756

universe u v

/-! ### Moment regularity and non-Gaussianity predicates -/

section MomentPredicates

/-- A real random variable `X` has finite moments of every natural order under `P`
(Assumption 3). -/
def HasFiniteMoments {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, Integrable (fun ω ↦ X ω ^ n) P

/-- Definitional expansion of `HasFiniteMoments`. -/
theorem hasFiniteMoments_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    HasFiniteMoments X P = ∀ n : ℕ, Integrable (fun ω ↦ X ω ^ n) P := by rfl

/-- Equivalence unfolding `HasFiniteMoments`. -/
@[simp] theorem hasFiniteMoments_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) : HasFiniteMoments X P ↔ ∀ n : ℕ, Integrable (fun ω ↦ X ω ^ n) P := by
  rfl

/-- Exponential moment power series $\sum_k \mathbb{E}[X^k] r^k / k!$ converges for all
`0 < r < s` for some `s > 0` (Assumption 4). -/
def HasAnalyticMomentSeries {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r < s →
    Summable (fun k : ℕ ↦ (∫ ω, X ω ^ k ∂P) * r ^ k / (k.factorial : ℝ))

/-- Definitional expansion of `HasAnalyticMomentSeries`. -/
theorem hasAnalyticMomentSeries_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) :
    HasAnalyticMomentSeries X P =
      (∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r < s →
        Summable (fun k : ℕ ↦ (∫ ω, X ω ^ k ∂P) * r ^ k / (k.factorial : ℝ))) := by rfl

/-- Equivalence unfolding `HasAnalyticMomentSeries`. -/
@[simp] theorem hasAnalyticMomentSeries_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) :
    HasAnalyticMomentSeries X P ↔
      ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → r < s →
        Summable (fun k : ℕ ↦ (∫ ω, X ω ^ k ∂P) * r ^ k / (k.factorial : ℝ)) := by
  rfl

/-- Non-Gaussianity witness at order `n ≥ 3`: the `n`-th moment deviates from the Gaussian
moment recursion `(n - 1) * E[X^(n-2)] * E[X^2]`. -/
def HasNonGaussianMomentAt {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) : Prop :=
  3 ≤ n ∧ ∫ ω, X ω ^ n ∂P ≠ ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P)

/-- Definitional expansion of `HasNonGaussianMomentAt`. -/
theorem hasNonGaussianMomentAt_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) :
    HasNonGaussianMomentAt X P n =
      (3 ≤ n ∧
        ∫ ω, X ω ^ n ∂P ≠ ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P)) := by rfl

/-- Equivalence unfolding `HasNonGaussianMomentAt`. -/
@[simp] theorem hasNonGaussianMomentAt_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) (n : ℕ) :
    HasNonGaussianMomentAt X P n ↔
      3 ≤ n ∧
        ∫ ω, X ω ^ n ∂P ≠ ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
  rfl

/-- Existence of some order `n ≥ 3` witnessing non-Gaussianity via moments. -/
def HasNonGaussianMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ n : ℕ, HasNonGaussianMomentAt X P n

/-- Definitional expansion of `HasNonGaussianMoment`. -/
theorem hasNonGaussianMoment_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    HasNonGaussianMoment X P = ∃ n : ℕ, HasNonGaussianMomentAt X P n := by rfl

/-- Equivalence unfolding `HasNonGaussianMoment`. -/
@[simp] theorem hasNonGaussianMoment_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) : HasNonGaussianMoment X P ↔ ∃ n : ℕ, HasNonGaussianMomentAt X P n := by
  rfl

/-- For any mean-zero random variable on a probability space, requiring `3 ≤ n` in
`HasNonGaussianMoment` is equivalent to requiring `1 ≤ n`, because the equality holds
automatically at `n = 1` and `n = 2`. -/
theorem hasNonGaussianMoment_iff_exists_one_le {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (hmean : ∫ ω, X ω ∂P = 0) :
    HasNonGaussianMoment X P ↔
      ∃ n : ℕ, 1 ≤ n ∧
        ∫ ω, X ω ^ n ∂P ≠ ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
  constructor
  · rintro ⟨n, hn3, hne⟩
    exact ⟨n, by omega, hne⟩
  · rintro ⟨n, hn1, hne⟩
    rcases lt_or_ge n 3 with hnlt | hn3
    · have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl
      · exfalso
        apply hne
        simp [hmean]
      · exfalso
        apply hne
        norm_num
    · exact ⟨n, hn3, hne⟩

end MomentPredicates

/-! ### General linear SCM on a DAG (Assumption 1) and the 3-node confounding DAG -/

section GeneralLinearSCM

/-- A general linear structural causal model over a finite directed acyclic graph `G`
(Assumption 1): each vertex variable satisfies `var v = ∑ w ∈ Pa(v), coeff w v * var w + noise v`
with jointly independent mean-zero finite-moment exogenous noises. -/
structure LinearDAGSCM {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] where
  /-- Sample space. -/
  Ω : Type*
  /-- Measurable structure on the sample space. -/
  measΩ : MeasurableSpace Ω
  /-- Ambient probability measure. -/
  P : Measure Ω
  /-- Probability measure proof. -/
  probP : IsProbabilityMeasure P
  /-- Structural causal coefficients along edges `w → v`. -/
  coeff : V → V → ℝ
  /-- Exogenous noise variable at each vertex. -/
  noise : V → Ω → ℝ
  /-- Observables (endogenous variables) at each vertex. -/
  var : V → Ω → ℝ
  /-- Measurability of exogenous noises. -/
  meas_noise : ∀ v, Measurable (noise v)
  /-- Joint independence of exogenous noises. -/
  indep_noise : iIndepFun noise P
  /-- Zero mean of exogenous noises. -/
  mean_noise : ∀ v, ∫ ω, noise v ω ∂P = 0
  /-- Linear structural equations over parents in `G`. -/
  eq_linear : ∀ v ω, var v ω =
    (∑ w ∈ Finset.univ.filter (fun u ↦ G.Adj u v), coeff w v * var w ω) + noise v ω

/-- Scoped measurable space instance for a `LinearDAGSCM`. -/
scoped instance instMeasurableSpaceLinearDAGSCM {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (M : LinearDAGSCM G) : MeasurableSpace M.Ω :=
  M.measΩ

/-- Scoped probability measure instance for a `LinearDAGSCM`. -/
scoped instance instIsProbabilityMeasureLinearDAGSCM {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (M : LinearDAGSCM G) : IsProbabilityMeasure M.P :=
  M.probP

/-- The three-variable confounding DAG on `Fin 3` (`0 = U`, `1 = T`, `2 = Y`) with directed
edges `0 → 1`, `0 → 2`, and `1 → 2` (Figure 1). -/
def confDigraph : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩

/-- Definitional equation for `confDigraph`. -/
theorem confDigraph_def :
    confDigraph = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩ := by rfl

/-- Adjacency characterization of `confDigraph`. -/
@[simp] theorem confDigraph_adj (u v : Fin 3) :
    confDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  rw [confDigraph_def]

/-- Decidability instance for adjacency in `confDigraph`. -/
scoped instance instDecidableRelConfDigraphAdj : DecidableRel confDigraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) (confDigraph_adj u v).symm

/-- `confDigraph` is acyclic. -/
theorem confDigraph_isAcyclic : confDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v huv ↦ ?_⟩
  rw [confDigraph_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end GeneralLinearSCM

/-! ### Three-variable confounding linear SCM (Equation 1) -/

section ConfSCM

/-- A single-domain linear structural causal model compatible with the confounding DAG of
Figure 1 (`confDigraph`, Equation 1):
- `U = εu`,
- `T = α * U + εt`,
- `Y = β * T + γ * U + εy`,
with jointly independent, mean-zero, non-degenerate (`E[εu^2] > 0`, `E[εt^2] > 0`) exogenous
noises satisfying Assumptions 3 and 4. -/
structure ConfLinearSCM where
  /-- Sample space. -/
  Ω : Type u
  /-- Measurable space instance on `Ω`. -/
  measΩ : MeasurableSpace Ω
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  probP : IsProbabilityMeasure P
  /-- Exogenous noise of the latent confounder `U`. -/
  εu : Ω → ℝ
  /-- Exogenous noise of the treatment `T`. -/
  εt : Ω → ℝ
  /-- Exogenous noise of the outcome `Y`. -/
  εy : Ω → ℝ
  /-- Measurability of `εu`. -/
  meas_εu : Measurable εu
  /-- Measurability of `εt`. -/
  meas_εt : Measurable εt
  /-- Measurability of `εy`. -/
  meas_εy : Measurable εy
  /-- Joint independence of `(εu, εt, εy)`. -/
  indep : iIndepFun ![εu, εt, εy] P
  /-- Zero mean of `εu`. -/
  mean_εu : ∫ ω, εu ω ∂P = 0
  /-- Zero mean of `εt`. -/
  mean_εt : ∫ ω, εt ω ∂P = 0
  /-- Zero mean of `εy`. -/
  mean_εy : ∫ ω, εy ω ∂P = 0
  /-- Positive second moment of `εu`. -/
  var_pos_εu : 0 < ∫ ω, εu ω ^ 2 ∂P
  /-- Positive second moment of `εt`. -/
  var_pos_εt : 0 < ∫ ω, εt ω ^ 2 ∂P
  /-- Finite moments of all orders for `εu` (Assumption 3). -/
  finiteMoments_εu : HasFiniteMoments εu P
  /-- Finite moments of all orders for `εt` (Assumption 3). -/
  finiteMoments_εt : HasFiniteMoments εt P
  /-- Finite moments of all orders for `εy` (Assumption 3). -/
  finiteMoments_εy : HasFiniteMoments εy P
  /-- Moment-generating series convergence for `εu` (Assumption 4). -/
  analytic_εu : HasAnalyticMomentSeries εu P
  /-- Moment-generating series convergence for `εt` (Assumption 4). -/
  analytic_εt : HasAnalyticMomentSeries εt P
  /-- Moment-generating series convergence for `εy` (Assumption 4). -/
  analytic_εy : HasAnalyticMomentSeries εy P
  /-- Direct causal effect of `U` on `T`. -/
  α : ℝ
  /-- Direct causal effect of `T` on `Y` (the target treatment effect). -/
  β : ℝ
  /-- Direct causal effect of `U` on `Y`. -/
  γ : ℝ

/-- Scoped measurable space instance for a `ConfLinearSCM`. -/
scoped instance instMeasurableSpaceConfLinearSCM (M : ConfLinearSCM.{u}) :
    MeasurableSpace M.Ω := M.measΩ

/-- Scoped probability measure instance for a `ConfLinearSCM`. -/
scoped instance instIsProbabilityMeasureConfLinearSCM (M : ConfLinearSCM.{u}) :
    IsProbabilityMeasure M.P := M.probP

namespace ConfLinearSCM

/-- Latent confounder random variable `U = εu`. -/
def U (M : ConfLinearSCM.{u}) : M.Ω → ℝ := M.εu

/-- Definitional equation for `U`. -/
theorem U_def (M : ConfLinearSCM.{u}) : M.U = M.εu := by rfl

/-- Pointwise evaluation of `U`. -/
@[simp] theorem U_apply (M : ConfLinearSCM.{u}) (ω : M.Ω) : M.U ω = M.εu ω := by rfl

/-- Treatment variable `T = α * εu + εt`. -/
def T (M : ConfLinearSCM.{u}) : M.Ω → ℝ := fun ω ↦ M.α * M.εu ω + M.εt ω

/-- Definitional equation for `T`. -/
theorem T_def (M : ConfLinearSCM.{u}) : M.T = fun ω ↦ M.α * M.εu ω + M.εt ω := by rfl

/-- Pointwise evaluation of `T`. -/
@[simp] theorem T_apply (M : ConfLinearSCM.{u}) (ω : M.Ω) :
    M.T ω = M.α * M.εu ω + M.εt ω := by rfl

/-- Outcome variable `Y = β * T + γ * εu + εy`. -/
def Y (M : ConfLinearSCM.{u}) : M.Ω → ℝ := fun ω ↦ M.β * M.T ω + M.γ * M.εu ω + M.εy ω

/-- Definitional equation for `Y`. -/
theorem Y_def (M : ConfLinearSCM.{u}) :
    M.Y = fun ω ↦ M.β * M.T ω + M.γ * M.εu ω + M.εy ω := by rfl

/-- Pointwise evaluation of `Y`. -/
@[simp] theorem Y_apply (M : ConfLinearSCM.{u}) (ω : M.Ω) :
    M.Y ω = M.β * M.T ω + M.γ * M.εu ω + M.εy ω := by rfl

/-- Reduced-form expansion of `Y` in terms of exogenous noises. -/
theorem Y_eq_noise (M : ConfLinearSCM.{u}) (ω : M.Ω) :
    M.Y ω = (M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + M.εy ω := by
  simp only [Y_apply, T_apply]
  ring

/-- Measurability of `T`. -/
theorem measurable_T (M : ConfLinearSCM.{u}) : Measurable M.T := by
  rw [T_def]
  exact (measurable_const.mul M.meas_εu).add M.meas_εt

/-- Measurability of `Y`. -/
theorem measurable_Y (M : ConfLinearSCM.{u}) : Measurable M.Y := by
  rw [Y_def]
  exact ((measurable_const.mul M.measurable_T).add
    (measurable_const.mul M.meas_εu)).add M.meas_εy

/-- Joint observational law of `(T, Y)` on `ℝ × ℝ`. -/
noncomputable def obsDist (M : ConfLinearSCM.{u}) : Measure (ℝ × ℝ) :=
  M.P.map (fun ω ↦ (M.T ω, M.Y ω))

/-- Definitional equation for `obsDist`. -/
theorem obsDist_def (M : ConfLinearSCM.{u}) :
    M.obsDist = M.P.map (fun ω ↦ (M.T ω, M.Y ω)) := by rfl

/-- `obsDist` is a probability measure. -/
instance instIsProbabilityMeasureObsDist (M : ConfLinearSCM.{u}) :
    IsProbabilityMeasure M.obsDist := by
  rw [obsDist_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (M.measurable_T.prodMk M.measurable_Y).aemeasurable).mpr M.probP

/-- Marginal observational law of `T` equals the first projection of `obsDist`. -/
theorem obsDist_map_fst (M : ConfLinearSCM.{u}) : M.obsDist.map Prod.fst = M.P.map M.T := by
  rw [obsDist_def, Measure.map_map measurable_fst (M.measurable_T.prodMk M.measurable_Y)]
  rfl

/-- Marginal observational law of `Y` equals the second projection of `obsDist`. -/
theorem obsDist_map_snd (M : ConfLinearSCM.{u}) : M.obsDist.map Prod.snd = M.P.map M.Y := by
  rw [obsDist_def, Measure.map_map measurable_snd (M.measurable_T.prodMk M.measurable_Y)]
  rfl

/-- Interventional outcome under `do(T = t)`: replaces the structural equation for `T` with
the constant `t`, giving `Y_{do(T=t)} = β * t + γ * εu + εy`. -/
def doTreat (M : ConfLinearSCM.{u}) (t : ℝ) : M.Ω → ℝ :=
  fun ω ↦ M.β * t + M.γ * M.εu ω + M.εy ω

/-- Definitional equation for `doTreat`. -/
theorem doTreat_def (M : ConfLinearSCM.{u}) (t : ℝ) :
    M.doTreat t = fun ω ↦ M.β * t + M.γ * M.εu ω + M.εy ω := by rfl

/-- Pointwise evaluation of `doTreat`. -/
@[simp] theorem doTreat_apply (M : ConfLinearSCM.{u}) (t : ℝ) (ω : M.Ω) :
    M.doTreat t ω = M.β * t + M.γ * M.εu ω + M.εy ω := by rfl

/-- Integrability of `εu`. -/
theorem integrable_εu (M : ConfLinearSCM.{u}) : Integrable M.εu M.P := by
  simpa using (M.finiteMoments_εu 1)

/-- Integrability of `εt`. -/
theorem integrable_εt (M : ConfLinearSCM.{u}) : Integrable M.εt M.P := by
  simpa using (M.finiteMoments_εt 1)

/-- Integrability of `εy`. -/
theorem integrable_εy (M : ConfLinearSCM.{u}) : Integrable M.εy M.P := by
  simpa using (M.finiteMoments_εy 1)

/-- Square-integrability (`MemLp 2`) of `εu`. -/
theorem memLp_εu (M : ConfLinearSCM.{u}) : MemLp M.εu 2 M.P :=
  (memLp_two_iff_integrable_sq M.meas_εu.aestronglyMeasurable).mpr (M.finiteMoments_εu 2)

/-- Square-integrability (`MemLp 2`) of `εt`. -/
theorem memLp_εt (M : ConfLinearSCM.{u}) : MemLp M.εt 2 M.P :=
  (memLp_two_iff_integrable_sq M.meas_εt.aestronglyMeasurable).mpr (M.finiteMoments_εt 2)

/-- Square-integrability (`MemLp 2`) of `εy`. -/
theorem memLp_εy (M : ConfLinearSCM.{u}) : MemLp M.εy 2 M.P :=
  (memLp_two_iff_integrable_sq M.meas_εy.aestronglyMeasurable).mpr (M.finiteMoments_εy 2)

/-- Square-integrability (`MemLp 2`) of `T`. -/
theorem memLp_T (M : ConfLinearSCM.{u}) : MemLp M.T 2 M.P := by
  rw [T_def]
  exact (M.memLp_εu.const_mul M.α).add M.memLp_εt

/-- Square-integrability (`MemLp 2`) of `Y`. -/
theorem memLp_Y (M : ConfLinearSCM.{u}) : MemLp M.Y 2 M.P := by
  rw [Y_def]
  exact ((M.memLp_T.const_mul M.β).add (M.memLp_εu.const_mul M.γ)).add M.memLp_εy

/-- The causal effect $\mathbb{E}[Y \mid do(T=1)] - \mathbb{E}[Y \mid do(T=0)]$ equals `β`
(Section 2.2, line 221). -/
theorem causalEffect_eq_beta (M : ConfLinearSCM.{u}) :
    (∫ ω, M.doTreat 1 ω ∂M.P) - (∫ ω, M.doTreat 0 ω ∂M.P) = M.β := by
  have h1 : (fun ω ↦ M.doTreat 1 ω) = fun ω ↦ M.β + (M.γ * M.εu ω + M.εy ω) := by
    ext ω; simp [add_assoc]
  have h0 : (fun ω ↦ M.doTreat 0 ω) = fun ω ↦ M.γ * M.εu ω + M.εy ω := by
    ext ω; simp
  have hint : Integrable (fun ω ↦ M.γ * M.εu ω + M.εy ω) M.P :=
    (M.integrable_εu.const_mul M.γ).add M.integrable_εy
  rw [h1, h0, integral_add (integrable_const M.β) hint, integral_const, probReal_univ, one_smul]
  ring

/-- Faithfulness of confounding edges in Figure 1: both `α` and `γ` are nonzero. -/
def HasActiveEdges (M : ConfLinearSCM.{u}) : Prop := M.α ≠ 0 ∧ M.γ ≠ 0

/-- Definitional expansion of `HasActiveEdges`. -/
theorem hasActiveEdges_def (M : ConfLinearSCM.{u}) :
    M.HasActiveEdges = (M.α ≠ 0 ∧ M.γ ≠ 0) := by rfl

/-- Equivalence unfolding `HasActiveEdges`. -/
@[simp] theorem hasActiveEdges_iff (M : ConfLinearSCM.{u}) :
    M.HasActiveEdges ↔ M.α ≠ 0 ∧ M.γ ≠ 0 := by rfl

/-- Canonical realization of `ConfLinearSCM` as a `LinearDAGSCM confDigraph`. -/
@[expose] def toLinearDAGSCM (M : ConfLinearSCM.{u}) : LinearDAGSCM confDigraph where
  Ω := M.Ω
  measΩ := M.measΩ
  P := M.P
  probP := M.probP
  coeff u v := if u = 0 ∧ v = 1 then M.α else if u = 0 ∧ v = 2 then M.γ else
    if u = 1 ∧ v = 2 then M.β else 0
  noise := ![M.εu, M.εt, M.εy]
  var := ![M.U, M.T, M.Y]
  meas_noise := fun i ↦ by fin_cases i <;> [exact M.meas_εu; exact M.meas_εt; exact M.meas_εy]
  indep_noise := M.indep
  mean_noise := fun i ↦ by fin_cases i <;> [exact M.mean_εu; exact M.mean_εt; exact M.mean_εy]
  eq_linear := fun v ω ↦ by
    (fin_cases v <;> simp [Finset.sum_filter, Fin.sum_univ_three, U_apply, T_apply, Y_apply])
    ring

end ConfLinearSCM

/-- Interventional structural equation under `do(X = x)` on a general `LinearDAGSCM`
(Section 2.1, line 207): replaces the structural equation at vertex `target` with the constant `x`
while preserving all other equations in topological order (here defined directly for a vertex `Y`
whose parents are `target` and `U` or via a new endogenous variable assignment). -/
noncomputable def LinearDAGSCM.doIntervene {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (M : LinearDAGSCM G) (target : V) (x : ℝ)
    (varDo : V → M.Ω → ℝ) : Prop :=
  (∀ ω, varDo target ω = x) ∧
    (∀ v ≠ target, ∀ ω, varDo v ω =
      (∑ w ∈ Finset.univ.filter (fun u ↦ G.Adj u v), M.coeff w v * varDo w ω) + M.noise v ω)

/-- Definitional expansion of `LinearDAGSCM.doIntervene`. -/
theorem LinearDAGSCM.doIntervene_def {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (M : LinearDAGSCM G) (target : V) (x : ℝ) (varDo : V → M.Ω → ℝ) :
    M.doIntervene target x varDo =
      ((∀ ω, varDo target ω = x) ∧
        (∀ v ≠ target, ∀ ω, varDo v ω =
          (∑ w ∈ Finset.univ.filter (fun u ↦ G.Adj u v), M.coeff w v * varDo w ω) +
            M.noise v ω)) := by
  rfl

/-- `ConfLinearSCM.doTreat` satisfies `LinearDAGSCM.doIntervene` at treatment vertex `1` on
`M.toLinearDAGSCM`. -/
theorem ConfLinearSCM.toLinearDAGSCM_doIntervene (M : ConfLinearSCM.{u}) (t : ℝ) :
    M.toLinearDAGSCM.doIntervene 1 t ![M.U, fun _ ↦ t, M.doTreat t] := by
  refine ⟨fun _ ↦ rfl, fun v hv ω ↦ ?_⟩
  dsimp only [ConfLinearSCM.toLinearDAGSCM]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases v
  · simp [ConfLinearSCM.U_def]
  · exact absurd rfl hv
  · simp [ConfLinearSCM.U_def, ConfLinearSCM.doTreat_def]
    ring

end ConfSCM

/-! ### Multi-domain non-invariance set and identifiability (Definition 1) -/

section MultiDomain

universe w₁ w₂

/-- The five model parameters (coefficients `α`, `γ`, and exogenous noise distributions
`εu`, `εt`, `εy`) that may vary across two environments under invariant treatment effect `β`. -/
inductive ModelFactor : Type
  | alpha
  | gamma
  | epsU
  | epsT
  | epsY
  deriving DecidableEq, Repr

/-- The set $\mathcal{F}(\mathcal{M}^{(1)}, \mathcal{M}^{(2)})$ of non-invariant coefficients and
exogenous noise distributions between two environments. -/
def nonInvariantFactors (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) : Set ModelFactor :=
  {f | match f with
    | .alpha => M₁.α ≠ M₂.α
    | .gamma => M₁.γ ≠ M₂.γ
    | .epsU => ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P
    | .epsT => ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P
    | .epsY => ¬ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P}

/-- Definitional expansion of `nonInvariantFactors`. -/
theorem nonInvariantFactors_def (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ =
      {f | match f with
        | .alpha => M₁.α ≠ M₂.α
        | .gamma => M₁.γ ≠ M₂.γ
        | .epsU => ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P
        | .epsT => ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P
        | .epsY => ¬ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P} := by rfl

@[simp] theorem mem_nonInvariantFactors_alpha (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    ModelFactor.alpha ∈ nonInvariantFactors M₁ M₂ ↔ M₁.α ≠ M₂.α := by
  rw [nonInvariantFactors_def]; rfl

@[simp] theorem mem_nonInvariantFactors_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    ModelFactor.gamma ∈ nonInvariantFactors M₁ M₂ ↔ M₁.γ ≠ M₂.γ := by
  rw [nonInvariantFactors_def]; rfl

@[simp] theorem mem_nonInvariantFactors_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    ModelFactor.epsU ∈ nonInvariantFactors M₁ M₂ ↔ ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P := by
  rw [nonInvariantFactors_def]; rfl

@[simp] theorem mem_nonInvariantFactors_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    ModelFactor.epsT ∈ nonInvariantFactors M₁ M₂ ↔ ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P := by
  rw [nonInvariantFactors_def]; rfl

@[simp] theorem mem_nonInvariantFactors_epsY (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    ModelFactor.epsY ∈ nonInvariantFactors M₁ M₂ ↔ ¬ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [nonInvariantFactors_def]; rfl

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.epsT}` (Section 3.1). -/
theorem nonInvariantFactors_eq_singleton_epsT_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.epsT} ↔
      M₁.α = M₂.α ∧ M₁.γ = M₂.γ ∧ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨not_ne_iff.mp ((mem_nonInvariantFactors_alpha M₁ M₂).symm.trans (h .alpha) |>.mp.mt
        (by simp)),
      not_ne_iff.mp ((mem_nonInvariantFactors_gamma M₁ M₂).symm.trans (h .gamma) |>.mp.mt
        (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsU M₁ M₂).symm.trans (h .epsU) |>.mp.mt (by simp)),
      (mem_nonInvariantFactors_epsT M₁ M₂).mp ((h .epsT).mpr rfl),
      not_not.mp ((mem_nonInvariantFactors_epsY M₁ M₂).symm.trans (h .epsY) |>.mp.mt
        (by simp))⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.epsU}` (Section 3.2). -/
theorem nonInvariantFactors_eq_singleton_epsU_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.epsU} ↔
      M₁.α = M₂.α ∧ M₁.γ = M₂.γ ∧ ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨not_ne_iff.mp ((mem_nonInvariantFactors_alpha M₁ M₂).symm.trans (h .alpha) |>.mp.mt
        (by simp)),
      not_ne_iff.mp ((mem_nonInvariantFactors_gamma M₁ M₂).symm.trans (h .gamma) |>.mp.mt
        (by simp)),
      (mem_nonInvariantFactors_epsU M₁ M₂).mp ((h .epsU).mpr rfl),
      not_not.mp ((mem_nonInvariantFactors_epsT M₁ M₂).symm.trans (h .epsT) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsY M₁ M₂).symm.trans (h .epsY) |>.mp.mt
        (by simp))⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.gamma}` (Section 3.3). -/
theorem nonInvariantFactors_eq_singleton_gamma_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.gamma} ↔
      M₁.α = M₂.α ∧ M₁.γ ≠ M₂.γ ∧ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨not_ne_iff.mp ((mem_nonInvariantFactors_alpha M₁ M₂).symm.trans (h .alpha) |>.mp.mt
        (by simp)),
      (mem_nonInvariantFactors_gamma M₁ M₂).mp ((h .gamma).mpr rfl),
      not_not.mp ((mem_nonInvariantFactors_epsU M₁ M₂).symm.trans (h .epsU) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsT M₁ M₂).symm.trans (h .epsT) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsY M₁ M₂).symm.trans (h .epsY) |>.mp.mt
        (by simp))⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.alpha}` (Section 3.4). -/
theorem nonInvariantFactors_eq_singleton_alpha_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.alpha} ↔
      M₁.α ≠ M₂.α ∧ M₁.γ = M₂.γ ∧ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨(mem_nonInvariantFactors_alpha M₁ M₂).mp ((h .alpha).mpr rfl),
      not_ne_iff.mp ((mem_nonInvariantFactors_gamma M₁ M₂).symm.trans (h .gamma) |>.mp.mt
        (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsU M₁ M₂).symm.trans (h .epsU) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsT M₁ M₂).symm.trans (h .epsT) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsY M₁ M₂).symm.trans (h .epsY) |>.mp.mt
        (by simp))⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.epsU, .epsT}` (Section 3.6). -/
theorem nonInvariantFactors_eq_pair_epsU_epsT_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.epsU, .epsT} ↔
      M₁.α = M₂.α ∧ M₁.γ = M₂.γ ∧ ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨not_ne_iff.mp ((mem_nonInvariantFactors_alpha M₁ M₂).symm.trans (h .alpha) |>.mp.mt
        (by simp)),
      not_ne_iff.mp ((mem_nonInvariantFactors_gamma M₁ M₂).symm.trans (h .gamma) |>.mp.mt
        (by simp)),
      (mem_nonInvariantFactors_epsU M₁ M₂).mp ((h .epsU).mpr (by simp)),
      (mem_nonInvariantFactors_epsT M₁ M₂).mp ((h .epsT).mpr (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsY M₁ M₂).symm.trans (h .epsY) |>.mp.mt
        (by simp))⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Characterization of `nonInvariantFactors M₁ M₂ = {.epsY}` (Appendix Proposition A.1). -/
theorem nonInvariantFactors_eq_singleton_epsY_iff (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) :
    nonInvariantFactors M₁ M₂ = {.epsY} ↔
      M₁.α = M₂.α ∧ M₁.γ = M₂.γ ∧ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P ∧
        IdentDistrib M₁.εt M₂.εt M₁.P M₂.P ∧ ¬ IdentDistrib M₁.εy M₂.εy M₁.P M₂.P := by
  rw [Set.ext_iff]
  refine ⟨fun h ↦ ?_, fun h f ↦ ?_⟩
  · refine ⟨not_ne_iff.mp ((mem_nonInvariantFactors_alpha M₁ M₂).symm.trans (h .alpha) |>.mp.mt
        (by simp)),
      not_ne_iff.mp ((mem_nonInvariantFactors_gamma M₁ M₂).symm.trans (h .gamma) |>.mp.mt
        (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsU M₁ M₂).symm.trans (h .epsU) |>.mp.mt (by simp)),
      not_not.mp ((mem_nonInvariantFactors_epsT M₁ M₂).symm.trans (h .epsT) |>.mp.mt (by simp)),
      (mem_nonInvariantFactors_epsY M₁ M₂).mp ((h .epsY).mpr rfl)⟩
  · cases f <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- Two-domain identifiability of the treatment effect `β` relative to an SCM model class `C`
(Definition 1): every competing pair `(M₁', M₂')` in `C` with invariant treatment effect and
identical observational distributions `(M₁'.obsDist = M₁.obsDist)` and `(M₂'.obsDist = M₂.obsDist)`
must have `M₁'.β = M₁.β`. -/
def IdentifiableInClass (C : ConfLinearSCM.{w₁} → ConfLinearSCM.{w₂} → Prop)
    (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) : Prop :=
  ∀ (M₁' : ConfLinearSCM.{w₁}) (M₂' : ConfLinearSCM.{w₂}), C M₁' M₂' → M₁'.β = M₂'.β →
    ConfLinearSCM.obsDist M₁' = M₁.obsDist → ConfLinearSCM.obsDist M₂' = M₂.obsDist →
    M₁'.β = M₁.β

/-- Definitional expansion of `IdentifiableInClass`. -/
theorem identifiableInClass_def (C : ConfLinearSCM.{w₁} → ConfLinearSCM.{w₂} → Prop)
    (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    IdentifiableInClass C M₁ M₂ =
      (∀ (M₁' : ConfLinearSCM.{w₁}) (M₂' : ConfLinearSCM.{w₂}), C M₁' M₂' → M₁'.β = M₂'.β →
        ConfLinearSCM.obsDist M₁' = M₁.obsDist → ConfLinearSCM.obsDist M₂' = M₂.obsDist →
        M₁'.β = M₁.β) := by rfl

/-- Equivalence unfolding `IdentifiableInClass`. -/
@[simp] theorem identifiableInClass_iff (C : ConfLinearSCM.{w₁} → ConfLinearSCM.{w₂} → Prop)
    (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v}) :
    IdentifiableInClass C M₁ M₂ ↔
      ∀ (M₁' : ConfLinearSCM.{w₁}) (M₂' : ConfLinearSCM.{w₂}), C M₁' M₂' → M₁'.β = M₂'.β →
        ConfLinearSCM.obsDist M₁' = M₁.obsDist → ConfLinearSCM.obsDist M₂' = M₂.obsDist →
        M₁'.β = M₁.β := by
  rfl

end MultiDomain

/-! ### Observed covariates residualization (Figure 2, Section 3) -/

section ObservedCovariates

/-- Linear SCM extending Figure 1 with observed covariates `X : Ω → (Fin m → ℝ)`
(Figure 2, Section 3):
- `U = εu`,
- `T = ⟨wT, X⟩ + α * U + εt`,
- `Y = ⟨wY, X⟩ + β * T + γ * U + εy`,
with `X` independent of `(εu, εt, εy)`. -/
structure CovariateLinearSCM (m : ℕ) where
  /-- Core latent-confounder SCM for the noise and `(α, β, γ)` parameters. -/
  core : ConfLinearSCM.{u}
  /-- Observed covariate vector `X`. -/
  X : core.Ω → Fin m → ℝ
  /-- Measurability of each covariate coordinate. -/
  meas_X : ∀ j, Measurable (fun ω ↦ X ω j)
  /-- Square-integrability of each covariate coordinate. -/
  memLp_X : ∀ j, MemLp (fun ω ↦ X ω j) 2 core.P
  /-- Zero mean of each covariate coordinate (after centering). -/
  mean_X : ∀ j, ∫ ω, X ω j ∂core.P = 0
  /-- Independence of observed covariates `X` from the exogenous noises `(εu, εt, εy)`. -/
  indep_X : IndepFun X (fun ω ↦ ![core.εu ω, core.εt ω, core.εy ω]) core.P
  /-- Direct linear weights of `X` on `T`. -/
  wT : Fin m → ℝ
  /-- Direct linear weights of `X` on `Y`. -/
  wY : Fin m → ℝ

namespace CovariateLinearSCM

/-- Observed treatment `T_obs = ∑ j, wT j * X j + core.T`. -/
def Tobs {m : ℕ} (M : CovariateLinearSCM.{u} m) (ω : M.core.Ω) : ℝ :=
  (∑ j : Fin m, M.wT j * M.X ω j) + ConfLinearSCM.T M.core ω

/-- Observed outcome `Y_obs = ∑ j, wY j * X j + β * T_obs + γ * U + εy`. -/
def Yobs {m : ℕ} (M : CovariateLinearSCM.{u} m) (ω : M.core.Ω) : ℝ :=
  (∑ j : Fin m, M.wY j * M.X ω j) + M.core.β * M.Tobs ω + M.core.γ * M.core.εu ω + M.core.εy ω

/-- Definitional equation for `Tobs`. -/
theorem Tobs_def {m : ℕ} (M : CovariateLinearSCM.{u} m) :
    M.Tobs = fun ω ↦ (∑ j : Fin m, M.wT j * M.X ω j) + ConfLinearSCM.T M.core ω := by rfl

/-- Definitional equation for `Yobs`. -/
theorem Yobs_def {m : ℕ} (M : CovariateLinearSCM.{u} m) :
    M.Yobs = fun ω ↦
      (∑ j : Fin m, M.wY j * M.X ω j) + M.core.β * M.Tobs ω +
        M.core.γ * M.core.εu ω + M.core.εy ω := by rfl

/-- Residualizing `Tobs` and `Yobs` by subtracting their covariate projections recovers the
covariate-free core `ConfLinearSCM` variables `(core.T, core.Y)`. -/
theorem residualize_eq_core {m : ℕ} (M : CovariateLinearSCM.{u} m) (ω : M.core.Ω) :
    M.Tobs ω - (∑ j : Fin m, M.wT j * M.X ω j) = ConfLinearSCM.T M.core ω ∧
      M.Yobs ω - (∑ j : Fin m, (M.wY j + M.core.β * M.wT j) * M.X ω j) =
        ConfLinearSCM.Y M.core ω := by
  constructor
  · simp [Tobs_def]
  · simp only [Yobs_def, Tobs_def, ConfLinearSCM.Y_apply, ConfLinearSCM.T_apply,
      add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring

/-- Under zero-mean covariates `X` independent of `(εu, εt, εy)`, each covariate coordinate
is uncorrelated with the residualized error `core.T` and `core.Y`. -/
theorem cov_X_core_eq_zero {m : ℕ} (M : CovariateLinearSCM.{u} m) (j : Fin m) :
    cov[fun ω ↦ M.X ω j, ConfLinearSCM.T M.core; M.core.P] = 0 ∧
      cov[fun ω ↦ M.X ω j, ConfLinearSCM.Y M.core; M.core.P] = 0 := by
  have hX : (fun ω ↦ M.X ω j) = (fun v : Fin m → ℝ ↦ v j) ∘ M.X := rfl
  have h1 : IndepFun (fun ω ↦ M.X ω j) (ConfLinearSCM.T M.core) M.core.P := by
    have hp1 : Measurable (fun v : Fin m → ℝ ↦ v j) := measurable_pi_apply j
    have hp2 : Measurable (fun z : Fin 3 → ℝ ↦ M.core.α * z 0 + z 1) :=
      (measurable_const.mul (measurable_pi_apply 0)).add (measurable_pi_apply 1)
    have hT : ConfLinearSCM.T M.core =
        (fun z : Fin 3 → ℝ ↦ M.core.α * z 0 + z 1) ∘
          (fun ω ↦ ![M.core.εu ω, M.core.εt ω, M.core.εy ω]) := by
      ext ω; simp
    rw [hX, hT]
    exact M.indep_X.comp hp1 hp2
  have h2 : IndepFun (fun ω ↦ M.X ω j) (ConfLinearSCM.Y M.core) M.core.P := by
    have hp1 : Measurable (fun v : Fin m → ℝ ↦ v j) := measurable_pi_apply j
    have hp2 : Measurable (fun z : Fin 3 → ℝ ↦
        (M.core.α * M.core.β + M.core.γ) * z 0 + M.core.β * z 1 + z 2) :=
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))).add (measurable_pi_apply 2)
    have hY : ConfLinearSCM.Y M.core =
        (fun z : Fin 3 → ℝ ↦
          (M.core.α * M.core.β + M.core.γ) * z 0 + M.core.β * z 1 + z 2) ∘
          (fun ω ↦ ![M.core.εu ω, M.core.εt ω, M.core.εy ω]) := by
      ext ω; simpa using ConfLinearSCM.Y_eq_noise M.core ω
    rw [hX, hY]
    exact M.indep_X.comp hp1 hp2
  exact ⟨h1.covariance_eq_zero (M.memLp_X j) M.core.memLp_T,
    h2.covariance_eq_zero (M.memLp_X j) M.core.memLp_Y⟩

end CovariateLinearSCM

end ObservedCovariates

end Papers.arxiv_2506_11756
