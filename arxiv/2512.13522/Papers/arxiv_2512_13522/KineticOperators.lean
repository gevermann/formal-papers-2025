module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Papers.arxiv_2512_13522.ParticleDynamics

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Kinetic Operators for Collective Annealing by Switching Temperatures

This module formalizes Section 2.2 ("A kinetic description") and the
interaction-strength scaling of Section 4.3 of Blondeel, Pareschi, and Samaey
(*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*,
`arXiv:2512.13522v2`):

1. **Phase space, Boltzmann–Gibbs equilibrium weights, and exploration acceptance kernel**:
   the extended phase space `Papers.«arxiv-2512.13522».omegaPhase` ($\Omega = \mathbb{R}^d \times
   \mathbb{R}^+$), the unnormalized Boltzmann–Gibbs weight
   `Papers.«arxiv-2512.13522».gibbsWeight` ($\exp(-\mathcal{F}(x)/T)$), proof of its
   non-integrability over $\Omega = \mathbb{R}^d \times (0, \infty)$ for continuous $\mathcal{F}$
   (`Papers.«arxiv-2512.13522».not_integrableOn_gibbsWeight_omegaPhase`), the fiberwise-normalized
   equilibrium `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium`, the bounded-temperature
   equilibrium `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium`, and the equilibrium-ratio
   representation and detailed balance of `Papers.«arxiv-2512.13522».castAcceptProb`.
2. **Linear exploration operators $\mathcal{L}^-, \mathcal{L}^+, \mathcal{L}$**:
   `Papers.«arxiv-2512.13522».explorationLossOp`, `Papers.«arxiv-2512.13522».explorationGainOp`,
   and `Papers.«arxiv-2512.13522».explorationOp` (together with their density-based forms), the
   combined integral formula `Papers.«arxiv-2512.13522».explorationOp_eq_integral_sub`, and
   vanishing at fiberwise Boltzmann–Gibbs equilibrium
   (`Papers.«arxiv-2512.13522».explorationOp_fiberGibbs_eq_zero`).
3. **Symmetry Lemma and weak form of $\mathcal{L}$**:
   negation-invariant spatial swap `Papers.«arxiv-2512.13522».symm_proposal_integral_swap`, the
   unsymmetrized and symmetrized weak forms of $\mathcal{L}$
   (`Papers.«arxiv-2512.13522».explorationWeak_eq_unsymm` and
   `Papers.«arxiv-2512.13522».explorationWeakUnsymm_eq_symm`), and mass conservation
   (`Papers.«arxiv-2512.13522».explorationWeak_const_one`).
4. **Boltzmann–Povzner temperature-exchange operator $Q(f,f)$**:
   loss operator `Papers.«arxiv-2512.13522».boltzmannLossOp`, strong gain/collisional operators
   `Papers.«arxiv-2512.13522».boltzmannGainOp` and `Papers.«arxiv-2512.13522».boltzmannPovznerOp`,
   exact Jacobian determinant $|1 - \lambda - \mu|$ and change-of-variables formula for the
   active linear temperature interaction (`Papers.«arxiv-2512.13522».activeTempLinear_det` and
   `Papers.«arxiv-2512.13522».setIntegral_activeTempLinear_image`), and agreement of the
   symmetrized and unsymmetrized weak Boltzmann–Povzner forms under exchangeable noise
   (`Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm_eq_boltzmannPovznerWeak`).
5. **Combined kinetic weak formulation**:
   `Papers.«arxiv-2512.13522».IsCASTWeakSolutionScaled` and
   `Papers.«arxiv-2512.13522».IsCASTWeakSolution`, together with the stationary equilibrium
   witness `Papers.«arxiv-2512.13522».exists_stationary_castWeakSolution`.

## Main declarations

* `Papers.«arxiv-2512.13522».omegaPhase`, `Papers.«arxiv-2512.13522».gibbsWeight`,
  `Papers.«arxiv-2512.13522».spatialGibbsPartition`,
  `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium`,
  `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium`,
  `Papers.«arxiv-2512.13522».not_integrableOn_gibbsWeight_omegaPhase`,
  `Papers.«arxiv-2512.13522».castAcceptProb_eq_ratio_equilibria`.
* `Papers.«arxiv-2512.13522».explorationLossOp`, `Papers.«arxiv-2512.13522».explorationGainOp`,
  `Papers.«arxiv-2512.13522».explorationOp`,
  `Papers.«arxiv-2512.13522».explorationOp_eq_integral_sub`,
  `Papers.«arxiv-2512.13522».explorationOp_fiberGibbs_eq_zero`.
* `Papers.«arxiv-2512.13522».symm_proposal_integral_swap`,
  `Papers.«arxiv-2512.13522».symm_proposal_density_integral_swap`,
  `Papers.«arxiv-2512.13522».explorationWeak`, `Papers.«arxiv-2512.13522».explorationWeakUnsymm`,
  `Papers.«arxiv-2512.13522».explorationWeakSymm`,
  `Papers.«arxiv-2512.13522».explorationWeak_eq_unsymm`,
  `Papers.«arxiv-2512.13522».explorationWeakUnsymm_eq_symm`,
  `Papers.«arxiv-2512.13522».explorationWeak_const_one`.
* `Papers.«arxiv-2512.13522».boltzmannLossOp`, `Papers.«arxiv-2512.13522».boltzmannGainOp`,
  `Papers.«arxiv-2512.13522».boltzmannPovznerOp`, `Papers.«arxiv-2512.13522».activeTempLinear`,
  `Papers.«arxiv-2512.13522».activeTempLinear_det`,
  `Papers.«arxiv-2512.13522».setIntegral_activeTempLinear_image`,
  `Papers.«arxiv-2512.13522».boltzmannPovznerWeak`,
  `Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm`,
  `Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm_eq_boltzmannPovznerWeak`,
  `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_const_one`.
* `Papers.«arxiv-2512.13522».IsCASTWeakSolutionScaled`,
  `Papers.«arxiv-2512.13522».IsCASTWeakSolution`,
  `Papers.«arxiv-2512.13522».exists_stationary_castWeakSolution`.

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Section 2.2 and Section 4.3):
  * Eqs. (2.11), (2.14): `Papers.«arxiv-2512.13522».omegaPhase`,
    `Papers.«arxiv-2512.13522».gibbsWeight`, `Papers.«arxiv-2512.13522».spatialGibbsPartition`,
    `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium`,
    `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium`,
    `Papers.«arxiv-2512.13522».not_integrableOn_gibbsWeight_omegaPhase`.
  * Eq. (2.12): `Papers.«arxiv-2512.13522».castAcceptProb_eq_ratio_equilibria`.
  * Eqs. (2.16), (2.18), (2.19):
    `Papers.«arxiv-2512.13522».explorationLossOp`, `Papers.«arxiv-2512.13522».explorationGainOp`,
    `Papers.«arxiv-2512.13522».explorationOp`,
    `Papers.«arxiv-2512.13522».explorationOp_eq_integral_sub`,
    `Papers.«arxiv-2512.13522».explorationOp_fiberGibbs_eq_zero`.
  * Lemma 2.2 (Eq. (2.20)): `Papers.«arxiv-2512.13522».symm_proposal_integral_swap`,
    `Papers.«arxiv-2512.13522».symm_proposal_density_integral_swap`.
  * Eq. (2.21): `Papers.«arxiv-2512.13522».explorationWeak_eq_unsymm`,
    `Papers.«arxiv-2512.13522».explorationWeakUnsymm_eq_symm`,
    `Papers.«arxiv-2512.13522».explorationWeak_const_one`.
  * Eqs. (2.24), (2.25), (2.26):
    `Papers.«arxiv-2512.13522».boltzmannLossOp`,
    `Papers.«arxiv-2512.13522».boltzmannLossOp_eq_self_of_integral_one`,
    `Papers.«arxiv-2512.13522».boltzmannGainOp`, `Papers.«arxiv-2512.13522».boltzmannPovznerOp`,
    `Papers.«arxiv-2512.13522».activeTempLinear_det`,
    `Papers.«arxiv-2512.13522».setIntegral_activeTempLinear_image`.
  * Eqs. (2.27), (2.28):
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeak`,
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm`,
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm_eq_boltzmannPovznerWeak`,
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_const_one`.
  * Eqs. (2.29), (4.9):
    `Papers.«arxiv-2512.13522».IsCASTWeakSolution`,
    `Papers.«arxiv-2512.13522».IsCASTWeakSolutionScaled`,
    `Papers.«arxiv-2512.13522».exists_stationary_castWeakSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### Phase space, Boltzmann–Gibbs equilibria, and acceptance kernel -/

section PhaseSpaceAndGibbs

/-- The extended position–temperature phase space $\Omega = \mathbb{R}^d \times \mathbb{R}^+$. -/
@[expose] def omegaPhase (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  Set.univ ×ˢ Set.Ioi (0 : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».omegaPhase`. -/
theorem omegaPhase_def (d : ℕ) :
    omegaPhase d = Set.univ ×ˢ Set.Ioi (0 : ℝ) := rfl

/-- Membership characterization for `Papers.«arxiv-2512.13522».omegaPhase`. -/
@[simp, grind =]
theorem mem_omegaPhase_iff {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    p ∈ omegaPhase d ↔ 0 < p.2 := by
  simp [omegaPhase_def]

/-- `Papers.«arxiv-2512.13522».omegaPhase` is Borel measurable. -/
theorem measurableSet_omegaPhase (d : ℕ) : MeasurableSet (omegaPhase d) :=
  MeasurableSet.univ.prod measurableSet_Ioi

/-- Unnormalized spatial Boltzmann–Gibbs weight $\exp(-\mathcal{F}(x)/T)$. -/
@[expose] def gibbsWeight {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  Real.exp (-(F x / T))

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».gibbsWeight`. -/
theorem gibbsWeight_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    gibbsWeight F x T = Real.exp (-(F x / T)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».gibbsWeight`. -/
@[simp, grind =]
theorem gibbsWeight_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    gibbsWeight F x T = Real.exp (-(F x / T)) := rfl

/-- `Papers.«arxiv-2512.13522».gibbsWeight` is strictly positive everywhere. -/
theorem gibbsWeight_pos {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    0 < gibbsWeight F x T :=
  Real.exp_pos _

/-- Spatial Boltzmann–Gibbs partition function $Z(T) = \int_{\mathbb{R}^d} \exp(-\mathcal{F}(x)/T)
\,dx$, defined via `MeasureTheory.gibbsPartition volume T⁻¹ F`. -/
@[expose] def spatialGibbsPartition {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) : ℝ :=
  MeasureTheory.gibbsPartition volume T⁻¹ F

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».spatialGibbsPartition`. -/
theorem spatialGibbsPartition_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    spatialGibbsPartition F T = MeasureTheory.gibbsPartition volume T⁻¹ F := rfl

/-- Integral representation of `Papers.«arxiv-2512.13522».spatialGibbsPartition` in terms of
`Papers.«arxiv-2512.13522».gibbsWeight`. -/
theorem spatialGibbsPartition_eq_integral {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) :
    spatialGibbsPartition F T = ∫ x, gibbsWeight F x T := by
  rw [spatialGibbsPartition_def, MeasureTheory.gibbsPartition_def]
  simp_rw [gibbsWeight_def, div_eq_inv_mul]

/-- Fiberwise-normalized Boltzmann–Gibbs equilibrium
$f^\infty_{\mathcal{F}, m}(x, T) = m(T)\,Z(T)^{-1}\exp(-\mathcal{F}(x)/T)$ with temperature
marginal $m(T)$. -/
@[expose] def fiberGibbsEquilibrium {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  m T * (spatialGibbsPartition F T)⁻¹ * gibbsWeight F x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium`. -/
theorem fiberGibbsEquilibrium_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    fiberGibbsEquilibrium F m x T =
      m T * (spatialGibbsPartition F T)⁻¹ * gibbsWeight F x T := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium`. -/
@[simp, grind =]
theorem fiberGibbsEquilibrium_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    fiberGibbsEquilibrium F m x T =
      m T * (spatialGibbsPartition F T)⁻¹ * gibbsWeight F x T := rfl

/-- When $Z(T) > 0$, integrating `Papers.«arxiv-2512.13522».fiberGibbsEquilibrium` over
$\mathbb{R}^d$ recovers the temperature marginal $m(T)$. -/
theorem integral_fiberGibbsEquilibrium {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (m : ℝ → ℝ) {T : ℝ} (hZ : 0 < spatialGibbsPartition F T) :
    ∫ x, fiberGibbsEquilibrium F m x T = m T := by
  simp_rw [fiberGibbsEquilibrium_apply]
  rw [integral_const_mul, ← spatialGibbsPartition_eq_integral]
  exact inv_mul_cancel_right₀ hZ.ne' (m T)

/-- Bounded-temperature Boltzmann–Gibbs probability density on $\mathbb{R}^d \times (T_l, T_h)$,
normalizing $\exp(-\mathcal{F}(x)/T)$ over the finite temperature interval $(T_l, T_h)$. -/
@[expose] def boundedTempGibbsEquilibrium {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (Tl Th : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  if T ∈ Set.Ioo Tl Th then
    (∫ S in Set.Ioo Tl Th, spatialGibbsPartition F S)⁻¹ * gibbsWeight F x T
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium`. -/
theorem boundedTempGibbsEquilibrium_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (Tl Th : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boundedTempGibbsEquilibrium F Tl Th x T =
      if T ∈ Set.Ioo Tl Th then
        (∫ S in Set.Ioo Tl Th, spatialGibbsPartition F S)⁻¹ * gibbsWeight F x T
      else 0 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».boundedTempGibbsEquilibrium` inside
$(T_l, T_h)$. -/
@[simp, grind =]
theorem boundedTempGibbsEquilibrium_of_mem {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {Tl Th T : ℝ} (hT : T ∈ Set.Ioo Tl Th) (x : EuclideanSpace ℝ (Fin d)) :
    boundedTempGibbsEquilibrium F Tl Th x T =
      (∫ S in Set.Ioo Tl Th, spatialGibbsPartition F S)⁻¹ * gibbsWeight F x T := by
  simp [boundedTempGibbsEquilibrium_def, hT]

/-- **Equilibrium-ratio form of the exploration acceptance kernel (Eq. (2.12))**: at
positive temperature $T > 0$, for any positive temperature-dependent normalization $c(T) > 0$ and
$g(z) = c(T)\exp(-\mathcal{F}(z)/T)$, the acceptance probability equals
$\min\{1, g(x')/g(x)\}$ and satisfies detailed balance
$g(x)\,\mathcal{B}_{\mathcal{F}}(x \to x', T) = g(x')\,\mathcal{B}_{\mathcal{F}}(x' \to x, T)$. -/
theorem castAcceptProb_eq_ratio_equilibria {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {c : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : 0 < c T) (x x' : EuclideanSpace ℝ (Fin d)) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c T * gibbsWeight F z T
    castAcceptProb F T x x' = min 1 (g x' / g x) ∧
      g x * castAcceptProb F T x x' = g x' * castAcceptProb F T x' x := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [castAcceptProb_eq_min_ratio F hT x x', gibbsWeight_apply, gibbsWeight_apply,
      mul_div_mul_left _ _ hc.ne']
  · simp_rw [gibbsWeight_apply]
    calc c T * Real.exp (-(F x / T)) * castAcceptProb F T x x'
        = c T * (Real.exp (-(F x / T)) * castAcceptProb F T x x') := by ring
      _ = c T * (Real.exp (-(F x' / T)) * castAcceptProb F T x' x) := by
          rw [castAcceptProb_detailed_balance F hT x x']
      _ = c T * Real.exp (-(F x' / T)) * castAcceptProb F T x' x := by ring

/-- **Non-integrability of unnormalized $\exp(-\mathcal{F}(x)/T)$ over
$\Omega = \mathbb{R}^d \times (0, \infty)$**: for any continuous objective $\mathcal{F} :
\mathbb{R}^d \to \mathbb{R}$, the unnormalized Boltzmann–Gibbs weight is not Lebesgue-integrable
on $\Omega$ because $\exp(-\mathcal{F}(x)/T) \ge e^{-1}$ on $B_1(0) \times [C, \infty)$ for
$C = \max(\sup_{B_1(0)} \mathcal{F}, 0) + 1$. -/
theorem not_integrableOn_gibbsWeight_omegaPhase {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    ¬ IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gibbsWeight F p.1 p.2)
      (omegaPhase d) volume := by
  intro hint
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hB_compact : IsCompact B := isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hB_compact.bddAbove_image hF.continuousOn
  let C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := B ×ˢ Set.Ici C
  have hS_sub : S ⊆ omegaPhase d := by
    intro p hp
    rw [mem_omegaPhase_iff]
    exact lt_of_lt_of_le hC_pos hp.2
  have hint_S : IntegrableOn (fun p ↦ gibbsWeight F p.1 p.2) S volume := hint.mono_set hS_sub
  have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_Ici
  have hbound : ∀ p ∈ S, Real.exp (-1) ≤ gibbsWeight F p.1 p.2 := by
    intro p hp
    have hFp : F p.1 ≤ M := hM (mem_image_of_mem F hp.1)
    have hFC : F p.1 ≤ C := by
      have : M ≤ max M 0 := le_max_left M 0
      linarith
    have hTp : C ≤ p.2 := hp.2
    have hTpos : 0 < p.2 := lt_of_lt_of_le hC_pos hTp
    have hdiv : F p.1 / p.2 ≤ 1 := by
      rw [div_le_one hTpos]
      exact hFC.trans hTp
    rw [gibbsWeight_apply]
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst_int :
      IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (-1)) S volume :=
    hint_S.mono' (aestronglyMeasurable_const) (ae_restrict_of_forall_mem hS_meas fun p hp ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbound p hp)
  have hB_ne_zero : volume B ≠ 0 :=
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
  have hvol_S : volume S = ⊤ := by
    dsimp only [S]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ici, ENNReal.mul_top hB_ne_zero]
  have hlt : ∫⁻ _ in S, ‖Real.exp (-1)‖ₑ < ⊤ := hconst_int.2
  rw [setLIntegral_const, Real.eNorm_of_nonneg (Real.exp_pos _).le, hvol_S,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))).ne'] at hlt
  exact lt_irrefl ⊤ hlt

end PhaseSpaceAndGibbs

/-! ### Linear exploration operators $\mathcal{L}^-, \mathcal{L}^+, \mathcal{L}$ -/

section ExplorationOperators

/-- Loss part $\mathcal{L}^-(f)(x, T) = \int \mathcal{B}_{\mathcal{F}}(x \to x + \eta(T)\xi, T)
\,f(x, T)\,d\nu_T(\xi)$ of the linear exploration operator (Eq. (2.16)). -/
@[expose] def explorationLossOp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  ∫ ξ, castAcceptProb F T x (explorationCandidate x T η ξ) * f x T ∂(ν T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationLossOp`. -/
theorem explorationLossOp_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationLossOp F η ν f x T =
      ∫ ξ, castAcceptProb F T x (explorationCandidate x T η ξ) * f x T ∂(ν T) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».explorationLossOp`. -/
@[simp, grind =]
theorem explorationLossOp_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationLossOp F η ν f x T =
      ∫ ξ, castAcceptProb F T x (explorationCandidate x T η ξ) * f x T ∂(ν T) := rfl

/-- Factoring $f(x, T)$ out of `Papers.«arxiv-2512.13522».explorationLossOp`. -/
theorem explorationLossOp_eq_integral_mul {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationLossOp F η ν f x T =
      (∫ ξ, castAcceptProb F T x (explorationCandidate x T η ξ) ∂(ν T)) * f x T := by
  rw [explorationLossOp_apply, integral_mul_const]

/-- Gain part $\mathcal{L}^+(f)(x, T) = \int \mathcal{B}_{\mathcal{F}}(x + \eta(T)\xi \to x, T)
\,f(x + \eta(T)\xi, T)\,d\nu_T(\xi)$ of the linear exploration operator (Eq. (2.18)). -/
@[expose] def explorationGainOp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  ∫ ξ, castAcceptProb F T (explorationCandidate x T η ξ) x *
    f (explorationCandidate x T η ξ) T ∂(ν T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationGainOp`. -/
theorem explorationGainOp_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationGainOp F η ν f x T =
      ∫ ξ, castAcceptProb F T (explorationCandidate x T η ξ) x *
        f (explorationCandidate x T η ξ) T ∂(ν T) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».explorationGainOp`. -/
@[simp, grind =]
theorem explorationGainOp_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationGainOp F η ν f x T =
      ∫ ξ, castAcceptProb F T (explorationCandidate x T η ξ) x *
        f (explorationCandidate x T η ξ) T ∂(ν T) := rfl

/-- Linear exploration operator $\mathcal{L}(f)(x, T) = \mathcal{L}^+(f)(x, T) -
\mathcal{L}^-(f)(x, T)$ (Eq. (2.15)). -/
@[expose] def explorationOp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  explorationGainOp F η ν f x T - explorationLossOp F η ν f x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationOp`. -/
theorem explorationOp_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationOp F η ν f x T =
      explorationGainOp F η ν f x T - explorationLossOp F η ν f x T := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».explorationOp`. -/
@[simp, grind =]
theorem explorationOp_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    explorationOp F η ν f x T =
      explorationGainOp F η ν f x T - explorationLossOp F η ν f x T := rfl

/-- Strong combined integral form of $\mathcal{L}(f)(x, T)$ (Eq. (2.19)) when both
gain and loss integrands are integrable against $\nu_T$. -/
theorem explorationOp_eq_integral_sub {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hgain : Integrable (fun ξ ↦ castAcceptProb F T (explorationCandidate x T η ξ) x *
      f (explorationCandidate x T η ξ) T) (ν T))
    (hloss : Integrable (fun ξ ↦ castAcceptProb F T x (explorationCandidate x T η ξ) *
      f x T) (ν T)) :
    explorationOp F η ν f x T =
      ∫ ξ, (castAcceptProb F T (explorationCandidate x T η ξ) x *
        f (explorationCandidate x T η ξ) T -
        castAcceptProb F T x (explorationCandidate x T η ξ) * f x T) ∂(ν T) := by
  rw [explorationOp_apply, explorationGainOp_apply, explorationLossOp_apply,
    ← integral_sub hgain hloss]

/-- **Equilibrium stationarity under $\mathcal{L}$**: at any positive temperature $T > 0$ and any
temperature marginal $m : \mathbb{R} \to \mathbb{R}$, the fiberwise Boltzmann–Gibbs equilibrium
`Papers.«arxiv-2512.13522».fiberGibbsEquilibrium` lies in the kernel of $\mathcal{L}$, i.e.,
$\mathcal{L}(f^\infty_{\mathcal{F}, m})(x, T) = 0$. -/
theorem explorationOp_fiberGibbs_eq_zero {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (m : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    explorationOp F η ν (fiberGibbsEquilibrium F m) x T = 0 := by
  rw [explorationOp_apply, explorationGainOp_apply, explorationLossOp_apply]
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      castAcceptProb F T (explorationCandidate x T η ξ) x *
        fiberGibbsEquilibrium F m (explorationCandidate x T η ξ) T =
      castAcceptProb F T x (explorationCandidate x T η ξ) *
        fiberGibbsEquilibrium F m x T := fun ξ ↦ by
    simp_rw [fiberGibbsEquilibrium_apply, gibbsWeight_apply]
    have hdb := castAcceptProb_detailed_balance F hT x (explorationCandidate x T η ξ)
    calc castAcceptProb F T (explorationCandidate x T η ξ) x *
          (m T * (spatialGibbsPartition F T)⁻¹ *
            Real.exp (-(F (explorationCandidate x T η ξ) / T)))
        = m T * (spatialGibbsPartition F T)⁻¹ *
            (Real.exp (-(F (explorationCandidate x T η ξ) / T)) *
              castAcceptProb F T (explorationCandidate x T η ξ) x) := by ring
      _ = m T * (spatialGibbsPartition F T)⁻¹ *
            (Real.exp (-(F x / T)) *
              castAcceptProb F T x (explorationCandidate x T η ξ)) := by rw [← hdb]
      _ = castAcceptProb F T x (explorationCandidate x T η ξ) *
            (m T * (spatialGibbsPartition F T)⁻¹ * Real.exp (-(F x / T))) := by ring
  simp_rw [hpt]
  exact sub_self _

end ExplorationOperators

/-! ### Symmetry Lemma and weak form of $\mathcal{L}$ -/

section ExplorationWeakForm

/-- **Spatial proposal symmetry (Lemma 2.2, Eq. (2.20))**: for any centrally symmetric proposal
measure $\nu$ on $\mathbb{R}^d$ ($\nu.\mathrm{map}(-\cdot) = \nu$), step scale $\eta \in
\mathbb{R}$, and integrand $g : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$,
$\int \bigl(\int g(x + \eta\xi, x)\,dx\bigr)\,d\nu(\xi) = \int \bigl(\int g(x, x + \eta\xi)
\,dx\bigr)\,d\nu(\xi)$. -/
theorem symm_proposal_integral_swap {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.map Neg.neg = ν) (η : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ξ, (∫ x, g (x + η • ξ) x) ∂ν = ∫ ξ, (∫ x, g x (x + η • ξ)) ∂ν := by
  have hinner : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∫ x, g (x + η • ξ) x) = ∫ x, g x (x + η • (-ξ)) := fun ξ ↦ by
    rw [← MeasureTheory.integral_sub_right_eq_self (fun x ↦ g (x + η • ξ) x) (η • ξ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h1 : x - η • ξ + η • ξ = x := sub_add_cancel x (η • ξ)
    have h2 : x - η • ξ = x + η • (-ξ) := by rw [sub_eq_add_neg, smul_neg]
    rw [h1, h2]
  simp_rw [hinner]
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ ↦ ∫ x, g x (x + η • ζ)
  have hemb :
      MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  calc ∫ ξ, Φ (-ξ) ∂ν
      = ∫ ζ, Φ ζ ∂(ν.map Neg.neg) := (hemb.integral_map Φ).symm
    _ = ∫ ζ, Φ ζ ∂ν := by rw [hν]

/-- Density specialization of `Papers.«arxiv-2512.13522».symm_proposal_integral_swap` for a
centrally symmetric density $p(-\xi) = p(\xi)$. -/
theorem symm_proposal_density_integral_swap {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ ξ, p (-ξ) = p ξ) (η : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ξ, p ξ * (∫ x, g (x + η • ξ) x) = ∫ ξ, p ξ * (∫ x, g x (x + η • ξ)) := by
  have hinner : ∀ ξ : EuclideanSpace ℝ (Fin d),
      p ξ * (∫ x, g (x + η • ξ) x) = p (-ξ) * (∫ x, g x (x + η • (-ξ))) := fun ξ ↦ by
    rw [hp ξ]
    congr 1
    rw [← MeasureTheory.integral_sub_right_eq_self (fun x ↦ g (x + η • ξ) x) (η • ξ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h1 : x - η • ξ + η • ξ = x := sub_add_cancel x (η • ξ)
    have h2 : x - η • ξ = x + η • (-ξ) := by rw [sub_eq_add_neg, smul_neg]
    rw [h1, h2]
  simp_rw [hinner]
  exact MeasureTheory.integral_neg_eq_self (fun ζ ↦ p ζ * (∫ x, g x (x + η • ζ))) volume

/-- Weak pairing $\langle \mathcal{L}(f), \varphi \rangle_{\Omega} =
\int_0^\infty \int_{\mathbb{R}^d} \mathcal{L}(f)(x, T)\,\varphi(x, T)\,dx\,dT$
(Eq. (2.21), line 1). -/
@[expose] def explorationWeak {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), ∫ x, explorationOp F η ν f x T * φ x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationWeak`. -/
theorem explorationWeak_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    explorationWeak F η ν f φ =
      ∫ T in Set.Ioi (0 : ℝ), ∫ x, explorationOp F η ν f x T * φ x T := rfl

/-- Unsymmetrized weak form of $\mathcal{L}(f)$ (Eq. (2.21), line 2). -/
@[expose] def explorationWeakUnsymm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
    (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
      (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationWeakUnsymm`. -/
theorem explorationWeakUnsymm_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    explorationWeakUnsymm F η ν f φ =
      ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
        (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
          (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T) := rfl

/-- Symmetrized weak form of $\mathcal{L}(f)$ (Eq. (2.21), line 3). -/
@[expose] def explorationWeakSymm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
    (∫ x, (φ (explorationCandidate x T η ξ) T - φ x T) *
      (castAcceptProb F T x (explorationCandidate x T η ξ) * f x T -
       castAcceptProb F T (explorationCandidate x T η ξ) x *
         f (explorationCandidate x T η ξ) T)) ∂(ν T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».explorationWeakSymm`. -/
theorem explorationWeakSymm_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    explorationWeakSymm F η ν f φ =
      (1 / 2 : ℝ) * ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
        (∫ x, (φ (explorationCandidate x T η ξ) T - φ x T) *
          (castAcceptProb F T x (explorationCandidate x T η ξ) * f x T -
           castAcceptProb F T (explorationCandidate x T η ξ) x *
             f (explorationCandidate x T η ξ) T)) ∂(ν T) := rfl

private lemma explorationOp_inner_weak_eq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) [SFinite (ν T)]
    (hν : (ν T).map Neg.neg = ν T)
    (hgain_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        f (explorationCandidate q.1 T η q.2) T * φ q.1 T) (volume.prod (ν T)))
    (hloss_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ q.1 T) (volume.prod (ν T)))
    (hswap_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ (explorationCandidate q.1 T η q.2) T) (volume.prod (ν T))) :
    (∫ x, explorationOp F η ν f x T * φ x T) =
      ∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T) := by
  have hgain_x : Integrable (fun x ↦ explorationGainOp F η ν f x T * φ x T) volume := by
    have hi := hgain_prod.integral_prod_left
    refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [explorationGainOp_apply, ← integral_mul_const]
  have hloss_x : Integrable (fun x ↦ explorationLossOp F η ν f x T * φ x T) volume := by
    have hi := hloss_prod.integral_prod_left
    refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [explorationLossOp_apply, ← integral_mul_const]
  have hsub_x : (∫ x, explorationOp F η ν f x T * φ x T) =
      (∫ x, explorationGainOp F η ν f x T * φ x T) -
        (∫ x, explorationLossOp F η ν f x T * φ x T) := by
    simp_rw [explorationOp_apply, sub_mul]
    exact integral_sub hgain_x hloss_x
  have hgain_swap : (∫ x, explorationGainOp F η ν f x T * φ x T) =
      ∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        f x T * φ (explorationCandidate x T η ξ) T) ∂(ν T) := by
    have h1 : (∫ x, explorationGainOp F η ν f x T * φ x T) =
        ∫ x, (∫ ξ, castAcceptProb F T (explorationCandidate x T η ξ) x *
          f (explorationCandidate x T η ξ) T * φ x T ∂(ν T)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [explorationGainOp_apply, ← integral_mul_const]
    rw [h1, MeasureTheory.integral_integral_swap hgain_prod]
    simp_rw [explorationCandidate_apply]
    exact symm_proposal_integral_swap hν (η T)
      (fun u v ↦ castAcceptProb F T u v * f u T * φ v T)
  have hloss_swap : (∫ x, explorationLossOp F η ν f x T * φ x T) =
      ∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        f x T * φ x T) ∂(ν T) := by
    have h1 : (∫ x, explorationLossOp F η ν f x T * φ x T) =
        ∫ x, (∫ ξ, castAcceptProb F T x (explorationCandidate x T η ξ) *
          f x T * φ x T ∂(ν T)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [explorationLossOp_apply, ← integral_mul_const]
    rw [h1, MeasureTheory.integral_integral_swap hloss_prod]
  have hswap_as_prod : (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        f x T * φ (explorationCandidate x T η ξ) T) ∂(ν T)) =
      ∫ q, castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ (explorationCandidate q.1 T η q.2) T ∂(volume.prod (ν T)) := by
    rw [← MeasureTheory.integral_integral_swap hswap_prod]
    exact (MeasureTheory.integral_prod _ hswap_prod).symm
  have hloss_as_prod : (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        f x T * φ x T) ∂(ν T)) =
      ∫ q, castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ q.1 T ∂(volume.prod (ν T)) := by
    rw [← MeasureTheory.integral_integral_swap hloss_prod]
    exact (MeasureTheory.integral_prod _ hloss_prod).symm
  rw [hsub_x, hgain_swap, hloss_swap, hswap_as_prod, hloss_as_prod,
    ← integral_sub hswap_prod hloss_prod]
  have hdiff : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T) (volume.prod (ν T)) := by
    refine (hswap_prod.sub hloss_prod).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hrew : (∫ q, (castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ (explorationCandidate q.1 T η q.2) T -
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ q.1 T) ∂(volume.prod (ν T))) =
      ∫ q, castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T ∂(volume.prod (ν T)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    ring
  rw [hrew, MeasureTheory.integral_prod _ hdiff, MeasureTheory.integral_integral_swap hdiff]

/-- **First weak identity for $\mathcal{L}$ (Eq. (2.21), first equality)**: under
proposal symmetry and product integrability, `Papers.«arxiv-2512.13522».explorationWeak` equals
`Papers.«arxiv-2512.13522».explorationWeakUnsymm`. -/
theorem explorationWeak_eq_unsymm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hsf : ∀ T > 0, SFinite (ν T))
    (hν : ∀ T > 0, (ν T).map Neg.neg = ν T)
    (hgain : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        f (explorationCandidate q.1 T η q.2) T * φ q.1 T) (volume.prod (ν T)))
    (hloss : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ q.1 T) (volume.prod (ν T)))
    (hswap : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T * φ (explorationCandidate q.1 T η q.2) T) (volume.prod (ν T))) :
    explorationWeak F η ν f φ = explorationWeakUnsymm F η ν f φ := by
  rw [explorationWeak_def, explorationWeakUnsymm_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
  have := hsf T hT
  exact explorationOp_inner_weak_eq F η ν f φ T (hν T hT) (hgain T hT) (hloss T hT) (hswap T hT)

/-- **Second weak identity for $\mathcal{L}$ (Eq. (2.21), symmetrized form)**: under
proposal symmetry and integrability, `Papers.«arxiv-2512.13522».explorationWeakUnsymm` equals
`Papers.«arxiv-2512.13522».explorationWeakSymm`. -/
theorem explorationWeakUnsymm_eq_symm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hsf : ∀ T > 0, SFinite (ν T))
    (hν : ∀ T > 0, (ν T).map Neg.neg = ν T)
    (hint1 : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T) (volume.prod (ν T)))
    (hint2 : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        (φ q.1 T - φ (explorationCandidate q.1 T η q.2) T) *
        f (explorationCandidate q.1 T η q.2) T) (volume.prod (ν T))) :
    explorationWeakUnsymm F η ν f φ = explorationWeakSymm F η ν f φ := by
  rw [explorationWeakUnsymm_def, explorationWeakSymm_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
  have := hsf T hT
  have hsymm : (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T)) =
      ∫ ξ, (∫ x, castAcceptProb F T (explorationCandidate x T η ξ) x *
        (φ x T - φ (explorationCandidate x T η ξ) T) *
        f (explorationCandidate x T η ξ) T) ∂(ν T) := by
    simp_rw [explorationCandidate_apply]
    exact (symm_proposal_integral_swap (hν T hT) (η T)
      (fun u v ↦ castAcceptProb F T u v * (φ v T - φ u T) * f u T)).symm
  have hp1 : (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
        (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T)) =
      ∫ q, castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T ∂(volume.prod (ν T)) := by
    rw [← MeasureTheory.integral_integral_swap (hint1 T hT)]
    exact (MeasureTheory.integral_prod _ (hint1 T hT)).symm
  have hp2 : (∫ ξ, (∫ x, castAcceptProb F T (explorationCandidate x T η ξ) x *
        (φ x T - φ (explorationCandidate x T η ξ) T) *
        f (explorationCandidate x T η ξ) T) ∂(ν T)) =
      ∫ q, castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        (φ q.1 T - φ (explorationCandidate q.1 T η q.2) T) *
        f (explorationCandidate q.1 T η q.2) T ∂(volume.prod (ν T)) := by
    rw [← MeasureTheory.integral_integral_swap (hint2 T hT)]
    exact (MeasureTheory.integral_prod _ (hint2 T hT)).symm
  have hsum : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) *
        (castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) * f q.1 T -
         castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
           f (explorationCandidate q.1 T η q.2) T)) (volume.prod (ν T)) := by
    refine ((hint1 T hT).add (hint2 T hT)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  calc (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
          (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T))
      = (1 / 2 : ℝ) * ((∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
          (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T)) +
        (∫ ξ, (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) *
          (φ (explorationCandidate x T η ξ) T - φ x T) * f x T) ∂(ν T))) := by ring
    _ = (1 / 2 : ℝ) * ((∫ q, castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
          (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T ∂(volume.prod (ν T))) +
        (∫ q, castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
          (φ q.1 T - φ (explorationCandidate q.1 T η q.2) T) *
          f (explorationCandidate q.1 T η q.2) T ∂(volume.prod (ν T)))) := by
          conv_lhs => rhs; rhs; rw [hsymm]
          rw [hp1, hp2]
    _ = (1 / 2 : ℝ) * ∫ q, (castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
          (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T +
        castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
          (φ q.1 T - φ (explorationCandidate q.1 T η q.2) T) *
          f (explorationCandidate q.1 T η q.2) T) ∂(volume.prod (ν T)) := by
          rw [← integral_add (hint1 T hT) (hint2 T hT)]
    _ = (1 / 2 : ℝ) * ∫ ξ, (∫ x, (φ (explorationCandidate x T η ξ) T - φ x T) *
          (castAcceptProb F T x (explorationCandidate x T η ξ) * f x T -
           castAcceptProb F T (explorationCandidate x T η ξ) x *
             f (explorationCandidate x T η ξ) T)) ∂(ν T) := by
          have hring : (∫ q, (castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
                (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) * f q.1 T +
              castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
                (φ q.1 T - φ (explorationCandidate q.1 T η q.2) T) *
                f (explorationCandidate q.1 T η q.2) T) ∂(volume.prod (ν T))) =
              ∫ q, (φ (explorationCandidate q.1 T η q.2) T - φ q.1 T) *
                (castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) * f q.1 T -
                 castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
                   f (explorationCandidate q.1 T η q.2) T) ∂(volume.prod (ν T)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
            dsimp only
            ring
          rw [hring, MeasureTheory.integral_prod _ hsum,
            MeasureTheory.integral_integral_swap hsum]

/-- Mass conservation under the weak exploration operator: pairing with the constant test
function $\varphi \equiv 1$ yields $0$. -/
theorem explorationWeak_const_one {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    explorationWeakUnsymm F η ν f (fun _ _ ↦ 1) = 0 := by
  simp [explorationWeakUnsymm_def]

end ExplorationWeakForm

/-! ### Boltzmann–Povzner temperature-exchange operator $Q(f,f)$ -/

section BoltzmannPovznerOperator

/-- Loss part $Q^-(f,f)(x, T) = f(x, T) \int_{\Omega} f(x_*, T_*)\,d\Omega_*$ of the
Boltzmann–Povzner operator (Eq. (2.24)). -/
@[expose] def boltzmannLossOp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  f x T * ∫ p in omegaPhase d, f p.1 p.2

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boltzmannLossOp`. -/
theorem boltzmannLossOp_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boltzmannLossOp f x T = f x T * ∫ p in omegaPhase d, f p.1 p.2 := rfl

/-- When $f$ has unit mass $\int_{\Omega} f(x_*, T_*)\,d\Omega_* = 1$,
`Papers.«arxiv-2512.13522».boltzmannLossOp` simplifies to $f(x, T)$ (Eq. (2.24)). -/
theorem boltzmannLossOp_eq_self_of_integral_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hmass : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boltzmannLossOp f x T = f x T := by
  rw [boltzmannLossOp_def, hmass, mul_one]

/-- Strong gain part $Q^+(f,f)(x, T) = \mathbb{E}\bigl[\int_{\Omega} f(x, {}^{\prime}T)\,
f(x_*, {}^{\prime}T_*)\,J^{-1}\,d\Omega_*\bigr]$ (Eq. (2.25)) parameterized by
pre-collisional inverse temperature maps and Jacobian determinant $J$. -/
@[expose] def boltzmannGainOp {d : ℕ}
    (invLeft invRight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (jacDet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  ∫ ξp, (∫ p in omegaPhase d,
    f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
      (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) ∂νξ

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boltzmannGainOp`. -/
theorem boltzmannGainOp_def {d : ℕ}
    (invLeft invRight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (jacDet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boltzmannGainOp invLeft invRight jacDet νξ f x T =
      ∫ ξp, (∫ p in omegaPhase d,
        f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
          (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) ∂νξ := rfl

/-- Strong Boltzmann–Povzner operator $Q(f,f)(x, T) = Q^+(f,f)(x, T) - Q^-(f,f)(x, T)$
(Eq. (2.26)). -/
@[expose] def boltzmannPovznerOp {d : ℕ}
    (invLeft invRight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (jacDet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  boltzmannGainOp invLeft invRight jacDet νξ f x T - boltzmannLossOp f x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boltzmannPovznerOp`. -/
theorem boltzmannPovznerOp_def {d : ℕ}
    (invLeft invRight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (jacDet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    boltzmannPovznerOp invLeft invRight jacDet νξ f x T =
      boltzmannGainOp invLeft invRight jacDet νξ f x T - boltzmannLossOp f x T := rfl

/-- Linear temperature-exchange map $(T, T_*) \mapsto ((1 - \lambda)T + \lambda T_*,
\mu T + (1 - \mu) T_*)$ in the active interaction sector $\chi_{\mathcal{F}} = 1, \sigma = 0$. -/
@[expose] def activeTempLinear (lam mu : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![1 - lam, lam; mu, 1 - mu]

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».activeTempLinear`. -/
theorem activeTempLinear_def (lam mu : ℝ) (p : ℝ × ℝ) :
    activeTempLinear lam mu p = ((1 - lam) * p.1 + lam * p.2, mu * p.1 + (1 - mu) * p.2) :=
  Matrix.toLin_finTwoProd_apply (1 - lam) lam mu (1 - mu) p

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».activeTempLinear`. -/
@[simp, grind =]
theorem activeTempLinear_apply (lam mu : ℝ) (p : ℝ × ℝ) :
    activeTempLinear lam mu p = ((1 - lam) * p.1 + lam * p.2, mu * p.1 + (1 - mu) * p.2) :=
  activeTempLinear_def lam mu p

/-- Determinant of the active temperature-exchange linear map:
$\det \begin{pmatrix} 1 - \lambda & \lambda \\ \mu & 1 - \mu \end{pmatrix} = 1 - \lambda - \mu$.
-/
theorem activeTempLinear_det (lam mu : ℝ) :
    LinearMap.det (activeTempLinear lam mu) = 1 - lam - mu := by
  rw [activeTempLinear, LinearMap.det_toLin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  ring

/-- Injectivity of `Papers.«arxiv-2512.13522».activeTempLinear` whenever $\lambda + \mu \ne 1$. -/
theorem activeTempLinear_injective {lam mu : ℝ} (hne : 1 - lam - mu ≠ 0) :
    Function.Injective (activeTempLinear lam mu) := by
  intro p q hpq
  simp only [activeTempLinear_apply, Prod.mk.injEq] at hpq
  have h1 : (1 - lam - mu) * p.1 = (1 - lam - mu) * q.1 := by
    calc (1 - lam - mu) * p.1
        = (1 - mu) * ((1 - lam) * p.1 + lam * p.2) - lam * (mu * p.1 + (1 - mu) * p.2) := by ring
      _ = (1 - mu) * ((1 - lam) * q.1 + lam * q.2) - lam * (mu * q.1 + (1 - mu) * q.2) := by
          rw [hpq.1, hpq.2]
      _ = (1 - lam - mu) * q.1 := by ring
  have h2 : (1 - lam - mu) * p.2 = (1 - lam - mu) * q.2 := by
    calc (1 - lam - mu) * p.2
        = -mu * ((1 - lam) * p.1 + lam * p.2) + (1 - lam) * (mu * p.1 + (1 - mu) * p.2) := by ring
      _ = -mu * ((1 - lam) * q.1 + lam * q.2) + (1 - lam) * (mu * q.1 + (1 - mu) * q.2) := by
          rw [hpq.1, hpq.2]
      _ = (1 - lam - mu) * q.2 := by ring
  exact Prod.ext (mul_left_cancel₀ hne h1) (mul_left_cancel₀ hne h2)

/-- Change-of-variables formula (Eq. (2.25)) for the active temperature-exchange linear
map when $\lambda + \mu \ne 1$: integrating $g$ over $\Phi_{\lambda,\mu}(S)$ scales the
Lebesgue area element by the constant Jacobian determinant $|1 - \lambda - \mu|$. -/
theorem setIntegral_activeTempLinear_image {lam mu : ℝ} (hne : 1 - lam - mu ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (g : ℝ × ℝ → ℝ) :
    ∫ z in (activeTempLinear lam mu) '' S, g z =
      ∫ w in S, |1 - lam - mu| * g (activeTempLinear lam mu w) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (activeTempLinear lam mu).toContinuousLinearMap
  have hdet : L.det = 1 - lam - mu := by
    change LinearMap.det (activeTempLinear lam mu) = 1 - lam - mu
    exact activeTempLinear_det lam mu
  have hinj : InjOn (activeTempLinear lam mu) S :=
    (activeTempLinear_injective hne).injOn
  refine TauCeti.integral_image_eq_integral_of_eq_abs_det_smul hS hinj
    (fun w _ ↦ L.differentiableAt) fun w _ ↦ ?_
  have hfderiv : fderiv ℝ (activeTempLinear lam mu) w = L := L.fderiv
  rw [hfderiv, hdet, smul_eq_mul]

/-- Canonical short weak form of the Boltzmann–Povzner operator (Eq. (2.28)):
$\langle Q(f,f), \varphi \rangle = \mathbb{E}\bigl[\int_{\Omega \times \Omega}
(\varphi(x, T') - \varphi(x, T))\,f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_*\bigr]$. -/
@[expose] def boltzmannPovznerWeak {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ ξp, (∫ q in omegaPhase d ×ˢ omegaPhase d,
    (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.1 q.1.2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∂νξ

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boltzmannPovznerWeak`. -/
theorem boltzmannPovznerWeak_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    boltzmannPovznerWeak F lam mu σ νξ f φ =
      ∫ ξp, (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.1 q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∂νξ := rfl

/-- Symmetrized weak form of the Boltzmann–Povzner operator (Eq. (2.27)):
$\mathbb{E}\bigl[\frac{1}{2}\int_{\Omega \times \Omega}(\varphi(x, T') + \varphi(x_*, T_*') -
\varphi(x, T) - \varphi(x_*, T_*))\,f(x, T)\,f(x_*, T_*)\,d\Omega\,d\Omega_*\bigr]$. -/
@[expose] def boltzmannPovznerWeakSymm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ ξp, ((1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) +
     φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.2) -
     φ q.1.1 q.1.2 - φ q.2.1 q.2.2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∂νξ

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm`. -/
theorem boltzmannPovznerWeakSymm_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    boltzmannPovznerWeakSymm F lam mu σ νξ f φ =
      ∫ ξp, ((1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) +
         φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.2) -
         φ q.1.1 q.1.2 - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∂νξ := rfl

private lemma measure_map_prodComm_omegaProd (d : ℕ) :
    Measure.map (MeasurableEquiv.prodComm :
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ))
      ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) =
    (volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d) := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) :=
    MeasurableEquiv.prodComm
  have hmap : Measure.map e (volume.prod volume) = volume.prod volume := by
    have hfn : (⇑e : _ → _) = Prod.swap := rfl
    rw [hfn]
    exact Measure.prod_swap
  have hpre : e ⁻¹' (omegaPhase d ×ˢ omegaPhase d) = omegaPhase d ×ˢ omegaPhase d := by
    ext q
    simp only [Set.mem_preimage, Set.mem_prod, mem_omegaPhase_iff]
    change 0 < q.2.2 ∧ 0 < q.1.2 ↔ 0 < q.1.2 ∧ 0 < q.2.2
    exact and_comm
  calc Measure.map e ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d))
      = Measure.map e ((volume.prod volume).restrict (e ⁻¹' (omegaPhase d ×ˢ omegaPhase d))) := by
        rw [hpre]
    _ = (Measure.map e (volume.prod volume)).restrict (omegaPhase d ×ˢ omegaPhase d) :=
        (e.restrict_map (volume.prod volume) (omegaPhase d ×ˢ omegaPhase d)).symm
    _ = (volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d) := by rw [hmap]

private lemma swap_phase_prod_integral {d : ℕ}
    (h : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) :
    ∫ q in omegaPhase d ×ˢ omegaPhase d, h q.swap =
      ∫ q in omegaPhase d ×ˢ omegaPhase d, h q := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) :=
    MeasurableEquiv.prodComm
  calc ∫ q in omegaPhase d ×ˢ omegaPhase d, h (e q)
      = ∫ q, h q ∂(Measure.map e ((volume.prod volume).restrict
          (omegaPhase d ×ˢ omegaPhase d))) :=
        (e.measurableEmbedding.integral_map h).symm
    _ = ∫ q in omegaPhase d ×ˢ omegaPhase d, h q := by
        rw [measure_map_prodComm_omegaProd]
        rfl

/-- **Equivalence of symmetrized and unsymmetrized weak Boltzmann–Povzner forms
(Eq. (2.27) = Eq. (2.28))**: whenever the binary noise law $\nu_\xi$ is
exchangeable ($\nu_\xi.\mathrm{map}(\mathrm{swap}) = \nu_\xi$, e.g., i.i.d. $(\xi, \xi_*)$) and
the single-particle test increment is integrable on $\Omega \times \Omega$ for every noise pair,
`Papers.«arxiv-2512.13522».boltzmannPovznerWeakSymm` equals
`Papers.«arxiv-2512.13522».boltzmannPovznerWeak`. -/
theorem boltzmannPovznerWeakSymm_eq_boltzmannPovznerWeak {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    {νξ : Measure (ℝ × ℝ)} (hνξ : νξ.map Prod.swap = νξ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hint : ∀ ξ : ℝ, IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ) - φ q.1.1 q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) volume)
    (hint_nu : Integrable
      (fun ξp : ℝ × ℝ ↦ ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.1 q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) νξ) :
    boltzmannPovznerWeakSymm F lam mu σ νξ f φ =
      boltzmannPovznerWeak F lam mu σ νξ f φ := by
  let I : ℝ → ℝ := fun ξ ↦ ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ) - φ q.1.1 q.1.2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  have hswap_inner : ∀ ξ₂ : ℝ,
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) = I ξ₂ := fun ξ₂ ↦ by
    have hrew : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        (φ q.swap.1.1 (tempUpdateLeft F lam mu σ q.swap.1.1 q.swap.2.1 q.swap.1.2 q.swap.2.2 ξ₂) -
          φ q.swap.1.1 q.swap.1.2) * (f q.swap.1.1 q.swap.1.2 * f q.swap.2.1 q.swap.2.2) := by
      intro q
      simp only [Prod.fst_swap, Prod.snd_swap, tempUpdateRight_eq_swap]
      ring
    simp_rw [hrew]
    exact swap_phase_prod_integral
      (fun q ↦ (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.1.1 q.1.2) *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2))
  have hint2 : ∀ ξ₂ : ℝ, IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) volume := fun ξ₂ ↦ by
    let e : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) :=
      MeasurableEquiv.prodComm
    have hcomp : IntegrableOn
        ((fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.1.1 q.1.2) *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2)) ∘ e)
        (omegaPhase d ×ˢ omegaPhase d) (volume.prod volume) := by
      rw [IntegrableOn, ← e.measurableEmbedding.integrable_map_iff,
        measure_map_prodComm_omegaProd]
      exact hint ξ₂
    refine hcomp.congr_fun (fun q _ ↦ ?_)
      ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))
    change (φ q.swap.1.1
          (tempUpdateLeft F lam mu σ q.swap.1.1 q.swap.2.1 q.swap.1.2 q.swap.2.2 ξ₂) -
        φ q.swap.1.1 q.swap.1.2) * (f q.swap.1.1 q.swap.1.2 * f q.swap.2.1 q.swap.2.2) =
      (φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξ₂) - φ q.2.1 q.2.2) *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)
    simp only [Prod.fst_swap, Prod.snd_swap, tempUpdateRight_eq_swap]
    ring
  have houter : ∀ ξp : ℝ × ℝ,
      ((1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) +
         φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.2) -
         φ q.1.1 q.1.2 - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      (1 / 2 : ℝ) * (I ξp.1 + I ξp.2) := fun ξp ↦ by
    have hsplit : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) +
         φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.2) -
         φ q.1.1 q.1.2 - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        (φ q.1.1 (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.1 q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
        (φ q.2.1 (tempUpdateRight F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.2) - φ q.2.1 q.2.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) := fun q ↦ by ring
    simp_rw [hsplit]
    rw [integral_add (hint ξp.1) (hint2 ξp.2), hswap_inner ξp.2]
  rw [boltzmannPovznerWeakSymm_def, boltzmannPovznerWeak_def]
  simp_rw [houter]
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hswap_nu : ∫ ξp, I ξp.2 ∂νξ = ∫ ξp, I ξp.1 ∂νξ := by
    calc ∫ ξp, I ξp.2 ∂νξ
        = ∫ ξp, I (Prod.swap ξp).1 ∂νξ := rfl
      _ = ∫ ζp, I ζp.1 ∂(νξ.map Prod.swap) := (hemb.integral_map (fun ζp ↦ I ζp.1)).symm
      _ = ∫ ζp, I ζp.1 ∂νξ := by rw [hνξ]
  have hhalf : ∀ ξp : ℝ × ℝ, (1 / 2 : ℝ) * (I ξp.1 + I ξp.2) =
      (1 / 2 : ℝ) * I ξp.1 + (1 / 2 : ℝ) * I ξp.2 := fun ξp ↦ by ring
  simp_rw [hhalf]
  have hI1 : Integrable (fun ξp : ℝ × ℝ ↦ I ξp.1) νξ := hint_nu
  have hI2 : Integrable (fun ξp : ℝ × ℝ ↦ I ξp.2) νξ := by
    have hcomp : Integrable ((fun ζp : ℝ × ℝ ↦ I ζp.1) ∘ Prod.swap) νξ :=
      (hemb.integrable_map_iff).mp (by rwa [hνξ])
    exact hcomp
  rw [integral_add (hI1.const_mul (1 / 2)) (hI2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, hswap_nu]
  ring

/-- Mass conservation under the weak Boltzmann–Povzner operator: pairing with the constant test
function $\varphi \equiv 1$ yields $0$. -/
theorem boltzmannPovznerWeak_const_one {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ _ ↦ 1) = 0 := by
  simp [boltzmannPovznerWeak_def]

end BoltzmannPovznerOperator

/-! ### Combined kinetic formulation and stationary equilibrium witness -/

section CombinedKineticEquation

/-- Scaled weak kinetic formulation (Eq. (4.9)) of the combined CAST dynamics
$\partial_t f - \mathcal{L}(f) = \gamma\,Q(f, f)$ on time set $I$ against test function class
$\Phi$. -/
@[expose] def IsCASTWeakSolutionScaled {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Φ : Set (EuclideanSpace ℝ (Fin d) → ℝ → ℝ)) (I : Set ℝ) : Prop :=
  ∀ φ ∈ Φ, ∀ t ∈ I,
    HasDerivAt (fun s ↦ ∫ p in omegaPhase d, f s p.1 p.2 * φ p.1 p.2)
      (explorationWeak F η ν (f t) φ +
        γ * boltzmannPovznerWeak F lam mu σ νξ (f t) φ) t

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».IsCASTWeakSolutionScaled`. -/
theorem isCASTWeakSolutionScaled_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Φ : Set (EuclideanSpace ℝ (Fin d) → ℝ → ℝ)) (I : Set ℝ) :
    IsCASTWeakSolutionScaled F η ν lam mu σ νξ γ f Φ I ↔
      ∀ φ ∈ Φ, ∀ t ∈ I,
        HasDerivAt (fun s ↦ ∫ p in omegaPhase d, f s p.1 p.2 * φ p.1 p.2)
          (explorationWeak F η ν (f t) φ +
            γ * boltzmannPovznerWeak F lam mu σ νξ (f t) φ) t := Iff.rfl

/-- Unscaled weak kinetic formulation (Eq. (2.29)) $\partial_t f - \mathcal{L}(f) =
Q(f, f)$, corresponding to $\gamma = 1$. -/
@[expose] def IsCASTWeakSolution {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Φ : Set (EuclideanSpace ℝ (Fin d) → ℝ → ℝ)) (I : Set ℝ) : Prop :=
  IsCASTWeakSolutionScaled F η ν lam mu σ νξ 1 f Φ I

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».IsCASTWeakSolution`. -/
theorem isCASTWeakSolution_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Φ : Set (EuclideanSpace ℝ (Fin d) → ℝ → ℝ)) (I : Set ℝ) :
    IsCASTWeakSolution F η ν lam mu σ νξ f Φ I ↔
      IsCASTWeakSolutionScaled F η ν lam mu σ νξ 1 f Φ I := Iff.rfl

/-- **Stationary Boltzmann–Gibbs equilibrium witness**: in the pure-exploration regime
($\gamma = 0$), any time-independent fiberwise Boltzmann–Gibbs equilibrium
$f(x, T, t) = f^\infty_{\mathcal{F}, m}(x, T)$ solves the weak kinetic CAST equation
`Papers.«arxiv-2512.13522».IsCASTWeakSolutionScaled` for every test function family $\Phi$. -/
theorem exists_stationary_castWeakSolution {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ → ℝ) (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (m : ℝ → ℝ)
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (Φ : Set (EuclideanSpace ℝ (Fin d) → ℝ → ℝ)) :
    IsCASTWeakSolutionScaled F η ν lam mu σ νξ 0
      (fun _ x T ↦ fiberGibbsEquilibrium F m x T) Φ Set.univ := by
  rw [isCASTWeakSolutionScaled_def]
  intro φ _ t _
  have hexpl : explorationWeak F η ν (fiberGibbsEquilibrium F m) φ = 0 := by
    rw [explorationWeak_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun T hT ↦ ?_
    have hop : ∀ x : EuclideanSpace ℝ (Fin d),
        explorationOp F η ν (fiberGibbsEquilibrium F m) x T * φ x T = 0 := fun x ↦ by
      rw [explorationOp_fiberGibbs_eq_zero F η ν m x hT, zero_mul]
    simp_rw [hop, integral_zero]
  rw [hexpl, zero_mul, add_zero]
  exact hasDerivAt_const t _

end CombinedKineticEquation

end Papers.arxiv_2512_13522

end
