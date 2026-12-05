module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, "Hierarchical Gaussian Random
   Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential
   Equation and The Karhunen-Loève Decomposition", arXiv:2503.13830 (v1),
   https://arxiv.org/abs/2503.13830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2503_13830.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multilevel Delayed Acceptance MCMC and Mixed Finite Element Darcy Flow

This module formalizes Sections 4 and 5 of Sohail Reddy's paper (`bayes.tex`, lines 1–78;
`problem.tex`, lines 1–47; `results.tex`, line 9):

* Multilevel Monte Carlo (MLMC) telescoping decomposition (`Eq:ML:Expectation`), level-difference
  estimators (`Eq:ML:Y`), integrated autocorrelation time (`Eq:IACT`, `Eq:NormAutoCorr`), effective
  level cost (`Eq:EffecCost`), and Cauchy–Schwarz optimal sample allocation
  (`Eq:EffectiveSampleSize`),
* Preconditioned Crank–Nicolson (pCN) proposals, prior invariance, and Remark 1 establishing exact
  detailed balance $\nu(\xi^C) q(\xi^P \mid \xi^C) = \nu(\xi^P) q(\xi^C \mid \xi^P)$,
* Algorithm 1 (Multi-Level Delayed Acceptance, `Alg:HMCMC`), two-stage posterior detailed balance,
  and Remark 2 reducing level $\ell = 0$ to standard single-level Metropolis–Hastings,
* Mixed finite element saddle-point system for Darcy's equations (`Eq:GovEq:Saddle`),
  non-singularity via the Schur complement $B_h M_h(k)^{-1} B_h^T$, and exact discrete mass
  conservation $B_h u_h = 0$, together with a concrete 2-level non-vacuity witness.

## Main declarations

* `Papers.arxiv_2503_13830.mlmcTelescopingExpectation_eq`: telescoping decomposition
  `Eq:ML:Expectation`.
* `Papers.arxiv_2503_13830.mlmcTotalCost_ge_optimal`: Cauchy–Schwarz optimality of the MLMC
  sample allocation `Eq:EffectiveSampleSize`.
* `Papers.arxiv_2503_13830.pcn_detailed_balance`: Remark 1 detailed balance of the pCN kernel.
* `Papers.arxiv_2503_13830.mlda_two_stage_detailed_balance` and
  `Papers.arxiv_2503_13830.mldaAcceptanceRatio_level_zero`: Algorithm 1 and Remark 2.
* `Papers.arxiv_2503_13830.darcySaddleMatrix_isUnit` and
  `Papers.arxiv_2503_13830.darcySaddle_solve`: invertibility and Schur-complement solution of
  the mixed finite element Darcy saddle-point system `Eq:GovEq:Saddle`.

## Source correspondence

* `bayes.tex`, Section 4 (`sec:MCMC`, lines 17–77): Eqs. `Eq:ML:Expectation`, `Eq:ML:Y`,
  `Eq:EffectiveSampleSize`, `Eq:EffecCost`, `Eq:IACT`, `Eq:NormAutoCorr`, Remark 1, Algorithm 1
  (`Alg:HMCMC`), Remark 2.
* `problem.tex`, Section 5 (`sec:Darcy`, lines 6–46): Eqs. `Eq:GovEq`, `Eq:GovEq:Mixed`,
  `Eq:GovEq:Saddle`, `Eq:MassFlux`.
* `results.tex`, Section 6.1 (`subsec:problem`, line 9): Gaussian observation likelihood
  $\mathcal{L}(y_{\mathrm{obs}} \mid \xi) = \exp(-\|\mathcal{F}(\xi) - y_{\mathrm{obs}}\|^2 /
  (2\sigma_\eta^2))$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

section MLMCAllocation

/-- Multilevel telescoping decomposition
$\mathbb{E}_{\pi_0}[Q_0] + \sum_{\ell=1}^L (\mathbb{E}_{\pi_\ell}[Q_\ell] -
\mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}])$ (`Eq:ML:Expectation`). -/
def mlmcTelescopingExpectation (E : ℕ → ℝ) (L : ℕ) : ℝ :=
  E 0 + ∑ ℓ ∈ Finset.Icc 1 L, (E ℓ - E (ℓ - 1))

/-- Exact telescoping identity `Eq:ML:Expectation`:
$\mathbb{E}_{\pi_0}[Q_0] + \sum_{\ell=1}^L (\mathbb{E}_{\pi_\ell}[Q_\ell] -
\mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}]) = \mathbb{E}_{\pi_L}[Q_L]$. -/
theorem mlmcTelescopingExpectation_eq (E : ℕ → ℝ) (L : ℕ) :
    mlmcTelescopingExpectation E L = E L := by
  unfold mlmcTelescopingExpectation
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.add_sub_cancel]
    linarith

/-- Monte Carlo level-difference estimator
$\widehat{Y}_\ell^{N_\ell} = \frac{1}{N_\ell}\sum_{i=1}^{N_\ell} Y_\ell^{(i)}$ (`Eq:ML:Y`). -/
def mlmcLevelDiffEstimator (Y : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, Y i

/-- Normalized autocorrelation estimate $\rho_Q(\chi)$ at lag $\chi$ (`Eq:NormAutoCorr`). -/
def normAutoCorrEstimate (N M : ℕ) (Q : ℕ → ℝ) (μQ σQ : ℝ) (χ : ℕ) : ℝ :=
  (1 / ((N : ℝ) - (χ : ℝ))) *
    ∑ i ∈ Finset.Icc 1 M, ((Q i - μQ) * (Q (i + χ) - μQ)) / (σQ ^ 2)

/-- Integrated autocorrelation time $\tau = 1 + 2 \sum_{\chi=1}^M \rho_Q(\chi)$ (`Eq:IACT`). -/
def iactEstimate (M : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ χ ∈ Finset.Icc 1 M, ρ χ

/-- Effective computational cost per independent sample of $Y_\ell$:
$C_\ell^{\mathrm{eff}} = \lceil\tau_\ell\rceil (C_\ell + \lceil\tau_{\ell-1}\rceil C_{\ell-1})$
for $\ell \ge 1$ and $\lceil\tau_0\rceil C_0$ at $\ell = 0$ (`Eq:EffecCost`). -/
def effectiveLevelCost (τ C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (Nat.ceil (τ ℓ) : ℝ) *
    (C ℓ + if ℓ = 0 then 0 else (Nat.ceil (τ (ℓ - 1)) : ℝ) * C (ℓ - 1))

/-- Optimal multilevel sample allocation $N_\ell$ for MSE tolerance $\varepsilon^2$
(`Eq:EffectiveSampleSize`). -/
def optimalSampleSize (ε : ℝ) (V C_eff : ℕ → ℝ) (L ℓ : ℕ) : ℝ :=
  (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) *
    Real.sqrt (V ℓ / C_eff ℓ)

/-- Total estimator variance $\sum_{\ell=0}^L V_\ell / N_\ell$. -/
def mlmcTotalVariance (V N : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), V ℓ / N ℓ

/-- Total computational cost $\sum_{\ell=0}^L N_\ell C_\ell^{\mathrm{eff}}$. -/
def mlmcTotalCost (N C_eff : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), N ℓ * C_eff ℓ

/-- At the optimal sample allocation `Eq:EffectiveSampleSize`, the multilevel estimator variance
equals $\varepsilon^2 / 2$. -/
theorem mlmcTotalVariance_optimal {ε : ℝ} (hε : ε ≠ 0) {V C_eff : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 < V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 < C_eff ℓ) :
    mlmcTotalVariance V (optimalSampleSize ε V C_eff L) L = ε ^ 2 / 2 := by
  unfold mlmcTotalVariance optimalSampleSize
  set S : ℝ := ∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)
  have hSpos : 0 < S := Finset.sum_pos
    (fun k hk ↦ Real.sqrt_pos.mpr (mul_pos (hV k hk) (hC k hk)))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩
  have hterm : ∀ ℓ ∈ Finset.range (L + 1),
      V ℓ / ((2 / ε ^ 2) * S * Real.sqrt (V ℓ / C_eff ℓ)) =
        (ε ^ 2 / (2 * S)) * Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hVℓ : 0 < V ℓ := hV ℓ hℓ
    have hCℓ : 0 < C_eff ℓ := hC ℓ hℓ
    have hsq1 : Real.sqrt (V ℓ) * Real.sqrt (V ℓ) = V ℓ := Real.mul_self_sqrt hVℓ.le
    rw [Real.sqrt_div hVℓ.le, Real.sqrt_mul hVℓ.le]
    have hneV : Real.sqrt (V ℓ) ≠ 0 := (Real.sqrt_pos.mpr hVℓ).ne'
    have hneC : Real.sqrt (C_eff ℓ) ≠ 0 := (Real.sqrt_pos.mpr hCℓ).ne'
    have hneS : S ≠ 0 := hSpos.ne'
    calc
      V ℓ / ((2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)))
          = (Real.sqrt (V ℓ) * Real.sqrt (V ℓ)) /
              ((2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ))) := by rw [hsq1]
      _ = (ε ^ 2 / (2 * S)) * (Real.sqrt (V ℓ) * Real.sqrt (C_eff ℓ)) := by
            field_simp [hε, hneS, hneV, hneC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change (ε ^ 2 / (2 * S)) * S = ε ^ 2 / 2
  have hneS : S ≠ 0 := hSpos.ne'
  field_simp [hneS]

/-- At the optimal sample allocation `Eq:EffectiveSampleSize`, the total computational cost equals
$\frac{2}{\varepsilon^2} \left(\sum_{k=0}^L \sqrt{V_k C_k^{\mathrm{eff}}}\right)^2$. -/
theorem mlmcTotalCost_optimal (ε : ℝ) {V C_eff : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 < C_eff ℓ) :
    mlmcTotalCost (optimalSampleSize ε V C_eff L) C_eff L =
      (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 := by
  unfold mlmcTotalCost optimalSampleSize
  set S : ℝ := ∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)
  have hterm : ∀ ℓ ∈ Finset.range (L + 1),
      ((2 / ε ^ 2) * S * Real.sqrt (V ℓ / C_eff ℓ)) * C_eff ℓ =
        ((2 / ε ^ 2) * S) * Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hVℓ : 0 ≤ V ℓ := hV ℓ hℓ
    have hCℓ : 0 < C_eff ℓ := hC ℓ hℓ
    have hsqC : Real.sqrt (C_eff ℓ) * Real.sqrt (C_eff ℓ) = C_eff ℓ := Real.mul_self_sqrt hCℓ.le
    rw [Real.sqrt_div hVℓ, Real.sqrt_mul hVℓ]
    have hneC : Real.sqrt (C_eff ℓ) ≠ 0 := (Real.sqrt_pos.mpr hCℓ).ne'
    calc
      (2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)) * C_eff ℓ
          = (2 / ε ^ 2) * S * (Real.sqrt (V ℓ) / Real.sqrt (C_eff ℓ)) *
              (Real.sqrt (C_eff ℓ) * Real.sqrt (C_eff ℓ)) := by rw [hsqC]
      _ = ((2 / ε ^ 2) * S) * (Real.sqrt (V ℓ) * Real.sqrt (C_eff ℓ)) := by
            field_simp [hneC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change ((2 / ε ^ 2) * S) * S = (2 / ε ^ 2) * S ^ 2
  ring

/-- Cauchy–Schwarz optimality of `optimalSampleSize`: any positive allocation $(n_\ell)$ achieving
total variance $\sum_{\ell=0}^L V_\ell / n_\ell \le \varepsilon^2 / 2$ incurs total cost at
least as large as `optimalSampleSize`. -/
theorem mlmcTotalCost_ge_optimal {ε : ℝ} (hε : ε ≠ 0) {V C_eff n : ℕ → ℝ} {L : ℕ}
    (hV : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ V ℓ)
    (hC : ∀ ℓ ∈ Finset.range (L + 1), 0 ≤ C_eff ℓ)
    (hn : ∀ ℓ ∈ Finset.range (L + 1), 0 < n ℓ)
    (hvar : mlmcTotalVariance V n L ≤ ε ^ 2 / 2) :
    (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
      mlmcTotalCost n C_eff L := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1))
    (fun ℓ ↦ Real.sqrt (V ℓ / n ℓ)) (fun ℓ ↦ Real.sqrt (n ℓ * C_eff ℓ))
  have hprod : ∀ ℓ ∈ Finset.range (L + 1),
      Real.sqrt (V ℓ / n ℓ) * Real.sqrt (n ℓ * C_eff ℓ) = Real.sqrt (V ℓ * C_eff ℓ) := by
    intro ℓ hℓ
    have hnℓ : 0 < n ℓ := hn ℓ hℓ
    rw [← Real.sqrt_mul (div_nonneg (hV ℓ hℓ) hnℓ.le)]
    congr 1
    field_simp [hnℓ.ne']
  have hsq1 : ∀ ℓ ∈ Finset.range (L + 1), Real.sqrt (V ℓ / n ℓ) ^ 2 = V ℓ / n ℓ := fun ℓ hℓ ↦
    Real.sq_sqrt (div_nonneg (hV ℓ hℓ) (hn ℓ hℓ).le)
  have hsq2 : ∀ ℓ ∈ Finset.range (L + 1), Real.sqrt (n ℓ * C_eff ℓ) ^ 2 = n ℓ * C_eff ℓ :=
    fun ℓ hℓ ↦ Real.sq_sqrt (mul_nonneg (hn ℓ hℓ).le (hC ℓ hℓ))
  rw [Finset.sum_congr rfl hprod, Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2] at hcs
  change (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
    mlmcTotalVariance V n L * mlmcTotalCost n C_eff L at hcs
  have hcost_nonneg : 0 ≤ mlmcTotalCost n C_eff L := Finset.sum_nonneg fun ℓ hℓ ↦
    mul_nonneg (hn ℓ hℓ).le (hC ℓ hℓ)
  have h1 : (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2 ≤
      (ε ^ 2 / 2) * mlmcTotalCost n C_eff L :=
    hcs.trans (mul_le_mul_of_nonneg_right hvar hcost_nonneg)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  calc
    (2 / ε ^ 2) * (∑ k ∈ Finset.range (L + 1), Real.sqrt (V k * C_eff k)) ^ 2
        ≤ (2 / ε ^ 2) * ((ε ^ 2 / 2) * mlmcTotalCost n C_eff L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = mlmcTotalCost n C_eff L := by field_simp [hε]

end MLMCAllocation

section PCNAndMLDA

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Preconditioned Crank–Nicolson (pCN) proposal
$\xi^P = \sqrt{1 - \beta^2}\,\xi^C + \beta \breve{\xi}$ (`bayes.tex`, line 46). -/
def pcnProposal (β : ℝ) (ξ_C ξ_breve : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (1 - β ^ 2) • ξ_C + β • ξ_breve

/-- Conditional on $\xi^C$, when $\breve{\xi} \sim \mathcal{N}(0, \mathcal{C})$ with
$\mathcal{C} \succeq 0$, the pCN proposal has law
$\mathcal{N}(\sqrt{1 - \beta^2}\,\xi^C, \beta^2 \mathcal{C})$ (`bayes.tex`, line 48). -/
theorem hasLaw_pcnProposal_given_current {P : Measure Ω}
    {ξ_breve : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hbreve : HasLaw ξ_breve (multivariateGaussian 0 C) P)
    (β : ℝ) (ξ_C : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ pcnProposal β ξ_C (ξ_breve ω))
      (multivariateGaussian (Real.sqrt (1 - β ^ 2) • ξ_C) (β ^ 2 • C)) P where
  aemeasurable := by
    have hmeas :
        Measurable (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) := by
      fun_prop
    exact hmeas.comp_aemeasurable hbreve.aemeasurable
  map_eq := by
    have hmeas :
        Measurable (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) := by
      fun_prop
    have hcomp : (fun ω ↦ pcnProposal β ξ_C (ξ_breve ω)) =
        (fun z ↦ Real.sqrt (1 - β ^ 2) • ξ_C + β • z) ∘ ξ_breve := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hbreve.aemeasurable,
      hbreve.map_eq]
    simpa only [smul_zero, add_zero] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hC (Real.sqrt (1 - β ^ 2) • ξ_C) β

/-- Prior invariance of the pCN transition: if $\xi^C \sim \mathcal{N}(0, \mathcal{C})$ and
$\breve{\xi} \sim \mathcal{N}(0, \mathcal{C})$ are independent ($\mathcal{C} \succeq 0$ and
$\beta^2 \le 1$), then $\xi^P \sim \mathcal{N}(0, \mathcal{C})$. -/
theorem hasLaw_pcnProposal_stationary {P : Measure Ω}
    {ξ_C ξ_breve : Ω → EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hξC : HasLaw ξ_C (multivariateGaussian 0 C) P)
    (hbreve : HasLaw ξ_breve (multivariateGaussian 0 C) P)
    (hindep : IndepFun ξ_C ξ_breve P) {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    HasLaw (fun ω ↦ pcnProposal β (ξ_C ω) (ξ_breve ω)) (multivariateGaussian 0 C) P := by
  let A : Matrix ι ι ℝ := Real.sqrt (1 - β ^ 2) • (1 : Matrix ι ι ℝ)
  let B : Matrix ι ι ℝ := β • (1 : Matrix ι ι ℝ)
  have hfun : (fun ω ↦ pcnProposal β (ξ_C ω) (ξ_breve ω)) =
      fun ω ↦ A.toEuclideanLin (ξ_C ω) + B.toEuclideanLin (ξ_breve ω) := by
    ext ω r
    simp [pcnProposal, A, B, Matrix.toEuclideanLin]
  have hcov : A * C * Aᵀ + B * C * Bᵀ = C := by
    have hsq : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
    simp only [A, B, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hsq, ← add_smul]
    ring_nf
    simp
  rw [hfun, ← hcov]
  exact hasLaw_add_toEuclideanLin_of_indepFun hξC hC hbreve hC hindep A B

/-- Prior Gaussian density $\nu(\xi)$ of $\mathcal{N}(0, \mathcal{C})$ (`bayes.tex`, line 51). -/
def pcnPriorDensity (C : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 C ξ

/-- pCN transition density $q(\xi^P \mid \xi^C)$ of
$\mathcal{N}(\sqrt{1 - \beta^2}\,\xi^C, \beta^2 \mathcal{C})$ (`bayes.tex`, line 51). -/
def pcnTransitionDensity (β : ℝ) (C : Matrix ι ι ℝ)
    (ξ_C ξ_P : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (Real.sqrt (1 - β ^ 2) • ξ_C) (β ^ 2 • C) ξ_P

/-- Remark 1 (`bayes.tex`, lines 50–52): for any positive-definite covariance $\mathcal{C}$ and
$\beta \neq 0$ with $\beta^2 \le 1$, the pCN proposal satisfies exact detailed balance with
respect to $\nu = \mathcal{N}(0, \mathcal{C})$:
$\nu(\xi^C)\,q(\xi^P \mid \xi^C) = \nu(\xi^P)\,q(\xi^C \mid \xi^P)$. -/
theorem pcn_detailed_balance {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ^ 2 ≤ 1)
    (ξ_C ξ_P : EuclideanSpace ℝ ι) :
    pcnPriorDensity C ξ_C * pcnTransitionDensity β C ξ_C ξ_P =
      pcnPriorDensity C ξ_P * pcnTransitionDensity β C ξ_P ξ_C := by
  simp only [pcnPriorDensity, pcnTransitionDensity,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  set s : ℝ := Real.sqrt (1 - β ^ 2)
  have hs2 : s ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hinv : (β ^ 2 • C)⁻¹ = (β ^ 2)⁻¹ • C⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ2, one_smul,
      Matrix.mul_nonsing_inv C hCdet]
  have hlin_inv : ∀ u : EuclideanSpace ℝ ι,
      (β ^ 2 • C)⁻¹.toEuclideanLin u = (β ^ 2)⁻¹ • C⁻¹.toEuclideanLin u := by
    intro u
    ext r
    change (((β ^ 2 • C)⁻¹) *ᵥ u.ofLp) r = ((β ^ 2)⁻¹ • (C⁻¹ *ᵥ u.ofLp)) r
    rw [hinv, Matrix.smul_mulVec]
  have hsymm_inner : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, C⁻¹.toEuclideanLin v⟫ = ⟪v, C⁻¹.toEuclideanLin u⟫ := by
    intro u v
    have hCinv_symm : C⁻¹ᵀ = C⁻¹ := Matrix.IsSymm.inv hC.posSemidef.isHermitian
    calc
      ⟪u, C⁻¹.toEuclideanLin v⟫
          = (C⁻¹ *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
      _ = u.ofLp ⬝ᵥ (C⁻¹ *ᵥ v.ofLp) := dotProduct_comm _ _
      _ = (u.ofLp ᵥ* C⁻¹ᵀ) ⬝ᵥ v.ofLp := by
            rw [hCinv_symm, dotProduct_mulVec]
      _ = (C⁻¹ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [vecMul_transpose]
      _ = ⟪v, C⁻¹.toEuclideanLin u⟫ := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
  have hexp_eq :
      -⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2 +
        -⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2 =
      -⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2 +
        -⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2 := by
    simp only [sub_zero, hlin_inv, inner_smul_right, inner_smul_left, starRingEnd_apply,
      star_trivial, inner_sub_left, inner_sub_right, map_sub, map_smul, hsymm_inner ξ_C ξ_P]
    field_simp [hβ2]
    linear_combination
      (⟪ξ_P, C⁻¹.toEuclideanLin ξ_P⟫ - ⟪ξ_C, C⁻¹.toEuclideanLin ξ_C⟫) * hs2
  calc
    (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2))
        = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-⟪ξ_C - 0, C⁻¹.toEuclideanLin (ξ_C - 0)⟫ / 2 +
            -⟪ξ_P - s • ξ_C, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_P - s • ξ_C)⟫ / 2) := by
          rw [Real.exp_add]
          ring
    _ = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2))) *
          Real.exp (-⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2 +
            -⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2) := by
          rw [hexp_eq]
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_P - 0, C⁻¹.toEuclideanLin (ξ_P - 0)⟫ / 2) *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (β ^ 2 • C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ξ_C - s • ξ_P, (β ^ 2 • C)⁻¹.toEuclideanLin (ξ_C - s • ξ_P)⟫ / 2)) := by
          rw [Real.exp_add]
          ring

/-- Multilevel Delayed Acceptance (MLDA) acceptance ratio (`Alg:HMCMC`, line 63):
$\alpha = \min\left\{1, \frac{\mathcal{L}_L(y_{\mathrm{obs}} \mid \widetilde{\xi}_L^P)
\mathcal{L}_\ell(y_{\mathrm{obs}} \mid \xi_\ell^C)}{\mathcal{L}_L(y_{\mathrm{obs}} \mid \xi_L^C)
\mathcal{L}_\ell(y_{\mathrm{obs}} \mid \xi_\ell^\star)}\right\}$. -/
def mldaAcceptanceRatio (L_f_prop L_f_curr L_c_curr L_c_star : ℝ) : ℝ :=
  min 1 ((L_f_prop * L_c_curr) / (L_f_curr * L_c_star))

/-- For nonnegative likelihoods and strictly positive denominators, the MLDA acceptance
probability lies in $[0, 1]$. -/
theorem mldaAcceptanceRatio_mem_Icc {L_f_prop L_f_curr L_c_curr L_c_star : ℝ}
    (h1 : 0 ≤ L_f_prop) (h2 : 0 < L_f_curr) (h3 : 0 ≤ L_c_curr) (h4 : 0 < L_c_star) :
    0 ≤ mldaAcceptanceRatio L_f_prop L_f_curr L_c_curr L_c_star ∧
      mldaAcceptanceRatio L_f_prop L_f_curr L_c_curr L_c_star ≤ 1 := by
  unfold mldaAcceptanceRatio
  refine ⟨le_min zero_le_one (div_nonneg (mul_nonneg h1 h3) (mul_pos h2 h4).le), min_le_left _ _⟩

/-- Remark 2 (`bayes.tex`, lines 73–77): on the coarsest level $\ell = 0$ (where no coarser
level screening is present, i.e. $\mathcal{L}_{-1} \equiv 1$), Algorithm 1 reduces to the
standard single-level Metropolis–Hastings acceptance ratio
$\alpha = \min\left\{1, \frac{\mathcal{L}_0(y_{\mathrm{obs}} \mid \xi_0^P)}
{\mathcal{L}_0(y_{\mathrm{obs}} \mid \xi_0^C)}\right\}$. -/
theorem mldaAcceptanceRatio_level_zero (L_0_prop L_0_curr : ℝ) :
    mldaAcceptanceRatio L_0_prop L_0_curr 1 1 = min 1 (L_0_prop / L_0_curr) := by
  simp [mldaAcceptanceRatio]

/-- Two-stage delayed acceptance detailed balance (`Alg:HMCMC`): when the proposal kernel
$q(y \mid x)$ is reversible with respect to the prior $\nu_L(x)$
($\nu_L(x) q(y \mid x) = \nu_L(y) q(x \mid y)$) and the coarse and fine likelihoods are
strictly positive, the two-stage delayed acceptance flux satisfies detailed balance with respect
to the unnormalized posterior $\widetilde{\pi}_L(x) = \mathcal{L}_L(x) \nu_L(x)$. -/
theorem mlda_two_stage_detailed_balance {ν_x ν_y q_xy q_yx Lc_x Lc_y Lf_x Lf_y : ℝ}
    (hrev : ν_x * q_xy = ν_y * q_yx)
    (hLcx : 0 < Lc_x) (hLcy : 0 < Lc_y) (hLfx : 0 < Lf_x) (hLfy : 0 < Lf_y) :
    (Lf_x * ν_x) * (q_xy * min 1 (Lc_y / Lc_x) * mldaAcceptanceRatio Lf_y Lf_x Lc_x Lc_y) =
      (Lf_y * ν_y) * (q_yx * min 1 (Lc_x / Lc_y) * mldaAcceptanceRatio Lf_x Lf_y Lc_y Lc_x) := by
  unfold mldaAcceptanceRatio
  have h1 : Lf_x * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y)) =
      min (Lf_x * min 1 (Lc_y / Lc_x)) (Lf_y * (min 1 (Lc_y / Lc_x) * (Lc_x / Lc_y))) := by
    rw [mul_min_of_nonneg _ _
      (mul_nonneg hLfx.le (le_min zero_le_one (div_nonneg hLcy.le hLcx.le)))]
    congr 1
    · ring
    · field_simp [hLfx.ne', hLcy.ne']
  have h2 : Lf_y * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x)) =
      min (Lf_y * min 1 (Lc_x / Lc_y)) (Lf_x * (min 1 (Lc_x / Lc_y) * (Lc_y / Lc_x))) := by
    rw [mul_min_of_nonneg _ _
      (mul_nonneg hLfy.le (le_min zero_le_one (div_nonneg hLcx.le hLcy.le)))]
    congr 1
    · ring
    · field_simp [hLfy.ne', hLcx.ne']
  have hc1 : min 1 (Lc_y / Lc_x) * (Lc_x / Lc_y) = min (Lc_x / Lc_y) 1 := by
    rw [min_mul_of_nonneg _ _ (div_nonneg hLcx.le hLcy.le)]
    congr 1
    · ring
    · field_simp [hLcx.ne', hLcy.ne']
  have hc2 : min 1 (Lc_x / Lc_y) * (Lc_y / Lc_x) = min (Lc_y / Lc_x) 1 := by
    rw [min_mul_of_nonneg _ _ (div_nonneg hLcy.le hLcx.le)]
    congr 1
    · ring
    · field_simp [hLcx.ne', hLcy.ne']
  calc
    (Lf_x * ν_x) * (q_xy * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y)))
        = (ν_x * q_xy) * (Lf_x * min 1 (Lc_y / Lc_x) * min 1 ((Lf_y * Lc_x) / (Lf_x * Lc_y))) := by
          ring
    _ = (ν_y * q_yx) * (Lf_y * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x))) := by
          rw [hrev, h1, h2, hc1, hc2, min_comm (Lc_x / Lc_y) 1, min_comm (Lc_y / Lc_x) 1, min_comm]
    _ = (Lf_y * ν_y) * (q_yx * min 1 (Lc_x / Lc_y) * min 1 ((Lf_x * Lc_y) / (Lf_y * Lc_x))) := by
          ring

end PCNAndMLDA

section DarcySaddlePoint

/-- Log-normal permeability field $k(x) = \exp(\theta(x))$ (`problem.tex`, line 22). -/
def logNormalPermeability (θ : ℝ) : ℝ :=
  Real.exp θ

/-- Log-normal permeability $k(x) = \exp(\theta(x))$ is strictly positive everywhere. -/
theorem logNormalPermeability_pos (θ : ℝ) : 0 < logNormalPermeability θ :=
  Real.exp_pos θ

/-- Gaussian observation likelihood
$\mathcal{L}(y_{\mathrm{obs}} \mid \xi) = \exp(-\|\mathcal{F}(\xi) - y_{\mathrm{obs}}\|^2 /
(2\sigma_\eta^2))$ (`results.tex`, line 9). -/
def gaussianLikelihood {ι : Type*} [Fintype ι] (σ_ηSq : ℝ)
    (F_ξ y_obs : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-‖F_ξ - y_obs‖ ^ 2 / (2 * σ_ηSq))

/-- The Gaussian observation likelihood is strictly positive. -/
theorem gaussianLikelihood_pos {ι : Type*} [Fintype ι] (σ_ηSq : ℝ)
    (F_ξ y_obs : EuclideanSpace ℝ ι) : 0 < gaussianLikelihood σ_ηSq F_ξ y_obs :=
  Real.exp_pos _

section MixedFEM

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_p] [DecidableEq ι_p]

/-- Mixed finite element Darcy saddle-point block matrix
$\begin{bmatrix} M_h(k) & B_h^T \\ B_h & 0 \end{bmatrix}$ (`Eq:GovEq:Saddle`). -/
def darcySaddleMatrix (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks M_k Bᵀ B 0

/-- Mixed finite element Darcy right-hand side vector $\begin{bmatrix} f_h \\ 0 \end{bmatrix}$
(`Eq:GovEq:Saddle`). -/
def darcySaddleRHS (f_h : ι_u → ℝ) : ι_u ⊕ ι_p → ℝ :=
  Sum.elim f_h 0

/-- Pressure Schur complement $S_p = B_h M_h(k)^{-1} B_h^T$ of the Darcy saddle-point system. -/
def darcySchurComplement (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix ι_p ι_p ℝ :=
  B * M_k⁻¹ * Bᵀ

/-- Schur-complement discrete pressure solution
$p_h = (B_h M_h(k)^{-1} B_h^T)^{-1} B_h M_h(k)^{-1} f_h$. -/
def darcyPressureSol (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (f_h : ι_u → ℝ) :
    ι_p → ℝ :=
  (darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h))

/-- Schur-complement discrete velocity solution
$u_h = M_h(k)^{-1}(f_h - B_h^T p_h)$. -/
def darcyVelocitySol (M_k : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (f_h : ι_u → ℝ) :
    ι_u → ℝ :=
  M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h)

/-- Invertibility of the mixed finite element Darcy saddle-point matrix `Eq:GovEq:Saddle` whenever
the velocity mass matrix $M_h(k)$ and the Schur complement $B_h M_h(k)^{-1} B_h^T$ are
invertible (via `Matrix.isUnit_fromBlocks_iff_of_invertible₁₁`). -/
theorem darcySaddleMatrix_isUnit {M_k : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : IsUnit M_k) (hS : IsUnit (darcySchurComplement M_k B)) :
    IsUnit (darcySaddleMatrix M_k B) := by
  cases hM.nonempty_invertible
  unfold darcySaddleMatrix
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv]
  have hneg : (0 : Matrix ι_p ι_p ℝ) - B * M_k⁻¹ * Bᵀ = -darcySchurComplement M_k B := by
    simp [darcySchurComplement]
  rw [hneg]
  exact hS.neg

/-- Exact solution and discrete mass conservation (`Eq:GovEq:Mixed` and `Eq:GovEq:Saddle`):
when $M_h(k)$ and $B_h M_h(k)^{-1} B_h^T$ are invertible, $(u_h, p_h)$ solves the saddle-point
system and satisfies $B_h u_h = 0$. -/
theorem darcySaddle_solve {M_k : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : IsUnit M_k) (hS : IsUnit (darcySchurComplement M_k B)) (f_h : ι_u → ℝ) :
    darcySaddleMatrix M_k B *ᵥ Sum.elim (darcyVelocitySol M_k B f_h) (darcyPressureSol M_k B f_h) =
      darcySaddleRHS f_h ∧
    B *ᵥ darcyVelocitySol M_k B f_h = 0 := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det M_k).mp hM
  have hSdet := (Matrix.isUnit_iff_isUnit_det (darcySchurComplement M_k B)).mp hS
  have hBu : B *ᵥ darcyVelocitySol M_k B f_h = 0 := by
    unfold darcyVelocitySol darcyPressureSol
    calc
      B *ᵥ (M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ ((darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h)))))
          = B *ᵥ (M_k⁻¹ *ᵥ f_h) -
              B *ᵥ (M_k⁻¹ *ᵥ
                (Bᵀ *ᵥ ((darcySchurComplement M_k B)⁻¹ *ᵥ (B *ᵥ (M_k⁻¹ *ᵥ f_h))))) := by
            rw [mulVec_sub, mulVec_sub]
      _ = B *ᵥ (M_k⁻¹ *ᵥ f_h) -
            (darcySchurComplement M_k B * (darcySchurComplement M_k B)⁻¹) *ᵥ
              (B *ᵥ (M_k⁻¹ *ᵥ f_h)) := by
            unfold darcySchurComplement
            rw [← mulVec_mulVec _ (B * M_k⁻¹ * Bᵀ), ← mulVec_mulVec _ (B * M_k⁻¹) Bᵀ,
              ← mulVec_mulVec _ B M_k⁻¹]
      _ = 0 := by
            rw [Matrix.mul_nonsing_inv (darcySchurComplement M_k B) hSdet, one_mulVec, sub_self]
  have hMu : M_k *ᵥ darcyVelocitySol M_k B f_h + Bᵀ *ᵥ darcyPressureSol M_k B f_h = f_h := by
    unfold darcyVelocitySol
    calc
      M_k *ᵥ (M_k⁻¹ *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h)) +
          Bᵀ *ᵥ darcyPressureSol M_k B f_h
          = (M_k * M_k⁻¹) *ᵥ (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h) +
              Bᵀ *ᵥ darcyPressureSol M_k B f_h := by
            rw [mulVec_mulVec]
      _ = (f_h - Bᵀ *ᵥ darcyPressureSol M_k B f_h) + Bᵀ *ᵥ darcyPressureSol M_k B f_h := by
            rw [Matrix.mul_nonsing_inv M_k hMdet, one_mulVec]
      _ = f_h := sub_add_cancel _ _
  refine ⟨?_, hBu⟩
  unfold darcySaddleMatrix darcySaddleRHS
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hMu, hBu, zero_mulVec,
    add_zero]

end MixedFEM

section NonVacuityWitness

/-- Concrete 2-level hierarchy and mixed finite element Darcy non-vacuity check:
with coarse space $\mathbb{R}^1$ ($M_0 = [2]$), fine space $\mathbb{R}^2$ ($M_1 = I_2$),
prolongation $P = [1, 1]^T$, modal basis $\widehat{\Psi} = [1]$, and Darcy saddle-point operators
$M_h(k) = I_2$, $B_h = [1, 1]$, $f_h = (3, 1)^T$, all Galerkin, spectral, and saddle-point
hypotheses hold simultaneously with non-degenerate solution $p_h = (2)$ and $u_h = (1, -1)^T$. -/
theorem twoLevel_concrete_nonvacuity :
    let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M_c : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let M_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    Pᵀ * M_f * P = M_c ∧
    galerkinRestriction P M_c M_f * P = 1 ∧
    darcyPressureSol M_f B ![3, 1] 0 = 2 ∧
    darcyVelocitySol M_f B ![3, 1] = ![1, -1] := by
  intro P M_c M_f B
  have hGal : Pᵀ * M_f * P = M_c := by
    ext i j
    fin_cases i
    fin_cases j
    simp [P, M_c, M_f, Matrix.mul_apply]
  have hMc_unit : IsUnit M_c := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M_c.det = 2 := by simp [M_c]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hSchur : darcySchurComplement M_f B = M_c := by
    ext i j
    fin_cases i
    fin_cases j
    simp [darcySchurComplement, M_f, B, M_c, Matrix.mul_apply]
  have hMc_inv : M_c⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [M_c, Matrix.mul_apply]
  have hp : darcyPressureSol M_f B ![3, 1] 0 = 2 := by
    simp only [darcyPressureSol, hSchur, hMc_inv, M_f, inv_one, Matrix.mulVec, dotProduct, B,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_one]
    norm_num
  have hu : darcyVelocitySol M_f B ![3, 1] = ![1, -1] := by
    ext i
    fin_cases i <;>
    · simp [darcyVelocitySol, M_f, B, hp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  exact ⟨hGal, galerkinRestriction_mul_prolongation hGal hMc_unit, hp, hu⟩

end NonVacuityWitness

end DarcySaddlePoint

end Papers.arxiv_2503_13830
