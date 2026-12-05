module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2510_19583.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Robustness and Breakdown-Point Analysis of DICMR

Formalizes Section 4.2 and Appendix A.3 of Roy–Ghosh–Basu, *"Robust Rank Estimation for Noisy
Matrices"*, arXiv:2510.19583v1, under standard Lean axioms.

## Source correspondence
* Section 4.2 (`\label{sec:rank-robustness}`), Eq. (19) (`\label{eqn:rank-inf-func}`), Assumption 1
  (`\label{assum:integral-finite}`), Theorem 3 (`\label{thm:dicmr-B-robust}`), line 349; Appendix
  A.3 (`main.tex:621-651`), Eqs. (21)–(24) (`\label{eqn:rank-T-into-T1T2}`,
  `\label{eqn:rank-influence-proof-1}`–`\label{eqn:rank-influence-proof-3}`).

## Formalization notes
* Eq. (21) (`main.tex:626`) prints `-` before the penalty ratio in $T_1(G)$ rather than `+`
  (`dicmrFunctional_ne_paperEq20Display`, repaired in `dicmrFunctional_eq_T1_T2`); Eqs. (22)–(24)
  (`main.tex:641-646`) omit $\alpha$ and $|\cdot|$ on $\partial_\varepsilon\sigma$,
  $\partial_\varepsilon\mu$, and line 349 omits rank $2$ (`abs_dicmrT2Deriv_le`,
  `rank_single_entry_perturbation_not_mem_boundary`).
-/

public section
open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2510_19583

/-! ## Section 4.2: $\varepsilon$-Contamination Family and Criterion Influence Function -/

/-- Non-negative integrable probability density on $\mathbb{R}$ integrating to $1$. -/
def IsProbDensity (h : ℝ → ℝ) : Prop := Integrable h ∧ (∀ x : ℝ, 0 ≤ h x) ∧ (∫ x : ℝ, h x) = 1
theorem isProbDensity_def (h : ℝ → ℝ) : IsProbDensity h ↔
    Integrable h ∧ (∀ x : ℝ, 0 ≤ h x) ∧ (∫ x : ℝ, h x) = 1 := by rfl
/-- Entrywise probability density predicate for an $n \times p$ density array $g$. -/
def IsProbDensityMatrix {n p : ℕ} (g : Fin n → Fin p → ℝ → ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin p), IsProbDensity (g i j)
theorem isProbDensityMatrix_def {n p : ℕ} (g : Fin n → Fin p → ℝ → ℝ) :
    IsProbDensityMatrix g ↔ ∀ (i : Fin n) (j : Fin p), IsProbDensity (g i j) := by rfl
private noncomputable abbrev φ₀ : ℝ → ℝ := gaussianPDFReal 0 1
private lemma φ₀_pos (x : ℝ) : 0 < φ₀ x := gaussianPDFReal_zero_one_pos x
private lemma φ₀_le0 (x : ℝ) : φ₀ x ≤ φ₀ 0 := gaussianPDFReal_zero_one_le_zero x
private lemma φ₀_cont : Continuous φ₀ :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one x).continuousAt
/-- The standard normal density `gaussianPDFReal 0 1` is a probability density on $\mathbb{R}$. -/
theorem isProbDensity_gaussianPDFReal : IsProbDensity (gaussianPDFReal 0 1) :=
  ⟨by simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 (α := 0) (by norm_num),
    fun x ↦ (φ₀_pos x).le, by simpa using integral_gaussianPDFReal_rpow (α := 0) (by norm_num)⟩
/-- Entrywise $\varepsilon$-contaminated density $(1 - \varepsilon) g_{ij} + \varepsilon k_{ij}$. -/
noncomputable def contaminatedDensity {n p : ℕ} (g k : Fin n → Fin p → ℝ → ℝ) (ε : ℝ)
    (i : Fin n) (j : Fin p) (x : ℝ) : ℝ := (1 - ε) * g i j x + ε * k i j x
theorem contaminatedDensity_def {n p : ℕ} (g k : Fin n → Fin p → ℝ → ℝ) (ε : ℝ) (i : Fin n)
    (j : Fin p) (x : ℝ) :
    contaminatedDensity g k ε i j x = (1 - ε) * g i j x + ε * k i j x := by rfl
@[simp] theorem contaminatedDensity_zero {n p : ℕ} (g k : Fin n → Fin p → ℝ → ℝ) :
    contaminatedDensity g k 0 = g := by ext i j x; simp [contaminatedDensity]
@[simp] theorem contaminatedDensity_one {n p : ℕ} (g k : Fin n → Fin p → ℝ → ℝ) :
    contaminatedDensity g k 1 = k := by ext i j x; simp [contaminatedDensity]
/-- Convex mixtures `contaminatedDensity g k ε` for $\varepsilon \in [0, 1]$ preserve densities. -/
theorem isProbDensityMatrix_contaminatedDensity {n p : ℕ} {g k : Fin n → Fin p → ℝ → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hg : IsProbDensityMatrix g) (hk : IsProbDensityMatrix k) :
    IsProbDensityMatrix (contaminatedDensity g k ε) := fun i j ↦
  ⟨((hg i j).1.const_mul _).add ((hk i j).1.const_mul _), fun x ↦ add_nonneg (mul_nonneg
    (sub_nonneg.mpr hε1) ((hg i j).2.1 x)) (mul_nonneg hε0 ((hk i j).2.1 x)), by
    dsimp [contaminatedDensity]; rw [integral_add ((hg i j).1.const_mul _) ((hk i j).1.const_mul _),
      integral_const_mul, integral_const_mul, (hg i j).2.2, (hk i j).2.2]; ring⟩
/-- Kurata (2022) criterion influence limit predicate as $\varepsilon \to 0^+$. -/
def HasCriterionInfluence {n p : ℕ} (T : (Fin n → Fin p → ℝ → ℝ) → ℝ)
    (g k : Fin n → Fin p → ℝ → ℝ) (val : ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ |T (contaminatedDensity g k ε) - T g| / |ε|) (𝓝[>] 0) (𝓝 val)
theorem hasCriterionInfluence_def {n p : ℕ} (T : (Fin n → Fin p → ℝ → ℝ) → ℝ)
    (g k : Fin n → Fin p → ℝ → ℝ) (val : ℝ) : HasCriterionInfluence T g k val ↔
      Tendsto (fun ε : ℝ ↦ |T (contaminatedDensity g k ε) - T g| / |ε|) (𝓝[>] 0) (𝓝 val) := by rfl
/-- Characterization of `HasCriterionInfluence` dividing by $\varepsilon > 0$ directly. -/
theorem hasCriterionInfluence_iff_div_eps {n p : ℕ} (T : (Fin n → Fin p → ℝ → ℝ) → ℝ)
    (g k : Fin n → Fin p → ℝ → ℝ) (val : ℝ) : HasCriterionInfluence T g k val ↔
      Tendsto (fun ε : ℝ ↦ |T (contaminatedDensity g k ε) - T g| / ε) (𝓝[>] 0) (𝓝 val) :=
  (hasCriterionInfluence_def T g k val).trans (tendsto_congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε; rw [abs_of_pos (mem_Ioi.mp hε)]))
/-- Right-differentiability at $0$ within $[0, \infty)$ implies `HasCriterionInfluence`. -/
theorem hasCriterionInfluence_of_hasDerivWithinAt {n p : ℕ} {T : (Fin n → Fin p → ℝ → ℝ) → ℝ}
    {g k : Fin n → Fin p → ℝ → ℝ} {d : ℝ}
    (h : HasDerivWithinAt (fun ε : ℝ ↦ T (contaminatedDensity g k ε)) d (Ici 0) 0) :
    HasCriterionInfluence T g k |d| := by
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, eq_comm]
  refine (continuous_abs.continuousAt.tendsto.comp
    (hdiff ▸ hasDerivWithinAt_iff_tendsto_slope.mp h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _; simp [slope_def_field, abs_div]
/-- Two-sided differentiability at $0$ implies `HasCriterionInfluence T g k |d|`. -/
theorem hasCriterionInfluence_of_hasDerivAt {n p : ℕ} {T : (Fin n → Fin p → ℝ → ℝ) → ℝ}
    {g k : Fin n → Fin p → ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt (fun ε : ℝ ↦ T (contaminatedDensity g k ε)) d 0) :
    HasCriterionInfluence T g k |d| := hasCriterionInfluence_of_hasDerivWithinAt h.hasDerivWithinAt
/-- Uniform first-order B-robustness of $T$ at $g$ over contaminating family `Kset`. -/
def IsFirstOrderBRobust {n p : ℕ} (T : (Fin n → Fin p → ℝ → ℝ) → ℝ)
    (g : Fin n → Fin p → ℝ → ℝ) (Kset : Set (Fin n → Fin p → ℝ → ℝ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ Kset, ∃ val : ℝ, HasCriterionInfluence T g k val ∧ val ≤ B
theorem isFirstOrderBRobust_def {n p : ℕ} (T : (Fin n → Fin p → ℝ → ℝ) → ℝ)
    (g : Fin n → Fin p → ℝ → ℝ) (Kset : Set (Fin n → Fin p → ℝ → ℝ)) :
    IsFirstOrderBRobust T g Kset ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ Kset, ∃ val : ℝ, HasCriterionInfluence T g k val ∧ val ≤ B := by rfl

/-! ## Appendix A.3: Population DICMR Functional and $T_1, T_{2,ij}$ Decomposition -/

/-- Population DICMR functional $T(G) = Q_\alpha^{(r)}(\boldsymbol{\theta}(G); G) +
\mathrm{Penalty}_\alpha^{(r)}(\sigma(G))$. -/
noncomputable def dicmrFunctional {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ) : ℝ :=
  dpdPopulationObjective f α (θ g) g + dicmrPenalty f α n p r (θ g).sigma
theorem dicmrFunctional_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ) :
    dicmrFunctional f α θ g =
      dpdPopulationObjective f α (θ g) g + dicmrPenalty f α n p r (θ g).sigma := by rfl
/-- First component functional $T_1(G) = \sigma(G)^{-\alpha}$ in the DICMR decomposition. -/
noncomputable def dicmrT1 {n p r : ℕ} (α : ℝ)
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ) : ℝ :=
  (θ g).sigma ^ (-α)
theorem dicmrT1_def {n p r : ℕ} (α : ℝ) (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r)
    (g : Fin n → Fin p → ℝ → ℝ) : dicmrT1 α θ g = (θ g).sigma ^ (-α) := by rfl
/-- Entrywise second component functional $T_{2,ij}(G)$. -/
noncomputable def dicmrT2 {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ)
    (i : Fin n) (j : Fin p) : ℝ :=
  (θ g).sigma ^ (-α) * ∫ x : ℝ, (f (|(x - (θ g).eval i j) / (θ g).sigma|)) ^ α * g i j x
theorem dicmrT2_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) (g : Fin n → Fin p → ℝ → ℝ)
    (i : Fin n) (j : Fin p) : dicmrT2 f α θ g i j = (θ g).sigma ^ (-α) *
      ∫ x : ℝ, (f (|(x - (θ g).eval i j) / (θ g).sigma|)) ^ α * g i j x := by rfl

/-- Exact decomposition of `dicmrFunctional` into `dicmrT1` and `dicmrT2`. -/
theorem dicmrFunctional_eq_T1_T2 {n p r : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) {f : ℝ → ℝ} {α : ℝ}
    (θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r) {g : Fin n → Fin p → ℝ → ℝ}
    (hg : IsProbDensityMatrix g) (hint : ∀ i j,
      Integrable (fun x : ℝ ↦ (f (|(x - (θ g).eval i j) / (θ g).sigma|)) ^ α * g i j x)) :
    dicmrFunctional f α θ g = dicmrT1 α θ g * (densityPowerIntegral f α +
      ((r : ℝ) * ((n : ℝ) + (p : ℝ)) / (2 * (n : ℝ) * (p : ℝ))) *
        (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)) -
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, dicmrT2 f α θ g i j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [dicmrFunctional_def, dpdPopulationObjective_def, dicmrPenalty_def, dicmrT1_def]
  have hentry : ∀ i j, (∫ x : ℝ, dpdVTerm f α (θ g) i j x * g i j x) = (θ g).sigma ^ (-α) *
      densityPowerIntegral f α - (1 + 1 / α) * dicmrT2 f α θ g i j := fun i j ↦ by
    rw [show (fun x ↦ dpdVTerm f α (θ g) i j x * g i j x) = fun x ↦ ((θ g).sigma ^ (-α) *
        densityPowerIntegral f α) * g i j x - ((1 + 1 / α) * (θ g).sigma ^ (-α)) *
        ((f (|(x - (θ g).eval i j) / (θ g).sigma|)) ^ α * g i j x) by
          ext x; rw [dpdVTerm_def]; ring,
      integral_sub ((hg i j).1.const_mul _) ((hint i j).const_mul _), integral_const_mul,
      integral_const_mul, (hg i j).2.2, dicmrT2_def]; ring
  simp_rw [hentry, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; field_simp; ring
private lemma integrable_rpow_mul {f h : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) (hh : Integrable h)
    (hf_c : Continuous f) (hf_p : ∀ x, 0 < f x) (hf_0 : ∀ x, f x ≤ f 0) (m s : ℝ) :
    Integrable (fun x : ℝ ↦ (f (|(x - m) / s|)) ^ α * h x) :=
  hh.bdd_mul (c := (f 0) ^ α) (((hf_c.comp (continuous_abs.comp ((continuous_id.sub
    continuous_const).div_const s))).rpow_const fun _ ↦ Or.inl (hf_p _).ne').aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (hf_p _).le _)).trans_le
      (Real.rpow_le_rpow (hf_p _).le (hf_0 _) hα))
/-- Standard normal counterexample refuting the minus sign before the penalty ratio in the
displayed `dicmrT1`–`dicmrT2` decomposition when $n = p = r = 1$, $\alpha = 1$, and $\sigma = 1$. -/
theorem dicmrFunctional_ne_paperEq20Display (θ : (Fin 1 → Fin 1 → ℝ → ℝ) → NoisyCompactSVD 1 1 1)
    {g : Fin 1 → Fin 1 → ℝ → ℝ} (hg : IsProbDensityMatrix g) (hσ : (θ g).sigma = 1) :
    dicmrFunctional (gaussianPDFReal 0 1) 1 θ g ≠
      dicmrT1 1 θ g * (densityPowerIntegral (gaussianPDFReal 0 1) 1 -
        (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          (dpdPenaltyConst (gaussianPDFReal 0 1) (2 * 1) /
            dpdPenaltyConst (gaussianPDFReal 0 1) 1)) -
        (1 + 1 / (1 : ℝ)) * (1 / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          ∑ i : Fin 1, ∑ j : Fin 1, dicmrT2 (gaussianPDFReal 0 1) 1 θ g i j := by
  rw [dicmrFunctional_eq_T1_T2 one_ne_zero one_ne_zero θ hg fun i j ↦
    integrable_rpow_mul zero_le_one (hg i j).1 φ₀_cont φ₀_pos φ₀_le0 _ _]
  intro heq; have hpen : 0 < dpdPenaltyConst φ₀ (2 * 1) / dpdPenaltyConst φ₀ 1 := by
    rw [dpdPenaltyConst_two_mul_div_gaussianPDFReal (by norm_num)]; positivity
  rw [show dicmrT1 1 θ g = 1 by rw [dicmrT1_def, hσ, Real.one_rpow]] at heq
  norm_num at heq; linarith

/-! ## Regularity Conditions (A1)–(A3), Integral Finiteness, and Gaussian Verification -/

/-- Auxiliary score kernel $\psi(x) = f(|x|)^{\alpha - 1} f'(|x|) / |x|$ for symmetric $f$. -/
noncomputable def dpdPsi (f : ℝ → ℝ) (α x : ℝ) : ℝ := (f |x|) ^ (α - 1) * deriv f |x| / |x|
theorem dpdPsi_def (f : ℝ → ℝ) (α x : ℝ) :
    dpdPsi f α x = (f |x|) ^ (α - 1) * deriv f |x| / |x| := by rfl
/-- Roy–Ghosh–Basu (2024) model-density assumptions (A1)–(A3) at tuning parameter $\alpha$. -/
def ModelDensityAssumptionsA (f : ℝ → ℝ) (α : ℝ) : Prop :=
  IsProbDensity f ∧ (∀ x : ℝ, 0 < f x) ∧ (∀ x : ℝ, f (-x) = f x) ∧ (∀ x : ℝ, f x ≤ f 0) ∧
    Differentiable ℝ f ∧ Continuous (deriv f) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x ^ 2 * |dpdPsi f α x| ≤ K
theorem modelDensityAssumptionsA_def (f : ℝ → ℝ) (α : ℝ) : ModelDensityAssumptionsA f α ↔
    IsProbDensity f ∧ (∀ x : ℝ, 0 < f x) ∧ (∀ x : ℝ, f (-x) = f x) ∧ (∀ x : ℝ, f x ≤ f 0) ∧
      Differentiable ℝ f ∧ Continuous (deriv f) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x ^ 2 * |dpdPsi f α x| ≤ K := by rfl
/-- Uniform integrability and bounded-expectation condition across all entries $(i, j)$ for fixed
location $\mu$ and scale $\sigma > 0$. -/
def IntegralFiniteAssumption {n p : ℕ} (f : ℝ → ℝ) (α : ℝ) (g : Fin n → Fin p → ℝ → ℝ) : Prop :=
  ∀ (μ σ : ℝ), 0 < σ → ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin n) (j : Fin p),
    Integrable (fun x : ℝ ↦ (f (|(x - μ) / σ|)) ^ α * g i j x) ∧
    Integrable (fun x : ℝ ↦ |dpdPsi f α ((x - μ) / σ)| * g i j x) ∧
    (∫ x : ℝ, (f (|(x - μ) / σ|)) ^ α * g i j x) ≤ M ∧
    (∫ x : ℝ, |dpdPsi f α ((x - μ) / σ)| * g i j x) ≤ M
theorem integralFiniteAssumption_def {n p : ℕ} (f : ℝ → ℝ) (α : ℝ) (g : Fin n → Fin p → ℝ → ℝ) :
    IntegralFiniteAssumption f α g ↔ ∀ (μ σ : ℝ), 0 < σ → ∃ M : ℝ, 0 ≤ M ∧ ∀ i j,
      Integrable (fun x : ℝ ↦ (f (|(x - μ) / σ|)) ^ α * g i j x) ∧
      Integrable (fun x : ℝ ↦ |dpdPsi f α ((x - μ) / σ)| * g i j x) ∧
      (∫ x : ℝ, (f (|(x - μ) / σ|)) ^ α * g i j x) ≤ M ∧
      (∫ x : ℝ, |dpdPsi f α ((x - μ) / σ)| * g i j x) ≤ M := by rfl
private lemma memLp_rpow_of_integrable {w : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hw0 : ∀ x, 0 ≤ w x)
    (hw : Integrable w) : MemLp (fun x ↦ w x ^ r) (ENNReal.ofReal (1 / r)) volume := by
  rw [← integrable_norm_rpow_iff ((Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable
    hw.aestronglyMeasurable) (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hr)).ne' (by simp)]
  exact hw.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal
    (one_div_nonneg.mpr hr.le), Real.norm_of_nonneg (Real.rpow_nonneg (hw0 x) _),
    ← Real.rpow_mul (hw0 x), mul_one_div_cancel hr.ne', Real.rpow_one])
/-- $L^{1+\alpha}$ Hölder bound for $\int f(|(x - \mu)/\sigma|)^\alpha g_{ij}(x)\,dx$. -/
theorem integral_model_rpow_mul_le_holder {n p : ℕ} {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : Integrable (fun x : ℝ ↦ (f |x|) ^ (1 + α)))
    {g : Fin n → Fin p → ℝ → ℝ} (hg_nonneg : ∀ i j x, 0 ≤ g i j x)
    (hg_int : ∀ i j, Integrable (fun x : ℝ ↦ (g i j x) ^ (1 + α)))
    {Mg : ℝ} (hMg : ∀ i j, (∫ x : ℝ, (g i j x) ^ (1 + α)) ≤ Mg)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) (j : Fin p) :
    Integrable (fun x : ℝ ↦ (f (|(x - μ) / σ|)) ^ α * g i j x) ∧
      (∫ x : ℝ, (f (|(x - μ) / σ|)) ^ α * g i j x) ≤
        (σ * ∫ x : ℝ, (f |x|) ^ (1 + α)) ^ (α / (1 + α)) * Mg ^ (1 / (1 + α)) := by
  have h1a : 0 < 1 + α := by linarith
  set p1 := α / (1 + α); set q1 := 1 / (1 + α)
  have hp1 : 0 < p1 := div_pos hα h1a; have hq1 : 0 < q1 := div_pos one_pos h1a
  have hcj := Real.holderConjugate_one_div hp1 hq1 (by dsimp [p1, q1]; field_simp; ring)
  set A : ℝ → ℝ := fun x ↦ (f (|(x - μ) / σ|)) ^ (1 + α)
  set B : ℝ → ℝ := fun x ↦ (g i j x) ^ (1 + α)
  have hA0 : ∀ x, 0 ≤ A x := fun _ ↦ Real.rpow_nonneg (hf_nonneg _) _
  have hB0 : ∀ x, 0 ≤ B x := fun x ↦ Real.rpow_nonneg (hg_nonneg i j x) _
  have hmA := memLp_rpow_of_integrable hp1 hA0 ((hf_int.comp_div hσ.ne').comp_sub_right μ)
  have hmB := memLp_rpow_of_integrable hq1 hB0 (hg_int i j)
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 / p1)) (ENNReal.ofReal (1 / q1)) 1 :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hp1), ← ENNReal.ofReal_inv_of_pos
      (one_div_pos.mpr hq1), ← ENNReal.ofReal_add (by positivity) (by positivity),
      (by dsimp [p1, q1]; field_simp; ring : (1 / p1)⁻¹ + (1 / q1)⁻¹ = 1),
      ENNReal.ofReal_one, inv_one]⟩
  rw [show (fun x ↦ (f (|(x - μ) / σ|)) ^ α * g i j x) = fun x ↦ A x ^ p1 * B x ^ q1 by
    ext x; dsimp [A, B, p1, q1]; rw [← Real.rpow_mul (hf_nonneg _), ← Real.rpow_mul
      (hg_nonneg i j x), (by field_simp : (1 + α) * (α / (1 + α)) = α),
      (by field_simp : (1 + α) * (1 / (1 + α)) = 1), Real.rpow_one]]
  refine ⟨hmA.integrable_mul hmB, (integral_mul_le_Lp_mul_Lq_of_nonneg hcj
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hA0 x) _)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hB0 x) _) hmA hmB).trans ?_⟩
  have hpow : ∀ {w : ℝ → ℝ} {r : ℝ}, 0 < r → (∀ x, 0 ≤ w x) →
      (∫ x, (w x ^ r) ^ (1 / r)) = ∫ x, w x := fun {w r} hr hw0 ↦ integral_congr_ae
    (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← Real.rpow_mul (hw0 x), mul_one_div_cancel hr.ne', Real.rpow_one])
  have hA_eq : (∫ x, A x) = σ * ∫ x, (f |x|) ^ (1 + α) := by
    change (∫ x : ℝ, (fun z : ℝ ↦ (f |z / σ|) ^ (1 + α)) (x - μ)) = _
    rw [integral_sub_right_eq_self (fun z : ℝ ↦ (f |z / σ|) ^ (1 + α)) μ]
    change (∫ z : ℝ, (fun y : ℝ ↦ (f |y|) ^ (1 + α)) (z / σ)) = _
    rw [Measure.integral_comp_div (fun y : ℝ ↦ (f |y|) ^ (1 + α)) σ, abs_of_pos hσ, smul_eq_mul]
  have hAf_nn : 0 ≤ σ * ∫ x, (f |x|) ^ (1 + α) :=
    mul_nonneg hσ.le (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nonneg _) _)
  rw [hpow hp1 hA0, hpow hq1 hB0, one_div_one_div, one_div_one_div, hA_eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg hB0) (hMg i j) hq1.le)
    (Real.rpow_nonneg hAf_nn _)
private lemma abs_dpdPsi_gauss_ne {α u : ℝ} (hu : u ≠ 0) : |dpdPsi φ₀ α u| = (φ₀ u) ^ α := by
  have hpos := φ₀_pos u
  have hrp : (φ₀ u) ^ (α - 1) * φ₀ u = (φ₀ u) ^ α := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  dsimp only [φ₀] at hrp hpos ⊢
  rw [dpdPsi_def, deriv_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one_abs,
    show (gaussianPDFReal 0 1 u) ^ (α - 1) * (-|u| * gaussianPDFReal 0 1 u) / |u| =
      -((gaussianPDFReal 0 1 u) ^ (α - 1) * gaussianPDFReal 0 1 u * |u| / |u|) by ring,
    hrp, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hu), abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos hpos α)]
/-- `gaussianPDFReal 0 1` satisfies `ModelDensityAssumptionsA` for every $\alpha > 0$. -/
theorem modelDensityAssumptionsA_gaussianPDFReal {α : ℝ} (hα : 0 < α) :
    ModelDensityAssumptionsA (gaussianPDFReal 0 1) α := by
  have hdiff : Differentiable ℝ φ₀ := fun x ↦
    (hasDerivAt_gaussianPDFReal_zero_one x).differentiableAt
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hK_nn : 0 ≤ (2 / α) * (2 * Real.pi) ^ (-α / 2) := by positivity
  refine ⟨isProbDensity_gaussianPDFReal, φ₀_pos, gaussianPDFReal_zero_one_neg, φ₀_le0, hdiff,
    by rw [funext deriv_gaussianPDFReal_zero_one]; exact continuous_neg.mul hdiff.continuous,
    (2 / α) * (2 * Real.pi) ^ (-α / 2), hK_nn, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simpa [sq] using hK_nn
  · rw [abs_dpdPsi_gauss_ne hx, show φ₀ x = _ from gaussianPDFReal_zero_one_eq x,
      Real.mul_rpow (Real.rpow_nonneg h2pi.le _) (Real.exp_pos _).le, ← Real.rpow_mul h2pi.le,
      ← Real.exp_mul, (by ring : (-1 / 2 : ℝ) * α = -α / 2),
      (by ring : -x ^ 2 / 2 * α = -((α / 2) * x ^ 2)), Real.exp_neg]
    have hm := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((α / 2) * x ^ 2)] :
      (α / 2) * x ^ 2 ≤ Real.exp ((α / 2) * x ^ 2))
      (inv_nonneg.mpr (Real.exp_pos ((α / 2) * x ^ 2)).le)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hm
    have hprod_le : x ^ 2 * (Real.exp ((α / 2) * x ^ 2))⁻¹ ≤ 2 / α :=
      (le_div_iff₀ hα).mpr (by linarith)
    nlinarith [Real.rpow_nonneg h2pi.le (-α / 2)]
/-- `IntegralFiniteAssumption` holds for `gaussianPDFReal 0 1` with bound $M = \phi(0)^\alpha$. -/
theorem integralFiniteAssumption_gaussianPDFReal {n p : ℕ} {α : ℝ} (hα : 0 < α)
    {g : Fin n → Fin p → ℝ → ℝ} (hg : IsProbDensityMatrix g) :
    IntegralFiniteAssumption (gaussianPDFReal 0 1) α g := fun μ σ _ ↦ by
  set M := (φ₀ 0) ^ α; have hM_nn : 0 ≤ M := Real.rpow_nonneg (φ₀_pos 0).le α
  refine ⟨M, hM_nn, fun i j ↦ ?_⟩
  have hdp : ∀ u : ℝ, |dpdPsi φ₀ α u| = if u = 0 then 0 else (φ₀ u) ^ α := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu, dpdPsi_def]
    · simp [hu, abs_dpdPsi_gauss_ne hu]
  have hmeas2 : Measurable (fun x : ℝ ↦ |dpdPsi φ₀ α ((x - μ) / σ)|) := by
    simp_rw [hdp]; exact (Measurable.ite (measurableSet_singleton 0) measurable_const
      (φ₀_cont.rpow_const fun _ ↦ Or.inl (φ₀_pos _).ne').measurable).comp
      ((measurable_id.sub_const μ).div_const σ)
  have hbd1 : ∀ x : ℝ, (φ₀ (|(x - μ) / σ|)) ^ α ≤ M :=
    fun _ ↦ Real.rpow_le_rpow (φ₀_pos _).le (φ₀_le0 _) hα.le
  have hbd2 : ∀ x : ℝ, |dpdPsi φ₀ α ((x - μ) / σ)| ≤ M := fun x ↦ by
    rw [hdp]; split_ifs; exacts [hM_nn, by simpa only [gaussianPDFReal_zero_one_abs] using hbd1 x]
  have h1 := integrable_rpow_mul hα.le (hg i j).1 φ₀_cont φ₀_pos φ₀_le0 μ σ
  have h2 := (hg i j).1.bdd_mul (c := M) hmeas2.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hbd2 x)
  have hub : ∀ {w : ℝ → ℝ}, Integrable (fun x ↦ w x * g i j x) → (∀ x, w x ≤ M) →
      (∫ x : ℝ, w x * g i j x) ≤ M := fun hw hle ↦ (integral_mono hw ((hg i j).1.const_mul _)
    fun x ↦ mul_le_mul_of_nonneg_right (hle x) ((hg i j).2.1 x)).trans_eq
    (by rw [integral_const_mul, (hg i j).2.2, mul_one])
  exact ⟨h1, h2, hub h1 hbd1, hub h2 hbd2⟩

/-! ## Von Mises Derivatives and First-Order B-Robustness of DICMR -/

private lemma mul_dpdPsi_eq {f : ℝ → ℝ} {α : ℝ} (hdiff : Differentiable ℝ f)
    (heven : ∀ x : ℝ, f (-x) = f x) (u : ℝ) : u * dpdPsi f α u = (f u) ^ (α - 1) * deriv f u := by
  have hodd : ∀ z : ℝ, deriv f (-z) = -deriv f z := fun z ↦ by
    have h1 : HasDerivAt (fun x ↦ f (-x)) (deriv f (-z) * -1) z :=
      (hdiff (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
    simp_rw [heven] at h1; linarith [h1.unique (hdiff z).hasDerivAt]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [dpdPsi_def, abs_of_neg hu, heven u, hodd u]; field_simp [hu.ne]
  · have h0 := hodd 0; simp only [neg_zero] at h0; simp [dpdPsi_def, show deriv f 0 = 0 by linarith]
  · rw [dpdPsi_def, abs_of_pos hu]; field_simp [hu.ne']
private noncomputable def rpowDerivKernel (f : ℝ → ℝ) (α μ₀ σ₀ μ' σ' x : ℝ) : ℝ :=
  ((x - μ₀) / σ₀) * dpdPsi f α ((x - μ₀) / σ₀) * (-μ' * σ₀ - (x - μ₀) * σ')
private lemma hasDerivAt_integral_rpow {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : ModelDensityAssumptionsA f α) {h : ℝ → ℝ} (hh : IsProbDensity h) {μ σ : ℝ → ℝ}
    {μ' σ' : ℝ} (hσ₀ : 0 < σ 0) (hμ : HasDerivAt μ μ' 0) (hσ : HasDerivAt σ σ' 0) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x : ℝ, (f (|(x - μ ε) / σ ε|)) ^ α * h x)
      (∫ x : ℝ, α * (σ 0) ^ (-2 : ℝ) * rpowDerivKernel f α (μ 0) (σ 0) μ' σ' x * h x) 0 := by
  rcases hf with ⟨_, hpos, heven, hle0, hdiff, hcont_deriv, K, hK_nn, hK⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image (continuous_abs.comp
    ((hdiff.continuous.rpow_const fun u ↦ Or.inl (hpos u).ne').mul hcont_deriv)).continuousOn
  set C₁ := max (max 0 B₀) K
  have hC₁ : ∀ u : ℝ, |(f u) ^ (α - 1) * deriv f u| ≤ C₁ := fun u ↦ by
    by_cases hu : |u| ≤ 1
    · exact (hB₀ (mem_image_of_mem _ (abs_le.mp hu))).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · push Not at hu; rw [← mul_dpdPsi_eq hdiff heven u, abs_mul]
      exact ((mul_le_mul_of_nonneg_right (by nlinarith [sq_abs u] : |u| ≤ u ^ 2)
        (abs_nonneg _)).trans (hK u)).trans (le_max_right _ _)
  set p₀ : ℝ × ℝ := (μ 0, σ 0); set U : Set (ℝ × ℝ) := Metric.ball p₀ (σ 0 / 2)
  have hp2 : ∀ q ∈ U, σ 0 / 2 < q.2 := fun q hq ↦ by
    have hd := (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt (Metric.mem_ball.mp hq))
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  set L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; set L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let F : ℝ × ℝ → ℝ → ℝ := fun q x ↦ (f (|(x - q.1) / q.2|)) ^ α * h x
  let c : ℝ × ℝ → ℝ → ℝ := fun q x ↦
    α * ((f ((x - q.1) / q.2)) ^ (α - 1) * deriv f ((x - q.1) / q.2))
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q x ↦
    (-((c q x / q.2) * h x)) • L₁ + (-((c q x * ((x - q.1) / q.2) / q.2) * h x)) • L₂
  let B : ℝ → ℝ := fun x ↦ (2 * α * (C₁ * ‖L₁‖ + K * ‖L₂‖) / σ 0) * h x
  have hu0 : Continuous (fun x : ℝ ↦ (x - p₀.1) / p₀.2) :=
    (continuous_id.sub continuous_const).div_const _
  have hc0 : Continuous (c p₀) := continuous_const.mul (((hdiff.continuous.comp hu0).rpow_const
    fun _ ↦ Or.inl (hpos _).ne').mul (hcont_deriv.comp hu0))
  have hm := hh.1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' p₀) volume :=
    (((hc0.div_const p₀.2).aestronglyMeasurable.mul hm).neg.smul_const L₁).add
      ((((hc0.mul hu0).div_const p₀.2).aestronglyMeasurable.mul hm).neg.smul_const L₂)
  have h_bound : ∀ᵐ x ∂volume, ∀ q ∈ U, ‖F' q x‖ ≤ B x := Eventually.of_forall fun x q hq ↦ by
    have hq2 : 0 < q.2 := lt_trans (half_pos hσ₀) (hp2 q hq)
    have hinv : 1 / q.2 ≤ 2 / σ 0 := (div_le_div_iff₀ hq2 hσ₀).mpr (by linarith [hp2 q hq])
    set u := (x - q.1) / q.2
    have hL : ∀ {a b : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}, 0 ≤ b → |a| ≤ α * b →
        ‖(-(a / q.2 * h x)) • L‖ ≤ α * b * (2 / σ 0) * h x * ‖L‖ := fun {a b L} hb hab ↦ by
      have hdiv := (div_eq_mul_one_div |a| q.2).trans_le
        (mul_le_mul hab hinv (one_div_nonneg.mpr hq2.le) (mul_nonneg hα.le hb))
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_of_pos hq2,
        abs_of_nonneg (hh.2.1 x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (hh.2.1 x)) (norm_nonneg _)
    have hc1 : |c q x| ≤ α * C₁ := by
      dsimp [c]; rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (hC₁ u) hα.le
    have hc2 : |c q x * u| ≤ α * K := by
      rw [show c q x * u = α * (u ^ 2 * dpdPsi f α u) by
          dsimp [c]; rw [← mul_dpdPsi_eq hdiff heven u]; ring,
        abs_mul, abs_of_pos hα, abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_left (hK u) hα.le
    exact (norm_add_le _ _).trans ((add_le_add (hL (le_trans hK_nn (le_max_right _ _)) hc1)
      (hL hK_nn hc2)).trans_eq (by dsimp [B]; ring))
  have h_diff : ∀ᵐ x ∂volume, ∀ q ∈ U, HasFDerivAt (F · x) (F' q x) q :=
    Eventually.of_forall fun x q hq ↦ by
      have hq2 : 0 < q.2 := lt_trans (half_pos hσ₀) (hp2 q hq)
      rw [show (F · x) = fun r : ℝ × ℝ ↦ (f ((x - r.1) / r.2)) ^ α * h x by
        ext r; dsimp [F]; rcases le_or_gt 0 ((x - r.1) / r.2) with h | h <;>
          simp [abs_of_nonneg, abs_of_neg, *]]
      have hd_q : HasFDerivAt (fun r : ℝ × ℝ ↦ (x - r.1) * (r.2)⁻¹)
          ((x - q.1) • ((-(q.2 ^ 2)⁻¹) • L₂) + (q.2)⁻¹ • (0 - L₁)) q :=
        ((hasFDerivAt_const x q).sub L₁.hasFDerivAt).mul
          ((hasDerivAt_inv hq2.ne').comp_hasFDerivAt q L₂.hasFDerivAt)
      have hd_o : HasDerivAt (fun v : ℝ ↦ (f v) ^ α * h x) (c q x * h x) ((x - q.1) / q.2) :=
        (((hdiff _).hasDerivAt.rpow_const (Or.inl (hpos _).ne')).congr_deriv (by ring)).mul_const _
      refine (hd_o.comp_hasFDerivAt q (by simpa only [div_eq_mul_inv] using hd_q)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      dsimp only [F', L₁, L₂, c]; simp [smul_eq_mul]; field_simp [hq2.ne']; ring
  have hF_m : ∀ᶠ q in 𝓝 p₀, AEStronglyMeasurable (F q) volume := Eventually.of_forall fun q ↦
    ((hdiff.continuous.comp (continuous_abs.comp ((continuous_id.sub continuous_const).div_const
      q.2))).rpow_const fun _ ↦ Or.inl (hpos _).ne').aestronglyMeasurable.mul hm
  have hch := HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds p₀ (half_pos hσ₀)) hF_m (integrable_rpow_mul hα.le hh.1 hdiff.continuous
      hpos hle0 p₀.1 p₀.2) hF'_meas h_bound (hh.1.const_mul _) h_diff) (hμ.prodMk hσ)
  change HasDerivAt (fun ε : ℝ ↦ ∫ x : ℝ, F (μ ε, σ ε) x) ((∫ x : ℝ, F' p₀ x) (μ', σ')) 0 at hch
  rw [ContinuousLinearMap.integral_apply ((hh.1.const_mul _).mono' hF'_meas
    (h_bound.mono fun x hx ↦ hx p₀ (Metric.mem_ball_self (half_pos hσ₀)))) (μ', σ')] at hch
  refine hch.congr_deriv (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only [F', p₀, L₁, L₂, c, rpowDerivKernel]; simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [← mul_dpdPsi_eq hdiff heven ((x - μ 0) / σ 0), show (σ 0) ^ (-2 : ℝ) = ((σ 0) ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hσ₀.le, Real.rpow_natCast]]
  field_simp [hσ₀.ne']; ring
/-- Von Mises derivative of $T_1(G_\varepsilon) = \sigma(G_\varepsilon)^{-\alpha}$ at $0$. -/
theorem hasDerivAt_dicmrT1 {n p r : ℕ} {α : ℝ} {θ_path : ℝ → NoisyCompactSVD n p r} {σ' : ℝ}
    (hσ₀ : 0 < (θ_path 0).sigma) (hσ : HasDerivAt (fun ε ↦ (θ_path ε).sigma) σ' 0) :
    HasDerivAt (fun ε ↦ (θ_path ε).sigma ^ (-α)) (-α * (θ_path 0).sigma ^ (-(α + 1)) * σ') 0 :=
  (hσ.rpow_const (Or.inl hσ₀.ne')).congr_deriv (by rw [show -α - 1 = -(α + 1) by ring]; ring)
/-- Explicit von Mises derivative value of $T_{2,ij}(G_\varepsilon)$ at $\varepsilon = 0$. -/
noncomputable def dicmrT2Deriv (f : ℝ → ℝ) (α : ℝ) (g_ij k_ij : ℝ → ℝ) (μ₀ σ₀ μ' σ' : ℝ) : ℝ :=
  σ₀ ^ (-α) * (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * (k_ij x - g_ij x)) -
    α * σ₀ ^ (-(α + 1)) * σ' * (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g_ij x) +
    α * σ₀ ^ (-(α + 2)) * ∫ x : ℝ, ((x - μ₀) / σ₀) * dpdPsi f α ((x - μ₀) / σ₀) *
      (-μ' * σ₀ - (x - μ₀) * σ') * g_ij x
theorem dicmrT2Deriv_def (f : ℝ → ℝ) (α : ℝ) (g_ij k_ij : ℝ → ℝ) (μ₀ σ₀ μ' σ' : ℝ) :
    dicmrT2Deriv f α g_ij k_ij μ₀ σ₀ μ' σ' =
      σ₀ ^ (-α) * (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * (k_ij x - g_ij x)) -
        α * σ₀ ^ (-(α + 1)) * σ' * (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g_ij x) +
        α * σ₀ ^ (-(α + 2)) * ∫ x : ℝ, ((x - μ₀) / σ₀) * dpdPsi f α ((x - μ₀) / σ₀) *
          (-μ' * σ₀ - (x - μ₀) * σ') * g_ij x := by rfl
/-- Von Mises derivative of $T_{2,ij}(G_\varepsilon)$ at $\varepsilon = 0$ via Leibniz rule. -/
theorem hasDerivAt_dicmrT2 {n p r : ℕ} {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : ModelDensityAssumptionsA f α) {θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r}
    {g k : Fin n → Fin p → ℝ → ℝ} (hg : IsProbDensityMatrix g) (hk : IsProbDensityMatrix k)
    (i : Fin n) (j : Fin p) {σ' μ' : ℝ} (hσ₀ : 0 < (θ g).sigma)
    (hσ : HasDerivAt (fun ε : ℝ ↦ (θ (contaminatedDensity g k ε)).sigma) σ' 0)
    (hμ : HasDerivAt (fun ε : ℝ ↦ (θ (contaminatedDensity g k ε)).eval i j) μ' 0) :
    HasDerivAt (fun ε : ℝ ↦ dicmrT2 f α θ (contaminatedDensity g k ε) i j)
      (dicmrT2Deriv f α (g i j) (k i j) ((θ g).eval i j) (θ g).sigma μ' σ') 0 := by
  let μ_fn : ℝ → ℝ := fun ε ↦ (θ (contaminatedDensity g k ε)).eval i j
  let σ_fn : ℝ → ℝ := fun ε ↦ (θ (contaminatedDensity g k ε)).sigma
  have hσ_pos0 : 0 < σ_fn 0 := by simpa [σ_fn] using hσ₀
  let Ig : ℝ → ℝ := fun ε ↦ ∫ x : ℝ, (f (|(x - μ_fn ε) / σ_fn ε|)) ^ α * g i j x
  let Ik : ℝ → ℝ := fun ε ↦ ∫ x : ℝ, (f (|(x - μ_fn ε) / σ_fn ε|)) ^ α * k i j x
  have hmix : HasDerivAt (fun ε : ℝ ↦ (1 - ε) * Ig ε + ε * Ik ε) (Ik 0 - Ig 0 +
      ∫ x : ℝ, α * (σ_fn 0) ^ (-2 : ℝ) * rpowDerivKernel f α (μ_fn 0) (σ_fn 0) μ' σ' x *
        g i j x) 0 :=
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))).mul
      (hasDerivAt_integral_rpow hα hf (hg i j) hσ_pos0 hμ hσ)).add ((hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_integral_rpow hα hf (hk i j) hσ_pos0 hμ hσ))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hprod := (hasDerivAt_dicmrT1 (α := α) (θ_path := fun ε ↦ θ (contaminatedDensity g k ε))
    hσ_pos0 hσ).mul hmix
  rcases hf with ⟨_, hpos, _, hle0, hdiff, _, _⟩
  have hint_b : ∀ {h : ℝ → ℝ}, IsProbDensity h → ∀ m s,
      Integrable (fun x : ℝ ↦ (f (|(x - m) / s|)) ^ α * h x) :=
    fun hh m s ↦ integrable_rpow_mul hα.le hh.1 hdiff.continuous hpos hle0 m s
  rw [show (fun ε : ℝ ↦ dicmrT2 f α θ (contaminatedDensity g k ε) i j) =
      fun ε : ℝ ↦ (σ_fn ε) ^ (-α) * ((1 - ε) * Ig ε + ε * Ik ε) by
    ext ε; rw [dicmrT2_def]; congr 1
    rw [show (fun x ↦ (f (|(x - μ_fn ε) / σ_fn ε|)) ^ α * contaminatedDensity g k ε i j x) =
        fun x ↦ (1 - ε) * ((f (|(x - μ_fn ε) / σ_fn ε|)) ^ α * g i j x) + ε *
        ((f (|(x - μ_fn ε) / σ_fn ε|)) ^ α * k i j x) by ext x; rw [contaminatedDensity_def]; ring,
      integral_add ((hint_b (hg i j) _ _).const_mul _) ((hint_b (hk i j) _ _).const_mul _),
      integral_const_mul, integral_const_mul]]
  refine hprod.congr_deriv ?_; set μ₀ := (θ g).eval i j; set σ₀ := (θ g).sigma
  have hIk_sub_Ig : (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * k i j x) -
      (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g i j x) =
      ∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * (k i j x - g i j x) := by
    rw [← integral_sub (hint_b (hk i j) _ _) (hint_b (hg i j) _ _)]; congr with x; ring
  have hp_eq : σ₀ ^ (-α) * (α * σ₀ ^ (-2 : ℝ)) = α * σ₀ ^ (-(α + 2)) := by
    rw [mul_left_comm, ← Real.rpow_add hσ₀]; ring_nf
  have hkern : σ₀ ^ (-α) * (∫ x : ℝ, α * σ₀ ^ (-2 : ℝ) * rpowDerivKernel f α μ₀ σ₀ μ' σ' x *
      g i j x) = α * σ₀ ^ (-(α + 2)) * ∫ x : ℝ, rpowDerivKernel f α μ₀ σ₀ μ' σ' x * g i j x := by
    rw [← integral_const_mul, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall
      fun a ↦ ?_); dsimp only; rw [show σ₀ ^ (-α) * (α * σ₀ ^ (-2 : ℝ) *
        rpowDerivKernel f α μ₀ σ₀ μ' σ' a * g i j a) = (σ₀ ^ (-α) * (α * σ₀ ^ (-2 : ℝ))) *
        (rpowDerivKernel f α μ₀ σ₀ μ' σ' a * g i j a) by ring, hp_eq]
  dsimp only [Ig, Ik, μ_fn, σ_fn]
  simp only [contaminatedDensity_zero, sub_zero, zero_mul, add_zero, one_mul]
  change -α * σ₀ ^ (-(α + 1)) * σ' * (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g i j x) +
      σ₀ ^ (-α) * ((∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * k i j x) -
        (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g i j x) +
        (∫ x : ℝ, α * σ₀ ^ (-2 : ℝ) * rpowDerivKernel f α μ₀ σ₀ μ' σ' x * g i j x)) =
      dicmrT2Deriv f α (g i j) (k i j) μ₀ σ₀ μ' σ'
  rw [mul_add, hIk_sub_Ig, hkern, dicmrT2Deriv_def]; dsimp only [rpowDerivKernel]; ring
/-- Quantitative upper bound on `|dicmrT2Deriv|` in terms of $f(0)^\alpha$, $M$, $K$, and
$|\sigma'|, |\mu'|$. -/
theorem abs_dicmrT2Deriv_le {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) {g_ij k_ij : ℝ → ℝ}
    (hg : IsProbDensity g_ij) (hk : IsProbDensity k_ij) (hpos : ∀ x : ℝ, 0 < f x)
    (heven : ∀ x : ℝ, f (-x) = f x) (hle0 : ∀ x : ℝ, f x ≤ f 0) (hdiff : Differentiable ℝ f)
    (hcont_deriv : Continuous (deriv f)) {K : ℝ} (hK : ∀ x : ℝ, x ^ 2 * |dpdPsi f α x| ≤ K)
    {μ₀ σ₀ M : ℝ} (μ' σ' : ℝ) (hσ₀ : 0 < σ₀)
    (hint2 : Integrable (fun x : ℝ ↦ |dpdPsi f α ((x - μ₀) / σ₀)| * g_ij x))
    (hM1 : (∫ x : ℝ, (f (|(x - μ₀) / σ₀|)) ^ α * g_ij x) ≤ M)
    (hM2 : (∫ x : ℝ, |dpdPsi f α ((x - μ₀) / σ₀)| * g_ij x) ≤ M) :
    |dicmrT2Deriv f α g_ij k_ij μ₀ σ₀ μ' σ'| ≤ 2 * σ₀ ^ (-α) * (f 0) ^ α +
      α * σ₀ ^ (-(α + 1)) * M * |σ'| + α * σ₀ ^ (-(α + 1)) * (|σ'| * K + |μ'| * (M + K)) := by
  rw [dicmrT2Deriv_def]; set u : ℝ → ℝ := fun x ↦ (x - μ₀) / σ₀
  have h1 : |σ₀ ^ (-α) * (∫ x : ℝ, (f |u x|) ^ α * (k_ij x - g_ij x))| ≤
      2 * σ₀ ^ (-α) * (f 0) ^ α := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hσ₀ _)]
    have hle_i : |∫ x : ℝ, (f |u x|) ^ α * (k_ij x - g_ij x)| ≤ 2 * (f 0) ^ α := by
      refine ((Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
        (integral_mono (integrable_rpow_mul hα.le (hk.1.sub hg.1) hdiff.continuous hpos hle0 μ₀
          σ₀).norm ((hk.1.add hg.1).const_mul ((f 0) ^ α)) fun x ↦ ?_))).trans_eq (by
        rw [integral_const_mul, show (∫ a : ℝ, (k_ij + g_ij) a) = ∫ a : ℝ, k_ij a + g_ij a from rfl,
          integral_add hk.1 hg.1, hk.2.2, hg.2.2]; ring)
      change ‖(f |u x|) ^ α * (k_ij x - g_ij x)‖ ≤ (f 0) ^ α * (k_ij x + g_ij x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hpos _).le _)]
      exact mul_le_mul (Real.rpow_le_rpow (hpos _).le (hle0 _) hα.le) ((abs_sub _ _).trans
        (by rw [abs_of_nonneg (hk.2.1 x), abs_of_nonneg (hg.2.1 x)])) (abs_nonneg _)
        (Real.rpow_nonneg (hpos 0).le _)
    nlinarith [Real.rpow_pos_of_pos hσ₀ (-α)]
  have h2 : |α * σ₀ ^ (-(α + 1)) * σ' * (∫ x : ℝ, (f |u x|) ^ α * g_ij x)| ≤
      α * σ₀ ^ (-(α + 1)) * M * |σ'| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hσ₀ _),
      abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hpos _).le _)
        (hg.2.1 x)), mul_right_comm _ M |σ'|]
    exact mul_le_mul_of_nonneg_left hM1 (by positivity)
  have h3 : |α * σ₀ ^ (-(α + 2)) * ∫ x : ℝ, rpowDerivKernel f α μ₀ σ₀ μ' σ' x * g_ij x| ≤
      α * σ₀ ^ (-(α + 1)) * (|σ'| * K + |μ'| * (M + K)) := by
    rw [show α * σ₀ ^ (-(α + 2)) * (∫ x : ℝ, rpowDerivKernel f α μ₀ σ₀ μ' σ' x * g_ij x) =
        α * σ₀ ^ (-(α + 1)) * ∫ x : ℝ, u x * dpdPsi f α (u x) * (-μ' - u x * σ') * g_ij x by
      rw [show (∫ x : ℝ, rpowDerivKernel f α μ₀ σ₀ μ' σ' x * g_ij x) =
          σ₀ * ∫ x : ℝ, u x * dpdPsi f α (u x) * (-μ' - u x * σ') * g_ij x by
        rw [← integral_const_mul]; congr with x; dsimp [u, rpowDerivKernel]; field_simp [hσ₀.ne'],
        ← mul_assoc, mul_assoc α, show σ₀ ^ (-(α + 2)) * σ₀ = σ₀ ^ (-(α + 1)) by
          rw [← Real.rpow_add_one hσ₀.ne']; congr 1; ring],
      abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hσ₀ _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let maj : ℝ → ℝ := fun x ↦ (|σ'| * K + |μ'| * K) * g_ij x + |μ'| * (|dpdPsi f α (u x)| * g_ij x)
    have hmaj_int : Integrable maj := (hg.1.const_mul _).add (hint2.const_mul _)
    have hcont_in : Continuous (fun x : ℝ ↦ u x * dpdPsi f α (u x) * (-μ' - u x * σ')) := by
      simp_rw [mul_dpdPsi_eq hdiff heven]
      have hu_c : Continuous u := (continuous_id.sub continuous_const).div_const σ₀
      exact (((hdiff.continuous.comp hu_c).rpow_const fun _ ↦ Or.inl (hpos _).ne').mul
        (hcont_deriv.comp hu_c)).mul (continuous_const.sub (hu_c.mul continuous_const))
    have hpt : ∀ x : ℝ, ‖u x * dpdPsi f α (u x) * (-μ' - u x * σ') * g_ij x‖ ≤ maj x := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hg.2.1 x)]
      set P := |dpdPsi f α (u x)|
      have htri : |u x| * P * |-μ' - u x * σ'| ≤ |u x| * P * (|μ'| + |u x| * |σ'|) :=
        mul_le_mul_of_nonneg_left (by
          rw [show -μ' - u x * σ' = -(μ' + u x * σ') by ring, abs_neg]
          exact (abs_add_le _ _).trans (by rw [abs_mul])) (by positivity)
      have hK1 : 0 ≤ (|σ'| + |μ'|) * (K - |u x| ^ 2 * P) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (by rw [sq_abs]; exact hK (u x)))
      have hK2 : 0 ≤ |μ'| * (P * (1 + |u x| ^ 2 - |u x|)) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by nlinarith))
      exact (mul_le_mul_of_nonneg_right (by linarith : |u x| * P * |-μ' - u x * σ'| ≤
        |σ'| * K + |μ'| * (P + K)) (hg.2.1 x)).trans_eq (by dsimp [maj, P]; ring)
    refine ((Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
      (integral_mono (hmaj_int.mono' (hcont_in.aestronglyMeasurable.mul
        hg.1.aestronglyMeasurable).norm (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)) hmaj_int hpt))).trans ?_
    dsimp [maj]; rw [integral_add (hg.1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, hg.2.2]; linarith [mul_le_mul_of_nonneg_left hM2 (abs_nonneg μ')]
  dsimp only [rpowDerivKernel] at h3
  linarith [(abs_add_le (σ₀ ^ (-α) * (∫ x : ℝ, (f |u x|) ^ α * (k_ij x - g_ij x)) -
    α * σ₀ ^ (-(α + 1)) * σ' * (∫ x : ℝ, (f |u x|) ^ α * g_ij x))
    (α * σ₀ ^ (-(α + 2)) * ∫ x : ℝ, u x * dpdPsi f α (u x) * (-μ' * σ₀ - (x - μ₀) * σ') *
      g_ij x)).trans (add_le_add_left (abs_sub _ _) _)]
/-- Uniform first-order B-robustness of `dicmrFunctional` for any $\alpha > 0$ under model
assumptions `ModelDensityAssumptionsA`, `IntegralFiniteAssumption`, and B-robustness of the
estimator functional $\boldsymbol{\theta}$. -/
theorem dicmr_isFirstOrderBRobust {n p r : ℕ} {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) (hn : n ≠ 0)
    (hp : p ≠ 0) (hf : ModelDensityAssumptionsA f α) {g : Fin n → Fin p → ℝ → ℝ}
    (hg : IsProbDensityMatrix g) (hint_fin : IntegralFiniteAssumption f α g)
    {θ : (Fin n → Fin p → ℝ → ℝ) → NoisyCompactSVD n p r} (hσ₀ : 0 < (θ g).sigma)
    {Kset : Set (Fin n → Fin p → ℝ → ℝ)}
    (hθ_robust : ∃ Bσ Bμ : ℝ, 0 ≤ Bσ ∧ 0 ≤ Bμ ∧ ∀ k ∈ Kset, IsProbDensityMatrix k ∧
      ∃ (σ' : ℝ) (μ' : Fin n → Fin p → ℝ),
        HasDerivAt (fun ε ↦ (θ (contaminatedDensity g k ε)).sigma) σ' 0 ∧
        (∀ i j, HasDerivAt (fun ε ↦ (θ (contaminatedDensity g k ε)).eval i j) (μ' i j) 0) ∧
        |σ'| ≤ Bσ ∧ ∀ i j, |μ' i j| ≤ Bμ) :
    IsFirstOrderBRobust (dicmrFunctional f α θ) g Kset := by
  obtain ⟨Bσ, Bμ, _, _, hKset⟩ := hθ_robust
  rcases id hf with ⟨_, hpos, heven, hle0, hdiff, hcont_deriv, K, _, hK⟩
  set σ₀ := (θ g).sigma
  let M_of : Fin n → Fin p → ℝ := fun i j ↦ (hint_fin ((θ g).eval i j) σ₀ hσ₀).choose
  have hM_s := fun i j ↦ (hint_fin ((θ g).eval i j) σ₀ hσ₀).choose_spec
  set M_sup : ℝ := ∑ i : Fin n, ∑ j : Fin p, M_of i j
  have hM_le : ∀ i j, M_of i j ≤ M_sup := fun i j ↦ (Finset.single_le_sum (fun j' _ ↦
    (hM_s i j').1) (Finset.mem_univ j)).trans (Finset.single_le_sum (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ (hM_s i' j').1) (Finset.mem_univ i))
  set C_T1 : ℝ := densityPowerIntegral f α + ((r : ℝ) * ((n : ℝ) + (p : ℝ)) /
    (2 * (n : ℝ) * (p : ℝ))) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)
  set B_T2 : ℝ := 2 * σ₀ ^ (-α) * (f 0) ^ α + α * σ₀ ^ (-(α + 1)) * M_sup * Bσ +
    α * σ₀ ^ (-(α + 1)) * (Bσ * K + Bμ * (M_sup + K))
  have hM_nn : 0 ≤ M_sup := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hM_s i j).1
  have hs1 : 0 ≤ σ₀ ^ (-α) := (Real.rpow_pos_of_pos hσ₀ _).le
  have hs2 : 0 ≤ σ₀ ^ (-(α + 1)) := (Real.rpow_pos_of_pos hσ₀ _).le
  have hf0 : 0 ≤ (f 0) ^ α := Real.rpow_nonneg (hpos 0).le _
  have h1a_nn : 0 ≤ 1 + 1 / α := add_nonneg zero_le_one (div_nonneg zero_le_one hα.le)
  refine ⟨α * σ₀ ^ (-(α + 1)) * Bσ * |C_T1| + (1 + 1 / α) * B_T2, by positivity, fun k hk_mem ↦ ?_⟩
  obtain ⟨hk_prob, σ', μ', hσ_deriv, hμ_deriv, hσ'_le, hμ'_le⟩ := hKset k hk_mem
  let D : Fin n → Fin p → ℝ :=
    fun i j ↦ dicmrT2Deriv f α (g i j) (k i j) ((θ g).eval i j) σ₀ (μ' i j) σ'
  set c_np : ℝ := (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ)))
  set d_val : ℝ := (-α * σ₀ ^ (-(α + 1)) * σ') * C_T1 - c_np * ∑ i : Fin n, ∑ j : Fin p, D i j
  have hwithin : HasDerivWithinAt (fun ε : ℝ ↦ dicmrFunctional f α θ (contaminatedDensity g k ε))
      d_val (Ici 0) 0 := by
    have hT1_d : HasDerivAt (fun ε : ℝ ↦ dicmrT1 α θ (contaminatedDensity g k ε) * C_T1)
        ((-α * σ₀ ^ (-(α + 1)) * σ') * C_T1) 0 := by
      simpa [dicmrT1_def] using (hasDerivAt_dicmrT1 (α := α)
        (θ_path := fun ε ↦ θ (contaminatedDensity g k ε)) (by simpa using hσ₀) hσ_deriv).mul_const _
    have hsum_d : HasDerivAt (fun ε : ℝ ↦ ∑ i : Fin n, ∑ j : Fin p, dicmrT2 f α θ
        (contaminatedDensity g k ε) i j) (∑ i : Fin n, ∑ j : Fin p, D i j) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_dicmrT2 hα hf hg hk_prob i j hσ₀ hσ_deriv (hμ_deriv i j)
    refine (hT1_d.sub (hsum_d.const_mul c_np)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with ε h1 h0
      have hp_ε := isProbDensityMatrix_contaminatedDensity (mem_Ici.mp h0) (mem_Iio.mp h1).le
        hg hk_prob
      exact dicmrFunctional_eq_T1_T2 hn hp θ hp_ε fun i j ↦
        integrable_rpow_mul hα.le (hp_ε i j).1 hdiff.continuous hpos hle0 _ _
    · dsimp only [Pi.sub_apply]; simp only [contaminatedDensity_zero]
      exact dicmrFunctional_eq_T1_T2 hn hp θ hg fun i j ↦ ((hM_s i j).2 i j).1
  refine ⟨|d_val|, hasCriterionInfluence_of_hasDerivWithinAt hwithin, ?_⟩
  have hD_le : ∀ i j, |D i j| ≤ B_T2 := fun i j ↦
    (abs_dicmrT2Deriv_le hα (hg i j) (hk_prob i j) hpos heven hle0 hdiff hcont_deriv hK (μ' i j) σ'
      hσ₀ ((hM_s i j).2 i j).2.1 (((hM_s i j).2 i j).2.2.1.trans (hM_le i j))
      (((hM_s i j).2 i j).2.2.2.trans (hM_le i j))).trans
      (by dsimp [B_T2]; gcongr; exact hμ'_le i j)
  have hnp : 0 < (n : ℝ) * (p : ℝ) := by positivity
  have hsum_le : |∑ i : Fin n, ∑ j : Fin p, D i j| ≤ ((n : ℝ) * (p : ℝ)) * B_T2 :=
    (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs
      _ _)).trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hD_le i j)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have h1_le : |(-α * σ₀ ^ (-(α + 1)) * σ') * C_T1| ≤ α * σ₀ ^ (-(α + 1)) * Bσ * |C_T1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hσ₀ _)]
    gcongr
  have h2_le : |c_np * ∑ i : Fin n, ∑ j : Fin p, D i j| ≤ (1 + 1 / α) * B_T2 := by
    dsimp [c_np]; rw [abs_mul, abs_mul, abs_of_nonneg h1a_nn, abs_of_pos (one_div_pos.mpr hnp)]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hnp.ne'])
  exact (abs_sub _ _).trans (add_le_add h1_le h2_le)

private noncomputable def gaussOverlap (h : ℝ → ℝ) : ℝ := ∫ x : ℝ, φ₀ x * h x
private lemma gaussOverlap_int {h : ℝ → ℝ} (hh : IsProbDensity h) :
    Integrable (fun x : ℝ ↦ φ₀ x * h x) := hh.1.bdd_mul (c := φ₀ 0) φ₀_cont.aestronglyMeasurable
  (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (φ₀_pos x).le]; exact φ₀_le0 x)
private lemma gaussOverlap_bd {h : ℝ → ℝ} (hh : IsProbDensity h) :
    0 ≤ gaussOverlap h ∧ gaussOverlap h ≤ φ₀ 0 :=
  ⟨integral_nonneg fun x ↦ mul_nonneg (φ₀_pos x).le (hh.2.1 x),
    (integral_mono (gaussOverlap_int hh) (hh.1.const_mul _) fun x ↦ mul_le_mul_of_nonneg_right
      (φ₀_le0 x) (hh.2.1 x)).trans_eq (by rw [integral_const_mul, hh.2.2, mul_one])⟩

/-- Concrete Gaussian non-vacuity witness for `dicmr_isFirstOrderBRobust` on $n = p = 2$, $r = 1$,
$f = \phi$, $\alpha = 1/2$, $g_{ij} = \phi$, and `Kset = {k | IsProbDensityMatrix k}`, with
non-vanishing derivatives $\sigma' \ne 0$ and $\mu'_{ij} \ne 0$ at $k_0 \in \mathrm{Kset}$. -/
theorem exists_gaussian_dicmr_B_robust_witness :
    let f : ℝ → ℝ := gaussianPDFReal 0 1; let α : ℝ := 1 / 2
    let g : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ gaussianPDFReal 0 1
    let Kset : Set (Fin 2 → Fin 2 → ℝ → ℝ) := {k | IsProbDensityMatrix k}
    ∃ θ : (Fin 2 → Fin 2 → ℝ → ℝ) → NoisyCompactSVD 2 2 1,
      ModelDensityAssumptionsA f α ∧ IsProbDensityMatrix g ∧ IntegralFiniteAssumption f α g ∧
      (∀ h, IsProbDensityMatrix h →
        (θ h).IsCompactSVD (θ h).eval ∧ 0 < (θ h).sigma ∧ (θ h).eval.rank = 1) ∧
      (∃ k₀ ∈ Kset, ∃ σ' : ℝ, ∃ μ' : Fin 2 → Fin 2 → ℝ,
        HasDerivAt (fun ε ↦ (θ (contaminatedDensity g k₀ ε)).sigma) σ' 0 ∧
        (∀ i j, HasDerivAt (fun ε ↦ (θ (contaminatedDensity g k₀ ε)).eval i j) (μ' i j) 0) ∧
        σ' ≠ 0 ∧ ∀ i j, μ' i j ≠ 0) ∧
      IsFirstOrderBRobust (dicmrFunctional f α θ) g Kset := by
  dsimp only; set g₀ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ φ₀
  have hφ := isProbDensity_gaussianPDFReal; let w : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ w i
  let θ : (Fin 2 → Fin 2 → ℝ → ℝ) → NoisyCompactSVD 2 2 1 :=
    fun h ↦ ⟨⟨U₀, fun _ ↦ 1 + gaussOverlap (h 0 0), U₀⟩, 1 + gaussOverlap (h 0 0)⟩
  have hU₀ : U₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    simp [U₀, w, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hg_prob : IsProbDensityMatrix g₀ := fun _ _ ↦ hφ
  have hfA := modelDensityAssumptionsA_gaussianPDFReal (α := 1 / 2) (by norm_num)
  have hIf := integralFiniteAssumption_gaussianPDFReal (α := 1 / 2) (by norm_num) hg_prob
  have heval_θ : ∀ h (i j : Fin 2), (θ h).eval i j = (1 + gaussOverlap (h 0 0)) * (w i * w j) :=
    fun h i j ↦ by rw [NoisyCompactSVD.eval_one_apply]; dsimp [θ, U₀]; ring
  have hw_bd : ∀ i j : Fin 2, w i * w j ≠ 0 ∧ |w i * w j| ≤ 1 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [w]
  have hderiv_θ : ∀ {k : Fin 2 → Fin 2 → ℝ → ℝ}, IsProbDensityMatrix k →
      HasDerivAt (fun ε ↦ (θ (contaminatedDensity g₀ k ε)).sigma)
        (gaussOverlap (k 0 0) - gaussOverlap φ₀) 0 ∧
      ∀ i j, HasDerivAt (fun ε ↦ (θ (contaminatedDensity g₀ k ε)).eval i j)
        ((gaussOverlap (k 0 0) - gaussOverlap φ₀) * (w i * w j)) 0 := fun {k} hk ↦ by
    have haff : ∀ ε : ℝ, gaussOverlap (contaminatedDensity g₀ k ε 0 0) =
        gaussOverlap φ₀ + ε * (gaussOverlap (k 0 0) - gaussOverlap φ₀) := fun ε ↦ by
      dsimp [gaussOverlap, contaminatedDensity, g₀]
      rw [show (fun x ↦ φ₀ x * ((1 - ε) * φ₀ x + ε * k 0 0 x)) = fun x ↦ (1 - ε) * (φ₀ x * φ₀ x)
          + ε * (φ₀ x * k 0 0 x) by ext x; ring, integral_add ((gaussOverlap_int hφ).const_mul _)
        ((gaussOverlap_int (hk 0 0)).const_mul _), integral_const_mul, integral_const_mul]; ring
    have hd_s := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (by
      rw [funext haff]; exact ((hasDerivAt_const (0 : ℝ) _).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const _)).congr_deriv (by ring) :
      HasDerivAt (fun ε ↦ gaussOverlap (contaminatedDensity g₀ k ε 0 0))
        (gaussOverlap (k 0 0) - gaussOverlap φ₀) 0)).congr_deriv (zero_add _)
    exact ⟨hd_s, fun i j ↦ by simp_rw [heval_θ]; exact hd_s.mul_const (w i * w j)⟩
  let k₀ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ x ↦ (1 / 4 : ℝ) * φ₀ (x / 4)
  have hk₀ : IsProbDensityMatrix k₀ := fun _ _ ↦ ⟨(hφ.1.comp_div (by norm_num)).const_mul _,
    fun _ ↦ mul_nonneg (by norm_num) (φ₀_pos _).le, by dsimp [k₀]; rw [integral_const_mul,
      Measure.integral_comp_div, hφ.2.2, smul_eq_mul]; norm_num⟩
  refine ⟨θ, hfA, hg_prob, hIf, fun h hh ↦ ?_, ?_, ?_⟩
  · have hpos_s : 0 < 1 + gaussOverlap (h 0 0) := by linarith [(gaussOverlap_bd (hh 0 0)).1]
    refine ⟨⟨hU₀, hU₀, fun _ ↦ hpos_s.le, rfl⟩, hpos_s, le_antisymm (θ h).rank_eval_le ?_⟩
    have hsub := (θ h).eval.rank_submatrix_le (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
    rwa [show (θ h).eval.submatrix (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) = ((1 + gaussOverlap
        (h 0 0)) * (w 0 * w 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext a b; fin_cases a; fin_cases b; rw [Matrix.submatrix_apply, heval_θ]; simp,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero
        hpos_s.ne' (hw_bd 0 0).1)), Matrix.rank_one, Fintype.card_fin] at hsub
  · have hov_k := (integral_mono (gaussOverlap_int (hk₀ 0 0)) (hφ.1.const_mul ((1 / 4 : ℝ) * φ₀ 0))
      fun x ↦ by dsimp [k₀]; nlinarith [φ₀_le0 (x / 4), φ₀_pos x]).trans_eq
      (by rw [integral_const_mul, hφ.2.2, mul_one])
    have hov_g : gaussOverlap φ₀ = φ₀ 0 * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      dsimp [gaussOverlap, φ₀]; rw [show (fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 x) =
        fun x ↦ (gaussianPDFReal 0 1 x) ^ (1 + (1 : ℝ)) by ext x; norm_num [Real.rpow_two, sq],
        integral_gaussianPDFReal_rpow (by norm_num), gaussianPDFReal_zero_one_zero]; norm_num
    have hlt_p : (1 / 4 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 2) := lt_of_pow_lt_pow_left₀ 2
      (Real.rpow_nonneg two_pos.le _) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
          show ((-(1 : ℝ) / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num)
    have hneq : gaussOverlap (k₀ 0 0) ≠ gaussOverlap φ₀ :=
      (hov_k.trans_lt (by nlinarith [φ₀_pos 0, hov_g])).ne
    exact ⟨k₀, hk₀, _, _, (hderiv_θ hk₀).1, (hderiv_θ hk₀).2, sub_ne_zero.mpr hneq,
      fun i j ↦ mul_ne_zero (sub_ne_zero.mpr hneq) (hw_bd i j).1⟩
  · apply dicmr_isFirstOrderBRobust (by norm_num) (by decide) (by decide) hfA hg_prob hIf
      (by dsimp [θ]; linarith [(gaussOverlap_bd hφ).1])
    have hbg := gaussOverlap_bd hφ; have hφ0 := (φ₀_pos 0).le
    refine ⟨φ₀ 0, φ₀ 0, hφ0, hφ0, fun k hk ↦ ?_⟩
    have hbk := gaussOverlap_bd (hk 0 0)
    have hd_le : |gaussOverlap (k 0 0) - gaussOverlap φ₀| ≤ φ₀ 0 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨hk, _, _, (hderiv_θ hk).1, (hderiv_θ hk).2, hd_le, fun i j ↦ ?_⟩
    rw [abs_mul]; exact (mul_le_mul hd_le (hw_bd i j).2 (abs_nonneg _) hφ0).trans_eq (mul_one _)

/-! ## Section 4.2: Discrete Rank Breakdown-Point Analysis -/

/-- Discrete rank parameter space $\Theta_{n,p} = \{0, 1, \dots, \min(n, p)\}$. -/
def rankParamSpace (n p : ℕ) : Set ℕ := Set.Icc 0 (min n p)
theorem rankParamSpace_def (n p : ℕ) : rankParamSpace n p = Set.Icc 0 (min n p) := by rfl
/-- Boundary $\partial \Theta_{n,p} = \{0, \min(n, p)\}$ of the discrete rank parameter space. -/
def rankBoundary (n p : ℕ) : Set ℕ := {0, min n p}
theorem rankBoundary_def (n p : ℕ) : rankBoundary n p = {0, min n p} := by rfl
/-- Every real $n \times p$ matrix has rank belonging to `rankParamSpace n p`. -/
theorem rank_mem_rankParamSpace {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    A.rank ∈ rankParamSpace n p := ⟨Nat.zero_le _, le_min A.rank_le_height A.rank_le_width⟩
/-- Predicate asserting that $B$ differs from $A$ in at most one matrix entry $(i_0, j_0)$. -/
def IsSingleEntryPerturbation {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∃ (i₀ : Fin n) (j₀ : Fin p) (δ : ℝ), B = A + Matrix.single i₀ j₀ δ
theorem isSingleEntryPerturbation_def {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    IsSingleEntryPerturbation A B ↔ ∃ i₀ j₀ δ, B = A + Matrix.single i₀ j₀ δ := by rfl
private lemma rank_single_le_one {n p : ℕ} (i₀ : Fin n) (j₀ : Fin p) (δ : ℝ) :
    (Matrix.single i₀ j₀ δ).rank ≤ 1 := by
  rw [show Matrix.single i₀ j₀ δ = Matrix.vecMulVec (Pi.single i₀ δ) (Pi.single j₀ (1 : ℝ)) by
    ext i j; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
    rcases eq_or_ne i i₀ with rfl | _ <;> rcases eq_or_ne j j₀ with rfl | _ <;> simp [*, Ne.symm]]
  exact Matrix.rank_vecMulVec_le _ _
/-- Modifying a single entry of a real matrix changes its rank by at most $1$. -/
theorem rank_sub_le_one_of_isSingleEntryPerturbation {n p : ℕ} {A B : Matrix (Fin n) (Fin p) ℝ}
    (h : IsSingleEntryPerturbation A B) : B.rank ≤ A.rank + 1 ∧ A.rank ≤ B.rank + 1 := by
  rcases h with ⟨i₀, j₀, δ, rfl⟩
  refine ⟨(Matrix.rank_add_le A _).trans (Nat.add_le_add_left (rank_single_le_one i₀ j₀ δ) _), ?_⟩
  conv_lhs => rw [show A = (A + Matrix.single i₀ j₀ δ) + Matrix.single i₀ j₀ (-δ) by
    ext i j; simp [Matrix.single_apply]; split_ifs <;> ring]
  exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left (rank_single_le_one i₀ j₀ (-δ)) _)
/-- For $\min(n, p) \ge 4$ and $\mathrm{rank}(A) = 2$, any single-entry perturbation $B$ of $A$
has rank in $\{1, 2, 3\}$ and strictly avoids `rankBoundary n p = {0, min n p}`. -/
theorem rank_single_entry_perturbation_not_mem_boundary {n p : ℕ} {A B : Matrix (Fin n) (Fin p) ℝ}
    (hmin : 4 ≤ min n p) (hA : A.rank = 2) (hB : IsSingleEntryPerturbation A B) :
    B.rank ∈ ({1, 2, 3} : Set ℕ) ∧ B.rank ∉ rankBoundary n p := by
  obtain ⟨hle1, hle2⟩ := rank_sub_le_one_of_isSingleEntryPerturbation hB; rw [hA] at hle1 hle2
  exact ⟨by simp; omega, by simp [rankBoundary_def]; omega⟩
private lemma fin4_diag_rank (w : Fin 4 → ℝ) (s : Finset (Fin 4)) (hs : ∀ i, i ∈ s ↔ w i ≠ 0) :
    (Matrix.diagonal w).rank = s.card := by
  classical
  rw [Matrix.rank_diagonal, Fintype.card_of_subtype s hs]
/-- Explicit $4 \times 4$ rank-$2$ diagonal matrix witness $\mathrm{diag}(1, 1, 0, 0)$ attaining all
three candidate ranks $1$, $2$, and $3$ via non-zero single-entry perturbations. -/
theorem exists_rank_one_two_three_single_entry_perturbations :
    ∃ A B₁ B₂ B₃ : Matrix (Fin 4) (Fin 4) ℝ,
      A.rank = 2 ∧ IsSingleEntryPerturbation A B₁ ∧ B₁.rank = 1 ∧
      IsSingleEntryPerturbation A B₂ ∧ B₂.rank = 2 ∧ B₂ ≠ A ∧
      IsSingleEntryPerturbation A B₃ ∧ B₃.rank = 3 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]
  have hd : ∀ (i₀ : Fin 4) (δ : ℝ) (w : Fin 4 → ℝ) (s : Finset (Fin 4)),
      (∀ i, w i = if i = i₀ then ![1, 1, 0, 0] i + δ else ![1, 1, 0, 0] i) →
      (∀ i, i ∈ s ↔ w i ≠ 0) → IsSingleEntryPerturbation A (A + Matrix.single i₀ i₀ δ) ∧
      (A + Matrix.single i₀ i₀ δ).rank = s.card := fun i₀ δ w s hw hs ↦ by
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    rw [show A + Matrix.single i₀ i₀ δ = Matrix.diagonal w by
      ext i j; simp only [A, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply, hw]
      rcases eq_or_ne i j with rfl | hne <;> rcases eq_or_ne i i₀ with rfl | hi0 <;>
        simp [*, Ne.symm]]
    exact fin4_diag_rank w s hs
  have h1 := hd 1 (-1) ![1, 0, 0, 0] {0} (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
  have h2 := hd 0 1 ![2, 1, 0, 0] {0, 1} (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
  have h3 := hd 2 1 ![1, 1, 1, 0] {0, 1, 2} (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
  exact ⟨A, _, _, _, fin4_diag_rank _ {0, 1} (fun i ↦ by fin_cases i <;> norm_num), h1.1, h1.2,
    h2.1, h2.2, fun h ↦ by
      have h0 := congrFun (congrFun h 0) 0; norm_num [A, Matrix.diagonal, Matrix.single] at h0,
    h3.1, h3.2⟩

end Papers.arxiv_2510_19583
