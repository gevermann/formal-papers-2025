module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Zhou, Shu Liu, Xinzhe Zuo, Wuchen Li,
   "Accelerated Markov Chain Monte Carlo Algorithms on Discrete States", arXiv:2505.12599v3,
   https://arxiv.org/abs/2505.12599. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12599.MarkovPreliminaries
public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reversible Markov Chains as Wasserstein Gradient Flows and Damped Hamiltonian Lifts

This module formalizes under standard Lean axioms the Wasserstein gradient flow formulation of
reversible finite-state continuous-time Markov chains, the graphical Wasserstein metric and its
Moore–Penrose pseudoinverse geometry, the discrete Benamou–Brenier variational formula, and the
Euclidean damped Hamiltonian lift of Nesterov's accelerated gradient ODE.

## Main declarations

* **Entropy generators and $f$-divergence**: `IsEntropyGenerator`, `chiSqGenerator`,
  `isEntropyGenerator_chiSqGenerator`, `klGenerator`, `isEntropyGenerator_klGenerator`,
  `fDivergence`, `gradFDivergence`, `fDivergence_nonneg`, `fDivergence_eq_zero_iff`,
  `hasDerivAt_fDivergence_coord`, `fDivergence_chiSqGenerator`, `fDivergence_klGenerator`.
* **Mobility functions and logarithmic mean**: `mobility`, `mobility_symm`, `mobility_pos`,
  `mobility_mul_deriv_sub`, `mobility_chiSqGenerator`, `logMeanPartialLeft`,
  `mobility_klGenerator`, `logMean_eq_mul_one_sub_div_div_log`, `hasDerivAt_logMean_left`,
  `hasDerivAt_logMean_coord`, `stateMobility`, `isSymm_stateMobility`, `stateMobility_pos`.
* **Onsager response matrix, Moore–Penrose pseudoinverse, and Wasserstein gradient flow**:
  `onsagerMatrix`, `dotProduct_mulVec_onsagerMatrix`, `posSemidef_onsagerMatrix`,
  `setOf_mulVec_onsagerMatrix_eq_zero`, `setOf_vecMul_onsagerMatrix_eq_zero`,
  `dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent`,
  `posSemidef_onsagerMatrix_stateMobility`,
  `setOf_mulVec_onsagerMatrix_stateMobility_eq_zero`,
  `setOf_vecMul_onsagerMatrix_stateMobility_eq_zero`,
  `dotProduct_mulVec_onsagerMatrix_stateMobility_pos_of_mem_simplexTangent`,
  `setOf_mulVec_covariancePseudoInverse_onsagerMatrix`,
  `setOf_vecMul_covariancePseudoInverse_onsagerMatrix`,
  `onsagerMatrix_mul_covariancePseudoInverse`, `covariancePseudoInverse_mul_onsagerMatrix`,
  `dotProduct_mulVec_covariancePseudoInverse_onsagerMatrix_pos`,
  `dotProduct_vecMul_onsagerMatrix_covariancePseudoInverse`,
  `IsAdmissibleBBPath`, `graphWassersteinSq`, `graphWassersteinSq_nonneg`,
  `graphWassersteinSq_self`, `graphWassersteinSq_const_mobility`, `wassersteinGrad`,
  `wassersteinGrad_mem_simplexTangent`, `eq_wassersteinGrad_iff`,
  `forward_master_eq_neg_wassersteinGrad_fDivergence`.
* **Euclidean Nesterov ODE and damped Hamiltonian lift**: `euclideanHamiltonian`,
  `IsEuclideanNesterovSol`, `IsDampedHamiltonianSol`,
  `isDampedHamiltonianSol_iff_isEuclideanNesterovSol`, `hasDerivAt_euclideanHamiltonian`,
  `deriv_euclideanHamiltonian_nonpos`.
* **Benchmark witness**: `benchmarkInitFinTwo`, `isPosProbDist_benchmarkInitFinTwo`,
  `wasserstein_benchmarkFinTwo_nonvacuous`.

## Source correspondence

`main.tex` (`arXiv:2505.12599v3`):
* Introduction (Eq. (2), lines 114–116) and Appendix C (lines 1427–1430): logarithmic mean
  identities and coordinate partial derivative.
* Section 2.2 (lines 214–290): $f$-divergence (Eq. (6), line 221), mobility rewrite of the
  forward master equation (Eq. (7), line 227), mobility function (Eq. (8), line 234), Onsager
  response matrix (Eq. (9), line 245), preconditioned Wasserstein gradient flow (Eq. (10),
  line 252), graphical Wasserstein metric (Eqs. (11) and (13), lines 258–266), graphical continuity
  equation (Eq. (12), line 262), and graphical Benamou–Brenier squared distance (Eq. (14),
  line 278).
* Section 2.3 (lines 292–355): continuous Nesterov accelerated ODE (Eq. (17), line 327),
  Maddison–Paul–Moulines–Doucet damped Hamiltonian system, and Hamiltonian energy dissipation.
* Appendix A (lines 1299–1339): positive semidefiniteness and kernel of the weighted graph
  Laplacian $\mathbb{K}(p)$ (Lemma 11), Moore–Penrose projection
  $\Pi = \mathbb{K}(p)^\dagger \mathbb{K}(p) = \mathbb{K}(p) \mathbb{K}(p)^\dagger$, and
  uniqueness and closed-form derivation of $\mathrm{grad}\,\mathrm{D}_f(p \| \pi)$.

## Formalization Notes

* **Lemma 11 proof sign convention (`main.tex` lines 1301–1307)**: Lemma 11 (`main.tex` line 1301)
  states that $\mathbb{K}(p)$ is positive semi-definite with kernel $\mathrm{span}(\mathbbm{1})$
  (consistent with Eq. (9), $K_{ij} = -\omega_{ij}\theta_{ij}$), whereas the intermediate display
  in the proof text (`main.tex` lines 1306–1307) has the opposite sign on the quadratic form;
  `posSemidef_onsagerMatrix` formalizes the positive semi-definiteness of $\mathbb{K}(p)$ directly.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_12599

/-! ### 1. Entropy generators and $f$-divergence -/

section EntropyGeneratorsAndDivergence
variable {V : Type*}

/-- An entropy generator $f : \mathbb{R} \to \mathbb{R}$ satisfies $f(1) = 0$, is continuous on
$[0, \infty)$, is twice differentiable on $(0, \infty)$, and has strictly positive second
derivative $f''(x) > 0$ for all $x > 0$. -/
@[nolint defsWithUnderscore]
def IsEntropyGenerator (f : ℝ → ℝ) : Prop :=
  f 1 = 0 ∧ ContinuousOn f (Set.Ici 0) ∧
    (∀ x > 0, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
    ∀ x > 0, 0 < deriv (deriv f) x

/-- Definitional expansion of `IsEntropyGenerator`. -/
lemma isEntropyGenerator_def (f : ℝ → ℝ) :
    IsEntropyGenerator f = (f 1 = 0 ∧ ContinuousOn f (Set.Ici 0) ∧
      (∀ x > 0, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
      ∀ x > 0, 0 < deriv (deriv f) x) := by rfl
/-- Characterization of `IsEntropyGenerator` via its four defining properties. -/
@[simp, grind =] lemma isEntropyGenerator_iff {f : ℝ → ℝ} :
    IsEntropyGenerator f ↔ f 1 = 0 ∧ ContinuousOn f (Set.Ici 0) ∧
      (∀ x > 0, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
      ∀ x > 0, 0 < deriv (deriv f) x := by rfl
/-- Normalization $f(1) = 0$ of an entropy generator. -/
lemma IsEntropyGenerator.map_one {f : ℝ → ℝ} (hf : IsEntropyGenerator f) : f 1 = 0 := hf.1
/-- Continuity of an entropy generator on $[0, \infty)$. -/
lemma IsEntropyGenerator.continuousOn {f : ℝ → ℝ} (hf : IsEntropyGenerator f) :
    ContinuousOn f (Set.Ici 0) := hf.2.1
/-- Differentiability of an entropy generator at $x > 0$. -/
lemma IsEntropyGenerator.differentiableAt {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ f x := (hf.2.2.1 x hx).1
/-- Differentiability of the first derivative of an entropy generator at $x > 0$. -/
lemma IsEntropyGenerator.differentiableAt_deriv {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ (deriv f) x := (hf.2.2.1 x hx).2
/-- Strict positivity $f''(x) > 0$ of an entropy generator on $(0, \infty)$. -/
lemma IsEntropyGenerator.deriv_deriv_pos {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {x : ℝ}
    (hx : 0 < x) : 0 < deriv (deriv f) x := hf.2.2.2 x hx

/-- For any entropy generator $f$, `deriv f` is strictly increasing on $(0, \infty)$. -/
theorem IsEntropyGenerator.strictMonoOn_deriv {f : ℝ → ℝ} (hf : IsEntropyGenerator f) :
    StrictMonoOn (deriv f) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hf.differentiableAt_deriv hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; exact hf.deriv_deriv_pos hx

/-- Every entropy generator $f$ is strictly convex on $[0, \infty)$. -/
theorem IsEntropyGenerator.strictConvexOn {f : ℝ → ℝ} (hf : IsEntropyGenerator f) :
    StrictConvexOn ℝ (Set.Ici 0) f := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hf.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact hf.deriv_deriv_pos hx

/-- Every entropy generator $f$ is convex on $[0, \infty)$. -/
theorem IsEntropyGenerator.convexOn {f : ℝ → ℝ} (hf : IsEntropyGenerator f) :
    ConvexOn ℝ (Set.Ici 0) f := hf.strictConvexOn.convexOn

/-- Chi-squared entropy generator $f(x) = \frac{1}{2}(x - 1)^2$. -/
@[nolint defsWithUnderscore]
noncomputable def chiSqGenerator (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - 1) ^ 2
/-- Definitional expansion of `chiSqGenerator`. -/
lemma chiSqGenerator_def (x : ℝ) : chiSqGenerator x = (1 / 2 : ℝ) * (x - 1) ^ 2 := by rfl
/-- Pointwise evaluation of `chiSqGenerator`. -/
@[simp, grind =] lemma chiSqGenerator_apply (x : ℝ) :
    chiSqGenerator x = (1 / 2 : ℝ) * (x - 1) ^ 2 := by rfl
/-- First derivative $f'(x) = x - 1$ of `chiSqGenerator`. -/
@[simp, grind =] lemma deriv_chiSqGenerator : deriv chiSqGenerator = fun x ↦ x - 1 := by
  ext x
  have hd : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u - 1) ^ 2) ((1 / 2 : ℝ) * (2 * (x - 1) ^ 1 * 1))
      x := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (2 * (x - 1) ^ 1 * 1) = x - 1 := by ring
  rw [hval] at hd; exact hd.deriv
/-- Second derivative $f''(x) = 1$ of `chiSqGenerator`. -/
@[grind =] lemma deriv_deriv_chiSqGenerator :
    deriv (deriv chiSqGenerator) = fun _ ↦ 1 := by
  rw [deriv_chiSqGenerator]; ext x; exact ((hasDerivAt_id' x).sub_const 1).deriv

/-- `chiSqGenerator` is an entropy generator. -/
theorem isEntropyGenerator_chiSqGenerator : IsEntropyGenerator chiSqGenerator := by
  refine ⟨by norm_num [chiSqGenerator_apply], ?_, fun x _ ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_⟩
  · unfold chiSqGenerator; fun_prop
  · unfold chiSqGenerator; fun_prop
  · rw [deriv_chiSqGenerator]; fun_prop
  · rw [deriv_deriv_chiSqGenerator]; exact one_pos

/-- Kullback–Leibler entropy generator $f(x) = x \log x$ (with $0 \log 0 = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def klGenerator (x : ℝ) : ℝ := x * Real.log x
/-- Definitional expansion of `klGenerator`. -/
lemma klGenerator_def (x : ℝ) : klGenerator x = x * Real.log x := by rfl
/-- Pointwise evaluation of `klGenerator`. -/
@[simp, grind =] lemma klGenerator_apply (x : ℝ) : klGenerator x = x * Real.log x := by rfl
/-- First derivative $f'(x) = \log x + 1$ of `klGenerator` at $x \ne 0$. -/
lemma deriv_klGenerator_of_ne {x : ℝ} (hx : x ≠ 0) : deriv klGenerator x = Real.log x + 1 :=
  (Real.hasDerivAt_mul_log hx).deriv
/-- Second derivative $f''(x) = x^{-1}$ of `klGenerator` at $x > 0$. -/
lemma deriv_deriv_klGenerator_of_pos {x : ℝ} (hx : 0 < x) : deriv (deriv klGenerator) x = x⁻¹ := by
  have heq : deriv klGenerator =ᶠ[nhds x] fun u ↦ Real.log u + 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu using deriv_klGenerator_of_ne hu.ne'
  exact (((Real.hasDerivAt_log hx.ne').add_const 1).congr_of_eventuallyEq heq).deriv

/-- `klGenerator` is an entropy generator. -/
theorem isEntropyGenerator_klGenerator : IsEntropyGenerator klGenerator := by
  refine ⟨by simp [klGenerator_apply], Real.continuous_mul_log.continuousOn,
    fun x hx ↦ ⟨(Real.hasDerivAt_mul_log hx.ne').differentiableAt, ?_⟩, fun x hx ↦ ?_⟩
  · have heq : deriv klGenerator =ᶠ[nhds x] fun u ↦ Real.log u + 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu using deriv_klGenerator_of_ne hu.ne'
    exact (((Real.hasDerivAt_log hx.ne').add_const 1).congr_of_eventuallyEq heq).differentiableAt
  · rw [deriv_deriv_klGenerator_of_pos hx]; exact inv_pos.mpr hx

/-- Discrete $f$-divergence $\mathrm{D}_f(p \| \pi) = \sum_{i \in V} f(p_i / \pi_i)\,\pi_i$. -/
@[nolint defsWithUnderscore]
noncomputable def fDivergence [Fintype V] (f : ℝ → ℝ) (π p : V → ℝ) : ℝ := ∑ i, f (p i / π i) * π i
/-- Definitional expansion of `fDivergence`. -/
lemma fDivergence_def [Fintype V] (f : ℝ → ℝ) (π p : V → ℝ) :
    fDivergence f π p = ∑ i, f (p i / π i) * π i := by rfl

/-- Flat Euclidean gradient $\nabla_p \mathrm{D}_f(p \| \pi)_i = f'(p_i / \pi_i)$ of the
$f$-divergence with respect to $p$. -/
@[nolint defsWithUnderscore]
noncomputable def gradFDivergence (f : ℝ → ℝ) (π p : V → ℝ) : V → ℝ := fun i ↦ deriv f (p i / π i)
/-- Definitional expansion of `gradFDivergence`. -/
lemma gradFDivergence_def (f : ℝ → ℝ) (π p : V → ℝ) :
    gradFDivergence f π p = fun i ↦ deriv f (p i / π i) := by rfl
/-- Coordinate evaluation of `gradFDivergence`. -/
@[simp, grind =] lemma gradFDivergence_apply (f : ℝ → ℝ) (π p : V → ℝ) (i : V) :
    gradFDivergence f π p i = deriv f (p i / π i) := by rfl

/-- Nonnegativity $\mathrm{D}_f(p \| \pi) \ge 0$ of the $f$-divergence via Jensen's inequality. -/
theorem fDivergence_nonneg [Fintype V] {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} (hπ : IsPosProbDist π) (hp : ProbabilityTheory.IsProbDist p) :
    0 ≤ fDivergence f π p := by
  have hjensen := hf.convexOn.map_sum_le (t := Finset.univ) (w := π)
    (p := fun i ↦ p i / π i) (fun i _ ↦ hπ.nonneg i) hπ.sum_eq_one
    (fun i _ ↦ div_nonneg (hp.nonneg i) (hπ.nonneg i))
  have hmean : ∑ i, π i • (p i / π i) = 1 := by
    calc ∑ i, π i • (p i / π i) = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_eq_mul]; exact mul_div_cancel₀ _ (hπ.pos i).ne'
      _ = 1 := hp.sum_eq_one
  rw [hmean, hf.map_one] at hjensen
  exact hjensen.trans_eq (by simp [fDivergence_def, smul_eq_mul, mul_comm])

/-- Strict definiteness of $f$-divergence: $\mathrm{D}_f(p \| \pi) = 0$ if and only if $p = \pi$. -/
theorem fDivergence_eq_zero_iff [Fintype V] {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} (hπ : IsPosProbDist π) (hp : ProbabilityTheory.IsProbDist p) :
    fDivergence f π p = 0 ↔ p = π := by
  classical
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hne_ratio : p i₀ / π i₀ ≠ 1 := fun h1 ↦ hi₀ ((div_eq_one_iff_eq (hπ.pos i₀).ne').mp h1)
    set S : Finset V := Finset.univ.erase i₀
    by_cases hS : S.Nonempty
    · set wS : ℝ := ∑ j ∈ S, π j
      have hwS_pos : 0 < wS := Finset.sum_pos (fun j _ ↦ hπ.pos j) hS
      have hw_sum : π i₀ + wS = 1 := by
        rw [← hπ.sum_eq_one]; exact Finset.add_sum_erase _ _ (Finset.mem_univ i₀)
      set yS : ℝ := ∑ j ∈ S, (π j / wS) * (p j / π j)
      have hyS_mem : yS ∈ Set.Ici (0 : ℝ) := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (hπ.nonneg j) hwS_pos.le) (div_nonneg (hp.nonneg j) (hπ.nonneg j))
      have hjenS : f yS ≤ ∑ j ∈ S, (π j / wS) * f (p j / π j) := by
        simpa only [smul_eq_mul] using hf.convexOn.map_sum_le (t := S) (w := fun j ↦ π j / wS)
          (p := fun j ↦ p j / π j) (fun j _ ↦ div_nonneg (hπ.nonneg j) hwS_pos.le)
          (by rw [← Finset.sum_div, div_self hwS_pos.ne'])
          (fun j _ ↦ div_nonneg (hp.nonneg j) (hπ.nonneg j))
      have hmulS : wS * f yS ≤ ∑ j ∈ S, f (p j / π j) * π j := by
        calc wS * f yS ≤ wS * ∑ j ∈ S, (π j / wS) * f (p j / π j) :=
              mul_le_mul_of_nonneg_left hjenS hwS_pos.le
          _ = ∑ j ∈ S, f (p j / π j) * π j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hwne : wS ≠ 0 := hwS_pos.ne'; field_simp [hwne]
      have hcomb_eq : π i₀ * (p i₀ / π i₀) + wS * yS = 1 := by
        have h2 : wS * yS = ∑ j ∈ S, p j := by
          dsimp [yS]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hwne : wS ≠ 0 := hwS_pos.ne'; have hπne : π j ≠ 0 := (hπ.pos j).ne'
          field_simp [hwne, hπne]
        rw [mul_div_cancel₀ _ (hπ.pos i₀).ne', h2, ← hp.sum_eq_one]
        exact Finset.add_sum_erase _ _ (Finset.mem_univ i₀)
      have hne_y : p i₀ / π i₀ ≠ yS := fun heq_y ↦ hne_ratio (by nlinarith)
      have hstrict : 0 < π i₀ * f (p i₀ / π i₀) + wS * f yS := by
        simpa only [smul_eq_mul, hcomb_eq, hf.map_one] using
          hf.strictConvexOn.2 (div_nonneg (hp.nonneg i₀) (hπ.nonneg i₀)) hyS_mem
            hne_y (hπ.pos i₀) hwS_pos hw_sum
      have hle_tot : π i₀ * f (p i₀ / π i₀) + wS * f yS ≤ fDivergence f π p := by
        rw [fDivergence_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), mul_comm (π i₀)]
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hπ1 : π i₀ = 1 := by
        have h := hπ.sum_eq_one; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
        change π i₀ + ∑ x ∈ S, π x = 1 at h; rwa [hS, Finset.sum_empty, add_zero] at h
      have hp1 : p i₀ = 1 := by
        have h := hp.sum_eq_one; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
        change p i₀ + ∑ x ∈ S, p x = 1 at h; rwa [hS, Finset.sum_empty, add_zero] at h
      exact hi₀ (hp1.trans hπ1.symm)
  · subst heq; rw [fDivergence_def]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [div_self (hπ.pos i).ne', hf.map_one, zero_mul]

/-- Coordinate partial derivative of $p \mapsto \mathrm{D}_f(p \| \pi)$ along state $i$ at
$p_i > 0$, $\pi_i > 0$. -/
theorem hasDerivAt_fDivergence_coord [Fintype V] [DecidableEq V] {f : ℝ → ℝ}
    (hf : IsEntropyGenerator f) {π p : V → ℝ} {i : V} (hπi : 0 < π i) (hpi : 0 < p i) :
    HasDerivAt (fun u ↦ fDivergence f π (Function.update p i u))
      (gradFDivergence f π p i) (p i) := by
  have heq : (fun u ↦ fDivergence f π (Function.update p i u)) =
      fun u ↦ f (u / π i) * π i + ∑ j ∈ Finset.univ.erase i, f (p j / π j) * π j := by
    ext u; rw [fDivergence_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hd_inner : HasDerivAt (fun u ↦ u / π i) (1 / π i) (p i) :=
    (hasDerivAt_id (p i)).div_const (π i)
  have hd_f : HasDerivAt (fun u ↦ f (u / π i)) (deriv f (p i / π i) * (1 / π i)) (p i) :=
    (hf.differentiableAt (div_pos hpi hπi)).hasDerivAt.comp (p i) hd_inner
  have hd_mul : HasDerivAt (fun u ↦ f (u / π i) * π i) (gradFDivergence f π p i) (p i) := by
    convert hd_f.mul_const (π i) using 1
    rw [gradFDivergence_apply]; have hne : π i ≠ 0 := hπi.ne'; field_simp [hne]
  simpa using hd_mul.add_const (∑ j ∈ Finset.univ.erase i, f (p j / π j) * π j)

/-- Specialization of `fDivergence` to `chiSqGenerator`:
$\mathrm{D}_{f}(p \| \pi) = \frac{1}{2}\sum_i (p_i - \pi_i)^2 / \pi_i$. -/
theorem fDivergence_chiSqGenerator [Fintype V] {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    fDivergence chiSqGenerator π p = (1 / 2 : ℝ) * ∑ i, (p i - π i) ^ 2 / π i := by
  rw [fDivergence_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chiSqGenerator_apply]; have hne : π i ≠ 0 := (hπ i).ne'; field_simp [hne]

/-- Specialization of `fDivergence` to `klGenerator`:
$\mathrm{D}_{f}(p \| \pi) = \sum_i p_i \log(p_i / \pi_i)$. -/
theorem fDivergence_klGenerator [Fintype V] {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V → ℝ) :
    fDivergence klGenerator π p = ∑ i, p i * Real.log (p i / π i) := by
  rw [fDivergence_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [klGenerator_apply]; have hne : π i ≠ 0 := (hπ i).ne'; field_simp [hne]

end EntropyGeneratorsAndDivergence

/-! ### 2. Mobility functions and logarithmic mean -/

section MobilityAndLogMean
variable {V : Type*}

/-- Mobility (activation) function $\theta_f(x, y)$ associated with an entropy generator $f$:
$(x - y)/(f'(x) - f'(y))$ for $x \ne y$ and $1 / f''(x)$ on the diagonal $x = y$. -/
@[nolint defsWithUnderscore]
noncomputable def mobility (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then (deriv (deriv f) x)⁻¹ else (x - y) / (deriv f x - deriv f y)
/-- Definitional expansion of `mobility`. -/
lemma mobility_def (f : ℝ → ℝ) (x y : ℝ) :
    mobility f x y =
      if x = y then (deriv (deriv f) x)⁻¹ else (x - y) / (deriv f x - deriv f y) := by rfl
/-- Diagonal evaluation `mobility f x x = (deriv (deriv f) x)⁻¹`. -/
@[simp, grind =] lemma mobility_self (f : ℝ → ℝ) (x : ℝ) :
    mobility f x x = (deriv (deriv f) x)⁻¹ := by simp [mobility_def]
/-- Off-diagonal evaluation `mobility f x y = (x - y) / (deriv f x - deriv f y)`. -/
lemma mobility_of_ne (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) :
    mobility f x y = (x - y) / (deriv f x - deriv f y) := by simp [mobility_def, hxy]

/-- Symmetry `mobility f x y = mobility f y x`. -/
theorem mobility_symm (f : ℝ → ℝ) (x y : ℝ) : mobility f x y = mobility f y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [mobility_of_ne f hxy, mobility_of_ne f (Ne.symm hxy), ← neg_sub y x,
      ← neg_sub (deriv f y) (deriv f x), neg_div_neg_eq]

/-- Strict positivity `0 < mobility f x y` for any entropy generator $f$ and $x, y > 0$. -/
theorem mobility_pos {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < mobility f x y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [mobility_of_ne f hlt.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hf.strictMonoOn_deriv hx hy hlt))
  · rw [mobility_self]; exact inv_pos.mpr (hf.deriv_deriv_pos hx)
  · rw [mobility_of_ne f hgt.ne']
    exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hf.strictMonoOn_deriv hy hx hgt))

/-- Fundamental identity $\theta_f(x, y)\,(f'(y) - f'(x)) = y - x$ for all $x, y > 0$. -/
theorem mobility_mul_deriv_sub {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    mobility f x y * (deriv f y - deriv f x) = y - x := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hdf_ne : deriv f x - deriv f y ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hxy (hf.strictMonoOn_deriv.injOn hx hy heq)
    rw [mobility_of_ne f hxy, ← neg_sub (deriv f x) (deriv f y), mul_neg,
      div_mul_cancel₀ _ hdf_ne, neg_sub]

/-- For the chi-squared generator $f(x) = \frac{1}{2}(x - 1)^2$, the mobility is identically $1$. -/
@[simp, grind =] theorem mobility_chiSqGenerator (x y : ℝ) :
    mobility chiSqGenerator x y = 1 := by
  by_cases hxy : x = y
  · subst hxy; simp [mobility_self]
  · rw [mobility_of_ne _ hxy, deriv_chiSqGenerator]
    have hsub : x - 1 - (y - 1) = x - y := by ring
    rw [hsub, div_self (sub_ne_zero.mpr hxy)]

/-- Partial derivative $\partial_x \theta_{\mathrm{KL}}(x, y)$ of `Real.logMean` with respect to
its first variable: $\frac{\log(x/y) - 1 + (x/y)^{-1}}{\log^2(x/y)}$ for $x \ne y$, and $1/2$ on
the diagonal $x = y$. -/
@[nolint defsWithUnderscore]
noncomputable def logMeanPartialLeft (x y : ℝ) : ℝ :=
  if x = y then 1 / 2 else (Real.log (x / y) - 1 + (x / y)⁻¹) / (Real.log (x / y)) ^ 2
/-- Definitional expansion of `logMeanPartialLeft`. -/
lemma logMeanPartialLeft_def (x y : ℝ) :
    logMeanPartialLeft x y =
      if x = y then 1 / 2 else (Real.log (x / y) - 1 + (x / y)⁻¹) / (Real.log (x / y)) ^ 2 := by rfl
/-- Diagonal evaluation `logMeanPartialLeft x x = 1 / 2`. -/
@[simp, grind =] lemma logMeanPartialLeft_self (x : ℝ) : logMeanPartialLeft x x = 1 / 2 := by
  simp [logMeanPartialLeft_def]
/-- Off-diagonal evaluation of `logMeanPartialLeft`. -/
lemma logMeanPartialLeft_of_ne {x y : ℝ} (hxy : x ≠ y) :
    logMeanPartialLeft x y = (Real.log (x / y) - 1 + (x / y)⁻¹) / (Real.log (x / y)) ^ 2 := by
  simp [logMeanPartialLeft_def, hxy]

/-- For $x, y > 0$, the mobility of `klGenerator` equals the canonical logarithmic mean
`Real.logMean x y`. -/
theorem mobility_klGenerator {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mobility klGenerator x y = Real.logMean x y := by
  by_cases hxy : x = y
  · subst hxy; rw [mobility_self, deriv_deriv_klGenerator_of_pos hx, inv_inv, Real.logMean_self]
  · rw [mobility_of_ne _ hxy, deriv_klGenerator_of_ne hx.ne', deriv_klGenerator_of_ne hy.ne',
      Real.logMean_of_ne hxy]
    congr 1; ring

/-- Ratio form $x (1 - y / x) / \log(x / y)$ of `Real.logMean` for $x, y > 0$ with $x \ne y$. -/
theorem logMean_eq_mul_one_sub_div_div_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.logMean x y = x * (1 - y / x) / Real.log (x / y) := by
  rw [Real.logMean_of_ne hxy, Real.log_div hx.ne' hy.ne']
  have hxne : x ≠ 0 := hx.ne'; congr 1; field_simp [hxne]

/-- Explicit closed-form partial derivative of `Real.logMean` on $(0, \infty)^2$ matching
`logMeanPartialLeft`, covering both off-diagonal pairs $x \ne y$ and the diagonal limit $1 / 2$ at
$x = y$. -/
theorem hasDerivAt_logMean_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u ↦ Real.logMean u y) (logMeanPartialLeft x y) x := by
  have hd : HasDerivAt (fun u ↦ Real.logMean u y)
      (Real.expDivSubOne (Real.log (y / x)) - deriv Real.expDivSubOne (Real.log (y / x))) x :=
    Real.hasDerivAt_logMean_left hx hy
  suffices hval : Real.expDivSubOne (Real.log (y / x)) -
      deriv Real.expDivSubOne (Real.log (y / x)) = logMeanPartialLeft x y by rwa [hval] at hd
  by_cases hxy : x = y
  · subst hxy
    rw [div_self hx.ne', Real.log_one, Real.expDivSubOne_zero, Real.deriv_expDivSubOne_zero,
      logMeanPartialLeft_self]; norm_num
  · have hyx_pos : 0 < y / x := div_pos hy hx
    have hyx_ne : y / x ≠ 1 := fun h1 ↦ hxy ((div_eq_one_iff_eq hx.ne').mp h1).symm
    have hlog_ne : Real.log (y / x) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hyx_pos hyx_ne
    rw [Real.expDivSubOne_of_ne hlog_ne, Real.deriv_expDivSubOne_of_ne hlog_ne,
      Real.exp_log hyx_pos, logMeanPartialLeft_of_ne hxy]
    have hlog_inv : Real.log (y / x) = -Real.log (x / y) := by
      rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']; ring
    rw [hlog_inv, inv_div x y]
    have hlog_xy_ne : Real.log (x / y) ≠ 0 := fun h0 ↦ hlog_ne (by rw [hlog_inv, h0, neg_zero])
    field_simp [hlog_xy_ne]; ring

/-- Coordinate partial derivative of $\theta_{ij}(p) = \mathrm{logMean}(p_i / \pi_i, p_j / \pi_j)$
with respect to $p_i$ for $i \ne j$. -/
theorem hasDerivAt_logMean_coord [DecidableEq V] {π p : V → ℝ} {i j : V} (hij : i ≠ j)
    (hπi : 0 < π i) (hπj : 0 < π j) (hpi : 0 < p i) (hpj : 0 < p j) :
    HasDerivAt
      (fun u ↦ Real.logMean (Function.update p i u i / π i) (Function.update p i u j / π j))
      (logMeanPartialLeft (p i / π i) (p j / π j) / π i) (p i) := by
  have heq :
      (fun u ↦ Real.logMean (Function.update p i u i / π i) (Function.update p i u j / π j)) =
      fun u ↦ Real.logMean (u / π i) (p j / π j) := by
    ext u; rw [Function.update_self, Function.update_of_ne hij.symm]
  rw [heq]
  have hcomp : HasDerivAt ((fun x ↦ Real.logMean x (p j / π j)) ∘ fun u ↦ u / π i)
      (logMeanPartialLeft (p i / π i) (p j / π j) * (1 / π i)) (p i) :=
    HasDerivAt.comp (p i) (hasDerivAt_logMean_left (div_pos hpi hπi) (div_pos hpj hπj))
      ((hasDerivAt_id' (p i)).div_const (π i))
  have hval : logMeanPartialLeft (p i / π i) (p j / π j) * (1 / π i) =
      logMeanPartialLeft (p i / π i) (p j / π j) / π i := by ring
  rwa [hval] at hcomp

/-- State-dependent mobility matrix $\Theta_{ij}(p) = \theta_f(p_i / \pi_i, p_j / \pi_j)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateMobility (f : ℝ → ℝ) (π p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ mobility f (p i / π i) (p j / π j)
/-- Definitional expansion of `stateMobility`. -/
lemma stateMobility_def (f : ℝ → ℝ) (π p : V → ℝ) :
    stateMobility f π p = Matrix.of fun i j ↦ mobility f (p i / π i) (p j / π j) := by rfl
/-- Entrywise evaluation of `stateMobility`. -/
@[simp, grind =] lemma stateMobility_apply (f : ℝ → ℝ) (π p : V → ℝ) (i j : V) :
    stateMobility f π p i j = mobility f (p i / π i) (p j / π j) := by rfl
/-- `stateMobility f π p` is symmetric for any $f$, $\pi$, and $p$. -/
theorem isSymm_stateMobility (f : ℝ → ℝ) (π p : V → ℝ) : (stateMobility f π p).IsSymm := by
  ext i j; simp [stateMobility_apply, mobility_symm]
/-- Every entry of `stateMobility f π p` is strictly positive when $f$ is an entropy generator and
$\pi, p > 0$ coordinatewise. -/
theorem stateMobility_pos {f : ℝ → ℝ} (hf : IsEntropyGenerator f) {π p : V → ℝ}
    (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i) (i j : V) :
    0 < stateMobility f π p i j :=
  mobility_pos hf (div_pos (hp i) (hπ i)) (div_pos (hp j) (hπ j))

end MobilityAndLogMean

/-! ### 3. Onsager response matrix, Moore–Penrose pseudoinverse, and graphical Wasserstein metric -/

section OnsagerAndWasserstein
variable {V : Type*} [Fintype V]

/-- Onsager response matrix $\mathbb{K}(\omega, \Theta)$: the weighted graph Laplacian with
off-diagonal entries $-\omega_{ij} \Theta_{ij}$ and zero row sums. -/
@[nolint defsWithUnderscore]
noncomputable def onsagerMatrix (ω Θ : Matrix V V ℝ) : Matrix V V ℝ :=
  -rowZeroProj (Matrix.of fun i j ↦ ω i j * Θ i j)
/-- Definitional expansion of `onsagerMatrix`. -/
lemma onsagerMatrix_def (ω Θ : Matrix V V ℝ) :
    onsagerMatrix ω Θ = -rowZeroProj (Matrix.of fun i j ↦ ω i j * Θ i j) := by rfl
/-- Off-diagonal entry $-\omega_{ij} \Theta_{ij}$ ($i \ne j$) of `onsagerMatrix ω Θ`. -/
lemma onsagerMatrix_of_ne (ω Θ : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    onsagerMatrix ω Θ i j = -ω i j * Θ i j := by
  rw [onsagerMatrix_def, Matrix.neg_apply, rowZeroProj_of_ne _ hij]; simp [neg_mul]
/-- Diagonal entry $\sum_{j \ne i} \omega_{ij} \Theta_{ij}$ of `onsagerMatrix ω Θ`. -/
lemma onsagerMatrix_diag [DecidableEq V] (ω Θ : Matrix V V ℝ) (i : V) :
    onsagerMatrix ω Θ i i = ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j := by
  rw [onsagerMatrix_def, Matrix.neg_apply, rowZeroProj_diag]; simp
/-- Every row of `onsagerMatrix ω Θ` sums to $0$. -/
lemma onsagerMatrix_row_sum (ω Θ : Matrix V V ℝ) (i : V) : ∑ j, onsagerMatrix ω Θ i j = 0 := by
  simp [onsagerMatrix_def, Finset.sum_neg_distrib, rowZeroProj_row_sum]
/-- `onsagerMatrix ω Θ` is symmetric whenever both $\omega$ and $\Theta$ are symmetric. -/
theorem isSymm_onsagerMatrix {ω Θ : Matrix V V ℝ} (hω : ω.IsSymm) (hΘ : Θ.IsSymm) :
    (onsagerMatrix ω Θ).IsSymm := by
  classical
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · simp only [Matrix.transpose_apply]
    rw [onsagerMatrix_of_ne ω Θ (Ne.symm hij), onsagerMatrix_of_ne ω Θ hij, hω.apply i j,
      hΘ.apply i j]

/-- Graphical Dirichlet quadratic form identity: for symmetric $\omega, \Theta$,
$\psi \cdot (\mathbb{K}(\omega, \Theta)\,\psi) = \frac{1}{2}\sum_i \sum_{j \ne i} \omega_{ij}
\Theta_{ij} (\psi_i - \psi_j)^2$. -/
theorem dotProduct_mulVec_onsagerMatrix [DecidableEq V] {ω Θ : Matrix V V ℝ}
    (hω : ω.IsSymm) (hΘ : Θ.IsSymm) (ψ : V → ℝ) :
    ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ) =
      (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j * (ψ i - ψ j) ^ 2 := by
  set W : V → V → ℝ := fun i j ↦ if i = j then 0 else ω i j * Θ i j
  have hW_symm (i j : V) : W i j = W j i := by
    dsimp [W]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, hω.apply j i, hΘ.apply j i]
  have herase (i : V) :
      ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j * (ψ i - ψ j) ^ 2 =
        ∑ j, W i j * (ψ i - ψ j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [W, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]
  simp_rw [herase]
  have hmulVec (i : V) :
      (onsagerMatrix ω Θ *ᵥ ψ) i = ∑ j, W i j * (ψ i - ψ j) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      onsagerMatrix_diag]
    have h1 : (∑ j ∈ Finset.univ.erase i, ω i j * Θ i j) * ψ i +
        ∑ j ∈ Finset.univ.erase i, onsagerMatrix ω Θ i j * ψ j =
        ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j * (ψ i - ψ j) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [onsagerMatrix_of_ne ω Θ (Finset.ne_of_mem_erase hj).symm]; ring
    rw [h1, ← Finset.add_sum_erase (a := i) (f := fun j ↦ W i j * (ψ i - ψ j))
      (h := Finset.mem_univ i)]
    simp only [W, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]
  have hlhs : ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ) = ∑ i, ∑ j, W i j * ψ i * (ψ i - ψ j) := by
    simp only [dotProduct, hmulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs_swap : ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ) = ∑ i, ∑ j, W i j * ψ j * (ψ j - ψ i) := by
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW_symm j i]
  have h2 : 2 * (ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ)) = ∑ i, ∑ j, W i j * (ψ i - ψ j) ^ 2 := by
    calc 2 * (ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ))
        = ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ) + ψ ⬝ᵥ (onsagerMatrix ω Θ *ᵥ ψ) := two_mul _
      _ = (∑ i, ∑ j, W i j * ψ i * (ψ i - ψ j)) + ∑ i, ∑ j, W i j * ψ j * (ψ j - ψ i) := by
            rw [← hlhs, ← hlhs_swap]
      _ = ∑ i, ∑ j, W i j * (ψ i - ψ j) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Continuity flux formula: for any matrix $\omega$ and $\Theta$,
$(\psi \mathbin{{}_v*} \mathbb{K}(\omega, \Theta))_i =
\sum_{j \ne i} (\omega_{ij} \Theta_{ij} \psi_i - \omega_{ji} \Theta_{ji} \psi_j)$, which simplifies
to $\sum_{j \ne i} \omega_{ij} \Theta_{ij} (\psi_i - \psi_j)$ when $\omega$ and $\Theta$ are
symmetric. -/
theorem vecMul_onsagerMatrix_apply [DecidableEq V] {ω Θ : Matrix V V ℝ}
    (hω : ω.IsSymm) (hΘ : Θ.IsSymm) (ψ : V → ℝ) (i : V) :
    (ψ ᵥ* onsagerMatrix ω Θ) i = ∑ j ∈ Finset.univ.erase i, ω i j * Θ i j * (ψ i - ψ j) := by
  have hsymm := isSymm_onsagerMatrix hω hΘ
  have hmul : ψ ᵥ* onsagerMatrix ω Θ = onsagerMatrix ω Θ *ᵥ ψ := by
    rw [← Matrix.mulVec_transpose, hsymm.eq]
  rw [hmul, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    onsagerMatrix_diag]
  rw [mul_comm _ (ψ i), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [onsagerMatrix_of_ne ω Θ (Finset.ne_of_mem_erase hj).symm]; ring

/-- Positive semidefiniteness of the Onsager response matrix $\mathbb{K}(\omega, \Theta)$ for a
reversible Markov generator $Q$ with $\pi \ge 0$ and nonnegative symmetric mobility $\Theta$. -/
theorem posSemidef_onsagerMatrix {π : V → ℝ} {Q Θ : Matrix V V ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hQ : Q.IsMarkovGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘnn : ∀ i j, i ≠ j → 0 ≤ Θ i j) :
    (onsagerMatrix (edgeWeight π Q) Θ).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm))
    fun x ↦ ?_
  simp only [star_trivial, dotProduct_mulVec_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  exact mul_nonneg (mul_nonneg (mul_nonneg (hπ i) (hQ.offDiag hij)) (hΘnn i j hij)) (sq_nonneg _)

omit [Fintype V] in
private lemma eq_of_reflTransGen_pos {x : V → ℝ} {Q : Matrix V V ℝ}
    (hstep : ∀ {a b : V}, a ≠ b → 0 < Q a b → x a = x b) {i j : V}
    (ht : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) i j) : x i = x j := by
  induction ht with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hstep hbc.1 hbc.2)

private lemma quad_onsagerMatrix_eq_zero_imp_const {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) {x : V → ℝ}
    (hquad : x ⬝ᵥ (onsagerMatrix (edgeWeight π Q) Θ *ᵥ x) = 0) :
    x ∈ Submodule.span ℝ {(1 : V → ℝ)} := by
  classical
  rw [dotProduct_mulVec_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm x, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hquad
  have hterm : ∀ i, ∀ j ∈ Finset.univ.erase i,
      edgeWeight π Q i j * Θ i j * (x i - x j) ^ 2 = 0 := by
    have hnn : ∀ i, ∀ j ∈ Finset.univ.erase i,
        0 ≤ edgeWeight π Q i j * Θ i j * (x i - x j) ^ 2 := fun i j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact mul_nonneg (mul_nonneg (mul_nonneg (hπ i).le (hIrr.isMarkovGenerator.offDiag hij))
        (hΘpos i j hij).le) (sq_nonneg _)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg (hnn i)).mp hquad
    exact fun i j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg (hnn i)).mp (hrow i (Finset.mem_univ i)) j hj
  have hstep : ∀ {a b : V}, a ≠ b → 0 < Q a b → x a = x b := fun {a b} hab hQab ↦ by
    have h0 := hterm a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    have hwpos : 0 < edgeWeight π Q a b * Θ a b :=
      mul_pos (mul_pos (hπ a) hQab) (hΘpos a b hab)
    rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h0
    exact h0.resolve_left hwpos.ne'
  have hconst : ∀ i j : V, x i = x j := fun i j ↦
    eq_of_reflTransGen_pos hstep (hIrr.reachable i j)
  rw [Submodule.mem_span_singleton]
  cases isEmpty_or_nonempty V
  · exact ⟨0, funext fun i ↦ isEmptyElim i⟩
  · obtain ⟨i₀⟩ := ‹Nonempty V›; exact ⟨x i₀, funext fun i ↦ by simp [hconst i₀ i]⟩

/-- Column-vector kernel of the Onsager response matrix: under irreducibility, reversibility,
$\pi > 0$, and positive off-diagonal mobility $\Theta$, $\{x \mid \mathbb{K} x = 0\} =
\mathrm{span}(\mathbbm{1})$. -/
theorem setOf_mulVec_onsagerMatrix_eq_zero {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    {x : V → ℝ | onsagerMatrix (edgeWeight π Q) Θ *ᵥ x = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul : onsagerMatrix (edgeWeight π Q) Θ *ᵥ x = 0 := hx
    exact quad_onsagerMatrix_eq_zero_imp_const hπ hIrr hRev hΘsymm hΘpos
      (by rw [hmul, dotProduct_zero])
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change onsagerMatrix (edgeWeight π Q) Θ *ᵥ (c • (1 : V → ℝ)) = 0
    rw [Matrix.mulVec_smul]
    have h10 : onsagerMatrix (edgeWeight π Q) Θ *ᵥ (1 : V → ℝ) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct] using onsagerMatrix_row_sum (edgeWeight π Q) Θ i
    rw [h10, smul_zero]

/-- Row-vector kernel of the Onsager response matrix: $\{x \mid x \mathbin{{}_v*} \mathbb{K} = 0\}
= \mathrm{span}(\mathbbm{1})$. -/
theorem setOf_vecMul_onsagerMatrix_eq_zero {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    {x : V → ℝ | x ᵥ* onsagerMatrix (edgeWeight π Q) Θ = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  have hsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hvec (x : V → ℝ) :
      x ᵥ* onsagerMatrix (edgeWeight π Q) Θ = onsagerMatrix (edgeWeight π Q) Θ *ᵥ x := by
    rw [← Matrix.mulVec_transpose, hsymm.eq]
  simp_rw [hvec]; exact setOf_mulVec_onsagerMatrix_eq_zero hπ hIrr hRev hΘsymm hΘpos

/-- Strict positive definiteness of $\mathbb{K}(\omega, \Theta)$ on the simplex tangent space
`simplexTangent V` ($\mathbbm{1}^\perp$). -/
theorem dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    {v : V → ℝ} (hv : v ∈ simplexTangent V) (hv0 : v ≠ 0) :
    0 < v ⬝ᵥ (onsagerMatrix (edgeWeight π Q) Θ *ᵥ v) := by
  have hV : Nonempty V := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hv0; exact ⟨i⟩
  have hpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  have hnn : 0 ≤ v ⬝ᵥ (onsagerMatrix (edgeWeight π Q) Θ *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun heq ↦ hv0 ?_
  have hmem : v ∈ Submodule.span ℝ {(1 : V → ℝ)} ⊓ simplexTangent V :=
    ⟨quad_onsagerMatrix_eq_zero_imp_const hπ hIrr hRev hΘsymm hΘpos heq.symm, hv⟩
  rw [disjoint_span_one_simplexTangent (V := V)] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- Positive semidefiniteness of $\mathbb{K}(p) = \mathrm{onsagerMatrix}\,\omega\,\Theta_f(p)$ for
an entropy generator $f$, reversible Markov generator $Q$, and strictly positive distributions $\pi$
and $p$. -/
theorem posSemidef_onsagerMatrix_stateMobility {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hp : IsPosProbDist p) :
    (onsagerMatrix (edgeWeight π Q) (stateMobility f π p)).PosSemidef :=
  posSemidef_onsagerMatrix hπ.nonneg hQ hRev (isSymm_stateMobility f π p)
    fun i j _ ↦ (stateMobility_pos hf hπ.pos hp.pos i j).le

/-- Column-vector kernel of $\mathbb{K}(p) = \mathrm{onsagerMatrix}\,\omega\,\Theta_f(p)$ equals
$\mathrm{span}(\mathbbm{1})$. -/
theorem setOf_mulVec_onsagerMatrix_stateMobility_eq_zero {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hp : IsPosProbDist p) :
    {x : V → ℝ | onsagerMatrix (edgeWeight π Q) (stateMobility f π p) *ᵥ x = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) :=
  setOf_mulVec_onsagerMatrix_eq_zero hπ.pos hIrr hRev (isSymm_stateMobility f π p)
    fun i j _ ↦ stateMobility_pos hf hπ.pos hp.pos i j

/-- Row-vector kernel of $\mathbb{K}(p) = \mathrm{onsagerMatrix}\,\omega\,\Theta_f(p)$ equals
$\mathrm{span}(\mathbbm{1})$. -/
theorem setOf_vecMul_onsagerMatrix_stateMobility_eq_zero {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hp : IsPosProbDist p) :
    {x : V → ℝ | x ᵥ* onsagerMatrix (edgeWeight π Q) (stateMobility f π p) = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) :=
  setOf_vecMul_onsagerMatrix_eq_zero hπ.pos hIrr hRev (isSymm_stateMobility f π p)
    fun i j _ ↦ stateMobility_pos hf hπ.pos hp.pos i j

/-- Strict positive definiteness of $\mathbb{K}(p) = \mathrm{onsagerMatrix}\,\omega\,\Theta_f(p)$ on
`simplexTangent V`. -/
theorem dotProduct_mulVec_onsagerMatrix_stateMobility_pos_of_mem_simplexTangent {f : ℝ → ℝ}
    (hf : IsEntropyGenerator f) {π p : V → ℝ} {Q : Matrix V V ℝ} (hπ : IsPosProbDist π)
    (hIrr : Q.IsIrreducibleGenerator) (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hp : IsPosProbDist p)
    {v : V → ℝ} (hv : v ∈ simplexTangent V) (hv0 : v ≠ 0) :
    0 < v ⬝ᵥ (onsagerMatrix (edgeWeight π Q) (stateMobility f π p) *ᵥ v) :=
  dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent hπ.pos hIrr hRev
    (isSymm_stateMobility f π p) (fun i j _ ↦ stateMobility_pos hf hπ.pos hp.pos i j) hv hv0

section PseudoInverseGeometry
variable [DecidableEq V]

/-- Symmetry of the Moore–Penrose pseudoinverse `C.covariancePseudoInverse` of any matrix $C$. -/
lemma isSymm_covariancePseudoInverse (C : Matrix V V ℝ) :
    C.covariancePseudoInverse.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_covariancePseudoInverse C).isHermitian

/-- Kernel equivalence for the Moore–Penrose pseudoinverse of any positive-semidefinite matrix:
$C^\dagger x = 0 \iff C x = 0$. -/
lemma mulVec_covariancePseudoInverse_eq_zero_iff {C : Matrix V V ℝ} (hC : C.PosSemidef)
    (x : V → ℝ) :
    C.covariancePseudoInverse *ᵥ x = 0 ↔ C *ᵥ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc C *ᵥ x = (C * (C.covariancePseudoInverse * C)) *ᵥ x := by
          rw [← Matrix.mul_assoc, Matrix.mul_covariancePseudoInverse_mul hC]
      _ = C *ᵥ (C *ᵥ (C.covariancePseudoInverse *ᵥ x)) := by
          rw [← (Matrix.commute_covariancePseudoInverse C).eq, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · calc C.covariancePseudoInverse *ᵥ x =
          (C.covariancePseudoInverse * (C * C.covariancePseudoInverse)) *ᵥ x := by
          rw [← Matrix.mul_assoc, Matrix.covariancePseudoInverse_mul_self_mul]
      _ = C.covariancePseudoInverse *ᵥ (C.covariancePseudoInverse *ᵥ (C *ᵥ x)) := by
          rw [(Matrix.commute_covariancePseudoInverse C).eq, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Column-vector kernel of $\mathbb{K}^\dagger$:
$\{x \mid \mathbb{K}^\dagger x = 0\} = \mathrm{span}(\mathbbm{1})$. -/
theorem setOf_mulVec_covariancePseudoInverse_onsagerMatrix {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    {x : V → ℝ | (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ x = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  have hpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  ext x
  change (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ x = 0 ↔ _
  rw [mulVec_covariancePseudoInverse_eq_zero_iff hpsd]
  exact Set.ext_iff.mp (setOf_mulVec_onsagerMatrix_eq_zero hπ hIrr hRev hΘsymm hΘpos) x

/-- Row-vector kernel of $\mathbb{K}^\dagger$:
$\{x \mid x \mathbin{{}_v*} \mathbb{K}^\dagger = 0\} = \mathrm{span}(\mathbbm{1})$. -/
theorem setOf_vecMul_covariancePseudoInverse_onsagerMatrix {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    {x : V → ℝ | x ᵥ* (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse = 0} =
      (Submodule.span ℝ {(1 : V → ℝ)} : Set (V → ℝ)) := by
  have hsymm := isSymm_covariancePseudoInverse (onsagerMatrix (edgeWeight π Q) Θ)
  have hvec (x : V → ℝ) :
      x ᵥ* (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse =
        (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ x := by
    rw [← Matrix.mulVec_transpose, hsymm.eq]
  simp_rw [hvec]
  exact setOf_mulVec_covariancePseudoInverse_onsagerMatrix hπ hIrr hRev hΘsymm hΘpos

omit [DecidableEq V] in
private lemma range_onsagerMatrix_eq_simplexTangent [Nonempty V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    LinearMap.range (onsagerMatrix (edgeWeight π Q) Θ).mulVecLin = simplexTangent V := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hle : LinearMap.range K.mulVecLin ≤ simplexTangent V := by
    rintro _ ⟨u, rfl⟩
    rw [mem_simplexTangent_iff, Matrix.mulVecLin_apply]
    have hmul : K *ᵥ u = u ᵥ* K := by rw [← Matrix.mulVec_transpose, hKsymm.eq]
    rw [hmul]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, onsagerMatrix_row_sum, mul_zero]
  have hker : LinearMap.ker K.mulVecLin = Submodule.span ℝ {(1 : V → ℝ)} := by
    ext x
    change K *ᵥ x = 0 ↔ x ∈ Submodule.span ℝ {(1 : V → ℝ)}
    exact Set.ext_iff.mp (setOf_mulVec_onsagerMatrix_eq_zero hπ hIrr hRev hΘsymm hΘpos) x
  have hone : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›; exact fun h ↦ one_ne_zero (congrFun h i₀)
  have hrk := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [hker, finrank_span_singleton hone, Module.finrank_pi] at hrk
  have hfinrank : Module.finrank ℝ (LinearMap.range K.mulVecLin) =
      Module.finrank ℝ (simplexTangent V) := by
    rw [finrank_simplexTangent]; omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfinrank

/-- Orthogonal-projector identity $\mathbb{K} \mathbb{K}^\dagger = \Pi$ onto `simplexTangent V` on
any nonempty finite state space. -/
theorem onsagerMatrix_mul_covariancePseudoInverse [Nonempty V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    onsagerMatrix (edgeWeight π Q) Θ *
      (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse = tangentProjMatrix := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  have hrange := range_onsagerMatrix_eq_simplexTangent hπ hIrr hRev hΘsymm hΘpos
  have hP_vec : ∀ v : V → ℝ, (K * K.covariancePseudoInverse) *ᵥ v = tangentProjMatrix *ᵥ v := by
    intro v
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp
      (by rw [(isCompl_span_one_simplexTangent (V := V)).sup_eq_top]; trivial :
        v ∈ Submodule.span ℝ {(1 : V → ℝ)} ⊔ simplexTangent V)
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    have hKdag_u₁ : K.covariancePseudoInverse *ᵥ u₁ = 0 := by
      have hset := setOf_mulVec_covariancePseudoInverse_onsagerMatrix hπ hIrr hRev hΘsymm hΘpos
      exact (Set.ext_iff.mp hset u₁).mpr hu₁
    have h1_lhs : (K * K.covariancePseudoInverse) *ᵥ u₁ = 0 := by
      rw [← Matrix.mulVec_mulVec, hKdag_u₁, Matrix.mulVec_zero]
    have h1_rhs : tangentProjMatrix *ᵥ u₁ = 0 := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      rw [Matrix.mulVec_smul, ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq,
        vecMul_tangentProjMatrix]
      have htp1 : tangentProj (1 : V → ℝ) = 0 := by
        ext i; simp [tangentProj_apply]
      rw [htp1, smul_zero]
    obtain ⟨w, hw⟩ := hrange.symm ▸ hu₂
    have h2_lhs : (K * K.covariancePseudoInverse) *ᵥ u₂ = u₂ := by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_covariancePseudoInverse_mul hpsd]
    have h2_rhs : tangentProjMatrix *ᵥ u₂ = u₂ := by
      rw [← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
      exact tangentProj_eq_self_iff.mpr hu₂
    rw [h1_lhs, h1_rhs, h2_lhs, h2_rhs]
  exact Matrix.toLin'.injective (LinearMap.ext hP_vec)

/-- Orthogonal-projector identity $\mathbb{K}^\dagger \mathbb{K} = \Pi$ onto `simplexTangent V` on
any nonempty finite state space. -/
theorem covariancePseudoInverse_mul_onsagerMatrix [Nonempty V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) :
    (onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *
      onsagerMatrix (edgeWeight π Q) Θ = tangentProjMatrix := by
  rw [← (Matrix.commute_covariancePseudoInverse _).eq]
  exact onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm hΘpos

/-- Strict positive definiteness of the graphical Riemannian metric tensor $\mathbb{K}^\dagger$ on
`simplexTangent V`. -/
theorem dotProduct_mulVec_covariancePseudoInverse_onsagerMatrix_pos {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j)
    {v : V → ℝ} (hv : v ∈ simplexTangent V) (hv0 : v ≠ 0) :
    0 < v ⬝ᵥ ((onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ v) := by
  have hV : Nonempty V := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hv0; exact ⟨i⟩
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hKdagsymm := isSymm_covariancePseudoInverse K
  have hproj : K *ᵥ (K.covariancePseudoInverse *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,
      onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm hΘpos,
      ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
    exact tangentProj_eq_self_iff.mpr hv
  set u : V → ℝ := K.covariancePseudoInverse *ᵥ v
  have hu_mem : u ∈ simplexTangent V := by
    rw [mem_simplexTangent_iff]
    have hKdag_row : ∀ i, ∑ j, K.covariancePseudoInverse i j = 0 := fun i ↦ by
      have h10 : K.covariancePseudoInverse *ᵥ (1 : V → ℝ) = 0 := by
        have hset := setOf_mulVec_covariancePseudoInverse_onsagerMatrix hπ hIrr hRev hΘsymm hΘpos
        exact (Set.ext_iff.mp hset 1).mpr (Submodule.mem_span_singleton_self _)
      simpa [Matrix.mulVec, dotProduct] using congrFun h10 i
    have hmul : K.covariancePseudoInverse *ᵥ v = v ᵥ* K.covariancePseudoInverse := by
      rw [← Matrix.mulVec_transpose, hKdagsymm.eq]
    change ∑ i, (K.covariancePseudoInverse *ᵥ v) i = 0
    rw [hmul]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, hKdag_row j, mul_zero]
  have hu0 : u ≠ 0 := fun h0 ↦ hv0 (by rw [← hproj, h0, Matrix.mulVec_zero])
  have hdot : v ⬝ᵥ u = u ⬝ᵥ (K *ᵥ u) := by
    rw [← hproj, dotProduct_comm]
  rw [hdot]
  exact dotProduct_mulVec_onsagerMatrix_pos_of_mem_simplexTangent hπ hIrr hRev hΘsymm hΘpos
    hu_mem hu0

/-- Dual-to-primal graphical Wasserstein metric identity: under the continuity equation
$\dot{p} = \psi \mathbin{{}_v*} \mathbb{K}$, the tangent metric
$(\psi \mathbb{K}) \mathbb{K}^\dagger (\psi \mathbb{K})^\top$ equals the cotangent Dirichlet form
$\psi \mathbb{K} \psi^\top$. -/
theorem dotProduct_vecMul_onsagerMatrix_covariancePseudoInverse {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘnn : ∀ i j, i ≠ j → 0 ≤ Θ i j) (ψ : V → ℝ) :
    (ψ ᵥ* onsagerMatrix (edgeWeight π Q) Θ) ⬝ᵥ
      ((onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ
        (ψ ᵥ* onsagerMatrix (edgeWeight π Q) Θ)) =
      ψ ⬝ᵥ (onsagerMatrix (edgeWeight π Q) Θ *ᵥ ψ) := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hpsd := posSemidef_onsagerMatrix hπ hQ hRev hΘsymm hΘnn
  have hvec : ψ ᵥ* K = K *ᵥ ψ := by rw [← Matrix.mulVec_transpose, hKsymm.eq]
  rw [hvec, Matrix.mulVec_mulVec]
  calc (K *ᵥ ψ) ⬝ᵥ ((K.covariancePseudoInverse * K) *ᵥ ψ)
      = ((K.covariancePseudoInverse * K) *ᵥ ψ) ⬝ᵥ (K *ᵥ ψ) := dotProduct_comm _ _
    _ = (ψ ᵥ* (K.covariancePseudoInverse * K)ᵀ) ⬝ᵥ (K *ᵥ ψ) := by rw [← Matrix.vecMul_transpose]
    _ = ((ψ ᵥ* (K.covariancePseudoInverse * K)ᵀ) ᵥ* K) ⬝ᵥ ψ := Matrix.dotProduct_mulVec _ _ _
    _ = (ψ ᵥ* (K * K.covariancePseudoInverse * K)) ⬝ᵥ ψ := by
          rw [Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_covariancePseudoInverse_mul K),
            ← (Matrix.commute_covariancePseudoInverse K).eq, Matrix.vecMul_vecMul]
    _ = (ψ ᵥ* K) ⬝ᵥ ψ := by rw [Matrix.mul_covariancePseudoInverse_mul hpsd]
    _ = ψ ⬝ᵥ (K *ᵥ ψ) := by rw [hvec, dotProduct_comm]

end PseudoInverseGeometry

section BenamouBrenier

/-- Admissible state-momentum curves $(p, \psi)$ on $[0, 1]$ for the graphical Benamou–Brenier
problem connecting $p_0$ and $p_1$ under edge weights $\omega$ and state-dependent mobility
$\Theta(p)$: continuous curves on $[0, 1]$ with $p(t) \in \mathbb{P}_+(V)$ satisfying the graphical
continuity equation $\dot{p}(t) = \psi(t) \mathbin{{}_v*} \mathbb{K}(\omega, \Theta(p(t)))$ and
endpoint conditions $p(0) = p_0$, $p(1) = p_1$. -/
@[nolint defsWithUnderscore]
def IsAdmissibleBBPath (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p₀ p₁ : V → ℝ) (p ψ : ℝ → V → ℝ) : Prop :=
  ContinuousOn p (Set.Icc 0 1) ∧ ContinuousOn ψ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPosProbDist (p t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t) ∧
    p 0 = p₀ ∧ p 1 = p₁
/-- Definitional expansion of `IsAdmissibleBBPath`. -/
lemma isAdmissibleBBPath_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p₀ p₁ : V → ℝ) (p ψ : ℝ → V → ℝ) :
    IsAdmissibleBBPath ω Θ p₀ p₁ p ψ =
      (ContinuousOn p (Set.Icc 0 1) ∧ ContinuousOn ψ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPosProbDist (p t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t) ∧
        p 0 = p₀ ∧ p 1 = p₁) := by rfl
/-- Characterization of `IsAdmissibleBBPath`. -/
@[simp, grind =] lemma isAdmissibleBBPath_iff {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    {p₀ p₁ : V → ℝ} {p ψ : ℝ → V → ℝ} :
    IsAdmissibleBBPath ω Θ p₀ p₁ p ψ ↔
      ContinuousOn p (Set.Icc 0 1) ∧ ContinuousOn ψ (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, IsPosProbDist (p t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* onsagerMatrix ω (Θ (p t))) i) t) ∧
        p 0 = p₀ ∧ p 1 = p₁ := by rfl

/-- Graphical Benamou–Brenier squared Wasserstein distance $W_2^2(p_0, p_1)$, defined as the infimum
of the action $\int_0^1 \psi(t) \cdot (\mathbb{K}(\omega, \Theta(p(t))) \psi(t))\,\mathrm{d}t$ over
all admissible state-momentum paths connecting $p_0$ to $p_1$. -/
@[nolint defsWithUnderscore]
noncomputable def graphWassersteinSq (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ)
    (p₀ p₁ : V → ℝ) : ℝ :=
  sInf {E : ℝ | ∃ p ψ, IsAdmissibleBBPath ω Θ p₀ p₁ p ψ ∧
    E = ∫ t in (0 : ℝ)..1, ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t)}
/-- Definitional expansion of `graphWassersteinSq`. -/
lemma graphWassersteinSq_def (ω : Matrix V V ℝ) (Θ : (V → ℝ) → Matrix V V ℝ) (p₀ p₁ : V → ℝ) :
    graphWassersteinSq ω Θ p₀ p₁ =
      sInf {E : ℝ | ∃ p ψ, IsAdmissibleBBPath ω Θ p₀ p₁ p ψ ∧
        E = ∫ t in (0 : ℝ)..1, ψ t ⬝ᵥ (onsagerMatrix ω (Θ (p t)) *ᵥ ψ t)} := by rfl

/-- Nonnegativity $0 \le W_2^2(p_0, p_1)$ of the graphical Wasserstein squared distance when all
realized Onsager matrices along positive distributions are positive semidefinite. -/
theorem graphWassersteinSq_nonneg {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    (hpsd : ∀ p, IsPosProbDist p → (onsagerMatrix ω (Θ p)).PosSemidef) (p₀ p₁ : V → ℝ) :
    0 ≤ graphWassersteinSq ω Θ p₀ p₁ := by
  rw [graphWassersteinSq_def]; refine Real.sInf_nonneg ?_
  rintro E ⟨p, ψ, hpath, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    (hpsd (p t) (hpath.2.2.1 t ht)).dotProduct_mulVec_nonneg (ψ t)

/-- Zero-distance identity $W_2^2(p_0, p_0) = 0$ at any strictly positive probability distribution
$p_0$. -/
theorem graphWassersteinSq_self {ω : Matrix V V ℝ} {Θ : (V → ℝ) → Matrix V V ℝ}
    (hpsd : ∀ p, IsPosProbDist p → (onsagerMatrix ω (Θ p)).PosSemidef)
    {p₀ : V → ℝ} (hp₀ : IsPosProbDist p₀) :
    graphWassersteinSq ω Θ p₀ p₀ = 0 := by
  refine le_antisymm ?_ (graphWassersteinSq_nonneg hpsd p₀ p₀)
  rw [graphWassersteinSq_def]
  refine csInf_le ⟨0, by
    rintro E ⟨p, ψ, hpath, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      (hpsd (p t) (hpath.2.2.1 t ht)).dotProduct_mulVec_nonneg (ψ t)⟩
    ⟨fun _ ↦ p₀, fun _ ↦ 0, ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ hp₀,
      fun t _ i ↦ by simpa using hasDerivAt_const t (p₀ i), rfl, rfl⟩, by simp⟩

private lemma continuousOn_vecMul_coord {ψ : ℝ → V → ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 1))
    (K : Matrix V V ℝ) (i : V) :
    ContinuousOn (fun t ↦ (ψ t ᵥ* K) i) (Set.Icc 0 1) := by
  simp only [Matrix.vecMul, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp_continuousOn hψ).mul continuousOn_const

/-- Exact straight-line geodesic evaluation of `graphWassersteinSq` for constant positive symmetric
mobility $\Theta_0$: $W_2^2(p_0, p_1) = (p_1 - p_0) \cdot (\mathbb{K}^\dagger (p_1 - p_0))$. -/
theorem graphWassersteinSq_const_mobility [DecidableEq V] {π : V → ℝ} {Q Θ₀ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ₀.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ₀ i j)
    {p₀ p₁ : V → ℝ} (hp₀ : IsPosProbDist p₀) (hp₁ : IsPosProbDist p₁) :
    graphWassersteinSq (edgeWeight π Q) (fun _ ↦ Θ₀) p₀ p₁ =
      (p₁ - p₀) ⬝ᵥ ((onsagerMatrix (edgeWeight π Q) Θ₀).covariancePseudoInverse *ᵥ (p₁ - p₀)) := by
  have hV : Nonempty V := hp₀.nonempty
  set K := onsagerMatrix (edgeWeight π Q) Θ₀
  have hKsymm := isSymm_onsagerMatrix (isSymm_edgeWeight hRev) hΘsymm
  have hpsd := posSemidef_onsagerMatrix (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
    (fun i j hij ↦ (hΘpos i j hij).le)
  have hdiff_tan : p₁ - p₀ ∈ simplexTangent V :=
    sub_mem_simplexTangent hp₁.isProbDist hp₀.isProbDist
  set ψ₀ : V → ℝ := K.covariancePseudoInverse *ᵥ (p₁ - p₀)
  have hKψ₀ : ψ₀ ᵥ* K = p₁ - p₀ := by
    have hvec : ψ₀ ᵥ* K = K *ᵥ ψ₀ := by rw [← Matrix.mulVec_transpose, hKsymm.eq]
    rw [hvec, Matrix.mulVec_mulVec,
      onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm hΘpos,
      ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix]
    exact tangentProj_eq_self_iff.mpr hdiff_tan
  have hψ₀_quad : ψ₀ ⬝ᵥ (K *ᵥ ψ₀) = (p₁ - p₀) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (p₁ - p₀)) := by
    have h1 := dotProduct_vecMul_onsagerMatrix_covariancePseudoInverse
      (fun i ↦ (hπ i).le) hIrr.isMarkovGenerator hRev hΘsymm
      (fun i j hij ↦ (hΘpos i j hij).le) ψ₀
    rwa [hKψ₀, eq_comm] at h1
  set S : Set ℝ := {E : ℝ | ∃ p ψ, IsAdmissibleBBPath (edgeWeight π Q) (fun _ ↦ Θ₀) p₀ p₁ p ψ ∧
      E = ∫ t in (0 : ℝ)..1, ψ t ⬝ᵥ (K *ᵥ ψ t)}
  have hmem_geo : (p₁ - p₀) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (p₁ - p₀)) ∈ S := by
    set p_geo : ℝ → V → ℝ := fun t i ↦ (1 - t) * p₀ i + t * p₁ i
    refine ⟨p_geo, fun _ ↦ ψ₀, ⟨(continuous_pi fun i ↦ by dsimp [p_geo]; fun_prop).continuousOn,
      continuousOn_const, fun t ht ↦ ?_, fun t _ i ↦ ?_, by ext i; simp [p_geo],
      by ext i; simp [p_geo]⟩, by simp [hψ₀_quad]⟩
    · refine isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ ?_) ?_
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [p_geo, hp₀.pos i]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp₀.nonneg i))
            (mul_pos ht0 (hp₁.pos i))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₀.sum_eq_one,
          hp₁.sum_eq_one]; ring
    · have hd_tot := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (p₀ i)).add
        ((hasDerivAt_id' t).mul_const (p₁ i))
      have hd_val : (0 - 1) * p₀ i + 1 * p₁ i = (ψ₀ ᵥ* K) i := by rw [hKψ₀, Pi.sub_apply]; ring
      rwa [hd_val] at hd_tot
  have hlb : ∀ E ∈ S, (p₁ - p₀) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (p₁ - p₀)) ≤ E := by
    rintro E ⟨p, ψ, hpath, rfl⟩
    have hcont_ψ := hpath.2.1
    have hexpand : ∀ t : ℝ, (ψ t - ψ₀) ⬝ᵥ (K *ᵥ (ψ t - ψ₀)) =
        ψ t ⬝ᵥ (K *ᵥ ψ t) - 2 * ((ψ t ᵥ* K) ⬝ᵥ ψ₀) + ψ₀ ⬝ᵥ (K *ᵥ ψ₀) := fun t ↦ by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hvec : ψ t ᵥ* K = K *ᵥ ψ t := by rw [← Matrix.mulVec_transpose, hKsymm.eq]
      have hsym1 : ψ₀ ⬝ᵥ (K *ᵥ ψ t) = (ψ t ᵥ* K) ⬝ᵥ ψ₀ := by rw [hvec, dotProduct_comm]
      have hsym2 : ψ t ⬝ᵥ (K *ᵥ ψ₀) = (ψ t ᵥ* K) ⬝ᵥ ψ₀ := Matrix.dotProduct_mulVec _ _ _
      rw [hsym1, hsym2]; ring
    have hint_quad : IntervalIntegrable (fun t ↦ ψ t ⬝ᵥ (K *ᵥ ψ t)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      simp only [dotProduct, Matrix.mulVec]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hcont_ψ).mul
          (continuousOn_finsetSum Finset.univ fun j _ ↦
            continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont_ψ))
    have hint_cross : IntervalIntegrable (fun t ↦ (ψ t ᵥ* K) ⬝ᵥ ψ₀) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_vecMul_coord hcont_ψ K i).mul continuousOn_const
    have hftc_coord : ∀ i : V, ∫ t in (0 : ℝ)..1, (ψ t ᵥ* K) i = p₁ i - p₀ i := fun i ↦ by
      have hint_i : IntervalIntegrable (fun t ↦ (ψ t ᵥ* K) i) MeasureTheory.volume 0 1 :=
        ContinuousOn.intervalIntegrable
          (by rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_vecMul_coord hcont_ψ K i)
      have hderiv_i : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ p τ i) ((ψ t ᵥ* K) i) t := by
        rw [Set.uIcc_of_le zero_le_one]; exact fun t ht ↦ hpath.2.2.2.1 t ht i
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_i hint_i,
        hpath.2.2.2.2.1, hpath.2.2.2.2.2]
    have hint_cross_val : ∫ t in (0 : ℝ)..1, (ψ t ᵥ* K) ⬝ᵥ ψ₀ = (p₁ - p₀) ⬝ᵥ ψ₀ := by
      simp only [dotProduct]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ ContinuousOn.intervalIntegrable
        (by rw [Set.uIcc_of_le zero_le_one]
            exact (continuousOn_vecMul_coord hcont_ψ K i).mul continuousOn_const)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [intervalIntegral.integral_mul_const, hftc_coord i, Pi.sub_apply]
    have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..1, (ψ t - ψ₀) ⬝ᵥ (K *ᵥ (ψ t - ψ₀)) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
        hpsd.dotProduct_mulVec_nonneg (ψ t - ψ₀)
    have hint_eval : ∫ t in (0 : ℝ)..1, (ψ t - ψ₀) ⬝ᵥ (K *ᵥ (ψ t - ψ₀)) =
        (∫ t in (0 : ℝ)..1, ψ t ⬝ᵥ (K *ᵥ ψ t)) - 2 * ((p₁ - p₀) ⬝ᵥ ψ₀) + ψ₀ ⬝ᵥ (K *ᵥ ψ₀) := by
      have heq_fn : (fun t ↦ (ψ t - ψ₀) ⬝ᵥ (K *ᵥ (ψ t - ψ₀))) =
          fun t ↦ (ψ t ⬝ᵥ (K *ᵥ ψ t) - 2 * ((ψ t ᵥ* K) ⬝ᵥ ψ₀)) + ψ₀ ⬝ᵥ (K *ᵥ ψ₀) := funext hexpand
      rw [heq_fn, intervalIntegral.integral_add (hint_quad.sub (hint_cross.const_mul 2))
        intervalIntegrable_const,
        intervalIntegral.integral_sub hint_quad (hint_cross.const_mul 2),
        intervalIntegral.integral_const_mul, hint_cross_val, intervalIntegral.integral_const]; simp
    rw [hint_eval, hψ₀_quad] at hnn_int; dsimp [ψ₀] at hnn_int; linarith
  rw [graphWassersteinSq_def]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem_geo) (le_csInf ⟨_, hmem_geo⟩ hlb)

end BenamouBrenier

section WassersteinGradientFlow

/-- Wasserstein Riemannian gradient $\mathrm{grad}\,U(p) = \nabla_p U(p) \mathbin{{}_v*} \mathbb{K}$
obtained by preconditioning the Euclidean gradient `gradU` with the Onsager matrix `K`. -/
@[nolint defsWithUnderscore]
noncomputable def wassersteinGrad (K : Matrix V V ℝ) (gradU : V → ℝ) : V → ℝ := gradU ᵥ* K
/-- Definitional expansion of `wassersteinGrad`. -/
lemma wassersteinGrad_def (K : Matrix V V ℝ) (gradU : V → ℝ) :
    wassersteinGrad K gradU = gradU ᵥ* K := by rfl
/-- Coordinate evaluation of `wassersteinGrad`. -/
@[simp, grind =] lemma wassersteinGrad_apply (K : Matrix V V ℝ) (gradU : V → ℝ) (i : V) :
    wassersteinGrad K gradU i = (gradU ᵥ* K) i := by rfl

/-- For any Onsager matrix $\mathbb{K}(\omega, \Theta)$, `wassersteinGrad` lies in the tangent
subspace `simplexTangent V`. -/
theorem wassersteinGrad_mem_simplexTangent (ω Θ : Matrix V V ℝ) (gradU : V → ℝ) :
    wassersteinGrad (onsagerMatrix ω Θ) gradU ∈ simplexTangent V := by
  rw [mem_simplexTangent_iff, wassersteinGrad_def]
  simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, onsagerMatrix_row_sum, mul_zero]

/-- Unique Riemannian gradient characterization on $(\mathbb{P}(V), g_W)$: a vector $g$ lies in
`simplexTangent V` and satisfies $g \cdot (\mathbb{K}^\dagger v) = \nabla U \cdot v$ for all
$v \in \mathrm{simplexTangent}\,V$ if and only if $g = \nabla U \mathbin{{}_v*} \mathbb{K}$. -/
theorem eq_wassersteinGrad_iff [DecidableEq V] [Nonempty V] {π : V → ℝ} {Q Θ : Matrix V V ℝ}
    (hπ : ∀ i, 0 < π i) (hIrr : Q.IsIrreducibleGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π)
    (hΘsymm : Θ.IsSymm) (hΘpos : ∀ i j, i ≠ j → 0 < Θ i j) (gradU g : V → ℝ) :
    (g ∈ simplexTangent V ∧
      ∀ v ∈ simplexTangent V,
        g ⬝ᵥ ((onsagerMatrix (edgeWeight π Q) Θ).covariancePseudoInverse *ᵥ v) = gradU ⬝ᵥ v) ↔
      g = wassersteinGrad (onsagerMatrix (edgeWeight π Q) Θ) gradU := by
  set K := onsagerMatrix (edgeWeight π Q) Θ
  have hproj := onsagerMatrix_mul_covariancePseudoInverse hπ hIrr hRev hΘsymm hΘpos
  have hw_pair : wassersteinGrad K gradU ∈ simplexTangent V ∧
      ∀ v ∈ simplexTangent V,
        wassersteinGrad K gradU ⬝ᵥ (K.covariancePseudoInverse *ᵥ v) = gradU ⬝ᵥ v := by
    refine ⟨wassersteinGrad_mem_simplexTangent (edgeWeight π Q) Θ gradU, fun v hv ↦ ?_⟩
    rw [wassersteinGrad_def, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hproj,
      ← Matrix.vecMul_transpose, isSymm_tangentProjMatrix.eq, vecMul_tangentProjMatrix,
      tangentProj_eq_self_iff.mpr hv]
  refine ⟨fun ⟨hg_tan, hg_inner⟩ ↦ ?_, fun hgeq ↦ hgeq ▸ hw_pair⟩
  set d : V → ℝ := g - wassersteinGrad K gradU
  have hd_tan : d ∈ simplexTangent V := Submodule.sub_mem _ hg_tan hw_pair.1
  have hd_zero_inner : d ⬝ᵥ (K.covariancePseudoInverse *ᵥ d) = 0 := by
    dsimp [d]; rw [sub_dotProduct, hg_inner _ hd_tan, hw_pair.2 _ hd_tan, sub_self]
  by_contra hne
  exact (dotProduct_mulVec_covariancePseudoInverse_onsagerMatrix_pos hπ hIrr hRev hΘsymm hΘpos
    hd_tan (sub_ne_zero.mpr hne)).ne' hd_zero_inner

/-- Equivalence of the reversible forward master equation and the negative Wasserstein gradient flow
of any $f$-divergence: for $f$ an entropy generator and $\pi, p > 0$,
$p \mathbin{{}_v*} Q = -\mathrm{grad}\,\mathrm{D}_f(p \| \pi)$. -/
theorem forward_master_eq_neg_wassersteinGrad_fDivergence {f : ℝ → ℝ} (hf : IsEntropyGenerator f)
    {π p : V → ℝ} {Q : Matrix V V ℝ} (hπ : ∀ i, 0 < π i) (hQ : Q.IsMarkovGenerator)
    (hRev : ProbabilityTheory.IsReversibleMeasure Q π) (hp : ∀ i, 0 < p i) :
    p ᵥ* Q = -wassersteinGrad
      (onsagerMatrix (edgeWeight π Q) (stateMobility f π p)) (gradFDivergence f π p) := by
  classical
  ext i
  rw [vecMul_apply_eq_sum_flux hQ p i, Pi.neg_apply, wassersteinGrad_apply,
    vecMul_onsagerMatrix_apply (isSymm_edgeWeight hRev) (isSymm_stateMobility f π p),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : p j * Q j i - p i * Q i j = edgeWeight π Q i j * (p j / π j - p i / π i) := by
    rw [edgeWeight_apply]
    have hπi_ne : π i ≠ 0 := (hπ i).ne'; have hπj_ne : π j ≠ 0 := (hπ j).ne'
    calc p j * Q j i - p i * Q i j
        = (p j / π j) * (π j * Q j i) - (p i / π i) * (π i * Q i j) := by
            field_simp [hπi_ne, hπj_ne]
      _ = (π i * Q i j) * (p j / π j - p i / π i) := by rw [hRev j i]; ring
  have h2 : stateMobility f π p i j *
      (gradFDivergence f π p j - gradFDivergence f π p i) = p j / π j - p i / π i := by
    simp only [stateMobility_apply, gradFDivergence_apply]
    exact mobility_mul_deriv_sub hf (div_pos (hp i) (hπ i)) (div_pos (hp j) (hπ j))
  rw [h1, ← h2]; ring

end WassersteinGradientFlow
end OnsagerAndWasserstein

/-! ### 4. Euclidean accelerated ODE and damped Hamiltonian lift -/

section EuclideanAcceleratedFlow

/-- Euclidean Hamiltonian $\mathcal{H}(x, v) = \frac{1}{2}\|v\|^2 + U(x)$ on
$(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$. -/
@[nolint defsWithUnderscore]
noncomputable def euclideanHamiltonian {d : ℕ} (U : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ v) + U x
/-- Definitional expansion of `euclideanHamiltonian`. -/
lemma euclideanHamiltonian_def {d : ℕ} (U : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    euclideanHamiltonian U x v = (1 / 2 : ℝ) * (v ⬝ᵥ v) + U x := by rfl

/-- Predicate stating that $(x, \dot{x}) : \mathbb{R} \to (\mathrm{Fin}\,d \to \mathbb{R})$ solves
the second-order continuous Nesterov accelerated ODE
$\ddot{x}(t) + \gamma(t)\dot{x}(t) + \nabla U(x(t)) = 0$ on $s \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsEuclideanNesterovSol {d : ℕ} (γ : ℝ → ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (x dx : ℝ → Fin d → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : Fin d,
    HasDerivAt (fun τ ↦ x τ i) (dx t i) t ∧
      HasDerivAt (fun τ ↦ dx τ i) (-γ t * dx t i - gradU (x t) i) t
/-- Definitional expansion of `IsEuclideanNesterovSol`. -/
lemma isEuclideanNesterovSol_def {d : ℕ} (γ : ℝ → ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (x dx : ℝ → Fin d → ℝ) (s : Set ℝ) :
    IsEuclideanNesterovSol γ gradU x dx s =
      (∀ t ∈ s, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ x τ i) (dx t i) t ∧
          HasDerivAt (fun τ ↦ dx τ i) (-γ t * dx t i - gradU (x t) i) t) := by rfl
/-- Characterization of `IsEuclideanNesterovSol`. -/
@[simp, grind =] lemma isEuclideanNesterovSol_iff {d : ℕ} {γ : ℝ → ℝ}
    {gradU : (Fin d → ℝ) → (Fin d → ℝ)} {x dx : ℝ → Fin d → ℝ} {s : Set ℝ} :
    IsEuclideanNesterovSol γ gradU x dx s ↔
      ∀ t ∈ s, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ x τ i) (dx t i) t ∧
          HasDerivAt (fun τ ↦ dx τ i) (-γ t * dx t i - gradU (x t) i) t := by rfl

/-- Predicate stating that $(x, v)$ solves Maddison et al.'s damped Hamiltonian ODE system
$\dot{x} = \nabla_v \mathcal{H}(x, v) = v$,
$\dot{v} + \gamma(t) v + \nabla_x \mathcal{H}(x, v) = 0$ on $s \subseteq \mathbb{R}$, written in
block skew-symmetric form
$\begin{bmatrix} \dot{x} \\ \dot{v} \end{bmatrix} + \begin{bmatrix} 0 \\ \gamma(t) v \end{bmatrix}
- \begin{bmatrix} 0 & I \\ -I & 0 \end{bmatrix}
\begin{bmatrix} \nabla_x \mathcal{H} \\ \nabla_v \mathcal{H} \end{bmatrix} = 0$. -/
@[nolint defsWithUnderscore]
def IsDampedHamiltonianSol {d : ℕ} (γ : ℝ → ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (x v : ℝ → Fin d → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : Fin d,
    HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
      ∃ dv : ℝ, HasDerivAt (fun τ ↦ v τ i) dv t ∧
        dv + γ t * v t i - (-gradU (x t) i) = 0
/-- Definitional expansion of `IsDampedHamiltonianSol`. -/
lemma isDampedHamiltonianSol_def {d : ℕ} (γ : ℝ → ℝ) (gradU : (Fin d → ℝ) → (Fin d → ℝ))
    (x v : ℝ → Fin d → ℝ) (s : Set ℝ) :
    IsDampedHamiltonianSol γ gradU x v s =
      (∀ t ∈ s, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ x τ i) (v t i) t ∧
          ∃ dv : ℝ, HasDerivAt (fun τ ↦ v τ i) dv t ∧
            dv + γ t * v t i - (-gradU (x t) i) = 0) := by rfl

/-- Exact equivalence between Maddison et al.'s damped Hamiltonian system and Su–Boyd–Candès'
second-order continuous Nesterov accelerated ODE. -/
theorem isDampedHamiltonianSol_iff_isEuclideanNesterovSol {d : ℕ} (γ : ℝ → ℝ)
    (gradU : (Fin d → ℝ) → (Fin d → ℝ)) (x v : ℝ → Fin d → ℝ) (s : Set ℝ) :
    IsDampedHamiltonianSol γ gradU x v s ↔ IsEuclideanNesterovSol γ gradU x v s := by
  refine ⟨fun hH t ht i ↦ ?_, fun hN t ht i ↦ ?_⟩
  · obtain ⟨hdx, dv, hdv, heq⟩ := hH t ht i
    have hdv_eq : dv = -γ t * v t i - gradU (x t) i := by linarith
    exact ⟨hdx, hdv_eq ▸ hdv⟩
  · obtain ⟨hdx, hdv⟩ := hN t ht i
    exact ⟨hdx, -γ t * v t i - gradU (x t) i, hdv, by ring⟩

/-- Time derivative of the Euclidean Hamiltonian $\mathcal{H}(x(t), v(t))$ along any solution of
the damped Hamiltonian system:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t), v(t)) = -\gamma(t)\,\|v(t)\|^2$. -/
theorem hasDerivAt_euclideanHamiltonian {d : ℕ} {γ : ℝ → ℝ} {U : (Fin d → ℝ) → ℝ}
    {gradU : (Fin d → ℝ) → (Fin d → ℝ)} {x v : ℝ → Fin d → ℝ} {s : Set ℝ}
    (hSol : IsDampedHamiltonianSol γ gradU x v s) {t : ℝ} (ht : t ∈ s)
    (hdU : HasDerivAt (fun τ ↦ U (x τ)) (gradU (x t) ⬝ᵥ v t) t) :
    HasDerivAt (fun τ ↦ euclideanHamiltonian U (x τ) (v τ)) (-γ t * (v t ⬝ᵥ v t)) t := by
  have hN := (isDampedHamiltonianSol_iff_isEuclideanNesterovSol γ gradU x v s).mp hSol t ht
  have hkin : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (v τ ⬝ᵥ v τ))
      (∑ i : Fin d, v t i * (-γ t * v t i - gradU (x t) i)) t := by
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, v τ i * v τ i)
        (∑ i : Fin d, 2 * (v t i * (-γ t * v t i - gradU (x t) i))) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hi := (hN i).2.mul (hN i).2
      have hval : (-γ t * v t i - gradU (x t) i) * v t i +
          v t i * (-γ t * v t i - gradU (x t) i) =
          2 * (v t i * (-γ t * v t i - gradU (x t) i)) := by ring
      rwa [hval] at hi
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * ∑ i : Fin d, 2 * (v t i * (-γ t * v t i - gradU (x t) i)) =
        ∑ i : Fin d, v t i * (-γ t * v t i - gradU (x t) i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hval] at hmul
  have htot : HasDerivAt (fun τ ↦ euclideanHamiltonian U (x τ) (v τ))
      ((∑ i : Fin d, v t i * (-γ t * v t i - gradU (x t) i)) + gradU (x t) ⬝ᵥ v t) t :=
    hkin.add hdU
  have hval : (∑ i : Fin d, v t i * (-γ t * v t i - gradU (x t) i)) + gradU (x t) ⬝ᵥ v t =
      -γ t * (v t ⬝ᵥ v t) := by
    simp only [dotProduct]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hval] at htot

/-- Non-increasing Hamiltonian dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t), v(t))
\le 0$ whenever the damping rate satisfies $\gamma(t) \ge 0$. -/
theorem deriv_euclideanHamiltonian_nonpos {d : ℕ} {γ : ℝ → ℝ} {U : (Fin d → ℝ) → ℝ}
    {gradU : (Fin d → ℝ) → (Fin d → ℝ)} {x v : ℝ → Fin d → ℝ} {s : Set ℝ}
    (hSol : IsDampedHamiltonianSol γ gradU x v s) {t : ℝ} (ht : t ∈ s) (hγ : 0 ≤ γ t)
    (hdU : HasDerivAt (fun τ ↦ U (x τ)) (gradU (x t) ⬝ᵥ v t) t) :
    deriv (fun τ ↦ euclideanHamiltonian U (x τ) (v τ)) t ≤ 0 := by
  rw [(hasDerivAt_euclideanHamiltonian hSol ht hdU).deriv]
  have hv_nn : 0 ≤ v t ⬝ᵥ v t := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v t i)
  nlinarith

end EuclideanAcceleratedFlow

/-! ### 5. Non-degenerate benchmark witness on a two-state space -/

section BenchmarkWitness

/-- Non-degenerate initial distribution $p_0 = (\frac{2}{3}, \frac{1}{3}) \ne \pi$ on
$\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkInitFinTwo : Fin 2 → ℝ := ![2 / 3, 1 / 3]
/-- Definitional expansion of `benchmarkInitFinTwo`. -/
lemma benchmarkInitFinTwo_def : benchmarkInitFinTwo = ![(2 / 3 : ℝ), 1 / 3] := by rfl

/-- `benchmarkInitFinTwo` is a strictly positive probability distribution distinct from
`benchmarkTargetFinTwo`. -/
theorem isPosProbDist_benchmarkInitFinTwo :
    IsPosProbDist benchmarkInitFinTwo ∧ benchmarkInitFinTwo ≠ benchmarkTargetFinTwo := by
  refine ⟨isPosProbDist_of_pos_of_sum_eq_one (fun i ↦ ?_) ?_, fun h ↦ ?_⟩
  · fin_cases i <;> norm_num [benchmarkInitFinTwo_def]
  · norm_num [benchmarkInitFinTwo_def, Fin.sum_univ_two]
  · have h0 := congrFun h 0
    norm_num [benchmarkInitFinTwo_def, benchmarkTargetFinTwo_def] at h0

/-- Joint non-vacuity witness on $\mathrm{Fin}\,2$: for `benchmarkTargetFinTwo`,
`benchmarkInitFinTwo`, and `mhRateMatrix`, the KL divergence is strictly positive, the forward
master operator equals the negative KL Wasserstein gradient, and the constant-mobility graphical
Benamou–Brenier squared distance $W_2^2(p_0, \pi)$ is strictly positive. -/
theorem wasserstein_benchmarkFinTwo_nonvacuous :
    0 < fDivergence klGenerator benchmarkTargetFinTwo benchmarkInitFinTwo ∧
      benchmarkInitFinTwo ᵥ*
          mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo =
        -wassersteinGrad
          (onsagerMatrix
            (edgeWeight benchmarkTargetFinTwo
              (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo))
            (stateMobility klGenerator benchmarkTargetFinTwo benchmarkInitFinTwo))
          (gradFDivergence klGenerator benchmarkTargetFinTwo benchmarkInitFinTwo) ∧
      0 < graphWassersteinSq
        (edgeWeight benchmarkTargetFinTwo
          (mhRateMatrix benchmarkTargetFinTwo ProbabilityTheory.swapMatrixFinTwo))
        (fun _ ↦ stateMobility chiSqGenerator benchmarkTargetFinTwo benchmarkInitFinTwo)
        benchmarkInitFinTwo benchmarkTargetFinTwo := by
  have hπ := isPosProbDist_benchmarkTargetFinTwo
  obtain ⟨hp₀, hne⟩ := isPosProbDist_benchmarkInitFinTwo
  obtain ⟨hIrr, hRev, -⟩ := mhRateMatrix_benchmarkTargetFinTwo_ergodic
  have hDpos : 0 < fDivergence klGenerator benchmarkTargetFinTwo benchmarkInitFinTwo :=
    lt_of_le_of_ne
      (fDivergence_nonneg isEntropyGenerator_klGenerator hπ hp₀.isProbDist)
      fun hz ↦ hne ((fDivergence_eq_zero_iff isEntropyGenerator_klGenerator hπ hp₀.isProbDist).mp
        hz.symm)
  have hflow := forward_master_eq_neg_wassersteinGrad_fDivergence
    isEntropyGenerator_klGenerator hπ.pos hIrr.isMarkovGenerator hRev hp₀.pos
  set Θ₀ := stateMobility chiSqGenerator benchmarkTargetFinTwo benchmarkInitFinTwo
  have hΘsymm : Θ₀.IsSymm := isSymm_stateMobility _ _ _
  have hΘpos : ∀ i j : Fin 2, i ≠ j → 0 < Θ₀ i j := fun i j _ ↦
    stateMobility_pos isEntropyGenerator_chiSqGenerator hπ.pos hp₀.pos i j
  have hW := graphWassersteinSq_const_mobility hπ.pos hIrr hRev hΘsymm hΘpos hp₀ hπ
  refine ⟨hDpos, hflow, ?_⟩
  rw [hW]
  exact dotProduct_mulVec_covariancePseudoInverse_onsagerMatrix_pos hπ.pos hIrr hRev hΘsymm hΘpos
    (sub_mem_simplexTangent hπ.isProbDist hp₀.isProbDist) (sub_ne_zero.mpr hne.symm)

end BenchmarkWitness

end Papers.arxiv_2505_12599
