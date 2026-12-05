module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Nai-Yuan Chiang, Tucker
   Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra, "A Constrained Multi-Fidelity
   Bayesian Optimization Method", arXiv:2510.10984, https://arxiv.org/abs/2510.10984. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2510_10984.AcquisitionCalculus
public import Papers.arxiv_2510_10984.GaussianProcess

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multi-Fidelity Gaussian Process Hierarchy, Nested Cokriging, and CMFBO Iteration

This module formalizes under standard Lean axioms the constrained multi-fidelity Bayesian
optimization (CMFBO) surrogate hierarchy, nested-design cokriging posterior decomposition, and
iterative sample-acquisition transitions of `arXiv:2510.10984`:
1. **Autoregressive multi-fidelity GP hierarchy** (`multiFidelityInnovation`,
   `multiFidelityProcess`, `multiFidelityConstraint`, `multiFidelityLevelKernel`,
   `multiFidelityJointKernel`): linear expansion over innovations, joint and per-level closure of
   `ProbabilityTheory.IsGaussianProcess`, zero-mean preservation, exact cross-fidelity covariance,
   and positive-semidefinite kernel closure.
2. **Variational GP variance bound and sample-augmentation monotonicity**
   (`gpPosteriorVar_le_quadratic_of_posDef`, `gpPosteriorVar_comp_le_of_injective_of_posDef`,
   `gpPosteriorVar_sumElim_le_left_of_posDef`): quadratic upper bound and sample monotonicity.
3. **Two-fidelity nested-design cokriging** (`twoFidelityKernel`, `twoFidelitySampleMap`,
   `cokrigingRestriction`, `cokrigingCongruence`): Le Gratiet block-congruence diagonalization when
   $x^h \subseteq x^\ell$, joint positive definiteness, additive cokriging posterior mean and
   variance decoupling, and variance reduction from extra low-fidelity evaluations.
4. **Two-fidelity CMFBO transitions and invariants** (`CMFBOState`, `IsLowFidelityStep`,
   `IsLowFidelityChain`, `IsCMFBOStep`, `IsCMFBOTrajectory`, `cmfboStep`): compactness-based
   transition existence, sample-nesting, domain-membership, sample-count, and penalty invariants,
   and a concrete 2D unit-disk instantiation (`cmfbo2D_trajectory_nonvacuous`).

## Main declarations

* `Papers.arxiv_2510_10984.multiFidelityInnovation`,
  `Papers.arxiv_2510_10984.multiFidelityProcess`,
  `Papers.arxiv_2510_10984.multiFidelityConstraint`,
  `Papers.arxiv_2510_10984.multiFidelityLevelKernel`,
  `Papers.arxiv_2510_10984.multiFidelityJointKernel`.
* `Papers.arxiv_2510_10984.twoFidelityKernel`, `Papers.arxiv_2510_10984.twoFidelitySampleMap`,
  `Papers.arxiv_2510_10984.cokrigingRestriction`, `Papers.arxiv_2510_10984.cokrigingCongruence`.
* `Papers.arxiv_2510_10984.CMFBOState`, `Papers.arxiv_2510_10984.bestMeritIndex`,
  `Papers.arxiv_2510_10984.IsCMFBOStep`, `Papers.arxiv_2510_10984.IsCMFBOTrajectory`,
  `Papers.arxiv_2510_10984.cmfboStep`, `Papers.arxiv_2510_10984.cmfbo2D_trajectory_nonvacuous`.

## Source correspondence

* `Sections_journal/Bayesian.tex`, Section 3: `\label{eqn:multi-obj}`, nested
  two-fidelity cokriging (lines 340–351), and `\label{alg:cmfbo}` (lines 349–371, with $N_\ell$
  additional low-fidelity samples per iteration as stated on line 350).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10984

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology Matrix BigOperators NNReal ENNReal

/-! ## Section 1: Autoregressive Multi-Fidelity Gaussian Process Hierarchy -/

section AutoregressiveHierarchy

variable {X Ω : Type*}

/-- Combined innovation family indexing `base` at level $0$ and `disc s` at level $s + 1$. -/
def multiFidelityInnovation (base : X → Ω → ℝ) (disc : ℕ → X → Ω → ℝ) : ℕ → X → Ω → ℝ
  | 0 => base
  | s + 1 => disc s

/-- Unfolding equation for `multiFidelityInnovation`. -/
lemma multiFidelityInnovation_def (base : X → Ω → ℝ) (disc : ℕ → X → Ω → ℝ) (s : ℕ) :
    multiFidelityInnovation base disc s = Nat.casesOn s base disc := by cases s <;> rfl

/-- Evaluation of `multiFidelityInnovation` at level $0$. -/
@[simp, grind =] lemma multiFidelityInnovation_zero (base : X → Ω → ℝ) (disc : ℕ → X → Ω → ℝ) :
    multiFidelityInnovation base disc 0 = base := rfl

/-- Evaluation of `multiFidelityInnovation` at level $s + 1$. -/
@[simp, grind =] lemma multiFidelityInnovation_succ (base : X → Ω → ℝ) (disc : ℕ → X → Ω → ℝ)
    (s : ℕ) : multiFidelityInnovation base disc (s + 1) = disc s := rfl

/-- Autoregressive multi-fidelity process $f^0 = \mathrm{base}$ and
$f^{i+1}(x, \omega) = \rho_i f^i(x, \omega) + \delta_i(x, \omega)$. -/
def multiFidelityProcess (base : X → Ω → ℝ) (scale : ℕ → ℝ) (disc : ℕ → X → Ω → ℝ) :
    ℕ → X → Ω → ℝ
  | 0 => base
  | i + 1 => fun x ω ↦ scale i * multiFidelityProcess base scale disc i x ω + disc i x ω

/-- Evaluation of `multiFidelityProcess` at fidelity level $0$. -/
@[simp, grind =] lemma multiFidelityProcess_zero (base : X → Ω → ℝ) (scale : ℕ → ℝ)
    (disc : ℕ → X → Ω → ℝ) : multiFidelityProcess base scale disc 0 = base := rfl

/-- Evaluation of `multiFidelityProcess` at successor fidelity level $i + 1$. -/
@[simp, grind =] lemma multiFidelityProcess_succ (base : X → Ω → ℝ) (scale : ℕ → ℝ)
    (disc : ℕ → X → Ω → ℝ) (i : ℕ) (x : X) (ω : Ω) :
    multiFidelityProcess base scale disc (i + 1) x ω =
      scale i * multiFidelityProcess base scale disc i x ω + disc i x ω := rfl

/-- Closed-form linear expansion of `multiFidelityProcess` in terms of `multiFidelityInnovation`:
$f^i(x, \omega) = \sum_{s=0}^i (\prod_{r=s}^{i-1} \rho_r)\,\eta_s(x, \omega)$. -/
theorem multiFidelityProcess_eq_sum (base : X → Ω → ℝ) (scale : ℕ → ℝ) (disc : ℕ → X → Ω → ℝ)
    (i : ℕ) (x : X) (ω : Ω) :
    multiFidelityProcess base scale disc i x ω =
      ∑ s ∈ Finset.range (i + 1),
        (∏ r ∈ Finset.Ico s i, scale r) * multiFidelityInnovation base disc s x ω := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [multiFidelityProcess_succ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul,
      multiFidelityInnovation_succ]
    refine congrArg (· + disc i x ω) (Finset.sum_congr rfl fun s hs ↦ ?_)
    rw [Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring

/-- Multi-fidelity constraint family $c_j^i(x, \omega)$ for $j \in \mathrm{Fin}\,m$ defined via
`multiFidelityProcess` with scaling $\tau_j$ and discrepancy $\delta_j$. -/
def multiFidelityConstraint {m : ℕ} (cBase : Fin m → X → Ω → ℝ) (τ : Fin m → ℕ → ℝ)
    (cDisc : Fin m → ℕ → X → Ω → ℝ) (j : Fin m) : ℕ → X → Ω → ℝ :=
  multiFidelityProcess (cBase j) (τ j) (cDisc j)

/-- Unfolding equation for `multiFidelityConstraint`. -/
lemma multiFidelityConstraint_def {m : ℕ} (cBase : Fin m → X → Ω → ℝ) (τ : Fin m → ℕ → ℝ)
    (cDisc : Fin m → ℕ → X → Ω → ℝ) (j : Fin m) :
    multiFidelityConstraint cBase τ cDisc j = multiFidelityProcess (cBase j) (τ j) (cDisc j) := rfl

section GaussianClosure

variable [MeasurableSpace Ω] {P : Measure Ω} {base : X → Ω → ℝ} {disc : ℕ → X → Ω → ℝ}

/-- Joint Gaussian process closure: if $(s, x) \mapsto \eta_s(x)$ is a Gaussian process under $P$,
then $(i, x) \mapsto f^i(x)$ is a Gaussian process under $P$. -/
theorem isGaussianProcess_multiFidelityProcess_joint (scale : ℕ → ℝ)
    (hGP : IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityInnovation base disc p.1 p.2) P) :
    IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityProcess base scale disc p.1 p.2) P := by
  refine hGP.of_isGaussianProcess fun p ↦ ?_
  let I : Finset (ℕ × X) := (Finset.range (p.1 + 1)).map
    ⟨fun s ↦ (s, p.2), fun _ _ hab ↦ (Prod.mk.inj hab).1⟩
  let idx : {s : ℕ // s ∈ Finset.range (p.1 + 1)} → I :=
    fun s ↦ ⟨(s.1, p.2), Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ s : {s : ℕ // s ∈ Finset.range (p.1 + 1)},
    (∏ r ∈ Finset.Ico s.1 p.1, scale r) • ContinuousLinearMap.proj (R := ℝ) (idx s)
  refine ⟨I, L, fun ω ↦ ?_⟩
  rw [multiFidelityProcess_eq_sum, ← Finset.sum_coe_sort (Finset.range (p.1 + 1))]
  simp [L, idx, smul_eq_mul]

/-- Restriction of the joint multi-fidelity Gaussian process to `Fin L × X`. -/
theorem isGaussianProcess_multiFidelityProcess_fin (L : ℕ) (scale : ℕ → ℝ)
    (hGP : IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityInnovation base disc p.1 p.2) P) :
    IsGaussianProcess (fun p : Fin L × X ↦ multiFidelityProcess base scale disc p.1.1 p.2) P :=
  (isGaussianProcess_multiFidelityProcess_joint scale hGP).comp_right
    (fun p : Fin L × X ↦ (p.1.1, p.2))

/-- Individual-level Gaussian process closure for each fidelity level $f^i$. -/
theorem isGaussianProcess_multiFidelityProcess (scale : ℕ → ℝ)
    (hGP : IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityInnovation base disc p.1 p.2) P)
    (i : ℕ) : IsGaussianProcess (multiFidelityProcess base scale disc i) P :=
  (isGaussianProcess_multiFidelityProcess_joint scale hGP).comp_right (fun x : X ↦ (i, x))

/-- Gaussian process closure for each constraint $c_j^i$. -/
theorem isGaussianProcess_multiFidelityConstraint {m : ℕ}
    {cBase : Fin m → X → Ω → ℝ} (τ : Fin m → ℕ → ℝ) {cDisc : Fin m → ℕ → X → Ω → ℝ} (j : Fin m)
    (hGP : IsGaussianProcess
      (fun p : ℕ × X ↦ multiFidelityInnovation (cBase j) (cDisc j) p.1 p.2) P)
    (i : ℕ) : IsGaussianProcess (multiFidelityConstraint cBase τ cDisc j i) P :=
  isGaussianProcess_multiFidelityProcess (τ j) hGP i

/-- Zero-mean preservation across all fidelity levels for integrable zero-mean innovations. -/
theorem integral_multiFidelityProcess_eq_zero (scale : ℕ → ℝ) {i : ℕ} {x : X}
    (hInt : ∀ s ≤ i, Integrable (multiFidelityInnovation base disc s x) P)
    (hMean : ∀ s ≤ i, ∫ ω, multiFidelityInnovation base disc s x ω ∂P = 0) :
    ∫ ω, multiFidelityProcess base scale disc i x ω ∂P = 0 := by
  have hfun : (fun ω ↦ multiFidelityProcess base scale disc i x ω) = fun ω ↦
      ∑ s ∈ Finset.range (i + 1),
        (∏ r ∈ Finset.Ico s i, scale r) * multiFidelityInnovation base disc s x ω :=
    funext fun ω ↦ multiFidelityProcess_eq_sum base scale disc i x ω
  rw [hfun, integral_finsetSum]
  · exact Finset.sum_eq_zero fun s hs ↦ by
      rw [integral_const_mul, hMean s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), mul_zero]
  · exact fun s hs ↦ (hInt s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).const_mul _

/-- Zero-mean preservation for Gaussian innovation processes. -/
theorem integral_multiFidelityProcess_eq_zero_of_isGaussianProcess (scale : ℕ → ℝ)
    (hGP : IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityInnovation base disc p.1 p.2) P)
    (hMean : ∀ s x, ∫ ω, multiFidelityInnovation base disc s x ω ∂P = 0) (i : ℕ) (x : X) :
    ∫ ω, multiFidelityProcess base scale disc i x ω ∂P = 0 :=
  integral_multiFidelityProcess_eq_zero scale
    (fun s _ ↦ (hGP.hasGaussianLaw_eval (s, x)).integrable) (fun s _ ↦ hMean s x)

/-- Square-integrability (`MemLp · 2 P`) preservation across all fidelity levels. -/
theorem memLp_multiFidelityProcess (scale : ℕ → ℝ) {i : ℕ} {x : X}
    (hMem : ∀ s ≤ i, MemLp (multiFidelityInnovation base disc s x) 2 P) :
    MemLp (multiFidelityProcess base scale disc i x) 2 P := by
  have heq : multiFidelityProcess base scale disc i x = ∑ s ∈ Finset.range (i + 1), fun ω ↦
      (∏ r ∈ Finset.Ico s i, scale r) * multiFidelityInnovation base disc s x ω := by
    ext ω; simp [multiFidelityProcess_eq_sum]
  exact heq ▸ memLp_finsetSum' (Finset.range (i + 1)) fun s hs ↦
    (hMem s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).const_mul _

end GaussianClosure

/-- Recursive covariance kernel $K_i : X \to X \to \mathbb{R}$ at fidelity level $i$, with
$K_0 = k_{\mathrm{base}}$ and $K_{i+1}(x, x') = \rho_i^2 K_i(x, x') + k_{\delta_i}(x, x')$. -/
def multiFidelityLevelKernel (kBase : X → X → ℝ) (scale : ℕ → ℝ) (kDisc : ℕ → X → X → ℝ) :
    ℕ → X → X → ℝ
  | 0 => kBase
  | i + 1 => fun x x' ↦
      (scale i) ^ 2 * multiFidelityLevelKernel kBase scale kDisc i x x' + kDisc i x x'

/-- Evaluation of `multiFidelityLevelKernel` at level $0$. -/
@[simp, grind =] lemma multiFidelityLevelKernel_zero (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) : multiFidelityLevelKernel kBase scale kDisc 0 = kBase := rfl

/-- Evaluation of `multiFidelityLevelKernel` at level $i + 1$. -/
@[simp, grind =] lemma multiFidelityLevelKernel_succ (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) (i : ℕ) (x x' : X) :
    multiFidelityLevelKernel kBase scale kDisc (i + 1) x x' =
      (scale i) ^ 2 * multiFidelityLevelKernel kBase scale kDisc i x x' + kDisc i x x' := rfl

/-- Closed-form sum expansion of `multiFidelityLevelKernel`. -/
theorem multiFidelityLevelKernel_eq_sum (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) (i : ℕ) (x x' : X) :
    multiFidelityLevelKernel kBase scale kDisc i x x' =
      ∑ s ∈ Finset.range (i + 1),
        (∏ r ∈ Finset.Ico s i, scale r) ^ 2 * multiFidelityInnovation kBase kDisc s x x' := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [multiFidelityLevelKernel_succ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_pow, one_mul,
      multiFidelityInnovation_succ]
    refine congrArg (· + kDisc i x x') (Finset.sum_congr rfl fun s hs ↦ ?_)
    rw [Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring

/-- Joint cross-fidelity covariance kernel on `ℕ × X`: equals
$(\prod_{r=i}^{i'-1} \rho_r) K_i(x, x')$ when $i \le i'$ and
$(\prod_{r=i'}^{i-1} \rho_r) K_{i'}(x, x')$ when $i' < i$. -/
def multiFidelityJointKernel (kBase : X → X → ℝ) (scale : ℕ → ℝ) (kDisc : ℕ → X → X → ℝ)
    (p p' : ℕ × X) : ℝ :=
  if p.1 ≤ p'.1 then
    (∏ r ∈ Finset.Ico p.1 p'.1, scale r) * multiFidelityLevelKernel kBase scale kDisc p.1 p.2 p'.2
  else
    (∏ r ∈ Finset.Ico p'.1 p.1, scale r) * multiFidelityLevelKernel kBase scale kDisc p'.1 p.2 p'.2

/-- Unfolding equation for `multiFidelityJointKernel`. -/
lemma multiFidelityJointKernel_def (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) (p p' : ℕ × X) :
    multiFidelityJointKernel kBase scale kDisc p p' =
      if p.1 ≤ p'.1 then
        (∏ r ∈ Finset.Ico p.1 p'.1, scale r) *
          multiFidelityLevelKernel kBase scale kDisc p.1 p.2 p'.2
      else
        (∏ r ∈ Finset.Ico p'.1 p.1, scale r) *
          multiFidelityLevelKernel kBase scale kDisc p'.1 p.2 p'.2 := rfl

/-- Evaluation of `multiFidelityJointKernel` when $i \le i'$. -/
lemma multiFidelityJointKernel_of_le (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) {i i' : ℕ} (h : i ≤ i') (x x' : X) :
    multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') =
      (∏ r ∈ Finset.Ico i i', scale r) * multiFidelityLevelKernel kBase scale kDisc i x x' := by
  simp [multiFidelityJointKernel_def, h]

/-- Evaluation of `multiFidelityJointKernel` when $i' \le i$. -/
lemma multiFidelityJointKernel_of_ge (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) {i i' : ℕ} (h : i' ≤ i) (x x' : X) :
    multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') =
      (∏ r ∈ Finset.Ico i' i, scale r) * multiFidelityLevelKernel kBase scale kDisc i' x x' := by
  rcases eq_or_lt_of_le h with rfl | hlt <;> simp [multiFidelityJointKernel_def, *]

/-- On the diagonal slice $i = i'$, `multiFidelityJointKernel` equals `multiFidelityLevelKernel`. -/
@[simp, grind =] theorem multiFidelityJointKernel_same_level (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) (i : ℕ) (x x' : X) :
    multiFidelityJointKernel kBase scale kDisc (i, x) (i, x') =
      multiFidelityLevelKernel kBase scale kDisc i x x' := by simp [multiFidelityJointKernel_def]

/-- Innovation-sum representation of `multiFidelityJointKernel` over `Finset.range (min i i' + 1)`.
-/
theorem multiFidelityJointKernel_eq_sum (kBase : X → X → ℝ) (scale : ℕ → ℝ)
    (kDisc : ℕ → X → X → ℝ) (i i' : ℕ) (x x' : X) :
    multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') =
      ∑ s ∈ Finset.range (min i i' + 1),
        (∏ r ∈ Finset.Ico s i, scale r) * (∏ r ∈ Finset.Ico s i', scale r) *
          multiFidelityInnovation kBase kDisc s x x' := by
  rcases le_total i i' with hii' | hi'i
  · rw [multiFidelityJointKernel_of_le kBase scale kDisc hii', min_eq_left hii',
      multiFidelityLevelKernel_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.prod_Ico_consecutive scale (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) hii']; ring
  · rw [multiFidelityJointKernel_of_ge kBase scale kDisc hi'i, min_eq_right hi'i,
      multiFidelityLevelKernel_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.prod_Ico_consecutive scale (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) hi'i]; ring

section CovarianceAndPSD

variable [MeasurableSpace Ω] {P : Measure Ω} {base : X → Ω → ℝ} {disc : ℕ → X → Ω → ℝ}
  {kBase : X → X → ℝ} {kDisc : ℕ → X → X → ℝ}

/-- Exact cross-fidelity covariance identity under pairwise uncorrelated innovations across
distinct levels. -/
theorem covariance_multiFidelityProcess [IsFiniteMeasure P] (scale : ℕ → ℝ)
    (hMem : ∀ s x, MemLp (multiFidelityInnovation base disc s x) 2 P)
    (hUncorr : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ x₁ x₂,
      cov[multiFidelityInnovation base disc s₁ x₁,
          multiFidelityInnovation base disc s₂ x₂; P] = 0)
    (hBase : ∀ x x', cov[base x, base x'; P] = kBase x x')
    (hDisc : ∀ s x x', cov[disc s x, disc s x'; P] = kDisc s x x') (i i' : ℕ) (x x' : X) :
    cov[multiFidelityProcess base scale disc i x, multiFidelityProcess base scale disc i' x'; P] =
      multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') := by
  have hInnovCov : ∀ s x₁ x₂,
      cov[multiFidelityInnovation base disc s x₁, multiFidelityInnovation base disc s x₂; P] =
        multiFidelityInnovation kBase kDisc s x₁ x₂ := by
    rintro (_ | s) x₁ x₂; exacts [hBase x₁ x₂, hDisc s x₁ x₂]
  have hfun (j : ℕ) (z : X) : multiFidelityProcess base scale disc j z = fun ω ↦
      ∑ s ∈ Finset.range (j + 1),
        (∏ r ∈ Finset.Ico s j, scale r) * multiFidelityInnovation base disc s z ω :=
    funext fun ω ↦ multiFidelityProcess_eq_sum base scale disc j z ω
  rw [hfun i x, hfun i' x', covariance_fun_sum_fun_sum'
    (fun s₁ _ ↦ (hMem s₁ x).const_mul _) (fun s₂ _ ↦ (hMem s₂ x').const_mul _)]
  have hinner : ∀ s₁ ∈ Finset.range (i + 1),
      (∑ s₂ ∈ Finset.range (i' + 1),
        cov[fun ω ↦ (∏ r ∈ Finset.Ico s₁ i, scale r) * multiFidelityInnovation base disc s₁ x ω,
            fun ω ↦ (∏ r ∈ Finset.Ico s₂ i', scale r) *
              multiFidelityInnovation base disc s₂ x' ω; P]) =
        if s₁ ∈ Finset.range (i' + 1) then
          (∏ r ∈ Finset.Ico s₁ i, scale r) * (∏ r ∈ Finset.Ico s₁ i', scale r) *
            multiFidelityInnovation kBase kDisc s₁ x x' else 0 := by
    intro s₁ _
    by_cases hs₁ : s₁ ∈ Finset.range (i' + 1)
    · rw [ite_eq_left hs₁, Finset.sum_eq_single s₁]
      · rw [covariance_const_mul_left, covariance_const_mul_right, hInnovCov]; ring
      · intro s₂ _ hs₂
        rw [covariance_const_mul_left, covariance_const_mul_right, hUncorr s₁ s₂ hs₂.symm]; ring
      · exact fun hnot ↦ (hnot hs₁).elim
    · rw [ite_eq_right hs₁]; refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right,
        hUncorr s₁ s₂ (fun heq ↦ hs₁ (heq ▸ hs₂))]; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, show (Finset.range (i + 1)).filter
    (· ∈ Finset.range (i' + 1)) = Finset.range (min i i' + 1) by ext s; simp,
    ← multiFidelityJointKernel_eq_sum]

/-- Same-level covariance specialization: `cov[f^i(x), f^i(x'); P] = K_i(x, x')`. -/
theorem covariance_multiFidelityProcess_same_level [IsFiniteMeasure P] (scale : ℕ → ℝ)
    (hMem : ∀ s x, MemLp (multiFidelityInnovation base disc s x) 2 P)
    (hUncorr : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ x₁ x₂,
      cov[multiFidelityInnovation base disc s₁ x₁, multiFidelityInnovation base disc s₂ x₂; P] = 0)
    (hBase : ∀ x x', cov[base x, base x'; P] = kBase x x')
    (hDisc : ∀ s x x', cov[disc s x, disc s x'; P] = kDisc s x x') (i : ℕ) (x x' : X) :
    cov[multiFidelityProcess base scale disc i x, multiFidelityProcess base scale disc i x'; P] =
      multiFidelityLevelKernel kBase scale kDisc i x x' := by
  rw [covariance_multiFidelityProcess scale hMem hUncorr hBase hDisc,
    multiFidelityJointKernel_same_level]

/-- Cross-fidelity covariance under mutual independence `iIndepFun` of the levelwise innovations. -/
theorem covariance_multiFidelityProcess_of_iIndepFun [IsProbabilityMeasure P] (scale : ℕ → ℝ)
    (hMem : ∀ s x, MemLp (multiFidelityInnovation base disc s x) 2 P)
    (hIndep : iIndepFun (fun (s : ℕ) (ω : Ω) (x : X) ↦ multiFidelityInnovation base disc s x ω) P)
    (hBase : ∀ x x', cov[base x, base x'; P] = kBase x x')
    (hDisc : ∀ s x x', cov[disc s x, disc s x'; P] = kDisc s x x') (i i' : ℕ) (x x' : X) :
    cov[multiFidelityProcess base scale disc i x, multiFidelityProcess base scale disc i' x'; P] =
      multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') :=
  covariance_multiFidelityProcess scale hMem
    (fun s₁ s₂ hne x₁ x₂ ↦ ((hIndep.indepFun hne).comp (measurable_pi_apply x₁)
      (measurable_pi_apply x₂)).covariance_eq_zero (hMem s₁ x₁) (hMem s₂ x₂))
    hBase hDisc i i' x x'

/-- Cross-fidelity covariance for a Gaussian innovation process. -/
theorem covariance_multiFidelityProcess_of_isGaussianProcess (scale : ℕ → ℝ)
    (hGP : IsGaussianProcess (fun p : ℕ × X ↦ multiFidelityInnovation base disc p.1 p.2) P)
    (hUncorr : ∀ s₁ s₂, s₁ ≠ s₂ → ∀ x₁ x₂,
      cov[multiFidelityInnovation base disc s₁ x₁, multiFidelityInnovation base disc s₂ x₂; P] = 0)
    (hBase : ∀ x x', cov[base x, base x'; P] = kBase x x')
    (hDisc : ∀ s x x', cov[disc s x, disc s x'; P] = kDisc s x x') (i i' : ℕ) (x x' : X) :
    cov[multiFidelityProcess base scale disc i x, multiFidelityProcess base scale disc i' x'; P] =
      multiFidelityJointKernel kBase scale kDisc (i, x) (i', x') := by
  have := hGP.isProbabilityMeasure
  exact covariance_multiFidelityProcess scale
    (fun s y ↦ (hGP.hasGaussianLaw_eval (s, y)).memLp_two) hUncorr hBase hDisc i i' x x'

/-- Symmetry of `multiFidelityLevelKernel` when `kBase` and all `kDisc s` are symmetric. -/
theorem multiFidelityLevelKernel_symm (hkBase : ∀ x x', kBase x x' = kBase x' x)
    (hkDisc : ∀ s x x', kDisc s x x' = kDisc s x' x) (scale : ℕ → ℝ) (i : ℕ) (x x' : X) :
    multiFidelityLevelKernel kBase scale kDisc i x x' =
      multiFidelityLevelKernel kBase scale kDisc i x' x :=
  Nat.recOn i (hkBase x x') fun j ih ↦ by simp [multiFidelityLevelKernel_succ, ih, hkDisc j x x']

/-- Symmetry of `multiFidelityJointKernel` when `kBase` and all `kDisc s` are symmetric. -/
theorem multiFidelityJointKernel_symm (hkBase : ∀ x x', kBase x x' = kBase x' x)
    (hkDisc : ∀ s x x', kDisc s x x' = kDisc s x' x) (scale : ℕ → ℝ) (p p' : ℕ × X) :
    multiFidelityJointKernel kBase scale kDisc p p' =
      multiFidelityJointKernel kBase scale kDisc p' p := by
  rcases p with ⟨i, x⟩; rcases p' with ⟨i', x'⟩; rcases le_total i i' with hii' | hi'i
  · rw [multiFidelityJointKernel_of_le kBase scale kDisc hii', multiFidelityJointKernel_of_ge kBase
      scale kDisc hii', multiFidelityLevelKernel_symm hkBase hkDisc scale i x x']
  · rw [multiFidelityJointKernel_of_ge kBase scale kDisc hi'i, multiFidelityJointKernel_of_le kBase
      scale kDisc hi'i, multiFidelityLevelKernel_symm hkBase hkDisc scale i' x x']

/-- Kernel-algebra positive semidefiniteness of `multiFidelityJointKernel`. -/
theorem isPosSemidefKernel_multiFidelityJointKernel (scale : ℕ → ℝ)
    (hkBase : IsPosSemidefKernel kBase) (hkDisc : ∀ s, IsPosSemidefKernel (kDisc s)) :
    IsPosSemidefKernel (multiFidelityJointKernel kBase scale kDisc) := by
  have hkInnov : ∀ s, IsPosSemidefKernel (multiFidelityInnovation kBase kDisc s) := by
    rintro (_ | s); exacts [hkBase, hkDisc s]
  have hsymm := multiFidelityJointKernel_symm hkBase.symm (fun s ↦ (hkDisc s).symm) scale
  refine (isPosSemidefKernel_iff _).mpr ⟨hsymm, fun n pts ↦
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_kernelGram hsymm pts, fun c ↦ ?_⟩⟩
  let M : ℕ := Finset.univ.sup fun a : Fin n ↦ (pts a).1
  let w : ℕ → ℕ × X → ℝ := fun s p ↦ if s ≤ p.1 then ∏ r ∈ Finset.Ico s p.1, scale r else 0
  have hentry (a b : Fin n) :
      multiFidelityJointKernel kBase scale kDisc (pts a) (pts b) = ∑ s ∈ Finset.range (M + 1),
        w s (pts a) * w s (pts b) * multiFidelityInnovation kBase kDisc s (pts a).2 (pts b).2 := by
    have hmin_le : min (pts a).1 (pts b).1 + 1 ≤ M + 1 := by
      have := Finset.le_sup (f := fun a : Fin n ↦ (pts a).1) (Finset.mem_univ a); omega
    rw [multiFidelityJointKernel_eq_sum, ← Finset.sum_subset (Finset.range_mono hmin_le)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_min : s ≤ min (pts a).1 (pts b).1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp [w, le_trans hs_min (min_le_left _ _), le_trans hs_min (min_le_right _ _)]
    · intro s _ hsnot
      have hs_gt : ¬(s ≤ (pts a).1 ∧ s ≤ (pts b).1) := by
        simpa [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] using hsnot
      by_cases hsa : s ≤ (pts a).1
      exacts [by simp [w, hsa, show ¬s ≤ (pts b).1 from fun hsb ↦ hs_gt ⟨hsa, hsb⟩],
        by simp [w, hsa]]
  have hquad : star c ⬝ᵥ (kernelGram (multiFidelityJointKernel kBase scale kDisc) pts *ᵥ c) =
      ∑ s ∈ Finset.range (M + 1), star (fun a : Fin n ↦ c a * w s (pts a)) ⬝ᵥ
        (kernelGram (multiFidelityInnovation kBase kDisc s)
          (fun a ↦ (pts a).2) *ᵥ fun a : Fin n ↦ c a * w s (pts a)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGram_apply, hentry,
      Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ a : Fin n, ∑ b : Fin n, ∑ s ∈ Finset.range (M + 1), c a * (w s (pts a) * w s (pts b) *
          multiFidelityInnovation kBase kDisc s (pts a).2 (pts b).2 * c b)) =
        ∑ a : Fin n, ∑ s ∈ Finset.range (M + 1), ∑ b : Fin n, c a * (w s (pts a) * w s (pts b) *
          multiFidelityInnovation kBase kDisc s (pts a).2 (pts b).2 * c b) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.range (M + 1), ∑ a : Fin n, ∑ b : Fin n, c a * w s (pts a) *
          (multiFidelityInnovation kBase kDisc s (pts a).2 (pts b).2 * (c b * w s (pts b))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact Finset.sum_nonneg fun s _ ↦
    ((hkInnov s).posSemidef_fin n (fun a ↦ (pts a).2)).dotProduct_mulVec_nonneg _

/-- Positive semidefiniteness of `multiFidelityLevelKernel` at every fidelity level $i$. -/
theorem isPosSemidefKernel_multiFidelityLevelKernel (scale : ℕ → ℝ)
    (hkBase : IsPosSemidefKernel kBase) (hkDisc : ∀ s, IsPosSemidefKernel (kDisc s)) (i : ℕ) :
    IsPosSemidefKernel (multiFidelityLevelKernel kBase scale kDisc i) := by
  have hJoint := isPosSemidefKernel_multiFidelityJointKernel scale hkBase hkDisc
  refine (isPosSemidefKernel_iff _).mpr ⟨multiFidelityLevelKernel_symm hkBase.symm
    (fun s ↦ (hkDisc s).symm) scale i, fun n pts ↦ ?_⟩
  convert hJoint.posSemidef_fin n (fun a ↦ (i, pts a)) using 1; ext a b; simp [kernelGram_apply]

end CovarianceAndPSD
end AutoregressiveHierarchy

/-! ## Section 2: Variational Variance Bound and Sample-Augmentation Monotonicity -/

section VarianceMonotonicity
variable {X ι ι₁ ι₂ : Type*}

/-- Variational quadratic upper bound on GP posterior variance. -/
theorem gpPosteriorVar_le_quadratic_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (w : ι → ℝ) (x : X) :
    gpPosteriorVar k pts σ x ≤ k x x - 2 * dotProduct w (kernelCrossVec k pts x) +
      dotProduct w (gpNoisyCov k pts σ *ᵥ w) := by
  let A := gpNoisyCov k pts σ; let v := kernelCrossVec k pts x; let u := A⁻¹ *ᵥ v
  have hAu : A *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hNoisy.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hnonneg : 0 ≤ (w - u) ⬝ᵥ (A *ᵥ (w - u)) := hNoisy.posSemidef.dotProduct_mulVec_nonneg _
  have huAw : dotProduct u (A *ᵥ w) = dotProduct w v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNoisy.isHermitian.isSymm.eq, hAu,
      dotProduct_comm]
  have hexpand : dotProduct (w - u) (A *ᵥ (w - u)) =
      dotProduct w (A *ᵥ w) - 2 * dotProduct w v + dotProduct v u := by
    rw [Matrix.mulVec_sub, hAu, sub_dotProduct, dotProduct_sub, dotProduct_sub, huAw,
      dotProduct_comm u v]; ring
  rw [gpPosteriorVar_eq]; change k x x - dotProduct v u ≤
    k x x - 2 * dotProduct w v + dotProduct w (A *ᵥ w); linarith

/-- Variational quadratic upper bound on `gpPosteriorVar` for any PSD kernel `k` and $\sigma \neq
0$. -/
theorem gpPosteriorVar_le_quadratic [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0)
    (w : ι → ℝ) (x : X) :
    gpPosteriorVar k pts σ x ≤ k x x - 2 * dotProduct w (kernelCrossVec k pts x) +
      dotProduct w (gpNoisyCov k pts σ *ᵥ w) :=
  gpPosteriorVar_le_quadratic_of_posDef (posDef_gpNoisyCov_of_ne_zero hk pts hσ) w x

/-- Reindexing `gpNoisyCov` along an injective map $e : \iota_1 \to \iota_2$. -/
lemma gpNoisyCov_submatrix_of_injective [DecidableEq ι₁] [DecidableEq ι₂]
    (k : X → X → ℝ) (pts : ι₂ → X) (σ : ℝ) {e : ι₁ → ι₂} (he : Function.Injective e) :
    (gpNoisyCov k pts σ).submatrix e e = gpNoisyCov k (pts ∘ e) σ := by
  ext i j; simp [gpNoisyCov_apply, Matrix.one_apply, he.eq_iff]

section Augmentation
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Sample-subset variance monotonicity along an injective embedding $e : \iota_1 \to \iota_2$. -/
theorem gpPosteriorVar_comp_le_of_injective_of_posDef
    {k : X → X → ℝ} {pts : ι₂ → X} {σ : ℝ} {e : ι₁ → ι₂} (he : Function.Injective e)
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (x : X) :
    gpPosteriorVar k pts σ x ≤ gpPosteriorVar k (pts ∘ e) σ x := by
  have hNoisy₁ : (gpNoisyCov k (pts ∘ e) σ).PosDef := by
    rw [← gpNoisyCov_submatrix_of_injective k pts σ he]; exact hNoisy.submatrix he
  let E : Matrix ι₂ ι₁ ℝ := Matrix.of fun j i ↦ (1 : Matrix ι₂ ι₂ ℝ) j (e i)
  let A₁ := gpNoisyCov k (pts ∘ e) σ; let v₁ := kernelCrossVec k (pts ∘ e) x; let w₁ := A₁⁻¹ *ᵥ v₁
  have hbound := gpPosteriorVar_le_quadratic_of_posDef hNoisy (E *ᵥ w₁) x
  have hET (u : ι₂ → ℝ) : dotProduct (E *ᵥ w₁) u = dotProduct w₁ (Eᵀ *ᵥ u) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hE_mulVec (u : ι₂ → ℝ) (i : ι₁) : (Eᵀ *ᵥ u) i = u (e i) := by
    simp [E, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hEv : dotProduct (E *ᵥ w₁) (kernelCrossVec k pts x) = dotProduct w₁ v₁ := by
    rw [hET]; congr 1; ext i; rw [hE_mulVec]; rfl
  have hEA : dotProduct (E *ᵥ w₁) (gpNoisyCov k pts σ *ᵥ (E *ᵥ w₁)) = dotProduct w₁ (A₁ *ᵥ w₁) := by
    rw [hET]; congr 1; ext i; rw [hE_mulVec]
    have hentry (i' : ι₁) : gpNoisyCov k pts σ (e i) (e i') = A₁ i i' :=
      congrFun (congrFun (gpNoisyCov_submatrix_of_injective k pts σ he) i) i'
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
    calc
      (∑ j : ι₂, gpNoisyCov k pts σ (e i) j * ∑ i' : ι₁, (1 : Matrix ι₂ ι₂ ℝ) j (e i') * w₁ i') =
          ∑ i' : ι₁, ∑ j : ι₂,
            gpNoisyCov k pts σ (e i) j * ((1 : Matrix ι₂ ι₂ ℝ) j (e i') * w₁ i') := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i' : ι₁, gpNoisyCov k pts σ (e i) (e i') * w₁ i' :=
        Finset.sum_congr rfl fun i' _ ↦ by simp [Matrix.one_apply]
      _ = ∑ i' : ι₁, A₁ i i' * w₁ i' := Finset.sum_congr rfl fun i' _ ↦ by rw [hentry]
  have hA₁w₁ : A₁ *ᵥ w₁ = v₁ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₁ hNoisy₁.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  rw [hEv, hEA, hA₁w₁, dotProduct_comm w₁ v₁] at hbound; rw [gpPosteriorVar_eq]
  change gpPosteriorVar k pts σ x ≤ k x x - dotProduct v₁ w₁; linarith

/-- Sample-augmentation variance monotonicity on `ι₁ ⊕ ι₂`. -/
theorem gpPosteriorVar_sumElim_le_left_of_posDef {k : X → X → ℝ} {pts₁ : ι₁ → X} {pts₂ : ι₂ → X}
    {σ : ℝ} (hNoisy : (gpNoisyCov k (Sum.elim pts₁ pts₂) σ).PosDef) (x : X) :
    gpPosteriorVar k (Sum.elim pts₁ pts₂) σ x ≤ gpPosteriorVar k pts₁ σ x :=
  gpPosteriorVar_comp_le_of_injective_of_posDef Sum.inl_injective hNoisy x

/-- Symmetric right-block sample-augmentation variance monotonicity on `ι₁ ⊕ ι₂`. -/
theorem gpPosteriorVar_sumElim_le_right_of_posDef {k : X → X → ℝ} {pts₁ : ι₁ → X} {pts₂ : ι₂ → X}
    {σ : ℝ} (hNoisy : (gpNoisyCov k (Sum.elim pts₁ pts₂) σ).PosDef) (x : X) :
    gpPosteriorVar k (Sum.elim pts₁ pts₂) σ x ≤ gpPosteriorVar k pts₂ σ x :=
  gpPosteriorVar_comp_le_of_injective_of_posDef Sum.inr_injective hNoisy x

/-- Sample-augmentation variance monotonicity for any PSD kernel `k` and $\sigma \neq 0$. -/
theorem gpPosteriorVar_sumElim_le_left {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts₁ : ι₁ → X)
    (pts₂ : ι₂ → X) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    gpPosteriorVar k (Sum.elim pts₁ pts₂) σ x ≤ gpPosteriorVar k pts₁ σ x :=
  gpPosteriorVar_sumElim_le_left_of_posDef
    (posDef_gpNoisyCov_of_ne_zero hk (Sum.elim pts₁ pts₂) hσ) x

/-- Sample-augmentation monotonicity for `gpPosteriorStd`. -/
theorem gpPosteriorStd_sumElim_le_left_of_posDef {k : X → X → ℝ} {pts₁ : ι₁ → X} {pts₂ : ι₂ → X}
    {σ : ℝ} (hNoisy : (gpNoisyCov k (Sum.elim pts₁ pts₂) σ).PosDef) (x : X) :
    gpPosteriorStd k (Sum.elim pts₁ pts₂) σ x ≤ gpPosteriorStd k pts₁ σ x := by
  rw [gpPosteriorStd_def, gpPosteriorStd_def]; exact Real.sqrt_le_sqrt
    (gpPosteriorVar_sumElim_le_left_of_posDef hNoisy x)

end Augmentation
end VarianceMonotonicity

/-! ## Section 3: Two-Fidelity Nested-Design Cokriging (`L = 2`) -/

section TwoFidelityCokriging

variable {X ιH ιE : Type*}

/-- Two-fidelity autoregressive cross-covariance kernel on `Bool × X`, where `false` indexes the
low-fidelity process $f^\ell$ with kernel $k_L$ and `true` indexes $f^h = \rho f^\ell + \delta$. -/
def twoFidelityKernel (kL kDelta : X → X → ℝ) (ρ : ℝ) (p p' : Bool × X) : ℝ :=
  match p.1, p'.1 with
  | false, false => kL p.2 p'.2 | false, true => ρ * kL p.2 p'.2
  | true, false => ρ * kL p.2 p'.2 | true, true => ρ ^ 2 * kL p.2 p'.2 + kDelta p.2 p'.2

/-- Unfolding equation for `twoFidelityKernel`. -/
lemma twoFidelityKernel_def (kL kDelta : X → X → ℝ) (ρ : ℝ) (p p' : Bool × X) :
    twoFidelityKernel kL kDelta ρ p p' =
      match p.1, p'.1 with
      | false, false => kL p.2 p'.2 | false, true => ρ * kL p.2 p'.2
      | true, false => ρ * kL p.2 p'.2 | true, true => ρ ^ 2 * kL p.2 p'.2 + kDelta p.2 p'.2 := rfl

/-- Low-to-low evaluation of `twoFidelityKernel`. -/
@[simp, grind =] lemma twoFidelityKernel_false_false (kL kDelta : X → X → ℝ) (ρ : ℝ) (x x' : X) :
    twoFidelityKernel kL kDelta ρ (false, x) (false, x') = kL x x' := rfl

/-- Low-to-high cross-covariance evaluation of `twoFidelityKernel`. -/
@[simp, grind =] lemma twoFidelityKernel_false_true (kL kDelta : X → X → ℝ) (ρ : ℝ) (x x' : X) :
    twoFidelityKernel kL kDelta ρ (false, x) (true, x') = ρ * kL x x' := rfl

/-- High-to-low cross-covariance evaluation of `twoFidelityKernel`. -/
@[simp, grind =] lemma twoFidelityKernel_true_false (kL kDelta : X → X → ℝ) (ρ : ℝ) (x x' : X) :
    twoFidelityKernel kL kDelta ρ (true, x) (false, x') = ρ * kL x x' := rfl

/-- High-to-high covariance evaluation of `twoFidelityKernel`. -/
@[simp, grind =] lemma twoFidelityKernel_true_true (kL kDelta : X → X → ℝ) (ρ : ℝ) (x x' : X) :
    twoFidelityKernel kL kDelta ρ (true, x) (true, x') = ρ ^ 2 * kL x x' + kDelta x x' := rfl

/-- Identification of `twoFidelityKernel` with the $L = 2$ slice of `multiFidelityJointKernel`. -/
theorem twoFidelityKernel_eq_multiFidelityJointKernel
    (kL kDelta : X → X → ℝ) (ρ : ℝ) (p p' : Bool × X) :
    twoFidelityKernel kL kDelta ρ p p' =
      multiFidelityJointKernel kL (fun _ ↦ ρ) (fun _ ↦ kDelta)
        (cond p.1 1 0, p.2) (cond p'.1 1 0, p'.2) := by
  rcases p with ⟨_ | _, x⟩ <;> rcases p' with ⟨_ | _, x'⟩ <;> simp [multiFidelityJointKernel_def]

/-- Symmetry of `twoFidelityKernel` when `kL` and `kDelta` are symmetric. -/
theorem twoFidelityKernel_symm {kL kDelta : X → X → ℝ}
    (hkL : ∀ x x', kL x x' = kL x' x) (hkDelta : ∀ x x', kDelta x x' = kDelta x' x)
    (ρ : ℝ) (p p' : Bool × X) :
    twoFidelityKernel kL kDelta ρ p p' = twoFidelityKernel kL kDelta ρ p' p := by
  rcases p with ⟨_ | _, x⟩ <;> rcases p' with ⟨_ | _, x'⟩ <;> simp [hkL x x', hkDelta x x']

/-- Positive semidefiniteness of `twoFidelityKernel` whenever `kL` and `kDelta` are PSD kernels. -/
theorem isPosSemidefKernel_twoFidelityKernel {kL kDelta : X → X → ℝ}
    (hkL : IsPosSemidefKernel kL) (hkDelta : IsPosSemidefKernel kDelta) (ρ : ℝ) :
    IsPosSemidefKernel (twoFidelityKernel kL kDelta ρ) := by
  have hJoint := isPosSemidefKernel_multiFidelityJointKernel (fun _ ↦ ρ) hkL (fun _ ↦ hkDelta)
  refine (isPosSemidefKernel_iff _).mpr ⟨twoFidelityKernel_symm hkL.symm hkDelta.symm ρ,
    fun n pts ↦ ?_⟩
  convert hJoint.posSemidef_fin n (fun a ↦ (cond (pts a).1 1 0, (pts a).2)) using 1
  ext a b; exact twoFidelityKernel_eq_multiFidelityJointKernel kL kDelta ρ (pts a) (pts b)

/-- Joint continuity of `twoFidelityKernel` on `(Bool × X) × (Bool × X)`. -/
theorem continuous_twoFidelityKernel [TopologicalSpace X] {kL kDelta : X → X → ℝ}
    (hkL : Continuous fun q : X × X ↦ kL q.1 q.2)
    (hkDelta : Continuous fun q : X × X ↦ kDelta q.1 q.2) (ρ : ℝ) :
    Continuous fun q : (Bool × X) × (Bool × X) ↦ twoFidelityKernel kL kDelta ρ q.1 q.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨b₁, x₁⟩, ⟨b₂, x₂⟩⟩
  have hnhds : {q : (Bool × X) × (Bool × X) | q.1.1 = b₁ ∧ q.2.1 = b₂} ∈ 𝓝 ((b₁, x₁), (b₂, x₂)) :=
    ((isOpen_discrete {b₁}).preimage (continuous_fst.comp continuous_fst)).inter
      ((isOpen_discrete {b₂}).preimage (continuous_fst.comp continuous_snd)) |>.mem_nhds ⟨rfl, rfl⟩
  let g : Bool → Bool → (Bool × X) × (Bool × X) → ℝ
    | false, false => fun q ↦ kL q.1.2 q.2.2 | false, true => fun q ↦ ρ * kL q.1.2 q.2.2
    | true, false => fun q ↦ ρ * kL q.1.2 q.2.2
    | true, true => fun q ↦ ρ ^ 2 * kL q.1.2 q.2.2 + kDelta q.1.2 q.2.2
  have hg : Continuous (g b₁ b₂) := by
    have hp : Continuous fun q : (Bool × X) × (Bool × X) ↦ (q.1.2, q.2.2) :=
      (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have hL := hkL.comp hp; have hD := hkDelta.comp hp
    cases b₁ <;> cases b₂ <;> dsimp only [g] <;> fun_prop
  refine hg.continuousAt.congr (Filter.eventuallyEq_of_mem hnhds fun q hq ↦ ?_)
  rcases q with ⟨⟨b₁', _⟩, ⟨b₂', _⟩⟩; rcases hq with ⟨rfl, rfl⟩; cases b₁' <;> cases b₂' <;> rfl

/-- Nested two-fidelity sample index map on `(ιH ⊕ ιE) ⊕ ιH`. -/
def twoFidelitySampleMap (ptsH : ιH → X) (ptsExtra : ιE → X) : ((ιH ⊕ ιE) ⊕ ιH) → Bool × X :=
  Sum.elim (fun j ↦ (false, Sum.elim ptsH ptsExtra j)) (fun i ↦ (true, ptsH i))

/-- Unfolding equation for `twoFidelitySampleMap`. -/
lemma twoFidelitySampleMap_def (ptsH : ιH → X) (ptsExtra : ιE → X) :
    twoFidelitySampleMap ptsH ptsExtra =
      Sum.elim (fun j ↦ (false, Sum.elim ptsH ptsExtra j)) (fun i ↦ (true, ptsH i)) := rfl

/-- Low-fidelity block evaluation of `twoFidelitySampleMap`. -/
@[simp, grind =] lemma twoFidelitySampleMap_inl (ptsH : ιH → X) (ptsExtra : ιE → X) (j : ιH ⊕ ιE) :
    twoFidelitySampleMap ptsH ptsExtra (Sum.inl j) = (false, Sum.elim ptsH ptsExtra j) := rfl

/-- High-fidelity block evaluation of `twoFidelitySampleMap`. -/
@[simp, grind =] lemma twoFidelitySampleMap_inr (ptsH : ιH → X) (ptsExtra : ιE → X) (i : ιH) :
    twoFidelitySampleMap ptsH ptsExtra (Sum.inr i) = (true, ptsH i) := rfl

/-- Restriction matrix $P = [I_{\iota_H} \; 0] \in \mathbb{R}^{\iota_H \times (\iota_H \oplus
\iota_E)}$ extracting shared high-fidelity site coordinates from the low-fidelity sample block. -/
def cokrigingRestriction (ιH ιE : Type*) [DecidableEq ιH] : Matrix ιH (ιH ⊕ ιE) ℝ :=
  Matrix.of fun i ↦ Sum.elim ((1 : Matrix ιH ιH ℝ) i) 0

/-- Unfolding equation for `cokrigingRestriction`. -/
lemma cokrigingRestriction_def (ιH ιE : Type*) [DecidableEq ιH] :
    cokrigingRestriction ιH ιE = Matrix.of fun i ↦ Sum.elim ((1 : Matrix ιH ιH ℝ) i) 0 := rfl

/-- Evaluation of `cokrigingRestriction` on `Sum.inl i'`. -/
@[simp, grind =] lemma cokrigingRestriction_apply_inl [DecidableEq ιH] (i i' : ιH) :
    cokrigingRestriction ιH ιE i (Sum.inl i') = (1 : Matrix ιH ιH ℝ) i i' := rfl

/-- Evaluation of `cokrigingRestriction` on `Sum.inr e`. -/
@[simp, grind =] lemma cokrigingRestriction_apply_inr [DecidableEq ιH] (i : ιH) (e : ιE) :
    cokrigingRestriction ιH ιE i (Sum.inr e) = 0 := rfl

/-- Action of `cokrigingRestriction` on $u : \iota_H \oplus \iota_E \to \mathbb{R}$. -/
@[simp, grind =] theorem cokrigingRestriction_mulVec [Fintype ιH] [DecidableEq ιH] [Fintype ιE]
    (u : ιH ⊕ ιE → ℝ) : cokrigingRestriction ιH ιE *ᵥ u = fun i ↦ u (Sum.inl i) := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Unit lower-triangular block-congruence matrix
$L(\rho) = \begin{pmatrix} I & 0 \\ -\rho P & I \end{pmatrix}$ decoupling the nested two-fidelity
cokriging Gram matrix into low-fidelity and discrepancy blocks. -/
def cokrigingCongruence (ιH ιE : Type*) [DecidableEq ιH] [DecidableEq ιE] (ρ : ℝ) :
    Matrix ((ιH ⊕ ιE) ⊕ ιH) ((ιH ⊕ ιE) ⊕ ιH) ℝ :=
  Matrix.fromBlocks 1 0 (-ρ • cokrigingRestriction ιH ιE) 1

/-- Unfolding equation for `cokrigingCongruence`. -/
lemma cokrigingCongruence_def (ιH ιE : Type*) [DecidableEq ιH] [DecidableEq ιE] (ρ : ℝ) :
    cokrigingCongruence ιH ιE ρ = Matrix.fromBlocks 1 0 (-ρ • cokrigingRestriction ιH ιE) 1 := rfl

private lemma posDef_fromBlocks_zero {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {A : Matrix n₁ n₁ ℝ} {B : Matrix n₂ n₂ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  let _ := Fintype.ofFinite n₁; let _ := Fintype.ofFinite n₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · ext (i₁ | i₂) (j₁ | j₂)
    exacts [congrFun (congrFun hA.isHermitian i₁) j₁, by simp, by simp,
      congrFun (congrFun hB.isHermitian i₂) j₂]
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hnnA : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) :=
      hA.posSemidef.dotProduct_mulVec_nonneg _
    have hnnB : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) :=
      hB.posSemidef.dotProduct_mulVec_nonneg _
    by_cases hzl : z ∘ Sum.inl = 0
    · have hzr : z ∘ Sum.inr ≠ 0 := fun hzr ↦ hz <| by
        ext (i₁ | i₂); exacts [congrFun hzl i₁, congrFun hzr i₂]
      linarith [show 0 < (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) from hB.dotProduct_mulVec_pos hzr]
    · linarith [show 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) from hA.dotProduct_mulVec_pos hzl]

section CongruenceAlgebra

variable [Fintype ιH] [DecidableEq ιH] [Fintype ιE] [DecidableEq ιE]
  {kL kDelta : X → X → ℝ} {ptsH : ιH → X} {ptsExtra : ιE → X}

/-- Right-inverse identity $L(\rho) L(-\rho) = I$ for `cokrigingCongruence`. -/
@[simp] theorem cokrigingCongruence_mul_neg (ρ : ℝ) :
    cokrigingCongruence ιH ιE ρ * cokrigingCongruence ιH ιE (-ρ) = 1 := by
  simp [cokrigingCongruence_def, Matrix.fromBlocks_multiply]

/-- Left-inverse identity $L(-\rho) L(\rho) = I$ for `cokrigingCongruence`. -/
@[simp] theorem cokrigingCongruence_neg_mul (ρ : ℝ) :
    cokrigingCongruence ιH ιE (-ρ) * cokrigingCongruence ιH ιE ρ = 1 := by
  simp [cokrigingCongruence_def, Matrix.fromBlocks_multiply]

/-- Invertibility (`IsUnit`) of `cokrigingCongruence` for every $\rho \in \mathbb{R}$. -/
theorem isUnit_cokrigingCongruence (ρ : ℝ) : IsUnit (cokrigingCongruence ιH ιE ρ) :=
  ⟨⟨cokrigingCongruence ιH ιE ρ, cokrigingCongruence ιH ιE (-ρ),
    cokrigingCongruence_mul_neg ρ, cokrigingCongruence_neg_mul ρ⟩, rfl⟩

/-- Block decomposition $K_{\mathrm{joint}} = L(-\rho) \mathrm{diag}(K_L, K_\Delta) L(-\rho)^\top$.
-/
theorem kernelGram_twoFidelityKernel_eq_congruence
    (kL kDelta : X → X → ℝ) (ρ : ℝ) (ptsH : ιH → X) (ptsExtra : ιE → X) :
    kernelGram (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) =
      cokrigingCongruence ιH ιE (-ρ) *
        Matrix.fromBlocks (kernelGram kL (Sum.elim ptsH ptsExtra)) 0 0 (kernelGram kDelta ptsH) *
        (cokrigingCongruence ιH ιE (-ρ))ᵀ := by
  let KL := kernelGram kL (Sum.elim ptsH ptsExtra); let KDelta := kernelGram kDelta ptsH
  let P := cokrigingRestriction ιH ιE
  have hPKL : P * KL = Matrix.of fun i j ↦ kL (ptsH i) (Sum.elim ptsH ptsExtra j) := by
    ext i j; simp [P, KL, Matrix.mul_apply, Matrix.one_apply]
  have hKLPT : KL * Pᵀ = Matrix.of fun j i ↦ kL (Sum.elim ptsH ptsExtra j) (ptsH i) := by
    ext j i; simp [P, KL, Matrix.mul_apply, Matrix.one_apply]
  have hPKLPT : P * KL * Pᵀ = kernelGram kL ptsH := by
    ext i i'; rw [Matrix.mul_assoc, hKLPT]; simp [P, Matrix.mul_apply, Matrix.one_apply]
  rw [cokrigingCongruence_def, neg_neg, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq]
  change kernelGram (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) =
    Matrix.fromBlocks KL (ρ • (KL * Pᵀ)) (ρ • (P * KL)) (ρ ^ 2 • (P * KL * Pᵀ) + KDelta)
  rw [hPKLPT, hPKL, hKLPT]; ext (j | i) (j' | i') <;> simp [KL, KDelta]

/-- Exact block-diagonalization $L(\rho) K_{\mathrm{joint}} L(\rho)^\top = \mathrm{diag}(K_L,
K_\Delta)$. -/
theorem cokrigingCongruence_mul_kernelGram_mul_transpose
    (kL kDelta : X → X → ℝ) (ρ : ℝ) (ptsH : ιH → X) (ptsExtra : ιE → X) :
    cokrigingCongruence ιH ιE ρ *
        kernelGram (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) *
        (cokrigingCongruence ιH ιE ρ)ᵀ =
      Matrix.fromBlocks (kernelGram kL (Sum.elim ptsH ptsExtra)) 0 0 (kernelGram kDelta ptsH) := by
  have hPT : (cokrigingCongruence ιH ιE (-ρ))ᵀ * (cokrigingCongruence ιH ιE ρ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, cokrigingCongruence_mul_neg, Matrix.transpose_one]
  rw [kernelGram_twoFidelityKernel_eq_congruence]; simp only [Matrix.mul_assoc, hPT, Matrix.mul_one]
  rw [← Matrix.mul_assoc, cokrigingCongruence_mul_neg, Matrix.one_mul]

/-- Explicit block-factored inverse $K_{\mathrm{joint}}^{-1} = L(\rho)^\top \mathrm{diag}(K_L^{-1},
K_\Delta^{-1}) L(\rho)$. -/
theorem kernelGram_twoFidelityKernel_inv (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) :
    (kernelGram (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra))⁻¹ =
      (cokrigingCongruence ιH ιE ρ)ᵀ *
        Matrix.fromBlocks (kernelGram kL (Sum.elim ptsH ptsExtra))⁻¹ 0 0
          (kernelGram kDelta ptsH)⁻¹ * cokrigingCongruence ιH ιE ρ := by
  let KL := kernelGram kL (Sum.elim ptsH ptsExtra); let KDelta := kernelGram kDelta ptsH
  have hD_mul : Matrix.fromBlocks KL 0 0 KDelta * Matrix.fromBlocks KL⁻¹ 0 0 KDelta⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [KL, KDelta, Matrix.mul_nonsing_inv _
      hKL.det_pos.ne'.isUnit, Matrix.mul_nonsing_inv _ hKDelta.det_pos.ne'.isUnit]
  have hUT_LT : (cokrigingCongruence ιH ιE (-ρ))ᵀ * (cokrigingCongruence ιH ιE ρ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, cokrigingCongruence_mul_neg, Matrix.transpose_one]
  refine Matrix.inv_eq_right_inv ?_; rw [kernelGram_twoFidelityKernel_eq_congruence]
  have hmid : (cokrigingCongruence ιH ιE (-ρ))ᵀ * ((cokrigingCongruence ιH ιE ρ)ᵀ *
      (Matrix.fromBlocks KL⁻¹ 0 0 KDelta⁻¹ * cokrigingCongruence ιH ιE ρ)) =
      Matrix.fromBlocks KL⁻¹ 0 0 KDelta⁻¹ * cokrigingCongruence ιH ιE ρ := by
    rw [← Matrix.mul_assoc, hUT_LT, Matrix.one_mul]
  simp only [Matrix.mul_assoc]; rw [hmid, ← Matrix.mul_assoc (Matrix.fromBlocks KL _ _ _), hD_mul,
    Matrix.one_mul, cokrigingCongruence_neg_mul]

private lemma dotProduct_kernelGram_twoFidelityKernel_inv_mulVec (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) (u w : (ιH ⊕ ιE) ⊕ ιH → ℝ) :
    u ⬝ᵥ ((kernelGram (twoFidelityKernel kL kDelta ρ)
        (twoFidelitySampleMap ptsH ptsExtra))⁻¹ *ᵥ w) =
      (cokrigingCongruence ιH ιE ρ *ᵥ u) ⬝ᵥ
        (Matrix.fromBlocks (kernelGram kL (Sum.elim ptsH ptsExtra))⁻¹ 0 0
          (kernelGram kDelta ptsH)⁻¹ *ᵥ (cokrigingCongruence ιH ιE ρ *ᵥ w)) := by
  rw [kernelGram_twoFidelityKernel_inv ρ hKL hKDelta, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

private lemma cokrigingCongruence_mulVec_crossVec_true
    (kL kDelta : X → X → ℝ) (ρ : ℝ) (ptsH : ιH → X) (ptsExtra : ιE → X) (x : X) :
    cokrigingCongruence ιH ιE ρ *ᵥ kernelCrossVec (twoFidelityKernel kL kDelta ρ)
        (twoFidelitySampleMap ptsH ptsExtra) (true, x) =
      Sum.elim (ρ • kernelCrossVec kL (Sum.elim ptsH ptsExtra) x)
        (kernelCrossVec kDelta ptsH x) := by
  ext (j | i) <;> simp [cokrigingCongruence_def, cokrigingRestriction_def, Matrix.mulVec,
    dotProduct, Matrix.one_apply]; ring

private lemma cokrigingCongruence_mulVec_sumElim (ρ : ℝ) (yL : ιH ⊕ ιE → ℝ) (yH : ιH → ℝ) :
    cokrigingCongruence ιH ιE ρ *ᵥ Sum.elim yL yH =
      Sum.elim yL (fun i ↦ yH i - ρ * yL (Sum.inl i)) := by
  ext (j | i) <;> simp [cokrigingCongruence_def, cokrigingRestriction_def, Matrix.mulVec,
    dotProduct, Matrix.one_apply]; ring

/-- Cokriging posterior mean decoupling at the high-fidelity level (`true`). -/
theorem gpPosteriorMean_twoFidelityKernel_true (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) (yL : ιH ⊕ ιE → ℝ) (yH : ιH → ℝ) (x : X) :
    gpPosteriorMean (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) 0
        (Sum.elim yL yH) (true, x) =
      ρ * gpPosteriorMean kL (Sum.elim ptsH ptsExtra) 0 yL x +
        gpPosteriorMean kDelta ptsH 0 (fun i ↦ yH i - ρ * yL (Sum.inl i)) x := by
  simp_rw [gpPosteriorMean_def, gpNoisyCov_zero]
  rw [dotProduct_kernelGram_twoFidelityKernel_inv_mulVec ρ hKL hKDelta,
    cokrigingCongruence_mulVec_crossVec_true, cokrigingCongruence_mulVec_sumElim,
    Matrix.fromBlocks_mulVec]; simp [Matrix.dotProduct_block, smul_dotProduct, smul_eq_mul]

/-- Cokriging posterior covariance decoupling at the high-fidelity level (`true`). -/
theorem gpPosteriorCov_twoFidelityKernel_true (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) (x x' : X) :
    gpPosteriorCov (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) 0
        (true, x) (true, x') =
      ρ ^ 2 * gpPosteriorCov kL (Sum.elim ptsH ptsExtra) 0 x x' +
        gpPosteriorCov kDelta ptsH 0 x x' := by
  simp_rw [gpPosteriorCov_def, gpNoisyCov_zero]
  rw [twoFidelityKernel_true_true, dotProduct_kernelGram_twoFidelityKernel_inv_mulVec ρ hKL hKDelta,
    cokrigingCongruence_mulVec_crossVec_true, cokrigingCongruence_mulVec_crossVec_true,
    Matrix.fromBlocks_mulVec]
  simp only [Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero, Matrix.mulVec_smul, smul_zero, zero_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]; ring

/-- Cokriging posterior variance decoupling at the high-fidelity level (`true`). -/
theorem gpPosteriorVar_twoFidelityKernel_true (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) (x : X) :
    gpPosteriorVar (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) 0
        (true, x) =
      ρ ^ 2 * gpPosteriorVar kL (Sum.elim ptsH ptsExtra) 0 x + gpPosteriorVar kDelta ptsH 0 x := by
  simp_rw [gpPosteriorVar_def]; exact gpPosteriorCov_twoFidelityKernel_true ρ hKL hKDelta x x

/-- Variance reduction from extra low-fidelity samples `ptsExtra : ιE → X`. -/
theorem gpPosteriorVar_twoFidelityKernel_le_empty_extra (ρ : ℝ)
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) (x : X) :
    gpPosteriorVar (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) 0
        (true, x) ≤
      gpPosteriorVar (twoFidelityKernel kL kDelta ρ)
        (twoFidelitySampleMap ptsH Empty.elim) 0 (true, x) := by
  let emb : (ιH ⊕ Empty) → (ιH ⊕ ιE) := Sum.map id Empty.elim
  have hemb : Function.Injective emb := .sumMap Function.injective_id fun e ↦ e.elim
  have hcomp : Sum.elim ptsH ptsExtra ∘ emb = Sum.elim ptsH Empty.elim := by
    ext (i | e); exacts [rfl, Empty.elim e]
  have hKL₀ : (kernelGram kL (Sum.elim ptsH Empty.elim)).PosDef := by
    rw [← hcomp, ← kernelGram_submatrix]; exact hKL.submatrix hemb
  rw [gpPosteriorVar_twoFidelityKernel_true ρ hKL hKDelta x,
    gpPosteriorVar_twoFidelityKernel_true ρ hKL₀ hKDelta x, ← hcomp]
  linarith [mul_le_mul_of_nonneg_left (gpPosteriorVar_comp_le_of_injective_of_posDef hemb
    (posDef_gpNoisyCov_zero_of_posDef hKL) x) (sq_nonneg ρ)]
end CongruenceAlgebra

/-- Positive definiteness of the joint nested two-fidelity Gram matrix. -/
theorem posDef_kernelGram_twoFidelityKernel [Finite ιH] [Finite ιE]
    {kL kDelta : X → X → ℝ} (ρ : ℝ) {ptsH : ιH → X} {ptsExtra : ιE → X}
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) :
    (kernelGram (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra)).PosDef := by
  classical
  let _ := Fintype.ofFinite ιH; let _ := Fintype.ofFinite ιE
  have hstar : star (cokrigingCongruence ιH ιE (-ρ)) = (cokrigingCongruence ιH ιE (-ρ))ᵀ := rfl
  rw [kernelGram_twoFidelityKernel_eq_congruence, ← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (isUnit_cokrigingCongruence (-ρ))).mpr (posDef_fromBlocks_zero hKL hKDelta)

/-- Schur-complement positive-semidefiniteness of the joint two-fidelity cokriging posterior
covariance kernel. -/
theorem isPosSemidefKernel_gpPosteriorCov_twoFidelityKernel
    [Fintype ιH] [DecidableEq ιH] [Fintype ιE] [DecidableEq ιE]
    {kL kDelta : X → X → ℝ} (hkL : IsPosSemidefKernel kL) (hkDelta : IsPosSemidefKernel kDelta)
    (ρ : ℝ) {ptsH : ιH → X} {ptsExtra : ιE → X}
    (hKL : (kernelGram kL (Sum.elim ptsH ptsExtra)).PosDef)
    (hKDelta : (kernelGram kDelta ptsH).PosDef) :
    IsPosSemidefKernel
      (gpPosteriorCov (twoFidelityKernel kL kDelta ρ) (twoFidelitySampleMap ptsH ptsExtra) 0) :=
  isPosSemidefKernel_gpPosteriorCov_of_posDef (isPosSemidefKernel_twoFidelityKernel hkL hkDelta ρ)
    (posDef_gpNoisyCov_zero_of_posDef (posDef_kernelGram_twoFidelityKernel ρ hKL hKDelta))

end TwoFidelityCokriging

/-! ## Section 4: Two-Fidelity CMFBO Iteration and Trajectory Invariants -/

section CMFBOIteration

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

private lemma continuous_sum_aux {Y ι : Type*} [TopologicalSpace Y] (s : Finset ι)
    {f : ι → Y → ℝ} : (∀ i ∈ s, Continuous (f i)) → Continuous fun y ↦ ∑ i ∈ s, f i y := by
  classical
  refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) fun a s has ih hf ↦ by
    simp_rw [Finset.sum_insert has]; exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma continuous_prod_aux {Y ι : Type*} [TopologicalSpace Y] (s : Finset ι)
    {f : ι → Y → ℝ} : (∀ i ∈ s, Continuous (f i)) → Continuous fun y ↦ ∏ i ∈ s, f i y := by
  classical
  refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) fun a s has ih hf ↦ by
    simp_rw [Finset.prod_insert has]; exact (hf a (by simp)).mul (ih fun i hi ↦ hf i (by simp [hi]))

private lemma continuous_expectedImprovement_comp {Y : Type*} [TopologicalSpace Y] (yTarget : ℝ)
    {μf σf : Y → ℝ} (hμf : Continuous μf) (hσf : Continuous σf) (hσf_nn : ∀ y, 0 ≤ σf y) :
    Continuous fun y ↦ expectedImprovement yTarget (μf y) (σf y) := by
  convert (continuous_expectedImprovement_max_zero yTarget).comp (hμf.prodMk hσf) using 1
  ext y; simp [max_eq_left (hσf_nn y)]

/-- Continuity of `aeci` when $\mu_f$, $\sigma_f \ge 0$, $\mu_c$, and $\sigma_c \neq 0$ vary
continuously. -/
theorem continuous_aeci_comp {Y : Type*} [TopologicalSpace Y] {m : ℕ}
    (β yPlus yRef : ℝ) (cRef : Fin m → ℝ) (α : ℝ) {μf σf : Y → ℝ} {μc σc : Fin m → Y → ℝ}
    (hμf : Continuous μf) (hσf : Continuous σf) (hσf_nn : ∀ y, 0 ≤ σf y)
    (hμc : ∀ j, Continuous (μc j)) (hσc : ∀ j, Continuous (σc j)) (hσc_ne : ∀ j y, σc j y ≠ 0) :
    Continuous fun y ↦
      aeci β yPlus yRef cRef α (μf y) (σf y) (fun j ↦ μc j y) (fun j ↦ σc j y) := by
  have hpof : Continuous fun y ↦ probOfFeasibility (fun j ↦ μc j y) (fun j ↦ σc j y) := by
    simp_rw [probOfFeasibility_def]; exact continuous_prod_aux Finset.univ fun j _ ↦
      continuous_cdf_gaussianReal_zero_one.comp ((hμc j).div (hσc j) (hσc_ne j))
  have hz : ∀ j : Fin m, Continuous fun y ↦ emiConstraintZ (μc j y) (σc j y) := fun j ↦ by
    simp_rw [emiConstraintZ_def]; exact (hμc j).neg.div (hσc j) (hσc_ne j)
  have hemi : Continuous fun y ↦ emi yRef cRef α (μf y) (σf y) (fun j ↦ μc j y)
      (fun j ↦ σc j y) := by
    simp_rw [emi_def]; refine ((continuous_expectedImprovement_comp yRef hμf hσf hσf_nn).add
      continuous_const).add (continuous_const.mul (continuous_sum_aux Finset.univ fun j _ ↦ ?_))
    exact ((hμc j).mul (continuous_cdf_gaussianReal_zero_one.comp (hz j))).sub
      ((hσc j).mul (continuous_gaussianPDFReal_zero_one.comp (hz j)))
  simp_rw [aeci_def, eci_def]; exact (continuous_const.mul (hpof.mul
    (continuous_expectedImprovement_comp yPlus hμf hσf hσf_nn))).add (continuous_const.mul hemi)

/-- Continuity of `cucbMin` when $\mu_f$, $\sigma_f$, $\mu_c$, and $\sigma_c \neq 0$ vary
continuously. -/
theorem continuous_cucbMin_comp {Y : Type*} [TopologicalSpace Y] {m : ℕ} (α β : ℝ)
    {μf σf : Y → ℝ} {μc σc : Fin m → Y → ℝ} (hμf : Continuous μf) (hσf : Continuous σf)
    (hμc : ∀ j, Continuous (μc j)) (hσc : ∀ j, Continuous (σc j)) (hσc_ne : ∀ j y, σc j y ≠ 0) :
    Continuous fun y ↦ cucbMin α β (μf y) (σf y) (fun j ↦ μc j y) (fun j ↦ σc j y) := by
  have hev : ∀ j : Fin m, Continuous fun y ↦ expectedViolation (μc j y) (σc j y) := fun j ↦ by
    have hz : Continuous fun y ↦ emiConstraintZ (μc j y) (σc j y) := by
      simp_rw [emiConstraintZ_def]; exact (hμc j).neg.div (hσc j) (hσc_ne j)
    simp_rw [expectedViolation_def]
    exact ((hμc j).neg.mul (continuous_cdf_gaussianReal_zero_one.comp hz)).add
      ((hσc j).mul (continuous_gaussianPDFReal_zero_one.comp hz))
  simp_rw [cucbMin_def]; exact (hμf.add (continuous_const.mul
    (continuous_sum_aux Finset.univ fun j _ ↦ hev j))).neg.add (continuous_const.mul
      (hσf.add (continuous_const.mul (continuous_sum_aux Finset.univ fun j _ ↦ hσc j))))

/-- Algorithmic state of two-fidelity constrained multi-fidelity Bayesian optimization. -/
@[ext]
structure CMFBOState (X : Type*) where
  /-- Accumulated high-fidelity evaluation sites $x_{1:t}^h$. -/
  samplesH : List X
  /-- Accumulated low-fidelity evaluation sites $x_{1:t}^\ell$. -/
  samplesL : List X
  /-- Current $\ell_1$ merit penalty parameter $\alpha_t$. -/
  α : ℝ

/-- One inner low-fidelity acquisition transition on $C$. -/
def IsLowFidelityStep {X : Type*} (C : Set X) (acqL : List X → List X → ℝ → X → ℝ)
    (st st' : CMFBOState X) : Prop :=
  ∃ xL ∈ C, IsMaxOn (acqL st.samplesH st.samplesL st.α) C xL ∧
    st' = { st with samplesL := st.samplesL ++ [xL] }

/-- Unfolding equation for `IsLowFidelityStep`. -/
lemma isLowFidelityStep_def {X : Type*} (C : Set X) (acqL : List X → List X → ℝ → X → ℝ)
    (st st' : CMFBOState X) : IsLowFidelityStep C acqL st st' =
      (∃ xL ∈ C, IsMaxOn (acqL st.samplesH st.samplesL st.α) C xL ∧
        st' = { st with samplesL := st.samplesL ++ [xL] }) := rfl

/-- Characterization of `IsLowFidelityStep`. -/
@[simp, grind =] theorem isLowFidelityStep_iff {X : Type*} (C : Set X)
    (acqL : List X → List X → ℝ → X → ℝ) (st st' : CMFBOState X) :
    IsLowFidelityStep C acqL st st' ↔ ∃ xL ∈ C, IsMaxOn (acqL st.samplesH st.samplesL st.α) C xL ∧
      st' = { st with samplesL := st.samplesL ++ [xL] } := Iff.rfl

/-- Sequential chain of $n$ inner low-fidelity acquisition steps. -/
inductive IsLowFidelityChain {X : Type*} (C : Set X) (acqL : List X → List X → ℝ → X → ℝ) :
    ℕ → CMFBOState X → CMFBOState X → Prop
  | zero (st : CMFBOState X) : IsLowFidelityChain C acqL 0 st st
  | succ {n : ℕ} {st₁ st₂ st₃ : CMFBOState X} : IsLowFidelityStep C acqL st₁ st₂ →
      IsLowFidelityChain C acqL n st₂ st₃ → IsLowFidelityChain C acqL (n + 1) st₁ st₃

/-- Zero-step characterization of `IsLowFidelityChain`. -/
@[simp, grind =] theorem isLowFidelityChain_zero_iff {X : Type*} (C : Set X)
    (acqL : List X → List X → ℝ → X → ℝ) (st st' : CMFBOState X) :
    IsLowFidelityChain C acqL 0 st st' ↔ st' = st :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; exact .zero _⟩

/-- Sample index minimizing `observedMerit y cObs α` across $t > 0$ observations. -/
noncomputable def bestMeritIndex {t m : ℕ} (ht : 0 < t) (y : Fin t → ℝ) (cObs : Fin t → Fin m → ℝ)
    (α : ℝ) : Fin t := (exists_eq_bestObserved ht (observedMerit y cObs α)).choose

/-- Unfolding equation for `bestMeritIndex`. -/
lemma bestMeritIndex_def {t m : ℕ} (ht : 0 < t) (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (α : ℝ) :
    bestMeritIndex ht y cObs α = (exists_eq_bestObserved ht (observedMerit y cObs α)).choose := rfl

/-- `bestMeritIndex` minimizes `observedMerit y cObs α` across all $i \in \mathrm{Fin}\,t$. -/
theorem bestMeritIndex_le {t m : ℕ} (ht : 0 < t) (y : Fin t → ℝ)
    (cObs : Fin t → Fin m → ℝ) (α : ℝ) (i : Fin t) :
    observedMerit y cObs α (bestMeritIndex ht y cObs α) ≤ observedMerit y cObs α i :=
  (exists_eq_bestObserved ht (observedMerit y cObs α)).choose_spec.trans_le
    (bestObserved_le ht (observedMerit y cObs α) i)

/-- One outer iteration of two-fidelity CMFBO with $N_\ell$ additional low-fidelity evaluations,
updating the penalty parameter via a minimum-merit sample over the updated high-fidelity list. -/
def IsCMFBOStep {X : Type*} {m : ℕ} (C : Set X) (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ)
    (N_ℓ : ℕ) (acqH acqL : List X → List X → ℝ → X → ℝ) (st st' : CMFBOState X) : Prop :=
  ∃ xH ∈ C, IsMaxOn (acqH st.samplesH st.samplesL st.α) C xH ∧ ∃ xRef ∈ st.samplesH ++ [xH],
    (∀ z ∈ st.samplesH ++ [xH], meritFunction fH cH st.α xRef ≤ meritFunction fH cH st.α z) ∧
    IsLowFidelityChain C acqL N_ℓ ⟨st.samplesH ++ [xH], st.samplesL ++ [xH],
      penaltyUpdate (fun j ↦ cH j xRef) cAlpha st.α⟩ st'

/-- Unfolding equation for `IsCMFBOStep`. -/
lemma isCMFBOStep_def {X : Type*} {m : ℕ} (C : Set X) (fH : X → ℝ) (cH : Fin m → X → ℝ)
    (cAlpha : ℝ) (N_ℓ : ℕ) (acqH acqL : List X → List X → ℝ → X → ℝ) (st st' : CMFBOState X) :
    IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st' =
      (∃ xH ∈ C, IsMaxOn (acqH st.samplesH st.samplesL st.α) C xH ∧ ∃ xRef ∈ st.samplesH ++ [xH],
        (∀ z ∈ st.samplesH ++ [xH], meritFunction fH cH st.α xRef ≤ meritFunction fH cH st.α z) ∧
        IsLowFidelityChain C acqL N_ℓ ⟨st.samplesH ++ [xH], st.samplesL ++ [xH],
          penaltyUpdate (fun j ↦ cH j xRef) cAlpha st.α⟩ st') := rfl

/-- Equivalence characterization of `IsCMFBOStep`. -/
@[simp, grind =] theorem isCMFBOStep_iff {X : Type*} {m : ℕ} (C : Set X) (fH : X → ℝ)
    (cH : Fin m → X → ℝ) (cAlpha : ℝ) (N_ℓ : ℕ) (acqH acqL : List X → List X → ℝ → X → ℝ)
    (st st' : CMFBOState X) : IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st' ↔
      ∃ xH ∈ C, IsMaxOn (acqH st.samplesH st.samplesL st.α) C xH ∧ ∃ xRef ∈ st.samplesH ++ [xH],
        (∀ z ∈ st.samplesH ++ [xH], meritFunction fH cH st.α xRef ≤ meritFunction fH cH st.α z) ∧
        IsLowFidelityChain C acqL N_ℓ ⟨st.samplesH ++ [xH], st.samplesL ++ [xH],
          penaltyUpdate (fun j ↦ cH j xRef) cAlpha st.α⟩ st' := Iff.rfl

/-- Multi-step CMFBO trajectory of length $k \in \mathbb{N}$ from `st₀` to `st_k`. -/
inductive IsCMFBOTrajectory {X : Type*} {m : ℕ} (C : Set X) (fH : X → ℝ) (cH : Fin m → X → ℝ)
    (cAlpha : ℝ) (N_ℓ : ℕ) (acqH acqL : List X → List X → ℝ → X → ℝ) :
    ℕ → CMFBOState X → CMFBOState X → Prop
  | zero (st : CMFBOState X) : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL 0 st st
  | succ {k : ℕ} {st₀ st_k st_next : CMFBOState X} :
      IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k →
      IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st_k st_next →
      IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL (k + 1) st₀ st_next

/-- Maximizer selector on a nonempty domain $C \subseteq X$. -/
noncomputable def selectMaximizerOn {X : Type*} (C : Set X) (hC : C.Nonempty) (f : X → ℝ) : X :=
  @dite X (∃ x ∈ C, IsMaxOn f C x) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ hC.some

private lemma selectMaximizerOn_mem {X : Type*} {C : Set X} (hC : C.Nonempty) (f : X → ℝ) :
    selectMaximizerOn C hC f ∈ C := by
  classical dsimp only [selectMaximizerOn]; split_ifs with h; exacts [h.choose_spec.1, hC.some_mem]

private lemma isMaxOn_selectMaximizerOn {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_comp : IsCompact C) (hC : C.Nonempty) {f : X → ℝ} (hf : ContinuousOn f C) :
    IsMaxOn f C (selectMaximizerOn C hC f) := by
  classical have hex := hC_comp.exists_isMaxOn hC hf
  dsimp only [selectMaximizerOn]; rw [dite_eq_left hex]; exact hex.choose_spec.2

/-- Functional inner low-fidelity loop executing $n$ sequential acquisition-maximization steps. -/
noncomputable def cmfboLowFidelityLoop {X : Type*} (C : Set X) (hC : C.Nonempty)
    (acqL : List X → List X → ℝ → X → ℝ) : ℕ → CMFBOState X → CMFBOState X
  | 0, st => st
  | n + 1, st => cmfboLowFidelityLoop C hC acqL n { st with samplesL := st.samplesL ++
      [selectMaximizerOn C hC (acqL st.samplesH st.samplesL st.α)] }

/-- Functional outer CMFBO transition operator. -/
noncomputable def cmfboStep {X : Type*} {m : ℕ} (C : Set X) (hC : C.Nonempty)
    (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ) (N_ℓ : ℕ)
    (acqH acqL : List X → List X → ℝ → X → ℝ) (st : CMFBOState X) : CMFBOState X :=
  let xH := selectMaximizerOn C hC (acqH st.samplesH st.samplesL st.α)
  let sH' := st.samplesH ++ [xH]
  let iRef := bestMeritIndex (by simp [sH']) (fun i ↦ fH (sH'.get i))
    (fun i j ↦ cH j (sH'.get i)) st.α
  cmfboLowFidelityLoop C hC acqL N_ℓ
    ⟨sH', st.samplesL ++ [xH], penaltyUpdate (fun j ↦ cH j (sH'.get iRef)) cAlpha st.α⟩

/-- Unfolding equation for `cmfboStep`. -/
lemma cmfboStep_def {X : Type*} {m : ℕ} (C : Set X) (hC : C.Nonempty)
    (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ) (N_ℓ : ℕ)
    (acqH acqL : List X → List X → ℝ → X → ℝ) (st : CMFBOState X) :
    cmfboStep C hC fH cH cAlpha N_ℓ acqH acqL st =
      let xH := selectMaximizerOn C hC (acqH st.samplesH st.samplesL st.α)
      let sH' := st.samplesH ++ [xH]
      let iRef := bestMeritIndex (by simp [sH']) (fun i ↦ fH (sH'.get i))
        (fun i j ↦ cH j (sH'.get i)) st.α
      cmfboLowFidelityLoop C hC acqL N_ℓ
        ⟨sH', st.samplesL ++ [xH], penaltyUpdate (fun j ↦ cH j (sH'.get iRef)) cAlpha st.α⟩ := rfl

private lemma cmfboLowFidelityLoop_mem_chain {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_comp : IsCompact C) (hC : C.Nonempty) {acqL : List X → List X → ℝ → X → ℝ}
    (hacqL : ∀ sH sL α, ContinuousOn (acqL sH sL α) C) : ∀ (n : ℕ) (st : CMFBOState X),
      IsLowFidelityChain C acqL n st (cmfboLowFidelityLoop C hC acqL n st)
  | 0, st => .zero st
  | n + 1, st => .succ ⟨_, selectMaximizerOn_mem hC _,
      isMaxOn_selectMaximizerOn hC_comp hC (hacqL st.samplesH st.samplesL st.α), rfl⟩
      (cmfboLowFidelityLoop_mem_chain hC_comp hC hacqL n _)

section TrajectoryInvariants

variable {X : Type*} {m : ℕ} {C : Set X} {fH : X → ℝ} {cH : Fin m → X → ℝ} {cAlpha : ℝ} {N_ℓ : ℕ}
  {acqH acqL : List X → List X → ℝ → X → ℝ}

/-- Whenever $C$ is nonempty compact and `acqH`, `acqL` are continuous on $C$, `cmfboStep`
produces a valid `IsCMFBOStep` transition. -/
theorem cmfboStep_isCMFBOStep [TopologicalSpace X] (hC_comp : IsCompact C) (hC : C.Nonempty)
    (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ) (N_ℓ : ℕ)
    (hacqH : ∀ sH sL α, ContinuousOn (acqH sH sL α) C)
    (hacqL : ∀ sH sL α, ContinuousOn (acqL sH sL α) C) (st : CMFBOState X) :
    IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st (cmfboStep C hC fH cH cAlpha N_ℓ acqH acqL st) := by
  let xH := selectMaximizerOn C hC (acqH st.samplesH st.samplesL st.α)
  let sH' := st.samplesH ++ [xH]
  let iRef := bestMeritIndex (by simp [sH']) (fun i ↦ fH (sH'.get i))
    (fun i j ↦ cH j (sH'.get i)) st.α
  refine ⟨xH, selectMaximizerOn_mem hC _,
    isMaxOn_selectMaximizerOn hC_comp hC (hacqH st.samplesH st.samplesL st.α),
    sH'.get iRef, List.get_mem sH' iRef, fun z hz ↦ ?_,
    cmfboLowFidelityLoop_mem_chain hC_comp hC hacqL N_ℓ _⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  exact bestMeritIndex_le _ (fun j ↦ fH (sH'.get j)) (fun j k ↦ cH k (sH'.get j)) st.α i

/-- Existence of a valid next CMFBO state on nonempty compact $C$ for continuous `acqH`, `acqL`. -/
theorem exists_isCMFBOStep [TopologicalSpace X] (hC_comp : IsCompact C) (hC : C.Nonempty)
    (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ) (N_ℓ : ℕ)
    (hacqH : ∀ sH sL α, ContinuousOn (acqH sH sL α) C)
    (hacqL : ∀ sH sL α, ContinuousOn (acqL sH sL α) C) (st : CMFBOState X) :
    ∃ st', IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st' :=
  ⟨_, cmfboStep_isCMFBOStep hC_comp hC fH cH cAlpha N_ℓ hacqH hacqL st⟩

/-- Iterating `cmfboStep` $k$ times from `st₀` yields a valid $k$-step `IsCMFBOTrajectory`. -/
theorem isCMFBOTrajectory_iterate_cmfboStep [TopologicalSpace X]
    (hC_comp : IsCompact C) (hC : C.Nonempty) (fH : X → ℝ) (cH : Fin m → X → ℝ) (cAlpha : ℝ)
    (N_ℓ : ℕ) (hacqH : ∀ sH sL α, ContinuousOn (acqH sH sL α) C)
    (hacqL : ∀ sH sL α, ContinuousOn (acqL sH sL α) C) (st₀ : CMFBOState X) (k : ℕ) :
    IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀
      ((cmfboStep C hC fH cH cAlpha N_ℓ acqH acqL)^[k] st₀) := by
  induction k with
  | zero => exact .zero st₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact .succ ih (cmfboStep_isCMFBOStep hC_comp hC fH cH cAlpha N_ℓ hacqH hacqL _)

/-- Structural characterization of `IsLowFidelityChain`. -/
theorem IsLowFidelityChain.exists_append {n : ℕ} {st st' : CMFBOState X}
    (h : IsLowFidelityChain C acqL n st st') :
    st'.samplesH = st.samplesH ∧ st'.α = st.α ∧ ∃ extra : List X,
      extra.length = n ∧ (∀ x ∈ extra, x ∈ C) ∧ st'.samplesL = st.samplesL ++ extra := by
  induction h with
  | zero => exact ⟨rfl, rfl, [], rfl, fun _ hx ↦ (List.not_mem_nil hx).elim,
      (List.append_nil _).symm⟩
  | succ hstep _ ih =>
    rcases hstep with ⟨xL, hxL_mem, _, rfl⟩; rcases ih with ⟨hH, hα, extra, hlen, hmem, hL⟩
    exact ⟨hH, hα, xL :: extra, by simp [hlen],
      fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hxL_mem) (hmem x), by simp [hL, List.append_assoc]⟩

/-- Structural decomposition of one `IsCMFBOStep` transition. -/
theorem IsCMFBOStep.exists_added {st st' : CMFBOState X}
    (h : IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st') :
    ∃ (xH xRef : X) (extra : List X), xH ∈ C ∧ xRef ∈ st.samplesH ++ [xH] ∧
      (∀ z ∈ st.samplesH ++ [xH], meritFunction fH cH st.α xRef ≤ meritFunction fH cH st.α z) ∧
      extra.length = N_ℓ ∧ (∀ x ∈ extra, x ∈ C) ∧
      st'.samplesH = st.samplesH ++ [xH] ∧ st'.samplesL = st.samplesL ++ (xH :: extra) ∧
      st'.α = penaltyUpdate (fun j ↦ cH j xRef) cAlpha st.α := by
  rcases h with ⟨xH, hxH_mem, _, xRef, hxRef_mem, hxRef_min, hchain⟩
  rcases hchain.exists_append with ⟨hH, hα, extra, hlen, hmem, hL⟩
  exact ⟨xH, xRef, extra, hxH_mem, hxRef_mem, hxRef_min, hlen, hmem, hH,
    by simpa [List.append_assoc] using hL, hα⟩

/-- Penalty stabilization on `IsCMFBOStep`: whenever `st'.samplesH` contains a feasible sample
with objective value strictly below the merit of every infeasible sample in `st'.samplesH`,
`st'.α = st.α`. -/
theorem IsCMFBOStep.alpha_eq_of_strict_feasible_merit {st st' : CMFBOState X}
    (h : IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st') {xFeas : X}
    (hxFeas_mem : xFeas ∈ st'.samplesH) (hxFeas : IsFeasible cH xFeas)
    (hstrict : ∀ z ∈ st'.samplesH, ¬IsFeasible cH z → fH xFeas < meritFunction fH cH st.α z) :
    st'.α = st.α := by
  rcases h.exists_added with ⟨xH, xRef, _, _, hxRef_mem, hxRef_min, _, _, hH, _, hα_eq⟩
  have hRef_feas : IsFeasible cH xRef := by
    by_contra hinfeas; linarith [meritFunction_of_isFeasible fH cH st.α hxFeas,
      hxRef_min xFeas (hH ▸ hxFeas_mem), hstrict xRef (hH.symm ▸ hxRef_mem) hinfeas]
  rw [hα_eq, penaltyUpdate_of_forall_nonneg hRef_feas]

/-- Penalty stabilization above `penaltyThreshold` on `IsCMFBOStep`: whenever `st'.samplesH`
contains at least one feasible sample and `st.α` exceeds `penaltyThreshold`, `st'.α = st.α`. -/
theorem IsCMFBOStep.alpha_eq_of_gt_penaltyThreshold {st st' : CMFBOState X}
    (h : IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st') (hfeas : (feasibleSampleIndices
      (fun (i : Fin st'.samplesH.length) j ↦ cH j (st'.samplesH.get i))).Nonempty)
    (hα : penaltyThreshold (fun i : Fin st'.samplesH.length ↦ fH (st'.samplesH.get i))
      (fun i j ↦ cH j (st'.samplesH.get i)) hfeas < st.α) : st'.α = st.α := by
  rcases h.exists_added with ⟨xH, xRef, _, _, hxRef_mem, hxRef_min, _, _, hH, _, hα_eq⟩
  obtain ⟨iRef, hiRef⟩ := List.mem_iff_get.mp (hH.symm ▸ hxRef_mem)
  have hRef_feas := isFeasible_of_observedMerit_min_gt_threshold _ _ hfeas hα fun i ↦ by
    change meritFunction fH cH st.α (st'.samplesH.get iRef) ≤
      meritFunction fH cH st.α (st'.samplesH.get i)
    rw [hiRef]; exact hxRef_min (st'.samplesH.get i) (hH ▸ List.get_mem st'.samplesH i)
  rw [hα_eq, ← hiRef, penaltyUpdate_of_forall_nonneg hRef_feas]

/-- One-step sample-set nesting preservation. -/
theorem IsCMFBOStep.samplesH_subset_samplesL {st st' : CMFBOState X}
    (h : IsCMFBOStep C fH cH cAlpha N_ℓ acqH acqL st st') (hsub : st.samplesH ⊆ st.samplesL) :
    st'.samplesH ⊆ st'.samplesL := by
  rcases h.exists_added with ⟨xH, _, extra, _, _, _, _, _, hH, hL, _⟩
  rw [hH, hL]; intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
  · exact List.mem_append_left _ (hsub hx0)
  · rw [List.mem_singleton.mp hx1]; exact List.mem_append_right _ List.mem_cons_self

/-- Trajectory Invariant 1 (Sample-Set Nesting $x_{1:t}^h \subseteq x_{1:t}^\ell$). -/
theorem IsCMFBOTrajectory.samplesH_subset_samplesL {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k)
    (hsub : st₀.samplesH ⊆ st₀.samplesL) : st_k.samplesH ⊆ st_k.samplesL := by
  induction htraj with
  | zero => exact hsub
  | succ _ hstep ih => exact hstep.samplesH_subset_samplesL (ih hsub)

/-- Trajectory Invariant 2a (Added-Sample Domain Membership). -/
theorem IsCMFBOTrajectory.exists_added_mem_domain {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k) :
    ∃ addedH addedL : List X, (∀ x ∈ addedH, x ∈ C) ∧ (∀ x ∈ addedL, x ∈ C) ∧
      st_k.samplesH = st₀.samplesH ++ addedH ∧ st_k.samplesL = st₀.samplesL ++ addedL := by
  induction htraj with
  | zero => exact ⟨[], [], fun _ hx ↦ (List.not_mem_nil hx).elim,
      fun _ hx ↦ (List.not_mem_nil hx).elim, (List.append_nil _).symm, (List.append_nil _).symm⟩
  | succ _ hstep ih =>
    rcases ih with ⟨addH, addL, hmemH, hmemL, hH0, hL0⟩
    rcases hstep.exists_added with ⟨xH, _, extra, hxH, _, _, _, hextra, hH1, hL1, _⟩
    refine ⟨addH ++ [xH], addL ++ (xH :: extra), ?_, ?_,
      by simp [hH1, hH0, List.append_assoc], by simp [hL1, hL0, List.append_assoc]⟩
    · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
      exacts [hmemH x hx0, List.mem_singleton.mp hx1 ▸ hxH]
    · intro x hx; rcases List.mem_append.mp hx with hx0 | hx1
      exacts [hmemL x hx0, (List.mem_cons.mp hx1).elim (· ▸ hxH) (hextra x)]

/-- Trajectory Invariant 2b (Full Sample-List Domain Membership). -/
theorem IsCMFBOTrajectory.samples_mem_domain {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k)
    (hH₀ : ∀ x ∈ st₀.samplesH, x ∈ C) (hL₀ : ∀ x ∈ st₀.samplesL, x ∈ C) :
    (∀ x ∈ st_k.samplesH, x ∈ C) ∧ (∀ x ∈ st_k.samplesL, x ∈ C) := by
  rcases htraj.exists_added_mem_domain with ⟨addH, addL, haddH, haddL, hH, hL⟩
  rw [hH, hL]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_append.mp hx with hx0 | hx1; exacts [hH₀ x hx0, haddH x hx1]
  · rcases List.mem_append.mp hx with hx0 | hx1; exacts [hL₀ x hx0, haddL x hx1]

/-- Trajectory Invariant 3 (Exact Sample-Count Progression). -/
theorem IsCMFBOTrajectory.samples_length {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k) :
    st_k.samplesH.length = st₀.samplesH.length + k ∧
      st_k.samplesL.length = st₀.samplesL.length + k * (1 + N_ℓ) := by
  induction htraj with
  | zero => simp
  | succ _ hstep ih =>
    rcases hstep.exists_added with ⟨xH, _, extra, _, _, _, hlen, _, hH, hL, _⟩
    exact ⟨by simp [hH, ih.1]; omega, by simp [hL, ih.2, hlen]; ring⟩

/-- At $N_\ell = 0$, `samplesL.length` grows by $1$ per outer iteration. -/
theorem IsCMFBOTrajectory.samplesL_length_zero_extra {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha 0 acqH acqL k st₀ st_k) :
    st_k.samplesL.length = st₀.samplesL.length + k := by simpa using htraj.samples_length.2

/-- Positivity and monotonicity of `penaltyUpdate` when $\alpha > 0$ and $c_\alpha > 1$. -/
theorem penaltyUpdate_pos_and_le (cRef : Fin m → ℝ) {cAlpha α : ℝ}
    (hα : 0 < α) (hcAlpha : 1 < cAlpha) :
    0 < penaltyUpdate cRef cAlpha α ∧ α ≤ penaltyUpdate cRef cAlpha α := by
  by_cases hfeas : ∀ j, 0 ≤ cRef j
  · rw [penaltyUpdate_of_forall_nonneg hfeas]; exact ⟨hα, le_rfl⟩
  · rw [penaltyUpdate_of_not_forall_nonneg hfeas]
    exact ⟨mul_pos (zero_lt_one.trans hcAlpha) hα, le_mul_of_one_le_left hα.le hcAlpha.le⟩

/-- Trajectory Invariant 4 (Penalty Positivity and Monotonicity). -/
theorem IsCMFBOTrajectory.alpha_pos_and_mono {k : ℕ} {st₀ st_k : CMFBOState X}
    (htraj : IsCMFBOTrajectory C fH cH cAlpha N_ℓ acqH acqL k st₀ st_k)
    (hα₀ : 0 < st₀.α) (hcAlpha : 1 < cAlpha) : 0 < st_k.α ∧ st₀.α ≤ st_k.α := by
  induction htraj with
  | zero => exact ⟨hα₀, le_rfl⟩
  | succ _ hstep ih =>
    rcases hstep.exists_added with ⟨_, xRef, _, _, _, _, _, _, _, _, hα_eq⟩
    have hprev := ih hα₀; have hupd := penaltyUpdate_pos_and_le (fun j ↦ cH j xRef) hprev.1 hcAlpha
    rw [hα_eq]; exact ⟨hupd.1, hprev.2.trans hupd.2⟩

end TrajectoryInvariants

end CMFBOIteration

/-! ## Section 5: Concrete 2D CMFBO Instantiation on the Euclidean Unit Disk -/

section Concrete2DInstantiation

/-- Closed unit disk $C = \{x \in \mathbb{R}^2 \mid \|x\|_2 \le 1\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def cmfbo2DDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 1}

/-- Unfolding equation for `cmfbo2DDomain`. -/
lemma cmfbo2DDomain_def : cmfbo2DDomain = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} := rfl

/-- Membership characterization for `cmfbo2DDomain`. -/
@[simp, grind =] lemma mem_cmfbo2DDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cmfbo2DDomain ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- Compactness of `cmfbo2DDomain`. -/
theorem isCompact_cmfbo2DDomain : IsCompact cmfbo2DDomain := by
  convert isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 using 1
  ext x; simp [cmfbo2DDomain_def, Metric.mem_closedBall, dist_zero_right]

/-- Nonemptiness of `cmfbo2DDomain`. -/
theorem nonempty_cmfbo2DDomain : cmfbo2DDomain.Nonempty := ⟨0, by simp⟩

/-- Benchmark high-fidelity objective $f^h(x) = \|x - (1/2, 0)\|_2^2$ on $\mathbb{R}^2$. -/
noncomputable def cmfbo2DObjH (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖ ^ 2

/-- Unfolding equation for `cmfbo2DObjH`. -/
lemma cmfbo2DObjH_def (x : EuclideanSpace ℝ (Fin 2)) :
    cmfbo2DObjH x = ‖x - WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖ ^ 2 := rfl

/-- Benchmark high-fidelity constraint $c_0^h(x) = x_1 \ge 0$ (`Fin 1`). -/
def cmfbo2DConsH : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x.ofLp 0

/-- Unfolding equation for `cmfbo2DConsH`. -/
lemma cmfbo2DConsH_def (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cmfbo2DConsH j x = x.ofLp 0 := rfl

/-- Infeasible initial point $x_0 = (-1/2, 0) \in C$ violating $c_0^h(x_0) = -1/2 < 0$. -/
noncomputable def cmfbo2DInitPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 / 2 : ℝ), 0]

/-- Unfolding equation for `cmfbo2DInitPt`. -/
lemma cmfbo2DInitPt_def : cmfbo2DInitPt = WithLp.toLp 2 ![(-1 / 2 : ℝ), 0] := rfl

/-- Initial CMFBO state on $\mathbb{R}^2$ with a single co-located infeasible sample `cmfbo2DInitPt`
and unit initial penalty $\alpha_0 = 1$. -/
noncomputable def cmfbo2DInitState : CMFBOState (EuclideanSpace ℝ (Fin 2)) :=
  ⟨[cmfbo2DInitPt], [cmfbo2DInitPt], 1⟩

/-- Unfolding equation for `cmfbo2DInitState`. -/
lemma cmfbo2DInitState_def : cmfbo2DInitState = ⟨[cmfbo2DInitPt], [cmfbo2DInitPt], 1⟩ := rfl

/-- Two-fidelity SE covariance kernel on `Bool × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cmfbo2DKernel :
    (Bool × EuclideanSpace ℝ (Fin 2)) → (Bool × EuclideanSpace ℝ (Fin 2)) → ℝ :=
  twoFidelityKernel (seKernel 1) (seKernel (1 / 2)) (4 / 5)

/-- Unfolding equation for `cmfbo2DKernel`. -/
lemma cmfbo2DKernel_def :
    cmfbo2DKernel = twoFidelityKernel (seKernel 1) (seKernel (1 / 2)) (4 / 5) := rfl

private lemma cmfbo2DKernel_continuous_and_std_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → Bool × EuclideanSpace ℝ (Fin 2)) (y : ι → ℝ) (b : Bool) :
    (Continuous fun x ↦ gpPosteriorMean cmfbo2DKernel pts (1 / 2) y (b, x)) ∧
    (Continuous fun x ↦ gpPosteriorStd cmfbo2DKernel pts (1 / 2) (b, x)) ∧
    (∀ x, gpPosteriorStd cmfbo2DKernel pts (1 / 2) (b, x) ≠ 0) := by
  have hkC := continuous_twoFidelityKernel (continuous_seKernel (n := 2) 1)
    (continuous_seKernel (n := 2) (1 / 2)) (4 / 5)
  have hkP := isPosSemidefKernel_twoFidelityKernel
    (isPosSemidefKernel_seKernel (n := 2) (θ := 1) one_ne_zero)
    (isPosSemidefKernel_seKernel (n := 2) (θ := 1 / 2) (by norm_num)) (4 / 5)
  refine ⟨(continuous_gpPosteriorMean hkC pts (1 / 2) y).comp (continuous_const.prodMk
    continuous_id), (continuous_gpPosteriorStd hkC pts (1 / 2)).comp
      (continuous_const.prodMk continuous_id), fun x ↦ ?_⟩
  rw [gpPosteriorStd_def]; exact (Real.sqrt_pos.mpr
    (gpPosteriorVar_pos hkP pts (by norm_num) (by cases b <;> simp; norm_num))).ne'

/-- Two-fidelity SE-kernel AECI high-fidelity acquisition function on $\mathbb{R}^2$. -/
noncomputable def cmfbo2DAcqH (sH sL : List (EuclideanSpace ℝ (Fin 2))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let pts := Sum.elim (fun j : Fin sL.length ↦ (false, sL.get j))
    (fun i : Fin sH.length ↦ (true, sH.get i))
  let yObsH : Fin sH.length → ℝ := fun i ↦ cmfbo2DObjH (sH.get i)
  let yObj := Sum.elim
    (fun j ↦ (4 / 5 : ℝ) * cmfbo2DObjH (sL.get j) + (1 / 10 : ℝ) * (sL.get j).ofLp 1) yObsH
  let cObsH : Fin sH.length → Fin 1 → ℝ := fun i j ↦ cmfbo2DConsH j (sH.get i)
  let yCons := Sum.elim (fun j ↦ (sL.get j).ofLp 0 + 1 / 10) (fun i ↦ cObsH i 0)
  let feas := feasibleSampleIndices cObsH
  let yPlus : ℝ := if h : feas.Nonempty then bestFeasibleObserved yObsH cObsH h else 0
  let yRef : ℝ := if hsH : 0 < sH.length then yObsH (bestMeritIndex hsH yObsH cObsH α) else 0
  let cRef := if hsH : 0 < sH.length then cObsH (bestMeritIndex hsH yObsH cObsH α) else 0
  aeci (aeciBetaRule feas.card 2) yPlus yRef cRef α
    (gpPosteriorMean cmfbo2DKernel pts (1 / 2) yObj (true, x))
    (gpPosteriorStd cmfbo2DKernel pts (1 / 2) (true, x))
    (fun _ : Fin 1 ↦ gpPosteriorMean cmfbo2DKernel pts (1 / 2) yCons (true, x))
    (fun _ : Fin 1 ↦ gpPosteriorStd cmfbo2DKernel pts (1 / 2) (true, x))

/-- Two-fidelity SE-kernel `cucbMin` low-fidelity acquisition function on $\mathbb{R}^2$. -/
noncomputable def cmfbo2DAcqL (sH sL : List (EuclideanSpace ℝ (Fin 2))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let pts := Sum.elim (fun j : Fin sL.length ↦ (false, sL.get j))
    (fun i : Fin sH.length ↦ (true, sH.get i))
  let yObj := Sum.elim
    (fun j ↦ (4 / 5 : ℝ) * cmfbo2DObjH (sL.get j) + (1 / 10 : ℝ) * (sL.get j).ofLp 1)
    (fun i ↦ cmfbo2DObjH (sH.get i))
  let yCons := Sum.elim (fun j ↦ (sL.get j).ofLp 0 + 1 / 10) (fun i ↦ cmfbo2DConsH 0 (sH.get i))
  cucbMin α 4 (gpPosteriorMean cmfbo2DKernel pts (1 / 2) yObj (false, x))
    (gpPosteriorStd cmfbo2DKernel pts (1 / 2) (false, x))
    (fun _ : Fin 1 ↦ gpPosteriorMean cmfbo2DKernel pts (1 / 2) yCons (false, x))
    (fun _ : Fin 1 ↦ gpPosteriorStd cmfbo2DKernel pts (1 / 2) (false, x))

/-- Continuity of `cmfbo2DAcqH sH sL α` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_cmfbo2DAcqH (sH sL : List (EuclideanSpace ℝ (Fin 2))) (α : ℝ) :
    Continuous (cmfbo2DAcqH sH sL α) := by
  let pts := Sum.elim (fun j : Fin sL.length ↦ (false, sL.get j))
    (fun i : Fin sH.length ↦ (true, sH.get i))
  obtain ⟨hμf, hσf, _⟩ := cmfbo2DKernel_continuous_and_std_ne_zero pts _ true
  obtain ⟨hμc, hσc, hσc_ne⟩ := cmfbo2DKernel_continuous_and_std_ne_zero pts _ true
  exact continuous_aeci_comp _ _ _ _ α hμf hσf (fun _ ↦ gpPosteriorStd_nonneg _ _ _ _)
    (fun _ ↦ hμc) (fun _ ↦ hσc) (fun _ ↦ hσc_ne)

/-- Continuity of `cmfbo2DAcqL sH sL α` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_cmfbo2DAcqL (sH sL : List (EuclideanSpace ℝ (Fin 2))) (α : ℝ) :
    Continuous (cmfbo2DAcqL sH sL α) := by
  let pts := Sum.elim (fun j : Fin sL.length ↦ (false, sL.get j))
    (fun i : Fin sH.length ↦ (true, sH.get i))
  obtain ⟨hμf, hσf, _⟩ := cmfbo2DKernel_continuous_and_std_ne_zero pts _ false
  obtain ⟨hμc, hσc, hσc_ne⟩ := cmfbo2DKernel_continuous_and_std_ne_zero pts _ false
  exact continuous_cucbMin_comp α 4 hμf hσf (fun _ ↦ hμc) (fun _ ↦ hσc) (fun _ ↦ hσc_ne)

/-- Concrete non-vacuity theorem on `EuclideanSpace ℝ (Fin 2)` with `C = {x | ‖x‖ ≤ 1}`,
two-fidelity SE-kernel GP surrogates, `aeci` (`aeciBetaRule` with $N_f = 2$) for high fidelity,
`cucbMin` for low fidelity, penalty factor $c_\alpha = 2$, and $N_\ell = 1$: starting from the
strictly infeasible initial sample `cmfbo2DInitPt`, a valid multi-step CMFBO trajectory exists for
every horizon $k \in \mathbb{N}$ and satisfies all invariants. -/
theorem cmfbo2D_trajectory_nonvacuous :
    cmfbo2DInitPt ∈ cmfbo2DDomain ∧ ¬IsFeasible cmfbo2DConsH cmfbo2DInitPt ∧
    (∀ k : ℕ, ∃ st_k : CMFBOState (EuclideanSpace ℝ (Fin 2)),
      IsCMFBOTrajectory cmfbo2DDomain cmfbo2DObjH cmfbo2DConsH 2 1 cmfbo2DAcqH cmfbo2DAcqL
        k cmfbo2DInitState st_k ∧
      st_k.samplesH ⊆ st_k.samplesL ∧
      (∀ x ∈ st_k.samplesH, x ∈ cmfbo2DDomain) ∧ (∀ x ∈ st_k.samplesL, x ∈ cmfbo2DDomain) ∧
      st_k.samplesH.length = 1 + k ∧ st_k.samplesL.length = 1 + 2 * k ∧
      0 < st_k.α ∧ 1 ≤ st_k.α) := by
  have hinit_mem : cmfbo2DInitPt ∈ cmfbo2DDomain := by
    rw [mem_cmfbo2DDomain_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one]
    simp [cmfbo2DInitPt]; norm_num
  have hinit_infeas : ¬IsFeasible cmfbo2DConsH cmfbo2DInitPt := fun h ↦ by
    linarith [show (0 : ℝ) ≤ -1 / 2 by simpa [cmfbo2DConsH, cmfbo2DInitPt] using h 0]
  refine ⟨hinit_mem, hinit_infeas, fun k ↦ ?_⟩
  have htraj := isCMFBOTrajectory_iterate_cmfboStep isCompact_cmfbo2DDomain nonempty_cmfbo2DDomain
    cmfbo2DObjH cmfbo2DConsH 2 1 (fun sH sL α ↦ (continuous_cmfbo2DAcqH sH sL α).continuousOn)
    (fun sH sL α ↦ (continuous_cmfbo2DAcqL sH sL α).continuousOn) cmfbo2DInitState k
  have hmem₀ : ∀ x ∈ ([cmfbo2DInitPt] : List (EuclideanSpace ℝ (Fin 2))), x ∈ cmfbo2DDomain :=
    fun x hx ↦ (List.mem_singleton.mp hx) ▸ hinit_mem
  have hdom := htraj.samples_mem_domain hmem₀ hmem₀; have hlen := htraj.samples_length
  have hα := htraj.alpha_pos_and_mono (by simp [cmfbo2DInitState]) (by norm_num)
  refine ⟨_, htraj, htraj.samplesH_subset_samplesL (List.Subset.refl _), hdom.1, hdom.2,
    by simpa [cmfbo2DInitState] using hlen.1,
    by simpa [cmfbo2DInitState, Nat.mul_comm] using hlen.2,
    hα.1, by simpa [cmfbo2DInitState] using hα.2⟩

end Concrete2DInstantiation

end Papers.arxiv_2510_10984
