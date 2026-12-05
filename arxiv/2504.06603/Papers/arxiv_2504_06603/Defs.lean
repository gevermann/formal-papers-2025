module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.RosenthalDrift
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Definitions, Coupled Kernels, Weighted Norms, and Assumptions for Multilevel MSA

Core mathematical definitions and model assumptions for *Asymptotic Variance in the Central Limit
Theorem for Multilevel Markovian Stochastic Approximation* (`arXiv:2504.06603`):

1. **Reprojected single-level and coupled multilevel Markovian stochastic approximation**:
   step-size sequences, expanding compact projection sequences, reprojected updates
   `msaReprojStep` and `msaReprojTrajectory`, telescoping root decomposition
   `thetaStar_telescoping`, Markovian kernel couplings `IsKernelCoupling` (`\eqref{eq:coup1}`–
   `\eqref{eq:coup2}`), marginal invariance under couplings, and coupled multilevel updates
   `coupledMsaReprojStep` and `coupledMsaReprojTrajectory`.
2. **Weighted function and kernel norms**: $W$-weighted supremum norm `weightedSupNorm`
   ($|f|_W = \sup_x |f(x)| / W(x)$), reuse of `ProbabilityTheory.weightedTVDist` for
   $\|\mu - \xi\|_W$, and $W$-weighted kernel norm `kernelWeightedNorm`
   ($\seminorm{M_1 - M_2}_W = \sup_x \|M_1(x, \cdot) - M_2(x, \cdot)\|_W / W(x)$).
3. **Poisson equation series and asymptotic variance**: explicit Poisson equation solution
   `poissonSol`, dyadic accuracy step $\Delta_l = 2^{-l}$ (`dyadicStep`), coupled asymptotic
   variance $\Sigma_{\boldsymbol{\theta}_l^\star, l}$ (`asymptoticVariance`, `\eqref{eq:clt}`),
   and its four-term algebraic splitting (`asymptoticVariance_eq_T1_add_T2`, `T1_eq_T3_add_T4`).
4. **Model and standing assumptions (A1)(1)–(14)**: `MultilevelMSAModel` and `AssumptionsA1`
   on canonical `MeasureTheory.Measure` and `ProbabilityTheory.Kernel` carriers.

## Main declarations

* `Papers.«arxiv-2504.06603».IsStepSizeSeq`,
  `Papers.«arxiv-2504.06603».IsExpandingProjections`,
  `Papers.«arxiv-2504.06603».msaReprojStep`,
  `Papers.«arxiv-2504.06603».msaReprojTrajectory`,
  `Papers.«arxiv-2504.06603».thetaStar_telescoping`.
* `Papers.«arxiv-2504.06603».IsKernelCoupling`,
  `Papers.«arxiv-2504.06603».isKernelCoupling_parallelComp`,
  `Papers.«arxiv-2504.06603».invariant_fst_of_isKernelCoupling`,
  `Papers.«arxiv-2504.06603».invariant_snd_of_isKernelCoupling`,
  `Papers.«arxiv-2504.06603».coupledMsaReprojStep`,
  `Papers.«arxiv-2504.06603».coupledMsaReprojTrajectory`.
* `Papers.«arxiv-2504.06603».weightedSupNorm`,
  `Papers.«arxiv-2504.06603».kernelWeightedNorm`,
  `Papers.«arxiv-2504.06603».poissonSol`,
  `Papers.«arxiv-2504.06603».dyadicStep`.
* `Papers.«arxiv-2504.06603».asymptoticVariance`,
  `Papers.«arxiv-2504.06603».asymptoticVariance_eq_T1_add_T2`,
  `Papers.«arxiv-2504.06603».T1_eq_T3_add_T4`.
* `Papers.«arxiv-2504.06603».MultilevelMSAModel`,
  `Papers.«arxiv-2504.06603».AssumptionsA1`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec:setting}`):
  `IsStepSizeSeq`, `IsExpandingProjections`, `msaReprojStep`, `msaReprojTrajectory`,
  `thetaStar_telescoping`, `IsKernelCoupling` (`\eqref{eq:coup1}`–`\eqref{eq:coup2}`),
  `isKernelCoupling_parallelComp`, `coupledMsaReprojStep`, `coupledMsaReprojTrajectory`.
* `main.tex`, Section 3.1 (`\label{sec:math}`):
  `weightedSupNorm`, `kernelWeightedNorm`, `invariant_fst_of_isKernelCoupling`,
  `invariant_snd_of_isKernelCoupling`, `poissonSol`.
* `main.tex`, Section 3.2 (`\label{eq:clt}`):
  `asymptoticVariance`, `asymptoticVariance_eq_T1_add_T2`, `T1_eq_T3_add_T4`.
* `main.tex`, Section 3.3 (`\label{ass:1}`):
  `dyadicStep`, `MultilevelMSAModel`, `AssumptionsA1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

/-! ### 1. Markovian Stochastic Approximation and Coupled Multilevel Updates -/

section Setting

/-- Step-size sequence condition for Markovian stochastic approximation: $\gamma_n \ge 0$ for all
$n \ge 1$, $\sum_{n \ge 1} \gamma_n = \infty$, $\sum_{n \ge 1} \gamma_n^2 < \infty$, and
$\log(\gamma_{n+1} / \gamma_n) = o(\gamma_{n+1})$. -/
def IsStepSizeSeq (γ : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 ≤ γ n) ∧
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, γ n) atTop atTop ∧
    Summable (fun n ↦ (γ (n + 1)) ^ 2) ∧
    Tendsto (fun n ↦ Real.log (γ (n + 1) / γ n) / γ (n + 1)) atTop (𝓝 0)

/-- Expanding sequence of compact reprojection sets $(\mathscr{K}_n)_{n \ge 0}$ covering
$\Theta \subseteq \mathbb{R}$. -/
def IsExpandingProjections (Θ : Set ℝ) (Kproj : ℕ → Set ℝ) : Prop :=
  (∀ n, Kproj n ⊆ Θ) ∧ (∀ n, IsCompact (Kproj n)) ∧ Monotone Kproj ∧ (⋃ n, Kproj n) = Θ

/-- Single reprojected Markovian stochastic approximation update step from state $(\theta, \psi)$
with step size $\gamma$, drift field $H : \mathbb{R} \times X \to \mathbb{R}$, innovation $x$,
initial anchor $\theta_0$, and reprojection sets $(\mathscr{K}_k)_{k \ge 0}$. -/
def msaReprojStep {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ) (γ : ℝ)
    (state : ℝ × ℕ) (x : X) : ℝ × ℕ := by
  classical
  exact
    let θ_half := state.1 + γ * H state.1 x
    if θ_half ∈ Kproj state.2 then (θ_half, state.2) else (θ₀, state.2 + 1)

/-- Iterative trajectory $(\theta_n, \psi_n)_{n \ge 0}$ of reprojected Markovian stochastic
approximation driven by innovation sequence $(X_n)_{n \ge 1}$. -/
def msaReprojTrajectory {X : Type*} (H : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ) (θ₀ : ℝ) (γ : ℕ → ℝ)
    (Xseq : ℕ → X) : ℕ → ℝ × ℕ
  | 0 => (θ₀, 0)
  | n + 1 => msaReprojStep H Kproj θ₀ (γ (n + 1)) (msaReprojTrajectory H Kproj θ₀ γ Xseq n)
      (Xseq (n + 1))

/-- Telescoping identity $\theta_L^\star = \theta_0^\star + \sum_{l=1}^L (\theta_l^\star -
\theta_{l-1}^\star)$. -/
theorem thetaStar_telescoping (θStar : ℕ → ℝ) (L : ℕ) :
    θStar L = θStar 0 + ∑ l ∈ Finset.Icc 1 L, (θStar l - θStar (l - 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 L), ← add_assoc, ← ih]
    simp

/-- Single coupled multilevel Markovian stochastic approximation update step for the adjacent-level
difference $\theta_l^\star - \theta_{l-1}^\star$. -/
def coupledMsaReprojStep {X : Type*} (H_fine H_coarse : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ)
    (θ₀_fine θ₀_coarse : ℝ) (γ : ℝ) (state : ℝ × ℝ × ℕ) (xpair : X × X) : ℝ × ℝ × ℕ := by
  classical
  exact
    let θ_half := state.1 + γ * H_fine state.1 xpair.1
    let θbar_half := state.2.1 + γ * H_coarse state.2.1 xpair.2
    if θ_half ∈ Kproj state.2.2 ∧ θbar_half ∈ Kproj state.2.2 then
      (θ_half, θbar_half, state.2.2)
    else
      (θ₀_fine, θ₀_coarse, state.2.2 + 1)

/-- Iterative trajectory $(\theta_{n, l}, \bar{\theta}_{n, l-1}, \psi_{n, l})_{n \ge 0}$ of coupled
multilevel Markovian stochastic approximation. -/
def coupledMsaReprojTrajectory {X : Type*} (H_fine H_coarse : ℝ → X → ℝ) (Kproj : ℕ → Set ℝ)
    (θ₀_fine θ₀_coarse : ℝ) (γ : ℕ → ℝ) (Xseq : ℕ → X × X) : ℕ → ℝ × ℝ × ℕ
  | 0 => (θ₀_fine, θ₀_coarse, 0)
  | n + 1 => coupledMsaReprojStep H_fine H_coarse Kproj θ₀_fine θ₀_coarse (γ (n + 1))
      (coupledMsaReprojTrajectory H_fine H_coarse Kproj θ₀_fine θ₀_coarse γ Xseq n)
      (Xseq (n + 1))

end Setting

section Couplings

variable {X : Type*} [MeasurableSpace X]

/-- Markovian coupling condition (`\eqref{eq:coup1}`–`\eqref{eq:coup2}`): a transition kernel
$\check{K}$ on $X \times X$ couples $K_1$ and $K_2$ if for every $(x, \bar{x}) \in X^2$,
$\check{K}((x, \bar{x}), \cdot)$ has marginals $K_1(x, \cdot)$ and $K_2(\bar{x}, \cdot)$. -/
def IsKernelCoupling (Kcheck : Kernel (X × X) (X × X)) (K₁ K₂ : Kernel X X) : Prop :=
  ∀ x xbar : X, IsCoupling (Kcheck (x, xbar)) (K₁ x) (K₂ xbar)

/-- Definitional characterization of `IsKernelCoupling`. -/
@[simp, grind =]
theorem isKernelCoupling_iff {Kcheck : Kernel (X × X) (X × X)} {K₁ K₂ : Kernel X X} :
    IsKernelCoupling Kcheck K₁ K₂ ↔
      ∀ x xbar : X, (Kcheck (x, xbar)).fst = K₁ x ∧ (Kcheck (x, xbar)).snd = K₂ xbar :=
  ⟨fun h x xbar ↦ ⟨(h x xbar).fst_eq, (h x xbar).snd_eq⟩,
   fun h x xbar ↦ ⟨(h x xbar).1, (h x xbar).2⟩⟩

/-- Independent product kernel $K_1 \parallel_k K_2$ is a valid Markovian coupling of $K_1$ and
$K_2$. -/
theorem isKernelCoupling_parallelComp (K₁ K₂ : Kernel X X) [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] : IsKernelCoupling (K₁ ∥ₖ K₂) K₁ K₂ := by
  rw [isKernelCoupling_iff]
  intro x xbar
  rw [Kernel.parallelComp_apply]
  exact ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- First marginal of a $\check{K}$-invariant probability measure is $K_1$-invariant whenever
$\check{K}$ couples $K_1$ and $K_2$. -/
theorem invariant_fst_of_isKernelCoupling {Kcheck : Kernel (X × X) (X × X)} {K₁ K₂ : Kernel X X}
    (hcoup : IsKernelCoupling Kcheck K₁ K₂)
    {πcheck : Measure (X × X)} (hinv : Kcheck.Invariant πcheck) :
    K₁.Invariant πcheck.fst := by
  ext A hA
  calc (⇑K₁ ∘ₘ πcheck.fst) A
      = ∫⁻ x, K₁ x A ∂πcheck.fst := Measure.bind_apply hA K₁.aemeasurable
    _ = ∫⁻ p, K₁ p.1 A ∂πcheck := by
        rw [Measure.fst, lintegral_map (K₁.measurable_coe hA) measurable_fst]
    _ = ∫⁻ p, Kcheck p (Prod.fst ⁻¹' A) ∂πcheck := by
        refine lintegral_congr fun p ↦ ?_
        rw [← Measure.fst_apply hA, ((isKernelCoupling_iff.mp hcoup) p.1 p.2).1]
    _ = (⇑Kcheck ∘ₘ πcheck) (Prod.fst ⁻¹' A) :=
        (Measure.bind_apply (measurable_fst hA) Kcheck.aemeasurable).symm
    _ = πcheck.fst A := by rw [hinv.def, Measure.fst_apply hA]

/-- Second marginal of a $\check{K}$-invariant probability measure is $K_2$-invariant whenever
$\check{K}$ couples $K_1$ and $K_2$. -/
theorem invariant_snd_of_isKernelCoupling {Kcheck : Kernel (X × X) (X × X)} {K₁ K₂ : Kernel X X}
    (hcoup : IsKernelCoupling Kcheck K₁ K₂)
    {πcheck : Measure (X × X)} (hinv : Kcheck.Invariant πcheck) :
    K₂.Invariant πcheck.snd := by
  ext A hA
  calc (⇑K₂ ∘ₘ πcheck.snd) A
      = ∫⁻ x, K₂ x A ∂πcheck.snd := Measure.bind_apply hA K₂.aemeasurable
    _ = ∫⁻ p, K₂ p.2 A ∂πcheck := by
        rw [Measure.snd, lintegral_map (K₂.measurable_coe hA) measurable_snd]
    _ = ∫⁻ p, Kcheck p (Prod.snd ⁻¹' A) ∂πcheck := by
        refine lintegral_congr fun p ↦ ?_
        rw [← Measure.snd_apply hA, ((isKernelCoupling_iff.mp hcoup) p.1 p.2).2]
    _ = (⇑Kcheck ∘ₘ πcheck) (Prod.snd ⁻¹' A) :=
        (Measure.bind_apply (measurable_snd hA) Kcheck.aemeasurable).symm
    _ = πcheck.snd A := by rw [hinv.def, Measure.snd_apply hA]

end Couplings

/-! ### 2. Weighted Function and Kernel Norms -/

section WeightedSupNorm

variable {E : Type*}

/-- $W$-weighted supremum norm $|f|_W = \sup_{x \in E} \frac{|f(x)|}{W(x)}$ for $W : E \to
[1, \infty)$ and $f : E \to \mathbb{R}$. -/
def weightedSupNorm (W : E → ℝ) (f : E → ℝ) : ℝ :=
  ⨆ x : E, |f x| / W x

/-- Definitional unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def (W : E → ℝ) (f : E → ℝ) :
    weightedSupNorm W f = ⨆ x : E, |f x| / W x := rfl

/-- `weightedSupNorm` is always nonnegative when $W \ge 0$. -/
theorem weightedSupNorm_nonneg {W : E → ℝ} (hW : ∀ x, 0 ≤ W x) (f : E → ℝ) :
    0 ≤ weightedSupNorm W f :=
  Real.iSup_nonneg fun x ↦ div_nonneg (abs_nonneg _) (hW x)

/-- Pointwise bound $|f(x)| \le |f|_W W(x)$ whenever $0 < W(x)$ and `BddAbove` holds. -/
theorem abs_apply_le_weightedSupNorm_mul {W : E → ℝ} (hW : ∀ x, 0 < W x) {f : E → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x| / W x)) (x : E) :
    |f x| ≤ weightedSupNorm W f * W x := by
  have hle : |f x| / W x ≤ weightedSupNorm W f := le_ciSup hbdd x
  exact (div_le_iff₀ (hW x)).mp hle

/-- Universal upper-bound characterization of `weightedSupNorm`. -/
theorem weightedSupNorm_le_iff [Nonempty E] {W : E → ℝ} (hW : ∀ x, 0 < W x) {f : E → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |f x| / W x)) {C : ℝ} :
    weightedSupNorm W f ≤ C ↔ ∀ x, |f x| ≤ C * W x := by
  refine ⟨fun hle x ↦ ?_, fun hall ↦ ?_⟩
  · exact (abs_apply_le_weightedSupNorm_mul hW hbdd x).trans
      (mul_le_mul_of_nonneg_right hle (hW x).le)
  · exact ciSup_le fun x ↦ (div_le_iff₀ (hW x)).mpr (hall x)

/-- Boundedness of the ratio range when $|f(x)| \le C W(x)$ everywhere. -/
theorem bddAbove_weightedSupNorm_of_le {W : E → ℝ} (hW : ∀ x, 0 < W x) {f : E → ℝ} {C : ℝ}
    (hall : ∀ x, |f x| ≤ C * W x) : BddAbove (Set.range fun x ↦ |f x| / W x) :=
  ⟨C, by rintro _ ⟨x, rfl⟩; exact (div_le_iff₀ (hW x)).mpr (hall x)⟩

/-- Triangle inequality for `weightedSupNorm`. -/
theorem weightedSupNorm_add_le [Nonempty E] {W : E → ℝ} (hW : ∀ x, 0 < W x) {f g : E → ℝ}
    (hf : BddAbove (Set.range fun x ↦ |f x| / W x))
    (hg : BddAbove (Set.range fun x ↦ |g x| / W x)) :
    weightedSupNorm W (fun x ↦ f x + g x) ≤ weightedSupNorm W f + weightedSupNorm W g := by
  have hsum : ∀ x, |f x + g x| ≤ (weightedSupNorm W f + weightedSupNorm W g) * W x := fun x ↦
    calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ weightedSupNorm W f * W x + weightedSupNorm W g * W x :=
        add_le_add (abs_apply_le_weightedSupNorm_mul hW hf x)
          (abs_apply_le_weightedSupNorm_mul hW hg x)
      _ = (weightedSupNorm W f + weightedSupNorm W g) * W x := by ring
  rw [weightedSupNorm_le_iff hW (bddAbove_weightedSupNorm_of_le hW hsum)]
  exact hsum

/-- Homogeneity of `weightedSupNorm` under scalar multiplication. -/
theorem weightedSupNorm_const_mul {W : E → ℝ} (c : ℝ) (f : E → ℝ) :
    weightedSupNorm W (fun x ↦ c * f x) = |c| * weightedSupNorm W f := by
  simp only [weightedSupNorm_def, abs_mul, mul_div_assoc]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (fun x ↦ |f x| / W x)).symm

end WeightedSupNorm

section KernelWeightedNorm

variable {E : Type*} [MeasurableSpace E]

/-- $W$-weighted kernel norm $\seminorm{M_1 - M_2}_W = \sup_{x \in E}
\frac{\|M_1(x, \cdot) - M_2(x, \cdot)\|_W}{W(x)}$. -/
def kernelWeightedNorm (W : E → ℝ) (M₁ M₂ : Kernel E E) : ℝ :=
  ⨆ x : E, weightedTVDist W (M₁ x) (M₂ x) / W x

/-- Definitional unfolding of `kernelWeightedNorm`. -/
theorem kernelWeightedNorm_def (W : E → ℝ) (M₁ M₂ : Kernel E E) :
    kernelWeightedNorm W M₁ M₂ = ⨆ x : E, weightedTVDist W (M₁ x) (M₂ x) / W x := rfl

/-- `kernelWeightedNorm` is always nonnegative when $W \ge 0$. -/
theorem kernelWeightedNorm_nonneg {W : E → ℝ} (hW : ∀ x, 0 ≤ W x) (M₁ M₂ : Kernel E E) :
    0 ≤ kernelWeightedNorm W M₁ M₂ :=
  Real.iSup_nonneg fun x ↦ div_nonneg (weightedTVDist_nonneg W (M₁ x) (M₂ x)) (hW x)

/-- Universal upper-bound characterization of `kernelWeightedNorm`. -/
theorem kernelWeightedNorm_le_iff [Nonempty E] {W : E → ℝ} (hW : ∀ x, 0 < W x)
    {M₁ M₂ : Kernel E E}
    (hbdd : BddAbove (Set.range fun x ↦ weightedTVDist W (M₁ x) (M₂ x) / W x))
    {C : ℝ} :
    kernelWeightedNorm W M₁ M₂ ≤ C ↔ ∀ x, weightedTVDist W (M₁ x) (M₂ x) ≤ C * W x := by
  refine ⟨fun hle x ↦ ?_, fun hall ↦ ?_⟩
  · exact ((div_le_iff₀ (hW x)).mp (le_ciSup hbdd x)).trans
      (mul_le_mul_of_nonneg_right hle (hW x).le)
  · exact ciSup_le fun x ↦ (div_le_iff₀ (hW x)).mpr (hall x)

/-- Kernel expectation difference bound $|M_1(f)(x) - M_2(f)(x)| \le
\seminorm{M_1 - M_2}_W |f|_W W(x)$ for measurable $f$ with bounded $W$-norm. -/
theorem abs_markovOpFun_sub_le {W : E → ℝ} (hW : ∀ x, 0 < W x) {M₁ M₂ : Kernel E E}
    (hM : BddAbove (Set.range fun x ↦ weightedTVDist W (M₁ x) (M₂ x) / W x))
    (hWM₁ : ∀ x, Integrable W (M₁ x)) (hWM₂ : ∀ x, Integrable W (M₂ x))
    {f : E → ℝ} (hf_meas : Measurable f)
    (hf_bdd : BddAbove (Set.range fun x ↦ |f x| / W x)) (x : E) :
    |markovOpFun M₁ f x - markovOpFun M₂ f x| ≤
      kernelWeightedNorm W M₁ M₂ * weightedSupNorm W f * W x := by
  set c := weightedSupNorm W f
  have hc0 : 0 ≤ c := weightedSupNorm_nonneg (fun y ↦ (hW y).le) f
  have hf_le : ∀ y, |f y| ≤ c * W y := fun y ↦ abs_apply_le_weightedSupNorm_mul hW hf_bdd y
  have htv : |markovOpFun M₁ f x - markovOpFun M₂ f x| ≤
      weightedTVDist (fun y ↦ c * W y) (M₁ x) (M₂ x) :=
    abs_integral_sub_le_weightedTVDist ((hWM₁ x).const_mul c) ((hWM₂ x).const_mul c) hf_meas hf_le
  rw [weightedTVDist_const_mul hc0 (hWM₁ x) (hWM₂ x)] at htv
  have hM_x : weightedTVDist W (M₁ x) (M₂ x) ≤ kernelWeightedNorm W M₁ M₂ * W x :=
    (div_le_iff₀ (hW x)).mp (le_ciSup hM x)
  calc |markovOpFun M₁ f x - markovOpFun M₂ f x|
      ≤ c * weightedTVDist W (M₁ x) (M₂ x) := htv
    _ ≤ c * (kernelWeightedNorm W M₁ M₂ * W x) := mul_le_mul_of_nonneg_left hM_x hc0
    _ = kernelWeightedNorm W M₁ M₂ * weightedSupNorm W f * W x := by ring

end KernelWeightedNorm

/-! ### 3. Poisson Equation Series, Dyadic Step, and Asymptotic Variance -/

section PoissonAndVariance

variable {X : Type*} [MeasurableSpace X]

/-- Explicit Poisson equation solution `\eqref{eq:pois_eq}`:
$\widehat{\varphi}(x) = \sum_{n=0}^{\infty} \left\{ K^n(\varphi)(x) - \pi(\varphi) \right\}$. -/
def poissonSol (K : Kernel X X) (π : Measure X) (φ : X → ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, (markovOpFun (K ^ n) φ x - ∫ y, φ y ∂π)

/-- Definitional unfolding of `poissonSol`. -/
theorem poissonSol_def (K : Kernel X X) (π : Measure X) (φ : X → ℝ) (x : X) :
    poissonSol K π φ x = ∑' n : ℕ, (markovOpFun (K ^ n) φ x - ∫ y, φ y ∂π) := rfl

/-- Dyadic numerical solver accuracy step $\Delta_l = 2^{-l}$ ($l \in \mathbb{N}_0$). -/
def dyadicStep (l : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(l : ℤ))

/-- Definitional unfolding of `dyadicStep`. -/
theorem dyadicStep_def (l : ℕ) : dyadicStep l = (2 : ℝ) ^ (-(l : ℤ)) := rfl

/-- `dyadicStep l` is strictly positive for every $l \in \mathbb{N}_0$. -/
theorem dyadicStep_pos (l : ℕ) : 0 < dyadicStep l := by
  rw [dyadicStep_def]
  exact zpow_pos (by norm_num) _

/-- `dyadicStep l ≤ 1` for every $l \in \mathbb{N}_0$. -/
theorem dyadicStep_le_one (l : ℕ) : dyadicStep l ≤ 1 := by
  rw [dyadicStep_def, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- Coupled multilevel CLT asymptotic variance $\Sigma_{\boldsymbol{\theta}_l^\star, l}$
(`\eqref{eq:clt}`, Section 3.2):
$$\Sigma_{\boldsymbol{\theta}_l^\star, l} = -\frac{1}{2 d_l}
\check{\pi}(\widehat{H}_l^2 \otimes 1 - K_l(\widehat{H}_l)^2 \otimes 1)
-\frac{1}{2 d_{l-1}} \check{\pi}(1 \otimes \widehat{H}_{l-1}^2 -
1 \otimes K_{l-1}(\widehat{H}_{l-1})^2)
+\frac{2}{d_l + d_{l-1}} \check{\pi}(\widehat{H}_l \otimes \widehat{H}_{l-1} -
K_l(\widehat{H}_l) \otimes K_{l-1}(\widehat{H}_{l-1})),$$
where $d_l = \frac{dh_l(\theta_l^\star)}{d\theta}$ and
$d_{l-1} = \frac{dh_{l-1}(\theta_{l-1}^\star)}{d\theta}$. -/
def asymptoticVariance (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) : ℝ :=
  -((2 * dh_fine)⁻¹) *
      ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck -
    ((2 * dh_coarse)⁻¹) *
      ∫ p : X × X, ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
    2 * ((dh_fine + dh_coarse)⁻¹) *
      ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
        markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck

/-- Definitional unfolding of `asymptoticVariance`. -/
theorem asymptoticVariance_def (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) :
    asymptoticVariance dh_fine dh_coarse K_fine K_coarse πcheck Hhat_fine Hhat_coarse =
      -((2 * dh_fine)⁻¹) *
          ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck -
        ((2 * dh_coarse)⁻¹) *
          ∫ p : X × X,
            ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
        2 * ((dh_fine + dh_coarse)⁻¹) *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck :=
  rfl

/-- Symmetric two-term splitting $\Sigma_{\boldsymbol{\theta}_l^\star, l} = T_1 + T_2$ from the
proof of Theorem 4.1 (`\label{theo:main}`). -/
theorem asymptoticVariance_eq_T1_add_T2 (dh_fine dh_coarse : ℝ) (K_fine K_coarse : Kernel X X)
    (πcheck : Measure (X × X)) (Hhat_fine Hhat_coarse : X → ℝ) :
    asymptoticVariance dh_fine dh_coarse K_fine K_coarse πcheck Hhat_fine Hhat_coarse =
      (-((2 * dh_fine)⁻¹) *
          ∫ p : X × X, ((Hhat_fine p.1) ^ 2 - (markovOpFun K_fine Hhat_fine p.1) ^ 2) ∂πcheck +
        (dh_fine + dh_coarse)⁻¹ *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck) +
      (-((2 * dh_coarse)⁻¹) *
          ∫ p : X × X,
            ((Hhat_coarse p.2) ^ 2 - (markovOpFun K_coarse Hhat_coarse p.2) ^ 2) ∂πcheck +
        (dh_fine + dh_coarse)⁻¹ *
          ∫ p : X × X, (Hhat_fine p.1 * Hhat_coarse p.2 -
            markovOpFun K_fine Hhat_fine p.1 * markovOpFun K_coarse Hhat_coarse p.2) ∂πcheck) :=
  by rw [asymptoticVariance_def]; ring

/-- Splitting $T_1 = T_3 + T_4$ from the proof of Theorem 4.1 (`\label{theo:main}`). -/
theorem T1_eq_T3_add_T4 (dh_fine dh_coarse I_fine I_cross : ℝ) :
    -((2 * dh_fine)⁻¹) * I_fine + (dh_fine + dh_coarse)⁻¹ * I_cross =
      ((dh_fine + dh_coarse)⁻¹ - (2 * dh_fine)⁻¹) * I_fine +
        (dh_fine + dh_coarse)⁻¹ * (-I_fine + I_cross) := by
  ring

end PoissonAndVariance

/-! ### 4. Multilevel MSA Model and Assumptions (A1)(1)–(14) -/

section Assumptions

/-- Complete mathematical specification of a multilevel Markovian stochastic approximation system
on a measurable space $(X, \mathscr{X})$ with reference $\sigma$-finite measure $\mu$ (`dx`),
exact and level-$l$ kernels $K_\theta, K_{\theta, l}$, stationary probability measures
$\pi_\theta, \pi_{\theta, l}$ (with densities $p_\theta, p_{\theta, l}$ w.r.t. $\mu$), estimating
functions $H, H_l$, coupled kernels $\check{K}_{\boldsymbol{\theta}, l}$, and coupled invariant
measures $\check{\pi}_{\boldsymbol{\theta}, l}$. -/
structure MultilevelMSAModel (X : Type*) [MeasurableSpace X] where
  /-- Reference $\sigma$-finite measure $dx$ on $X$. -/
  refMeasure : Measure X
  /-- Exact-level Markov kernel $K_\theta$. -/
  K : ℝ → Kernel X X
  /-- Level-$l$ Markov kernel $K_{\theta, l}$ for $l \in \mathbb{N}_0$. -/
  KLevel : ℝ → ℕ → Kernel X X
  /-- Exact-level stationary probability measure $\pi_\theta$. -/
  pi : ℝ → Measure X
  /-- Level-$l$ stationary probability measure $\pi_{\theta, l}$. -/
  piLevel : ℝ → ℕ → Measure X
  /-- Exact-level density $\pi_\theta(x)$ w.r.t. `refMeasure`. -/
  piDens : ℝ → X → ℝ
  /-- Level-$l$ density $\pi_{\theta, l}(x)$ w.r.t. `refMeasure`. -/
  piLevelDens : ℝ → ℕ → X → ℝ
  /-- Exact-level estimating function $H(\theta, x)$. -/
  H : ℝ → X → ℝ
  /-- Level-$l$ estimating function $H_l(\theta, x)$. -/
  HLevel : ℝ → ℕ → X → ℝ
  /-- Adjacent-level coupled Markov kernel $\check{K}_{(\theta, \bar{\theta}), l}$ ($l \ge 1$). -/
  KCoupled : ℝ × ℝ → ℕ → Kernel (X × X) (X × X)
  /-- Invariant probability measure $\check{\pi}_{(\theta, \bar{\theta}), l}$ of `KCoupled`. -/
  piCoupled : ℝ × ℝ → ℕ → Measure (X × X)
  /-- Exact-level mean drift $h(\theta) = \int_X H(\theta, x)\,\pi_\theta(dx)$. -/
  h : ℝ → ℝ := fun θ ↦ ∫ x, H θ x ∂(pi θ)
  /-- Level-$l$ mean drift $h_l(\theta) = \int_X H_l(\theta, x)\,\pi_{\theta, l}(dx)$. -/
  hLevel : ℝ → ℕ → ℝ := fun θ l ↦ ∫ x, HLevel θ l x ∂(piLevel θ l)

/-- Standing regularity, minorization, Foster–Lyapunov drift, level-convergence, parameter-Hölder,
and spatial-Lipschitz assumptions (A1)(1)–(14) (`\label{ass:1}`, Section 3.3). -/
structure AssumptionsA1 {X : Type*} [MeasurableSpace X] (M : MultilevelMSAModel X) where
  /-- Markov kernel property for $K_\theta$ and $K_{\theta, l}$. -/
  isMarkovKernel_K : ∀ θ, IsMarkovKernel (M.K θ)
  isMarkovKernel_KLevel : ∀ θ l, IsMarkovKernel (M.KLevel θ l)
  /-- Probability measure and kernel-invariance properties for $\pi_\theta, \pi_{\theta, l}$. -/
  isProbabilityMeasure_pi : ∀ θ, IsProbabilityMeasure (M.pi θ)
  isProbabilityMeasure_piLevel : ∀ θ l, IsProbabilityMeasure (M.piLevel θ l)
  invariant_K : ∀ θ, (M.K θ).Invariant (M.pi θ)
  invariant_KLevel : ∀ θ l, (M.KLevel θ l).Invariant (M.piLevel θ l)
  /-- Coupled kernel and coupled invariant measure properties
  (`\eqref{eq:coup1}`–`\eqref{eq:coup2}`). -/
  isMarkovKernel_KCoupled : ∀ θp l, 1 ≤ l → IsMarkovKernel (M.KCoupled θp l)
  isProbabilityMeasure_piCoupled : ∀ θp l, 1 ≤ l → IsProbabilityMeasure (M.piCoupled θp l)
  isKernelCoupling_KCoupled : ∀ θp l, 1 ≤ l →
    IsKernelCoupling (M.KCoupled θp l) (M.KLevel θp.1 l) (M.KLevel θp.2 (l - 1))
  invariant_KCoupled : ∀ θp l, 1 ≤ l → (M.KCoupled θp l).Invariant (M.piCoupled θp l)
  /-- Measurability of $H(\theta, \cdot)$ and $H_l(\theta, \cdot)$. -/
  measurable_H : ∀ θ, Measurable (M.H θ)
  measurable_HLevel : ∀ θ l, Measurable (M.HLevel θ l)
  /-- (A1)(1): uniform Doeblin minorization small set $C$ for $K_{\theta, l}$. -/
  C_level : Set X
  measurableSet_C_level : MeasurableSet C_level
  /-- Uniform Doeblin minorization constant $\varepsilon \in (0, 1)$ for $K_{\theta, l}$. -/
  eps_level : ℝ
  eps_level_pos : 0 < eps_level
  eps_level_lt_one : eps_level < 1
  /-- Level-dependent minorizing probability measure $\nu_{\theta, l}$ for $K_{\theta, l}$. -/
  nu_level : ℝ → ℕ → Measure X
  doeblin_level : ∀ θ l, IsDoeblinMinorized (M.KLevel θ l) eps_level (nu_level θ l)
  /-- Uniform positive lower bound $c_\nu \le \inf_{\theta, l} \nu_{\theta, l}(C)$. -/
  c_nu_level : ℝ
  c_nu_level_pos : 0 < c_nu_level
  nu_level_C_ge : ∀ θ l, c_nu_level ≤ (nu_level θ l).real C_level
  /-- (A1)(2): uniform univariate Foster–Lyapunov drift function $V_{\theta, l} : X \to [1, \infty)$
  for $K_{\theta, l}$. -/
  V_level : ℝ → ℕ → X → ℝ
  /-- Uniform Foster–Lyapunov drift contraction factor $\lambda \in [0, 1)$ for $K_{\theta, l}$. -/
  lam_level : ℝ
  /-- Uniform Foster–Lyapunov drift additive constant $b \in [0, \infty)$ for $K_{\theta, l}$. -/
  b_level : ℝ
  drift_level : ∀ θ l,
    SatisfiesUnivariateDrift (M.KLevel θ l) C_level (V_level θ l) lam_level b_level
  /-- (A1)(3): uniform Doeblin minorization small set $C$ for $K_\theta$. -/
  C_exact : Set X
  measurableSet_C_exact : MeasurableSet C_exact
  /-- Uniform Doeblin minorization constant $\varepsilon \in (0, 1)$ for $K_\theta$. -/
  eps_exact : ℝ
  eps_exact_pos : 0 < eps_exact
  eps_exact_lt_one : eps_exact < 1
  /-- Parameter-dependent minorizing probability measure $\nu_\theta$ for $K_\theta$. -/
  nu_exact : ℝ → Measure X
  doeblin_exact : ∀ θ, IsDoeblinMinorized (M.K θ) eps_exact (nu_exact θ)
  /-- Uniform positive lower bound $c_\nu \le \inf_\theta \nu_\theta(C)$. -/
  c_nu_exact : ℝ
  c_nu_exact_pos : 0 < c_nu_exact
  nu_exact_C_ge : ∀ θ, c_nu_exact ≤ (nu_exact θ).real C_exact
  /-- (A1)(4): uniform univariate Foster–Lyapunov drift function $V_\theta : X \to [1, \infty)$
  for $K_\theta$. -/
  V_exact : ℝ → X → ℝ
  /-- Uniform Foster–Lyapunov drift contraction factor $\lambda \in [0, 1)$ for $K_\theta$. -/
  lam_exact : ℝ
  /-- Uniform Foster–Lyapunov drift additive constant $b \in [0, \infty)$ for $K_\theta$. -/
  b_exact : ℝ
  drift_exact : ∀ θ, SatisfiesUnivariateDrift (M.K θ) C_exact (V_exact θ) lam_exact b_exact
  /-- (A1)(5): uniform Lyapunov ratio bounds and $H_l, \partial_\theta H_l$ growth bounds. -/
  C5 : ℝ
  C5_pos : 0 < C5
  V_level_le_V_exact : ∀ θ l x, V_level θ l x ≤ C5 * V_exact θ x
  V_prev_le_V_level : ∀ θ l x, 1 ≤ l → V_level θ (l - 1) x ≤ C5 * V_level θ l x
  H_zero_bound : ∀ θ x, |M.HLevel θ 0 x| ≤ C5 * Real.sqrt (V_level θ 0 x)
  H_level_bound : ∀ θ l x, 1 ≤ l → |M.HLevel θ l x| ≤ C5 * Real.sqrt (V_level θ (l - 1) x)
  dH_level_bound : ∀ θ l x, |deriv (fun t ↦ M.HLevel t l x) θ| ≤ C5 * V_level θ l x
  /-- Shared level-convergence exponent $\beta \in (0, \infty)$ from (A1)(6)–(9). -/
  beta : ℝ
  beta_pos : 0 < beta
  /-- (A1)(6): level convergence of Markov kernels in $V_{\theta, l}^r$-norm ($l \ge 1$). -/
  C6 : ℝ → ℝ
  C6_pos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < C6 r
  kernel_level_conv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l, 1 ≤ l →
    kernelWeightedNorm (fun x ↦ (V_level θ l x) ^ r) (M.KLevel θ l) (M.K θ) ≤
      C6 r * (dyadicStep l) ^ beta
  /-- (A1)(7): level convergence of invariant measures in $V_\theta^r$-norm ($l \ge 0$). -/
  C7 : ℝ → ℝ
  C7_pos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < C7 r
  pi_level_conv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l,
    weightedTVDist (fun x ↦ (V_exact θ x) ^ r) (M.piLevel θ l) (M.pi θ) ≤
      C7 r * (dyadicStep l) ^ beta
  /-- (A1)(8): level convergence of $\pi_\theta(H_l - H)$, $K_\theta(H_l - H_{l-1})$, and
  $\pi_\theta(\partial_\theta H_l - \partial_\theta H)$. -/
  C8 : ℝ → ℝ
  C8_pos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < C8 r
  pi_H_conv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l, 1 ≤ l →
    |∫ x, (M.HLevel θ l x - M.H θ x) ∂(M.pi θ)| ≤ C8 r * (dyadicStep l) ^ beta
  K_H_diff_conv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l, 1 ≤ l →
    weightedSupNorm (fun x ↦ (V_level θ (l - 1) x) ^ r)
        (markovOpFun (M.K θ) (fun x ↦ M.HLevel θ l x - M.HLevel θ (l - 1) x)) ≤
      C8 r * (dyadicStep l) ^ beta
  pi_dH_conv : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l, 1 ≤ l →
    |∫ x, (deriv (fun t ↦ M.HLevel t l x) θ - deriv (fun t ↦ M.H t x) θ) ∂(M.pi θ)| ≤
      C8 r * (dyadicStep l) ^ beta
  /-- (A1)(9): level convergence of $\int (\partial_\theta \pi_{\theta, l} H_l -
  \partial_\theta \pi_\theta H)\,dx$. -/
  C9 : ℝ
  C9_pos : 0 < C9
  dpi_H_conv : ∀ θ l, 1 ≤ l →
    |∫ x, (deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x -
        deriv (fun t ↦ M.piDens t x) θ * M.H θ x) ∂M.refMeasure| ≤
      C9 * (dyadicStep l) ^ beta
  /-- Derivative formulas for $h(\theta)$ and $h_l(\theta)$ via differentiating under the
  integral sign (Section 3.3). -/
  deriv_h_eq : ∀ θ,
    deriv M.h θ = ∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ) +
      ∫ x, deriv (fun t ↦ M.piDens t x) θ * M.H θ x ∂M.refMeasure
  deriv_hLevel_eq : ∀ θ l,
    deriv (fun t ↦ M.hLevel t l) θ = ∫ x, deriv (fun t ↦ M.HLevel t l x) θ ∂(M.piLevel θ l) +
      ∫ x, deriv (fun t ↦ M.piLevelDens t l x) θ * M.HLevel θ l x ∂M.refMeasure
  /-- Shared parameter-Hölder exponent $\zeta \in (1/2, 1]$ from (A1)(10)–(12). -/
  zeta : ℝ
  zeta_mem : zeta ∈ Set.Ioc ((1 : ℝ) / 2) 1
  /-- (A1)(10): parameter-Hölder continuity of the two derivative integral components. -/
  C10 : ℝ
  C10_pos : 0 < C10
  dpi_H_holder : ∀ θ θ',
    |∫ x, (deriv (fun t ↦ M.piDens t x) θ * M.H θ x -
        deriv (fun t ↦ M.piDens t x) θ' * M.H θ' x) ∂M.refMeasure| ≤
      C10 * |θ - θ'| ^ zeta
  dH_pi_holder : ∀ θ θ',
    |∫ x, deriv (fun t ↦ M.H t x) θ ∂(M.pi θ) -
        ∫ x, deriv (fun t ↦ M.H t x) θ' ∂(M.pi θ')| ≤
      C10 * |θ - θ'| ^ zeta
  /-- (A1)(11): parameter-Hölder continuity of $H_l(\theta, x)$. -/
  C11 : ℝ
  C11_pos : 0 < C11
  H_level_holder : ∀ θ θ' l x, |M.HLevel θ l x - M.HLevel θ' l x| ≤ C11 * |θ - θ'| ^ zeta
  /-- (A1)(12): parameter-Hölder continuity of $\pi_{\theta, l}$ and $K_{\theta, l}$ in
  $V_{\theta, l}^r$-norm. -/
  C12 : ℝ → ℝ
  C12_pos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < C12 r
  pi_level_holder : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ θ' l,
    weightedTVDist (fun x ↦ (V_level θ l x) ^ r) (M.piLevel θ l) (M.piLevel θ' l) ≤
      C12 r * |θ - θ'| ^ zeta
  kernel_level_holder : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ θ' l,
    kernelWeightedNorm (fun x ↦ (V_level θ l x) ^ r) (M.KLevel θ l) (M.KLevel θ' l) ≤
      C12 r * |θ - θ'| ^ zeta
  /-- (A1)(13): metric $\mathcal{D}$ on $X$ with $\check{\pi}$-integrable $\mathcal{D}^2$. -/
  D : X → X → ℝ
  D_nonneg : ∀ x y, 0 ≤ D x y
  measurable_D_sq : Measurable (fun p : X × X ↦ (D p.1 p.2) ^ 2)
  /-- Spatial $V_{\theta, l}^r$-Lipschitz constant $C_{13}(r) > 0$ of $K_{\theta, l}$ with
  respect to $\mathcal{D}$. -/
  C13 : ℝ → ℝ
  C13_pos : ∀ r ∈ Set.Ioc (0 : ℝ) 1, 0 < C13 r
  kernel_D_lip : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ θ l x y (f : X → ℝ),
    Measurable f → (∀ u, |f u| ≤ 1) →
    |∫ u, f u * (V_level θ l u) ^ r ∂(M.KLevel θ l x) -
        ∫ u, f u * (V_level θ l u) ^ r ∂(M.KLevel θ l y)| ≤
      C13 r * D x y
  /-- (A1)(14): spatial $\mathcal{D}$-Lipschitz constant $C_{14} > 0$ of $H_l(\theta, \cdot)$. -/
  C14 : ℝ
  C14_pos : 0 < C14
  H_level_D_lip : ∀ θ l x y, |M.HLevel θ l x - M.HLevel θ l y| ≤ C14 * D x y

end Assumptions

end Papers.arxiv_2504_06603
