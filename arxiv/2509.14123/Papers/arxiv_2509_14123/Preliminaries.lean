module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani, Enrique Zuazua, "HYCO:
   Hybrid-Cooperative Learning for Data-Driven PDE Modeling", arXiv:2509.14123,
   https://arxiv.org/abs/2509.14123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mathematical Preliminaries, Abstract HYCO Losses, and Benchmark PDE Operators

This module formalizes the neural network architectures, error metrics, moving-window
stabilization stopping criterion, abstract Hybrid-Cooperative Learning (HYCO) loss functionals,
and concrete benchmark PDE coefficients and conservation-law fluxes introduced in Liverani and
Zuazua, *HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling* (`arXiv:2509.14123`).
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14123.reluActivation`, `Papers.arxiv_2509_14123.tanhActivation`,
  `Papers.arxiv_2509_14123.applyActivation`, and `Papers.arxiv_2509_14123.affineLayer`:
  ReLU and $\tanh$ activations ($1$-Lipschitz, $\tanh \in C^\infty$) and Euclidean affine layers.
* `Papers.arxiv_2509_14123.ResidualDNN` and `Papers.arxiv_2509_14123.FeedforwardDNN`:
  residual and feedforward DNNs on `EuclideanSpace ℝ (Fin q)`, variable-width evaluation
  `evalVariableFeedforward`, $m = 0$ coincidence, $m = 1$ separation, and Lipschitz / $C^n$
  regularity.
* `Papers.arxiv_2509_14123.dataDiscrepancyError`,
  `Papers.arxiv_2509_14123.relativeL2SolutionError`, and
  `Papers.arxiv_2509_14123.relativeParamError`: empirical data, relative $L^2$, and relative
  parameter errors with guarded zero characterizations and reverse-triangle stability bounds.
* `Papers.arxiv_2509_14123.movingWindowParamAvg` and
  `Papers.arxiv_2509_14123.IsStoppingCriterionMet`: moving-window stopping rule, asymptotic
  satisfaction on convergent trajectories, and failure on an oscillating sequence.
* `Papers.arxiv_2509_14123.hycoEmpiricalLoss`,
  `Papers.arxiv_2509_14123.hycoSpaceTimeInteractionLoss`, and
  `Papers.arxiv_2509_14123.hycoGhostInteractionLoss`: abstract empirical, space-time, and
  ghost-point HYCO loss functionals.
* `Papers.arxiv_2509_14123.helmholtzGaussianCoeff`,
  `Papers.arxiv_2509_14123.helmholtzForcing`, and
  `Papers.arxiv_2509_14123.greenshieldsFlux`: Helmholtz Gaussian bumps and forcing ($C^\infty$,
  uniform ellipticity for $\alpha > -1$) and the strictly concave Greenshields LWR flux.

## Source correspondence

* Section 2 (Eq. (2.1)): `reluActivation`, `tanhActivation`, `tanhActivation_zero`,
  `applyActivation`, `affineLayer`, `ResidualDNN`, `residualHiddenState`, `ResidualDNN.eval`,
  `FeedforwardDNN`, `feedforwardHiddenState`, `FeedforwardDNN.eval`, `evalVariableFeedforward`,
  `ResidualDNN.eval_eq_feedforward_of_zero`, `exists_residual_ne_feedforward_succ`,
  `ResidualDNN.exists_lipschitzWith_eval`, `FeedforwardDNN.exists_lipschitzWith_eval`,
  `ResidualDNN.contDiff_eval`, `FeedforwardDNN.contDiff_eval`.
* Section 2 (Eqs. (2.2)–(2.5)):
  `dataDiscrepancyError`, `dataDiscrepancyError_eq_zero_iff`, `relativeL2SolutionError`,
  `relativeL2SolutionError_eq_zero_iff`, `abs_sub_relativeL2SolutionError_le`,
  `relativeParamError`, `relativeParamError_eq_zero_iff`, `abs_sub_relativeParamError_le`,
  `movingWindowParamAvg`, `IsStoppingCriterionMet`,
  `eventually_isStoppingCriterionMet_of_tendsto`, `not_isStoppingCriterionMet_oscillating`.
* Sections 5–7 (Eqs. (5.2)–(5.4), (6.1)–(6.2), (7.1)): `hycoEmpiricalLoss`,
  `hycoEmpiricalLoss_sqNorm_zero`, `hycoSpaceTimeInteractionLoss`, `hycoGhostInteractionLoss`,
  `hycoGhostInteractionLoss_eq_dataDiscrepancyError`, `helmholtzGaussianCoeff`,
  `helmholtzGaussianCoeff_self`, `helmholtzForcing`, `contDiff_helmholtzGaussianCoeff`,
  `contDiff_helmholtzForcing`, `min_le_helmholtzGaussianCoeff`, `helmholtzGaussianCoeff_le_max`,
  `helmholtzGaussianCoeff_uniform_elliptic`, `greenshieldsFlux`, `greenshieldsFlux_zero`,
  `hasDerivAt_greenshieldsFlux`, `strictConcaveOn_greenshieldsFlux`, `greenshieldsFlux_half_max`,
  `greenshieldsFlux_le_quarter_mul`, `greenshieldsFlux_lt_quarter_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14123

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

/-! ### Activation functions and Euclidean neural network layers -/

/-- The Rectified Linear Unit (ReLU) scalar activation function $\sigma(x) = \max\{x, 0\}$. -/
def reluActivation (x : ℝ) : ℝ := max x 0

theorem reluActivation_def (x : ℝ) : reluActivation x = max x 0 := rfl

@[simp, grind =] theorem reluActivation_apply (x : ℝ) : reluActivation x = max x 0 := rfl

/-- The ReLU activation takes nonnegative values everywhere on $\mathbb{R}$. -/
theorem reluActivation_nonneg (x : ℝ) : 0 ≤ reluActivation x := le_max_right x 0

/-- The ReLU activation acts as the identity on nonnegative inputs. -/
theorem reluActivation_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluActivation x = x := max_eq_left hx

/-- The ReLU activation vanishes on nonpositive inputs. -/
theorem reluActivation_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluActivation x = 0 := max_eq_right hx

/-- The ReLU activation is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_reluActivation : LipschitzWith 1 reluActivation := by
  unfold reluActivation
  simpa only [max_eq_left (zero_le_one' NNReal), id_eq] using
    LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))

/-- The ReLU activation is continuous on $\mathbb{R}$. -/
theorem continuous_reluActivation : Continuous reluActivation :=
  lipschitzWith_one_reluActivation.continuous

/-- The hyperbolic tangent scalar activation function $\sigma(x) = \tanh(x)$. -/
def tanhActivation (x : ℝ) : ℝ := Real.tanh x

theorem tanhActivation_def (x : ℝ) : tanhActivation x = Real.tanh x := rfl

@[simp, grind =] theorem tanhActivation_apply (x : ℝ) : tanhActivation x = Real.tanh x := rfl

/-- The hyperbolic tangent activation vanishes at the origin. -/
theorem tanhActivation_zero : tanhActivation 0 = 0 := by simp

/-- The hyperbolic tangent activation is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_tanhActivation : ContDiff ℝ ⊤ tanhActivation := by
  have h_eq : tanhActivation = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  exact h_eq ▸ Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- For every real input $x$, $|\tanh(x)| < 1$ because $\cosh(x)^2 - \sinh(x)^2 = 1$. -/
theorem abs_tanhActivation_lt_one (x : ℝ) : |tanhActivation x| < 1 := by
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hsq : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [tanhActivation, Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh]
  exact (div_lt_one hcosh).2 (by nlinarith [abs_nonneg (Real.sinh x)])

/-- The derivative of $\tanh$ at $x$ is $\cosh(x)^{-2}$. -/
theorem hasDerivAt_tanhActivation (x : ℝ) :
    HasDerivAt tanhActivation ((Real.cosh x ^ 2)⁻¹) x := by
  have h_eq : tanhActivation = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h_eq]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

/-- The hyperbolic tangent activation is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_tanhActivation : LipschitzWith 1 tanhActivation := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_tanhActivation x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hasDerivAt_tanhActivation x).deriv,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])

/-- The hyperbolic tangent activation is continuous on $\mathbb{R}$. -/
theorem continuous_tanhActivation : Continuous tanhActivation :=
  contDiff_tanhActivation.continuous

/-- Coordinatewise application of a scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$ on the
Euclidean space $\mathbb{R}^q$ endowed with the $L^2$ norm. -/
def applyActivation {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ σ (v i)

theorem applyActivation_def {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    applyActivation σ v = WithLp.toLp 2 fun i ↦ σ (v i) := rfl

@[simp, grind =]
theorem applyActivation_apply {q : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    applyActivation σ v i = σ (v i) := rfl

/-- Coordinatewise application of a $K$-Lipschitz scalar activation is $K$-Lipschitz with respect
to the Euclidean $L^2$ norm. -/
theorem lipschitzWith_applyActivation {q : ℕ} {σ : ℝ → ℝ} {K : NNReal} (hσ : LipschitzWith K σ) :
    LipschitzWith K (applyActivation (q := q) σ) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [EuclideanSpace.dist_sq_eq, mul_pow, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [mul_pow] using (sq_le_sq₀ dist_nonneg (by positivity)).2 (hσ.dist_le_mul (u i) (v i))

/-- Coordinatewise application of a continuous scalar activation is continuous on Euclidean
space. -/
theorem continuous_applyActivation {q : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (applyActivation (q := q) σ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 2 _ i))

/-- Coordinatewise application of a $C^n$ scalar activation is $C^n$ on Euclidean space. -/
theorem contDiff_applyActivation {q : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞} (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (applyActivation (q := q) σ) :=
  (contDiff_piLp 2).2 fun _ ↦ hσ.comp (contDiff_piLp_apply 2)

/-- An affine layer $x \mapsto W x + b$ between Euclidean spaces $\mathbb{R}^a$ and
$\mathbb{R}^b$. -/
def affineLayer {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ) (bias : EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) : EuclideanSpace ℝ (Fin b) :=
  Matrix.toEuclideanLin W x + bias

theorem affineLayer_def {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) (x : EuclideanSpace ℝ (Fin a)) :
    affineLayer W bias x = Matrix.toEuclideanLin W x + bias := rfl

@[simp, grind =]
theorem affineLayer_apply {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) (x : EuclideanSpace ℝ (Fin a)) :
    affineLayer W bias x = Matrix.toEuclideanLin W x + bias := rfl

/-- Every affine layer on Euclidean space is globally Lipschitz with Lipschitz constant equal to
the operator norm of the underlying linear map. -/
theorem lipschitzWith_affineLayer {a b : ℕ} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) :
    LipschitzWith ‖(Matrix.toEuclideanLin W).toContinuousLinearMap‖₊ (affineLayer W bias) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  let L := (Matrix.toEuclideanLin W).toContinuousLinearMap
  have hdist : dist (affineLayer W bias x) (affineLayer W bias y) = ‖L (x - y)‖ := by
    simp [affineLayer, L, dist_eq_norm, map_sub]
  rw [hdist, dist_eq_norm]; exact L.le_opNorm (x - y)

/-- Every affine layer between finite-dimensional Euclidean spaces is smooth ($C^\infty$). -/
theorem contDiff_affineLayer {a b : ℕ} {n : WithTop ℕ∞} (W : Matrix (Fin b) (Fin a) ℝ)
    (bias : EuclideanSpace ℝ (Fin b)) : ContDiff ℝ n (affineLayer W bias) :=
  (Matrix.toEuclideanLin W).toContinuousLinearMap.contDiff.add contDiff_const

/-! ### Residual and plain feedforward deep neural networks -/

/-- Parameter structure for an $\ell = m + 2$ layer residual deep neural network mapping
$\mathbb{R}^p \to \mathbb{R}^r$ with hidden width $w$ across $m + 1$ hidden layers. -/
@[ext]
structure ResidualDNN (p w r m : ℕ) where
  /-- Input weight matrix $W_1 \in \mathbb{R}^{w \times p}$. -/
  WIn : Matrix (Fin w) (Fin p) ℝ
  /-- Input bias vector $b_1 \in \mathbb{R}^w$. -/
  bIn : EuclideanSpace ℝ (Fin w)
  /-- Hidden residual weight matrices $W_{k+2} \in \mathbb{R}^{w \times w}$. -/
  WHid : Fin m → Matrix (Fin w) (Fin w) ℝ
  /-- Hidden residual bias vectors $b_{k+2} \in \mathbb{R}^w$. -/
  bHid : Fin m → EuclideanSpace ℝ (Fin w)
  /-- Output weight matrix $W_\ell \in \mathbb{R}^{r \times w}$. -/
  WOut : Matrix (Fin r) (Fin w) ℝ
  /-- Output bias vector $b_\ell \in \mathbb{R}^r$. -/
  bOut : EuclideanSpace ℝ (Fin r)

/-- Auxiliary recursion computing the hidden activation of a residual network after `k` blocks. -/
def residualHiddenStateAux {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m) :
    ∀ (k : ℕ), k ≤ m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin w)
  | 0, _, x => applyActivation σ (affineLayer net.WIn net.bIn x)
  | j + 1, hj, x =>
      let prev := residualHiddenStateAux σ net j (Nat.le_of_succ_le hj) x
      prev + applyActivation σ (affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) prev)

/-- Hidden-layer state $h_{k+1} \in \mathbb{R}^w$ of a `ResidualDNN` at hidden index `k`. -/
def residualHiddenState {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m) (k : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin w) :=
  residualHiddenStateAux σ net k.1 (Nat.le_of_lt_succ k.2) x

@[simp]
theorem residualHiddenState_zero {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    residualHiddenState σ net 0 x = applyActivation σ (affineLayer net.WIn net.bIn x) := rfl

@[simp]
theorem residualHiddenState_succ {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin p)) :
    residualHiddenState σ net k.succ x =
      residualHiddenState σ net k.castSucc x +
        applyActivation σ
          (affineLayer (net.WHid k) (net.bHid k) (residualHiddenState σ net k.castSucc x)) := rfl

/-- Evaluation map $u_{\mathrm{syn}}(x) = W_\ell h_{\ell - 1}(x) + b_\ell$ of a `ResidualDNN`. -/
def ResidualDNN.eval {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin r) :=
  affineLayer net.WOut net.bOut (residualHiddenState σ net (Fin.last m) x)

theorem ResidualDNN.eval_def {p w r m : ℕ} (σ : ℝ → ℝ) (net : ResidualDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = affineLayer net.WOut net.bOut (residualHiddenState σ net (Fin.last m) x) := rfl

/-- Parameter structure for an $\ell = m + 2$ layer plain feedforward deep neural network mapping
$\mathbb{R}^p \to \mathbb{R}^r$ with hidden width $w$ across $m + 1$ hidden layers. -/
@[ext]
structure FeedforwardDNN (p w r m : ℕ) where
  /-- Input weight matrix $W_1 \in \mathbb{R}^{w \times p}$. -/
  WIn : Matrix (Fin w) (Fin p) ℝ
  /-- Input bias vector $b_1 \in \mathbb{R}^w$. -/
  bIn : EuclideanSpace ℝ (Fin w)
  /-- Hidden weight matrices $W_{k+2} \in \mathbb{R}^{w \times w}$. -/
  WHid : Fin m → Matrix (Fin w) (Fin w) ℝ
  /-- Hidden bias vectors $b_{k+2} \in \mathbb{R}^w$. -/
  bHid : Fin m → EuclideanSpace ℝ (Fin w)
  /-- Output weight matrix $W_\ell \in \mathbb{R}^{r \times w}$. -/
  WOut : Matrix (Fin r) (Fin w) ℝ
  /-- Output bias vector $b_\ell \in \mathbb{R}^r$. -/
  bOut : EuclideanSpace ℝ (Fin r)

/-- Auxiliary recursion computing the hidden activation of a feedforward network after `k` steps. -/
def feedforwardHiddenStateAux {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m) :
    ∀ (k : ℕ), k ≤ m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin w)
  | 0, _, x => applyActivation σ (affineLayer net.WIn net.bIn x)
  | j + 1, hj, x =>
      let prev := feedforwardHiddenStateAux σ net j (Nat.le_of_succ_le hj) x
      applyActivation σ (affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) prev)

/-- Hidden-layer state $h_{k+1} \in \mathbb{R}^w$ of a `FeedforwardDNN` at hidden index `k`. -/
def feedforwardHiddenState {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (k : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin w) :=
  feedforwardHiddenStateAux σ net k.1 (Nat.le_of_lt_succ k.2) x

@[simp]
theorem feedforwardHiddenState_zero {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    feedforwardHiddenState σ net 0 x = applyActivation σ (affineLayer net.WIn net.bIn x) := rfl

@[simp]
theorem feedforwardHiddenState_succ {p w r m : ℕ} (σ : ℝ → ℝ)
    (net : FeedforwardDNN p w r m) (k : Fin m) (x : EuclideanSpace ℝ (Fin p)) :
    feedforwardHiddenState σ net k.succ x =
      applyActivation σ
        (affineLayer (net.WHid k) (net.bHid k) (feedforwardHiddenState σ net k.castSucc x)) := rfl

/-- Evaluation map $u_{\mathrm{syn}}(x) = W_\ell h_{\ell - 1}(x) + b_\ell$ of `FeedforwardDNN`. -/
def FeedforwardDNN.eval {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin r) :=
  affineLayer net.WOut net.bOut (feedforwardHiddenState σ net (Fin.last m) x)

theorem FeedforwardDNN.eval_def {p w r m : ℕ} (σ : ℝ → ℝ) (net : FeedforwardDNN p w r m)
    (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = affineLayer net.WOut net.bOut (feedforwardHiddenState σ net (Fin.last m) x) :=
  rfl

/-- Underlying feedforward parameter bundle obtained from a `ResidualDNN` by dropping skips. -/
def ResidualDNN.toFeedforward {p w r m : ℕ} (net : ResidualDNN p w r m) : FeedforwardDNN p w r m :=
  ⟨net.WIn, net.bIn, net.WHid, net.bHid, net.WOut, net.bOut⟩

/-- Variable-width feedforward evaluation across $\ell + 1$ layers with arbitrary layer widths. -/
def evalVariableFeedforward (σ : ℝ → ℝ) :
    ∀ {ℓ : ℕ} (q : Fin (ℓ + 2) → ℕ),
      (∀ k : Fin (ℓ + 1), Matrix (Fin (q k.succ)) (Fin (q k.castSucc)) ℝ) →
      (∀ k : Fin (ℓ + 1), EuclideanSpace ℝ (Fin (q k.succ))) →
      EuclideanSpace ℝ (Fin (q 0)) → EuclideanSpace ℝ (Fin (q (Fin.last (ℓ + 1))))
  | 0, _, W, b, x => affineLayer (W 0) (b 0) x
  | _ + 1, q, W, b, x =>
      evalVariableFeedforward σ (fun k ↦ q k.succ) (fun k ↦ W k.succ) (fun k ↦ b k.succ)
        (applyActivation σ (affineLayer (W 0) (b 0) x))

/-- When $m = 0$ (single hidden layer), residual and feedforward networks coincide identically. -/
theorem ResidualDNN.eval_eq_feedforward_of_zero {p w r : ℕ} (σ : ℝ → ℝ)
    (net : ResidualDNN p w r 0) (x : EuclideanSpace ℝ (Fin p)) :
    net.eval σ x = net.toFeedforward.eval σ x := rfl

/-- For $m = 1$, whenever $\sigma(0) = 0$ and $\sigma(1) \neq 0$, there exist matching weights and
an input on which residual and plain feedforward evaluations differ. -/
theorem exists_residual_ne_feedforward_succ (σ : ℝ → ℝ) (h0 : σ 0 = 0) (h1 : σ 1 ≠ 0) :
    ∃ (net : ResidualDNN 1 1 1 1) (x : EuclideanSpace ℝ (Fin 1)),
      net.eval σ x ≠ net.toFeedforward.eval σ x := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let net : ResidualDNN 1 1 1 1 := ⟨1, 0, fun _ ↦ 0, fun _ ↦ 0, 1, 0⟩
  refine ⟨net, e1, fun heq ↦ h1 ?_⟩
  have h_eval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  have hId :
      ∀ v : EuclideanSpace ℝ (Fin 1), affineLayer (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 v = v := by
    intro v; ext i; simp [affineLayer, Matrix.toEuclideanLin]
  have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have h_res : net.eval σ e1 0 = σ 1 := by
    rw [ResidualDNN.eval_def, hId, hlast, residualHiddenState_succ]; simp [net, e1, h0]
  have h_ff : net.toFeedforward.eval σ e1 0 = 0 := by
    rw [FeedforwardDNN.eval_def]
    change (affineLayer (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (feedforwardHiddenState σ net.toFeedforward (Fin.last 1) e1)) 0 = 0
    rw [hId, hlast, feedforwardHiddenState_succ]; simp [net, ResidualDNN.toFeedforward, h0]
  rwa [h_res, h_ff] at h_eval

private lemma exists_lipschitzWith_residualHiddenStateAux {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : ResidualDNN p w r m) :
    ∀ (k : ℕ) (hk : k ≤ m), ∃ L : NNReal, LipschitzWith L (residualHiddenStateAux σ net k hk)
  | 0, _ => ⟨_, (lipschitzWith_applyActivation hσ).comp (lipschitzWith_affineLayer net.WIn net.bIn)⟩
  | j + 1, hj => by
      obtain ⟨_, hLp⟩ :=
        exists_lipschitzWith_residualHiddenStateAux hσ net j (Nat.le_of_succ_le hj)
      exact ⟨_, hLp.add (((lipschitzWith_applyActivation hσ).comp
        (lipschitzWith_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hLp)⟩

private lemma exists_lipschitzWith_feedforwardHiddenStateAux {p w r m : ℕ} {σ : ℝ → ℝ}
    {K : NNReal} (hσ : LipschitzWith K σ) (net : FeedforwardDNN p w r m) :
    ∀ (k : ℕ) (hk : k ≤ m), ∃ L : NNReal, LipschitzWith L (feedforwardHiddenStateAux σ net k hk)
  | 0, _ => ⟨_, (lipschitzWith_applyActivation hσ).comp (lipschitzWith_affineLayer net.WIn net.bIn)⟩
  | j + 1, hj => by
      obtain ⟨_, hLp⟩ :=
        exists_lipschitzWith_feedforwardHiddenStateAux hσ net j (Nat.le_of_succ_le hj)
      exact ⟨_, ((lipschitzWith_applyActivation hσ).comp
        (lipschitzWith_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hLp⟩

/-- Every `ResidualDNN` with a $K$-Lipschitz activation is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval σ) := by
  obtain ⟨_, hLh⟩ := exists_lipschitzWith_residualHiddenStateAux hσ net m le_rfl
  exact ⟨_, (lipschitzWith_affineLayer net.WOut net.bOut).comp hLh⟩

/-- Every `FeedforwardDNN` with a $K$-Lipschitz activation is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval {p w r m : ℕ} {σ : ℝ → ℝ} {K : NNReal}
    (hσ : LipschitzWith K σ) (net : FeedforwardDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval σ) := by
  obtain ⟨_, hLh⟩ := exists_lipschitzWith_feedforwardHiddenStateAux hσ net m le_rfl
  exact ⟨_, (lipschitzWith_affineLayer net.WOut net.bOut).comp hLh⟩

/-- Every `ResidualDNN` with a continuous activation function is continuous. -/
theorem ResidualDNN.continuous_eval {p w r m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : ResidualDNN p w r m) : Continuous (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), Continuous (residualHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut (n := ⊤)).continuous.comp (haux m le_rfl)
  intro k; induction k with
  | zero =>
      exact fun _ ↦ (continuous_applyActivation hσ).comp
        (contDiff_affineLayer net.WIn net.bIn (n := ⊤)).continuous
  | succ j ih =>
      intro hj; have hp := ih (Nat.le_of_succ_le hj)
      exact hp.add (((continuous_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) (n := ⊤)).continuous).comp hp)

/-- Every `FeedforwardDNN` with a continuous activation function is continuous. -/
theorem FeedforwardDNN.continuous_eval {p w r m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (net : FeedforwardDNN p w r m) : Continuous (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), Continuous (feedforwardHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut (n := ⊤)).continuous.comp (haux m le_rfl)
  intro k; induction k with
  | zero =>
      exact fun _ ↦ (continuous_applyActivation hσ).comp
        (contDiff_affineLayer net.WIn net.bIn (n := ⊤)).continuous
  | succ j ih =>
      exact fun hj ↦ ((continuous_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩) (n := ⊤)).continuous).comp
        (ih (Nat.le_of_succ_le hj))

/-- Every ReLU `ResidualDNN` is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval_relu {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval reluActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_reluActivation

/-- Every ReLU `FeedforwardDNN` is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval_relu {p w r m : ℕ}
    (net : FeedforwardDNN p w r m) : ∃ L : NNReal, LipschitzWith L (net.eval reluActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_reluActivation

/-- Every $\tanh$ `ResidualDNN` is globally Lipschitz. -/
theorem ResidualDNN.exists_lipschitzWith_eval_tanh {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ∃ L : NNReal, LipschitzWith L (net.eval tanhActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_tanhActivation

/-- Every $\tanh$ `FeedforwardDNN` is globally Lipschitz. -/
theorem FeedforwardDNN.exists_lipschitzWith_eval_tanh {p w r m : ℕ}
    (net : FeedforwardDNN p w r m) : ∃ L : NNReal, LipschitzWith L (net.eval tanhActivation) :=
  net.exists_lipschitzWith_eval lipschitzWith_one_tanhActivation

/-- Every `ResidualDNN` with a $C^n$ activation defines a $C^n$ map between Euclidean spaces. -/
theorem ResidualDNN.contDiff_eval {p w r m : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hσ : ContDiff ℝ n σ) (net : ResidualDNN p w r m) : ContDiff ℝ n (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), ContDiff ℝ n (residualHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut).comp (haux m le_rfl)
  intro k; induction k with
  | zero => exact fun _ ↦ (contDiff_applyActivation hσ).comp (contDiff_affineLayer net.WIn net.bIn)
  | succ j ih =>
      intro hj; have hp := ih (Nat.le_of_succ_le hj)
      exact hp.add (((contDiff_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp hp)

/-- Every `FeedforwardDNN` with a $C^n$ activation defines a $C^n$ map between Euclidean spaces. -/
theorem FeedforwardDNN.contDiff_eval {p w r m : ℕ} {σ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hσ : ContDiff ℝ n σ) (net : FeedforwardDNN p w r m) : ContDiff ℝ n (net.eval σ) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ m), ContDiff ℝ n (feedforwardHiddenStateAux σ net k hk) from
    (contDiff_affineLayer net.WOut net.bOut).comp (haux m le_rfl)
  intro k; induction k with
  | zero => exact fun _ ↦ (contDiff_applyActivation hσ).comp (contDiff_affineLayer net.WIn net.bIn)
  | succ j ih =>
      exact fun hj ↦ ((contDiff_applyActivation hσ).comp
        (contDiff_affineLayer (net.WHid ⟨j, hj⟩) (net.bHid ⟨j, hj⟩))).comp
        (ih (Nat.le_of_succ_le hj))

/-- Every $\tanh$ `ResidualDNN` is smooth ($C^\infty$) on Euclidean space. -/
theorem ResidualDNN.contDiff_top_eval_tanh {p w r m : ℕ} (net : ResidualDNN p w r m) :
    ContDiff ℝ ⊤ (net.eval tanhActivation) := net.contDiff_eval contDiff_tanhActivation

/-- Every $\tanh$ `FeedforwardDNN` is smooth ($C^\infty$) on Euclidean space. -/
theorem FeedforwardDNN.contDiff_top_eval_tanh {p w r m : ℕ} (net : FeedforwardDNN p w r m) :
    ContDiff ℝ ⊤ (net.eval tanhActivation) := net.contDiff_eval contDiff_tanhActivation

/-! ### Empirical data discrepancy and relative $L^2$ / parameter error metrics -/

/-- Empirical mean-squared data discrepancy error
$\mathsf{e}_d^m := \frac{1}{M} \sum_{i=1}^M \|u_m(x_i) - u^\star(x_i)\|^2$. -/
def dataDiscrepancyError {X E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (uModel uStar : X → E) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ‖uModel (xObs i) - uStar (xObs i)‖ ^ 2

theorem dataDiscrepancyError_def {X E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (uModel uStar : X → E) :
    dataDiscrepancyError xObs uModel uStar =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖uModel (xObs i) - uStar (xObs i)‖ ^ 2 := rfl

/-- The empirical data discrepancy error is nonnegative. -/
theorem dataDiscrepancyError_nonneg {X E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (uModel uStar : X → E) :
    0 ≤ dataDiscrepancyError xObs uModel uStar :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem dataDiscrepancyError_self {X E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (u : X → E) : dataDiscrepancyError xObs u u = 0 := by
  simp [dataDiscrepancyError]

/-- The empirical data discrepancy error is symmetric in the two fields. -/
theorem dataDiscrepancyError_symm {X E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (u₁ u₂ : X → E) :
    dataDiscrepancyError xObs u₁ u₂ = dataDiscrepancyError xObs u₂ u₁ := by
  simp only [dataDiscrepancyError, norm_sub_rev]

/-- For a nonempty observation set ($M > 0$) in a normed group, the empirical data discrepancy
error vanishes if and only if the model matches the ground truth at every observation point. -/
theorem dataDiscrepancyError_eq_zero_iff {X E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (hM : 0 < M) (xObs : Fin M → X) (uModel uStar : X → E) :
    dataDiscrepancyError xObs uModel uStar = 0 ↔ ∀ i : Fin M, uModel (xObs i) = uStar (xObs i) := by
  unfold dataDiscrepancyError
  rw [mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.2 hM.ne')),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Relative $L^2$ solution error $\mathsf{e}_s^m := \|u^\star - u_m\|_{L^2(\mu)} /
\|u^\star\|_{L^2(\mu)}$ on a Bochner $L^2(\mu; E)$ space. -/
def relativeL2SolutionError {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (uStar uModel : Lp E 2 μ) : ℝ := ‖uStar - uModel‖ / ‖uStar‖

theorem relativeL2SolutionError_def {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (uStar uModel : Lp E 2 μ) :
    relativeL2SolutionError uStar uModel = ‖uStar - uModel‖ / ‖uStar‖ := rfl

/-- The relative $L^2$ solution error is nonnegative. -/
theorem relativeL2SolutionError_nonneg {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (uStar uModel : Lp E 2 μ) : 0 ≤ relativeL2SolutionError uStar uModel :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem relativeL2SolutionError_self {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (u : Lp E 2 μ) : relativeL2SolutionError u u = 0 := by
  simp [relativeL2SolutionError]

/-- For a nonzero ground-truth solution $u^\star \neq 0$ in $L^2(\mu)$, the relative $L^2$ error
vanishes if and only if $u_m = u^\star$ in $L^2(\mu)$. -/
theorem relativeL2SolutionError_eq_zero_iff {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {uStar : Lp E 2 μ} (huStar : uStar ≠ 0)
    (uModel : Lp E 2 μ) : relativeL2SolutionError uStar uModel = 0 ↔ uModel = uStar := by
  rw [relativeL2SolutionError, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 huStar),
    norm_eq_zero, sub_eq_zero, eq_comm]

/-- Reverse-triangle stability bound for the relative $L^2$ solution error across two models. -/
theorem abs_sub_relativeL2SolutionError_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (uStar u₁ u₂ : Lp E 2 μ) :
    |relativeL2SolutionError uStar u₁ - relativeL2SolutionError uStar u₂| ≤
      ‖u₁ - u₂‖ / ‖uStar‖ := by
  rw [relativeL2SolutionError, relativeL2SolutionError, ← sub_div, abs_div,
    abs_of_nonneg (norm_nonneg uStar)]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg uStar)
  have hsub : (uStar - u₁) - (uStar - u₂) = u₂ - u₁ := by abel
  exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [hsub, norm_sub_rev])

/-- Relative Euclidean parameter recovery error
$\mathsf{e}_p^m := \|\Lambda^\star - \Lambda_m\| / \|\Lambda^\star\|$ on $\mathbb{R}^q$. -/
def relativeParamError {q : ℕ} (ΛStar ΛModel : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ‖ΛStar - ΛModel‖ / ‖ΛStar‖

theorem relativeParamError_def {q : ℕ} (ΛStar ΛModel : EuclideanSpace ℝ (Fin q)) :
    relativeParamError ΛStar ΛModel = ‖ΛStar - ΛModel‖ / ‖ΛStar‖ := rfl

/-- The relative Euclidean parameter recovery error is nonnegative. -/
theorem relativeParamError_nonneg {q : ℕ} (ΛStar ΛModel : EuclideanSpace ℝ (Fin q)) :
    0 ≤ relativeParamError ΛStar ΛModel := div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem relativeParamError_self {q : ℕ} (Λ : EuclideanSpace ℝ (Fin q)) :
    relativeParamError Λ Λ = 0 := by simp [relativeParamError]

/-- For nonzero ground-truth parameters $\Lambda^\star \neq 0$, the relative parameter error
vanishes if and only if $\Lambda_m = \Lambda^\star$. -/
theorem relativeParamError_eq_zero_iff {q : ℕ} {ΛStar : EuclideanSpace ℝ (Fin q)}
    (hΛStar : ΛStar ≠ 0) (ΛModel : EuclideanSpace ℝ (Fin q)) :
    relativeParamError ΛStar ΛModel = 0 ↔ ΛModel = ΛStar := by
  rw [relativeParamError, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 hΛStar),
    norm_eq_zero, sub_eq_zero, eq_comm]

/-- Reverse-triangle stability bound for the relative Euclidean parameter error. -/
theorem abs_sub_relativeParamError_le {q : ℕ} (ΛStar Λ₁ Λ₂ : EuclideanSpace ℝ (Fin q)) :
    |relativeParamError ΛStar Λ₁ - relativeParamError ΛStar Λ₂| ≤ ‖Λ₁ - Λ₂‖ / ‖ΛStar‖ := by
  rw [relativeParamError, relativeParamError, ← sub_div, abs_div,
    abs_of_nonneg (norm_nonneg ΛStar)]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg ΛStar)
  have hsub : (ΛStar - Λ₁) - (ΛStar - Λ₂) = Λ₂ - Λ₁ := by abel
  exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [hsub, norm_sub_rev])

/-! ### Moving-window parameter stabilization stopping criterion -/

/-- Moving-window average $\frac{1}{Z} \sum_{j = k - Z}^{k - 1} \Lambda^{(j)}$ of the identified
parameter trajectory over the $Z$ epochs preceding epoch $k$. -/
def movingWindowParamAvg {q : ℕ} (Λ : ℕ → EuclideanSpace ℝ (Fin q)) (Z k : ℕ) :
    EuclideanSpace ℝ (Fin q) := (Z : ℝ)⁻¹ • ∑ j ∈ Finset.Ico (k - Z) k, Λ j

theorem movingWindowParamAvg_def {q : ℕ} (Λ : ℕ → EuclideanSpace ℝ (Fin q)) (Z k : ℕ) :
    movingWindowParamAvg Λ Z k = (Z : ℝ)⁻¹ • ∑ j ∈ Finset.Ico (k - Z) k, Λ j := rfl

/-- Early-stopping stabilization criterion at epoch $k \ge Z > 0$ with tolerance $\varepsilon > 0$:
$\|\Lambda^{(k)} - \frac{1}{Z} \sum_{j=k-Z}^{k-1} \Lambda^{(j)}\| < \varepsilon$. -/
def IsStoppingCriterionMet {q : ℕ} (Λ : ℕ → EuclideanSpace ℝ (Fin q)) (Z : ℕ) (ε : ℝ)
    (k : ℕ) : Prop := 0 < Z ∧ Z ≤ k ∧ 0 < ε ∧ ‖Λ k - movingWindowParamAvg Λ Z k‖ < ε

theorem isStoppingCriterionMet_def {q : ℕ} (Λ : ℕ → EuclideanSpace ℝ (Fin q)) (Z : ℕ) (ε : ℝ)
    (k : ℕ) :
    IsStoppingCriterionMet Λ Z ε k =
      (0 < Z ∧ Z ≤ k ∧ 0 < ε ∧ ‖Λ k - movingWindowParamAvg Λ Z k‖ < ε) := rfl

@[simp, grind =]
theorem isStoppingCriterionMet_iff {q : ℕ} (Λ : ℕ → EuclideanSpace ℝ (Fin q)) (Z : ℕ) (ε : ℝ)
    (k : ℕ) :
    IsStoppingCriterionMet Λ Z ε k ↔
      0 < Z ∧ Z ≤ k ∧ 0 < ε ∧ ‖Λ k - movingWindowParamAvg Λ Z k‖ < ε := Iff.rfl

/-- On a constant parameter trajectory, the moving-window average equals the constant whenever
$0 < Z \le k$. -/
theorem movingWindowParamAvg_const {q : ℕ} (c : EuclideanSpace ℝ (Fin q)) {Z k : ℕ}
    (hZ : 0 < Z) (hk : Z ≤ k) : movingWindowParamAvg (fun _ ↦ c) Z k = c := by
  have hcard : (Finset.Ico (k - Z) k).card = Z := by rw [Nat.card_Ico]; omega
  rw [movingWindowParamAvg, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hZ.ne'), one_smul]

/-- A constant parameter trajectory satisfies the stabilization stopping criterion at every epoch
$k \ge Z > 0$ for every positive tolerance $\varepsilon > 0$. -/
theorem isStoppingCriterionMet_const {q : ℕ} (c : EuclideanSpace ℝ (Fin q)) {Z k : ℕ} {ε : ℝ}
    (hZ : 0 < Z) (hk : Z ≤ k) (hε : 0 < ε) :
    IsStoppingCriterionMet (fun _ ↦ c) Z ε k := by
  refine ⟨hZ, hk, hε, ?_⟩; rw [movingWindowParamAvg_const c hZ hk, sub_self, norm_zero]; exact hε

/-- Any parameter trajectory $\Lambda^{(k)}$ that converges in $\mathbb{R}^q$ eventually satisfies
the moving-window stabilization stopping criterion for every window $Z > 0$ and tolerance
$\varepsilon > 0$. -/
theorem eventually_isStoppingCriterionMet_of_tendsto {q : ℕ}
    {Λ : ℕ → EuclideanSpace ℝ (Fin q)} {ΛLim : EuclideanSpace ℝ (Fin q)} {Z : ℕ} {ε : ℝ}
    (hZ : 0 < Z) (hε : 0 < ε) (hLim : Tendsto Λ atTop (nhds ΛLim)) :
    ∀ᶠ k in atTop, IsStoppingCriterionMet Λ Z ε k := by
  rw [Metric.tendsto_atTop] at hLim
  obtain ⟨N, hN⟩ := hLim (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]
  refine ⟨N + Z, fun k hk ↦ ⟨hZ, by omega, hε, ?_⟩⟩
  have hZpos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.2 hZ
  have hcard : (Finset.Ico (k - Z) k).card = Z := by rw [Nat.card_Ico]; omega
  have hrewrite : Λ k - movingWindowParamAvg Λ Z k =
      (Z : ℝ)⁻¹ • ∑ j ∈ Finset.Ico (k - Z) k, (Λ k - Λ j) := by
    rw [movingWindowParamAvg, Finset.sum_sub_distrib, Finset.sum_const, hcard,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hZpos.ne', one_smul]
  rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZpos.le)]
  refine (inv_mul_lt_iff₀ hZpos).2 ?_
  calc
    ‖∑ j ∈ Finset.Ico (k - Z) k, (Λ k - Λ j)‖
        ≤ ∑ j ∈ Finset.Ico (k - Z) k, ‖Λ k - Λ j‖ := norm_sum_le _ _
    _ < ∑ _j ∈ Finset.Ico (k - Z) k, ε := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.2 (by omega)) fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have h1 : ‖Λ k - ΛLim‖ < ε / 2 := by simpa [dist_eq_norm] using hN k (by omega)
        have h2 : ‖Λ j - ΛLim‖ < ε / 2 := by simpa [dist_eq_norm] using hN j (by omega)
        have hsub : Λ k - Λ j = (Λ k - ΛLim) - (Λ j - ΛLim) := by abel
        linarith [hsub ▸ norm_sub_le (Λ k - ΛLim) (Λ j - ΛLim)]
    _ = (Z : ℝ) * ε := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- A persistently oscillating parameter sequence $k \mapsto (-1)^k e_0$ has jump norm $2$ against
its unit-window average and therefore never triggers `IsStoppingCriterionMet` with $Z = 1$ and
$\varepsilon = 1$ at any epoch $k \ge 1$. -/
theorem not_isStoppingCriterionMet_oscillating {q : ℕ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsStoppingCriterionMet
        (fun n ↦ (-1 : ℝ) ^ n • EuclideanSpace.single (⟨0, hq⟩ : Fin q) (1 : ℝ)) 1 1 k := by
  rintro ⟨_, _, _, hlt⟩
  let m := k - 1; let idx : Fin q := ⟨0, hq⟩
  have hIco : Finset.Ico (k - 1) k = {m} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have havg : movingWindowParamAvg
      (fun n ↦ (-1 : ℝ) ^ n • EuclideanSpace.single idx (1 : ℝ)) 1 k =
      (-1 : ℝ) ^ m • EuclideanSpace.single idx (1 : ℝ) := by simp [movingWindowParamAvg, hIco]
  rw [havg] at hlt
  change ‖(-1 : ℝ) ^ k • EuclideanSpace.single idx (1 : ℝ) -
    (-1 : ℝ) ^ m • EuclideanSpace.single idx (1 : ℝ)‖ < 1 at hlt
  have hdiff : (-1 : ℝ) ^ k - (-1 : ℝ) ^ m = (-2 : ℝ) * (-1 : ℝ) ^ m := by
    rw [show k = m + 1 by omega, pow_succ]; ring
  have hnorm_e0 : ‖(EuclideanSpace.single idx (1 : ℝ) : EuclideanSpace ℝ (Fin q))‖ = 1 := by simp
  rw [← sub_smul, hdiff, norm_smul, hnorm_e0, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos two_pos, abs_pow, abs_neg, abs_one, one_pow, mul_one] at hlt
  linarith

/-! ### Abstract HYCO empirical, space-time, and ghost-point loss functionals -/

/-- Abstract HYCO regularized empirical loss functional
$\mathscr{L}(\theta) := \frac{1}{M} \sum_{i=1}^M \ell(u_{\mathrm{model}}(\theta, x_i), u^\star(x_i))
+ \mathscr{P}(\theta)$, instantiating both $\mathscr{L}_{\mathrm{phy}}(\Lambda)$ and
$\mathscr{L}_{\mathrm{syn}}(\Theta)$. -/
def hycoEmpiricalLoss {X E P : Type*} {M : ℕ} (ell : E → E → ℝ) (reg : P → ℝ)
    (xObs : Fin M → X) (uStar : X → E) (uModel : P → X → E) (p : P) : ℝ :=
  (M : ℝ)⁻¹ * (∑ i : Fin M, ell (uModel p (xObs i)) (uStar (xObs i))) + reg p

theorem hycoEmpiricalLoss_def {X E P : Type*} {M : ℕ} (ell : E → E → ℝ) (reg : P → ℝ)
    (xObs : Fin M → X) (uStar : X → E) (uModel : P → X → E) (p : P) :
    hycoEmpiricalLoss ell reg xObs uStar uModel p =
      (M : ℝ)⁻¹ * (∑ i : Fin M, ell (uModel p (xObs i)) (uStar (xObs i))) + reg p := rfl

/-- The abstract HYCO empirical loss is nonnegative whenever the pointwise mismatch $\ell$ and
regularization $\mathscr{P}$ are nonnegative. -/
theorem hycoEmpiricalLoss_nonneg {X E P : Type*} {M : ℕ} {ell : E → E → ℝ} {reg : P → ℝ}
    (hell : ∀ y₁ y₂, 0 ≤ ell y₁ y₂) (hreg : ∀ p, 0 ≤ reg p)
    (xObs : Fin M → X) (uStar : X → E) (uModel : P → X → E) (p : P) :
    0 ≤ hycoEmpiricalLoss ell reg xObs uStar uModel p :=
  add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ hell _ _)) (hreg p)

/-- With squared-norm pointwise mismatch $\ell(y_1, y_2) = \|y_1 - y_2\|^2$ and zero parameter
regularization, `hycoEmpiricalLoss` coincides identically with `dataDiscrepancyError`. -/
@[simp]
theorem hycoEmpiricalLoss_sqNorm_zero {X E P : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (xObs : Fin M → X) (uStar : X → E) (uModel : P → X → E) (p : P) :
    hycoEmpiricalLoss (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (fun _ ↦ 0) xObs uStar uModel p =
      dataDiscrepancyError xObs (uModel p) uStar := by
  simp [hycoEmpiricalLoss, dataDiscrepancyError]

/-- Abstract HYCO continuous space-time interaction loss
$\mathscr{L}_{\mathrm{int}} := \int_0^T \int_\Omega \ell_{\mathrm{int}}(u_{\mathrm{syn}}(x, t),
u_{\mathrm{phy}}(x, t)) \, dx \, dt$ over $\Omega \subset \mathbb{R}^d$ and $[0, T]$. -/
def hycoSpaceTimeInteractionLoss {d : ℕ} {E : Type*} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ellInt : E → E → ℝ)
    (uSyn uPhy : EuclideanSpace ℝ (Fin d) → ℝ → E) : ℝ :=
  ∫ t in Icc 0 T, ∫ x in Ω, ellInt (uSyn x t) (uPhy x t)

theorem hycoSpaceTimeInteractionLoss_def {d : ℕ} {E : Type*} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ellInt : E → E → ℝ)
    (uSyn uPhy : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    hycoSpaceTimeInteractionLoss T Ω ellInt uSyn uPhy =
      ∫ t in Icc 0 T, ∫ x in Ω, ellInt (uSyn x t) (uPhy x t) := rfl

/-- The continuous space-time interaction loss is nonnegative whenever the pointwise interaction
discrepancy $\ell_{\mathrm{int}}$ is nonnegative. -/
theorem hycoSpaceTimeInteractionLoss_nonneg {d : ℕ} {E : Type*} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {ellInt : E → E → ℝ}
    (hell : ∀ y₁ y₂, 0 ≤ ellInt y₁ y₂)
    (uSyn uPhy : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    0 ≤ hycoSpaceTimeInteractionLoss T Ω ellInt uSyn uPhy :=
  integral_nonneg fun t ↦ integral_nonneg fun x ↦ hell (uSyn x t) (uPhy x t)

/-- The continuous space-time interaction loss vanishes on identical predictions whenever
$\ell_{\mathrm{int}}(y, y) = 0$ for all $y$. -/
@[simp]
theorem hycoSpaceTimeInteractionLoss_self_of_diag_zero {d : ℕ} {E : Type*} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {ellInt : E → E → ℝ}
    (hdiag : ∀ y, ellInt y y = 0) (u : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    hycoSpaceTimeInteractionLoss T Ω ellInt u u = 0 := by
  simp [hycoSpaceTimeInteractionLoss, hdiag]

/-- Discrete Random-Batch-Method ghost-point interaction loss
$\mathcal{L}_{\mathrm{int}} := \frac{1}{H} \sum_{h=1}^H \|u_{\mathrm{syn}}(x_h^G) -
u_{\mathrm{phy}}(x_h^G)\|^2$. -/
def hycoGhostInteractionLoss {X E : Type*} [SeminormedAddCommGroup E] {H : ℕ}
    (xGhost : Fin H → X) (uSyn uPhy : X → E) : ℝ :=
  (H : ℝ)⁻¹ * ∑ h : Fin H, ‖uSyn (xGhost h) - uPhy (xGhost h)‖ ^ 2

theorem hycoGhostInteractionLoss_def {X E : Type*} [SeminormedAddCommGroup E] {H : ℕ}
    (xGhost : Fin H → X) (uSyn uPhy : X → E) :
    hycoGhostInteractionLoss xGhost uSyn uPhy =
      (H : ℝ)⁻¹ * ∑ h : Fin H, ‖uSyn (xGhost h) - uPhy (xGhost h)‖ ^ 2 := rfl

/-- The ghost-point interaction loss is the empirical mean-squared discrepancy evaluated on the
ghost sensors. -/
theorem hycoGhostInteractionLoss_eq_dataDiscrepancyError {X E : Type*}
    [SeminormedAddCommGroup E] {H : ℕ} (xGhost : Fin H → X) (uSyn uPhy : X → E) :
    hycoGhostInteractionLoss xGhost uSyn uPhy = dataDiscrepancyError xGhost uSyn uPhy := rfl

/-- The ghost-point interaction loss is nonnegative. -/
theorem hycoGhostInteractionLoss_nonneg {X E : Type*} [SeminormedAddCommGroup E] {H : ℕ}
    (xGhost : Fin H → X) (uSyn uPhy : X → E) :
    0 ≤ hycoGhostInteractionLoss xGhost uSyn uPhy :=
  dataDiscrepancyError_nonneg xGhost uSyn uPhy

/-- The ghost-point interaction loss is symmetric between synthetic and physical predictions. -/
theorem hycoGhostInteractionLoss_symm {X E : Type*} [SeminormedAddCommGroup E] {H : ℕ}
    (xGhost : Fin H → X) (uSyn uPhy : X → E) :
    hycoGhostInteractionLoss xGhost uSyn uPhy = hycoGhostInteractionLoss xGhost uPhy uSyn :=
  dataDiscrepancyError_symm xGhost uSyn uPhy

/-- For $H > 0$ ghost points in a normed group, the ghost-point interaction loss vanishes iff
the synthetic and physical predictions agree at every ghost point. -/
theorem hycoGhostInteractionLoss_eq_zero_iff {X E : Type*} [NormedAddCommGroup E] {H : ℕ}
    (hH : 0 < H) (xGhost : Fin H → X) (uSyn uPhy : X → E) :
    hycoGhostInteractionLoss xGhost uSyn uPhy = 0 ↔
      ∀ h : Fin H, uSyn (xGhost h) = uPhy (xGhost h) :=
  dataDiscrepancyError_eq_zero_iff hH xGhost uSyn uPhy

/-! ### Benchmark PDE operators: heterogeneous Helmholtz coefficients and LWR Greenshields flux -/

/-- Unit-shifted Gaussian bump field $\kappa(x; \alpha, c) = 1 + \alpha e^{-\|x - c\|^2}$ in the
heterogeneous Helmholtz inverse problem. -/
def helmholtzGaussianCoeff {d : ℕ} (α : ℝ) (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + α * Real.exp (-‖x - c‖ ^ 2)

theorem helmholtzGaussianCoeff_def {d : ℕ} (α : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    helmholtzGaussianCoeff α c x = 1 + α * Real.exp (-‖x - c‖ ^ 2) := rfl

@[simp, grind =]
theorem helmholtzGaussianCoeff_apply {d : ℕ} (α : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    helmholtzGaussianCoeff α c x = 1 + α * Real.exp (-‖x - c‖ ^ 2) := rfl

/-- At the Gaussian center $x = c$, the Helmholtz coefficient equals $1 + \alpha$. -/
theorem helmholtzGaussianCoeff_self {d : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    helmholtzGaussianCoeff α c c = 1 + α := by simp

/-- Smooth forcing field $f(x_1, x_2) = 10 \sin(x_1) \cos(x_2)$ of the two-dimensional Helmholtz
benchmark. -/
def helmholtzForcing (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 10 * Real.sin (x 0) * Real.cos (x 1)

theorem helmholtzForcing_def (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzForcing x = 10 * Real.sin (x 0) * Real.cos (x 1) := rfl

@[simp, grind =]
theorem helmholtzForcing_apply (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzForcing x = 10 * Real.sin (x 0) * Real.cos (x 1) := rfl

/-- The unit-shifted Gaussian Helmholtz coefficient field is smooth ($C^\infty$) on
$\mathbb{R}^d$. -/
theorem contDiff_helmholtzGaussianCoeff {d : ℕ} (α : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (helmholtzGaussianCoeff α c) :=
  contDiff_const.add (contDiff_const.mul
    (Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg)))

/-- The two-dimensional Helmholtz benchmark forcing $f(x_1, x_2) = 10 \sin(x_1) \cos(x_2)$ is
smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_helmholtzForcing : ContDiff ℝ ⊤ helmholtzForcing :=
  (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_piLp_apply 2))).mul
    (Real.contDiff_cos.comp (contDiff_piLp_apply 2))

/-- Global lower bound $\min(1 + \alpha, 1) \le 1 + \alpha e^{-\|x - c\|^2}$ across all
$x \in \mathbb{R}^d$. -/
theorem min_le_helmholtzGaussianCoeff {d : ℕ} (α : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    min (1 + α) 1 ≤ helmholtzGaussianCoeff α c x := by
  have hexp_pos : 0 < Real.exp (-‖x - c‖ ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-‖x - c‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  unfold helmholtzGaussianCoeff
  rcases le_or_gt 0 α with hα | hα
  · exact (min_le_right _ _).trans (le_add_of_nonneg_right (mul_nonneg hα hexp_pos.le))
  · exact (min_le_left _ _).trans (by nlinarith)

/-- Global upper bound $1 + \alpha e^{-\|x - c\|^2} \le \max(1 + \alpha, 1)$ across all
$x \in \mathbb{R}^d$. -/
theorem helmholtzGaussianCoeff_le_max {d : ℕ} (α : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    helmholtzGaussianCoeff α c x ≤ max (1 + α) 1 := by
  have hexp_pos : 0 < Real.exp (-‖x - c‖ ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-‖x - c‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
  unfold helmholtzGaussianCoeff
  rcases le_or_gt 0 α with hα | hα
  · exact (by nlinarith : 1 + α * Real.exp (-‖x - c‖ ^ 2) ≤ 1 + α).trans (le_max_left _ _)
  · exact (by nlinarith : 1 + α * Real.exp (-‖x - c‖ ^ 2) ≤ 1).trans (le_max_right _ _)

/-- Uniform ellipticity lower bound: whenever $\alpha > -1$, the Gaussian coefficient field is
uniformly bounded below on $\mathbb{R}^d$ by the strictly positive constant
$\min(1 + \alpha, 1) > 0$. -/
theorem helmholtzGaussianCoeff_uniform_elliptic {d : ℕ} {α : ℝ} (hα : -1 < α)
    (c : EuclideanSpace ℝ (Fin d)) :
    0 < min (1 + α) 1 ∧ ∀ x, min (1 + α) 1 ≤ helmholtzGaussianCoeff α c x :=
  ⟨lt_min (by linarith) one_pos, min_le_helmholtzGaussianCoeff α c⟩

/-- Greenshields macroscopic traffic flux $F(\rho; v_{\max}, \rho_{\max}) =
v_{\max} \rho (1 - \rho / \rho_{\max})$ of the Lighthill–Whitham–Richards conservation law. -/
def greenshieldsFlux (vMax ρMax ρ : ℝ) : ℝ := vMax * ρ * (1 - ρ / ρMax)

theorem greenshieldsFlux_def (vMax ρMax ρ : ℝ) :
    greenshieldsFlux vMax ρMax ρ = vMax * ρ * (1 - ρ / ρMax) := rfl

@[simp, grind =]
theorem greenshieldsFlux_apply (vMax ρMax ρ : ℝ) :
    greenshieldsFlux vMax ρMax ρ = vMax * ρ * (1 - ρ / ρMax) := rfl

/-- At empty-road density $\rho = 0$, the Greenshields traffic flux vanishes. -/
theorem greenshieldsFlux_zero (vMax ρMax : ℝ) : greenshieldsFlux vMax ρMax 0 = 0 := by simp

/-- At maximum jam density $\rho = \rho_{\max} \neq 0$, the Greenshields traffic flux vanishes. -/
theorem greenshieldsFlux_self (vMax : ℝ) {ρMax : ℝ} (hρ : ρMax ≠ 0) :
    greenshieldsFlux vMax ρMax ρMax = 0 := by simp [greenshieldsFlux, div_self hρ]

/-- Characteristic wave speed $F'(\rho) = v_{\max} (1 - 2 \rho / \rho_{\max})$ of the Greenshields
traffic flux when $\rho_{\max} \neq 0$. -/
theorem hasDerivAt_greenshieldsFlux (vMax : ℝ) {ρMax : ℝ} (hρ : ρMax ≠ 0) (ρ : ℝ) :
    HasDerivAt (greenshieldsFlux vMax ρMax) (vMax * (1 - 2 * ρ / ρMax)) ρ := by
  have hd : HasDerivAt (greenshieldsFlux vMax ρMax)
      (vMax * 1 * (1 - ρ / ρMax) + vMax * ρ * (0 - 1 / ρMax)) ρ :=
    ((hasDerivAt_id ρ).const_mul vMax).mul
      ((hasDerivAt_const ρ 1).sub ((hasDerivAt_id ρ).div_const ρMax))
  have hval : vMax * 1 * (1 - ρ / ρMax) + vMax * ρ * (0 - 1 / ρMax) =
      vMax * (1 - 2 * ρ / ρMax) := by field_simp [hρ]; ring
  rwa [hval] at hd

/-- For $v_{\max} > 0$ and $\rho_{\max} > 0$, the Greenshields flux has constant negative second
derivative $-2 v_{\max} / \rho_{\max} < 0$ and is therefore strictly concave on $\mathbb{R}$. -/
theorem strictConcaveOn_greenshieldsFlux {vMax ρMax : ℝ} (hv : 0 < vMax) (hρ : 0 < ρMax) :
    StrictConcaveOn ℝ univ (greenshieldsFlux vMax ρMax) := by
  have hcont : Continuous (greenshieldsFlux vMax ρMax) := by unfold greenshieldsFlux; fun_prop
  refine strictConcaveOn_univ_of_deriv2_neg hcont fun x ↦ ?_
  have hderiv1 : deriv (greenshieldsFlux vMax ρMax) = fun y ↦ vMax * (1 - 2 * y / ρMax) :=
    funext fun y ↦ (hasDerivAt_greenshieldsFlux vMax hρ.ne' y).deriv
  have hderiv2 : HasDerivAt (fun y : ℝ ↦ vMax * (1 - 2 * y / ρMax)) (-2 * vMax / ρMax) x := by
    have hd : HasDerivAt (fun y : ℝ ↦ vMax * (1 - 2 * y / ρMax)) (vMax * (0 - 2 * 1 / ρMax)) x :=
      ((hasDerivAt_const x 1).sub (((hasDerivAt_id x).const_mul 2).div_const ρMax)).const_mul vMax
    rwa [show vMax * (0 - 2 * 1 / ρMax) = -2 * vMax / ρMax by field_simp [hρ.ne']; ring] at hd
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1, hderiv2.deriv]
  exact div_neg_of_neg_of_pos (by linarith) hρ

/-- At half maximum density $\rho = \rho_{\max} / 2$ ($\rho_{\max} \neq 0$), the Greenshields
flux attains the road capacity $v_{\max} \rho_{\max} / 4$. -/
theorem greenshieldsFlux_half_max (vMax : ℝ) {ρMax : ℝ} (hρ : ρMax ≠ 0) :
    greenshieldsFlux vMax ρMax (ρMax / 2) = vMax * ρMax / 4 := by
  unfold greenshieldsFlux; field_simp [hρ]; ring

/-- Global capacity upper bound: for $v_{\max} \ge 0$ and $\rho_{\max} > 0$,
$F(\rho; v_{\max}, \rho_{\max}) \le v_{\max} \rho_{\max} / 4$ for every $\rho \in \mathbb{R}$. -/
theorem greenshieldsFlux_le_quarter_mul {vMax ρMax : ℝ} (hv : 0 ≤ vMax) (hρ : 0 < ρMax) (ρ : ℝ) :
    greenshieldsFlux vMax ρMax ρ ≤ vMax * ρMax / 4 := by
  have hident : vMax * ρMax / 4 - greenshieldsFlux vMax ρMax ρ =
      (vMax / ρMax) * (ρ - ρMax / 2) ^ 2 := by unfold greenshieldsFlux; field_simp [hρ.ne']; ring
  linarith [mul_nonneg (div_nonneg hv hρ.le) (sq_nonneg (ρ - ρMax / 2))]

/-- Strict global maximum characterization: for $v_{\max} > 0$ and $\rho_{\max} > 0$,
$\rho = \rho_{\max} / 2$ is the unique global maximizer of `greenshieldsFlux`, with strict
inequality $F(\rho) < v_{\max} \rho_{\max} / 4$ whenever $\rho \neq \rho_{\max} / 2$. -/
theorem greenshieldsFlux_lt_quarter_mul {vMax ρMax ρ : ℝ} (hv : 0 < vMax) (hρ : 0 < ρMax)
    (hne : ρ ≠ ρMax / 2) : greenshieldsFlux vMax ρMax ρ < vMax * ρMax / 4 := by
  have hident : vMax * ρMax / 4 - greenshieldsFlux vMax ρMax ρ =
      (vMax / ρMax) * (ρ - ρMax / 2) ^ 2 := by unfold greenshieldsFlux; field_simp [hρ.ne']; ring
  linarith [mul_pos (div_pos hv hρ) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))]

end

end Papers.arxiv_2509_14123
