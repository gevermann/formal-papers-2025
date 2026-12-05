module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Safder, Bum Jun Kim, "MAGDrop:
   Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees", arXiv:2510.18410
   (v3), https://arxiv.org/abs/2510.18410. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# MAGDrop and MAGDrop-Subspace Core Definitions

Shared definitions, canonical Mathlib/PaperLib carriers, hyperparameters, classifier head,
Gaussian full-head and subspace priors/posteriors, Gibbs risks, and binary KL inversion for
Adeel Safder and Bum Jun Kim, *"MAGDrop: Momentum Adaptive Gradient Dropout With Provable
Generalization Guarantees"* (`arXiv:2510.18410v3`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 3: Hyperparameters -/

/-- Default full-head base variance $\sigma_{\mathrm{base}}^2 = 10^{-4}$. -/
def defaultSigmaBaseSq : ℝ := 1 / 10000
/-- Default EMA momentum coefficient $\beta = 0.9$. -/
def defaultBeta : ℝ := 9 / 10
/-- Default variance-multiplier adaptation coefficient $c = 0.30$. -/
def defaultAdaptCoeff : ℝ := 3 / 10
/-- Default minimum variance multiplier $\gamma_{\min} = 0.95$. -/
def defaultGammaMin : ℝ := 19 / 20
/-- Default maximum variance multiplier $\gamma_{\max} = 1.05$. -/
def defaultGammaMax : ℝ := 21 / 20
/-- Default latent-mean learning rate $\eta_z = 10^{-5}$. -/
def defaultLatentLR : ℝ := 1 / 100000
/-- Full-head prior variance $\sigma_{\mathrm{prior}}^2 = 1 / d$. -/
def fullHeadPriorVar (d : ℕ) : ℝ := 1 / (d : ℝ)
/-- Latent subspace prior variance $\tau^2 = 1 / r$. -/
def subspacePriorVar (r : ℕ) : ℝ := 1 / (r : ℝ)
/-- Latent subspace base posterior variance $\sigma_{z,\mathrm{base}}^2 = \tau^2 / 2$. -/
def subspaceBaseVar (r : ℕ) : ℝ := 1 / (2 * (r : ℝ))

@[simp] theorem defaultSigmaBaseSq_def : defaultSigmaBaseSq = 1 / 10000 := by rfl
@[simp] theorem defaultBeta_def : defaultBeta = 9 / 10 := by rfl
@[simp] theorem defaultAdaptCoeff_def : defaultAdaptCoeff = 3 / 10 := by rfl
@[simp] theorem defaultGammaMin_def : defaultGammaMin = 19 / 20 := by rfl
@[simp] theorem defaultGammaMax_def : defaultGammaMax = 21 / 20 := by rfl
@[simp] theorem defaultLatentLR_def : defaultLatentLR = 1 / 100000 := by rfl
@[simp] theorem fullHeadPriorVar_def (d : ℕ) : fullHeadPriorVar d = 1 / (d : ℝ) := by rfl
@[simp] theorem subspacePriorVar_def (r : ℕ) : subspacePriorVar r = 1 / (r : ℝ) := by rfl
@[simp] theorem subspaceBaseVar_def (r : ℕ) : subspaceBaseVar r = 1 / (2 * (r : ℝ)) := by rfl

/-! ### Section 3 (`sec:method`): Gradient-Momentum Adaptation and Variance Multiplier -/

/-- Per-unit mean absolute gradient $g_j = \frac{1}{d} \sum_{i=1}^d |\mathrm{grad}_{j,i}|$. -/
def meanAbsGrad {K d : ℕ} (grad : Matrix (Fin K) (Fin d) ℝ) (j : Fin K) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, |grad j i|

@[simp] theorem meanAbsGrad_def {K d : ℕ} (grad : Matrix (Fin K) (Fin d) ℝ) (j : Fin K) :
    meanAbsGrad grad j = (d : ℝ)⁻¹ * ∑ i : Fin d, |grad j i| := by rfl

/-- Single-step EMA update $m_t = \beta m_{t-1} + (1 - \beta) g_t$. -/
def momentumStep (β m g : ℝ) : ℝ := β * m + (1 - β) * g

@[simp] theorem momentumStep_def (β m g : ℝ) :
    momentumStep β m g = β * m + (1 - β) * g := by rfl

/-- Multi-step per-coordinate EMA trajectory initialized at $m_0$ with stream $g$. -/
def momentumSeq {K : ℕ} (β : ℝ) (m₀ : Fin K → ℝ) (g : ℕ → Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => m₀
  | t + 1 => fun j ↦ momentumStep β (momentumSeq β m₀ g t j) (g (t + 1) j)

@[simp] theorem momentumSeq_zero {K : ℕ} (β : ℝ) (m₀ : Fin K → ℝ) (g : ℕ → Fin K → ℝ) :
    momentumSeq β m₀ g 0 = m₀ := by rfl
@[simp] theorem momentumSeq_succ {K : ℕ} (β : ℝ) (m₀ : Fin K → ℝ) (g : ℕ → Fin K → ℝ)
    (t : ℕ) :
    momentumSeq β m₀ g (t + 1) =
      fun j ↦ momentumStep β (momentumSeq β m₀ g t j) (g (t + 1) j) := by rfl

/-- Cross-unit mean momentum $\bar{m} = \frac{1}{K} \sum_{k=1}^K m_k$. -/
def meanMomentum {K : ℕ} (m : Fin K → ℝ) : ℝ := (K : ℝ)⁻¹ * ∑ k : Fin K, m k

@[simp] theorem meanMomentum_def {K : ℕ} (m : Fin K → ℝ) :
    meanMomentum m = (K : ℝ)⁻¹ * ∑ k : Fin K, m k := by rfl

/-- Zero-safe normalized momentum (Eq. `eq:momentum-normalization`). -/
def normMomentum {K : ℕ} (m : Fin K → ℝ) (j : Fin K) : ℝ :=
  if 0 < meanMomentum m then m j / meanMomentum m else 1

@[simp] theorem normMomentum_def {K : ℕ} (m : Fin K → ℝ) (j : Fin K) :
    normMomentum m j = if 0 < meanMomentum m then m j / meanMomentum m else 1 := by rfl

/-- Hard clamp to $[lo, hi]$. -/
def clampVal (x lo hi : ℝ) : ℝ := min (max x lo) hi

@[simp] theorem clampVal_def (x lo hi : ℝ) : clampVal x lo hi = min (max x lo) hi := by rfl

/-- Variance multiplier update $\gamma_j = \mathrm{clamp}(1 - c(\tilde{m}_j - 1), \gamma_{\min},
\gamma_{\max})$ (Eq. `eq:gamma_update`). -/
def gammaUpdate {K : ℕ} (c γMin γMax : ℝ) (m : Fin K → ℝ) (j : Fin K) : ℝ :=
  clampVal (1 - c * (normMomentum m j - 1)) γMin γMax

@[simp] theorem gammaUpdate_def {K : ℕ} (c γMin γMax : ℝ) (m : Fin K → ℝ) (j : Fin K) :
    gammaUpdate c γMin γMax m j =
      clampVal (1 - c * (normMomentum m j - 1)) γMin γMax := by rfl

/-- Full-head per-unit posterior variance $\sigma_j^2 = \sigma_{\mathrm{base}}^2 \cdot \gamma_j$. -/
def unitPosteriorVar (σBaseSq γ : ℝ) : ℝ := σBaseSq * γ
/-- Latent per-direction posterior variance $\sigma_{z,i}^2 = (\tau^2 / 2) \cdot \gamma_i$. -/
def subspacePosteriorVar (τSq γ : ℝ) : ℝ := (τSq / 2) * γ

@[simp] theorem unitPosteriorVar_def (σBaseSq γ : ℝ) :
    unitPosteriorVar σBaseSq γ = σBaseSq * γ := by rfl
@[simp] theorem subspacePosteriorVar_def (τSq γ : ℝ) :
    subspacePosteriorVar τSq γ = (τSq / 2) * γ := by rfl

/-! ### Classifier Head, Vectorization, and Gaussian Priors / Posteriors -/

/-- Row-stacking vectorization $\mathrm{vec}(W) \in \mathbb{R}^{Kd}$ for
$W \in \mathbb{R}^{K \times d}$. -/
def vecMatrix {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ) : Fin (K * d) → ℝ :=
  fun idx ↦ W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Inverse row-stacking $\mathrm{reshape}(w) \in \mathbb{R}^{K \times d}$ for
$w \in \mathbb{R}^{Kd}$. -/
def reshapeVec {K d : ℕ} (w : Fin (K * d) → ℝ) : Matrix (Fin K) (Fin d) ℝ :=
  Matrix.of fun j i ↦ w (finProdFinEquiv (j, i))

@[simp] theorem vecMatrix_apply {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ)
    (idx : Fin (K * d)) :
    vecMatrix W idx = W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl
@[simp] theorem reshapeVec_apply {K d : ℕ} (w : Fin (K * d) → ℝ) (j : Fin K) (i : Fin d) :
    reshapeVec w j i = w (finProdFinEquiv (j, i)) := by rfl

/-- Linear classifier head logits $W f(x) + b \in \mathbb{R}^K$. -/
def headLogits {𝒳 : Type*} {K d : ℕ} (f : 𝒳 → EuclideanSpace ℝ (Fin d))
    (b : Fin K → ℝ) (W : Matrix (Fin K) (Fin d) ℝ) (x : 𝒳) : Fin K → ℝ :=
  fun j ↦ (∑ i : Fin d, W j i * f x i) + b j

@[simp] theorem headLogits_apply {𝒳 : Type*} {K d : ℕ}
    (f : 𝒳 → EuclideanSpace ℝ (Fin d)) (b : Fin K → ℝ)
    (W : Matrix (Fin K) (Fin d) ℝ) (x : 𝒳) (j : Fin K) :
    headLogits f b W x j = (∑ i : Fin d, W j i * f x i) + b j := by rfl

/-- Deterministic smallest-index argmax classifier on `Fin (n + 1) → ℝ`. -/
def argmaxFin : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, f =>
    let j := argmaxFin (fun i : Fin (n + 1) ↦ f i.castSucc)
    if f j.castSucc < f (Fin.last (n + 1)) then Fin.last (n + 1) else j.castSucc

/-- Deterministic argmax classifier `argmaxClass` for `0 < K` via `argmaxFin`. -/
def argmaxClass {K : ℕ} [NeZero K] (logits : Fin K → ℝ) : Fin K :=
  match K, NeZero.ne K with
  | _ + 1, _ => argmaxFin logits

@[simp] theorem argmaxFin_zero (f : Fin 1 → ℝ) : argmaxFin f = 0 := by rfl
@[simp] theorem argmaxFin_succ {n : ℕ} (f : Fin (n + 2) → ℝ) :
    argmaxFin f =
      let j := argmaxFin (fun i : Fin (n + 1) ↦ f i.castSucc)
      if f j.castSucc < f (Fin.last (n + 1)) then Fin.last (n + 1) else j.castSucc := by rfl
@[simp] theorem argmaxClass_succ {n : ℕ} (logits : Fin (n + 1) → ℝ) :
    argmaxClass logits = argmaxFin logits := by rfl

/-- Multiclass $0$--$1$ loss $\mathbf{1}[\hat{y} \neq y]$. -/
def zeroOneLoss {𝒴 : Type*} [DecidableEq 𝒴] (yHat y : 𝒴) : ℝ :=
  if yHat = y then 0 else 1

@[simp] theorem zeroOneLoss_def {𝒴 : Type*} [DecidableEq 𝒴] (yHat y : 𝒴) :
    zeroOneLoss yHat y = if yHat = y then 0 else 1 := by rfl

/-- Full-head factorized Gaussian prior $\bigotimes_{j,i} \mathcal{N}(\mu^{(0)}_{j,i},
\sigma_{\mathrm{prior}}^2)$. -/
def fullHeadPrior {K d : ℕ} (μ₀ : Matrix (Fin K) (Fin d) ℝ) (σPriorSq : ℝ≥0) :
    Measure (Fin (K * d) → ℝ) :=
  Measure.pi fun idx ↦ gaussianReal (vecMatrix μ₀ idx) σPriorSq

/-- Full-head factorized Gaussian posterior $\bigotimes_{j,i} \mathcal{N}(\mu_{j,i},
\sigma_j^2)$. -/
def fullHeadPosterior {K d : ℕ} (μ : Matrix (Fin K) (Fin d) ℝ) (σSq : Fin K → ℝ≥0) :
    Measure (Fin (K * d) → ℝ) :=
  Measure.pi fun idx ↦ gaussianReal (vecMatrix μ idx) (σSq (finProdFinEquiv.symm idx).1)

/-- Affine subspace embedding $z \mapsto \mathrm{vec}(W_0) + U z$
(Eq. `eq:subspace_posterior`). -/
def subspaceMap {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (z : Fin r → ℝ) : Fin (K * d) → ℝ :=
  vecMatrix W₀ + U *ᵥ z

/-- Latent isotropic Gaussian prior $\mathcal{N}(0, \tau^2 I_r)$. -/
def subspaceLatentPrior (r : ℕ) (τSq : ℝ≥0) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 τSq

/-- Latent diagonal Gaussian posterior
$\mathcal{N}(\mu_z, \mathrm{diag}(\sigma_{z,1}^2, \dots, \sigma_{z,r}^2))$. -/
def subspaceLatentPosterior {r : ℕ} (μz : Fin r → ℝ) (σzSq : Fin r → ℝ≥0) :
    Measure (Fin r → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (μz i) (σzSq i)

/-- Weight-space subspace prior pushed forward through `subspaceMap W₀ U`. -/
def subspacePrior {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (τSq : ℝ≥0) : Measure (Fin (K * d) → ℝ) :=
  (subspaceLatentPrior r τSq).map (subspaceMap W₀ U)

/-- Weight-space subspace posterior pushed forward through `subspaceMap W₀ U`. -/
def subspacePosterior {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (μz : Fin r → ℝ) (σzSq : Fin r → ℝ≥0) :
    Measure (Fin (K * d) → ℝ) :=
  (subspaceLatentPosterior μz σzSq).map (subspaceMap W₀ U)

/-- Single-coordinate Gaussian KL term
$\frac{1}{2}(\frac{\sigma^2 +
  (\mu - \mu_0)^2}{\sigma_0^2} - 1 - \log\frac{\sigma^2}{\sigma_0^2})$. -/
def gaussianKLTerm (σSq μ μ₀ σPriorSq : ℝ) : ℝ :=
  2⁻¹ * ((σSq + (μ - μ₀) ^ 2) / σPriorSq - 1 - Real.log (σSq / σPriorSq))

@[simp] theorem subspaceMap_def {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (z : Fin r → ℝ) :
    subspaceMap W₀ U z = vecMatrix W₀ + U *ᵥ z := by rfl
@[simp] theorem fullHeadPrior_def {K d : ℕ} (μ₀ : Matrix (Fin K) (Fin d) ℝ)
    (σPriorSq : ℝ≥0) :
    fullHeadPrior μ₀ σPriorSq =
      Measure.pi fun idx ↦ gaussianReal (vecMatrix μ₀ idx) σPriorSq := by rfl
@[simp] theorem fullHeadPosterior_def {K d : ℕ} (μ : Matrix (Fin K) (Fin d) ℝ)
    (σSq : Fin K → ℝ≥0) :
    fullHeadPosterior μ σSq =
      Measure.pi fun idx ↦
        gaussianReal (vecMatrix μ idx) (σSq (finProdFinEquiv.symm idx).1) := by rfl
@[simp] theorem subspaceLatentPrior_def (r : ℕ) (τSq : ℝ≥0) :
    subspaceLatentPrior r τSq = Measure.pi fun _ ↦ gaussianReal 0 τSq := by rfl
@[simp] theorem subspaceLatentPosterior_def {r : ℕ} (μz : Fin r → ℝ) (σzSq : Fin r → ℝ≥0) :
    subspaceLatentPosterior μz σzSq = Measure.pi fun i ↦ gaussianReal (μz i) (σzSq i) := by rfl
@[simp] theorem subspacePrior_def {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (τSq : ℝ≥0) :
    subspacePrior W₀ U τSq = (subspaceLatentPrior r τSq).map (subspaceMap W₀ U) := by rfl
@[simp] theorem subspacePosterior_def {K d r : ℕ} (W₀ : Matrix (Fin K) (Fin d) ℝ)
    (U : Matrix (Fin (K * d)) (Fin r) ℝ) (μz : Fin r → ℝ) (σzSq : Fin r → ℝ≥0) :
    subspacePosterior W₀ U μz σzSq =
      (subspaceLatentPosterior μz σzSq).map (subspaceMap W₀ U) := by rfl
@[simp] theorem gaussianKLTerm_def (σSq μ μ₀ σPriorSq : ℝ) :
    gaussianKLTerm σSq μ μ₀ σPriorSq =
      2⁻¹ * ((σSq + (μ - μ₀) ^ 2) / σPriorSq - 1 - Real.log (σSq / σPriorSq)) := by rfl

/-! ### Section 3.2: Gibbs Risks, Monte Carlo Risk, and Binary KL Inversion -/

/-- True Gibbs risk
$L_{\mathcal{D}}(Q) = \mathbb{E}_{w \sim Q}\mathbb{E}_{(x,y)\sim\mathcal{D}}[\ell(w; x, y)]$. -/
def trueGibbsRisk {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (D : Measure (𝒳 × 𝒴)) (loss : ℋ → 𝒳 → 𝒴 → ℝ) (Q : Measure ℋ) : ℝ :=
  ∫ w, (∫ xy, loss w xy.1 xy.2 ∂D) ∂Q

/-- Empirical Gibbs risk
$\widehat{L}_S(Q) = \frac{1}{n} \sum_{i=1}^n \mathbb{E}_{w \sim Q}[\ell(w; x_i, y_i)]$. -/
def empGibbsRisk {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] {n : ℕ} (S : Fin n → 𝒳 × 𝒴)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (Q : Measure ℋ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ w, loss w (S i).1 (S i).2 ∂Q

/-- Per-example Monte Carlo empirical Gibbs risk $\widehat{L}_{S,M}^{\mathrm{MC}}(Q)$. -/
def mcEmpRisk {ℋ 𝒳 𝒴 : Type*} {n M : ℕ} (S : Fin n → 𝒳 × 𝒴)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (w : Fin n → Fin M → ℋ) : ℝ :=
  ((n * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ m : Fin M, loss (w i m) (S i).1 (S i).2

/-- Upper inverse of binary KL divergence:
$\mathrm{kl}^{-1}(\hat{p}, \varepsilon) = \sup \{q \in [\hat{p}, 1] : \mathrm{kl}(\hat{p} \| q)
\le \varepsilon\}$, delegating to canonical `InformationTheory.binaryKLUpperInv`. -/
abbrev klInv (pHat : unitInterval) (ε : ℝ) : ℝ :=
  InformationTheory.binaryKLUpperInv pHat (ENNReal.ofReal ε)

@[simp] theorem trueGibbsRisk_def {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (D : Measure (𝒳 × 𝒴)) (loss : ℋ → 𝒳 → 𝒴 → ℝ) (Q : Measure ℋ) :
    trueGibbsRisk D loss Q = ∫ w, (∫ xy, loss w xy.1 xy.2 ∂D) ∂Q := by rfl
@[simp] theorem empGibbsRisk_def {ℋ 𝒳 𝒴 : Type*} [MeasurableSpace ℋ] {n : ℕ}
    (S : Fin n → 𝒳 × 𝒴) (loss : ℋ → 𝒳 → 𝒴 → ℝ) (Q : Measure ℋ) :
    empGibbsRisk S loss Q = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ w, loss w (S i).1 (S i).2 ∂Q := by rfl
@[simp] theorem mcEmpRisk_def {ℋ 𝒳 𝒴 : Type*} {n M : ℕ} (S : Fin n → 𝒳 × 𝒴)
    (loss : ℋ → 𝒳 → 𝒴 → ℝ) (w : Fin n → Fin M → ℋ) :
    mcEmpRisk S loss w =
      ((n * M : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ m : Fin M, loss (w i m) (S i).1 (S i).2 := by rfl

end Papers.arxiv_2510_18410
