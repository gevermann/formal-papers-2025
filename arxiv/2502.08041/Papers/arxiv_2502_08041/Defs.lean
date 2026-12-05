module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Franco, Gerardo Febres, Nelson
   Fernández, Carlos Gershenson, "The Art of Misclassification: Too Many Classes, Not Enough
   Points", arXiv:2502.08041 (v1), https://arxiv.org/abs/2502.08041v1, DOI:
   https://doi.org/10.1140/epjds/s13688-025-00565-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Definitions for Information-Theoretic Classificability Limits

Core mathematical definitions and `@[simp]`/`_def` API lemmas for *The Art of
Misclassification: Too Many Classes, Not Enough Points* (`arXiv:2502.08041v1`).

## Main declarations

- `Papers.arxiv_2502_08041.extendClassDensity`: independent product-space extension of a
  class probability density function (Section 3, Remark after Definition 1).
- `Papers.arxiv_2502_08041.LabeledDataset`: finite indexed collection of labeled samples
  $(\bar{x}_i, \alpha_i)$ in a sample space $\Omega$ with class set $\Gamma$ (Definition 2).
- `Papers.arxiv_2502_08041.expectedDatasetAccuracy`,
  `Papers.arxiv_2502_08041.IsBayesOptimalModel`: expected accuracy functional and Bayes-optimal
  classification criterion (Definition 3).
- `Papers.arxiv_2502_08041.relClassProb`, `Papers.arxiv_2502_08041.weightedRelClassProb`,
  `Papers.arxiv_2502_08041.constInvariantDensity`,
  `Papers.arxiv_2502_08041.pointwiseLocalEntropy`,
  `Papers.arxiv_2502_08041.classificabilityLimit`,
  `Papers.arxiv_2502_08041.normClassificabilityLimit`: relative class probabilities, invariant
  reference density, and population classificability limit $\mathscr{C}_\Pi$ (Definition 4 and
  Section 4).
- `Papers.arxiv_2502_08041.thresholdBall`, `Papers.arxiv_2502_08041.empRelProb`,
  `Papers.arxiv_2502_08041.empInvariantDensity`, `Papers.arxiv_2502_08041.empLocalEntropy`,
  `Papers.arxiv_2502_08041.empClassificability`: threshold-ball empirical estimators of
  relative class probabilities, local entropy, and classificability (Section 4).
- `Papers.arxiv_2502_08041.IsKNNSet`, `Papers.arxiv_2502_08041.knnSet`,
  `Papers.arxiv_2502_08041.empRelProbKNN`, `Papers.arxiv_2502_08041.empLocalEntropyKNN`,
  `Papers.arxiv_2502_08041.empClassificabilityKNN`: $k$-nearest neighbor local probability,
  entropy, and classificability estimators (Section 5).
- `Papers.arxiv_2502_08041.modelSpaceSize`,
  `Papers.arxiv_2502_08041.HasSufficientSampleDensity`: product resolution cardinality
  $N = \prod_{d=1}^D r_d$ and sample-density criterion $P \ge 20 N$ (Section 6).

## Source correspondence

- Section 3 (`sec3`): Definitions 1–4 (`def:classificability`, `eq:classificability`,
  `eq:rel_prob`).
- Section 4 (`sec4`): constant-distribution invariant density (`eq:constant_density`) and
  threshold estimators for $\hat{p}$, $\hat{\rho}$, $\mathcal{H}$, and $\widehat{\mathscr{C}_D}$.
- Section 5 (`sec5`): $k$-nearest neighbor sets $\mathcal{B}(\bar{x}, k)$ and estimators.
- Section 6 (`sec6`): discrete model-space cardinality (`eq:spacesize`).

## Formalization Notes

- In Section 4 (`Classificability.tex:396`), the threshold neighborhood
  $\mathcal{B}(\bar{x}, \theta)$ is printed with $D \setminus \{\bar{x}\}$, whereas the proof
  of Lemma 3 (`lemma:class_converges_th_0`, `Classificability.tex:501`) requires
  $\mathcal{B}(\bar{x}, \epsilon) = \{\bar{x}\}$ so that self-distance $0 < \epsilon$ keeps
  each sample in its own neighborhood. We define `thresholdBall` over all indices $j$ with
  $\mathrm{dist}(x_j, \bar{x}) < \theta$ (including $\bar{x}$ itself) and document the
  discrepancy with a counterexample in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2502_08041

open MeasureTheory Finset

public section

/-! ### Section 3: Classes, Datasets, Classification Problems, and Classificability Limit -/

/-- Independent product-space extension $f_\alpha^*(x, y) = f_\alpha(x) \cdot g(y)$ of a class
probability density function $f_\alpha$ onto a product sample space $\Omega_\alpha \times \Omega'$,
used to embed classes with distinct domains into a common sample space. -/
noncomputable def extendClassDensity {Ω₁ Ω₂ : Type*} (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    Ω₁ × Ω₂ → ℝ :=
  fun z ↦ f z.1 * g z.2

lemma extendClassDensity_def {Ω₁ Ω₂ : Type*} (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    extendClassDensity f g = fun z ↦ f z.1 * g z.2 := by
  ext z
  simp only [extendClassDensity]

@[simp]
lemma extendClassDensity_apply {Ω₁ Ω₂ : Type*} (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (z : Ω₁ × Ω₂) :
    extendClassDensity f g z = f z.1 * g z.2 := by
  rw [extendClassDensity_def]

/-- A finite labeled dataset of $n$ observations $(\bar{x}_i, \alpha_i)$ in a sample space $\Omega$
with class labels in $\Gamma$. -/
@[ext]
structure LabeledDataset (Ω : Type*) (Γ : Type*) (n : ℕ) where
  /-- Feature observation of sample $i$. -/
  point : Fin n → Ω
  /-- Class label of sample $i$. -/
  label : Fin n → Γ

/-- Canonical product $\sigma$-algebra on finite labeled datasets induced by
`(D.point, D.label)`. -/
instance instMeasurableSpaceLabeledDataset {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {n : ℕ} : MeasurableSpace (LabeledDataset Ω Γ n) :=
  MeasurableSpace.comap (fun D ↦ (D.point, D.label)) inferInstance

/-- The prefix dataset $D_n(\omega) = \{ (X_i(\omega), Y_i(\omega)) \}_{i < n}$ formed by the
first $n$ observations of a generative sequence $(X, Y)$. -/
def prefixDataset {E Ω Γ : Type*} (X : ℕ → E → Ω) (Y : ℕ → E → Γ) (n : ℕ) (ω : E) :
    LabeledDataset Ω Γ n where
  point := fun i ↦ X i.1 ω
  label := fun i ↦ Y i.1 ω

lemma prefixDataset_def {E Ω Γ : Type*} (X : ℕ → E → Ω) (Y : ℕ → E → Γ) (n : ℕ) (ω : E) :
    prefixDataset X Y n ω = ⟨fun i ↦ X i.1 ω, fun i ↦ Y i.1 ω⟩ := by simp only [prefixDataset]

@[simp]
lemma prefixDataset_point {E Ω Γ : Type*} (X : ℕ → E → Ω) (Y : ℕ → E → Γ) (n : ℕ) (ω : E)
    (i : Fin n) : (prefixDataset X Y n ω).point i = X i.1 ω := by simp only [prefixDataset]

@[simp]
lemma prefixDataset_label {E Ω Γ : Type*} (X : ℕ → E → Ω) (Y : ℕ → E → Γ) (n : ℕ) (ω : E)
    (i : Fin n) : (prefixDataset X Y n ω).label i = Y i.1 ω := by simp only [prefixDataset]

/-- The finite set of sample indices in dataset $D$ belonging to class $\alpha$. -/
noncomputable def classIndices {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ D.label i = α

lemma mem_classIndices_iff {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ)
    (i : Fin n) :
    i ∈ classIndices D α ↔ D.label i = α := by
  classical
  simp [classIndices]

/-- The number of samples $|D_\alpha|$ in dataset $D$ belonging to class $\alpha$. -/
noncomputable def classCount {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) : ℕ :=
  (classIndices D α).card

lemma classCount_def {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) :
    classCount D α = (classIndices D α).card := by
  simp only [classCount]

/-- The empirical proportion $|D_\alpha| / |D|$ of class $\alpha$ in dataset $D$. -/
noncomputable def classProportion {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) : ℝ :=
  (classCount D α : ℝ) / (n : ℝ)

lemma classProportion_def {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) :
    classProportion D α = (classCount D α : ℝ) / (n : ℝ) := by
  simp only [classProportion]

/-- The empirical accuracy of a classifier $h : \Omega \to \Gamma$ on a finite labeled dataset $D$
of size $n$. -/
noncomputable def empiricalAccuracy {Ω Γ : Type*} {n : ℕ} (h : Ω → Γ)
    (D : LabeledDataset Ω Γ n) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i ↦ h (D.point i) = D.label i).card : ℝ) / (n : ℝ)

/-- Expected accuracy $\mathbb{E}[\mathcal{A}(h, D)]$ of a classifier $h : \Omega \to \Gamma$ over
datasets $D$ of size $n$ drawn from a distribution $\nu$ on `LabeledDataset Ω Γ n`. -/
noncomputable def expectedDatasetAccuracy {Ω Γ : Type*} {n : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Γ] (ν : Measure (LabeledDataset Ω Γ n))
    (h : Ω → Γ) : ℝ :=
  ∫ D, empiricalAccuracy h D ∂ν

/-- A classifier $h^*$ is Bayes-optimal for a classification problem if it maximizes expected
dataset accuracy over all measurable classifiers $h : \Omega \to \Gamma$. -/
def IsBayesOptimalModel {Ω Γ : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (ν : Measure (LabeledDataset Ω Γ n)) (hStar : Ω → Γ) : Prop :=
  Measurable hStar ∧ ∀ h : Ω → Γ, Measurable h →
    expectedDatasetAccuracy ν h ≤ expectedDatasetAccuracy ν hStar

/-- Relative class probability $p(\bar{x}, \alpha) = f_\alpha(\bar{x}) / \sum_{\beta \in \Gamma}
f_\beta(\bar{x})$ under equal class priors. -/
noncomputable def relClassProb {Ω Γ : Type*} [Fintype Γ] (f : Γ → Ω → ℝ) (x : Ω) (α : Γ) : ℝ :=
  f α x / ∑ β : Γ, f β x

lemma relClassProb_def {Ω Γ : Type*} [Fintype Γ] (f : Γ → Ω → ℝ) (x : Ω) (α : Γ) :
    relClassProb f x α = f α x / ∑ β : Γ, f β x := by
  simp only [relClassProb]

/-- Prior-weighted posterior class probability
$p(\bar{x}, \alpha) =
\pi_\alpha f_\alpha(\bar{x}) / \sum_{\beta \in \Gamma} \pi_\beta f_\beta(\bar{x})$. -/
noncomputable def weightedRelClassProb {Ω Γ : Type*} [Fintype Γ] (prior : Γ → ℝ)
    (f : Γ → Ω → ℝ) (x : Ω) (α : Γ) : ℝ :=
  (prior α * f α x) / ∑ β : Γ, prior β * f β x

lemma weightedRelClassProb_def {Ω Γ : Type*} [Fintype Γ] (prior : Γ → ℝ)
    (f : Γ → Ω → ℝ) (x : Ω) (α : Γ) :
    weightedRelClassProb prior f x α = (prior α * f α x) / ∑ β : Γ, prior β * f β x := by
  simp only [weightedRelClassProb]

/-- Constant-distribution invariant density
$\rho(\alpha) = p(\alpha) \cdot \min_{\beta \in \Gamma} e^{1 - p(\beta)}$. -/
noncomputable def constInvariantDensity {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Γ → ℝ) (α : Γ) : ℝ :=
  p α * Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)

lemma constInvariantDensity_def {Γ : Type*} [Fintype Γ] [Nonempty Γ] (p : Γ → ℝ) :
    constInvariantDensity p = fun α ↦
      p α * Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β) := by
  ext α
  simp only [constInvariantDensity]

@[simp]
lemma constInvariantDensity_apply {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Γ → ℝ) (α : Γ) :
    constInvariantDensity p α =
      p α * Finset.inf' Finset.univ Finset.univ_nonempty fun β ↦ Real.exp (1 - p β) := by
  rw [constInvariantDensity_def]

/-- Pointwise local entropy $-\sum_{\alpha \in \Gamma} p(\alpha) \log(p(\alpha) / \rho(\alpha))$
with respect to a reference density $\rho : \Gamma \to \mathbb{R}$, using
`InformationTheory.discreteKLDiv`. -/
noncomputable def pointwiseLocalEntropy {Γ : Type*} [Fintype Γ] (p ρ : Γ → ℝ) : ℝ :=
  -InformationTheory.discreteKLDiv p ρ

lemma pointwiseLocalEntropy_def {Γ : Type*} [Fintype Γ] (p ρ : Γ → ℝ) :
    pointwiseLocalEntropy p ρ = -InformationTheory.discreteKLDiv p ρ := by
  simp only [pointwiseLocalEntropy]

/-- Theoretical classificability limit $\mathscr{C}_\Pi$ of a classification problem with
relative class probabilities $p(\bar{x}, \alpha)$, invariant density $\rho(\bar{x}, \alpha)$, and
reference measure $\mu$ on $\Omega$:
$$\mathscr{C}_\Pi = 1 - \frac{|\Gamma| - 1}{|\Gamma|} \int_\Omega \sum_{\alpha \in \Gamma}
  p(\bar{x}, \alpha) \log\left(\frac{p(\bar{x}, \alpha)}{\rho(\bar{x}, \alpha)}\right)
  d\mu(\bar{x}).$$ -/
noncomputable def classificabilityLimit {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ]
    (μ : Measure Ω) (p ρ : Ω → Γ → ℝ) : ℝ :=
  1 - (((Fintype.card Γ : ℝ) - 1) / (Fintype.card Γ : ℝ)) *
    ∫ x, InformationTheory.discreteKLDiv (p x) (ρ x) ∂μ

lemma classificabilityLimit_def {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ]
    (μ : Measure Ω) (p ρ : Ω → Γ → ℝ) :
    classificabilityLimit μ p ρ =
      1 - (((Fintype.card Γ : ℝ) - 1) / (Fintype.card Γ : ℝ)) *
        ∫ x, InformationTheory.discreteKLDiv (p x) (ρ x) ∂μ := by
  simp only [classificabilityLimit]

/-- Normalized classificability limit $\mathscr{C}_\Pi^{\mathrm{norm}}$ under the mixture law
$f(\bar{x})\,d\mu(\bar{x})$ using the constant-distribution invariant density
$\rho_{\mathrm{const}}(\bar{x}, \alpha) =
p(\bar{x}, \alpha) \min_\beta e^{1 - p(\bar{x}, \beta)}$. -/
noncomputable def normClassificabilityLimit {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ) : ℝ :=
  1 - ∫ x, pointwiseLocalEntropy (p x) (constInvariantDensity (p x)) * f x ∂μ

lemma normClassificabilityLimit_def {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ) :
    normClassificabilityLimit μ f p =
      1 - ∫ x, pointwiseLocalEntropy (p x) (constInvariantDensity (p x)) * f x ∂μ := by
  simp only [normClassificabilityLimit]

/-! ### Section 4: Threshold-Ball Empirical Estimators -/

/-- The open $\theta$-neighborhood $\mathcal{B}(\bar{x}, \theta) = \{ j \in \mathrm{Fin}\, n \mid
\mathrm{dist}(x_j, \bar{x}) < \theta \}$ of sample indices within distance $\theta$ of
$\bar{x}$. -/
noncomputable def thresholdBall {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ dist (D.point j) x < θ

lemma mem_thresholdBall_iff {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (j : Fin n) :
    j ∈ thresholdBall D x θ ↔ dist (D.point j) x < θ := by
  classical
  simp [thresholdBall]

/-- Empirical local class probability $\hat{p}(\bar{x}, \alpha)$ inside
$\mathcal{B}(\bar{x}, \theta)$. -/
noncomputable def empRelProb {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) : ℝ := by
  classical
  exact (((thresholdBall D x θ).filter fun j ↦ D.label j = α).card : ℝ) /
    ((thresholdBall D x θ).card : ℝ)

lemma empRelProb_eq_sum {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) [DecidableEq Γ] :
    empRelProb D x θ α =
      ((∑ j ∈ thresholdBall D x θ, if D.label j = α then (1 : ℕ) else 0 : ℕ) : ℝ) /
        ((thresholdBall D x θ).card : ℝ) := by
  classical
  simp only [empRelProb, Finset.card_filter]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1

/-- Empirical invariant density
$\hat{\rho}(\bar{x}, \alpha) = \hat{p}(\bar{x}, \alpha) \cdot
\min_{\beta \in \Gamma} e^{1 - \hat{p}(\bar{x}, \beta)}$. -/
noncomputable def empInvariantDensity {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) : ℝ :=
  constInvariantDensity (empRelProb D x θ) α

lemma empInvariantDensity_def {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) :
    empInvariantDensity D x θ α = constInvariantDensity (empRelProb D x θ) α := by
  simp only [empInvariantDensity]

/-- Empirical local entropy $\mathcal{H}(\bar{x}, \theta)$ at point $\bar{x}$ with threshold
$\theta$. -/
noncomputable def empLocalEntropy {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) : ℝ :=
  pointwiseLocalEntropy (empRelProb D x θ) (empInvariantDensity D x θ)

lemma empLocalEntropy_def {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) :
    empLocalEntropy D x θ =
      pointwiseLocalEntropy (empRelProb D x θ) (empInvariantDensity D x θ) := by
  simp only [empLocalEntropy]

/-- Empirical classificability estimator
$\widehat{\mathscr{C}_D}(\theta) = 1 - \frac{1}{|D|} \sum_{i \in D} \mathcal{H}(x_i, \theta)$. -/
noncomputable def empClassificability {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (θ : ℝ) : ℝ :=
  1 - (∑ i : Fin n, empLocalEntropy D (D.point i) θ) / (n : ℝ)

lemma empClassificability_def {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (θ : ℝ) :
    empClassificability D θ = 1 - (∑ i : Fin n, empLocalEntropy D (D.point i) θ) / (n : ℝ) := by
  simp only [empClassificability]

/-! ### Section 5: $k$-Nearest Neighbor Estimators -/

/-- A subset $S \subseteq \mathrm{Fin}\, n$ is a valid $k$-nearest neighbor index set for query
point $x$ in dataset $D$ if $|S| = k$ and every $j \in S$ is at least as close to $x$ as every
$m \notin S$. -/
def IsKNNSet {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ j ∈ S, ∀ m ∉ S, dist (D.point j) x ≤ dist (D.point m) x

lemma isKNNSet_def {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (S : Finset (Fin n)) :
    IsKNNSet D x k S ↔ S.card = k ∧ ∀ j ∈ S, ∀ m ∉ S, dist (D.point j) x ≤ dist (D.point m) x :=
  Iff.rfl

/-- Deterministic strict distance comparison with index tie-breaking relative to query point `x`. -/
def knnLt {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (i j : Fin n) : Prop :=
  dist (D.point i) x < dist (D.point j) x ∨
    (dist (D.point i) x = dist (D.point j) x ∧ i.1 < j.1)

private lemma knnLt_irrefl {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (i : Fin n) : ¬knnLt D x i i := by
  simp [knnLt]

private lemma knnLt_trans {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {i j m : Fin n}
    (hij : knnLt D x i j) (hjm : knnLt D x j m) : knnLt D x i m := by
  rcases hij with h1 | ⟨h1, hi⟩ <;> rcases hjm with h2 | ⟨h2, hj⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, Nat.lt_trans hi hj⟩

private lemma knnLt_trichotomous {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (i j : Fin n) :
    knnLt D x i j ∨ i = j ∨ knnLt D x j i := by
  rcases lt_trichotomy (dist (D.point i) x) (dist (D.point j) x) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy i.1 j.1 with hilt | hieq | higt
    · exact Or.inl (Or.inr ⟨heq, hilt⟩)
    · exact Or.inr (Or.inl (Fin.ext hieq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, higt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma knnLt_le_dist {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {i j : Fin n} (hij : knnLt D x i j) :
    dist (D.point i) x ≤ dist (D.point j) x := by
  rcases hij with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Zero-based distance rank of sample `j` relative to query point `x` with index tie-breaking. -/
noncomputable def knnRank {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ knnLt D x i j).card

private lemma knnRank_lt_of_knnLt {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {i j : Fin n} (hij : knnLt D x i j) :
    knnRank D x i < knnRank D x j := by
  classical
  simp only [knnRank]
  refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact knnLt_trans D x hr hij
  · have hi_mem : i ∈ Finset.univ.filter fun r : Fin n ↦ knnLt D x r j := by
      simp [hij]
    have hi_lhs := hsub hi_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_lhs
    exact knnLt_irrefl D x i hi_lhs

private lemma knnRank_injective {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) : Function.Injective (knnRank D x) := by
  intro i j hij
  rcases knnLt_trichotomous D x i j with hlt | heq | hgt
  · exact (lt_irrefl _ (hij ▸ knnRank_lt_of_knnLt D x hlt)).elim
  · exact heq
  · exact (lt_irrefl _ (hij ▸ knnRank_lt_of_knnLt D x hgt)).elim

private lemma knnRank_lt_card {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (j : Fin n) : knnRank D x j < n := by
  classical
  simp only [knnRank]
  calc (Finset.univ.filter fun i : Fin n ↦ knnLt D x i j).card
      < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub ↦ by
          have hj := hsub (Finset.mem_univ j)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact knnLt_irrefl D x j hj⟩
    _ = n := Finset.card_fin n

/-- Canonical deterministic $k$-nearest neighbor index set $\mathcal{B}(\bar{x}, k)$ consisting of
the $k$ samples with smallest distance rank to query point $x$. -/
noncomputable def knnSet {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ knnRank D x j < k

lemma mem_knnSet_iff {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (j : Fin n) :
    j ∈ knnSet D x k ↔ knnRank D x j < k := by
  classical
  simp [knnSet]

/-- The deterministic $k$-nearest neighbor set has exact cardinality $k$ whenever $k \le n$. -/
theorem knnSet_card_of_le {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk : k ≤ n) :
    (knnSet D x k).card = k := by
  classical
  let f : Fin n → Fin n := fun j ↦ ⟨knnRank D x j, knnRank_lt_card D x j⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    knnRank_injective D x (congrArg Fin.val hij)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf_bij
  have himg : (knnSet D x k).image e = Finset.univ.filter fun r : Fin n ↦ r.1 < k := by
    ext r
    simp only [Finset.mem_image, mem_knnSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hr
      refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
      have hval : knnRank D x (e.symm r) = r.1 := congrArg Fin.val (e.apply_symm_apply r)
      rwa [hval]
  calc (knnSet D x k).card = ((knnSet D x k).image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
    _ = (Finset.univ.filter fun r : Fin n ↦ r.1 < k).card := by rw [himg]
    _ = k := by
        have hsub : (Finset.univ.filter fun r : Fin n ↦ r.1 < k) =
            (Finset.range k).attachFin fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hk := by
          ext r
          simp [Finset.mem_attachFin]
        rw [hsub, Finset.card_attachFin, Finset.card_range]

/-- The deterministic $k$-nearest neighbor set satisfies `IsKNNSet` whenever $k \le n$. -/
theorem isKNNSet_knnSet {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk : k ≤ n) :
    IsKNNSet D x k (knnSet D x k) := by
  refine ⟨knnSet_card_of_le D x hk, fun j hj m hm ↦ ?_⟩
  rw [mem_knnSet_iff] at hj hm
  push Not at hm
  rcases knnLt_trichotomous D x j m with hlt | heq | hgt
  · exact knnLt_le_dist D x hlt
  · subst heq; rfl
  · exact (not_lt.mpr hm (lt_trans (knnRank_lt_of_knnLt D x hgt) hj)).elim

/-- Existence of a valid $k$-nearest neighbor index set whenever $k \le n$. -/
lemma exists_isKNNSet {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), IsKNNSet D x k S :=
  ⟨knnSet D x k, isKNNSet_knnSet D x hk⟩

/-- `knnSet` depends only on the feature locations `D.point`. -/
lemma knnSet_eq_point {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) :
    knnSet D x k = knnSet (⟨D.point, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k := by
  classical
  ext j
  simp [mem_knnSet_iff, knnRank, knnLt]

/-- The fiber `{v : Fin n → Ω | knnSet ⟨v, fun _ ↦ ()⟩ x k = s}` is Borel measurable. -/
theorem measurableSet_knnSet_eq {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} (x : Ω) (k : ℕ) (s : Finset (Fin n)) :
    MeasurableSet
      {v : Fin n → Ω | knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k = s} := by
  classical
  have hdist_meas : ∀ r : Fin n, Measurable fun v : Fin n → Ω ↦ dist (v r) x := fun r ↦
    (continuous_id.dist continuous_const).measurable.comp (measurable_pi_apply r)
  have hlt_meas : ∀ i j : Fin n,
      MeasurableSet {v : Fin n → Ω | knnLt (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x i j} := by
    intro i j
    simp only [knnLt]
    by_cases hij : i.1 < j.1
    · simp only [hij, and_true]
      exact (measurableSet_lt (hdist_meas i) (hdist_meas j)).union
        (measurableSet_eq_fun (hdist_meas i) (hdist_meas j))
    · simp only [hij, and_false, or_false]
      exact measurableSet_lt (hdist_meas i) (hdist_meas j)
  have hrank_meas : ∀ j : Fin n,
      Measurable fun v : Fin n → Ω ↦ knnRank (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x j := by
    intro j
    have heq : (fun v : Fin n → Ω ↦ knnRank (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x j) =
        fun v ↦ ∑ i : Fin n,
          if knnLt (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x i j then (1 : ℕ) else 0 := by
      ext v
      simp only [knnRank, Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.ite (hlt_meas i j) measurable_const
  have hmem_meas : ∀ j : Fin n,
      MeasurableSet
        {v : Fin n → Ω | j ∈ knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k} := by
    intro j
    have heq : {v : Fin n → Ω | j ∈ knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k} =
        {v : Fin n → Ω | knnRank (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x j < k} := by
      ext v
      simp only [Set.mem_ofPred_eq, mem_knnSet_iff]
    rw [heq]
    exact measurableSet_lt (hrank_meas j) measurable_const
  have hset_eq :
      {v : Fin n → Ω | knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k = s} =
      (⋂ j ∈ s, {v : Fin n → Ω | j ∈ knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k}) ∩
        ⋂ j ∈ (Finset.univ \ s),
          {v : Fin n → Ω | j ∉ knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.ext_iff]
    refine ⟨fun h ↦ ⟨fun j hj ↦ (h j).mpr hj, fun j hj hmem ↦ hj ((h j).mp hmem)⟩, ?_⟩
    rintro ⟨hin, hout⟩ j
    refine ⟨fun hj ↦ ?_, fun hj ↦ hin j hj⟩
    by_contra hjs
    exact hout j hjs hj
  rw [hset_eq]
  exact (Finset.measurableSet_biInter s fun j _ ↦ hmem_meas j).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ (hmem_meas j).compl)

/-- $k$-nearest neighbor empirical class probability $\hat{p}(\bar{x}, \alpha; k)$. -/
noncomputable def empRelProbKNN {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (α : Γ) : ℝ := by
  classical
  exact (((knnSet D x k).filter fun j ↦ D.label j = α).card : ℝ) / (k : ℝ)

lemma empRelProbKNN_eq_sum {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (α : Γ) [DecidableEq Γ] :
    empRelProbKNN D x k α =
      ((∑ j ∈ knnSet D x k, if D.label j = α then (1 : ℕ) else 0 : ℕ) : ℝ) / (k : ℝ) := by
  classical
  simp only [empRelProbKNN, Finset.card_filter]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1

/-- $k$-nearest neighbor empirical invariant density $\hat{\rho}(\bar{x}, \alpha; k)$. -/
noncomputable def empInvariantDensityKNN {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (α : Γ) : ℝ :=
  constInvariantDensity (empRelProbKNN D x k) α

lemma empInvariantDensityKNN_def {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (α : Γ) :
    empInvariantDensityKNN D x k α = constInvariantDensity (empRelProbKNN D x k) α := by
  simp only [empInvariantDensityKNN]

/-- $k$-nearest neighbor empirical local entropy $\mathcal{H}(\bar{x}, k)$. -/
noncomputable def empLocalEntropyKNN {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) : ℝ :=
  pointwiseLocalEntropy (empRelProbKNN D x k) (empInvariantDensityKNN D x k)

lemma empLocalEntropyKNN_def {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) :
    empLocalEntropyKNN D x k =
      pointwiseLocalEntropy (empRelProbKNN D x k) (empInvariantDensityKNN D x k) := by
  simp only [empLocalEntropyKNN]

/-- $k$-nearest neighbor empirical classificability estimator $\widehat{\mathscr{C}_D}(k)$. -/
noncomputable def empClassificabilityKNN {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (k : ℕ) : ℝ :=
  1 - (∑ i : Fin n, empLocalEntropyKNN D (D.point i) k) / (n : ℝ)

lemma empClassificabilityKNN_def {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (k : ℕ) :
    empClassificabilityKNN D k =
      1 - (∑ i : Fin n, empLocalEntropyKNN D (D.point i) k) / (n : ℝ) := by
  simp only [empClassificabilityKNN]

/-! ### Section 6: Classification Model-Space Resolution Cardinality -/

/-- Number of potential cells $N = \prod_{d=1}^D r_d$ in a $D$-dimensional discrete classification
model space with per-dimension resolutions $r_d$. -/
def modelSpaceSize {D : ℕ} (r : Fin D → ℕ) : ℕ :=
  ∏ d : Fin D, r d

lemma modelSpaceSize_def {D : ℕ} (r : Fin D → ℕ) :
    modelSpaceSize r = ∏ d : Fin D, r d := by
  simp only [modelSpaceSize]

/-- Minimal sample-density criterion $P \ge 20 N$ against over-classification in a model space
of potential cell count $N$. -/
def HasSufficientSampleDensity {D : ℕ} (P : ℕ) (r : Fin D → ℕ) : Prop :=
  20 * modelSpaceSize r ≤ P

end

end Papers.arxiv_2502_08041
