module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import PaperLib.Statistics.Asymptotic.EmpiricalLikelihood
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Resampling.Jackknife
public import PaperLib.Statistics.Resampling.Subsampling
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Definitions for Entropy-Based Symmetry Testing and Empirical Likelihood

Core definitions and definitional APIs for Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`),
"On testing the class of symmetry using entropy characterization and empirical likelihood
approach".

## Main declarations

- `IsSymmetricAbout`, `IsSymmetricMeasure`: symmetry of a real probability measure about a center
  $u_0 \in \mathbb{R}$ and membership in the class $\mathcal{F}_S$ of symmetric distributions.
- `condUpperDiff`, `condLowerDiff`, `genCumulResidualEntropy`, `genCumulEntropy`: generalized
  cumulative residual entropy and generalized cumulative entropy.
- `departureDelta1`, `departureDelta2`, `departureDelta`: symmetry departure components
  $\Delta_1, \Delta_2$ and $\Delta = \Delta_1 - \Delta_2$.
- `asymSymmetryKernel`, `symmetryKernel`, `symmetryUStat`, `symmetryOrderStatFormula`: asymmetric
  and symmetric degree-$3$ $U$-statistic kernels $h^*, h$, the $U$-statistic $\widehat{\Delta}_n$,
  and its order-statistic representation.
- `influenceKernel`, `asympVariance`: asymptotic influence function $K(x)$ and asymptotic
  variance $\sigma^2 = \mathrm{Var}(K(X))$.
- `symmetryJackknifePseudoValue`, `jelFeasible`, `jelRatio`, `jelWilksStat`: jackknife
  pseudo-values $\widehat{\mathcal{V}}_i$, jackknife empirical likelihood ratio $\mathcal{R}$,
  and log-likelihood ratio statistic $-2 \log \mathcal{R}$.
- `ajelWeightFactor`, `ajelPseudoValue`, `ajelRatio`, `ajelWilksStat`: adjusted jackknife
  pseudo-values $\widehat{\mathcal{W}}_i$, ratio $\mathcal{R}^{ad}$, and statistic
  $-2 \log \mathcal{R}^{ad}$.
- `bootstrapResample`, `bootstrapReject`, `fernandezSteelPDF`, `azzaliniPDF`, `contaminationCDF`:
  nonparametric bootstrap resampling operator, rejection rule, and skewed alternative families.

## Source correspondence

- `IsSymmetricAbout`, `IsSymmetricMeasure`: Section 2 (`\label{sym}`, line 90) and Section 3
  (line 275).
- `genCumulResidualEntropy`, `genCumulEntropy`: Definition 1 (`\label{def1}`, `\label{eq1}`,
  `\label{eq2}`, lines 70–80).
- `departureDelta1`, `departureDelta2`, `departureDelta`: Section 3 (`\label{eq.1}`, lines 278–282).
- `asymSymmetryKernel`, `symmetryKernel`, `symmetryUStat`, `symmetryOrderStatFormula`: Section 3
  (`\label{test statistic}`, `\label{h}`, lines 322–360).
- `influenceKernel`, `asympVariance`: Theorem 2 (`\label{thm2}`, lines 364–373).
- `bootstrapResample`, `bootstrapReject`: Algorithm 1 (`\label{alg:bootstrap}`, lines 426–444).
- `symmetryJackknifePseudoValue`, `jelFeasible`, `jelRatio`, `jelWilksStat`: Section 3.1
  (`\label{vi}`, `\label{eq.13}`, `\label{R}`, lines 450–478).
- `ajelWeightFactor`, `ajelPseudoValue`, `ajelRatio`, `ajelWilksStat`: Section 3.2
  (`\label{wi}`, lines 517–544).
- `fernandezSteelPDF`, `azzaliniPDF`, `contaminationCDF`: Section 4 (lines 615–627).

## Formalization notes

- In Theorem 2 (`\label{thm2}`, line 370), the paper states $K(x)$ with missing factors of $3$ and
  flipped signs on the linear and integral terms; `influenceKernel` records the exact scaled
  Hájek projection $3 g_1(x)$ (up to an additive constant, leaving $\mathrm{Var}(K(X))$ unchanged).
  See `Papers/arxiv-2505.08565/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open MeasureTheory ProbabilityTheory

/-! ### 1. Symmetric Distributions (`\label{sym}`, Section 3) -/

/-- A measure $\mu$ on $\mathbb{R}$ is symmetric about $u_0 \in \mathbb{R}$ if it is invariant
under reflection $x \mapsto 2 u_0 - x$. -/
def IsSymmetricAbout (μ : Measure ℝ) (u₀ : ℝ) : Prop :=
  μ.map (fun x : ℝ ↦ 2 * u₀ - x) = μ

theorem isSymmetricAbout_def (μ : Measure ℝ) (u₀ : ℝ) :
    IsSymmetricAbout μ u₀ = (μ.map (fun x : ℝ ↦ 2 * u₀ - x) = μ) := by
  rw [IsSymmetricAbout]

theorem isSymmetricAbout_iff {μ : Measure ℝ} {u₀ : ℝ} :
    IsSymmetricAbout μ u₀ ↔ μ.map (fun x : ℝ ↦ 2 * u₀ - x) = μ := by
  rw [isSymmetricAbout_def]

/-- A measure $\mu$ on $\mathbb{R}$ belongs to the class $\mathcal{F}_S$ of symmetric
distributions if it is symmetric about some center $u_0 \in \mathbb{R}$. -/
def IsSymmetricMeasure (μ : Measure ℝ) : Prop :=
  ∃ u₀ : ℝ, IsSymmetricAbout μ u₀

theorem isSymmetricMeasure_def (μ : Measure ℝ) :
    IsSymmetricMeasure μ = ∃ u₀ : ℝ, IsSymmetricAbout μ u₀ := by
  rw [IsSymmetricMeasure]

theorem isSymmetricMeasure_iff {μ : Measure ℝ} :
    IsSymmetricMeasure μ ↔ ∃ u₀ : ℝ, IsSymmetricAbout μ u₀ := by
  rw [isSymmetricMeasure_def]

/-! ### 2. Generalized Cumulative Entropies (Definition 1, `\label{def1}`) -/

/-- Upper truncated conditional excess $\mathbb{E}[\phi(X) - \phi(u) \mid X \ge u] =
\bar{F}(u)^{-1} \int_{[u, \infty)} (\phi(x) - \phi(u))\, d\mu(x)$, guarded to $0$ when
$\bar{F}(u) = 0$. -/
noncomputable def condUpperDiff (μ : Measure ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (survivalFun μ u)⁻¹ * ∫ x in Set.Ici u, (φ x - φ u) ∂μ

theorem condUpperDiff_def (μ : Measure ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    condUpperDiff μ φ u = (survivalFun μ u)⁻¹ * ∫ x in Set.Ici u, (φ x - φ u) ∂μ := by
  rw [condUpperDiff]

@[simp]
theorem condUpperDiff_of_survivalFun_eq_zero {μ : Measure ℝ} {u : ℝ} (hu : survivalFun μ u = 0)
    (φ : ℝ → ℝ) : condUpperDiff μ φ u = 0 := by
  simp [condUpperDiff_def, hu]

/-- Lower truncated conditional deficit $\mathbb{E}[\phi(u) - \phi(X) \mid X \le u] =
F(u)^{-1} \int_{(-\infty, u]} (\phi(u) - \phi(x))\, d\mu(x)$, guarded to $0$ when
$F(u) = 0$. -/
noncomputable def condLowerDiff (μ : Measure ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (cdf μ u)⁻¹ * ∫ x in Set.Iic u, (φ u - φ x) ∂μ

theorem condLowerDiff_def (μ : Measure ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    condLowerDiff μ φ u = (cdf μ u)⁻¹ * ∫ x in Set.Iic u, (φ u - φ x) ∂μ := by
  rw [condLowerDiff]

@[simp]
theorem condLowerDiff_of_cdf_eq_zero {μ : Measure ℝ} {u : ℝ} (hu : cdf μ u = 0)
    (φ : ℝ → ℝ) : condLowerDiff μ φ u = 0 := by
  simp [condLowerDiff_def, hu]

/-- Generalized cumulative residual entropy (`\label{eq1}`):
$\mathcal{GCRE}(X) = \int_{-\infty}^{\infty} w(u)\,
\mathbb{E}[\phi(X) - \phi(u) \mid X \ge u]\, dF(u)$. -/
noncomputable def genCumulResidualEntropy (μ : Measure ℝ) (w φ : ℝ → ℝ) : ℝ :=
  ∫ u, w u * condUpperDiff μ φ u ∂μ

theorem genCumulResidualEntropy_def (μ : Measure ℝ) (w φ : ℝ → ℝ) :
    genCumulResidualEntropy μ w φ = ∫ u, w u * condUpperDiff μ φ u ∂μ := by
  rw [genCumulResidualEntropy]

/-- Generalized cumulative entropy (`\label{eq2}`):
$\mathcal{GCE}(X) = \int_{-\infty}^{\infty} w(u)\,
\mathbb{E}[\phi(u) - \phi(X) \mid X \le u]\, dF(u)$. -/
noncomputable def genCumulEntropy (μ : Measure ℝ) (w φ : ℝ → ℝ) : ℝ :=
  ∫ u, w u * condLowerDiff μ φ u ∂μ

theorem genCumulEntropy_def (μ : Measure ℝ) (w φ : ℝ → ℝ) :
    genCumulEntropy μ w φ = ∫ u, w u * condLowerDiff μ φ u ∂μ := by
  rw [genCumulEntropy]

/-! ### 3. Departure Measure $\Delta = \Delta_1 - \Delta_2$ (`\label{eq.1}`) -/

/-- First component $\Delta_1$ of the symmetry departure measure (`\label{eq.1}`), obtained from
$\mathcal{GCRE}$ with $w(u) = \bar{F}(u) F(u)$ and $\phi(u) = u$. -/
noncomputable def departureDelta1 (μ : Measure ℝ) : ℝ :=
  genCumulResidualEntropy μ (fun u ↦ survivalFun μ u * cdf μ u) id

theorem departureDelta1_def (μ : Measure ℝ) :
    departureDelta1 μ =
      genCumulResidualEntropy μ (fun u ↦ survivalFun μ u * cdf μ u) id := by
  rw [departureDelta1]

/-- Second component $\Delta_2$ of the symmetry departure measure (`\label{eq.1}`), obtained from
$\mathcal{GCE}$ with $w(u) = \bar{F}(u) F(u)$ and $\phi(u) = u$. -/
noncomputable def departureDelta2 (μ : Measure ℝ) : ℝ :=
  genCumulEntropy μ (fun u ↦ survivalFun μ u * cdf μ u) id

theorem departureDelta2_def (μ : Measure ℝ) :
    departureDelta2 μ =
      genCumulEntropy μ (fun u ↦ survivalFun μ u * cdf μ u) id := by
  rw [departureDelta2]

/-- Symmetry departure measure $\Delta = \Delta_1 - \Delta_2$ (`\label{eq.1}`). -/
noncomputable def departureDelta (μ : Measure ℝ) : ℝ :=
  departureDelta1 μ - departureDelta2 μ

theorem departureDelta_def (μ : Measure ℝ) :
    departureDelta μ = departureDelta1 μ - departureDelta2 μ := by
  rw [departureDelta]

/-! ### 4. $U$-Statistic Kernels, Test Statistic $\widehat{\Delta}_n$, and Order-Statistic Form -/

/-- Asymmetric degree-$3$ kernel $h^*(x_1, x_2, x_3) =
\frac{1}{2}(\max(x_1, x_2, x_3) + \min(x_1, x_2, x_3)) - x_1$ (line 324). -/
noncomputable def asymSymmetryKernel (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) - x 0

theorem asymSymmetryKernel_def :
    asymSymmetryKernel = fun x : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) - x 0 := by
  ext x
  rw [asymSymmetryKernel]

@[simp]
theorem asymSymmetryKernel_apply (x : Fin 3 → ℝ) :
    asymSymmetryKernel x =
      (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) - x 0 := by
  rw [asymSymmetryKernel_def]

/-- Symmetric degree-$3$ $U$-statistic kernel (`\label{h}`, line 334):
$h(x_1, x_2, x_3) = \frac{1}{2}(\max(x_1, x_2, x_3) + \min(x_1, x_2, x_3)) -
\frac{1}{3}(x_1 + x_2 + x_3)$. -/
noncomputable def symmetryKernel (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) -
    (1 / 3 : ℝ) * (x 0 + x 1 + x 2)

theorem symmetryKernel_def :
    symmetryKernel = fun x : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) -
        (1 / 3 : ℝ) * (x 0 + x 1 + x 2) := by
  ext x
  rw [symmetryKernel]

@[simp]
theorem symmetryKernel_apply (x : Fin 3 → ℝ) :
    symmetryKernel x =
      (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) -
        (1 / 3 : ℝ) * (x 0 + x 1 + x 2) := by
  rw [symmetryKernel_def]

/-- Degree-$3$ $U$-statistic $\widehat{\Delta}_n$ for testing distributional symmetry
(`\label{test statistic}`, line 330). -/
noncomputable def symmetryUStat {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  orderedUStatistic symmetryKernel x

theorem symmetryUStat_def {n : ℕ} :
    (symmetryUStat : (Fin n → ℝ) → ℝ) = orderedUStatistic symmetryKernel := by
  ext x
  rw [symmetryUStat]

@[simp]
theorem symmetryUStat_apply {n : ℕ} (x : Fin n → ℝ) :
    symmetryUStat x = orderedUStatistic symmetryKernel x := by
  rw [symmetryUStat_def]

/-- Order-statistic representation of $\widehat{\Delta}_n$ (line 359, written in $0$-based indexing
$r \in \{0, \dots, n - 1\}$ corresponding to $1$-based $i = r + 1$):
$$\frac{n + 4}{2 n (n - 2)} \sum_{r=0}^{n-1} X_{(r+1)} -
\frac{3}{n (n - 1)(n - 2)} \sum_{r=0}^{n-1} ((r + 1)(n - r) - 1) X_{(r+1)}.$$ -/
noncomputable def symmetryOrderStatFormula {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + 4) / (2 * (n : ℝ) * ((n : ℝ) - 2)) *
      ∑ r : Fin n, TauCeti.orderStatistic r x -
    3 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) *
      ∑ r : Fin n, ((((r : ℕ) + 1 : ℝ) * ((n : ℝ) - (r : ℕ)) - 1) * TauCeti.orderStatistic r x)

theorem symmetryOrderStatFormula_def {n : ℕ} (x : Fin n → ℝ) :
    symmetryOrderStatFormula x =
      ((n : ℝ) + 4) / (2 * (n : ℝ) * ((n : ℝ) - 2)) *
          ∑ r : Fin n, TauCeti.orderStatistic r x -
        3 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) *
          ∑ r : Fin n,
            ((((r : ℕ) + 1 : ℝ) * ((n : ℝ) - (r : ℕ)) - 1) * TauCeti.orderStatistic r x) := by
  rw [symmetryOrderStatFormula]

/-! ### 5. Asymptotic Influence Function $K(x)$ and Variance $\sigma^2$ (Theorem 2) -/

/-- Asymptotic influence function $K(x)$ corresponding to $3 \mathbb{E}[h(x, X_2, X_3)]$ up to
an additive constant (Theorem 2, `\label{thm2}`, line 370):
$$K(x) = 3 x F(x)(F(x) - 1) + \frac{x}{2} + 3 \int_{(-\infty, x]} y(1 - 2 F(y))\, d\mu(y).$$ -/
noncomputable def influenceKernel (μ : Measure ℝ) (x : ℝ) : ℝ :=
  3 * x * cdf μ x * (cdf μ x - 1) + x / 2 + 3 * ∫ y in Set.Iic x, y * (1 - 2 * cdf μ y) ∂μ

theorem influenceKernel_def (μ : Measure ℝ) (x : ℝ) :
    influenceKernel μ x =
      3 * x * cdf μ x * (cdf μ x - 1) + x / 2 +
        3 * ∫ y in Set.Iic x, y * (1 - 2 * cdf μ y) ∂μ := by
  rw [influenceKernel]

/-- Asymptotic variance $\sigma^2 = \mathrm{Var}(K(X))$ of $\sqrt{n}(\widehat{\Delta}_n - \Delta)$
(Theorem 2, `\label{thm2}`, line 365). -/
noncomputable def asympVariance (μ : Measure ℝ) : ℝ :=
  Var[influenceKernel μ; μ]

theorem asympVariance_def (μ : Measure ℝ) :
    asympVariance μ = Var[influenceKernel μ; μ] := by
  rw [asympVariance]

/-! ### 6. Jackknife and Adjusted Jackknife Empirical Likelihood (Sections 3.1–3.2) -/

/-- Jackknife pseudo-values $\widehat{\mathcal{V}}_i = (n + 1)\widehat{\Delta}_{n+1} -
n \widehat{\Delta}_n^{(-i)}$ (`\label{vi}`, line 452). -/
noncomputable def symmetryJackknifePseudoValue {n : ℕ} (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  jackknifePseudoValue symmetryUStat symmetryUStat x i

theorem symmetryJackknifePseudoValue_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    symmetryJackknifePseudoValue x = jackknifePseudoValue symmetryUStat symmetryUStat x := by
  ext i
  rw [symmetryJackknifePseudoValue]

@[simp]
theorem symmetryJackknifePseudoValue_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    symmetryJackknifePseudoValue x i = jackknifePseudoValue symmetryUStat symmetryUStat x i := by
  rw [symmetryJackknifePseudoValue_def]

/-- Feasibility of probability weights $p = (p_1, \dots, p_m)$ for the empirical likelihood
problem with moment constraint $\sum_{i=1}^m p_i v_i = 0$ (`\label{eq.13}`, line 459). -/
def jelFeasible {m : ℕ} (v : Fin m → ℝ) (p : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧ (∑ i : Fin m, p i * v i = 0)

theorem jelFeasible_iff {m : ℕ} {v p : Fin m → ℝ} :
    jelFeasible v p ↔
      (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧ (∑ i : Fin m, p i * v i = 0) := by
  rw [jelFeasible]

/-- Jackknife empirical likelihood ratio $\mathcal{R}$ (`\label{R}`, line 466). -/
noncomputable def jelRatio {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  empLikRatio v

theorem jelRatio_def {m : ℕ} (v : Fin m → ℝ) :
    jelRatio v = empLikRatio v := by
  rw [jelRatio]

/-- Jackknife empirical log-likelihood ratio statistic $-2 \log \mathcal{R}$ (line 476 &
Theorem 3, `\label{thm3}`). -/
noncomputable def jelWilksStat {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  empLikWilksStat v

theorem jelWilksStat_def {m : ℕ} (v : Fin m → ℝ) :
    jelWilksStat v = empLikWilksStat v := by
  rw [jelWilksStat]

/-- Adjustment scale $k_n = \max(1, \log(n) / 2)$ for AJEL (`\label{wi}`, line 526). -/
noncomputable def ajelWeightFactor (n : ℕ) : ℝ :=
  max 1 (Real.log (n : ℝ) / 2)

theorem ajelWeightFactor_def (n : ℕ) :
    ajelWeightFactor n = max 1 (Real.log (n : ℝ) / 2) := by
  rw [ajelWeightFactor]

/-- Adjusted jackknife pseudo-values $\widehat{\mathcal{W}}_0, \dots, \widehat{\mathcal{W}}_{n+1}$
on a sample of size $n + 1$, appending $\widehat{\mathcal{W}}_{n+1} =
-k_{n+1} \widehat{\Delta}_{n+1}$ (`\label{wi}`, lines 524–527). -/
noncomputable def ajelPseudoValue {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (symmetryJackknifePseudoValue x) (-ajelWeightFactor (n + 1) * symmetryUStat x)

theorem ajelPseudoValue_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ajelPseudoValue x =
      Fin.snoc (symmetryJackknifePseudoValue x) (-ajelWeightFactor (n + 1) * symmetryUStat x) := by
  rw [ajelPseudoValue]

@[simp]
theorem ajelPseudoValue_castSucc {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ajelPseudoValue x i.castSucc = symmetryJackknifePseudoValue x i := by
  simp [ajelPseudoValue_def]

@[simp]
theorem ajelPseudoValue_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ajelPseudoValue x (Fin.last (n + 1)) = -ajelWeightFactor (n + 1) * symmetryUStat x := by
  simp [ajelPseudoValue_def]

/-- Adjusted jackknife empirical likelihood ratio $\mathcal{R}^{ad}$ (line 535). -/
noncomputable def ajelRatio {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  empLikRatio (ajelPseudoValue x)

theorem ajelRatio_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ajelRatio x = empLikRatio (ajelPseudoValue x) := by
  rw [ajelRatio]

/-- Adjusted jackknife empirical log-likelihood ratio statistic $-2 \log \mathcal{R}^{ad}$
(line 539 & Theorem 4, `\label{thm4}`). -/
noncomputable def ajelWilksStat {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  empLikWilksStat (ajelPseudoValue x)

theorem ajelWilksStat_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ajelWilksStat x = empLikWilksStat (ajelPseudoValue x) := by
  rw [ajelWilksStat]

/-! ### 7. Bootstrap Resampling (`\label{alg:bootstrap}`) and Skewed Alternatives (Section 4) -/

/-- Nonparametric bootstrap resample indexed by `idx : Fin n → Fin n` (Algorithm 1, line 437). -/
def bootstrapResample {n : ℕ} (x : Fin n → ℝ) (idx : Fin n → Fin n) : Fin n → ℝ :=
  x ∘ idx

theorem bootstrapResample_def {n : ℕ} (x : Fin n → ℝ) (idx : Fin n → Fin n) :
    bootstrapResample x idx = x ∘ idx := by
  rw [bootstrapResample]

@[simp]
theorem bootstrapResample_apply {n : ℕ} (x : Fin n → ℝ) (idx : Fin n → Fin n) (j : Fin n) :
    bootstrapResample x idx j = x (idx j) := by
  rw [bootstrapResample_def]; rfl

/-- Two-sided critical-region rejection rule
$\widehat{\Delta}_n < C_1 \lor \widehat{\Delta}_n > C_2$ (Algorithm 1, line 442). -/
def bootstrapReject (Δ_hat C₁ C₂ : ℝ) : Prop :=
  Δ_hat < C₁ ∨ C₂ < Δ_hat

theorem bootstrapReject_iff {Δ_hat C₁ C₂ : ℝ} :
    bootstrapReject Δ_hat C₁ C₂ ↔ Δ_hat < C₁ ∨ C₂ < Δ_hat := by
  rw [bootstrapReject]

/-- Fernández–Steel skewed density $g(x; \theta) = f(x / (1 + \theta)) \mathbf{1}_{x < 0} +
f((1 + \theta) x) \mathbf{1}_{x \ge 0}$ (line 617). -/
noncomputable def fernandezSteelPDF (f : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  if x < 0 then f (x / (1 + θ)) else f ((1 + θ) * x)

theorem fernandezSteelPDF_def (f : ℝ → ℝ) (θ x : ℝ) :
    fernandezSteelPDF f θ x = if x < 0 then f (x / (1 + θ)) else f ((1 + θ) * x) := by
  rw [fernandezSteelPDF]

/-- Azzalini skew-symmetric density $g(x; \theta) = 2 f(x) F(\theta x)$ (line 622). -/
noncomputable def azzaliniPDF (f F : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  2 * f x * F (θ * x)

theorem azzaliniPDF_def (f F : ℝ → ℝ) (θ x : ℝ) :
    azzaliniPDF f F θ x = 2 * f x * F (θ * x) := by
  rw [azzaliniPDF]

/-- Location-contamination CDF $G(x; \theta, \beta) = (1 - \theta) F(x) + \theta F(x - \beta)$
(line 626). -/
noncomputable def contaminationCDF (F : ℝ → ℝ) (θ β x : ℝ) : ℝ :=
  (1 - θ) * F x + θ * F (x - β)

theorem contaminationCDF_def (F : ℝ → ℝ) (θ β x : ℝ) :
    contaminationCDF F θ β x = (1 - θ) * F x + θ * F (x - β) := by
  rw [contaminationCDF]

end Papers.arxiv_2505_08565
