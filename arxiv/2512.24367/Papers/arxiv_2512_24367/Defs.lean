module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.MeasureTheory.Integral.HomogeneousMoments
public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Core Definitions for Distances of Random Points in $l_p^n$-Balls

Foundational definitions and basic algebraic/measurability API for $l_p^n$-norms, unit balls
$B_p^n$, unit spheres $\partial B_p^n$, normalized cone probability measures $\mu_p^n$, uniform
cube and cube-boundary measures, $p$-generalized Gaussian laws, normalized Euclidean distances,
asymptotic equivalence in distribution, limiting central-limit moments and variances, and large
deviation rate functions.

## Main declarations

- `Papers.arxiv_2512_24367.lpNorm`, `Papers.arxiv_2512_24367.lpNorm_eq_convex`,
  `Papers.arxiv_2512_24367.linfNorm`, `Papers.arxiv_2512_24367.linfNorm_eq_convex`,
  `Papers.arxiv_2512_24367.lpBall`, `Papers.arxiv_2512_24367.lpBall_eq_unitLpBall`,
  `Papers.arxiv_2512_24367.mem_lpBall_iff_sum`,
  `Papers.arxiv_2512_24367.lpSphere`, `Papers.arxiv_2512_24367.linfBall`,
  `Papers.arxiv_2512_24367.linfSphere`.
- `Papers.arxiv_2512_24367.coneSector`, `Papers.arxiv_2512_24367.radialProj`,
  `Papers.arxiv_2512_24367.lpBallUniformMeasure`, `Papers.arxiv_2512_24367.coneMeasure`,
  `Papers.arxiv_2512_24367.linfBallUniformMeasure`,
  `Papers.arxiv_2512_24367.linfSphereUniformMeasure`.
- `Papers.arxiv_2512_24367.momentRatio`, `Papers.arxiv_2512_24367.cltMean`,
  `Papers.arxiv_2512_24367.cltVariance`, `Papers.arxiv_2512_24367.genGaussianConst`,
  `Papers.arxiv_2512_24367.genGaussianPDF`, `Papers.arxiv_2512_24367.genGaussianMeasure`,
  `Papers.arxiv_2512_24367.genGaussianV2Const`, `Papers.arxiv_2512_24367.genGaussianV2PDF`,
  `Papers.arxiv_2512_24367.genGaussianV2Measure`.
- `Papers.arxiv_2512_24367.normDist`, `Papers.arxiv_2512_24367.linfNormDist`,
  `Papers.arxiv_2512_24367.AsympEquivInDist`, `Papers.arxiv_2512_24367.lpPairVec5`,
  `Papers.arxiv_2512_24367.lpEffectiveSet5`, `Papers.arxiv_2512_24367.lpJointLaw5`,
  `Papers.arxiv_2512_24367.lpJointCgf5`, `Papers.arxiv_2512_24367.lpBoundaryRate5`,
  `Papers.arxiv_2512_24367.radialPowerRate`, `Papers.arxiv_2512_24367.lpBallRate5`,
  `Papers.arxiv_2512_24367.lpLessTwoRate`, `Papers.arxiv_2512_24367.cubeRate`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1 & Section 2.2: `lpNorm`, `linfNorm`, `lpBall`, `lpSphere`, `linfBall`,
    `linfSphere`, `coneMeasure`, `lpBallUniformMeasure`, `momentRatio`, `cltMean`,
    `cltVariance`, `genGaussianConst`, `genGaussianPDF`, `genGaussianMeasure`,
    `genGaussianV2Const`, `genGaussianV2PDF`, `genGaussianV2Measure`.
  - Section 1.2 & Section 5–6: `normDist`, `linfNormDist`, `lpPairVec5`, `lpEffectiveSet5`,
    `lpJointLaw5`, `lpJointCgf5`, `lpBoundaryRate5`, `radialPowerRate`, `lpBallRate5`,
    `lpLessTwoRate`, `cubeRate`.
  - Section 2.1: `AsympEquivInDist`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_24367

/-! ### 1. $l_p^n$-Norms, Unit Balls, Spheres, and Cone Measures -/

/-- The canonical $l_p^n$-norm on `EuclideanSpace ℝ (Fin n)`, defined via `Convex.lpNorm` as
`Convex.lpNorm (ENNReal.ofReal p) x` (equal to $(\sum_{i=1}^n |x_i|^p)^{1/p}$ for $p > 0$). -/
def lpNorm (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Convex.lpNorm (ENNReal.ofReal p) x

/-- Definitional bridge from `lpNorm` to `Convex.lpNorm`. -/
theorem lpNorm_eq_convex (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = Convex.lpNorm (ENNReal.ofReal p) x := by rfl

/-- Coordinate-sum expansion of `lpNorm` for finite $p > 0$. -/
theorem lpNorm_def {p : ℝ} (hp : 0 < p) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) :=
  Convex.lpNorm_ofReal_eq_sum hp x

/-- The canonical $l_\infty^n$-norm $\max_{1 \le i \le n} |x_i|$ on `EuclideanSpace ℝ (Fin n)`,
defined via `Convex.lpNorm ⊤`. -/
def linfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Convex.lpNorm ⊤ x

/-- Definitional bridge from `linfNorm` to `Convex.lpNorm ⊤`. -/
theorem linfNorm_eq_convex {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = Convex.lpNorm ⊤ x := by rfl

/-- Supremum expansion of `linfNorm`. -/
theorem linfNorm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = ⨆ i : Fin n, |x i| :=
  Convex.lpNorm_top_eq x

/-- The closed unit $l_p^n$-ball $B_p^n = \{x \in \mathbb{R}^n : \sum_{i=1}^n |x_i|^p \le 1\}$,
defined via `MeasureTheory.unitLpBall`. -/
def lpBall (p : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  MeasureTheory.unitLpBall n p

/-- Definitional bridge from `lpBall` to `MeasureTheory.unitLpBall`. -/
theorem lpBall_eq_unitLpBall (p : ℝ) (n : ℕ) :
    lpBall p n = MeasureTheory.unitLpBall n p := by rfl

/-- Coordinate-sum membership characterization of `lpBall`. -/
@[simp, grind =]
theorem mem_lpBall_iff_sum {p : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpBall p n ↔ ∑ i : Fin n, |x i| ^ p ≤ 1 := by
  exact MeasureTheory.mem_unitLpBall_iff

/-- Norm membership characterization of `lpBall` for $p > 0$. -/
theorem mem_lpBall_iff {p : ℝ} (hp : 0 < p) {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpBall p n ↔ lpNorm p x ≤ 1 := by
  rw [lpBall_eq_unitLpBall, MeasureTheory.mem_unitLpBall_iff, lpNorm_eq_convex,
    ← Convex.lpNorm_ofReal_rpow_eq_sum hp x]
  nth_rw 1 [← Real.one_rpow p]
  exact Real.rpow_le_rpow_iff (Convex.lpNorm_nonneg (ENNReal.ofReal p) x) zero_le_one hp

/-- The unit $l_p^n$-sphere $\partial B_p^n = \{x \in \mathbb{R}^n : \|x\|_p = 1\}$. -/
def lpSphere (p : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm p x = 1}

/-- Membership characterization of `lpSphere`. -/
@[simp, grind =]
theorem mem_lpSphere_iff {p : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpSphere p n ↔ lpNorm p x = 1 := by exact Iff.rfl

/-- The $n$-dimensional unit cube $B_\infty^n = \{x \in \mathbb{R}^n : \|x\|_\infty \le 1\}$. -/
def linfBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | linfNorm x ≤ 1}

/-- Membership characterization of `linfBall`. -/
@[simp, grind =]
theorem mem_linfBall_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linfBall n ↔ linfNorm x ≤ 1 := by exact Iff.rfl

/-- The boundary $\partial B_\infty^n = \{x \in \mathbb{R}^n : \|x\|_\infty = 1\}$ of the unit
cube. -/
def linfSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | linfNorm x = 1}

/-- Membership characterization of `linfSphere`. -/
@[simp, grind =]
theorem mem_linfSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linfSphere n ↔ linfNorm x = 1 := by exact Iff.rfl

/-- The radial cone sector $\{t a : a \in A, \, 0 < t \le 1\}$ generated by $A \subseteq
\mathbb{R}^n$. -/
def coneSector (p : ℝ) (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ a ∈ A ∩ lpSphere p n, ∃ t ∈ Set.Ioc (0 : ℝ) 1, y = t • a}

/-- Definitional expansion of `coneSector`. -/
theorem coneSector_def (p : ℝ) (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    coneSector p n A = {y | ∃ a ∈ A ∩ lpSphere p n, ∃ t ∈ Set.Ioc (0 : ℝ) 1, y = t • a} := by
  rfl

/-- Radial projection $x \mapsto \|x\|_p^{-1} x$ onto the $l_p^n$-sphere. -/
def radialProj (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (lpNorm p x)⁻¹ • x

/-- Definitional expansion of `radialProj`. -/
theorem radialProj_def (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    radialProj p x = (lpNorm p x)⁻¹ • x := by rfl

/-- Uniform probability measure on the unit $l_p^n$-ball $B_p^n$ with respect to Lebesgue
measure. -/
def lpBallUniformMeasure (p : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.cond volume (lpBall p n)

/-- Definitional expansion of `lpBallUniformMeasure`. -/
theorem lpBallUniformMeasure_def (p : ℝ) (n : ℕ) :
    lpBallUniformMeasure p n = ProbabilityTheory.cond volume (lpBall p n) := by rfl

/-- Normalized cone probability measure $\mu_p^n$ on $\partial B_p^n$, realized as the radial
projection pushforward of the uniform measure on $B_p^n$. -/
def coneMeasure (p : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (lpBallUniformMeasure p n).map (radialProj p)

/-- Definitional expansion of `coneMeasure`. -/
theorem coneMeasure_def (p : ℝ) (n : ℕ) :
    coneMeasure p n = (lpBallUniformMeasure p n).map (radialProj p) := by rfl

/-- Uniform probability measure on the $n$-dimensional unit cube $B_\infty^n = [-1, 1]^n$. -/
def linfBallUniformMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1)).map
    (WithLp.equiv 2 (Fin n → ℝ)).symm

/-- Definitional expansion of `linfBallUniformMeasure`. -/
theorem linfBallUniformMeasure_def (n : ℕ) :
    linfBallUniformMeasure n =
      (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1)).map
        (WithLp.equiv 2 (Fin n → ℝ)).symm := by rfl

/-- Facet embedding placing $\pm 1$ in coordinate $k$ and $u_i$ in coordinates $i \ne k$. -/
def cubeBoundaryFacet (n : ℕ) (k : Fin n) (s : Bool) (u : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i = k then (if s then (1 : ℝ) else (-1 : ℝ)) else u i)

/-- Definitional expansion of `cubeBoundaryFacet`. -/
theorem cubeBoundaryFacet_def (n : ℕ) (k : Fin n) (s : Bool) (u : Fin n → ℝ) :
    cubeBoundaryFacet n k s u =
      WithLp.toLp 2 (fun i : Fin n ↦ if i = k then (if s then (1 : ℝ) else (-1 : ℝ)) else u i) := by
  rfl

/-- Uniform surface/cone probability measure on the boundary $\partial B_\infty^n$ of the
$n$-dimensional unit cube, obtained by selecting a facet $(k, s) \in \mathrm{Fin}\,n \times
\{\pm 1\}$ uniformly and drawing the remaining $n - 1$ coordinates i.i.d. uniformly on $[-1, 1]$. -/
def linfSphereUniformMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((n : ℝ≥0∞) * 2)⁻¹ • ∑ k : Fin n, ∑ s : Bool,
    (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1)).map
      (cubeBoundaryFacet n k s)

/-- Definitional expansion of `linfSphereUniformMeasure`. -/
theorem linfSphereUniformMeasure_def (n : ℕ) :
    linfSphereUniformMeasure n =
      ((n : ℝ≥0∞) * 2)⁻¹ • ∑ k : Fin n, ∑ s : Bool,
        (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (-1) 1)).map
          (cubeBoundaryFacet n k s) := by rfl

/-! ### 2. Basic Properties of $l_p^n$-Norms and Measurability -/

@[simp]
theorem lpNorm_zero (p : ℝ) (n : ℕ) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  Convex.lpNorm_zero (ENNReal.ofReal p)

theorem lpNorm_nonneg (p : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lpNorm p x :=
  Convex.lpNorm_nonneg (ENNReal.ofReal p) x

theorem lpNorm_smul {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (c • x) = |c| * lpNorm p x :=
  Convex.lpNorm_smul (by simpa using ENNReal.ofReal_le_ofReal hp) c x

@[simp]
theorem lpNorm_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lpNorm 2 x = ‖x‖ := by
  rw [lpNorm_eq_convex, ENNReal.ofReal_ofNat]
  exact Convex.lpNorm_two_eq x

@[fun_prop]
theorem measurable_lpNorm (p : ℝ) (n : ℕ) :
    Measurable (lpNorm p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  by_cases hp : 0 < p
  · have hfun : (lpNorm p : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun x ↦ (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := funext (lpNorm_def hp)
    rw [hfun]
    refine Measurable.pow_const ?_ (1 / p)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.norm).pow_const p
  · have hof : ENNReal.ofReal p = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hp)
    have hfun : (lpNorm p : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun x ↦ ∑ i : Fin n, if x i = 0 then (0 : ℝ) else 1 := by
      ext x
      rw [lpNorm_eq_convex, hof, Convex.lpNorm_def, PiLp.norm_eq_card]
      simp only [norm_ne_zero_iff]
      classical
      have hcard : ({i : Fin n | x i ≠ 0} : Set (Fin n)).toFinite.toFinset.card =
          ∑ i : Fin n, if x i = 0 then 0 else 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
          mul_one]
        congr 1
        ext i
        simp
      exact_mod_cast hcard
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite (measurableSet_eq_fun
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable measurable_const)
      measurable_const measurable_const

theorem measurableSet_lpBall (p : ℝ) (n : ℕ) : MeasurableSet (lpBall p n) := by
  have hset : lpBall p n = {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ p ≤ 1} := by
    ext x; exact mem_lpBall_iff_sum
  rw [hset]
  refine measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.norm).pow_const p

theorem measurableSet_lpSphere (p : ℝ) (n : ℕ) : MeasurableSet (lpSphere p n) :=
  measurableSet_eq_fun (measurable_lpNorm p n) measurable_const

@[fun_prop]
theorem measurable_radialProj (p : ℝ) (n : ℕ) :
    Measurable (radialProj p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold radialProj
  exact ((measurable_lpNorm p n).inv).smul measurable_id

/-! ### 3. Moments, $p$-Generalized Gaussian Law, Distances, and Rate Functions -/

/-- The absolute moment ratio $M_p(\alpha) = \Gamma((\alpha + 1)/p) / \Gamma(1/p)$ for
$1 \le p < \infty$ and $\alpha \ge 0$. -/
def momentRatio (p α : ℝ) : ℝ :=
  Real.Gamma ((α + 1) / p) / Real.Gamma (1 / p)

/-- Definitional expansion of `momentRatio`. -/
theorem momentRatio_def (p α : ℝ) :
    momentRatio p α = Real.Gamma ((α + 1) / p) / Real.Gamma (1 / p) := by rfl

/-- The asymptotic mean $\sqrt{2}\,\sqrt{\Gamma(3/p)/\Gamma(1/p)}\,p^{1/p}$ of the normalized
distance between two independent random points in $B_p^n$ or $\partial B_p^n$. -/
def cltMean (p : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (Real.Gamma (3 / p) / Real.Gamma (1 / p)) * p ^ (1 / p)

/-- Definitional expansion of `cltMean`. -/
theorem cltMean_def (p : ℝ) :
    cltMean p =
      Real.sqrt 2 * Real.sqrt (Real.Gamma (3 / p) / Real.Gamma (1 / p)) * p ^ (1 / p) := by
  rfl

/-- The limiting central-limit variance
$\sigma_p^2 = \frac{p^{2/p}(M_p(4) + (1 - 4/p) (M_p(2))^2)}{4 M_p(2)}$ (`EqCLTVariance`). -/
def cltVariance (p : ℝ) : ℝ :=
  (p ^ (2 / p) * (momentRatio p 4 + (1 - 4 / p) * (momentRatio p 2) ^ 2)) /
    (4 * momentRatio p 2)

/-- Definitional expansion of `cltVariance`. -/
theorem cltVariance_def (p : ℝ) :
    cltVariance p =
      (p ^ (2 / p) * (momentRatio p 4 + (1 - 4 / p) * (momentRatio p 2) ^ 2)) /
        (4 * momentRatio p 2) := by rfl

/-- Normalization constant $C_p = 2 p^{1/p} \Gamma(1 + 1/p)$ of the scaled $p$-generalized
Gaussian density $C_p^{-1} e^{-|x|^p / p}$ for $1 \le p < \infty$. -/
def genGaussianConst (p : ℝ) : ℝ :=
  2 * p ^ (1 / p) * Real.Gamma (1 + 1 / p)

/-- Definitional expansion of `genGaussianConst`. -/
theorem genGaussianConst_def (p : ℝ) :
    genGaussianConst p = 2 * p ^ (1 / p) * Real.Gamma (1 + 1 / p) := by rfl

/-- Probability density function $f_p(x) = C_p^{-1} \exp(-|x|^p / p)$ of the scaled
$p$-generalized Gaussian distribution on $\mathbb{R}$. -/
def genGaussianPDF (p x : ℝ) : ℝ :=
  (genGaussianConst p)⁻¹ * Real.exp (- |x| ^ p / p)

/-- Definitional expansion of `genGaussianPDF`. -/
theorem genGaussianPDF_def (p x : ℝ) :
    genGaussianPDF p x = (genGaussianConst p)⁻¹ * Real.exp (- |x| ^ p / p) := by rfl

/-- The scaled $p$-generalized Gaussian probability measure on $\mathbb{R}$ for
$1 \le p < \infty$. -/
def genGaussianMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (genGaussianPDF p x))

/-- Definitional expansion of `genGaussianMeasure`. -/
theorem genGaussianMeasure_def (p : ℝ) :
    genGaussianMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (genGaussianPDF p x)) := by
  rfl

/-- Normalization constant $2 \Gamma(1 + 1/p)$ of the unit-scale $p$-generalized Gaussian density
$f_p(x) = (2 \Gamma(1 + 1/p))^{-1} e^{-|x|^p}$ for $1 \le p < \infty$. -/
def genGaussianV2Const (p : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / p)

/-- Probability density function $f_p(x) = (2 \Gamma(1 + 1/p))^{-1} \exp(-|x|^p)$ on
$\mathbb{R}$. -/
def genGaussianV2PDF (p x : ℝ) : ℝ :=
  (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p)

/-- Unit-scale $p$-generalized Gaussian probability measure on $\mathbb{R}$ with density
$(2 \Gamma(1 + 1/p))^{-1} e^{-|x|^p}$ (`EqGeneratorDensity`). -/
def genGaussianV2Measure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (genGaussianV2PDF p x))

/-- Normalized Euclidean distance $n^{1/p - 1/2} \|x - y\|_2$ for $l_p^n$-balls with
$1 \le p < \infty$. -/
def normDist (p : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) ^ (1 / p - 1 / 2) * ‖x - y‖

/-- Definitional expansion of `normDist`. -/
theorem normDist_def (p : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    normDist p n x y = (n : ℝ) ^ (1 / p - 1 / 2) * ‖x - y‖ := by rfl

/-- Normalized Euclidean distance $n^{-1/2} \|x - y\|_2$ for the $n$-dimensional cube
$B_\infty^n$. -/
def linfNormDist (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖x - y‖

/-- Definitional expansion of `linfNormDist`. -/
theorem linfNormDist_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    linfNormDist n x y = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖x - y‖ := by rfl

/-- Asymptotic equivalence in distribution $X_i \overset{d}{\sim} Y_i$, defined as convergence in
probability $|X_i - Y_i| \xrightarrow{P} 0$. -/
def AsympEquivInDist {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X Y : ∀ i, Ω i → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (P i).real {ω | ε < |X i ω - Y i ω|}) l (nhds 0)

/-- Definitional expansion of `AsympEquivInDist`. -/
theorem asympEquivInDist_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (X Y : ∀ i, Ω i → ℝ) :
    AsympEquivInDist l P X Y ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun i ↦ (P i).real {ω | ε < |X i ω - Y i ω|}) l (nhds 0) := by
  exact Iff.rfl

/-- Five-dimensional coordinate vector $(x^2, y^2, x y, |x|^p, |y|^p)$ used in both the CLT
delta method (Section 4.1) and the 5D Cramér large deviation principle (Section 5.1, `EqFiveMeans`).
-/
def lpPairVec5 (p : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i : Fin 5 ↦
    match i with
    | 0 => |q.1| ^ 2 | 1 => |q.2| ^ 2 | 2 => q.1 * q.2 | 3 => |q.1| ^ p | 4 => |q.2| ^ p)

/-- Coordinate 0 of `lpPairVec5 p q`. -/
@[simp]
theorem lpPairVec5_0 (p : ℝ) (q : ℝ × ℝ) : (lpPairVec5 p q) 0 = |q.1| ^ 2 := by rfl

/-- Coordinate 1 of `lpPairVec5 p q`. -/
@[simp]
theorem lpPairVec5_1 (p : ℝ) (q : ℝ × ℝ) : (lpPairVec5 p q) 1 = |q.2| ^ 2 := by rfl

/-- Coordinate 2 of `lpPairVec5 p q`. -/
@[simp]
theorem lpPairVec5_2 (p : ℝ) (q : ℝ × ℝ) : (lpPairVec5 p q) 2 = q.1 * q.2 := by rfl

/-- Coordinate 3 of `lpPairVec5 p q`. -/
@[simp]
theorem lpPairVec5_3 (p : ℝ) (q : ℝ × ℝ) : (lpPairVec5 p q) 3 = |q.1| ^ p := by rfl

/-- Coordinate 4 of `lpPairVec5 p q`. -/
@[simp]
theorem lpPairVec5_4 (p : ℝ) (q : ℝ × ℝ) : (lpPairVec5 p q) 4 = |q.2| ^ p := by rfl

/-- Measurability of `lpPairVec5 p`. -/
@[fun_prop]
theorem measurable_lpPairVec5 (p : ℝ) : Measurable (lpPairVec5 p) := by
  unfold lpPairVec5
  refine (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact measurable_fst.norm.pow_const 2
  · exact measurable_snd.norm.pow_const 2
  · exact measurable_fst.mul measurable_snd
  · exact measurable_fst.norm.pow_const p
  · exact measurable_snd.norm.pow_const p

/-- Effective state set $\mathcal{E} = \{(a,b,c,u,v) \in \mathbb{R}^5 : a,b \ge 0,\ u,v > 0,\
c^2 \le ab\}$ (Section 1.2 & Section 5.1). -/
def lpEffectiveSet5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 ≤ v 0 * v 1 ∧ 0 < v 3 ∧ 0 < v 4}

/-- Measurability of `lpEffectiveSet5`. -/
theorem measurableSet_lpEffectiveSet5 : MeasurableSet lpEffectiveSet5 := by
  have hc (i : Fin 5) : Measurable (fun v : EuclideanSpace ℝ (Fin 5) ↦ v i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i).measurable
  have h0 : MeasurableSet {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 0} :=
    measurableSet_le measurable_const (hc 0)
  have h1 : MeasurableSet {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) ≤ v 1} :=
    measurableSet_le measurable_const (hc 1)
  have h2 : MeasurableSet {v : EuclideanSpace ℝ (Fin 5) | v 2 ^ 2 ≤ v 0 * v 1} :=
    measurableSet_le ((hc 2).pow_const 2) ((hc 0).mul (hc 1))
  have h3 : MeasurableSet {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) < v 3} :=
    measurableSet_lt measurable_const (hc 3)
  have h4 : MeasurableSet {v : EuclideanSpace ℝ (Fin 5) | (0 : ℝ) < v 4} :=
    measurableSet_lt measurable_const (hc 4)
  exact h0.inter (h1.inter (h2.inter (h3.inter h4)))

/-- Joint law on $\mathbb{R}^5$ of $(g_1^2, (g_1')^2, g_1 g_1', |g_1|^p, |g_1'|^p)$ for
independent unit-scale $p$-generalized Gaussian random variables $g_1, g_1'$. -/
def lpJointLaw5 (p : ℝ) : Measure (EuclideanSpace ℝ (Fin 5)) :=
  ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p)

/-- Five-dimensional cumulant generating function $\widetilde{\Lambda}_p(t)$
(`EqLogMGFFiveIntro`, Section 1.2 & Section 5.1). -/
def lpJointCgf5 (p : ℝ) (t : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ProbabilityTheory.mvCgf (lpJointLaw5 p) t

/-- Large deviation rate function $I_p(z)$ for the normalized distance on $\partial B_p^n$ when
$2 \le p < \infty$ (`EqRatePgeqTwo`, Theorem `ThmLDPpgeq2`). -/
def lpBoundaryRate5 (p z : ℝ) : ℝ≥0∞ :=
  if 0 ≤ z then
    ⨅ (v : EuclideanSpace ℝ (Fin 5)) (_ : v ∈ lpEffectiveSet5)
      (_ : v 0 * (v 3) ^ (-(2 / p)) + v 1 * (v 4) ^ (-(2 / p)) -
        2 * v 2 * (v 3 * v 4) ^ (-(1 / p)) = z ^ 2),
      ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v
  else ∞

/-- Large deviation rate function $I_U(z) = -\log z$ on $(0, 1]$ (and $+\infty$ otherwise) for
the radial power sequence $U^{1/n}$ where $U \sim \mathrm{Unif}([0, 1])$. -/
def radialPowerRate (z : ℝ) : ℝ≥0∞ :=
  if 0 < z ∧ z ≤ 1 then ENNReal.ofReal (-Real.log z) else ∞

/-- Definitional expansion of `radialPowerRate`. -/
theorem radialPowerRate_def (z : ℝ) :
    radialPowerRate z = if 0 < z ∧ z ≤ 1 then ENNReal.ofReal (-Real.log z) else ∞ := by rfl

/-- Large deviation rate function $I_p^B(z)$ for the normalized distance on the solid
$l_p^n$-ball $B_p^n$ when $2 \le p < \infty$ (`EqRateBallIntro`, Theorem `ThmLDPpgeq2`). -/
def lpBallRate5 (p z : ℝ) : ℝ≥0∞ :=
  if 0 ≤ z then
    ⨅ (v : EuclideanSpace ℝ (Fin 5)) (_ : v ∈ lpEffectiveSet5)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1) (s : ℝ) (_ : 0 < s) (_ : s ≤ 1)
      (_ : r ^ 2 * v 0 * (v 3) ^ (-(2 / p)) + s ^ 2 * v 1 * (v 4) ^ (-(2 / p)) -
        2 * r * s * v 2 * (v 3 * v 4) ^ (-(1 / p)) = z ^ 2),
      ProbabilityTheory.mvCramerRate (lpJointLaw5 p) v +
        ENNReal.ofReal (-Real.log r) + ENNReal.ofReal (-Real.log s)
  else ∞

/-- Large deviation rate function $I_p(z) = \frac{2^{1-p}}{p} (z^2 - c_p^2)^{p/2}$ for
$z \ge c_p$ (and $+\infty$ otherwise) in the regime $1 \le p < 2$ (`EqRatePlessTwo`,
Theorem `ThmLDPpless2`). -/
def lpLessTwoRate (p z : ℝ) : ℝ≥0∞ :=
  if cltMean p ≤ z then
    ENNReal.ofReal ((2 ^ (1 - p) / p) * (z ^ 2 - (cltMean p) ^ 2) ^ (p / 2))
  else ∞

/-- Cumulant generating function $\Lambda(t) = \log \mathbb{E}[e^{t |u_1 - u_1'|^2}]$ for
independent $u_1, u_1' \sim \mathrm{Unif}([-1, 1])$. -/
def cubeSqDistCgf (t : ℝ) : ℝ :=
  ProbabilityTheory.cgf (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
    ((TauCeti.Probability.uniformMeasure (-1) 1).prod
      (TauCeti.Probability.uniformMeasure (-1) 1)) t

/-- Definitional expansion of `cubeSqDistCgf`. -/
theorem cubeSqDistCgf_def (t : ℝ) :
    cubeSqDistCgf t = ProbabilityTheory.cgf (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
      ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)) t := by rfl

/-- Large deviation rate function for the normalized distance $n^{-1/2} \|X^{(n)} - Y^{(n)}\|_2$
on the $n$-dimensional unit cube $B_\infty^n$. -/
def cubeRate (z : ℝ) : ℝ≥0∞ :=
  if 0 ≤ z then
    ⨅ (x : ℝ) (_ : 0 ≤ x) (_ : Real.sqrt x = z),
      ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
        ((TauCeti.Probability.uniformMeasure (-1) 1).prod
          (TauCeti.Probability.uniformMeasure (-1) 1)) x
  else ∞

/-- Definitional expansion of `cubeRate`. -/
theorem cubeRate_def (z : ℝ) :
    cubeRate z =
      if 0 ≤ z then
        ⨅ (x : ℝ) (_ : 0 ≤ x) (_ : Real.sqrt x = z),
          ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
            ((TauCeti.Probability.uniformMeasure (-1) 1).prod
              (TauCeti.Probability.uniformMeasure (-1) 1)) x
      else ∞ := by rfl

end Papers.arxiv_2512_24367
