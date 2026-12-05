module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Multiparameter Increments, Brownian Sheet, Donsker, and Kac–Stroock Kernels

Foundational definitions and algebraic/analytic identities for `arXiv:2504.00733`:

1. **Parameter box and rectangular increments**: the $d$-dimensional parameter box
   $[0, T] = \prod_{i=1}^d [0, T_i] \subset \mathbb{R}_+^d$ (`paramBox T`), half-open rectangles
   $(s, t] = \prod_{i=1}^d (s_i, t_i]$ (`openClosedRect s t`), the rectangular increment
   $\Delta_s X(t)$ (`rectIncrement`), axis-vanishing processes (`VanishesOnAxes`), and the
   integral-increment formula $\Delta_s X(t) = \int_{(s, t]} \varphi$.
2. **Brownian sheet and Wiener integral**: built on `ProbabilityTheory.IsIsonormalProcess` over
   $H = L^2([0, T])$ (`boxMeasure T`), defining `boxIndicatorLp`, `rectIndicatorLp`,
   `mulBoxIndicatorLp`, `IsBrownianSheet`, and `IsWienerIntegralProcess`.
3. **Donsker kernels and continuous random walks**: the piecewise-constant Donsker kernels
   `donskerKernel` and their continuous multiparameter random-walk primitives `donskerWalk`.
4. **Multiparameter Poisson processes and Kac–Stroock kernels**: the coordinate-supremum filtration
   `coordSupFiltration`, `IsMultiparameterPoissonProcess`, `kacStroockKernel`, and
   `kacStroockWalk`.

## Main declarations

* `Papers.arxiv_2504_00733.paramBox`, `Papers.arxiv_2504_00733.openClosedRect`,
  `Papers.arxiv_2504_00733.boxMeasure`, `Papers.arxiv_2504_00733.rectCorner`,
  `Papers.arxiv_2504_00733.rectIncrement`, `Papers.arxiv_2504_00733.VanishesOnAxes`,
  `Papers.arxiv_2504_00733.rectIncrement_integral_Icc`.
* `Papers.arxiv_2504_00733.boxIndicatorLp`, `Papers.arxiv_2504_00733.rectIndicatorLp`,
  `Papers.arxiv_2504_00733.mulBoxIndicatorLp`,
  `Papers.arxiv_2504_00733.IsBrownianSheet`,
  `Papers.arxiv_2504_00733.IsWienerIntegralProcess`.
* `Papers.arxiv_2504_00733.unitCube`, `Papers.arxiv_2504_00733.boxIndexSet`,
  `Papers.arxiv_2504_00733.donskerKernel`, `Papers.arxiv_2504_00733.donskerWalk`.
* `Papers.arxiv_2504_00733.coordSupFiltration`,
  `Papers.arxiv_2504_00733.IsMultiparameterPoissonProcess`,
  `Papers.arxiv_2504_00733.kacStroockKernel`, `Papers.arxiv_2504_00733.kacStroockWalk`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 2 (, lines 106–110): `paramBox`, `openClosedRect`,
    `boxMeasure`, `rectCorner`, `rectIncrement`, `VanishesOnAxes`.
  * Definition 2.1 (lines 112–128, ):
    `boxIndicatorLp`, `rectIndicatorLp`, `mulBoxIndicatorLp`, `IsBrownianSheet`,
    `IsWienerIntegralProcess`.
  * Definition 2.2 (lines 132–145, , ):
    `unitCube`, `boxIndexSet`, `donskerKernel`, `donskerWalk`.
  * Definition 2.3 & Definition 2.4 (lines 148–161): `coordSupFiltration`,
    `IsMultiparameterPoissonProcess`, `kacStroockKernel`, `kacStroockWalk`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_00733

/-! ### 1. Parameter Box, Rectangles, and Rectangular Increments -/

section BoxAndIncrements

variable {d : ℕ}

/-- The $d$-dimensional parameter box $[0, T] = \prod_{i=1}^d [0, T_i] \subset \mathbb{R}^d$. -/
def paramBox (T : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (0 : Fin d → ℝ) T

/-- Definitional expansion of `paramBox`. -/
theorem paramBox_def (T : Fin d → ℝ) : paramBox T = Set.Icc (0 : Fin d → ℝ) T := rfl

/-- Membership characterization for `paramBox`. -/
@[simp, grind =]
theorem mem_paramBox_iff {T x : Fin d → ℝ} :
    x ∈ paramBox T ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ T i := by
  simp only [paramBox, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  exact forall_and.symm

/-- `paramBox T` equals the Cartesian product $\prod_{i=1}^d [0, T_i]$. -/
theorem paramBox_eq_univ_pi (T : Fin d → ℝ) :
    paramBox T = Set.univ.pi fun i : Fin d ↦ Set.Icc 0 (T i) := by
  ext x
  simp only [paramBox, Set.mem_Icc, Set.mem_univ_pi, Pi.le_def, Pi.zero_apply, forall_and]

/-- Compactness of `paramBox T`. -/
theorem isCompact_paramBox (T : Fin d → ℝ) : IsCompact (paramBox T) :=
  isCompact_Icc

/-- Measurability of `paramBox T`. -/
theorem measurableSet_paramBox (T : Fin d → ℝ) : MeasurableSet (paramBox T) :=
  measurableSet_Icc

/-- The $d$-dimensional half-open rectangle $(s, t] = \prod_{i=1}^d (s_i, t_i]$. -/
def openClosedRect (s t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Set.Ioc (s i) (t i)

/-- Definitional expansion of `openClosedRect`. -/
theorem openClosedRect_def (s t : Fin d → ℝ) :
    openClosedRect s t = Set.univ.pi fun i : Fin d ↦ Set.Ioc (s i) (t i) := rfl

/-- Membership characterization for `openClosedRect`. -/
@[simp, grind =]
theorem mem_openClosedRect_iff {s t x : Fin d → ℝ} :
    x ∈ openClosedRect s t ↔ ∀ i : Fin d, s i < x i ∧ x i ≤ t i := by
  simp [openClosedRect]

/-- Measurability of `openClosedRect s t`. -/
theorem measurableSet_openClosedRect (s t : Fin d → ℝ) :
    MeasurableSet (openClosedRect s t) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Volume of `openClosedRect s t`. -/
theorem volume_openClosedRect (s t : Fin d → ℝ) :
    volume (openClosedRect s t) = ∏ i : Fin d, ENNReal.ofReal (t i - s i) := by
  rw [openClosedRect_def]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.volume_Ioc]

/-- Lebesgue measure restricted to the parameter box $[0, T]$. -/
def boxMeasure (T : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  volume.restrict (paramBox T)

/-- Definitional expansion of `boxMeasure`. -/
theorem boxMeasure_def (T : Fin d → ℝ) :
    boxMeasure T = volume.restrict (paramBox T) := rfl

instance isFiniteMeasure_boxMeasure (T : Fin d → ℝ) : IsFiniteMeasure (boxMeasure T) := by
  rw [boxMeasure_def, paramBox_eq_univ_pi]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ < ∞
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- Total volume of `paramBox T`. -/
theorem boxMeasure_univ (T : Fin d → ℝ) :
    boxMeasure T Set.univ = ∏ i : Fin d, ENNReal.ofReal (T i) := by
  rw [boxMeasure_def, paramBox_eq_univ_pi, Measure.restrict_apply_univ]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.volume_Icc, sub_zero]

/-- The corner of the rectangle $[s, t]$ obtained by choosing `s i` for `i ∈ J` and `t i`
otherwise. -/
def rectCorner (s t : Fin d → ℝ) (J : Finset (Fin d)) : Fin d → ℝ :=
  fun i ↦ if i ∈ J then s i else t i

/-- Definitional expansion of `rectCorner`. -/
theorem rectCorner_def (s t : Fin d → ℝ) (J : Finset (Fin d)) :
    rectCorner s t J = fun i ↦ if i ∈ J then s i else t i := rfl

/-- Coordinate evaluation of `rectCorner`. -/
@[simp, grind =]
theorem rectCorner_apply (s t : Fin d → ℝ) (J : Finset (Fin d)) (i : Fin d) :
    rectCorner s t J i = if i ∈ J then s i else t i := rfl

/-- `rectCorner s t ∅` equals `t`. -/
@[simp, grind =]
theorem rectCorner_empty (s t : Fin d → ℝ) : rectCorner s t ∅ = t := by
  ext i; simp

/-- When `s ≤ t`, every corner `rectCorner s t J` lies in `Set.Icc s t`. -/
theorem rectCorner_mem_Icc {s t : Fin d → ℝ} (hst : s ≤ t) (J : Finset (Fin d)) :
    rectCorner s t J ∈ Set.Icc s t := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [rectCorner]; split_ifs
    · exact le_rfl
    · exact hst i
  · dsimp only [rectCorner]; split_ifs
    · exact hst i
    · exact le_rfl

/-- The $d$-dimensional rectangular increment $\Delta_s X(t)$ of
$X : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ over $(s, t]$, defined by
inclusion–exclusion over corners of $[s, t]$. -/
def rectIncrement (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) : ℝ :=
  ∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (rectCorner s t J)

/-- Definitional expansion of `rectIncrement`. -/
theorem rectIncrement_def (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement X s t = ∑ J : Finset (Fin d), (-1 : ℝ) ^ J.card * X (rectCorner s t J) := rfl

/-- Linearity of `rectIncrement` in `X`. -/
theorem rectIncrement_add (X Y : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement (X + Y) s t = rectIncrement X s t + rectIncrement Y s t := by
  simp [rectIncrement, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rectIncrement` in `X`. -/
theorem rectIncrement_smul (c : ℝ) (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ) :
    rectIncrement (c • X) s t = c * rectIncrement X s t := by
  simp only [rectIncrement, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ by ring

/-- Inclusion–exclusion factorization of rectangle indicators on $\mathbb{R}_+^d$:
for $0 \leq s \leq t$ and $u \geq 0$,
$\sum_{J \subseteq \mathrm{Fin}\, d} (-1)^{|J|} \mathbf{1}_{[0, c(s,t,J)]}(u) =
\mathbf{1}_{(s, t]}(u)$. -/
theorem sum_rectCorner_indicator_Icc {s t u : Fin d → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) :
    ∑ J : Finset (Fin d),
      (-1 : ℝ) ^ J.card *
        (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u =
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hterm (J : Finset (Fin d)) :
      (-1 : ℝ) ^ J.card *
          (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u =
        ∏ i : Fin d, if i ∈ J then -(Set.Icc 0 (s i)).indicator (fun _ ↦ (1 : ℝ)) (u i)
          else (Set.Icc 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
    have hind : (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u =
        ∏ i : Fin d, (Set.Icc 0 (rectCorner s t J i)).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
      by_cases hmem : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)
      · rw [Set.indicator_of_mem hmem]
        symm; refine Finset.prod_eq_one fun i _ ↦ ?_
        have hmem_i : u i ∈ Set.Icc (0 : ℝ) (rectCorner s t J i) := ⟨hmem.1 i, hmem.2 i⟩
        rw [Set.indicator_of_mem hmem_i]
      · rw [Set.indicator_of_notMem hmem]
        simp only [Set.mem_Icc, Pi.le_def, not_and_or, not_forall] at hmem
        rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hnot : u i ∉ Set.Icc (0 : ℝ) (rectCorner s t J i) := fun h ↦ hi h.1
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot _)).symm
        · have hnot : u i ∉ Set.Icc (0 : ℝ) (rectCorner s t J i) := fun h ↦ hi h.2
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot _)).symm
    rw [hind]
    have hcard : (-1 : ℝ) ^ J.card = ∏ i : Fin d, if i ∈ J then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ J <;> simp [hi]
  simp_rw [hterm]
  have hprod_add :
      ∏ i : Fin d,
        (-(Set.Icc 0 (s i)).indicator (fun _ ↦ (1 : ℝ)) (u i) +
          (Set.Icc 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i)) =
      ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset,
        ∏ i : Fin d, if i ∈ J then -(Set.Icc 0 (s i)).indicator (fun _ ↦ (1 : ℝ)) (u i)
          else (Set.Icc 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.prod_ite]
    congr 1
    · congr 1; ext i; simp
    · congr 1; ext i; simp
  rw [Finset.powerset_univ] at hprod_add
  rw [← hprod_add]
  have hcoord (i : Fin d) :
      (-(Set.Icc 0 (s i)).indicator (fun _ ↦ (1 : ℝ)) (u i) +
        (Set.Icc 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i)) =
        (Set.Ioc (s i) (t i)).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
    have hui : 0 ≤ u i := hu i
    have hsi : 0 ≤ s i := hs i
    have hsti : s i ≤ t i := hst i
    by_cases h1 : u i ≤ s i
    · have h2 : u i ≤ t i := h1.trans hsti
      simp [hui, h1, h2]
    · push Not at h1
      by_cases h2 : u i ≤ t i
      · simp [hui, h1, h2, not_le.mpr h1]
      · simp [hui, h2, not_le.mpr h1]
  simp_rw [hcoord]
  by_cases hmem : u ∈ openClosedRect s t
  · rw [Set.indicator_of_mem hmem]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Set.indicator_of_mem ((mem_openClosedRect_iff.mp hmem) i)]
  · rw [Set.indicator_of_notMem hmem]
    rw [mem_openClosedRect_iff, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- For any integrable function $\varphi$ on $[0, T]$, the cumulative integral
$X(x) = \int_{[0, x]} \varphi(u)\, du$ has rectangular increment
$\Delta_s X(t) = \int_{(s, t]} \varphi(u)\, du$ for all $0 \leq s \leq t \leq T$. -/
theorem rectIncrement_integral_Icc {T s t : Fin d → ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hφ : IntegrableOn φ (paramBox T) volume) :
    rectIncrement (fun x ↦ ∫ u in Set.Icc (0 : Fin d → ℝ) x, φ u) s t =
      ∫ u in openClosedRect s t, φ u := by
  have hint_corner (J : Finset (Fin d)) :
      ∫ u in Set.Icc (0 : Fin d → ℝ) (rectCorner s t J), φ u =
        ∫ u in paramBox T,
          (Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) u * φ u := by
    have hsub : Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) ⊆ paramBox T := fun u hu ↦
      ⟨hu.1, hu.2.trans ((rectCorner_mem_Icc hst J).2.trans htT)⟩
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator (measurableSet_paramBox T)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases huT : u ∈ paramBox T
    · rw [Set.indicator_of_mem huT]
      by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) <;> simp [hu]
    · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem (fun h ↦ huT (hsub h))]
  rw [rectIncrement_def]
  simp_rw [hint_corner, ← integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum]
  · have hsub_ioc : openClosedRect s t ⊆ paramBox T := fun u hu ↦
      ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
        fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
    have hrhs : ∫ u in openClosedRect s t, φ u =
        ∫ u in paramBox T, (openClosedRect s t).indicator φ u := by
      rw [← MeasureTheory.integral_indicator (measurableSet_openClosedRect s t),
        ← MeasureTheory.integral_indicator (measurableSet_paramBox T)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases huT : u ∈ paramBox T
      · rw [Set.indicator_of_mem huT]
      · rw [Set.indicator_of_notMem huT, Set.indicator_of_notMem (fun h ↦ huT (hsub_ioc h))]
    rw [hrhs]
    refine setIntegral_congr_fun (measurableSet_paramBox T) fun u hu ↦ ?_
    have hsum := sum_rectCorner_indicator_Icc hs hst hu.1
    have hmul := congrArg (· * φ u) hsum
    by_cases hmem : u ∈ openClosedRect s t <;>
      simpa [Finset.sum_mul, mul_assoc, hmem] using hmul
  · intro J _
    have hsub : Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) ⊆ paramBox T := fun u hu ↦
      ⟨hu.1, hu.2.trans ((rectCorner_mem_Icc hst J).2.trans htT)⟩
    have hint1 : IntegrableOn
        ((Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) * φ)
        (paramBox T) volume := by
      have heq : Set.EqOn
          ((Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator (fun _ ↦ (1 : ℝ)) * φ)
          ((Set.Icc (0 : Fin d → ℝ) (rectCorner s t J)).indicator φ) (paramBox T) := by
        intro u _
        by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t J) <;> simp [hu]
      exact IntegrableOn.congr_fun
        ((hφ.mono_set hsub).integrable_indicator measurableSet_Icc).integrableOn
        heq.symm (measurableSet_paramBox T)
    exact hint1.const_mul _

/-- Predicate asserting that $X : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ vanishes along
the coordinate axes (whenever at least one coordinate is zero). -/
def VanishesOnAxes (X : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x : Fin d → ℝ, (∃ i : Fin d, x i = 0) → X x = 0

/-- Definitional characterization of `VanishesOnAxes`. -/
@[simp, grind =]
theorem vanishesOnAxes_iff {X : (Fin d → ℝ) → ℝ} :
    VanishesOnAxes X ↔ ∀ x : Fin d → ℝ, (∃ i : Fin d, x i = 0) → X x = 0 := Iff.rfl

/-- If `X` vanishes along the axes, then $\Delta_0 X(t) = X(t)$. -/
theorem rectIncrement_zero_left_of_vanishesOnAxes {X : (Fin d → ℝ) → ℝ}
    (hX : VanishesOnAxes X) (t : Fin d → ℝ) :
    rectIncrement X 0 t = X t := by
  rw [rectIncrement_def, Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    have hzero : X (rectCorner 0 t J) = 0 := hX _ ⟨i, by simp [hi]⟩
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ ∅) h

/-- If $s_i = t_i$ for some coordinate $i$, then $\Delta_s X(t) = 0$. -/
theorem rectIncrement_eq_zero_of_coord_eq (X : (Fin d → ℝ) → ℝ) {s t : Fin d → ℝ}
    {i : Fin d} (hst : s i = t i) :
    rectIncrement X s t = 0 := by
  rw [rectIncrement_def]
  refine Finset.sum_involution (fun J _ ↦ symmDiff J {i}) (fun J _ ↦ ?_)
    (fun J _ h ↦ ?_) (fun J _ ↦ Finset.mem_univ _) (fun J _ ↦ ?_)
  · have hcorner : rectCorner s t (symmDiff J {i}) = rectCorner s t J := by
      ext j
      by_cases hj : j = i
      · subst hj; by_cases hmem : j ∈ J <;> simp [hmem, hst]
      · simp [rectCorner, Finset.mem_symmDiff, hj]
    rw [hcorner]
    by_cases hmem : i ∈ J
    · have heq : symmDiff J {i} = J.erase i := by
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hmem]
        · simp [hji]
      have hcard : (symmDiff J {i}).card + 1 = J.card := by
        rw [heq]; exact Finset.card_erase_add_one hmem
      rw [← hcard, pow_succ]; ring
    · have heq : symmDiff J {i} = insert i J := by
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hmem]
        · simp [hji]
      have hcard : (symmDiff J {i}).card = J.card + 1 := by
        rw [heq]; exact Finset.card_insert_of_notMem hmem
      rw [hcard, pow_succ]; ring
  · exact fun h_eq ↦ Finset.singleton_ne_empty i (symmDiff_eq_left.mp h_eq)
  · exact symmDiff_symmDiff_cancel_right {i} J

end BoxAndIncrements

/-! ### 2. Brownian Sheet and Wiener Integral over $L^2([0, T])$ -/

section BrownianSheet

variable {d : ℕ}

/-- The indicator $\mathbf{1}_{[0, t]}$ viewed in $L^2([0, T])$. -/
def boxIndicatorLp (T t : Fin d → ℝ) : Lp ℝ 2 (boxMeasure T) :=
  indicatorConstLp 2 (s := Set.Icc (0 : Fin d → ℝ) t) measurableSet_Icc
    (measure_ne_top (boxMeasure T) _) (1 : ℝ)

/-- Almost-everywhere evaluation of `boxIndicatorLp`. -/
theorem coeFn_boxIndicatorLp (T t : Fin d → ℝ) :
    ⇑(boxIndicatorLp T t) =ᵐ[boxMeasure T]
      (Set.Icc (0 : Fin d → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- The rectangular indicator $\mathbf{1}_{(s, t]}$ viewed in $L^2([0, T])$. -/
def rectIndicatorLp (T s t : Fin d → ℝ) : Lp ℝ 2 (boxMeasure T) :=
  indicatorConstLp 2 (s := openClosedRect s t) (measurableSet_openClosedRect s t)
    (measure_ne_top (boxMeasure T) _) (1 : ℝ)

/-- Almost-everywhere evaluation of `rectIndicatorLp`. -/
theorem coeFn_rectIndicatorLp (T s t : Fin d → ℝ) :
    ⇑(rectIndicatorLp T s t) =ᵐ[boxMeasure T]
      (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- Pointwise multiplication $f \cdot \mathbf{1}_{[0, t]}$ in $L^2([0, T])$. -/
def mulBoxIndicatorLp (T : Fin d → ℝ) (f : Lp ℝ 2 (boxMeasure T)) (t : Fin d → ℝ) :
    Lp ℝ 2 (boxMeasure T) :=
  MemLp.toLp ((Set.Icc (0 : Fin d → ℝ) t).indicator ⇑f)
    (MemLp.indicator (measurableSet_Icc (α := Fin d → ℝ)).nullMeasurableSet (Lp.memLp f))

/-- Almost-everywhere evaluation of `mulBoxIndicatorLp`. -/
theorem coeFn_mulBoxIndicatorLp (T : Fin d → ℝ) (f : Lp ℝ 2 (boxMeasure T)) (t : Fin d → ℝ) :
    ⇑(mulBoxIndicatorLp T f t) =ᵐ[boxMeasure T] (Set.Icc (0 : Fin d → ℝ) t).indicator ⇑f :=
  MemLp.coeFn_toLp _

/-- Covariance inner product of two box indicators in $L^2([0, T])$:
$\langle \mathbf{1}_{[0, s]}, \mathbf{1}_{[0, t]} \rangle_{L^2([0, T])} =
\prod_{i=1}^d (s_i \wedge t_i)$ for $0 \leq s \leq T$ and $0 \leq t$. -/
theorem inner_boxIndicatorLp {T s t : Fin d → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsT : s ≤ T) :
    inner ℝ (boxIndicatorLp T s) (boxIndicatorLp T t) = ∏ i : Fin d, min (s i) (t i) := by
  rw [L2.inner_def]
  have hcongr :
      (fun u ↦ inner ℝ ((boxIndicatorLp T s) u) ((boxIndicatorLp T t) u)) =ᵐ[boxMeasure T]
        (Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i))).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [coeFn_boxIndicatorLp T s, coeFn_boxIndicatorLp T t] with u hus hut
    rw [hus, hut, RCLike.inner_apply, conj_trivial]
    by_cases hus_mem : u ∈ Set.Icc (0 : Fin d → ℝ) s <;>
      by_cases hut_mem : u ∈ Set.Icc (0 : Fin d → ℝ) t
    · have hmin : u ∈ Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) :=
        ⟨hus_mem.1, fun i ↦ le_min (hus_mem.2 i) (hut_mem.2 i)⟩
      simp [hus_mem, hut_mem, hmin]
    · have hmin : u ∉ Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) := fun h ↦
        hut_mem ⟨h.1, fun i ↦ (h.2 i).trans (min_le_right _ _)⟩
      simp [hus_mem, hut_mem, hmin]
    · have hmin : u ∉ Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) := fun h ↦
        hus_mem ⟨h.1, fun i ↦ (h.2 i).trans (min_le_left _ _)⟩
      simp [hus_mem, hut_mem, hmin]
    · have hmin : u ∉ Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) := fun h ↦
        hus_mem ⟨h.1, fun i ↦ (h.2 i).trans (min_le_left _ _)⟩
      simp [hus_mem, hut_mem, hmin]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real]
  have hsub : Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) ⊆ paramBox T := fun u hu ↦
    ⟨hu.1, fun i ↦ (hu.2 i).trans ((min_le_left _ _).trans (hsT i))⟩
  rw [boxMeasure_def, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub]
  have hpi : Set.Icc (0 : Fin d → ℝ) (fun i ↦ min (s i) (t i)) =
      Set.univ.pi fun i : Fin d ↦ Set.Icc 0 (min (s i) (t i)) := by
    ext x; simp [Pi.le_def]
  rw [hpi]
  change ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnonneg : 0 ≤ min (s i) (t i) := le_min (hs i) (ht i)
  rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hnonneg]

/-- A continuous process $\tilde{W} : \Omega' \to C([0, T], \mathbb{R})$ is a **Brownian sheet**
associated with an isonormal Gaussian process $W$ over $L^2([0, T])$ if
$\tilde{W}(t) =^{\text{a.s.}} W(\mathbf{1}_{[0, t]})$ for every $t \in [0, T]$. -/
def IsBrownianSheet {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)) (P' : Measure Ω')
    (Wtilde : Ω' → C(paramBox T, ℝ)) : Prop :=
  IsIsonormalProcess W P' ∧
    ∀ t : paramBox T, (fun ω ↦ Wtilde ω t) =ᵐ[P'] W (boxIndicatorLp T t.1)

/-- A continuous process $X : \Omega' \to C([0, T], \mathbb{R})$ is the **Wiener integral process**
$X(t) = \int_{[0, t]} f(u)\, W(du)$ of $f \in L^2([0, T])$ if $X(t) =^{\text{a.s.}}
W(f \cdot \mathbf{1}_{[0, t]})$ for every $t \in [0, T]$. -/
def IsWienerIntegralProcess {Ω' : Type*} [MeasurableSpace Ω'] {T : Fin d → ℝ}
    (W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)) (P' : Measure Ω')
    (f : Lp ℝ 2 (boxMeasure T)) (X : Ω' → C(paramBox T, ℝ)) : Prop :=
  IsIsonormalProcess W P' ∧
    ∀ t : paramBox T, (fun ω ↦ X ω t) =ᵐ[P'] W (mulBoxIndicatorLp T f t.1)

/-- For any finite linear combination of Wiener integrals at $t_1, \dots, t_k \in [0, T]$,
$\sum_{j=1}^k a_j X(t_j)$ agrees $P'$-a.s. with
$W(\sum_{j=1}^k a_j (f \cdot \mathbf{1}_{[0, t_j]}))$. -/
theorem IsWienerIntegralProcess.ae_eq_linear_comb {Ω' : Type*} [MeasurableSpace Ω']
    {T : Fin d → ℝ} {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {P' : Measure Ω'}
    {f : Lp ℝ 2 (boxMeasure T)} {X : Ω' → C(paramBox T, ℝ)}
    (hX : IsWienerIntegralProcess W P' f X) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (t : ι → paramBox T) :
    (fun ω ↦ ∑ j ∈ s, a j * X ω (t j)) =ᵐ[P']
      W (∑ j ∈ s, a j • mulBoxIndicatorLp T f (t j).1) := by
  have hall : ∀ᵐ ω ∂P', ∀ j ∈ s, X ω (t j) = W (mulBoxIndicatorLp T f (t j).1) ω :=
    (Filter.eventually_all_finset s).mpr fun j _ ↦ hX.2 (t j)
  filter_upwards [hall] with ω hω
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hω j hj]

end BrownianSheet

/-! ### 3. Donsker Kernels and Multiparameter Random Walks -/

section DonskerDefs

variable {d : ℕ}

/-- The half-open unit cube $[k, k + 1) = \prod_{i=1}^d [k_i, k_i + 1) \subset \mathbb{R}^d$. -/
def unitCube (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1)

/-- Definitional expansion of `unitCube`. -/
theorem unitCube_def (k : Fin d → ℕ) :
    unitCube k = Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := rfl

/-- Measurability of `unitCube k`. -/
theorem measurableSet_unitCube (k : Fin d → ℕ) : MeasurableSet (unitCube k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Finite grid of multi-indices covering $[0, n T]$. -/
def boxIndexSet (n : ℕ) (T : Fin d → ℝ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (⌊(n : ℝ) * T i⌋₊ + 1)

/-- For $u \leq n \cdot T$, the floor multi-index $k_i = \lfloor u_i \rfloor_+$
belongs to `boxIndexSet n T`. -/
theorem floor_mem_boxIndexSet {n : ℕ} {T u : Fin d → ℝ} (huT : u ≤ (n : ℝ) • T) :
    (fun i ↦ ⌊u i⌋₊) ∈ boxIndexSet n T := by
  rw [boxIndexSet, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.floor_mono (huT i)

/-- The Donsker kernel $\theta_n(t, \omega) = n^{d/2} \sum_k Z_k(\omega) \mathbf{1}_{[k, k+1)}(n t)$
(Definition 2.2 of `arXiv:2504.00733`, indexed from $0$). -/
def donskerKernel {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ ((d : ℝ) / 2) *
    ∑ k ∈ boxIndexSet n T, Z k ω * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • t)

/-- Definitional expansion of `donskerKernel`. -/
theorem donskerKernel_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    donskerKernel T Z n t ω = (n : ℝ) ^ ((d : ℝ) / 2) *
      ∑ k ∈ boxIndexSet n T, Z k ω * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • t) := rfl

/-- The continuous multiparameter Donsker random walk
$\zeta_n(t, \omega) = \int_{[0, t]} \theta_n(u, \omega)\, du$
(Equation (3) of `arXiv:2504.00733`). -/
def donskerWalk {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Set.Icc (0 : Fin d → ℝ) t, donskerKernel T Z n u ω

end DonskerDefs

/-! ### 4. Multiparameter Poisson Processes and Kac–Stroock Kernels -/

section KacStroockDefs

variable {d : ℕ}

/-- The coordinate-supremum filtration
$\mathscr{F}_t^T = \bigvee_{i=1}^d \mathscr{F}_{(T_1, \dots, t_i, \dots, T_d)}$
from Section 2 of `arXiv:2504.00733`. -/
@[instance_reducible]
def coordSupFiltration {Ω : Type*} (ℱ : (Fin d → ℝ) → MeasurableSpace Ω)
    (T t : Fin d → ℝ) : MeasurableSpace Ω :=
  ⨆ i : Fin d, ℱ (Function.update T i (t i))

/-- A $d$-parameter process $N_\mu : (\mathrm{Fin}\, d \to \mathbb{R}) \to \Omega \to \mathbb{N}$
is a **multiparameter Poisson process** with intensity $\mu > 0$ on $[0, T]$ with respect to
the filtration $\mathscr{F}$ (Definition 2.3 of `arXiv:2504.00733`) if it is adapted, jointly
measurable, null on the axes, and for $0 \leq s \leq t \leq T$ the rectangular increment
$\Delta_s N_\mu(t) = (M : \mathbb{Z})$ is independent of $\mathscr{F}_s^T$ under $P$
with law $\mathrm{Poisson}(\mu \prod_{i=1}^d (t_i - s_i))$. -/
structure IsMultiparameterPoissonProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : (Fin d → ℝ) → MeasurableSpace Ω) (T : Fin d → ℝ) (μ : ℝ≥0)
    (N : (Fin d → ℝ) → Ω → ℕ) (P : Measure Ω) : Prop where
  filtration_le : ∀ t ∈ paramBox T, ℱ t ≤ mΩ
  filtration_mono : ∀ ⦃s t : Fin d → ℝ⦄, s ∈ paramBox T → t ∈ paramBox T → s ≤ t → ℱ s ≤ ℱ t
  adapted : ∀ t ∈ paramBox T, Measurable[ℱ t] (N t)
  jointly_measurable : Measurable (Function.uncurry N)
  vanishes_axes : ∀ t ∈ paramBox T, (∃ i : Fin d, t i = 0) → ∀ ω : Ω, N t ω = 0
  rectIncrement_spec : ∀ ⦃s t : Fin d → ℝ⦄, s ∈ paramBox T → t ∈ paramBox T → ∀ hst : s ≤ t,
    ∃ M : Ω → ℕ,
      (∀ ω : Ω, rectIncrement (fun x ↦ (N x ω : ℝ)) s t = (M ω : ℝ)) ∧
      Measurable M ∧
      Indep (coordSupFiltration ℱ T s) (MeasurableSpace.comap M inferInstance) P ∧
      HasLaw M (poissonMeasure (μ * ⟨∏ i : Fin d, (t i - s i),
        Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hst i)⟩)) P

/-- The Kac–Stroock kernel
$\theta_n(t, \omega) = n^{d/2} \left(\prod_{i=1}^d t_i\right)^{(d-1)/2} (-1)^{N_n(t, \omega)}$
(Definition 2.4 of `arXiv:2504.00733`). -/
def kacStroockKernel {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ ((d : ℝ) / 2) * (∏ i : Fin d, t i) ^ (((d : ℝ) - 1) / 2) * (-1 : ℝ) ^ (N n t ω)

/-- Definitional expansion of `kacStroockKernel`. -/
theorem kacStroockKernel_def {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    kacStroockKernel N n t ω =
      (n : ℝ) ^ ((d : ℝ) / 2) * (∏ i : Fin d, t i) ^ (((d : ℝ) - 1) / 2) * (-1 : ℝ) ^ (N n t ω) :=
  rfl

/-- The continuous Kac–Stroock process
$\zeta_n(t, \omega) = \int_{[0, t]} \theta_n(u, \omega)\, du$. -/
def kacStroockWalk {Ω : Type*} (N : ℕ → (Fin d → ℝ) → Ω → ℕ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Set.Icc (0 : Fin d → ℝ) t, kacStroockKernel N n u ω

end KacStroockDefs

end Papers.arxiv_2504_00733
