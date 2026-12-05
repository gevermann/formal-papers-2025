module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.Closeds
public import Papers.arxiv_2502_04610.LogUniqueErgodicity

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Logarithmic Mean Equicontinuity, Weyl Mean Equicontinuity, and Minimal Dichotomies

This module formalizes Section 1 (main theorem) and Section 3 of Dominik Kwietniak, Jian Li, and
Habibeh Pourmand, *A note on logarithmic mean equicontinuity*
(`Log-mean-equi20250825.tex`, `arXiv:2502.04610v2`), under standard
Lean axioms:

1. **Weyl orbit pseudometrics and topological equicontinuity / sensitivity predicates**:
   `orbitWeylMeanDist` and `orbitWeylLogMeanDist`, pseudometric axioms and domination bounds on
   bounded spaces (`orbitWeylLogMeanDist_le_orbitWeylMeanDist` via uniform shifted summation by
   parts), together with `IsTopEquicontinuous`, `IsMeanEquicontinuous`, `IsLogMeanEquicontinuous`,
   `IsWeylMeanEquicontinuous`, `IsWeylLogMeanEquicontinuous`, `IsMeanSensitive`, and
   `IsLogMeanSensitive`, mutual exclusivity, and product-system preservation.
2. **Hyperspace continuity of logarithmic empirical limit sets**: `logEmpiricalLimitCompacts`
   ($x \mapsto V_T^{\log}(x) \in 2^{M(X)}$) and its continuity under `IsLogMeanEquicontinuous`
   (`continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous`).
3. **Unique ergodicity of forward orbit closures**: `orbitClosure` and the restricted subsystem
   map `orbitClosureMap` ($(\overline{\mathrm{Orb}(x, T)}, T)$), constancy of $V_T^{\log}$ along
   $\overline{\mathrm{Orb}(x, T)}$, injective pushforward of subsystem logarithmic empirical limit
   sets, and unique ergodicity under `IsLogMeanEquicontinuous`
   (`isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous`).
4. **Equivalence of mean, logarithmic mean, Weyl mean, and Weyl logarithmic mean equicontinuity**:
   on any compact metric space with continuous `T : X → X` (requiring no ambient measurable-space
   or nonemptiness binders), logarithmic mean equicontinuity implies convergence and equality of
   all four Cesàro/harmonic/Weyl orbit-distance averages, yielding
   `IsLogMeanEquicontinuous.isMeanEquicontinuous`,
   `isLogMeanEquicontinuous_iff_isMeanEquicontinuous`,
   `isWeylMeanEquicontinuous_iff_isMeanEquicontinuous`,
   `isLogMeanEquicontinuous_iff_isWeylLogMeanEquicontinuous`, and `meanEquicontinuous_tfae`.
5. **Minimal dichotomies and sensitivity equivalence**: Auslander–Yorke / Li–Tu–Ye dichotomies and
   equivalence of mean and logarithmic mean sensitivity for minimal systems (both for dense forward
   orbits and for `Dynamics.IsMinimalSubset T Set.univ`), plus `[Nontrivial]` witnesses on
   `AddCircle (1 : ℝ)` and `ℕ → Bool`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

* `orbitWeylMeanDist`, `orbitWeylLogMeanDist`, `orbitBesicovitchDist_le_orbitWeylMeanDist`,
  `orbitLogMeanDist_le_orbitWeylLogMeanDist`, `orbitWeylLogMeanDist_le_orbitWeylMeanDist`.
* `IsTopEquicontinuous`, `IsMeanEquicontinuous`, `IsLogMeanEquicontinuous`,
  `IsWeylMeanEquicontinuous`, `IsWeylLogMeanEquicontinuous`, `IsMeanSensitive`,
  `IsLogMeanSensitive`, `IsLogMeanEquicontinuous.prodMap`, `IsMeanEquicontinuous.prodMap`.
* `logEmpiricalLimitCompacts`,
  `continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous`, `orbitClosure`,
  `orbitClosureMap`, `isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous`.
* `IsLogMeanEquicontinuous.isMeanEquicontinuous`,
  `isLogMeanEquicontinuous_iff_isMeanEquicontinuous`,
  `isWeylMeanEquicontinuous_iff_isMeanEquicontinuous`,
  `isLogMeanEquicontinuous_iff_isWeylLogMeanEquicontinuous`, `meanEquicontinuous_tfae`.
* `isMeanEquicontinuous_or_isMeanSensitive_of_forall_dense_orbit`,
  `IsMinimalSubset.isMeanEquicontinuous_or_isMeanSensitive`,
  `isLogMeanEquicontinuous_or_isLogMeanSensitive_of_forall_dense_orbit`,
  `IsMinimalSubset.isLogMeanEquicontinuous_or_isLogMeanSensitive`,
  `isLogMeanSensitive_iff_isMeanSensitive_of_forall_dense_orbit`,
  `IsMinimalSubset.isLogMeanSensitive_iff_isMeanSensitive`.
* `isMeanEquicontinuous_addCircle_irrational_add_left`, `isLogMeanSensitive_shift_cantor`,
  `exists_nontrivial_minimal_isLogMeanEquicontinuous`, `exists_nontrivial_isLogMeanSensitive`.

## Source correspondence

Corresponds to `Log-mean-equi20250825.tex` (`arXiv:2502.04610v2`),
Section 1 (`lines 89–141`) and Section 3 (`lines 519–713`):
* Lines `89–135`, `524–540`, `619–625`, `636–645`, `673–694`: Weyl orbit pseudometrics and
  equicontinuity/sensitivity predicates; `\label{rem:log-mean-eq}` (`lines 537–539`):
  `IsMeanEquicontinuous.isLogMeanEquicontinuous`; `\label{rem:W-meq}` (`lines 642–644`):
  `orbitWeylLogMeanDist_le_orbitWeylMeanDist`,
  `IsWeylMeanEquicontinuous.isWeylLogMeanEquicontinuous`.
* `\label{lem:log-mean-equi-vlog}` (`lines 544–578`): `logEmpiricalLimitCompacts`,
  `continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous`.
* `\label{lem:log-mean-eq-orbit-unqiuley-ergodic}` (`lines 580–595`): `orbitClosure`,
  `orbitClosureMap`, `isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous`.
* `\label{thm:log-meqn-eq-main-result}` (`lines 598–615`), `\label{thm:main-result}`
  (`lines 133–135`), `\label{thm:equiv-W-meq}` (`lines 631–634`), & Proposition 3.10
  (`lines 651–671`): `IsLogMeanEquicontinuous.isMeanEquicontinuous`,
  `isLogMeanEquicontinuous_iff_isMeanEquicontinuous`,
  `isWeylMeanEquicontinuous_iff_isMeanEquicontinuous`,
  `isLogMeanEquicontinuous_iff_isWeylLogMeanEquicontinuous`, `meanEquicontinuous_tfae`.
* `\label{thm:dich-mean-eq}` (`lines 683–686`), `\label{prop:dich-log-mean-eq}` (`lines 697–700`),
  & `\label{cor:mean-sens}` (`lines 704–708`): minimal dichotomies and sensitivity equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Weyl Orbit Pseudometrics -/

section WeylOrbitPseudometrics

variable {X : Type*} [PseudoMetricSpace X]

/-- The Weyl (Banach) mean orbit pseudometric
$\limsup_{n - m \to \infty} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k x, T^k y)$ between `x` and `y`
under `T : X → X`. -/
noncomputable def orbitWeylMeanDist (T : X → X) (x y : X) : ℝ :=
  Filter.limsup
    (fun p : ℕ × ℕ ↦ ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y))
    weylFilter

/-- Definitional unfolding of `orbitWeylMeanDist`. -/
lemma orbitWeylMeanDist_def (T : X → X) (x y : X) :
    orbitWeylMeanDist T x y = Filter.limsup
      (fun p : ℕ × ℕ ↦ ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y))
      weylFilter := rfl

/-- The Weyl logarithmic mean orbit pseudometric
$\limsup_{n - m \to \infty} H_{n - m}^{-1} \sum_{k=m}^{n-1} (k - m + 1)^{-1} d(T^k x, T^k y)$
between `x` and `y` under `T : X → X`. -/
noncomputable def orbitWeylLogMeanDist (T : X → X) (x y : X) : ℝ :=
  Filter.limsup
    (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y))
    weylFilter

/-- Definitional unfolding of `orbitWeylLogMeanDist`. -/
lemma orbitWeylLogMeanDist_def (T : X → X) (x y : X) :
    orbitWeylLogMeanDist T x y = Filter.limsup
      (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y))
      weylFilter := rfl

private lemma weylLogMeanTerm_eq_harmonicAverage (T : X → X) (x y : X) (m n : ℕ) :
    (harmonic (n - m) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico m n, ((k - m + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y) =
      harmonicAverage (fun k ↦ dist (T^[m + k] x) (T^[m + k] y)) (n - m) := by
  rw [harmonicAverage_def]; congr 1; rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]

private lemma weylMeanTerm_nonneg (T : X → X) (x y : X) (p : ℕ × ℕ) :
    0 ≤ ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

private lemma weylLogMeanTerm_nonneg (T : X → X) (x y : X) (p : ℕ × ℕ) :
    0 ≤ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y) :=
  mul_nonneg (inv_nonneg.mpr (harmonic_cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) dist_nonneg)

private lemma isCoboundedUnder_weylMeanTerm (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≤ ·) weylFilter
      (fun p : ℕ × ℕ ↦
        ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y)) :=
  isCoboundedUnder_le_of_eventually_le weylFilter
    (Eventually.of_forall (weylMeanTerm_nonneg T x y))

private lemma isCoboundedUnder_weylLogMeanTerm (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≤ ·) weylFilter
      (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y)) :=
  isCoboundedUnder_le_of_eventually_le weylFilter
    (Eventually.of_forall (weylLogMeanTerm_nonneg T x y))

/-- Nonnegativity of `orbitWeylMeanDist`. -/
theorem orbitWeylMeanDist_nonneg (T : X → X) (x y : X) : 0 ≤ orbitWeylMeanDist T x y := by
  rw [orbitWeylMeanDist_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨p, hp⟩ := (Set.mem_ofPred_eq.mp ha).exists
  exact (weylMeanTerm_nonneg T x y p).trans hp

@[simp, grind =]
theorem orbitWeylMeanDist_self (T : X → X) (x : X) : orbitWeylMeanDist T x x = 0 := by
  simp [orbitWeylMeanDist_def]

/-- Symmetry of `orbitWeylMeanDist`. -/
theorem orbitWeylMeanDist_comm (T : X → X) (x y : X) :
    orbitWeylMeanDist T x y = orbitWeylMeanDist T y x := by
  simp only [orbitWeylMeanDist_def, dist_comm]

/-- If the Weyl Cesàro orbit-distance averages converge along `weylFilter` to `c`, then
`orbitWeylMeanDist T x y = c`. -/
theorem orbitWeylMeanDist_eq_of_tendsto {T : X → X} {x y : X} {c : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ ↦
      ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y))
      weylFilter (𝓝 c)) :
    orbitWeylMeanDist T x y = c :=
  h.limsup_eq

/-- Nonnegativity of `orbitWeylLogMeanDist`. -/
theorem orbitWeylLogMeanDist_nonneg (T : X → X) (x y : X) : 0 ≤ orbitWeylLogMeanDist T x y := by
  rw [orbitWeylLogMeanDist_def, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨p, hp⟩ := (Set.mem_ofPred_eq.mp ha).exists
  exact (weylLogMeanTerm_nonneg T x y p).trans hp

@[simp, grind =]
theorem orbitWeylLogMeanDist_self (T : X → X) (x : X) : orbitWeylLogMeanDist T x x = 0 := by
  simp [orbitWeylLogMeanDist_def]

/-- Symmetry of `orbitWeylLogMeanDist`. -/
theorem orbitWeylLogMeanDist_comm (T : X → X) (x y : X) :
    orbitWeylLogMeanDist T x y = orbitWeylLogMeanDist T y x := by
  simp only [orbitWeylLogMeanDist_def, dist_comm]

/-- If the Weyl harmonic orbit-distance averages converge along `weylFilter` to `c`, then
`orbitWeylLogMeanDist T x y = c`. -/
theorem orbitWeylLogMeanDist_eq_of_tendsto {T : X → X} {x y : X} {c : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y))
      weylFilter (𝓝 c)) :
    orbitWeylLogMeanDist T x y = c :=
  h.limsup_eq

end WeylOrbitPseudometrics

section BoundedWeylOrbitPseudometrics

variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]

private lemma dist_le_diam_univ_of_bounded (x y : X) :
    dist x y ≤ Metric.diam (Set.univ : Set X) :=
  Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X))
    (Set.mem_univ x) (Set.mem_univ y)

private lemma weylMeanTerm_le_diam (T : X → X) (x y : X) (p : ℕ × ℕ) :
    ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y) ≤
      Metric.diam (Set.univ : Set X) := by
  rcases le_or_gt p.2 p.1 with hle | hlt
  · rw [Nat.sub_eq_zero_of_le hle]; simp [Metric.diam_nonneg]
  · have hpos : (0 : ℝ) < ((p.2 - p.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    rw [inv_mul_le_iff₀ hpos]
    calc ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y)
        ≤ ∑ _k ∈ Finset.Ico p.1 p.2, Metric.diam (Set.univ : Set X) :=
          Finset.sum_le_sum fun k _ ↦ dist_le_diam_univ_of_bounded (T^[k] x) (T^[k] y)
      _ = ((p.2 - p.1 : ℕ) : ℝ) * Metric.diam (Set.univ : Set X) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma weylLogMeanTerm_le_diam (T : X → X) (x y : X) (p : ℕ × ℕ) :
    (harmonic (p.2 - p.1) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y) ≤
      Metric.diam (Set.univ : Set X) := by
  rw [weylLogMeanTerm_eq_harmonicAverage T x y p.1 p.2]
  exact (le_abs_self _).trans (abs_harmonicAverage_le
    (fun k ↦ by
      rw [abs_of_nonneg dist_nonneg]; exact dist_le_diam_univ_of_bounded (T^[p.1 + k] x) _)
    (p.2 - p.1))

private lemma isBoundedUnder_weylMeanTerm (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) weylFilter
      (fun p : ℕ × ℕ ↦
        ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y)) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), weylMeanTerm_le_diam T x y⟩

private lemma isBoundedUnder_weylLogMeanTerm (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) weylFilter
      (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y)) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), weylLogMeanTerm_le_diam T x y⟩

/-- On a bounded pseudometric space, `orbitWeylMeanDist T x y ≤ Metric.diam Set.univ`. -/
theorem orbitWeylMeanDist_le_diam (T : X → X) (x y : X) :
    orbitWeylMeanDist T x y ≤ Metric.diam (Set.univ : Set X) :=
  limsup_le_of_le (isCoboundedUnder_weylMeanTerm T x y)
    (Eventually.of_forall (weylMeanTerm_le_diam T x y))

/-- Triangle inequality for `orbitWeylMeanDist` on a bounded pseudometric space. -/
theorem orbitWeylMeanDist_triangle (T : X → X) (x y z : X) :
    orbitWeylMeanDist T x z ≤ orbitWeylMeanDist T x y + orbitWeylMeanDist T y z := by
  let u (a b : X) (p : ℕ × ℕ) : ℝ :=
    ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] a) (T^[k] b)
  have hle : ∀ p : ℕ × ℕ, u x z p ≤ u x y p + u y z p := fun p ↦ by
    dsimp only [u]; rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ dist_triangle (T^[k] x) (T^[k] y) (T^[k] z))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_weylMeanTerm T x z)
      (isBoundedUnder_le_add (isBoundedUnder_weylMeanTerm T x y)
        (isBoundedUnder_weylMeanTerm T y z))).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, weylMeanTerm_nonneg T x y⟩)
      (isBoundedUnder_weylMeanTerm T x y)
      (isCoboundedUnder_weylMeanTerm T y z) (isBoundedUnder_weylMeanTerm T y z))

/-- On a bounded pseudometric space, `orbitWeylLogMeanDist T x y ≤ Metric.diam Set.univ`. -/
theorem orbitWeylLogMeanDist_le_diam (T : X → X) (x y : X) :
    orbitWeylLogMeanDist T x y ≤ Metric.diam (Set.univ : Set X) :=
  limsup_le_of_le (isCoboundedUnder_weylLogMeanTerm T x y)
    (Eventually.of_forall (weylLogMeanTerm_le_diam T x y))

/-- Triangle inequality for `orbitWeylLogMeanDist` on a bounded pseudometric space. -/
theorem orbitWeylLogMeanDist_triangle (T : X → X) (x y z : X) :
    orbitWeylLogMeanDist T x z ≤ orbitWeylLogMeanDist T x y + orbitWeylLogMeanDist T y z := by
  let u (a b : X) (p : ℕ × ℕ) : ℝ := (harmonic (p.2 - p.1) : ℝ)⁻¹ *
    ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] a) (T^[k] b)
  have hle : ∀ p : ℕ × ℕ, u x z p ≤ u x y p + u y z p := fun p ↦ by
    dsimp only [u]; rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (harmonic_cast_nonneg _))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle (T^[k] x) (T^[k] y) (T^[k] z))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_weylLogMeanTerm T x z)
      (isBoundedUnder_le_add (isBoundedUnder_weylLogMeanTerm T x y)
        (isBoundedUnder_weylLogMeanTerm T y z))).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, weylLogMeanTerm_nonneg T x y⟩)
      (isBoundedUnder_weylLogMeanTerm T x y)
      (isCoboundedUnder_weylLogMeanTerm T y z) (isBoundedUnder_weylLogMeanTerm T y z))

private lemma limsup_comp_zero_left_le {g : ℕ × ℕ → ℝ} (h0 : ∀ p, 0 ≤ g p)
    (hbdd : IsBoundedUnder (· ≤ ·) weylFilter g) :
    limsup (fun n : ℕ ↦ g (0, n)) atTop ≤ limsup g weylFilter := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup g weylFilter) hε) hbdd
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦ h0 (0, n)))
    ((tendsto_zero_left_weylFilter.eventually hev).mono fun _ h ↦ h.le)

/-- On a bounded pseudometric space, the Cesàro orbit pseudometric `orbitBesicovitchDist T x y` is
at most the Weyl orbit pseudometric `orbitWeylMeanDist T x y`. -/
theorem orbitBesicovitchDist_le_orbitWeylMeanDist (T : X → X) (x y : X) :
    orbitBesicovitchDist T x y ≤ orbitWeylMeanDist T x y := by
  rw [orbitBesicovitchDist_def, besicovitchDist_def, orbitWeylMeanDist_def]
  refine (limsup_congr (Eventually.of_forall fun n ↦ ?_)).trans_le
    (limsup_comp_zero_left_le (weylMeanTerm_nonneg T x y) (isBoundedUnder_weylMeanTerm T x y))
  rw [Nat.sub_zero, Nat.Ico_zero_eq_range, div_eq_inv_mul]

/-- On a bounded pseudometric space, the logarithmic orbit pseudometric `orbitLogMeanDist T x y` is
at most the Weyl logarithmic orbit pseudometric `orbitWeylLogMeanDist T x y`. -/
theorem orbitLogMeanDist_le_orbitWeylLogMeanDist (T : X → X) (x y : X) :
    orbitLogMeanDist T x y ≤ orbitWeylLogMeanDist T x y := by
  rw [orbitLogMeanDist_eq_limsup, orbitWeylLogMeanDist_def]
  refine (limsup_congr (Eventually.of_forall fun n ↦ ?_)).trans_le
    (limsup_comp_zero_left_le (weylLogMeanTerm_nonneg T x y) (isBoundedUnder_weylLogMeanTerm T x y))
  rw [weylLogMeanTerm_eq_harmonicAverage T x y 0 n]
  simp only [zero_add, Nat.sub_zero]

/-- On a bounded pseudometric space, the Weyl logarithmic orbit pseudometric
`orbitWeylLogMeanDist T x y` does not exceed `orbitWeylMeanDist T x y`. -/
theorem orbitWeylLogMeanDist_le_orbitWeylMeanDist (T : X → X) (x y : X) :
    orbitWeylLogMeanDist T x y ≤ orbitWeylMeanDist T x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set W : ℝ := orbitWeylMeanDist T x y
  have hW_nn : 0 ≤ W := orbitWeylMeanDist_nonneg T x y
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hev_weyl : ∀ᶠ p : ℕ × ℕ in weylFilter,
      ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y) ≤ W + ε / 2 :=
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right W (half_pos hε))
      (isBoundedUnder_weylMeanTerm T x y)).mono fun _ hp ↦ hp.le
  obtain ⟨K₀, hK₀⟩ := eventually_weylFilter.mp hev_weyl
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  let B : ℝ := (harmonic K : ℝ) * D
  have hB_lim : Tendsto (fun L : ℕ ↦ (harmonic L : ℝ)⁻¹ * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_harmonic_atTop.mul_const B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hB_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine limsup_le_of_le (isCoboundedUnder_weylLogMeanTerm T x y)
    (eventually_weylFilter.mpr ⟨max N₀ K, fun m n hmn ↦ ?_⟩)
  dsimp only
  set L : ℕ := n - m
  have hLK : K ≤ L := (le_max_right N₀ K).trans hmn
  have hL1 : 1 ≤ L := hK1.trans hLK
  let u : ℕ → ℝ := fun i ↦ dist (T^[m + i] x) (T^[m + i] y)
  let C : ℕ → ℝ := fun k ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, u i
  have hC_weyl : ∀ k : ℕ, C k =
      (((m + k) - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.Ico m (m + k), dist (T^[j] x) (T^[j] y) := fun k ↦ by
    dsimp only [C, u]; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hC_le_D : ∀ k : ℕ, C k ≤ D :=
    fun k ↦ (hC_weyl k).trans_le (weylMeanTerm_le_diam T x y (m, m + k))
  have hC_tail : ∀ k : ℕ, K ≤ k → C k - (W + ε / 2) ≤ 0 := fun k hk ↦ by
    rw [hC_weyl k]
    have hk0 : K₀ ≤ (m + k) - m := by
      have : K₀ ≤ K := le_max_left K₀ 1
      omega
    exact sub_nonpos.mpr (hK₀ m (m + k) hk0)
  have hdecomp : harmonicAverage u L - (W + ε / 2) =
      (harmonic L : ℝ)⁻¹ * (C L - (W + ε / 2)) +
        (harmonic L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 L, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2)) := by
    have hw := congrArg (· * (W + ε / 2)) (harmonicAverage_weights_sum_eq_one hL1)
    rw [one_mul, add_mul] at hw
    calc harmonicAverage u L - (W + ε / 2)
        = harmonicAverage u L - ((harmonic L : ℝ)⁻¹ * (W + ε / 2) +
            ((harmonic L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 L, ((k + 1 : ℝ))⁻¹) * (W + ε / 2)) := by
          nth_rw 1 [← hw]
      _ = _ := by
          rw [harmonicAverage_eq_sum_by_parts u hL1]
          simp only [C, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hhead : ∑ k ∈ Finset.Ico 1 K, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2)) ≤ B := by
    calc ∑ k ∈ Finset.Ico 1 K, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2))
        ≤ ∑ k ∈ Finset.Ico 1 K, ((k + 1 : ℝ))⁻¹ * D :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [hC_le_D k])
            (by positivity)
      _ ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ * D :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ ↦ by positivity)
      _ = B := by rw [← Finset.sum_mul, ← harmonic_cast_eq_sum_range]
  have htail : ∑ k ∈ Finset.Ico K L, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2)) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hC_tail k (Finset.mem_Ico.mp hk).1)
  have hHL_nn : 0 ≤ (harmonic L : ℝ)⁻¹ := inv_nonneg.mpr (harmonic_cast_nonneg L)
  have hBL_lt : (harmonic L : ℝ)⁻¹ * B < ε / 2 := hN₀ L ((le_max_left N₀ K).trans hmn)
  rw [weylLogMeanTerm_eq_harmonicAverage T x y m n]
  have hsub : harmonicAverage u L - (W + ε / 2) ≤ (harmonic L : ℝ)⁻¹ * B := by
    rw [hdecomp, ← Finset.sum_Ico_consecutive _ hK1 hLK]
    have h1 : (harmonic L : ℝ)⁻¹ * (C L - (W + ε / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hHL_nn (hC_tail L hLK)
    have h2 : (harmonic L : ℝ)⁻¹ *
        (∑ k ∈ Finset.Ico 1 K, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2)) +
          ∑ k ∈ Finset.Ico K L, ((k + 1 : ℝ))⁻¹ * (C k - (W + ε / 2))) ≤
        (harmonic L : ℝ)⁻¹ * B :=
      (mul_le_mul_of_nonneg_left (add_le_add hhead htail) hHL_nn).trans_eq (by ring)
    linarith
  linarith

end BoundedWeylOrbitPseudometrics

/-! ### 2. Topological Equicontinuity and Sensitivity Predicates -/

section TopologicalPredicates

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-map `T : X → X` on a pseudometric space is *topologically equicontinuous* if for every
`ε > 0` there exists `δ > 0` such that `dist x y < δ` implies `dist (T^[n] x) (T^[n] y) < ε` for
all `n : ℕ`. -/
def IsTopEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (T^[n] x) (T^[n] y) < ε

/-- Definitional unfolding of `IsTopEquicontinuous`. -/
lemma isTopEquicontinuous_def (T : X → X) :
    IsTopEquicontinuous T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (T^[n] x) (T^[n] y) < ε) := rfl

@[simp, grind =]
lemma isTopEquicontinuous_iff {T : X → X} :
    IsTopEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, dist (T^[n] x) (T^[n] y) < ε := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *mean equicontinuous* if for every `ε > 0`
there exists `δ > 0` such that `dist x y < δ` implies `orbitBesicovitchDist T x y < ε`. -/
def IsMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε

/-- Definitional unfolding of `IsMeanEquicontinuous`. -/
lemma isMeanEquicontinuous_def (T : X → X) :
    IsMeanEquicontinuous T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε) := rfl

@[simp, grind =]
lemma isMeanEquicontinuous_iff {T : X → X} :
    IsMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *logarithmically mean equicontinuous* if for
every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies `orbitLogMeanDist T x y < ε`. -/
def IsLogMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitLogMeanDist T x y < ε

/-- Definitional unfolding of `IsLogMeanEquicontinuous`. -/
lemma isLogMeanEquicontinuous_def (T : X → X) :
    IsLogMeanEquicontinuous T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitLogMeanDist T x y < ε) := rfl

@[simp, grind =]
lemma isLogMeanEquicontinuous_iff {T : X → X} :
    IsLogMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitLogMeanDist T x y < ε := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *Weyl mean equicontinuous* (Banach mean
equicontinuous) if for every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies
`orbitWeylMeanDist T x y < ε`. -/
def IsWeylMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylMeanDist T x y < ε

/-- Definitional unfolding of `IsWeylMeanEquicontinuous`. -/
lemma isWeylMeanEquicontinuous_def (T : X → X) :
    IsWeylMeanEquicontinuous T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylMeanDist T x y < ε) := rfl

@[simp, grind =]
lemma isWeylMeanEquicontinuous_iff {T : X → X} :
    IsWeylMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylMeanDist T x y < ε := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *Weyl logarithmically mean equicontinuous* if
for every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies
`orbitWeylLogMeanDist T x y < ε`. -/
def IsWeylLogMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylLogMeanDist T x y < ε

/-- Definitional unfolding of `IsWeylLogMeanEquicontinuous`. -/
lemma isWeylLogMeanEquicontinuous_def (T : X → X) :
    IsWeylLogMeanEquicontinuous T =
      (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylLogMeanDist T x y < ε) := rfl

@[simp, grind =]
lemma isWeylLogMeanEquicontinuous_iff {T : X → X} :
    IsWeylLogMeanEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitWeylLogMeanDist T x y < ε := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *mean sensitive* if there exists `ε > 0` such
that for every `x : X` and every `δ > 0` there exists `y : X` with `dist x y < δ` and
`ε ≤ orbitBesicovitchDist T x y`. -/
def IsMeanSensitive (T : X → X) : Prop :=
  ∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitBesicovitchDist T x y

/-- Definitional unfolding of `IsMeanSensitive`. -/
lemma isMeanSensitive_def (T : X → X) :
    IsMeanSensitive T =
      (∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitBesicovitchDist T x y) := rfl

@[simp, grind =]
lemma isMeanSensitive_iff {T : X → X} :
    IsMeanSensitive T ↔
      ∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitBesicovitchDist T x y := Iff.rfl

/-- A self-map `T : X → X` on a pseudometric space is *logarithmically mean sensitive* if there
exists `ε > 0` such that for every `x : X` and every `δ > 0` there exists `y : X` with
`dist x y < δ` and `ε ≤ orbitLogMeanDist T x y`. -/
def IsLogMeanSensitive (T : X → X) : Prop :=
  ∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitLogMeanDist T x y

/-- Definitional unfolding of `IsLogMeanSensitive`. -/
lemma isLogMeanSensitive_def (T : X → X) :
    IsLogMeanSensitive T =
      (∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitLogMeanDist T x y) := rfl

@[simp, grind =]
lemma isLogMeanSensitive_iff {T : X → X} :
    IsLogMeanSensitive T ↔
      ∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ orbitLogMeanDist T x y := Iff.rfl

/-- Every isometric self-map `T : X → X` is topologically equicontinuous. -/
theorem Isometry.isTopEquicontinuous {T : X → X} (hT : Isometry T) :
    IsTopEquicontinuous T :=
  fun ε hε ↦ ⟨ε, hε, fun x y hxy n ↦ by
    induction n with
    | zero => exact hxy
    | succ n ih => rwa [Function.iterate_succ_apply', Function.iterate_succ_apply', hT.dist_eq]⟩

/-- Every topologically equicontinuous map `T : X → X` is Weyl mean equicontinuous. -/
theorem IsTopEquicontinuous.isWeylMeanEquicontinuous {T : X → X} (h : IsTopEquicontinuous T) :
    IsWeylMeanEquicontinuous T := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_eq⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hle : orbitWeylMeanDist T x y ≤ ε / 2 := by
    refine limsup_le_of_le (isCoboundedUnder_weylMeanTerm T x y) ?_
    filter_upwards [eventually_lt_weylFilter] with ⟨m, n⟩ hmn
    have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmn)
    rw [inv_mul_le_iff₀ hpos]
    calc ∑ k ∈ Finset.Ico m n, dist (T^[k] x) (T^[k] y)
        ≤ ∑ _k ∈ Finset.Ico m n, (ε / 2) := Finset.sum_le_sum fun k _ ↦ (hδ_eq x y hxy k).le
      _ = ((n - m : ℕ) : ℝ) * (ε / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  linarith

/-- Every topologically equicontinuous map `T : X → X` is mean equicontinuous. -/
theorem IsTopEquicontinuous.isMeanEquicontinuous {T : X → X} (h : IsTopEquicontinuous T) :
    IsMeanEquicontinuous T := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_eq⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  rw [orbitBesicovitchDist_def, besicovitchDist_def]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)) / (n : ℝ)) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n))
  have hle : limsup (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)) / (n : ℝ))
      atTop ≤ ε / 2 := by
    refine limsup_le_of_le hcobdd ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [div_le_iff₀ hpos]
    calc ∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)
        ≤ ∑ _j ∈ Finset.range n, (ε / 2) := Finset.sum_le_sum fun j _ ↦ (hδ_eq x y hxy j).le
      _ = (ε / 2) * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  linarith

end TopologicalPredicates

section MutualExclusivity

variable {X : Type*} [PseudoMetricSpace X] [Nonempty X] {T : X → X}

/-- On a nonempty pseudometric space, mean equicontinuity and mean sensitivity are mutually
exclusive. -/
theorem not_isMeanEquicontinuous_and_isMeanSensitive :
    ¬ (IsMeanEquicontinuous T ∧ IsMeanSensitive T) := by
  rintro ⟨hmeq, ε, hε, hsens⟩
  obtain ⟨δ, hδ, hδ_eq⟩ := hmeq ε hε
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, hxy, hge⟩ := hsens x₀ δ hδ
  exact not_lt_of_ge hge (hδ_eq x₀ y hxy)

/-- Mean equicontinuity precludes mean sensitivity on any nonempty pseudometric space. -/
theorem IsMeanEquicontinuous.not_isMeanSensitive (h : IsMeanEquicontinuous T) :
    ¬ IsMeanSensitive T :=
  fun hs ↦ not_isMeanEquicontinuous_and_isMeanSensitive ⟨h, hs⟩

/-- Mean sensitivity precludes mean equicontinuity on any nonempty pseudometric space. -/
theorem IsMeanSensitive.not_isMeanEquicontinuous (h : IsMeanSensitive T) :
    ¬ IsMeanEquicontinuous T :=
  fun hm ↦ not_isMeanEquicontinuous_and_isMeanSensitive ⟨hm, h⟩

/-- On a nonempty pseudometric space, logarithmic mean equicontinuity and logarithmic mean
sensitivity are mutually exclusive. -/
theorem not_isLogMeanEquicontinuous_and_isLogMeanSensitive :
    ¬ (IsLogMeanEquicontinuous T ∧ IsLogMeanSensitive T) := by
  rintro ⟨hlmeq, ε, hε, hsens⟩
  obtain ⟨δ, hδ, hδ_eq⟩ := hlmeq ε hε
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, hxy, hge⟩ := hsens x₀ δ hδ
  exact not_lt_of_ge hge (hδ_eq x₀ y hxy)

/-- Logarithmic mean equicontinuity precludes logarithmic mean sensitivity on any nonempty
pseudometric space. -/
theorem IsLogMeanEquicontinuous.not_isLogMeanSensitive (h : IsLogMeanEquicontinuous T) :
    ¬ IsLogMeanSensitive T :=
  fun hs ↦ not_isLogMeanEquicontinuous_and_isLogMeanSensitive ⟨h, hs⟩

/-- Logarithmic mean sensitivity precludes logarithmic mean equicontinuity on any nonempty
pseudometric space. -/
theorem IsLogMeanSensitive.not_isLogMeanEquicontinuous (h : IsLogMeanSensitive T) :
    ¬ IsLogMeanEquicontinuous T :=
  fun hm ↦ not_isLogMeanEquicontinuous_and_isLogMeanSensitive ⟨hm, h⟩

end MutualExclusivity

section BoundedImplicationsAndProducts

section SingleSpace
variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] {T : X → X}

/-- On a bounded pseudometric space, mean equicontinuity implies logarithmic mean equicontinuity. -/
theorem IsMeanEquicontinuous.isLogMeanEquicontinuous (h : IsMeanEquicontinuous T) :
    IsLogMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := h ε hε
    ⟨δ, hδ, fun x y hxy ↦ (orbitLogMeanDist_le_orbitBesicovitchDist T x y).trans_lt (hδ_eq x y hxy)⟩

/-- On a bounded pseudometric space, Weyl mean equicontinuity implies Weyl logarithmic mean
equicontinuity. -/
theorem IsWeylMeanEquicontinuous.isWeylLogMeanEquicontinuous (h : IsWeylMeanEquicontinuous T) :
    IsWeylLogMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := h ε hε
    ⟨δ, hδ, fun x y hxy ↦
      (orbitWeylLogMeanDist_le_orbitWeylMeanDist T x y).trans_lt (hδ_eq x y hxy)⟩

/-- On a bounded pseudometric space, Weyl mean equicontinuity implies mean equicontinuity. -/
theorem IsWeylMeanEquicontinuous.isMeanEquicontinuous (h : IsWeylMeanEquicontinuous T) :
    IsMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := h ε hε
    ⟨δ, hδ, fun x y hxy ↦
      (orbitBesicovitchDist_le_orbitWeylMeanDist T x y).trans_lt (hδ_eq x y hxy)⟩

/-- On a bounded pseudometric space, Weyl logarithmic mean equicontinuity implies logarithmic mean
equicontinuity. -/
theorem IsWeylLogMeanEquicontinuous.isLogMeanEquicontinuous (h : IsWeylLogMeanEquicontinuous T) :
    IsLogMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := h ε hε
    ⟨δ, hδ, fun x y hxy ↦ (orbitLogMeanDist_le_orbitWeylLogMeanDist T x y).trans_lt (hδ_eq x y hxy)⟩

/-- On a bounded pseudometric space, logarithmic mean sensitivity implies mean sensitivity. -/
theorem IsLogMeanSensitive.isMeanSensitive (h : IsLogMeanSensitive T) : IsMeanSensitive T := by
  obtain ⟨ε, hε, hsens⟩ := h
  refine ⟨ε, hε, fun x δ hδ ↦ ?_⟩
  obtain ⟨y, hxy, hge⟩ := hsens x δ hδ
  exact ⟨y, hxy, hge.trans (orbitLogMeanDist_le_orbitBesicovitchDist T x y)⟩

end SingleSpace

private lemma dist_seq_isBounded_of_bounded {Z : Type*} [PseudoMetricSpace Z] [BoundedSpace Z]
    (u v : ℕ → Z) : Bornology.IsBounded (Set.range fun k ↦ dist (u k) (v k)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Metric.diam (Set.univ : Set Z), ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_le_diam_univ_of_bounded (u k) (v k)

private lemma orbitBesicovitchDist_eq_limsup {Z : Type*} [PseudoMetricSpace Z] (F : Z → Z)
    (a b : Z) :
    orbitBesicovitchDist F a b =
      limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (F^[k] a) (F^[k] b)) atTop := by
  rw [orbitBesicovitchDist_def, besicovitchDist_def]
  exact limsup_congr (Eventually.of_forall fun n ↦ div_eq_inv_mul _ _)

section ProductSystems

variable {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X]
  [PseudoMetricSpace Y] [BoundedSpace Y]

/-- Subadditivity of `orbitLogMeanDist` across product systems `Prod.map T S` on bounded
pseudometric spaces. -/
theorem orbitLogMeanDist_prodMap_le (T : X → X) (S : Y → Y) (p q : X × Y) :
    orbitLogMeanDist (Prod.map T S) p q ≤
      orbitLogMeanDist T p.1 q.1 + orbitLogMeanDist S p.2 q.2 := by
  let dX : ℕ → ℝ := fun k ↦ dist (T^[k] p.1) (T^[k] q.1)
  let dY : ℕ → ℝ := fun k ↦ dist (S^[k] p.2) (S^[k] q.2)
  let dXY : ℕ → ℝ := fun k ↦ dist ((Prod.map T S)^[k] p) ((Prod.map T S)^[k] q)
  have hX_bdd := dist_seq_isBounded_of_bounded (fun k ↦ T^[k] p.1) (fun k ↦ T^[k] q.1)
  have hY_bdd := dist_seq_isBounded_of_bounded (fun k ↦ S^[k] p.2) (fun k ↦ S^[k] q.2)
  have hXY_bdd := dist_seq_isBounded_of_bounded
    (fun k ↦ (Prod.map T S)^[k] p) (fun k ↦ (Prod.map T S)^[k] q)
  have hle : ∀ n : ℕ, harmonicAverage dXY n ≤ harmonicAverage dX n + harmonicAverage dY n :=
    fun n ↦ (harmonicAverage_mono (fun k ↦ by
      dsimp only [dXY, dX, dY]; rw [Prod.map_iterate, Prod.dist_eq]
      exact max_le_add_of_nonneg dist_nonneg dist_nonneg) n).trans_eq
      (harmonicAverage_fun_add dX dY n)
  rw [orbitLogMeanDist_eq_limsup, orbitLogMeanDist_eq_limsup, orbitLogMeanDist_eq_limsup]
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_le_harmonicAverage hXY_bdd)
      (isBoundedUnder_le_add (isBoundedUnder_le_harmonicAverage hX_bdd)
        (isBoundedUnder_le_harmonicAverage hY_bdd))).trans
    (limsup_add_le (isBoundedUnder_ge_harmonicAverage hX_bdd)
      (isBoundedUnder_le_harmonicAverage hX_bdd) (isCoboundedUnder_le_harmonicAverage hY_bdd)
      (isBoundedUnder_le_harmonicAverage hY_bdd))

/-- Subadditivity of `Dynamics.orbitBesicovitchDist` across product systems `Prod.map T S` on
bounded pseudometric spaces. -/
theorem orbitBesicovitchDist_prodMap_le (T : X → X) (S : Y → Y) (p q : X × Y) :
    orbitBesicovitchDist (Prod.map T S) p q ≤
      orbitBesicovitchDist T p.1 q.1 + orbitBesicovitchDist S p.2 q.2 := by
  let uX (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] q.1)
  let uY (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (S^[k] p.2) (S^[k] q.2)
  let uXY (n : ℕ) : ℝ :=
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist ((Prod.map T S)^[k] p) ((Prod.map T S)^[k] q)
  have hX_bdd := dist_seq_isBounded_of_bounded (fun k ↦ T^[k] p.1) (fun k ↦ T^[k] q.1)
  have hY_bdd := dist_seq_isBounded_of_bounded (fun k ↦ S^[k] p.2) (fun k ↦ S^[k] q.2)
  have hXY_bdd := dist_seq_isBounded_of_bounded
    (fun k ↦ (Prod.map T S)^[k] p) (fun k ↦ (Prod.map T S)^[k] q)
  have hle : ∀ n : ℕ, uXY n ≤ uX n + uY n := fun n ↦ by
    dsimp only [uXY, uX, uY]; rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Prod.map_iterate, Prod.dist_eq]
    exact max_le_add_of_nonneg dist_nonneg dist_nonneg
  rw [orbitBesicovitchDist_eq_limsup, orbitBesicovitchDist_eq_limsup,
    orbitBesicovitchDist_eq_limsup]
  exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_le_cesaro hXY_bdd)
      (isBoundedUnder_le_add (isBoundedUnder_le_cesaro hX_bdd)
        (isBoundedUnder_le_cesaro hY_bdd))).trans
    (limsup_add_le (isBoundedUnder_ge_cesaro hX_bdd) (isBoundedUnder_le_cesaro hX_bdd)
      (isCoboundedUnder_le_cesaro hY_bdd) (isBoundedUnder_le_cesaro hY_bdd))

/-- Product preservation of logarithmic mean equicontinuity across two bounded pseudometric
dynamical systems `(X, T)` and `(Y, S)`. -/
theorem IsLogMeanEquicontinuous.prod {T : X → X} {S : Y → Y}
    (hT : IsLogMeanEquicontinuous T) (hS : IsLogMeanEquicontinuous S) :
    IsLogMeanEquicontinuous (Prod.map T S) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hTδ⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hSδ⟩ := hS (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p q hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  exact (orbitLogMeanDist_prodMap_le T S p q).trans_lt
    ((add_lt_add (hTδ p.1 q.1 (hpq.1.trans_le (min_le_left _ _)))
      (hSδ p.2 q.2 (hpq.2.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))

/-- Product preservation of mean equicontinuity across two bounded pseudometric dynamical systems
`(X, T)` and `(Y, S)`. -/
theorem IsMeanEquicontinuous.prod {T : X → X} {S : Y → Y}
    (hT : IsMeanEquicontinuous T) (hS : IsMeanEquicontinuous S) :
    IsMeanEquicontinuous (Prod.map T S) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hTδ⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hSδ⟩ := hS (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p q hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  exact (orbitBesicovitchDist_prodMap_le T S p q).trans_lt
    ((add_lt_add (hTδ p.1 q.1 (hpq.1.trans_le (min_le_left _ _)))
      (hSδ p.2 q.2 (hpq.2.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))

end ProductSystems

/-- If `T : X → X` is logarithmically mean equicontinuous on a bounded pseudometric space `X`, then
`Prod.map T T` on `X × X` is logarithmically mean equicontinuous. -/
theorem IsLogMeanEquicontinuous.prodMap {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} (hT : IsLogMeanEquicontinuous T) :
    IsLogMeanEquicontinuous (Prod.map T T) :=
  hT.prod hT

/-- If `T : X → X` is mean equicontinuous on a bounded pseudometric space `X`, then `Prod.map T T`
on `X × X` is mean equicontinuous. -/
theorem IsMeanEquicontinuous.prodMap {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} (hT : IsMeanEquicontinuous T) :
    IsMeanEquicontinuous (Prod.map T T) :=
  hT.prod hT

end BoundedImplicationsAndProducts

/-! ### 3. Hyperspace Map `V_T^{\log} : X → 2^{M(X)}` and Continuity -/

section HyperspaceMap

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The logarithmic empirical limit set $V_T^{\log}(x)$ bundled as an element of the Vietoris
hyperspace `TopologicalSpace.NonemptyCompacts (MeasureTheory.ProbabilityMeasure X)`. -/
noncomputable def logEmpiricalLimitCompacts (T : X → X) (x : X) :
    TopologicalSpace.NonemptyCompacts (MeasureTheory.ProbabilityMeasure X) where
  carrier := logEmpiricalLimitSet T x
  isCompact' := (isClosed_logEmpiricalLimitSet T x).isCompact
  nonempty' := logEmpiricalLimitSet_nonempty T x

/-- Definitional unfolding of `logEmpiricalLimitCompacts`. -/
lemma logEmpiricalLimitCompacts_def (T : X → X) (x : X) :
    logEmpiricalLimitCompacts T x =
      ⟨⟨logEmpiricalLimitSet T x, (isClosed_logEmpiricalLimitSet T x).isCompact⟩,
        logEmpiricalLimitSet_nonempty T x⟩ := rfl

@[simp, grind =]
theorem coe_logEmpiricalLimitCompacts (T : X → X) (x : X) :
    (logEmpiricalLimitCompacts T x : Set (MeasureTheory.ProbabilityMeasure X)) =
      logEmpiricalLimitSet T x := rfl

@[simp, grind =]
theorem mem_logEmpiricalLimitCompacts_iff {T : X → X} {x : X}
    {μ : MeasureTheory.ProbabilityMeasure X} :
    μ ∈ logEmpiricalLimitCompacts T x ↔ μ ∈ logEmpiricalLimitSet T x := Iff.rfl

/-- Single-step shift invariance of `logEmpiricalLimitCompacts`. -/
theorem logEmpiricalLimitCompacts_apply_eq (T : X → X) (x : X) :
    logEmpiricalLimitCompacts T (T x) = logEmpiricalLimitCompacts T x :=
  NonemptyCompacts.ext (logEmpiricalLimitSet_apply_eq T x)

/-- Multi-step shift invariance of `logEmpiricalLimitCompacts`. -/
theorem logEmpiricalLimitCompacts_iterate_eq (T : X → X) (m : ℕ) (x : X) :
    logEmpiricalLimitCompacts T (T^[m] x) = logEmpiricalLimitCompacts T x :=
  NonemptyCompacts.ext (logEmpiricalLimitSet_iterate_eq T m x)

private lemma exists_mem_logEmpiricalLimitSet_weakStarSeqDist_le {f : ℕ → C(X, ℝ)}
    (hf_norm : ∀ j, ‖f j‖ ≤ 1) (hf_lip : ∀ j, LipschitzWith 1 (f j))
    (T : X → X) (x y : X) {μ : MeasureTheory.ProbabilityMeasure X}
    (hμ : μ ∈ logEmpiricalLimitSet T x) :
    ∃ ν ∈ logEmpiricalLimitSet T y,
      weakStarSeqDist f μ.toFiniteMeasure ν.toFiniteMeasure ≤ orbitLogMeanDist T x y := by
  obtain ⟨ns, hns_mono, hns_lim⟩ := mem_logEmpiricalLimitSet_iff.mp hμ
  obtain ⟨ν, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun i ↦ logEmpiricalProbMeasure T y (ns i))
  let ms : ℕ → ℕ := ns ∘ φ
  have hms_mono : StrictMono ms := hns_mono.comp hφ_mono
  have hν_mem : ν ∈ logEmpiricalLimitSet T y :=
    mem_logEmpiricalLimitSet_iff.mpr ⟨ms, hms_mono, hφ_lim⟩
  have hμ_sub : Tendsto (fun i ↦ logEmpiricalProbMeasure T x (ms i)) atTop (𝓝 μ) :=
    hns_lim.comp hφ_mono.tendsto_atTop
  refine ⟨ν, hν_mem, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  have hdist_lim := tendsto_weakStarSeqDist_toFiniteMeasure hf_norm hμ_sub hφ_lim
  have hd_bdd := dist_seq_isBounded_of_bounded (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)
  have hev_harm : ∀ᶠ n : ℕ in atTop,
      harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y)) n ≤ orbitLogMeanDist T x y + η :=
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right (orbitLogMeanDist T x y) hη)
      (isBoundedUnder_le_harmonicAverage hd_bdd)).mono fun _ h ↦ h.le
  have hev_step : ∀ᶠ i : ℕ in atTop,
      weakStarSeqDist f (logEmpiricalProbMeasure T x (ms i)).toFiniteMeasure
        (logEmpiricalProbMeasure T y (ms i)).toFiniteMeasure ≤ orbitLogMeanDist T x y + η := by
    filter_upwards [hms_mono.tendsto_atTop.eventually_ge_atTop 1,
      hms_mono.tendsto_atTop.eventually hev_harm] with i hi1 hi_harm
    refine (weakStarSeqDist_le_of_forall_le fun j ↦ ?_).trans hi_harm
    change |∫ z, f j z ∂(logEmpiricalProbMeasure T x (ms i) : Measure X) -
      ∫ z, f j z ∂(logEmpiricalProbMeasure T y (ms i) : Measure X)| ≤ _
    rw [integral_logEmpiricalProbMeasure T x hi1 (f j),
      integral_logEmpiricalProbMeasure T y hi1 (f j)]
    exact abs_harmonicBirkhoffAverage_sub_le_of_dist_le T
      (fun u v ↦ by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (hf_lip j).dist_le_mul u v) (ms i) x y
  exact le_of_tendsto hdist_lim hev_step

/-- If `(X, T)` is logarithmically mean equicontinuous on a compact metric Borel space, then the
hyperspace map `logEmpiricalLimitCompacts T : X → NonemptyCompacts (ProbabilityMeasure X)` is
continuous. -/
theorem continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous {T : X → X}
    (hlog : IsLogMeanEquicontinuous T) :
    Continuous (logEmpiricalLimitCompacts T) := by
  obtain ⟨f, hdense, hnorm, hlip⟩ := exists_dense_span_lipschitz_unitBall X
  let _ : MetricSpace (MeasureTheory.ProbabilityMeasure X) := weakStarSeqMetricSpace hdense hnorm
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_eq⟩ := hlog ε hε
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  rw [dist_comm] at hyx
  have hle : dist (logEmpiricalLimitCompacts T y) (logEmpiricalLimitCompacts T x) ≤
      orbitLogMeanDist T x y := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_logEmpiricalLimitCompacts,
      coe_logEmpiricalLimitCompacts]
    refine Metric.hausdorffDist_le_of_mem_dist (orbitLogMeanDist_nonneg T x y)
      (fun ν hν ↦ ?_) (fun μ hμ ↦ ?_)
    · obtain ⟨μ, hμ, hdist⟩ :=
        exists_mem_logEmpiricalLimitSet_weakStarSeqDist_le hnorm hlip T y x hν
      exact ⟨μ, hμ, (weakStarSeqMetricSpace_dist hdense hnorm ν μ).trans_le
        (hdist.trans_eq (orbitLogMeanDist_comm T y x))⟩
    · obtain ⟨ν, hν, hdist⟩ :=
        exists_mem_logEmpiricalLimitSet_weakStarSeqDist_le hnorm hlip T x y hμ
      exact ⟨ν, hν, (weakStarSeqMetricSpace_dist hdense hnorm μ ν).trans_le hdist⟩
  exact hle.trans_lt (hδ_eq x y hyx)

/-- Dot-projection form of
`continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous`. -/
theorem IsLogMeanEquicontinuous.continuous_logEmpiricalLimitCompacts {T : X → X}
    (hlog : IsLogMeanEquicontinuous T) :
    Continuous (logEmpiricalLimitCompacts T) :=
  continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous hlog

end HyperspaceMap

/-! ### 4. Orbit Closure Subsystem `(\overline{\mathrm{Orb}(x, T)}, T)` and Unique Ergodicity -/

section OrbitClosure

section TopologicalOrbitClosure

variable {X : Type*} [TopologicalSpace X]

/-- The forward orbit closure $\overline{\mathrm{Orb}(x, T)} = \overline{\{T^n x : n \ge 0\}}$ of a
point `x : X` under `T : X → X`. -/
def orbitClosure (T : X → X) (x : X) : Set X :=
  closure (Set.range fun n : ℕ ↦ T^[n] x)

/-- Definitional unfolding of `orbitClosure`. -/
lemma orbitClosure_def (T : X → X) (x : X) :
    orbitClosure T x = closure (Set.range fun n : ℕ ↦ T^[n] x) := rfl

/-- Every iterate `T^[n] x` belongs to `orbitClosure T x`. -/
theorem mem_orbitClosure_iterate (T : X → X) (x : X) (n : ℕ) : T^[n] x ∈ orbitClosure T x :=
  subset_closure ⟨n, rfl⟩

/-- The base point `x` belongs to `orbitClosure T x`. -/
theorem mem_orbitClosure_self (T : X → X) (x : X) : x ∈ orbitClosure T x :=
  mem_orbitClosure_iterate T x 0

/-- Every forward orbit closure `orbitClosure T x` is nonempty. -/
instance instNonemptyOrbitClosure (T : X → X) (x : X) : Nonempty (orbitClosure T x) :=
  ⟨⟨x, mem_orbitClosure_self T x⟩⟩

/-- The forward orbit closure `orbitClosure T x` is closed in `X`. -/
theorem isClosed_orbitClosure (T : X → X) (x : X) : IsClosed (orbitClosure T x) :=
  isClosed_closure

/-- On a compact space `X`, `orbitClosure T x` is compact. -/
instance instCompactSpaceOrbitClosure [CompactSpace X] (T : X → X) (x : X) :
    CompactSpace (orbitClosure T x) :=
  isCompact_iff_compactSpace.mp (isClosed_orbitClosure T x).isCompact

/-- For a continuous map `T : X → X`, `orbitClosure T x` is forward invariant under `T`. -/
theorem mapsTo_orbitClosure {T : X → X} (hT : Continuous T) (x : X) :
    Set.MapsTo T (orbitClosure T x) (orbitClosure T x) :=
  MapsTo.closure (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩) hT

/-- The subsystem map restricting a continuous map `T : X → X` to `orbitClosure T x`. -/
def orbitClosureMap {T : X → X} (hT : Continuous T) (x : X) :
    orbitClosure T x → orbitClosure T x :=
  (mapsTo_orbitClosure hT x).restrict T _ _

/-- Definitional unfolding of `orbitClosureMap`. -/
lemma orbitClosureMap_def {T : X → X} (hT : Continuous T) (x : X) :
    orbitClosureMap hT x = (mapsTo_orbitClosure hT x).restrict T _ _ := rfl

@[simp, grind =]
theorem coe_orbitClosureMap_apply {T : X → X} (hT : Continuous T) (x : X)
    (y : orbitClosure T x) :
    (orbitClosureMap hT x y : X) = T y := rfl

@[simp]
theorem coe_orbitClosureMap_iterate {T : X → X} (hT : Continuous T) (x : X) (n : ℕ)
    (y : orbitClosure T x) :
    ((orbitClosureMap hT x)^[n] y : X) = T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_orbitClosureMap_apply, ih]

/-- Continuity of the restricted subsystem map `orbitClosureMap hT x`. -/
theorem continuous_orbitClosureMap {T : X → X} (hT : Continuous T) (x : X) :
    Continuous (orbitClosureMap hT x) :=
  (hT.comp continuous_subtype_val).subtype_mk fun y ↦ mapsTo_orbitClosure hT x y.2

end TopologicalOrbitClosure

private lemma probabilityMeasure_map_subtype_injective {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsClosed s) :
    Function.Injective
      (fun μ : MeasureTheory.ProbabilityMeasure s ↦ μ.map (Subtype.val : s → X)) := by
  intro μ₁ μ₂ h
  have hmeas : μ₁.toMeasure.map Subtype.val = μ₂.toMeasure.map Subtype.val := by
    simpa only [MeasureTheory.ProbabilityMeasure.toMeasure_map] using
      congr_arg MeasureTheory.ProbabilityMeasure.toMeasure h
  exact MeasureTheory.ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe hs.measurableSet).map_injective hmeas)

section UniqueErgodicityOrbitClosure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Under logarithmic mean equicontinuity, `logEmpiricalLimitSet T z = logEmpiricalLimitSet T x` for
every `z ∈ orbitClosure T x`. -/
theorem logEmpiricalLimitSet_eq_of_mem_orbitClosure {T : X → X}
    (hlog : IsLogMeanEquicontinuous T) {x z : X} (hz : z ∈ orbitClosure T x) :
    logEmpiricalLimitSet T z = logEmpiricalLimitSet T x := by
  have hclosed : IsClosed
      { w : X | logEmpiricalLimitCompacts T w = logEmpiricalLimitCompacts T x } :=
    isClosed_eq hlog.continuous_logEmpiricalLimitCompacts continuous_const
  have hsub : orbitClosure T x ⊆
      { w : X | logEmpiricalLimitCompacts T w = logEmpiricalLimitCompacts T x } :=
    closure_minimal (by rintro _ ⟨n, rfl⟩; exact logEmpiricalLimitCompacts_iterate_eq T n x) hclosed
  exact congr_arg SetLike.coe (hsub hz)

private lemma map_logEmpiricalProbMeasure_orbitClosureMap {T : X → X} (hT : Continuous T) (x : X)
    (y : orbitClosure T x) {n : ℕ} (hn : 0 < n) :
    (logEmpiricalProbMeasure (orbitClosureMap hT x) y n).map (Subtype.val : orbitClosure T x → X) =
      logEmpiricalProbMeasure T y.1 n := by
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map]
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  rw [MeasureTheory.integral_map continuous_subtype_val.aemeasurable
      g.continuous.aestronglyMeasurable,
    integral_logEmpiricalProbMeasure (orbitClosureMap hT x) y hn (fun w ↦ g w.1),
    integral_logEmpiricalProbMeasure T y.1 hn g,
    harmonicBirkhoffAverage_eq_sum, harmonicBirkhoffAverage_eq_sum]
  simp only [coe_orbitClosureMap_iterate]

private lemma image_map_logEmpiricalLimitSet_orbitClosureMap {T : X → X} (hT : Continuous T)
    (x : X) (y : orbitClosure T x) :
    (fun μ : MeasureTheory.ProbabilityMeasure (orbitClosure T x) ↦
        μ.map (Subtype.val : orbitClosure T x → X)) ''
        logEmpiricalLimitSet (orbitClosureMap hT x) y =
      logEmpiricalLimitSet T y.1 := by
  let Φ : MeasureTheory.ProbabilityMeasure (orbitClosure T x) →
      MeasureTheory.ProbabilityMeasure X :=
    fun μ ↦ μ.map (Subtype.val : orbitClosure T x → X)
  have hΦ_cont : Continuous Φ :=
    MeasureTheory.ProbabilityMeasure.continuous_map continuous_subtype_val
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨ns, hns_mono, hns_lim⟩ := mem_logEmpiricalLimitSet_iff.mp hμ
    refine mem_logEmpiricalLimitSet_iff.mpr ⟨ns, hns_mono,
      ((hΦ_cont.tendsto μ).comp hns_lim).congr' ?_⟩
    filter_upwards [hns_mono.tendsto_atTop.eventually_ge_atTop 1] with i hi1
    exact map_logEmpiricalProbMeasure_orbitClosureMap hT x y hi1
  · intro ν hν
    obtain ⟨ns, hns_mono, hns_lim⟩ := mem_logEmpiricalLimitSet_iff.mp hν
    obtain ⟨μ, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq
      (fun i ↦ logEmpiricalProbMeasure (orbitClosureMap hT x) y (ns i))
    have hms_mono : StrictMono (ns ∘ φ) := hns_mono.comp hφ_mono
    have hμ_mem : μ ∈ logEmpiricalLimitSet (orbitClosureMap hT x) y :=
      mem_logEmpiricalLimitSet_iff.mpr ⟨ns ∘ φ, hms_mono, hφ_lim⟩
    have hΦ_lim : Tendsto (fun i ↦ logEmpiricalProbMeasure T y.1 (ns (φ i))) atTop (𝓝 (Φ μ)) := by
      refine ((hΦ_cont.tendsto μ).comp hφ_lim).congr' ?_
      filter_upwards [hms_mono.tendsto_atTop.eventually_ge_atTop 1] with i hi1
      exact map_logEmpiricalProbMeasure_orbitClosureMap hT x y hi1
    exact ⟨μ, hμ_mem, tendsto_nhds_unique hΦ_lim (hns_lim.comp hφ_mono.tendsto_atTop)⟩

/-- If `T : X → X` is continuous and logarithmically mean equicontinuous on a compact metric Borel
space `X`, then for every `x : X` the restricted subsystem
`(orbitClosure T x, orbitClosureMap hT x)` is uniquely ergodic. -/
theorem isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous {T : X → X}
    (hT : Continuous T) (hlog : IsLogMeanEquicontinuous T) (x : X) :
    MeasureTheory.IsUniquelyErgodic (orbitClosureMap hT x) := by
  let S := orbitClosure T x
  let T_S := orbitClosureMap hT x
  have hT_S : Continuous T_S := continuous_orbitClosureMap hT x
  let Φ : MeasureTheory.ProbabilityMeasure S → MeasureTheory.ProbabilityMeasure X :=
    fun μ ↦ μ.map (Subtype.val : S → X)
  have hΦ_inj : Function.Injective Φ :=
    probabilityMeasure_map_subtype_injective (isClosed_orbitClosure T x)
  obtain ⟨μ₀, hμ₀_erg⟩ := ergodicProbMeasures_nonempty hT_S
  have hμ₀_inv : μ₀ ∈ invariantProbMeasures T_S :=
    ergodicProbMeasures_subset_invariantProbMeasures T_S hμ₀_erg
  obtain ⟨y₀, hy₀⟩ :=
    ((ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton hμ₀_inv).mp hμ₀_erg).exists
  have h21 := (isUniquelyErgodic_logEmpiricalLimitSet_tfae hT_S).out 2 1
  refine h21.mp ⟨μ₀, hμ₀_inv, fun z ↦ ?_⟩
  have himg : Φ '' logEmpiricalLimitSet T_S z = Φ '' ({μ₀} : Set _) := by
    calc Φ '' logEmpiricalLimitSet T_S z
        = logEmpiricalLimitSet T z.1 := image_map_logEmpiricalLimitSet_orbitClosureMap hT x z
      _ = logEmpiricalLimitSet T x := logEmpiricalLimitSet_eq_of_mem_orbitClosure hlog z.2
      _ = logEmpiricalLimitSet T y₀.1 :=
          (logEmpiricalLimitSet_eq_of_mem_orbitClosure hlog y₀.2).symm
      _ = Φ '' logEmpiricalLimitSet T_S y₀ :=
          (image_map_logEmpiricalLimitSet_orbitClosureMap hT x y₀).symm
      _ = Φ '' ({μ₀} : Set _) := by rw [hy₀]
  exact (Set.image_eq_image hΦ_inj).mp himg

end UniqueErgodicityOrbitClosure

end OrbitClosure

/-! ### 5. Main Equivalence Theorems for Mean, Logarithmic Mean, and Weyl Mean Equicontinuity -/

section MainEquivalences

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Under logarithmic mean equicontinuity of a continuous self-map `T : X → X` on a compact metric
space, for every pair `x, y : X` there exists a common limit `c : ℝ` to which the Cesàro, harmonic,
Weyl Cesàro, and Weyl harmonic orbit-distance averages along `(x, y)` all converge. -/
theorem exists_tendsto_orbitDist_averages_of_isLogMeanEquicontinuous {T : X → X}
    (hT : Continuous T) (hlog : IsLogMeanEquicontinuous T) (x y : X) :
    ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y))
        atTop (𝓝 c) ∧
      Tendsto (harmonicAverage (fun k ↦ dist (T^[k] x) (T^[k] y))) atTop (𝓝 c) ∧
      Tendsto (fun p : ℕ × ℕ ↦
          ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, dist (T^[k] x) (T^[k] y))
        weylFilter (𝓝 c) ∧
      Tendsto (fun p : ℕ × ℕ ↦ (harmonic (p.2 - p.1) : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico p.1 p.2, ((k - p.1 + 1 : ℕ) : ℝ)⁻¹ * dist (T^[k] x) (T^[k] y))
        weylFilter (𝓝 c) := by
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hTT : Continuous (Prod.map T T) := hT.prodMap hT
  let S := orbitClosure (Prod.map T T) (x, y)
  let T_S := orbitClosureMap hTT (x, y)
  have hT_S : Continuous T_S := continuous_orbitClosureMap hTT (x, y)
  have hue : MeasureTheory.IsUniquelyErgodic T_S :=
    isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous hTT hlog.prodMap (x, y)
  let φ : C(S, ℝ) :=
    ⟨fun q : S ↦ dist q.1.1 q.1.2,
      (continuous_fst.comp continuous_subtype_val).dist
        (continuous_snd.comp continuous_subtype_val)⟩
  let z₀ : S := ⟨(x, y), mem_orbitClosure_self (Prod.map T T) (x, y)⟩
  have hφ_iter : ∀ k : ℕ, φ (T_S^[k] z₀) = dist (T^[k] x) (T^[k] y) := fun k ↦ by
    change dist (((T_S^[k] z₀ : S) : X × X).1) (((T_S^[k] z₀ : S) : X × X).2) = _
    rw [coe_orbitClosureMap_iterate, Prod.map_iterate, Prod.map_apply]
  refine ⟨∫ w, φ w ∂hue.uniqueErgodicMeasure, ?_, ?_, ?_, ?_⟩
  · refine ((hue.tendstoUniformly_birkhoffAverage_integral hT_S φ).tendsto_at z₀).congr fun n ↦ ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hφ_iter]
  · refine ((tendstoUniformly_harmonicBirkhoffAverage_integral hT_S hue φ).tendsto_at z₀).congr
      fun n ↦ ?_
    simp only [harmonicBirkhoffAverage_def, hφ_iter]
  · refine ((tendstoUniformly_weylBirkhoffAverage_integral hT_S hue φ).tendsto_at z₀).congr
      fun p ↦ ?_
    simp only [weylBirkhoffAverage_def, hφ_iter]
  · refine ((tendstoUniformly_weylHarmonicBirkhoffAverage_integral hT_S hue φ).tendsto_at z₀).congr
      fun p ↦ ?_
    simp only [weylHarmonicBirkhoffAverage_def, hφ_iter]

private lemma orbitDists_eq_of_isLogMeanEquicontinuous {T : X → X} (hT : Continuous T)
    (hlog : IsLogMeanEquicontinuous T) (x y : X) :
    orbitBesicovitchDist T x y = orbitLogMeanDist T x y ∧
      orbitWeylMeanDist T x y = orbitLogMeanDist T x y ∧
      orbitWeylLogMeanDist T x y = orbitLogMeanDist T x y := by
  obtain ⟨c, hces, hharm, hweyl, hwharm⟩ :=
    exists_tendsto_orbitDist_averages_of_isLogMeanEquicontinuous hT hlog x y
  have hlog_eq := orbitLogMeanDist_eq_of_tendsto hharm
  exact ⟨(orbitBesicovitchDist_eq_of_tendsto hces).trans hlog_eq.symm,
    (orbitWeylMeanDist_eq_of_tendsto hweyl).trans hlog_eq.symm,
    (orbitWeylLogMeanDist_eq_of_tendsto hwharm).trans hlog_eq.symm⟩

/-- On a compact metric space, every continuous logarithmically mean equicontinuous map `T : X → X`
is mean equicontinuous. -/
theorem IsLogMeanEquicontinuous.isMeanEquicontinuous {T : X → X} (hT : Continuous T)
    (hlog : IsLogMeanEquicontinuous T) : IsMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := hlog ε hε
    ⟨δ, hδ, fun x y hxy ↦ (orbitDists_eq_of_isLogMeanEquicontinuous hT hlog x y).1.trans_lt
      (hδ_eq x y hxy)⟩

/-- On a compact metric space, every continuous logarithmically mean equicontinuous map `T : X → X`
is Weyl mean equicontinuous. -/
theorem IsLogMeanEquicontinuous.isWeylMeanEquicontinuous {T : X → X} (hT : Continuous T)
    (hlog : IsLogMeanEquicontinuous T) : IsWeylMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := hlog ε hε
    ⟨δ, hδ, fun x y hxy ↦ (orbitDists_eq_of_isLogMeanEquicontinuous hT hlog x y).2.1.trans_lt
      (hδ_eq x y hxy)⟩

/-- On a compact metric space, every continuous logarithmically mean equicontinuous map `T : X → X`
is Weyl logarithmically mean equicontinuous. -/
theorem IsLogMeanEquicontinuous.isWeylLogMeanEquicontinuous {T : X → X} (hT : Continuous T)
    (hlog : IsLogMeanEquicontinuous T) : IsWeylLogMeanEquicontinuous T :=
  fun ε hε ↦ let ⟨δ, hδ, hδ_eq⟩ := hlog ε hε
    ⟨δ, hδ, fun x y hxy ↦ (orbitDists_eq_of_isLogMeanEquicontinuous hT hlog x y).2.2.trans_lt
      (hδ_eq x y hxy)⟩

/-- A continuous self-map `T : X → X` on a compact metric space is logarithmically mean
equicontinuous if and only if it is mean equicontinuous. -/
theorem isLogMeanEquicontinuous_iff_isMeanEquicontinuous {T : X → X} (hT : Continuous T) :
    IsLogMeanEquicontinuous T ↔ IsMeanEquicontinuous T :=
  ⟨fun hlog ↦ hlog.isMeanEquicontinuous hT, fun hmeq ↦ hmeq.isLogMeanEquicontinuous⟩

/-- A continuous self-map `T : X → X` on a compact metric space is Weyl mean equicontinuous if and
only if it is mean equicontinuous. -/
theorem isWeylMeanEquicontinuous_iff_isMeanEquicontinuous {T : X → X} (hT : Continuous T) :
    IsWeylMeanEquicontinuous T ↔ IsMeanEquicontinuous T :=
  ⟨fun hw ↦ hw.isMeanEquicontinuous,
    fun hm ↦ hm.isLogMeanEquicontinuous.isWeylMeanEquicontinuous hT⟩

/-- A continuous self-map `T : X → X` on a compact metric space is logarithmically mean
equicontinuous if and only if it is Weyl logarithmically mean equicontinuous. -/
theorem isLogMeanEquicontinuous_iff_isWeylLogMeanEquicontinuous {T : X → X} (hT : Continuous T) :
    IsLogMeanEquicontinuous T ↔ IsWeylLogMeanEquicontinuous T :=
  ⟨fun hlog ↦ hlog.isWeylLogMeanEquicontinuous hT, fun hwlog ↦ hwlog.isLogMeanEquicontinuous⟩

/-- Four-way equivalence across mean equicontinuity, logarithmic mean equicontinuity, Weyl mean
equicontinuity, and Weyl logarithmic mean equicontinuity for a continuous map `T : X → X` on a
compact metric space `X`. -/
theorem meanEquicontinuous_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [IsMeanEquicontinuous T,
        IsLogMeanEquicontinuous T,
        IsWeylMeanEquicontinuous T,
        IsWeylLogMeanEquicontinuous T] := by
  tfae_have 1 → 2 := fun h ↦ h.isLogMeanEquicontinuous
  tfae_have 2 → 3 := fun h ↦ h.isWeylMeanEquicontinuous hT
  tfae_have 3 → 4 := fun h ↦ h.isWeylLogMeanEquicontinuous
  tfae_have 4 → 2 := fun h ↦ h.isLogMeanEquicontinuous
  tfae_have 2 → 1 := fun h ↦ h.isMeanEquicontinuous hT
  tfae_finish

end MainEquivalences

/-! ### 6. Minimal Dichotomies and Sensitivity Equivalence -/

section MinimalDichotomies

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma equicontinuous_or_sensitive_of_forall_dense_orbit {T : X → X} (hT : Continuous T)
    (hmin : ∀ x : X, Dense (Set.range fun n : ℕ ↦ T^[n] x)) {d : X → X → ℝ}
    (hcomm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hiter : ∀ (m : ℕ) (x y : X), d (T^[m] x) (T^[m] y) = d x y) :
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → d x y < ε) ∨
      (∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ y : X, dist x y < δ ∧ ε ≤ d x y) := by
  rw [or_iff_not_imp_right]
  intro hnsens ε hε
  push Not at hnsens
  obtain ⟨x₀, δ₀, hδ₀, hball₀⟩ := hnsens (ε / 2) (half_pos hε)
  let c : ℕ → Set X := fun m ↦ (T^[m]) ⁻¹' Metric.ball x₀ δ₀
  have hc_open : ∀ m : ℕ, IsOpen (c m) := fun m ↦ Metric.isOpen_ball.preimage (hT.iterate m)
  have hc_cover : (Set.univ : Set X) ⊆ ⋃ m : ℕ, c m := fun x _ ↦ by
    obtain ⟨_, hx_ball, m, rfl⟩ := (hmin x).inter_open_nonempty
      (Metric.ball x₀ δ₀) Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hδ₀⟩
    exact Set.mem_iUnion.mpr ⟨m, hx_ball⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cover
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨m, hm⟩ := hleb x (Set.mem_univ x)
  have hx_mem : T^[m] x ∈ Metric.ball x₀ δ₀ := hm (Metric.mem_ball_self hδ)
  have hy_mem : T^[m] y ∈ Metric.ball x₀ δ₀ := hm (by rwa [Metric.mem_ball, dist_comm])
  rw [Metric.mem_ball, dist_comm] at hx_mem hy_mem
  calc d x y
      = d (T^[m] x) (T^[m] y) := (hiter m x y).symm
    _ ≤ d (T^[m] x) x₀ + d x₀ (T^[m] y) := htri (T^[m] x) x₀ (T^[m] y)
    _ = d x₀ (T^[m] x) + d x₀ (T^[m] y) := by rw [hcomm (T^[m] x) x₀]
    _ < ε / 2 + ε / 2 := add_lt_add (hball₀ (T^[m] x) hx_mem) (hball₀ (T^[m] y) hy_mem)
    _ = ε := add_halves ε

/-- On a compact metric space, any continuous map `T : X → X` whose forward orbits are all dense in
`X` is either mean equicontinuous or mean sensitive. -/
theorem isMeanEquicontinuous_or_isMeanSensitive_of_forall_dense_orbit {T : X → X}
    (hT : Continuous T) (hmin : ∀ x : X, Dense (Set.range fun n : ℕ ↦ T^[n] x)) :
    IsMeanEquicontinuous T ∨ IsMeanSensitive T :=
  equicontinuous_or_sensitive_of_forall_dense_orbit hT hmin
    (orbitBesicovitchDist_comm T) (orbitBesicovitchDist_triangle T)
    (orbitBesicovitchDist_iterate T)

/-- Every minimal continuous dynamical system `(X, T)` on a compact metric space (`IsMinimalSubset T
Set.univ`) is either mean equicontinuous or mean sensitive. -/
theorem IsMinimalSubset.isMeanEquicontinuous_or_isMeanSensitive {T : X → X} (hT : Continuous T)
    (hmin : IsMinimalSubset T (Set.univ : Set X)) :
    IsMeanEquicontinuous T ∨ IsMeanSensitive T :=
  isMeanEquicontinuous_or_isMeanSensitive_of_forall_dense_orbit hT
    ((isMinimalSubset_univ_iff hT).mp hmin).2

/-- On a compact metric space, any continuous map `T : X → X` whose forward orbits are all dense in
`X` is either logarithmically mean equicontinuous or logarithmically mean sensitive. -/
theorem isLogMeanEquicontinuous_or_isLogMeanSensitive_of_forall_dense_orbit {T : X → X}
    (hT : Continuous T) (hmin : ∀ x : X, Dense (Set.range fun n : ℕ ↦ T^[n] x)) :
    IsLogMeanEquicontinuous T ∨ IsLogMeanSensitive T :=
  equicontinuous_or_sensitive_of_forall_dense_orbit hT hmin
    (orbitLogMeanDist_comm T) (orbitLogMeanDist_triangle T) (orbitLogMeanDist_iterate T)

/-- Every minimal continuous dynamical system `(X, T)` on a compact metric space (`IsMinimalSubset T
Set.univ`) is either logarithmically mean equicontinuous or logarithmically mean sensitive. -/
theorem IsMinimalSubset.isLogMeanEquicontinuous_or_isLogMeanSensitive {T : X → X}
    (hT : Continuous T) (hmin : IsMinimalSubset T (Set.univ : Set X)) :
    IsLogMeanEquicontinuous T ∨ IsLogMeanSensitive T :=
  isLogMeanEquicontinuous_or_isLogMeanSensitive_of_forall_dense_orbit hT
    ((isMinimalSubset_univ_iff hT).mp hmin).2

/-- On a compact metric space, for any continuous map `T : X → X` whose forward orbits are all dense
in `X`, logarithmic mean sensitivity is equivalent to mean sensitivity. -/
theorem isLogMeanSensitive_iff_isMeanSensitive_of_forall_dense_orbit {T : X → X}
    (hT : Continuous T) (hmin : ∀ x : X, Dense (Set.range fun n : ℕ ↦ T^[n] x)) :
    IsLogMeanSensitive T ↔ IsMeanSensitive T := by
  refine ⟨fun hlog ↦ hlog.isMeanSensitive, fun hmean ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩
  · rcases isLogMeanEquicontinuous_or_isLogMeanSensitive_of_forall_dense_orbit hT hmin with
      hlmeq | hlsens
    · exact False.elim ((hlmeq.isMeanEquicontinuous hT).not_isMeanSensitive hmean)
    · exact hlsens

/-- For any minimal continuous dynamical system `(X, T)` on a compact metric space
(`IsMinimalSubset T Set.univ`), logarithmic mean sensitivity is equivalent to mean sensitivity. -/
theorem IsMinimalSubset.isLogMeanSensitive_iff_isMeanSensitive {T : X → X} (hT : Continuous T)
    (hmin : IsMinimalSubset T (Set.univ : Set X)) :
    IsLogMeanSensitive T ↔ IsMeanSensitive T :=
  isLogMeanSensitive_iff_isMeanSensitive_of_forall_dense_orbit hT
    ((isMinimalSubset_univ_iff hT).mp hmin).2

end MinimalDichotomies

/-! ### 7. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

private lemma nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

/-- For any irrational real number `a : ℝ`, left rotation `((↑a : AddCircle (1 : ℝ)) + ·)` on the
nontrivial compact metric circle `AddCircle (1 : ℝ)` is minimal, topologically equicontinuous, mean
equicontinuous, logarithmically mean equicontinuous, Weyl mean equicontinuous, and Weyl
logarithmically mean equicontinuous, and is neither mean sensitive nor logarithmically mean
sensitive. -/
theorem isMeanEquicontinuous_addCircle_irrational_add_left {a : ℝ} (ha : Irrational a) :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      Continuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      IsMinimalSubset ((↑a : AddCircle (1 : ℝ)) + ·) (Set.univ : Set (AddCircle (1 : ℝ))) ∧
      IsTopEquicontinuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      IsMeanEquicontinuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      IsLogMeanEquicontinuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      IsWeylMeanEquicontinuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      IsWeylLogMeanEquicontinuous ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      ¬ IsMeanSensitive ((↑a : AddCircle (1 : ℝ)) + ·) ∧
      ¬ IsLogMeanSensitive ((↑a : AddCircle (1 : ℝ)) + ·) := by
  let α : AddCircle (1 : ℝ) := ↑a
  have hord : addOrderOf α = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]; exact ha
  have hmin : IsMinimalSubset (α + ·) (Set.univ : Set (AddCircle (1 : ℝ))) :=
    (AddCircle.isStrictlyErgodic_add_left_iff.mpr hord).isMinimalSubset_univ
  have hiso : Isometry (α + ·) := Isometry.of_dist_eq fun x y ↦ dist_add_left α x y
  have htop : IsTopEquicontinuous (α + ·) := Isometry.isTopEquicontinuous hiso
  have hwmeq : IsWeylMeanEquicontinuous (α + ·) := htop.isWeylMeanEquicontinuous
  have hmeq : IsMeanEquicontinuous (α + ·) := hwmeq.isMeanEquicontinuous
  have hlmeq : IsLogMeanEquicontinuous (α + ·) := hmeq.isLogMeanEquicontinuous
  have hwlmeq : IsWeylLogMeanEquicontinuous (α + ·) := hwmeq.isWeylLogMeanEquicontinuous
  have : Nonempty (AddCircle (1 : ℝ)) := ⟨0⟩
  exact ⟨nontrivial_addCircle_one, continuous_const_add α, hmin, htop, hmeq, hlmeq, hwmeq,
    hwlmeq, hmeq.not_isMeanSensitive, hlmeq.not_isLogMeanSensitive⟩

section CantorShiftWitness

attribute [local instance] PiNat.metricSpace

/-- On the nontrivial compact Cantor space `ℕ → Bool` equipped with `PiNat.metricSpace`, the
one-sided shift `PiNat.shift` is continuous, logarithmically mean sensitive, and mean sensitive, and
is neither logarithmically mean equicontinuous nor mean equicontinuous. -/
theorem isLogMeanSensitive_shift_cantor :
    Nontrivial (ℕ → Bool) ∧
      CompactSpace (ℕ → Bool) ∧
      Continuous (PiNat.shift : (ℕ → Bool) → ℕ → Bool) ∧
      IsLogMeanSensitive (PiNat.shift : (ℕ → Bool) → ℕ → Bool) ∧
      IsMeanSensitive (PiNat.shift : (ℕ → Bool) → ℕ → Bool) ∧
      ¬ IsLogMeanEquicontinuous (PiNat.shift : (ℕ → Bool) → ℕ → Bool) ∧
      ¬ IsMeanEquicontinuous (PiNat.shift : (ℕ → Bool) → ℕ → Bool) := by
  have hlsens : IsLogMeanSensitive (PiNat.shift : (ℕ → Bool) → ℕ → Bool) := by
    refine ⟨1, zero_lt_one, fun x δ hδ ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    let y : ℕ → Bool := fun k ↦ if k < N then x k else !x k
    have hy_cyl : y ∈ PiNat.cylinder x N :=
      PiNat.mem_cylinder_iff.mpr fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
    have hxy : dist x y < δ := by
      rw [dist_comm]; exact (PiNat.mem_cylinder_iff_dist_le.mp hy_cyl).trans_lt hN
    have hdist_one : ∀ k : ℕ, N ≤ k →
        dist (PiNat.shift^[k] x) (PiNat.shift^[k] y) = 1 := fun k hk ↦ by
      have h0 : (PiNat.shift^[k] x) 0 ≠ (PiNat.shift^[k] y) 0 := by
        rw [PiNat.shift_iterate_apply, PiNat.shift_iterate_apply, zero_add]
        dsimp only [y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]
        cases x k <;> decide
      have hne : PiNat.shift^[k] x ≠ PiNat.shift^[k] y := fun heq ↦ h0 (congr_fun heq 0)
      have hfd : PiNat.firstDiff (PiNat.shift^[k] x) (PiNat.shift^[k] y) = 0 :=
        Nat.eq_zero_of_not_pos fun hpos ↦ h0 (PiNat.apply_eq_of_lt_firstDiff hpos)
      rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]
    let u : ℕ → ℝ := fun k ↦ if k < N then 0 else 1
    have hu_le : ∀ k : ℕ, u k ≤ dist (PiNat.shift^[k] x) (PiNat.shift^[k] y) := fun k ↦ by
      dsimp only [u]
      split_ifs with hk
      · exact dist_nonneg
      · exact (hdist_one k (not_lt.mp hk)).symm.le
    have hu_ces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, u k) atTop (𝓝 1) := by
      have hlim : Tendsto (fun n : ℕ ↦ 1 - (N : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hnN : N ≤ n := (le_max_left N 1).trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
      have hsum : ∑ k ∈ Finset.range n, u k = ((n - N : ℕ) : ℝ) := by
        rw [← Finset.sum_range_add_sum_Ico _ hnN]
        have h1 : ∑ k ∈ Finset.range N, u k = 0 := Finset.sum_eq_zero fun k hk ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h
        have h2 : ∑ k ∈ Finset.Ico N n, u k = ((n - N : ℕ) : ℝ) := by
          calc ∑ k ∈ Finset.Ico N n, u k
              = ∑ _k ∈ Finset.Ico N n, (1 : ℝ) := Finset.sum_congr rfl fun k hk ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hk).1)
            _ = ((n - N : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [h1, h2, zero_add]
      rw [hsum, Nat.cast_sub hnN]
      field_simp [hn_pos.ne']
    have hu_harm : Tendsto (harmonicAverage u) atTop (𝓝 1) :=
      tendsto_harmonicAverage_of_tendsto_cesaro hu_ces
    have h1_le : 1 ≤ orbitLogMeanDist PiNat.shift x y := by
      rw [← hu_harm.limsup_eq, orbitLogMeanDist_eq_limsup]
      exact limsup_le_limsup (Eventually.of_forall fun n ↦ harmonicAverage_mono hu_le n)
        hu_harm.isCoboundedUnder_le
        (isBoundedUnder_le_harmonicAverage
          (dist_seq_isBounded_of_bounded (fun k ↦ PiNat.shift^[k] x) (fun k ↦ PiNat.shift^[k] y)))
    exact ⟨y, hxy, h1_le⟩
  have hmsens : IsMeanSensitive (PiNat.shift : (ℕ → Bool) → ℕ → Bool) := hlsens.isMeanSensitive
  exact ⟨inferInstance, inferInstance, PiNat.continuous_shift, hlsens, hmsens,
    hlsens.not_isLogMeanEquicontinuous, hmsens.not_isMeanEquicontinuous⟩

end CantorShiftWitness

/-- There exists a `[Nontrivial]` minimal continuous topological dynamical system on a compact
metric space that is mean, logarithmically mean, Weyl mean, and Weyl logarithmically mean
equicontinuous (and neither mean sensitive nor logarithmically mean sensitive). -/
theorem exists_nontrivial_minimal_isLogMeanEquicontinuous :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X) (T : X → X),
      Continuous T ∧ IsMinimalSubset T Set.univ ∧
        IsMeanEquicontinuous T ∧ IsLogMeanEquicontinuous T ∧
        IsWeylMeanEquicontinuous T ∧ IsWeylLogMeanEquicontinuous T ∧
        ¬ IsMeanSensitive T ∧ ¬ IsLogMeanSensitive T := by
  obtain ⟨hnt, hcont, hmin, _, hmeq, hlmeq, hwmeq, hwlmeq, hnms, hnlms⟩ :=
    isMeanEquicontinuous_addCircle_irrational_add_left irrational_sqrt_two
  exact ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, hnt,
    ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·), hcont, hmin, hmeq, hlmeq, hwmeq, hwlmeq,
    hnms, hnlms⟩

/-- There exists a `[Nontrivial]` continuous topological dynamical system on a compact metric space
that is both logarithmically mean sensitive and mean sensitive (and neither logarithmically mean
equicontinuous nor mean equicontinuous). -/
theorem exists_nontrivial_isLogMeanSensitive :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X) (T : X → X),
      Continuous T ∧ IsLogMeanSensitive T ∧ IsMeanSensitive T ∧
        ¬ IsLogMeanEquicontinuous T ∧ ¬ IsMeanEquicontinuous T := by
  obtain ⟨hnt, hcomp, hcont, hlsens, hmsens, hnlmeq, hnmeq⟩ := isLogMeanSensitive_shift_cantor
  exact ⟨ℕ → Bool, PiNat.metricSpace, hcomp, hnt, PiNat.shift, hcont, hlsens, hmsens,
    hnlmeq, hnmeq⟩

end ConcreteWitnesses

end Papers.arxiv_2502_04610

end
