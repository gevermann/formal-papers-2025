module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Coagulation.Basic
public import Mathlib.Probability.Kernel.Defs

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measure-Valued Weak Solutions, Moments, and Continuity for the Smoluchowski Equation

This module formalizes the foundational measure-theoretic framework of Nicolas Fournier,
*On gelation for the Smoluchowski equation* (`arXiv:2501.03867v1`): measurable symmetric
coagulation kernels on $(0, \infty)^2$, bounded nonnegative measurable test functions and their
second-difference operator $\Delta_\psi(x, y) = \psi(x + y) - \psi(x) - \psi(y)$, measure-valued
weak solutions $(f_t)_{t \ge 0}$ to the Smoluchowski coagulation equation, moments $M_k(f)$ and
monotonicity of total mass $M_1(f_t) \le M_1(f_0)$, automatic $\sigma$-finiteness and
$s$-finiteness of the time-indexed kernel under finite initial mass, and time-continuity of tested
integrals $t \mapsto \int_{(0, \infty)} \psi(x) \, f_t(dx)$.

## Main declarations

* `Papers.«arxiv-2501.03867».IsMeasurableSymmKernel`: Borel-measurable, nonnegative, symmetric
  kernels on $(0, \infty)^2$, bridged from `Coagulation.IsSymmetricKernel`.
* `Papers.«arxiv-2501.03867».testDiff`, `Papers.«arxiv-2501.03867».IsBoundedNonnegTestFun`: the
  coagulation second-difference operator $\Delta_\psi(x, y) = \psi(x + y) - \psi(x) - \psi(y)$,
  truncation estimates for $x \mapsto x \wedge a$, and bounded nonnegative measurable test
  functions on $(0, \infty)$.
* `Papers.«arxiv-2501.03867».IsWeakSolution`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.integral_eq`: measure-valued weak solutions to the
  Smoluchowski equation and the real-valued weak identity for test functions with finite initial
  integral.
* `Papers.«arxiv-2501.03867».moment`, `Papers.«arxiv-2501.03867».IsWeakSolution.moment_one_le`:
  real-order moments $M_k(\mu) = \int_{(0, \infty)} x^k \, \mu(dx)$ and mass non-increase
  $M_1(f_t) \le M_1(f_0)$.
* `Papers.«arxiv-2501.03867».sigmaFinite_of_moment_one_lt_top`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.sigmaFinite`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.isSFiniteKernel`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.integrableOn_collision`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.continuousOn_integral`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.continuousOn_integral_of_moment_one_lt_top`: automatic
  `SigmaFinite` and `ProbabilityTheory.IsSFiniteKernel` structure, collision-rate integrability,
  and continuity on $[0, \infty)$ of $t \mapsto \int_{(0, \infty)} \psi(x) \, f_t(dx)$.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Standing kernel assumption (lines 140–141): `IsMeasurableSymmKernel`,
    `isMeasurableSymmKernel_of_isSymmetricKernel`.
  * `\label{dwe}`, `\label{cond}`, `\label{we}` (lines 144–163): `testDiff`,
    `IsBoundedNonnegTestFun`, `IsWeakSolution`, `IsWeakSolution.integral_eq`,
    `IsWeakSolution.continuousOn_integral`,
    `IsWeakSolution.continuousOn_integral_of_moment_one_lt_top`.
  * `\label{tr}` (lines 176–190): `moment`, `IsWeakSolution.moment_one_le`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Coagulation Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Measurable Symmetric Kernels on $(0, \infty)^2$ -/

private lemma measurable_indicator_of_measurable_subtype {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Zero β] {s : Set α} (hs : MeasurableSet s)
    {g : α → β} (hg : Measurable (fun x : s ↦ g x)) :
    Measurable (s.indicator g) := by
  classical
  intro t ht
  have hpre : s.indicator g ⁻¹' t =
      Subtype.val '' ((fun x : s ↦ g x) ⁻¹' t) ∪ if (0 : β) ∈ t then sᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hg ht)).union ?_
  split_ifs
  · exact hs.compl
  · exact MeasurableSet.empty

section Kernel

/-- A binary kernel $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is measurable, nonnegative,
and symmetric on $(0, \infty)^2$ if its restriction to $(0, \infty) \times (0, \infty)$ is Borel
measurable and $0 \le K(x, y) = K(y, x)$ for all $x, y > 0$. -/
def IsMeasurableSymmKernel (K : ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2) ∧
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 ≤ K x y) ∧
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y = K y x)

/-- Definitional unfolding of `IsMeasurableSymmKernel`. -/
lemma isMeasurableSymmKernel_def (K : ℝ → ℝ → ℝ) :
    IsMeasurableSymmKernel K ↔
      Measurable (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2) ∧
        (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 ≤ K x y) ∧
        (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y = K y x) := Iff.rfl

@[simp, grind =]
lemma isMeasurableSymmKernel_iff {K : ℝ → ℝ → ℝ} :
    IsMeasurableSymmKernel K ↔
      Measurable (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2) ∧
        (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 ≤ K x y) ∧
        (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y = K y x) := Iff.rfl

/-- Borel measurability of $K$ restricted to $(0, \infty) \times (0, \infty)$. -/
lemma IsMeasurableSymmKernel.measurable_restrict {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K) :
    Measurable (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2) := hK.1

/-- Pointwise nonnegativity $0 \le K(x, y)$ on $(0, \infty)^2$. -/
lemma IsMeasurableSymmKernel.nonneg {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ K x y := hK.2.1 hx hy

/-- Pointwise symmetry $K(x, y) = K(y, x)$ on $(0, \infty)^2$. -/
lemma IsMeasurableSymmKernel.symm {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : K x y = K y x := hK.2.2 hx hy

/-- Borel measurability on $\mathbb{R}^2$ of the zero-extended indicator of $K$ outside
$(0, \infty) \times (0, \infty)$. -/
theorem IsMeasurableSymmKernel.measurable_indicator {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) :
    Measurable (fun p : ℝ × ℝ ↦ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p) := by
  refine measurable_indicator_of_measurable_subtype (measurableSet_Ioi.prod measurableSet_Ioi) ?_
  have hpair : Measurable (fun q : ↑(Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦
      ((⟨q.1.1, q.2.1⟩ : Ioi (0 : ℝ)), (⟨q.1.2, q.2.2⟩ : Ioi (0 : ℝ)))) :=
    (measurable_subtype_coe.fst.subtype_mk).prodMk (measurable_subtype_coe.snd.subtype_mk)
  exact hK.measurable_restrict.comp hpair

/-- Measurability of the left slice $x \mapsto K(x, y)$ on $(0, \infty)$ for fixed $y > 0$. -/
lemma IsMeasurableSymmKernel.measurable_left_restrict {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) {y : ℝ} (hy : 0 < y) :
    Measurable (fun x : Ioi (0 : ℝ) ↦ K x y) :=
  hK.measurable_restrict.comp
    (measurable_id.prodMk (measurable_const (a := (⟨y, hy⟩ : Ioi (0 : ℝ)))))

/-- Measurability of the right slice $y \mapsto K(x, y)$ on $(0, \infty)$ for fixed $x > 0$. -/
lemma IsMeasurableSymmKernel.measurable_right_restrict {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) {x : ℝ} (hx : 0 < x) :
    Measurable (fun y : Ioi (0 : ℝ) ↦ K x y) :=
  hK.measurable_restrict.comp
    ((measurable_const (a := (⟨x, hx⟩ : Ioi (0 : ℝ)))).prodMk measurable_id)

/-- Measurability on $\mathbb{R}$ of the indicator left slice
$x \mapsto \mathbf{1}_{(0, \infty)}(x) K(x, y)$ for fixed $y > 0$. -/
lemma IsMeasurableSymmKernel.measurable_indicator_left {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) {y : ℝ} (hy : 0 < y) :
    Measurable ((Ioi (0 : ℝ)).indicator (fun x ↦ K x y)) :=
  measurable_indicator_of_measurable_subtype measurableSet_Ioi (hK.measurable_left_restrict hy)

/-- Measurability on $\mathbb{R}$ of the indicator right slice
$y \mapsto \mathbf{1}_{(0, \infty)}(y) K(x, y)$ for fixed $x > 0$. -/
lemma IsMeasurableSymmKernel.measurable_indicator_right {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) {x : ℝ} (hx : 0 < x) :
    Measurable ((Ioi (0 : ℝ)).indicator (fun y ↦ K x y)) :=
  measurable_indicator_of_measurable_subtype measurableSet_Ioi (hK.measurable_right_restrict hx)

/-- Every globally Borel-measurable symmetric kernel `Coagulation.IsSymmetricKernel K` satisfies
`IsMeasurableSymmKernel K` upon restriction to $(0, \infty)^2$. -/
theorem isMeasurableSymmKernel_of_isSymmetricKernel {K : ℝ → ℝ → ℝ}
    (hK : Coagulation.IsSymmetricKernel K) :
    IsMeasurableSymmKernel K :=
  ⟨hK.measurable_uncurry.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)),
    fun _ _ hx hy ↦ hK.nonneg hx hy,
    fun _ _ hx hy ↦ hK.symm hx hy⟩

end Kernel

/-! ### Section 2: Test Functions and Second-Difference Operator -/

section TestFunctions

/-- Coagulation second-difference operator $\Delta_\psi(x, y) = \psi(x + y) - \psi(x) - \psi(y)$. -/
def testDiff (ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ψ (x + y) - ψ x - ψ y

/-- Definitional unfolding of `testDiff`. -/
lemma testDiff_def (ψ : ℝ → ℝ) :
    testDiff ψ = fun x y ↦ ψ (x + y) - ψ x - ψ y := rfl

@[simp, grind =]
lemma testDiff_apply (ψ : ℝ → ℝ) (x y : ℝ) :
    testDiff ψ x y = ψ (x + y) - ψ x - ψ y := rfl

/-- Symmetry $\Delta_\psi(x, y) = \Delta_\psi(y, x)$ of the second-difference operator. -/
lemma testDiff_comm (ψ : ℝ → ℝ) (x y : ℝ) :
    testDiff ψ x y = testDiff ψ y x := by
  simp only [testDiff_apply, add_comm x y]
  ring

/-- For the truncated linear function $\psi_a(u) = u \wedge a$ with $a \ge 0$, the second
difference $\Delta_{\psi_a}(x, y)$ vanishes whenever $x, y \ge 0$ and $x + y \le a$. -/
lemma testDiff_min_eq_zero {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ a) :
    testDiff (fun u ↦ min u a) x y = 0 := by
  rw [testDiff_apply, min_eq_left hxy, min_eq_left (by linarith), min_eq_left (by linarith)]
  ring

/-- For $\psi_a(u) = u \wedge a$ with $x, y, a \ge 0$, the second difference satisfies
$\Delta_{\psi_a}(x, y) \le 0$. -/
lemma testDiff_min_nonpos {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    testDiff (fun u ↦ min u a) x y ≤ 0 := by
  rw [testDiff_apply]
  rcases le_total (x + y) a with hxy | hxy
  · rw [min_eq_left hxy, min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right hxy]
    rcases le_total x a with hxa | hxa
    · rcases le_total y a with hya | hya
      · rw [min_eq_left hxa, min_eq_left hya]; linarith
      · rw [min_eq_left hxa, min_eq_right hya]; linarith
    · rw [min_eq_right hxa]
      have hmin_y : 0 ≤ min y a := le_min hy ha
      linarith

/-- For $\psi_a(u) = u \wedge a$ with $a \ge 0$, if $x \ge a$ and $y \ge a$, then
$\Delta_{\psi_a}(x, y) = -a$. -/
lemma testDiff_min_eq_neg {a x y : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hy : a ≤ y) :
    testDiff (fun u ↦ min u a) x y = -a := by
  rw [testDiff_apply, min_eq_right (by linarith), min_eq_right hx, min_eq_right hy]
  ring

/-- Uniform envelope bound $\lvert \Delta_{\psi_a}(x, y) \rvert \le x \wedge y$ for
$\psi_a(u) = u \wedge a$ when $x, y, a \ge 0$. -/
lemma abs_testDiff_min_le_min {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    |testDiff (fun u ↦ min u a) x y| ≤ min x y := by
  rw [abs_of_nonpos (testDiff_min_nonpos hx hy ha), testDiff_apply]
  have h1 : min x a ≤ min (x + y) a := min_le_min_right a (by linarith)
  have h2 : min y a ≤ min (x + y) a := min_le_min_right a (by linarith)
  have hx' : min x a ≤ x := min_le_left x a
  have hy' : min y a ≤ y := min_le_left y a
  exact le_min (by linarith) (by linarith)

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ is an admissible bounded nonnegative test function
on $(0, \infty)$ if its restriction to $(0, \infty)$ is Borel measurable, nonnegative on
$(0, \infty)$, and bounded above on $(0, \infty)$. -/
def IsBoundedNonnegTestFun (ψ : ℝ → ℝ) : Prop :=
  Measurable (fun x : Ioi (0 : ℝ) ↦ ψ x) ∧
    (∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ ψ x) ∧
    ∃ C : ℝ, ∀ ⦃x : ℝ⦄, 0 < x → ψ x ≤ C

/-- Definitional unfolding of `IsBoundedNonnegTestFun`. -/
lemma isBoundedNonnegTestFun_def (ψ : ℝ → ℝ) :
    IsBoundedNonnegTestFun ψ ↔
      Measurable (fun x : Ioi (0 : ℝ) ↦ ψ x) ∧
        (∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ ψ x) ∧
        ∃ C : ℝ, ∀ ⦃x : ℝ⦄, 0 < x → ψ x ≤ C := Iff.rfl

@[simp, grind =]
lemma isBoundedNonnegTestFun_iff {ψ : ℝ → ℝ} :
    IsBoundedNonnegTestFun ψ ↔
      Measurable (fun x : Ioi (0 : ℝ) ↦ ψ x) ∧
        (∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ ψ x) ∧
        ∃ C : ℝ, ∀ ⦃x : ℝ⦄, 0 < x → ψ x ≤ C := Iff.rfl

/-- Borel measurability of $\psi$ restricted to $(0, \infty)$. -/
lemma IsBoundedNonnegTestFun.measurable_restrict {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) :
    Measurable (fun x : Ioi (0 : ℝ) ↦ ψ x) := hψ.1

/-- Pointwise nonnegativity $0 \le \psi(x)$ on $(0, \infty)$. -/
lemma IsBoundedNonnegTestFun.nonneg {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    {x : ℝ} (hx : 0 < x) : 0 ≤ ψ x := hψ.2.1 hx

/-- Existence of a uniform upper bound for $\psi$ on $(0, \infty)$. -/
lemma IsBoundedNonnegTestFun.exists_bound {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) :
    ∃ C : ℝ, ∀ ⦃x : ℝ⦄, 0 < x → ψ x ≤ C := hψ.2.2

/-- Borel measurability on $\mathbb{R}$ of the zero-extended indicator
$\mathbf{1}_{(0, \infty)} \psi$. -/
lemma IsBoundedNonnegTestFun.measurable_indicator {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) :
    Measurable ((Ioi (0 : ℝ)).indicator ψ) :=
  measurable_indicator_of_measurable_subtype measurableSet_Ioi hψ.measurable_restrict

/-- Existence of a nonnegative uniform bound on $\lvert \Delta_\psi(x, y) \rvert$ over
$(0, \infty)^2$ for any `IsBoundedNonnegTestFun ψ`. -/
lemma IsBoundedNonnegTestFun.exists_abs_testDiff_le {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) :
    ∃ B ≥ 0, ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → |testDiff ψ x y| ≤ B := by
  obtain ⟨C, hC⟩ := hψ.exists_bound
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine ⟨2 * max C 0, by positivity, fun x y hx hy ↦ ?_⟩
  have hxy : 0 < x + y := add_pos hx hy
  have h1 : 0 ≤ ψ (x + y) := hψ.nonneg hxy
  have h2 : ψ (x + y) ≤ max C 0 := (hC hxy).trans (le_max_left C 0)
  have h3 : 0 ≤ ψ x := hψ.nonneg hx
  have h4 : ψ x ≤ max C 0 := (hC hx).trans (le_max_left C 0)
  have h5 : 0 ≤ ψ y := hψ.nonneg hy
  have h6 : ψ y ≤ max C 0 := (hC hy).trans (le_max_left C 0)
  rw [testDiff_apply, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Any globally measurable function $\psi : \mathbb{R} \to \mathbb{R}$ that is nonnegative and
bounded above on $(0, \infty)$ satisfies `IsBoundedNonnegTestFun`. -/
lemma isBoundedNonnegTestFun_of_measurable {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ ψ x) (C : ℝ) (hψ_le : ∀ ⦃x : ℝ⦄, 0 < x → ψ x ≤ C) :
    IsBoundedNonnegTestFun ψ :=
  ⟨hψ_meas.comp measurable_subtype_coe, hψ_nonneg, C, hψ_le⟩

/-- For $a \ge 0$, the truncated mass function $x \mapsto x \wedge a$ satisfies
`IsBoundedNonnegTestFun`. -/
lemma isBoundedNonnegTestFun_min {a : ℝ} (ha : 0 ≤ a) :
    IsBoundedNonnegTestFun (fun x ↦ min x a) :=
  ⟨measurable_subtype_coe.min measurable_const, fun _ hx ↦ le_min hx.le ha,
    a, fun _ _ ↦ min_le_right _ _⟩

/-- For any measurable set $s \subseteq \mathbb{R}$, its indicator $\mathbf{1}_s$ satisfies
`IsBoundedNonnegTestFun`. -/
lemma isBoundedNonnegTestFun_indicator_one {s : Set ℝ} (hs : MeasurableSet s) :
    IsBoundedNonnegTestFun (s.indicator 1) :=
  ⟨(measurable_const.indicator hs).comp measurable_subtype_coe,
    fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    1, fun x _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩

/-- Truncating a measurable function on $(0, \infty)$ by a measurable set $s$ on which it lies in
$[0, C]$ ($C \ge 0$) produces an admissible test function `IsBoundedNonnegTestFun (s.indicator ψ)`.
-/
lemma isBoundedNonnegTestFun_indicator {s : Set ℝ} {ψ : ℝ → ℝ} (hs : MeasurableSet s)
    (hψ_meas : Measurable (fun x : Ioi (0 : ℝ) ↦ ψ x))
    (hψ_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → x ∈ s → 0 ≤ ψ x)
    (C : ℝ) (hC : 0 ≤ C) (hψ_le : ∀ ⦃x : ℝ⦄, 0 < x → x ∈ s → ψ x ≤ C) :
    IsBoundedNonnegTestFun (s.indicator ψ) := by
  have hm : (fun x : Ioi (0 : ℝ) ↦ s.indicator ψ x) =
      (Subtype.val ⁻¹' s).indicator (fun x : Ioi (0 : ℝ) ↦ ψ x) := by
    ext x; by_cases hx : (x : ℝ) ∈ s <;> simp [hx]
  refine ⟨hm ▸ hψ_meas.indicator (measurable_subtype_coe hs), fun x hx ↦ ?_, C, fun x hx ↦ ?_⟩
  · by_cases hxs : x ∈ s
    · simp [hxs, hψ_nonneg hx hxs]
    · simp [hxs]
  · by_cases hxs : x ∈ s
    · simp [hxs, hψ_le hx hxs]
    · simp [hxs, hC]

/-- If $\psi$ satisfies `IsBoundedNonnegTestFun ψ` and $\int_{(0, \infty)} \psi \, d\mu < \infty$,
then $\psi$ is Bochner integrable on $(0, \infty)$ with respect to $\mu$. -/
lemma IsBoundedNonnegTestFun.integrableOn_Ioi {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    {μ : Measure ℝ} (hμ : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂μ < ⊤) :
    IntegrableOn ψ (Ioi 0) μ := by
  have haesm : AEStronglyMeasurable ψ (μ.restrict (Ioi 0)) :=
    hψ.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
      (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ x in Ioi 0, ‖ψ x‖ₑ ∂μ = ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal (hψ.nonneg hx)]
  rwa [hcongr]

private lemma setIntegral_Ioi_eq_toReal_setLIntegral {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (μ : Measure ℝ) :
    ∫ x in Ioi 0, ψ x ∂μ = (∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂μ).toReal := by
  have haesm : AEStronglyMeasurable ψ (μ.restrict (Ioi 0)) :=
    hψ.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
      (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)
  have hnn : 0 ≤ᵐ[μ.restrict (Ioi 0)] ψ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hψ.nonneg hx
  exact integral_eq_lintegral_of_nonneg_ae hnn haesm

end TestFunctions

/-! ### Section 3: Measure-Valued Weak Solutions to the Smoluchowski Equation -/

section WeakSolution

/-- A family of Borel measures $(f_t)_{t \ge 0}$ on $\mathbb{R}$ is a weak solution to the
Smoluchowski coagulation equation with kernel $K$ if each $f_t$ ($t \ge 0$) vanishes on
$(-\infty, 0]$, the map $t \mapsto f_t$ is measurable on $[0, \infty)$, the total collision rate is
locally integrable in time on $(0, t]$, and the weak formulation holds in $\overline{\mathbb{R}}$
for every bounded nonnegative measurable test function $\psi$ on $(0, \infty)$ and every $t \ge 0$.
-/
def IsWeakSolution (K : ℝ → ℝ → ℝ) (f : ℝ → Measure ℝ) : Prop :=
  (∀ ⦃t : ℝ⦄, 0 ≤ t → f t (Iic 0) = 0) ∧
  Measurable (fun t : Ici (0 : ℝ) ↦ f t) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t →
    ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (K x y) ∂(f s) ∂(f s) < ⊤) ∧
  (∀ ⦃ψ : ℝ → ℝ⦄, IsBoundedNonnegTestFun ψ → ∀ ⦃t : ℝ⦄, 0 ≤ t →
    ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) : ℝ≥0∞) : EReal) =
      ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) +
        (((1 / 2 : ℝ) * ∫ s in Ioc 0 t,
          ∫ x in Ioi 0, ∫ y in Ioi 0,
            testDiff ψ x y * K x y ∂(f s) ∂(f s)) : EReal))

/-- Definitional unfolding of `IsWeakSolution`. -/
lemma isWeakSolution_def (K : ℝ → ℝ → ℝ) (f : ℝ → Measure ℝ) :
    IsWeakSolution K f ↔
      (∀ ⦃t : ℝ⦄, 0 ≤ t → f t (Iic 0) = 0) ∧
      Measurable (fun t : Ici (0 : ℝ) ↦ f t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          ENNReal.ofReal (K x y) ∂(f s) ∂(f s) < ⊤) ∧
      (∀ ⦃ψ : ℝ → ℝ⦄, IsBoundedNonnegTestFun ψ → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) : ℝ≥0∞) : EReal) =
          ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) +
            (((1 / 2 : ℝ) * ∫ s in Ioc 0 t,
              ∫ x in Ioi 0, ∫ y in Ioi 0,
                testDiff ψ x y * K x y ∂(f s) ∂(f s)) : EReal)) := Iff.rfl

@[simp, grind =]
lemma isWeakSolution_iff {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ} :
    IsWeakSolution K f ↔
      (∀ ⦃t : ℝ⦄, 0 ≤ t → f t (Iic 0) = 0) ∧
      Measurable (fun t : Ici (0 : ℝ) ↦ f t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          ENNReal.ofReal (K x y) ∂(f s) ∂(f s) < ⊤) ∧
      (∀ ⦃ψ : ℝ → ℝ⦄, IsBoundedNonnegTestFun ψ → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) : ℝ≥0∞) : EReal) =
          ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) +
            (((1 / 2 : ℝ) * ∫ s in Ioc 0 t,
              ∫ x in Ioi 0, ∫ y in Ioi 0,
                testDiff ψ x y * K x y ∂(f s) ∂(f s)) : EReal)) := Iff.rfl

/-- Support condition $f_t((-\infty, 0]) = 0$ for all $t \ge 0$. -/
lemma IsWeakSolution.supported_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {t : ℝ} (ht : 0 ≤ t) :
    f t (Iic 0) = 0 := hf.1 ht

/-- Measurability of $t \mapsto f_t$ on $[0, \infty)$. -/
lemma IsWeakSolution.measurable_on_Ici {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) :
    Measurable (fun t : Ici (0 : ℝ) ↦ f t) := hf.2.1

/-- Local time-integrability of the total collision rate on $(0, t]$ for all $t \ge 0$. -/
lemma IsWeakSolution.collision_lintegral_lt_top {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      ENNReal.ofReal (K x y) ∂(f s) ∂(f s) < ⊤ := hf.2.2.1 ht

/-- Weak Smoluchowski identity in $\overline{\mathbb{R}}$ for any `IsBoundedNonnegTestFun ψ` and
$t \ge 0$. -/
lemma IsWeakSolution.weak_eq {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) {t : ℝ} (ht : 0 ≤ t) :
    ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) : ℝ≥0∞) : EReal) =
      ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) +
        (((1 / 2 : ℝ) * ∫ s in Ioc 0 t,
          ∫ x in Ioi 0, ∫ y in Ioi 0,
            testDiff ψ x y * K x y ∂(f s) ∂(f s)) : EReal) := hf.2.2.2 hψ ht

/-- If $\psi$ is a bounded nonnegative test function with
$\int_{(0, \infty)} \psi \, df_0 < \infty$, then $\int_{(0, \infty)} \psi \, df_t < \infty$ for
every $t \ge 0$. -/
theorem IsWeakSolution.lintegral_lt_top {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) < ⊤ := by
  have hwe := hf.weak_eq hψ ht
  rw [← EReal.coe_ennreal_toReal hψ0.ne, ← EReal.coe_mul, ← EReal.coe_add] at hwe
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop, EReal.coe_ennreal_top] at hwe
  exact EReal.coe_ne_top _ hwe.symm

/-- If $\psi$ is a bounded nonnegative test function with
$\int_{(0, \infty)} \psi \, df_0 < \infty$, then $\psi$ is Bochner integrable on $(0, \infty)$
under $f_t$ for every $t \ge 0$. -/
theorem IsWeakSolution.integrableOn_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn ψ (Ioi 0) (f t) :=
  hψ.integrableOn_Ioi (hf.lintegral_lt_top hψ hψ0 ht)

/-- Real-valued weak Smoluchowski identity: for any bounded nonnegative measurable test function
$\psi$ on $(0, \infty)$ with finite initial integral $\int_{(0, \infty)} \psi \, df_0 < \infty$ and
any $t \ge 0$,
$\int_{(0, \infty)} \psi \, df_t = \int_{(0, \infty)} \psi \, df_0 +
\frac{1}{2} \int_0^t \int_{(0, \infty)} \int_{(0, \infty)} \Delta_\psi(x, y) K(x, y)
\, f_s(dy) \, f_s(dx) \, ds$. -/
theorem IsWeakSolution.integral_eq {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi 0, ψ x ∂(f t) =
      ∫ x in Ioi 0, ψ x ∂(f 0) +
        (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
          ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) := by
  have hψt := hf.lintegral_lt_top hψ hψ0 ht
  have hwe := hf.weak_eq hψ ht
  rw [← EReal.coe_ennreal_toReal hψt.ne, ← EReal.coe_ennreal_toReal hψ0.ne,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hwe
  rw [setIntegral_Ioi_eq_toReal_setLIntegral hψ (f t),
    setIntegral_Ioi_eq_toReal_setLIntegral hψ (f 0)]
  exact hwe

end WeakSolution

/-! ### Section 4: Moments and Mass Monotonicity -/

section Moments

/-- The $k$-th moment $M_k(\mu) = \int_{(0, \infty)} x^k \, \mu(dx) \in [0, \infty]$ of a Borel
measure $\mu$ on $\mathbb{R}$, for $k \in \mathbb{R}$. -/
noncomputable def moment (k : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ k) ∂μ

/-- Definitional unfolding of `moment`. -/
lemma moment_def (k : ℝ) (μ : Measure ℝ) :
    moment k μ = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ k) ∂μ := rfl

@[simp, grind =]
lemma moment_apply (k : ℝ) (μ : Measure ℝ) :
    moment k μ = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ k) ∂μ := rfl

/-- First-moment simplification $M_1(\mu) = \int_{(0, \infty)} x \, \mu(dx)$. -/
lemma moment_one_eq (μ : Measure ℝ) :
    moment 1 μ = ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂μ := by
  simp only [moment_apply, Real.rpow_one]

private lemma iSup_ofReal_min_nat (x : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (min x (n : ℝ))) = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left x n)) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact le_trans (by rw [min_eq_left hn]) (le_iSup (fun m : ℕ ↦ ENNReal.ofReal (min x (m : ℝ))) n)

private lemma setLIntegral_min_le_moment_one (μ : Measure ℝ) (a : ℝ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (min x a) ∂μ ≤ moment 1 μ := by
  rw [moment_one_eq]
  exact setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ENNReal.ofReal_le_ofReal (min_le_left x a)

/-- Total mass non-increase: for any weak solution $(f_t)_{t \ge 0}$ with measurable symmetric
nonnegative kernel $K$ and any $t \ge 0$, $M_1(f_t) \le M_1(f_0)$. -/
theorem IsWeakSolution.moment_one_le {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) {t : ℝ} (ht : 0 ≤ t) :
    moment 1 (f t) ≤ moment 1 (f 0) := by
  have htrunc : ∀ n : ℕ, ∫⁻ x in Ioi 0, ENNReal.ofReal (min x (n : ℝ)) ∂(f t) ≤ moment 1 (f 0) := by
    intro n
    let ψ : ℝ → ℝ := fun x ↦ min x (n : ℝ)
    have hψ : IsBoundedNonnegTestFun ψ := isBoundedNonnegTestFun_min (Nat.cast_nonneg n)
    have hr_nonpos : (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine setIntegral_nonpos measurableSet_Ioc fun s _ ↦ ?_
      refine setIntegral_nonpos measurableSet_Ioi fun x hx ↦ ?_
      refine setIntegral_nonpos measurableSet_Ioi fun y hy ↦ ?_
      exact mul_nonpos_of_nonpos_of_nonneg
        (testDiff_min_nonpos hx.le hy.le (Nat.cast_nonneg n)) (hK.nonneg hx hy)
    have hwe := hf.weak_eq hψ ht
    rw [← EReal.coe_mul] at hwe
    have hle_ereal : ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f t) : ℝ≥0∞) : EReal) ≤
        ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) := by
      rw [hwe]
      calc ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) +
            (((1 / 2 : ℝ) * ∫ s in Ioc 0 t,
              ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) : ℝ) : EReal)
          ≤ ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) + ((0 : ℝ) : EReal) := by
            gcongr
        _ = ((∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) : ℝ≥0∞) : EReal) := by simp
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mp hle_ereal).trans
      (setLIntegral_min_le_moment_one (f 0) (n : ℝ))
  rw [moment_one_eq]
  have hsup : ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(f t) =
      ⨆ n : ℕ, ∫⁻ x in Ioi 0, ENNReal.ofReal (min x (n : ℝ)) ∂(f t) := by
    rw [← lintegral_iSup]
    · simp_rw [iSup_ofReal_min_nat]
    · exact fun n ↦ (measurable_id.min measurable_const).ennreal_ofReal
    · exact fun i j hij x ↦ ENNReal.ofReal_le_ofReal (min_le_min_left x (Nat.cast_le.mpr hij))
  rw [hsup]
  exact iSup_le htrunc

/-- Under finite initial mass $M_1(f_0) < \infty$, the truncated mass $x \mapsto x \wedge a$
($a \ge 0$) is Bochner integrable on $(0, \infty)$ under $f_t$ for all $t \ge 0$. -/
lemma IsWeakSolution.integrableOn_min_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ min x a) (Ioi 0) (f t) :=
  hf.integrableOn_Ioi (isBoundedNonnegTestFun_min ha)
    ((setLIntegral_min_le_moment_one (f 0) a).trans_lt hm) ht

/-- Real-valued weak identity specialized to the truncated mass test function
$\psi_a(x) = x \wedge a$ ($a \ge 0$) when $M_1(f_0) < \infty$. -/
theorem IsWeakSolution.integral_min_eq {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi 0, min x a ∂(f t) =
      ∫ x in Ioi 0, min x a ∂(f 0) +
        (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
          ∫ x in Ioi 0, ∫ y in Ioi 0,
            testDiff (fun u ↦ min u a) x y * K x y ∂(f s) ∂(f s) :=
  hf.integral_eq (isBoundedNonnegTestFun_min ha)
    ((setLIntegral_min_le_moment_one (f 0) a).trans_lt hm) ht

end Moments

/-! ### Section 5: Sigma-Finiteness, S-Finite Kernel, Fubini, and Continuity -/

section Regularity

private noncomputable def posPartition : ℕ → Set ℝ
  | 0 => Ioi 1
  | k + 1 => Ioc ((k + 2 : ℝ)⁻¹) ((k + 1 : ℝ)⁻¹)

private lemma measurableSet_posPartition (n : ℕ) : MeasurableSet (posPartition n) := by
  cases n with
  | zero => exact measurableSet_Ioi
  | succ k => exact measurableSet_Ioc

private lemma disjoint_posPartition_of_lt {i j : ℕ} (hij : i < j) :
    Disjoint (posPartition i) (posPartition j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd hij (lt_irrefl 0)
    | succ m =>
      have hx1 : 1 < x := hxi
      have hle : x ≤ ((m : ℝ) + 1)⁻¹ := hxj.2
      have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
  | succ k =>
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ m =>
      have hkm : k + 2 ≤ m + 1 := by omega
      have hgt : ((k : ℝ) + 2)⁻¹ < x := by simpa [posPartition, add_assoc] using hxi.1
      have hle : x ≤ ((m : ℝ) + 1)⁻¹ := by simpa [posPartition] using hxj.2
      have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast hkm
      linarith

private lemma pairwise_disjoint_posPartition : Pairwise (Disjoint on posPartition) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_posPartition_of_lt hlt
  · exact absurd rfl hij
  · exact (disjoint_posPartition_of_lt hgt).symm

private lemma iUnion_posPartition : (⋃ n, posPartition n) = Ioi (0 : ℝ) := by
  ext x
  simp only [mem_iUnion, mem_Ioi]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      have hx1 : 1 < x := hn
      linarith
    | succ k =>
      have hpos : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
      have hgt : ((k : ℝ) + 2)⁻¹ < x := by simpa [posPartition, add_assoc] using hn.1
      linarith
  · intro hx
    rcases lt_or_ge 1 x with hx1 | hx1
    · exact ⟨0, hx1⟩
    · have hinv1 : 1 ≤ x⁻¹ := one_le_inv₀ hx |>.mpr hx1
      let m := Nat.floor x⁻¹
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hinv1).ne'
      refine ⟨m, ?_⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1
      have hfl_le : (m : ℝ) ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.le)
      have hfl_lt : x⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one x⁻¹
      rw [hk] at hfl_le hfl_lt ⊢
      simp only [posPartition, mem_Ioc]
      push_cast at hfl_le hfl_lt
      constructor
      · have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hfl_lt
        exact (inv_lt_comm₀ hkpos hx).mpr hfl_lt
      · have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact (le_inv_comm₀ hx hkpos).mpr hfl_le

private lemma measure_posPartition_le (μ : Measure ℝ) (n : ℕ) :
    μ (posPartition n) ≤ ((n + 2 : ℕ) : ℝ≥0∞) * moment 1 μ := by
  have hsub : posPartition n ⊆ Ioi 0 := iUnion_posPartition ▸ subset_iUnion posPartition n
  have h1 : ∀ x ∈ posPartition n, (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * x := by
    intro x hx
    cases n with
    | zero =>
      have hx1 : 1 < x := hx
      push_cast
      linarith
    | succ k =>
      have hgt : ((k : ℝ) + 2)⁻¹ < x := by simpa [posPartition, add_assoc] using hx.1
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hmul : 1 < ((k : ℝ) + 2) * x := (inv_lt_iff_one_lt_mul₀' hkpos).mp hgt
      have hle : ((k : ℝ) + 2) * x ≤ (((k + 1 + 2 : ℕ) : ℝ)) * x := by
        refine mul_le_mul_of_nonneg_right ?_ (hsub hx).le
        push_cast
        linarith
      linarith
  calc μ (posPartition n)
      = ∫⁻ _ in posPartition n, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ x in posPartition n, ((n + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal x ∂μ := by
        refine setLIntegral_mono' (measurableSet_posPartition n) fun x hx ↦ ?_
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          _ ≤ ENNReal.ofReal (((n + 2 : ℕ) : ℝ) * x) := ENNReal.ofReal_le_ofReal (h1 x hx)
          _ = ((n + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal x := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = ((n + 2 : ℕ) : ℝ≥0∞) * ∫⁻ x in posPartition n, ENNReal.ofReal x ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n + 2))
    _ ≤ ((n + 2 : ℕ) : ℝ≥0∞) * moment 1 μ := by
        rw [moment_one_eq]
        exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le

/-- Any Borel measure $\mu$ on $\mathbb{R}$ vanishing on $(-\infty, 0]$ with finite first moment
$M_1(\mu) < \infty$ is $\sigma$-finite. -/
theorem sigmaFinite_of_moment_one_lt_top {μ : Measure ℝ}
    (h0 : μ (Iic 0) = 0) (hm : moment 1 μ < ⊤) :
    SigmaFinite μ := by
  let E : ℕ → Set ℝ
    | 0 => Iic 0
    | n + 1 => posPartition n
  refine ⟨⟨{
    set := E
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      cases n with
      | zero => simp [E, h0]
      | succ k =>
        exact (measure_posPartition_le μ k).trans_lt
          (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (k + 2)) hm)
    spanning := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      rcases le_or_gt x 0 with hx | hx
      · exact ⟨0, hx⟩
      · have hx' : x ∈ Ioi (0 : ℝ) := hx
        rw [← iUnion_posPartition, mem_iUnion] at hx'
        obtain ⟨k, hk⟩ := hx'
        exact ⟨k + 1, hk⟩
  }⟩⟩

/-- If $(f_t)_{t \ge 0}$ is a weak solution with measurable symmetric kernel $K$ and finite initial
mass $M_1(f_0) < \infty$, then $f_t$ is $\sigma$-finite for every $t \ge 0$. -/
theorem IsWeakSolution.sigmaFinite {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hm : moment 1 (f 0) < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    SigmaFinite (f t) :=
  sigmaFinite_of_moment_one_lt_top (hf.supported_Ioi ht) ((hf.moment_one_le hK ht).trans_lt hm)

/-- If $(f_t)_{t \ge 0}$ is a weak solution with measurable symmetric kernel $K$ and finite initial
mass $M_1(f_0) < \infty$, then the measurable kernel $t \mapsto f_t$ on $[0, \infty)$ is an
$s$-finite kernel (`ProbabilityTheory.IsSFiniteKernel`). -/
theorem IsWeakSolution.isSFiniteKernel {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤) :
    IsSFiniteKernel (Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici) := by
  let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici
  let κs : ℕ → Kernel (Ici (0 : ℝ)) ℝ := fun n ↦ κ.restrict (measurableSet_posPartition n)
  refine ⟨⟨κs, fun n ↦ ?_, ?_⟩⟩
  · refine ⟨⟨((n + 2 : ℕ) : ℝ≥0∞) * moment 1 (f 0),
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n + 2)) hm, fun t ↦ ?_⟩⟩
    rw [Kernel.restrict_apply' _ _ _ MeasurableSet.univ, univ_inter, Kernel.coe_mk]
    exact (measure_posPartition_le (f t) n).trans
      (mul_le_mul_of_nonneg_left (hf.moment_one_le hK t.2) zero_le)
  · ext1 t
    rw [Kernel.sum_apply]
    simp_rw [κs, Kernel.restrict_apply, κ, Kernel.coe_mk]
    rw [← Measure.restrict_iUnion pairwise_disjoint_posPartition measurableSet_posPartition,
      iUnion_posPartition]
    symm
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have hset : {a : ℝ | a ∉ Ioi 0} = Iic 0 := by ext a; simp
    rw [hset]
    exact hf.supported_Ioi t.2

private lemma isSFiniteKernel_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α γ) [IsSFiniteKernel κ] :
    IsSFiniteKernel (Kernel.mk (fun p : α × β ↦ κ p.1) (κ.measurable.comp measurable_fst)) := by
  refine ⟨⟨fun n ↦ Kernel.mk (fun p : α × β ↦ Kernel.seq κ n p.1)
      ((Kernel.seq κ n).measurable.comp measurable_fst), fun n ↦ ?_, ?_⟩⟩
  · refine ⟨⟨(Kernel.seq κ n).bound, (Kernel.seq κ n).bound_lt_top, fun p ↦ ?_⟩⟩
    exact Kernel.measure_le_bound (Kernel.seq κ n) p.1 univ
  · ext1 p
    simp only [Kernel.coe_mk, Kernel.sum_apply, Kernel.measure_sum_seq]

private lemma measurable_testDiff_mul_kernel_indicator {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (hψ : IsBoundedNonnegTestFun ψ) :
    Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
      (fun p ↦ testDiff ψ p.1 p.2 * K p.1 p.2)) := by
  let ψi := (Ioi (0 : ℝ)).indicator ψ
  have hψi : Measurable ψi := hψ.measurable_indicator
  have hKi : Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K)) :=
    hK.measurable_indicator
  have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p ↦ testDiff ψ p.1 p.2 * K p.1 p.2) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p ↦
        (ψi (p.1 + p.2) - ψi p.1 - ψi p.2) *
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p) := by
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · rcases hxy with ⟨hx, hy⟩
      have hsum : x + y ∈ Ioi (0 : ℝ) := add_pos hx hy
      simp [ψi, hx, hy, hsum, testDiff_apply]
    · simp [hxy]
  rw [heq]
  refine (((((hψi.comp (measurable_fst.add measurable_snd)).sub
    (hψi.comp measurable_fst)).sub (hψi.comp measurable_snd)).mul hKi)).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma stronglyMeasurable_double_setIntegral_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution K f)
    [IsSFiniteKernel (Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici)]
    {G : ℝ × ℝ → ℝ} (hG : Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G)) :
    StronglyMeasurable (fun s : Ici (0 : ℝ) ↦
      ∫ x in Ioi 0, ∫ y in Ioi 0, G (x, y) ∂(f s) ∂(f s)) := by
  let Gi := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator G
  let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici
  let κ' : Kernel (Ici (0 : ℝ)) ℝ := κ.restrict (s := Ioi (0 : ℝ)) measurableSet_Ioi
  let η : Kernel (Ici (0 : ℝ) × ℝ) ℝ :=
    Kernel.mk (fun p : Ici (0 : ℝ) × ℝ ↦ κ' p.1) (κ'.measurable.comp measurable_fst)
  have : IsSFiniteKernel η := isSFiniteKernel_fst κ'
  have hinner : StronglyMeasurable (fun p : Ici (0 : ℝ) × ℝ ↦ ∫ y, Gi (p.2, y) ∂(η p)) := by
    refine StronglyMeasurable.integral_kernel_prod_right (κ := η)
      (f := fun (p : Ici (0 : ℝ) × ℝ) (y : ℝ) ↦ Gi (p.2, y)) ?_
    exact hG.stronglyMeasurable.comp_measurable (measurable_fst.snd.prodMk measurable_snd)
  have houter : StronglyMeasurable (fun s : Ici (0 : ℝ) ↦
      ∫ x, (∫ y, Gi (x, y) ∂(κ' s)) ∂(κ' s)) :=
    hinner.integral_kernel_prod_right' (κ := κ')
  have heq : (fun s : Ici (0 : ℝ) ↦ ∫ x in Ioi 0, ∫ y in Ioi 0, G (x, y) ∂(f s) ∂(f s)) =
      fun s : Ici (0 : ℝ) ↦ ∫ x, (∫ y, Gi (x, y) ∂(κ' s)) ∂(κ' s) := by
    ext s
    simp only [κ', κ, Kernel.restrict_apply, Kernel.coe_mk]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    exact (indicator_of_mem (mk_mem_prod hx hy) G).symm
  rwa [heq]

/-- If the kernel $t \mapsto f_t$ on $[0, \infty)$ is $s$-finite, then for any bounded nonnegative
measurable test function $\psi$ on $(0, \infty)$ and any $t \ge 0$, the double collision integral
$s \mapsto \int_{(0, \infty)} \int_{(0, \infty)} \Delta_\psi(x, y) K(x, y) \, f_s(dy) \, f_s(dx)$
is Bochner integrable on $(0, t]$ with respect to Lebesgue measure. -/
theorem IsWeakSolution.integrableOn_collision {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    [IsSFiniteKernel (Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici)]
    {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
      (fun s ↦ ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s))
      (Ioc 0 t) volume := by
  let F : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s)
  have hF_sub : Measurable (fun s : Ici (0 : ℝ) ↦ F s) :=
    (stronglyMeasurable_double_setIntegral_Ioi hf
      (measurable_testDiff_mul_kernel_indicator hK hψ)).measurable
  have hF_ind : Measurable ((Ici (0 : ℝ)).indicator F) :=
    measurable_indicator_of_measurable_subtype measurableSet_Ici hF_sub
  have haesm : AEStronglyMeasurable F (volume.restrict (Ioc 0 t)) := by
    refine hF_ind.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact indicator_of_mem (hs.1.le : s ∈ Ici (0 : ℝ)) F
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  obtain ⟨B, hB0, hB⟩ := hψ.exists_abs_testDiff_le
  have hle : ∀ s ∈ Ioc (0 : ℝ) t, ‖F s‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) := by
    intro s _
    calc ‖F s‖ₑ
        ≤ ∫⁻ x in Ioi 0, ‖∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s)‖ₑ ∂(f s) :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ‖testDiff ψ x y * K x y‖ₑ ∂(f s) ∂(f s) :=
          setLIntegral_mono' measurableSet_Ioi fun x _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
            ENNReal.ofReal B * ENNReal.ofReal (K x y) ∂(f s) ∂(f s) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy),
            ← ENNReal.ofReal_mul hB0]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hB hx hy) (hK.nonneg hx hy))
      _ = ENNReal.ofReal B *
            ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) := by
          simp_rw [lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top]
  calc ∫⁻ s in Ioc 0 t, ‖F s‖ₑ
      ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal B *
          ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) :=
        setLIntegral_mono' measurableSet_Ioc hle
    _ = ENNReal.ofReal B * ∫⁻ s in Ioc 0 t,
          ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) :=
        lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf.collision_lintegral_lt_top ht)

/-- Under finite initial mass $M_1(f_0) < \infty$, for any bounded nonnegative measurable test
function $\psi$ on $(0, \infty)$ and any $t \ge 0$, the double collision integral is Bochner
integrable on $(0, t]$ with respect to Lebesgue measure. -/
theorem IsWeakSolution.integrableOn_collision_of_moment_one_lt_top
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn
      (fun s ↦ ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s))
      (Ioc 0 t) volume := by
  have := hf.isSFiniteKernel hK hm
  exact hf.integrableOn_collision hK hψ ht

/-- Continuity of tested integrals under $s$-finiteness: if the kernel $t \mapsto f_t$ on
$[0, \infty)$ is $s$-finite and $\psi$ is a bounded nonnegative measurable test function on
$(0, \infty)$ with $\int_{(0, \infty)} \psi \, df_0 < \infty$, then
$t \mapsto \int_{(0, \infty)} \psi(x) \, f_t(dx)$ is continuous on $[0, \infty)$. -/
theorem IsWeakSolution.continuousOn_integral {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    [IsSFiniteKernel (Kernel.mk (fun t : Ici (0 : ℝ) ↦ f t) hf.measurable_on_Ici)]
    {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤) :
    ContinuousOn (fun t ↦ ∫ x in Ioi 0, ψ x ∂(f t)) (Ici 0) := by
  let F : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s)
  have hprim : ContinuousOn (fun t ↦ ∫ s in Ioc 0 t, F s) (Ici 0) := by
    intro t₀ ht₀
    have ht1 : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
    have hint_Icc : IntegrableOn F (Icc 0 (t₀ + 1)) volume :=
      (hf.integrableOn_collision hK hψ ht1).congr_set_ae Ioc_ae_eq_Icc.symm
    have hc_Icc : ContinuousWithinAt (fun t ↦ ∫ s in Ioc 0 t, F s) (Icc 0 (t₀ + 1)) t₀ :=
      intervalIntegral.continuousOn_primitive hint_Icc t₀ ⟨ht₀, le_add_of_nonneg_right zero_le_one⟩
    refine hc_Icc.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio (t₀ + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t₀),
      fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  have hcont_rhs : ContinuousOn
      (fun t ↦ ∫ x in Ioi 0, ψ x ∂(f 0) + (1 / 2 : ℝ) * ∫ s in Ioc 0 t, F s) (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul hprim)
  exact hcont_rhs.congr fun t ht ↦ hf.integral_eq hψ hψ0 ht

/-- Continuity of tested integrals under finite initial mass: if $M_1(f_0) < \infty$ and $\psi$ is
a bounded nonnegative measurable test function on $(0, \infty)$ with
$\int_{(0, \infty)} \psi \, df_0 < \infty$, then $t \mapsto \int_{(0, \infty)} \psi(x) \, f_t(dx)$
is continuous on $[0, \infty)$. -/
theorem IsWeakSolution.continuousOn_integral_of_moment_one_lt_top
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {ψ : ℝ → ℝ} (hψ : IsBoundedNonnegTestFun ψ)
    (hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤) :
    ContinuousOn (fun t ↦ ∫ x in Ioi 0, ψ x ∂(f t)) (Ici 0) := by
  have := hf.isSFiniteKernel hK hm
  exact hf.continuousOn_integral hK hψ hψ0

end Regularity

end Papers.arxiv_2501_03867
