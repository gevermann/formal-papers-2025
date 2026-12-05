module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Regular Oriented Curves in Euclidean Space

This module formalizes smooth ($C^\infty$) regular injective oriented curves in Euclidean space
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), their arc-length geometry, unit oriented tangent
vectors $\vec{t}(x) \in \mathbb{S}^{n-1}$, oriented varifold linear functionals (Equation 3),
orientation-preserving reparameterizations, ambient smooth pushforwards, and congruence lemmas.

## Main declarations

* `Papers.arxiv_2507_11313.SmoothRegularCurve`: Smooth ($C^\infty$) regular injective
  parameterized curve $\gamma : [a, b] \to \mathbb{R}^n$.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.restrict`: Sub-arc restriction to $[c, d]$.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.speed`: Instantaneous speed $\|\gamma'(s)\|$.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.arcLength`,
  `Papers.arxiv_2507_11313.SmoothRegularCurve.subArcLength`: Total and sub-arc lengths.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.unitTangentAtParam`,
  `Papers.arxiv_2507_11313.SmoothRegularCurve.unitTangent`: Unit oriented tangent vector
  $\vec{t}(x) \in \mathbb{S}^{n-1}$.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.orientedVarifold`: Oriented varifold linear
  functional $\mu_\gamma(\omega) = \int_\gamma \omega(x, \vec{t}(x))\,d\ell(x)$ (Equation 3).
* `Papers.arxiv_2507_11313.SmoothRegularCurve.reparam`,
  `Papers.arxiv_2507_11313.SmoothRegularCurve.orientedVarifold_reparam`: Orientation-preserving
  reparameterization and parameterization invariance of $\mu_\gamma$.
* `Papers.arxiv_2507_11313.SmoothRegularCurve.compMap`: Ambient smooth pushforward $\phi \circ
  \gamma$ along a smooth map $\phi : \mathbb{R}^n \to \mathbb{R}^n$.

## Source correspondence

* `GSI25-136.tex`, Section 2 (lines 73–137) and Section 3
  (`\label{sec:varifold}`, lines 138–164, Equation 3), `arXiv:2507.11313v1`.

## Formalization Notes

None.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2507_11313

private theorem uIcc_subset_Icc_of_mem {a b c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    Set.uIcc c d ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (le_min hc.1 hd.1) (max_le hc.2 hd.2)

/-! ### 1. Smooth Regular Oriented Curves -/

/-- A smooth ($C^\infty$) regular injective curve parameterized on a compact interval
$[a, b] \subset \mathbb{R}$ into Euclidean space $\mathbb{R}^n$. -/
@[ext]
structure SmoothRegularCurve (n : ℕ) where
  /-- Lower endpoint of the parameter interval. -/
  a : ℝ
  /-- Upper endpoint of the parameter interval. -/
  b : ℝ
  /-- The parameter interval `[a, b]` is non-empty (`a ≤ b`). -/
  hab : a ≤ b
  /-- Parameterization of the curve in `ℝⁿ`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Smoothness (`C^∞`) of the parameterization. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Regularity: non-vanishing derivative at every parameter in `[a, b]`. -/
  regular : ∀ s ∈ Set.Icc a b, deriv toFun s ≠ 0
  /-- Injectivity on `[a, b]`, making the curve an embedded arc. -/
  injOn : Set.InjOn toFun (Set.Icc a b)

namespace SmoothRegularCurve

variable {n : ℕ}

instance instCoeFun : CoeFun (SmoothRegularCurve n) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin n)) where
  coe := SmoothRegularCurve.toFun

@[simp]
theorem coe_mk (a b : ℝ) (hab : a ≤ b) (toFun : ℝ → EuclideanSpace ℝ (Fin n))
    (contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun)
    (regular : ∀ s ∈ Set.Icc a b, deriv toFun s ≠ 0)
    (injOn : Set.InjOn toFun (Set.Icc a b)) :
    ((⟨a, b, hab, toFun, contDiff, regular, injOn⟩ : SmoothRegularCurve n) :
      ℝ → EuclideanSpace ℝ (Fin n)) = toFun :=
  rfl

/-- Starting point $\gamma(a)$ of the oriented curve $\gamma$. -/
def startPt (γ : SmoothRegularCurve n) : EuclideanSpace ℝ (Fin n) :=
  γ.toFun γ.a

theorem startPt_def (γ : SmoothRegularCurve n) : γ.startPt = γ.toFun γ.a := by rfl

/-- Ending point $\gamma(b)$ of the oriented curve $\gamma$. -/
def endPt (γ : SmoothRegularCurve n) : EuclideanSpace ℝ (Fin n) :=
  γ.toFun γ.b

theorem endPt_def (γ : SmoothRegularCurve n) : γ.endPt = γ.toFun γ.b := by rfl

/-- The geometric trace $\gamma([a, b]) \subset \mathbb{R}^n$ of the curve $\gamma$. -/
def imageSet (γ : SmoothRegularCurve n) : Set (EuclideanSpace ℝ (Fin n)) :=
  γ.toFun '' Set.Icc γ.a γ.b

theorem imageSet_def (γ : SmoothRegularCurve n) :
    γ.imageSet = γ.toFun '' Set.Icc γ.a γ.b := by rfl

theorem left_mem_Icc (γ : SmoothRegularCurve n) : γ.a ∈ Set.Icc γ.a γ.b :=
  ⟨le_rfl, γ.hab⟩

theorem right_mem_Icc (γ : SmoothRegularCurve n) : γ.b ∈ Set.Icc γ.a γ.b :=
  ⟨γ.hab, le_rfl⟩

theorem toFun_mem_imageSet (γ : SmoothRegularCurve n) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    γ.toFun s ∈ γ.imageSet :=
  ⟨s, hs, rfl⟩

theorem startPt_mem_imageSet (γ : SmoothRegularCurve n) : γ.startPt ∈ γ.imageSet :=
  γ.toFun_mem_imageSet γ.left_mem_Icc

theorem endPt_mem_imageSet (γ : SmoothRegularCurve n) : γ.endPt ∈ γ.imageSet :=
  γ.toFun_mem_imageSet γ.right_mem_Icc

theorem continuous_toFun (γ : SmoothRegularCurve n) : Continuous γ.toFun :=
  γ.contDiff.continuous

theorem differentiable_toFun (γ : SmoothRegularCurve n) : Differentiable ℝ γ.toFun :=
  (contDiff_infty_iff_deriv.mp γ.contDiff).1

theorem contDiff_deriv (γ : SmoothRegularCurve n) : ContDiff ℝ (⊤ : ℕ∞) (deriv γ.toFun) :=
  (contDiff_infty_iff_deriv.mp γ.contDiff).2

theorem continuous_deriv (γ : SmoothRegularCurve n) : Continuous (deriv γ.toFun) :=
  γ.contDiff_deriv.continuous

theorem differentiable_deriv (γ : SmoothRegularCurve n) : Differentiable ℝ (deriv γ.toFun) :=
  (contDiff_infty_iff_deriv.mp γ.contDiff_deriv).1

theorem continuous_deriv_deriv (γ : SmoothRegularCurve n) :
    Continuous (deriv (deriv γ.toFun)) :=
  (contDiff_infty_iff_deriv.mp γ.contDiff_deriv).2.continuous

theorem isCompact_imageSet (γ : SmoothRegularCurve n) : IsCompact γ.imageSet :=
  isCompact_Icc.image γ.continuous_toFun

theorem nonempty_imageSet (γ : SmoothRegularCurve n) : γ.imageSet.Nonempty :=
  ⟨γ.startPt, γ.startPt_mem_imageSet⟩

/-- Restriction of a smooth regular curve $\gamma$ to a parameter subinterval
$[c, d] \subseteq [a, b]$, representing a sub-arc $[x, y]$ of $\gamma$. -/
def restrict (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : SmoothRegularCurve n where
  a := c
  b := d
  hab := hcd
  toFun := γ.toFun
  contDiff := γ.contDiff
  regular := fun s hs ↦ γ.regular s (Set.Icc_subset_Icc hac hdb hs)
  injOn := γ.injOn.mono (Set.Icc_subset_Icc hac hdb)

@[simp]
theorem restrict_a (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).a = c := by rfl

@[simp]
theorem restrict_b (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).b = d := by rfl

@[simp]
theorem restrict_toFun (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).toFun = γ.toFun := by rfl

@[simp]
theorem restrict_startPt (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).startPt = γ.toFun c := by rfl

@[simp]
theorem restrict_endPt (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).endPt = γ.toFun d := by rfl

@[simp]
theorem restrict_imageSet (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).imageSet = γ.toFun '' Set.Icc c d := by rfl

theorem imageSet_restrict_subset (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ γ.b) :
    (γ.restrict c d hac hcd hdb).imageSet ⊆ γ.imageSet :=
  Set.image_mono (Set.Icc_subset_Icc hac hdb)

/-- Instantaneous speed $\|\gamma'(s)\|$ of the curve $\gamma$ at parameter $s$. -/
noncomputable def speed (γ : SmoothRegularCurve n) (s : ℝ) : ℝ :=
  ‖deriv γ.toFun s‖

theorem speed_def (γ : SmoothRegularCurve n) (s : ℝ) : γ.speed s = ‖deriv γ.toFun s‖ := by rfl

@[simp]
theorem restrict_speed (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) : (γ.restrict c d hac hcd hdb).speed = γ.speed := by rfl

theorem continuous_speed (γ : SmoothRegularCurve n) : Continuous γ.speed :=
  γ.continuous_deriv.norm

theorem speed_nonneg (γ : SmoothRegularCurve n) (s : ℝ) : 0 ≤ γ.speed s :=
  norm_nonneg _

theorem speed_pos (γ : SmoothRegularCurve n) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    0 < γ.speed s :=
  norm_pos_iff.mpr (γ.regular s hs)

theorem speed_ne_zero (γ : SmoothRegularCurve n) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    γ.speed s ≠ 0 :=
  (γ.speed_pos hs).ne'

/-- On the compact interval $[a, b]$, the continuous speed $\|\gamma'(s)\|$ of a regular curve
is bounded below and above by positive constants $0 < m \le M$. -/
theorem exists_speed_bounds (γ : SmoothRegularCurve n) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ s ∈ Set.Icc γ.a γ.b, m ≤ γ.speed s ∧ γ.speed s ≤ M := by
  have hne : (Set.Icc γ.a γ.b).Nonempty := Set.nonempty_Icc.mpr γ.hab
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne γ.continuous_speed.continuousOn
  obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne γ.continuous_speed.continuousOn
  exact ⟨γ.speed s₀, γ.speed s₁, γ.speed_pos hs₀, hmin hs₁, fun s hs ↦ ⟨hmin hs, hmax hs⟩⟩

theorem norm_toFun_sub_le_of_speed_le (γ : SmoothRegularCurve n) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc γ.a γ.b, γ.speed s ≤ M) {s u : ℝ}
    (hs : s ∈ Set.Icc γ.a γ.b) (hu : u ∈ Set.Icc γ.a γ.b) :
    ‖γ.toFun s - γ.toFun u‖ ≤ M * |s - u| := by
  have hdiff : ∀ t ∈ Set.Icc γ.a γ.b, DifferentiableAt ℝ γ.toFun t :=
    fun t _ ↦ γ.differentiable_toFun t
  simpa [Real.norm_eq_abs] using
    (convex_Icc γ.a γ.b).norm_image_sub_le_of_norm_deriv_le hdiff hM hu hs

/-! ### 2. Arc Length -/

/-- Signed arc length $\int_a^s \|\gamma'(u)\|\,du$ from the starting parameter $a$ to $s$. -/
noncomputable def arcLengthFromStart (γ : SmoothRegularCurve n) (s : ℝ) : ℝ :=
  ∫ u in γ.a..s, γ.speed u

theorem arcLengthFromStart_def (γ : SmoothRegularCurve n) (s : ℝ) :
    γ.arcLengthFromStart s = ∫ u in γ.a..s, γ.speed u := by rfl

/-- Total arc length $\ell(\gamma) = \int_a^b \|\gamma'(u)\|\,du$ of the curve $\gamma$. -/
noncomputable def arcLength (γ : SmoothRegularCurve n) : ℝ :=
  ∫ u in γ.a..γ.b, γ.speed u

theorem arcLength_def (γ : SmoothRegularCurve n) :
    γ.arcLength = ∫ u in γ.a..γ.b, γ.speed u := by rfl

@[simp]
theorem arcLengthFromStart_a (γ : SmoothRegularCurve n) : γ.arcLengthFromStart γ.a = 0 :=
  intervalIntegral.integral_same

@[simp]
theorem arcLengthFromStart_b (γ : SmoothRegularCurve n) :
    γ.arcLengthFromStart γ.b = γ.arcLength := by rfl

@[simp]
theorem restrict_arcLength (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ γ.b) :
    (γ.restrict c d hac hcd hdb).arcLength = ∫ u in c..d, γ.speed u := by rfl

theorem intervalIntegrable_speed (γ : SmoothRegularCurve n) (c d : ℝ) :
    IntervalIntegrable γ.speed volume c d :=
  γ.continuous_speed.intervalIntegrable c d

theorem arcLengthFromStart_sub_arcLengthFromStart (γ : SmoothRegularCurve n) (s₁ s₂ : ℝ) :
    γ.arcLengthFromStart s₂ - γ.arcLengthFromStart s₁ = ∫ u in s₁..s₂, γ.speed u := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (γ.intervalIntegrable_speed γ.a s₁) (γ.intervalIntegrable_speed s₁ s₂)
  unfold arcLengthFromStart
  linarith

theorem arcLengthFromStart_mono (γ : SmoothRegularCurve n) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) :
    γ.arcLengthFromStart s₁ ≤ γ.arcLengthFromStart s₂ := by
  have hnonneg : 0 ≤ ∫ u in s₁..s₂, γ.speed u :=
    intervalIntegral.integral_nonneg h12 (fun u _ ↦ γ.speed_nonneg u)
  linarith [γ.arcLengthFromStart_sub_arcLengthFromStart s₁ s₂]

theorem continuous_arcLengthFromStart (γ : SmoothRegularCurve n) :
    Continuous γ.arcLengthFromStart :=
  intervalIntegral.continuous_primitive (fun b₁ b₂ ↦ γ.intervalIntegrable_speed b₁ b₂) γ.a

theorem arcLength_nonneg (γ : SmoothRegularCurve n) : 0 ≤ γ.arcLength :=
  intervalIntegral.integral_nonneg γ.hab (fun u _ ↦ γ.speed_nonneg u)

/-- A non-degenerate smooth regular curve with $a < b$ has strictly positive arc length. -/
theorem arcLength_pos (γ : SmoothRegularCurve n) (hab : γ.a < γ.b) : 0 < γ.arcLength := by
  obtain ⟨m, _, hm_pos, _, hm_bound⟩ := γ.exists_speed_bounds
  have hle : (∫ _ in γ.a..γ.b, m) ≤ ∫ u in γ.a..γ.b, γ.speed u :=
    intervalIntegral.integral_mono_on γ.hab intervalIntegrable_const
      (γ.intervalIntegrable_speed γ.a γ.b) (fun u hu ↦ (hm_bound u hu).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hm_pos) hle

/-- Inverse parameter map on the trace of $\gamma$: for $x \in \gamma([a, b])$, returns the
unique parameter $s \in [a, b]$ with $\gamma(s) = x$, and returns $a$ otherwise. -/
noncomputable def paramOfPt (γ : SmoothRegularCurve n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @dite _ (x ∈ γ.imageSet) (Classical.propDecidable _)
    (fun hx ↦ Exists.choose hx) (fun _ ↦ γ.a)

theorem paramOfPt_mem_Icc (γ : SmoothRegularCurve n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ γ.imageSet) : γ.paramOfPt x ∈ Set.Icc γ.a γ.b := by
  classical
  unfold paramOfPt
  split_ifs
  exact hx.choose_spec.1

theorem paramOfPt_mem_Icc_all (γ : SmoothRegularCurve n) (x : EuclideanSpace ℝ (Fin n)) :
    γ.paramOfPt x ∈ Set.Icc γ.a γ.b := by
  classical
  unfold paramOfPt
  split_ifs with h
  · exact h.choose_spec.1
  · exact γ.left_mem_Icc

theorem toFun_paramOfPt (γ : SmoothRegularCurve n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ γ.imageSet) : γ.toFun (γ.paramOfPt x) = x := by
  classical
  unfold paramOfPt
  split_ifs
  exact hx.choose_spec.2

@[simp]
theorem paramOfPt_toFun (γ : SmoothRegularCurve n) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    γ.paramOfPt (γ.toFun s) = s := by
  have hx : γ.toFun s ∈ γ.imageSet := γ.toFun_mem_imageSet hs
  exact γ.injOn (γ.paramOfPt_mem_Icc hx) hs (γ.toFun_paramOfPt hx)

@[simp]
theorem paramOfPt_startPt (γ : SmoothRegularCurve n) : γ.paramOfPt γ.startPt = γ.a :=
  γ.paramOfPt_toFun γ.left_mem_Icc

@[simp]
theorem paramOfPt_endPt (γ : SmoothRegularCurve n) : γ.paramOfPt γ.endPt = γ.b :=
  γ.paramOfPt_toFun γ.right_mem_Icc

/-- Arc length $\ell([x, y])$ of the curve segment of $\gamma$ between two points $x, y$. -/
noncomputable def subArcLength (γ : SmoothRegularCurve n)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |γ.arcLengthFromStart (γ.paramOfPt y) - γ.arcLengthFromStart (γ.paramOfPt x)|

theorem subArcLength_def (γ : SmoothRegularCurve n) (x y : EuclideanSpace ℝ (Fin n)) :
    γ.subArcLength x y =
      |γ.arcLengthFromStart (γ.paramOfPt y) - γ.arcLengthFromStart (γ.paramOfPt x)| := by rfl

@[simp]
theorem subArcLength_self (γ : SmoothRegularCurve n) (x : EuclideanSpace ℝ (Fin n)) :
    γ.subArcLength x x = 0 := by simp [subArcLength]

theorem subArcLength_comm (γ : SmoothRegularCurve n) (x y : EuclideanSpace ℝ (Fin n)) :
    γ.subArcLength x y = γ.subArcLength y x :=
  abs_sub_comm _ _

theorem subArcLength_nonneg (γ : SmoothRegularCurve n) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ γ.subArcLength x y :=
  abs_nonneg _

theorem subArcLength_toFun_of_le (γ : SmoothRegularCurve n) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc γ.a γ.b) (hs₂ : s₂ ∈ Set.Icc γ.a γ.b) (h12 : s₁ ≤ s₂) :
    γ.subArcLength (γ.toFun s₁) (γ.toFun s₂) = ∫ u in s₁..s₂, γ.speed u := by
  rw [subArcLength, γ.paramOfPt_toFun hs₁, γ.paramOfPt_toFun hs₂,
    abs_of_nonneg (sub_nonneg.mpr (γ.arcLengthFromStart_mono h12)),
    γ.arcLengthFromStart_sub_arcLengthFromStart]

theorem subArcLength_toFun_eq_restrict_arcLength (γ : SmoothRegularCurve n) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc γ.a γ.b) (hs₂ : s₂ ∈ Set.Icc γ.a γ.b) (h12 : s₁ ≤ s₂) :
    γ.subArcLength (γ.toFun s₁) (γ.toFun s₂) =
      (γ.restrict s₁ s₂ hs₁.1 h12 hs₂.2).arcLength :=
  γ.subArcLength_toFun_of_le hs₁ hs₂ h12

@[simp]
theorem subArcLength_startPt_endPt (γ : SmoothRegularCurve n) :
    γ.subArcLength γ.startPt γ.endPt = γ.arcLength :=
  γ.subArcLength_toFun_of_le γ.left_mem_Icc γ.right_mem_Icc γ.hab

theorem subArcLength_add_adjacent (γ : SmoothRegularCurve n) {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc γ.a γ.b) (hs₂ : s₂ ∈ Set.Icc γ.a γ.b) (hs₃ : s₃ ∈ Set.Icc γ.a γ.b)
    (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) :
    γ.subArcLength (γ.toFun s₁) (γ.toFun s₃) =
      γ.subArcLength (γ.toFun s₁) (γ.toFun s₂) +
        γ.subArcLength (γ.toFun s₂) (γ.toFun s₃) := by
  rw [γ.subArcLength_toFun_of_le hs₁ hs₃ (h12.trans h23),
    γ.subArcLength_toFun_of_le hs₁ hs₂ h12,
    γ.subArcLength_toFun_of_le hs₂ hs₃ h23,
    intervalIntegral.integral_add_adjacent_intervals
      (γ.intervalIntegrable_speed s₁ s₂) (γ.intervalIntegrable_speed s₂ s₃)]

theorem norm_toFun_sub_le_integral_speed (γ : SmoothRegularCurve n) {s₁ s₂ : ℝ}
    (h12 : s₁ ≤ s₂) :
    ‖γ.toFun s₂ - γ.toFun s₁‖ ≤ ∫ u in s₁..s₂, γ.speed u := by
  have hftc : (∫ u in s₁..s₂, deriv γ.toFun u) = γ.toFun s₂ - γ.toFun s₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (γ.differentiable_toFun u).hasDerivAt)
      (γ.continuous_deriv.intervalIntegrable s₁ s₂)
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm h12

/-- Chord-length bound: the Euclidean distance $\|x - y\|$ between any two points on $\gamma$ is
at most the arc length $\ell([x, y])$ of the curve segment joining them. -/
theorem norm_sub_le_subArcLength (γ : SmoothRegularCurve n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ γ.imageSet) (hy : y ∈ γ.imageSet) :
    ‖x - y‖ ≤ γ.subArcLength x y := by
  have hs₁ : γ.paramOfPt x ∈ Set.Icc γ.a γ.b := γ.paramOfPt_mem_Icc hx
  have hs₂ : γ.paramOfPt y ∈ Set.Icc γ.a γ.b := γ.paramOfPt_mem_Icc hy
  conv_lhs => rw [← γ.toFun_paramOfPt hx, ← γ.toFun_paramOfPt hy]
  conv_rhs => rw [← γ.toFun_paramOfPt hx, ← γ.toFun_paramOfPt hy]
  rcases le_total (γ.paramOfPt x) (γ.paramOfPt y) with hle | hle
  · rw [norm_sub_rev, γ.subArcLength_toFun_of_le hs₁ hs₂ hle]
    exact γ.norm_toFun_sub_le_integral_speed hle
  · rw [γ.subArcLength_comm, γ.subArcLength_toFun_of_le hs₂ hs₁ hle]
    exact γ.norm_toFun_sub_le_integral_speed hle

/-- Intermediate value theorem for arc length from the start point. -/
theorem exists_param_arcLengthFromStart_eq (γ : SmoothRegularCurve n) {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 γ.arcLength) :
    ∃ s ∈ Set.Icc γ.a γ.b,
      γ.subArcLength γ.startPt (γ.toFun s) = ε ∧ (∫ u in γ.a..s, γ.speed u) = ε := by
  have hivt : Set.Icc (γ.arcLengthFromStart γ.a) (γ.arcLengthFromStart γ.b) ⊆
      γ.arcLengthFromStart '' Set.Icc γ.a γ.b :=
    intermediate_value_Icc γ.hab γ.continuous_arcLengthFromStart.continuousOn
  rw [γ.arcLengthFromStart_a, γ.arcLengthFromStart_b] at hivt
  obtain ⟨s, hs, hs_eq⟩ := hivt hε
  refine ⟨s, hs, ?_, hs_eq⟩
  rw [startPt, γ.subArcLength_toFun_of_le γ.left_mem_Icc hs hs.1]
  exact hs_eq

/-- Intermediate value theorem for arc length to the end point. -/
theorem exists_param_arcLengthToEnd_eq (γ : SmoothRegularCurve n) {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 γ.arcLength) :
    ∃ s ∈ Set.Icc γ.a γ.b,
      γ.subArcLength (γ.toFun s) γ.endPt = ε ∧ (∫ u in s..γ.b, γ.speed u) = ε := by
  have hε' : γ.arcLength - ε ∈ Set.Icc 0 γ.arcLength := ⟨sub_nonneg.mpr hε.2, sub_le_self _ hε.1⟩
  obtain ⟨s, hs, _, hs_int⟩ := γ.exists_param_arcLengthFromStart_eq hε'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (γ.intervalIntegrable_speed γ.a s) (γ.intervalIntegrable_speed s γ.b)
  have h_end : (∫ u in s..γ.b, γ.speed u) = ε := by
    unfold arcLength at hs_int
    linarith
  refine ⟨s, hs, ?_, h_end⟩
  rw [endPt, γ.subArcLength_toFun_of_le hs γ.right_mem_Icc hs.2]
  exact h_end

/-! ### 3. Unit Oriented Tangent Vector -/

/-- Unit oriented tangent vector $\gamma'(s) / \|\gamma'(s)\|$ at parameter $s$. -/
noncomputable def unitTangentAtParam (γ : SmoothRegularCurve n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (γ.speed s)⁻¹ • deriv γ.toFun s

theorem unitTangentAtParam_def (γ : SmoothRegularCurve n) (s : ℝ) :
    γ.unitTangentAtParam s = (γ.speed s)⁻¹ • deriv γ.toFun s := by rfl

@[simp]
theorem restrict_unitTangentAtParam (γ : SmoothRegularCurve n) (c d : ℝ) (hac : γ.a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ γ.b) :
    (γ.restrict c d hac hcd hdb).unitTangentAtParam = γ.unitTangentAtParam := by rfl

/-- Unit oriented tangent vector $\vec{t}(x) \in \mathbb{S}^{n-1}$ at a point $x$ on $\gamma$. -/
noncomputable def unitTangent (γ : SmoothRegularCurve n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  γ.unitTangentAtParam (γ.paramOfPt x)

theorem unitTangent_def (γ : SmoothRegularCurve n) (x : EuclideanSpace ℝ (Fin n)) :
    γ.unitTangent x = γ.unitTangentAtParam (γ.paramOfPt x) := by rfl

@[simp]
theorem unitTangent_toFun (γ : SmoothRegularCurve n) {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    γ.unitTangent (γ.toFun s) = γ.unitTangentAtParam s := by
  rw [unitTangent, γ.paramOfPt_toFun hs]

theorem norm_unitTangentAtParam (γ : SmoothRegularCurve n) {s : ℝ}
    (hs : s ∈ Set.Icc γ.a γ.b) : ‖γ.unitTangentAtParam s‖ = 1 := by
  rw [unitTangentAtParam, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (γ.speed_pos hs)), ← speed, inv_mul_cancel₀ (γ.speed_ne_zero hs)]

theorem unitTangentAtParam_mem_sphere (γ : SmoothRegularCurve n) {s : ℝ}
    (hs : s ∈ Set.Icc γ.a γ.b) : γ.unitTangentAtParam s ∈ Metric.sphere 0 1 := by
  simp [γ.norm_unitTangentAtParam hs]

theorem norm_unitTangent (γ : SmoothRegularCurve n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ γ.imageSet) : ‖γ.unitTangent x‖ = 1 :=
  γ.norm_unitTangentAtParam (γ.paramOfPt_mem_Icc hx)

theorem unitTangent_mem_sphere (γ : SmoothRegularCurve n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ γ.imageSet) : γ.unitTangent x ∈ Metric.sphere 0 1 := by
  simp [γ.norm_unitTangent hx]

theorem continuousOn_unitTangentAtParam (γ : SmoothRegularCurve n) :
    ContinuousOn γ.unitTangentAtParam (Set.Icc γ.a γ.b) :=
  (γ.continuous_speed.continuousOn.inv₀ (fun _ hs ↦ γ.speed_ne_zero hs)).smul
    γ.continuous_deriv.continuousOn

private theorem norm_normalize_sub_normalize_le {v w : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v‖⁻¹ * ‖v - w‖ := by
  have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_w : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hnorm_unit_w : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)),
      inv_mul_cancel₀ hnorm_w]
  have hid : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w =
      ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ * (‖w‖ - ‖v‖)) • (‖w‖⁻¹ • w) := by
    rw [mul_sub, sub_smul, smul_sub, smul_smul, smul_smul,
      mul_assoc, mul_inv_cancel₀ hnorm_w, mul_one,
      inv_mul_cancel₀ hnorm_v.ne', one_mul]
    abel
  rw [hid]
  calc
    ‖‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ * (‖w‖ - ‖v‖)) • (‖w‖⁻¹ • w)‖
      ≤ ‖‖v‖⁻¹ • (v - w)‖ + ‖(‖v‖⁻¹ * (‖w‖ - ‖v‖)) • (‖w‖⁻¹ • w)‖ := norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖v - w‖ + ‖v‖⁻¹ * |‖w‖ - ‖v‖| := by
      rw [norm_smul, norm_smul, hnorm_unit_w, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_pos (inv_pos.mpr hnorm_v)]
    _ ≤ ‖v‖⁻¹ * ‖v - w‖ + ‖v‖⁻¹ * ‖v - w‖ := by
      gcongr
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v w
    _ = 2 * ‖v‖⁻¹ * ‖v - w‖ := by ring

/-- The unit tangent vector map $s \mapsto \gamma'(s) / \|\gamma'(s)\|$ is Lipschitz on $[a, b]$
with a strictly positive Lipschitz constant $K > 0$. -/
theorem exists_lipschitz_unitTangentAtParam (γ : SmoothRegularCurve n) :
    ∃ K : ℝ, 0 < K ∧
      ∀ s ∈ Set.Icc γ.a γ.b, ∀ u ∈ Set.Icc γ.a γ.b,
        ‖γ.unitTangentAtParam s - γ.unitTangentAtParam u‖ ≤ K * |s - u| := by
  obtain ⟨m, _, hm_pos, _, hm_bound⟩ := γ.exists_speed_bounds
  have hne : (Set.Icc γ.a γ.b).Nonempty := Set.nonempty_Icc.mpr γ.hab
  obtain ⟨s₂, _, hmax₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne γ.continuous_deriv_deriv.norm.continuousOn
  let M₂ : ℝ := ‖deriv (deriv γ.toFun) s₂‖
  have hM₂_nonneg : 0 ≤ M₂ := norm_nonneg _
  refine ⟨2 * m⁻¹ * (M₂ + 1), by positivity, fun s hs u hu ↦ ?_⟩
  have hdiff : ∀ t ∈ Set.Icc γ.a γ.b, DifferentiableAt ℝ (deriv γ.toFun) t :=
    fun t _ ↦ γ.differentiable_deriv t
  have hderiv_sub : ‖deriv γ.toFun s - deriv γ.toFun u‖ ≤ M₂ * |s - u| := by
    simpa [Real.norm_eq_abs] using
      (convex_Icc γ.a γ.b).norm_image_sub_le_of_norm_deriv_le hdiff (fun t ht ↦ hmax₂ ht) hu hs
  have hnorm_sub := norm_normalize_sub_normalize_le (γ.regular s hs) (γ.regular u hu)
  have hinv_le : (γ.speed s)⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos (hm_bound s hs).1
  calc
    ‖γ.unitTangentAtParam s - γ.unitTangentAtParam u‖
      ≤ 2 * (γ.speed s)⁻¹ * ‖deriv γ.toFun s - deriv γ.toFun u‖ := hnorm_sub
    _ ≤ 2 * m⁻¹ * ((M₂ + 1) * |s - u|) := by
      gcongr
      calc
        ‖deriv γ.toFun s - deriv γ.toFun u‖ ≤ M₂ * |s - u| := hderiv_sub
        _ ≤ (M₂ + 1) * |s - u| := by gcongr; linarith
    _ = (2 * m⁻¹ * (M₂ + 1)) * |s - u| := by ring

/-! ### 4. Oriented Varifold Functional, Reparameterization, and Pushforward -/

/-- The oriented varifold linear functional associated to $\gamma$ (Equation 3):
$\mu_\gamma(\omega) = \int_a^b \omega(\gamma(s), \vec{t}(\gamma(s)))\,\|\gamma'(s)\|\,ds$. -/
noncomputable def orientedVarifold (γ : SmoothRegularCurve n)
    (ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ s in γ.a..γ.b, ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s

theorem orientedVarifold_def (γ : SmoothRegularCurve n)
    (ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    γ.orientedVarifold ω =
      ∫ s in γ.a..γ.b, ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s := by rfl

theorem continuousOn_orientedVarifold_integrand (γ : SmoothRegularCurve n)
    {ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hω : Continuous ω) :
    ContinuousOn (fun s ↦ ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s)
      (Set.Icc γ.a γ.b) :=
  (hω.comp_continuousOn
    (γ.continuous_toFun.continuousOn.prodMk γ.continuousOn_unitTangentAtParam)).mul
    γ.continuous_speed.continuousOn

theorem intervalIntegrable_orientedVarifold_integrand (γ : SmoothRegularCurve n)
    {ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hω : Continuous ω)
    {c d : ℝ} (hc : c ∈ Set.Icc γ.a γ.b) (hd : d ∈ Set.Icc γ.a γ.b) :
    IntervalIntegrable (fun s ↦ ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s)
      volume c d :=
  ((γ.continuousOn_orientedVarifold_integrand hω).mono
    (uIcc_subset_Icc_of_mem hc hd)).intervalIntegrable

theorem orientedVarifold_add (γ : SmoothRegularCurve n)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hω₁ : Continuous ω₁) (hω₂ : Continuous ω₂) :
    γ.orientedVarifold (ω₁ + ω₂) = γ.orientedVarifold ω₁ + γ.orientedVarifold ω₂ := by
  unfold orientedVarifold
  have h_eq : (fun s ↦ (ω₁ + ω₂) (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s) =
      (fun s ↦ ω₁ (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s +
        ω₂ (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s) := by
    ext s; simp [Pi.add_apply, add_mul]
  rw [h_eq, intervalIntegral.integral_add
    (γ.intervalIntegrable_orientedVarifold_integrand hω₁ γ.left_mem_Icc γ.right_mem_Icc)
    (γ.intervalIntegrable_orientedVarifold_integrand hω₂ γ.left_mem_Icc γ.right_mem_Icc)]

theorem orientedVarifold_smul (γ : SmoothRegularCurve n) (c : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    γ.orientedVarifold (c • ω) = c * γ.orientedVarifold ω := by
  unfold orientedVarifold
  have h_eq : (fun s ↦ (c • ω) (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s) =
      (fun s ↦ c * (ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s)) := by
    ext s; simp [Pi.smul_apply, mul_assoc]
  rw [h_eq, intervalIntegral.integral_const_mul]

theorem orientedVarifold_sub (γ : SmoothRegularCurve n)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hω₁ : Continuous ω₁) (hω₂ : Continuous ω₂) :
    γ.orientedVarifold (ω₁ - ω₂) = γ.orientedVarifold ω₁ - γ.orientedVarifold ω₂ := by
  unfold orientedVarifold
  have h_eq : (fun s ↦ (ω₁ - ω₂) (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s) =
      (fun s ↦ ω₁ (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s -
        ω₂ (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s) := by
    ext s; simp [Pi.sub_apply, sub_mul]
  rw [h_eq, intervalIntegral.integral_sub
    (γ.intervalIntegrable_orientedVarifold_integrand hω₁ γ.left_mem_Icc γ.right_mem_Icc)
    (γ.intervalIntegrable_orientedVarifold_integrand hω₂ γ.left_mem_Icc γ.right_mem_Icc)]

/-- Domain additivity of the oriented varifold functional when splitting $\gamma$ at an
intermediate parameter $c \in [a, b]$. -/
theorem orientedVarifold_split (γ : SmoothRegularCurve n)
    {ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hω : Continuous ω)
    {c : ℝ} (hc : c ∈ Set.Icc γ.a γ.b) :
    γ.orientedVarifold ω =
      (γ.restrict γ.a c le_rfl hc.1 hc.2).orientedVarifold ω +
        (γ.restrict c γ.b hc.1 hc.2 le_rfl).orientedVarifold ω := by
  unfold orientedVarifold
  simp only [restrict_a, restrict_b, restrict_toFun, restrict_unitTangentAtParam, restrict_speed]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (γ.intervalIntegrable_orientedVarifold_integrand hω γ.left_mem_Icc hc)
    (γ.intervalIntegrable_orientedVarifold_integrand hω hc γ.right_mem_Icc)).symm

/-- Orientation-preserving smooth reparameterization $\gamma \circ \tau : [c, d] \to \mathbb{R}^n$
of $\gamma$ by a smooth strictly increasing diffeomorphism $\tau : [c, d] \to [a, b]$. -/
def reparam (γ : SmoothRegularCurve n) (τ : ℝ → ℝ) (c d : ℝ) (hcd : c ≤ d)
    (hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : τ c = γ.a) (hτd : τ d = γ.b)
    (hτ_deriv : ∀ u ∈ Set.Icc c d, 0 < deriv τ u) : SmoothRegularCurve n where
  a := c
  b := d
  hab := hcd
  toFun := γ.toFun ∘ τ
  contDiff := γ.contDiff.comp hτ_smooth
  regular := by
    have hτ_diff : Differentiable ℝ τ := (contDiff_infty_iff_deriv.mp hτ_smooth).1
    have hτ_mono : StrictMonoOn τ (Set.Icc c d) :=
      strictMonoOn_of_deriv_pos (convex_Icc c d) hτ_smooth.continuous.continuousOn
        (fun u hu ↦ hτ_deriv u (interior_subset hu))
    intro u hu
    have hτu : τ u ∈ Set.Icc γ.a γ.b := by
      rw [← hτc, ← hτd]
      exact ⟨hτ_mono.monotoneOn ⟨le_rfl, hcd⟩ hu hu.1, hτ_mono.monotoneOn hu ⟨hcd, le_rfl⟩ hu.2⟩
    rw [deriv.scomp u (γ.differentiable_toFun (τ u)) (hτ_diff u)]
    exact smul_ne_zero (hτ_deriv u hu).ne' (γ.regular (τ u) hτu)
  injOn := by
    have hτ_mono : StrictMonoOn τ (Set.Icc c d) :=
      strictMonoOn_of_deriv_pos (convex_Icc c d) hτ_smooth.continuous.continuousOn
        (fun u hu ↦ hτ_deriv u (interior_subset hu))
    have hmaps : Set.MapsTo τ (Set.Icc c d) (Set.Icc γ.a γ.b) := by
      intro u hu
      rw [← hτc, ← hτd]
      exact ⟨hτ_mono.monotoneOn ⟨le_rfl, hcd⟩ hu hu.1, hτ_mono.monotoneOn hu ⟨hcd, le_rfl⟩ hu.2⟩
    exact γ.injOn.comp hτ_mono.injOn hmaps

theorem reparam_speed (γ : SmoothRegularCurve n) (τ : ℝ → ℝ) (c d : ℝ) (hcd : c ≤ d)
    (hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : τ c = γ.a) (hτd : τ d = γ.b)
    (hτ_deriv : ∀ u ∈ Set.Icc c d, 0 < deriv τ u) {u : ℝ} (hu : u ∈ Set.Icc c d) :
    (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).speed u =
      deriv τ u * γ.speed (τ u) := by
  have hτ_diff : Differentiable ℝ τ := (contDiff_infty_iff_deriv.mp hτ_smooth).1
  change ‖deriv (γ.toFun ∘ τ) u‖ = deriv τ u * ‖deriv γ.toFun (τ u)‖
  rw [deriv.scomp u (γ.differentiable_toFun (τ u)) (hτ_diff u), norm_smul, Real.norm_eq_abs,
    abs_of_pos (hτ_deriv u hu)]

theorem reparam_unitTangentAtParam (γ : SmoothRegularCurve n) (τ : ℝ → ℝ) (c d : ℝ)
    (hcd : c ≤ d) (hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : τ c = γ.a) (hτd : τ d = γ.b)
    (hτ_deriv : ∀ u ∈ Set.Icc c d, 0 < deriv τ u) {u : ℝ} (hu : u ∈ Set.Icc c d) :
    (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).unitTangentAtParam u =
      γ.unitTangentAtParam (τ u) := by
  have hτ_diff : Differentiable ℝ τ := (contDiff_infty_iff_deriv.mp hτ_smooth).1
  rw [unitTangentAtParam, γ.reparam_speed τ c d hcd hτ_smooth hτc hτd hτ_deriv hu]
  change (deriv τ u * γ.speed (τ u))⁻¹ • deriv (γ.toFun ∘ τ) u =
    (γ.speed (τ u))⁻¹ • deriv γ.toFun (τ u)
  rw [deriv.scomp u (γ.differentiable_toFun (τ u)) (hτ_diff u), mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ (hτ_deriv u hu).ne', mul_one]

/-- Parameterization invariance of the oriented varifold functional under orientation-preserving
smooth reparameterizations (Property (iii), Section 3). -/
theorem orientedVarifold_reparam (γ : SmoothRegularCurve n) (τ : ℝ → ℝ) (c d : ℝ)
    (hcd : c ≤ d) (hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : τ c = γ.a) (hτd : τ d = γ.b)
    (hτ_deriv : ∀ u ∈ Set.Icc c d, 0 < deriv τ u)
    (ω : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).orientedVarifold ω =
      γ.orientedVarifold ω := by
  have hτ_diff : Differentiable ℝ τ := (contDiff_infty_iff_deriv.mp hτ_smooth).1
  let g : ℝ → ℝ := fun s ↦ ω (γ.toFun s, γ.unitTangentAtParam s) * γ.speed s
  unfold orientedVarifold
  have hcongr :
      (∫ u in c..d,
        ω ((γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).toFun u,
          (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).unitTangentAtParam u) *
          (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).speed u) =
      ∫ u in c..d, (g ∘ τ) u * deriv τ u := by
    refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
    rw [Set.uIcc_of_le hcd] at hu
    rw [γ.reparam_unitTangentAtParam τ c d hcd hτ_smooth hτc hτd hτ_deriv hu,
      γ.reparam_speed τ c d hcd hτ_smooth hτc hτd hτ_deriv hu]
    change ω (γ.toFun (τ u), γ.unitTangentAtParam (τ u)) * (deriv τ u * γ.speed (τ u)) =
      (ω (γ.toFun (τ u), γ.unitTangentAtParam (τ u)) * γ.speed (τ u)) * deriv τ u
    ring
  rw [show (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).a = c from rfl,
    show (γ.reparam τ c d hcd hτ_smooth hτc hτd hτ_deriv).b = d from rfl, hcongr]
  rw [intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    hτ_smooth.continuous.continuousOn
    (fun u _ ↦ (hτ_diff u).hasDerivAt)
    (fun u hu ↦ (hτ_deriv u ⟨(le_min le_rfl hcd).trans hu.1.le,
      hu.2.le.trans (max_le hcd le_rfl)⟩).le)]
  rw [hτc, hτd]

/-- Ambient smooth pushforward $\phi \cdot \gamma = \phi \circ \gamma$ of a smooth regular curve
$\gamma$ by a smooth map $\phi : \mathbb{R}^n \to \mathbb{R}^n$ that is injective on the trace
of $\gamma$ and has non-vanishing pushforward tangent along $\gamma$. -/
def compMap (γ : SmoothRegularCurve n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_reg : ∀ s ∈ Set.Icc γ.a γ.b, fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) ≠ 0)
    (hφ_inj : Set.InjOn φ γ.imageSet) : SmoothRegularCurve n where
  a := γ.a
  b := γ.b
  hab := γ.hab
  toFun := φ ∘ γ.toFun
  contDiff := hφ_smooth.comp γ.contDiff
  regular := by
    intro s hs
    have hφ_diff : DifferentiableAt ℝ φ (γ.toFun s) :=
      (hφ_smooth.differentiable (by simp)) (γ.toFun s)
    have hcomp := (hφ_diff.hasFDerivAt.comp_hasDerivAt s (γ.differentiable_toFun s).hasDerivAt)
    rw [hcomp.deriv]
    exact hφ_reg s hs
  injOn := hφ_inj.comp γ.injOn (fun _ hs ↦ γ.toFun_mem_imageSet hs)

@[simp]
theorem compMap_a (γ : SmoothRegularCurve n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_reg : ∀ s ∈ Set.Icc γ.a γ.b, fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) ≠ 0)
    (hφ_inj : Set.InjOn φ γ.imageSet) :
    (γ.compMap φ hφ_smooth hφ_reg hφ_inj).a = γ.a := by rfl

@[simp]
theorem compMap_b (γ : SmoothRegularCurve n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_reg : ∀ s ∈ Set.Icc γ.a γ.b, fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) ≠ 0)
    (hφ_inj : Set.InjOn φ γ.imageSet) :
    (γ.compMap φ hφ_smooth hφ_reg hφ_inj).b = γ.b := by rfl

@[simp]
theorem compMap_toFun (γ : SmoothRegularCurve n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_reg : ∀ s ∈ Set.Icc γ.a γ.b, fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) ≠ 0)
    (hφ_inj : Set.InjOn φ γ.imageSet) :
    (γ.compMap φ hφ_smooth hφ_reg hφ_inj).toFun = φ ∘ γ.toFun := by rfl

theorem deriv_compMap_toFun (γ : SmoothRegularCurve n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_reg : ∀ s ∈ Set.Icc γ.a γ.b, fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) ≠ 0)
    (hφ_inj : Set.InjOn φ γ.imageSet) (s : ℝ) :
    deriv (γ.compMap φ hφ_smooth hφ_reg hφ_inj).toFun s =
      fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) := by
  have hφ_diff : DifferentiableAt ℝ φ (γ.toFun s) :=
    (hφ_smooth.differentiable (by simp)) (γ.toFun s)
  exact (hφ_diff.hasFDerivAt.comp_hasDerivAt s (γ.differentiable_toFun s).hasDerivAt).deriv

/-- Ambient smooth pushforward $\phi \cdot \gamma = \phi \circ \gamma$ along a global $C^\infty$
diffeomorphism $\phi : \mathbb{R}^n \to \mathbb{R}^n$ with $C^\infty$ inverse $\psi$. -/
def compDiffeo (γ : SmoothRegularCurve n)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψφ : ∀ x, ψ (φ x) = x) : SmoothRegularCurve n :=
  γ.compMap φ hφ
    (fun s hs hzero ↦ γ.regular s hs <| by
      have hφd : DifferentiableAt ℝ φ (γ.toFun s) := (hφ.differentiable (by simp)) _
      have hψd : DifferentiableAt ℝ ψ (φ (γ.toFun s)) := (hψ.differentiable (by simp)) _
      have hcomp := hψd.hasFDerivAt.comp (γ.toFun s) hφd.hasFDerivAt
      have hid : ψ ∘ φ = id := funext hψφ
      rw [hid] at hcomp
      have heq := hcomp.unique (hasFDerivAt_id (γ.toFun s))
      have hval := congrArg (fun L ↦ L (deriv γ.toFun s)) heq
      simpa [hzero] using hval.symm)
    (fun x _ y _ hxy ↦ by simpa [hψφ] using congrArg ψ hxy)

@[simp]
theorem compDiffeo_a (γ : SmoothRegularCurve n)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψφ : ∀ x, ψ (φ x) = x) :
    (γ.compDiffeo φ ψ hφ hψ hψφ).a = γ.a := by rfl

@[simp]
theorem compDiffeo_b (γ : SmoothRegularCurve n)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψφ : ∀ x, ψ (φ x) = x) :
    (γ.compDiffeo φ ψ hφ hψ hψφ).b = γ.b := by rfl

@[simp]
theorem compDiffeo_toFun (γ : SmoothRegularCurve n)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψφ : ∀ x, ψ (φ x) = x) :
    (γ.compDiffeo φ ψ hφ hψ hψφ).toFun = φ ∘ γ.toFun := by rfl

theorem deriv_compDiffeo_toFun (γ : SmoothRegularCurve n)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψφ : ∀ x, ψ (φ x) = x) (s : ℝ) :
    deriv (γ.compDiffeo φ ψ hφ hψ hψφ).toFun s =
      fderiv ℝ φ (γ.toFun s) (deriv γ.toFun s) :=
  γ.deriv_compMap_toFun φ hφ _ _ s

/-! ### 5. Congruence Helpers -/

theorem speed_congr {γ₁ γ₂ : SmoothRegularCurve n} {s : ℝ}
    (hderiv : deriv γ₁.toFun s = deriv γ₂.toFun s) : γ₁.speed s = γ₂.speed s := by
  rw [speed_def, speed_def, hderiv]

theorem unitTangentAtParam_congr {γ₁ γ₂ : SmoothRegularCurve n} {s : ℝ}
    (hderiv : deriv γ₁.toFun s = deriv γ₂.toFun s) :
    γ₁.unitTangentAtParam s = γ₂.unitTangentAtParam s := by
  rw [unitTangentAtParam_def, unitTangentAtParam_def, speed_congr hderiv, hderiv]

theorem imageSet_congr {γ₁ γ₂ : SmoothRegularCurve n} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s) : γ₁.imageSet = γ₂.imageSet := by
  rw [imageSet_def, imageSet_def, ← ha, ← hb]
  exact Set.image_congr hfun

theorem arcLength_congr {γ₁ γ₂ : SmoothRegularCurve n} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₂.toFun s) :
    γ₁.arcLength = γ₂.arcLength := by
  rw [arcLength_def, arcLength_def, ← ha, ← hb]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le γ₁.hab] at hs
  exact speed_congr (hderiv s hs)

theorem paramOfPt_congr {γ₁ γ₂ : SmoothRegularCurve n} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ γ₁.imageSet) : γ₁.paramOfPt x = γ₂.paramOfPt x := by
  have hx₂ : x ∈ γ₂.imageSet := imageSet_congr ha hb hfun ▸ hx
  have hs₁ : γ₁.paramOfPt x ∈ Set.Icc γ₁.a γ₁.b := γ₁.paramOfPt_mem_Icc hx
  have hs₂ : γ₂.paramOfPt x ∈ Set.Icc γ₁.a γ₁.b := by rw [ha, hb]; exact γ₂.paramOfPt_mem_Icc hx₂
  refine γ₁.injOn hs₁ hs₂ ?_
  rw [γ₁.toFun_paramOfPt hx, hfun _ hs₂, γ₂.toFun_paramOfPt hx₂]

theorem unitTangent_congr {γ₁ γ₂ : SmoothRegularCurve n} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₂.toFun s)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ γ₁.imageSet) :
    γ₁.unitTangent x = γ₂.unitTangent x := by
  rw [unitTangent_def, unitTangent_def, ← paramOfPt_congr ha hb hfun hx]
  exact unitTangentAtParam_congr (hderiv _ (γ₁.paramOfPt_mem_Icc hx))

theorem subArcLength_congr {γ₁ γ₂ : SmoothRegularCurve n} (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b)
    (hfun : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.toFun s = γ₂.toFun s)
    (hderiv : ∀ s ∈ Set.Icc γ₁.a γ₁.b, deriv γ₁.toFun s = deriv γ₂.toFun s)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ γ₁.imageSet) (hy : y ∈ γ₁.imageSet) :
    γ₁.subArcLength x y = γ₂.subArcLength x y := by
  have h_int : ∀ s ∈ Set.Icc γ₁.a γ₁.b, γ₁.arcLengthFromStart s = γ₂.arcLengthFromStart s := by
    intro s hs
    rw [arcLengthFromStart_def, arcLengthFromStart_def, ← ha]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hu
    exact speed_congr (hderiv u ⟨hu.1, hu.2.trans hs.2⟩)
  rw [subArcLength_def, subArcLength_def, ← paramOfPt_congr ha hb hfun hx,
    ← paramOfPt_congr ha hb hfun hy, h_int _ (γ₁.paramOfPt_mem_Icc hy),
    h_int _ (γ₁.paramOfPt_mem_Icc hx)]

end SmoothRegularCurve

end Papers.arxiv_2507_11313
