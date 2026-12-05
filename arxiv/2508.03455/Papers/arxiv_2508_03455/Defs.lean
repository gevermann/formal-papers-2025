module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Fully Semi-Lagrangian Diffusive Conservation Schemes

This module establishes the canonical mathematical carriers, periodic Sobolev spaces, norms,
spatial meshes, spline and Hermite interpolation predicates, semi-Lagrangian splitting operators,
truncation error functionals, and partial Bell polynomials for `arXiv:2508.03455v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.periodicLift`, `periodicIteratedDeriv`, `periodicDeriv`: 1-periodic
  lifts and iterated spatial derivatives on `UnitAddCircle`.
* `Papers.arxiv_2508_03455.lpNormT`, `sobolevSeminormT`, `sobolevNormT`, `hsStarNorm`,
  `hsWeightedNorm`, `wInftyNormT`, `wInftySeminormR`, `wInftyNormR`: periodic and real Lebesgue
  and Sobolev norms.
* `Papers.arxiv_2508_03455.MemPeriodicHs`, `MemPeriodicWInfty`, `MemWInftyR`: periodic $H^s$
  and $W^{s,\infty}$ membership predicates.
* `Papers.arxiv_2508_03455.PeriodicMesh`, `MemPiecewisePolySpace`, `IsPeriodicSplineInterp`,
  `IsPeriodicHermiteInterp`, `HasOrthogonalSeminorm`, `HasL2InterpBound`, `HasHsInterpBound`,
  `IsHsProjection`: spatial grids, piecewise polynomial spaces $V_h^{k,l}$, and interpolation
  operator properties `(P1)`–`(P3)`.
* `Papers.arxiv_2508_03455.approxChar`, `diffusiveStep`, `advectiveThreshold`,
  `IsAdvectiveFixedPoint`, `advectiveStep`, `semiLagrangianIter`, `printedSemiLagrangianStep`,
  `IsGridSemiLagrangianSeq`: semi-Lagrangian characteristic, diffusive, advective, and full-step
  scheme operators.
* `Papers.arxiv_2508_03455.IsDiffusiveConservationSolution`, `SolutionBochnerRegularity`,
  `truncationError`: advection-diffusion initial value problem, space-time
  regularity, and consistency truncation error.
* `Papers.arxiv_2508_03455.bellIndices`, `bellCoeff`, `bellPoly`, `bellJet`, `periodicBellJet`:
  partial Bell polynomials and Faà di Bruno jets.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Sections 1–3 and Appendix A.

## Formalization Notes

* In `\label{SL-V}` and `\label{SL-V-Hermite}`, the printed operator order
  $\mathcal{I}_h(\mathcal{S}_{\Delta t}^{\mathrm{V}}(\mathcal{S}_{\Delta t}^{\mathrm{A}} v))$
  reverses the diffusive-then-advective composition
  $\mathcal{I}_h(\mathcal{S}_{\Delta t}^{\mathrm{A}}(\mathcal{S}_{\Delta t}^{\mathrm{V}} v))$
  determined by the grid scheme `\label{dSL-V}`, Section 3.1 `\label{def_tau}`, Section 3.2, and
  the proofs of `\label{thm:1}` and `\label{thm:2}`. Both `semiLagrangianIter` and
  `printedSemiLagrangianStep` are defined here for comparison.
* Abstract interpolation properties `(P1)`–`(P3)` are paired with `IsHsProjection` (linearity and
  idempotence $\mathcal{I}_h^2 = \mathcal{I}_h$ on $H^s(\mathbb{T})$), which is required for
  `\label{2-2}`, and `\label{lem:w}`; see `Papers/arxiv_2508_03455/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set
open scoped ENNReal ContDiff

/-! ### 1. Periodic domain $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, lifts, and derivatives -/

/-- The 1-periodic lift of a function $v : \mathbb{T} \to \mathbb{R}$ to $\mathbb{R}$. -/
def periodicLift (v : UnitAddCircle → ℝ) (x : ℝ) : ℝ :=
  v (x : UnitAddCircle)

theorem periodicLift_def (v : UnitAddCircle → ℝ) :
    periodicLift v = fun x : ℝ ↦ v (x : UnitAddCircle) := by rfl

@[simp]
theorem periodicLift_apply (v : UnitAddCircle → ℝ) (x : ℝ) :
    periodicLift v x = v (x : UnitAddCircle) := by rfl

/-- Every `periodicLift v` is 1-periodic on $\mathbb{R}$. -/
theorem periodic_periodicLift (v : UnitAddCircle → ℝ) :
    Function.Periodic (periodicLift v) 1 := by
  intro x
  simp [periodicLift]

/-- The $k$-th spatial derivative $\partial_x^k v : \mathbb{T} \to \mathbb{R}$ obtained by
descending `iteratedDeriv k (periodicLift v)` along the quotient $\mathbb{R} \to \mathbb{T}$. -/
noncomputable def periodicIteratedDeriv (k : ℕ) (v : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  Function.Periodic.lift (Function.Periodic.iteratedDeriv (periodic_periodicLift v) k)

theorem periodicIteratedDeriv_def (k : ℕ) (v : UnitAddCircle → ℝ) :
    periodicIteratedDeriv k v =
      Function.Periodic.lift (Function.Periodic.iteratedDeriv (periodic_periodicLift v) k) := by
  rfl

@[simp]
theorem periodicIteratedDeriv_coe (k : ℕ) (v : UnitAddCircle → ℝ) (x : ℝ) :
    periodicIteratedDeriv k v (x : UnitAddCircle) = iteratedDeriv k (periodicLift v) x := by
  rw [periodicIteratedDeriv_def]
  exact Function.Periodic.lift_coe _ x

@[simp]
theorem periodicIteratedDeriv_zero (v : UnitAddCircle → ℝ) :
    periodicIteratedDeriv 0 v = v := by
  ext x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp

theorem periodicLift_periodicIteratedDeriv (k : ℕ) (v : UnitAddCircle → ℝ) :
    periodicLift (periodicIteratedDeriv k v) = iteratedDeriv k (periodicLift v) := by
  ext x
  simp

/-- First spatial derivative $\partial_x v : \mathbb{T} \to \mathbb{R}$. -/
noncomputable def periodicDeriv (v : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  periodicIteratedDeriv 1 v

theorem periodicDeriv_def (v : UnitAddCircle → ℝ) :
    periodicDeriv v = periodicIteratedDeriv 1 v := by rfl

@[simp]
theorem periodicDeriv_coe (v : UnitAddCircle → ℝ) (x : ℝ) :
    periodicDeriv v (x : UnitAddCircle) = deriv (periodicLift v) x := by
  simp [periodicDeriv_def, iteratedDeriv_one]

/-- Haar measure on `UnitAddCircle` agrees with `volume`. -/
theorem volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simpa using h

/-- `UnitAddCircle` has total volume $1$. -/
theorem volume_unitAddCircle_univ :
    (volume : Measure UnitAddCircle) Set.univ = 1 := by
  rw [volume_unitAddCircle_eq_haar]
  exact measure_univ

/-! ### 2. Lebesgue and Sobolev norms and function spaces -/

/-- The $L^p(\mathbb{T})$ norm $\|v\|_{0,p}$ with respect to Haar/Lebesgue measure on
`UnitAddCircle`. -/
noncomputable def lpNormT (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) : ℝ :=
  MeasureTheory.lpNorm v p (volume : Measure UnitAddCircle)

/-- Unfolding identity for `lpNormT`. -/
theorem lpNormT_def (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    lpNormT p v = MeasureTheory.lpNorm v p (volume : Measure UnitAddCircle) := by rfl

/-- Nonnegativity of `lpNormT`. -/
theorem lpNormT_nonneg (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) : 0 ≤ lpNormT p v :=
  MeasureTheory.lpNorm_nonneg

/-- The periodic Sobolev seminorm $|v|_{s,p} = \|\partial_x^s v\|_{0,p}$ on $\mathbb{T}$. -/
noncomputable def sobolevSeminormT (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) : ℝ :=
  lpNormT p (periodicIteratedDeriv s v)

/-- Unfolding identity for `sobolevSeminormT`. -/
theorem sobolevSeminormT_def (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT s p v = lpNormT p (periodicIteratedDeriv s v) := by rfl

@[simp]
theorem sobolevSeminormT_zero (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT 0 p v = lpNormT p v := by
  simp [sobolevSeminormT_def]

/-- Nonnegativity of `sobolevSeminormT`. -/
theorem sobolevSeminormT_nonneg (s : ℕ) (p : ℝ≥0∞) (v : UnitAddCircle → ℝ) :
    0 ≤ sobolevSeminormT s p v :=
  lpNormT_nonneg p _

/-- The full $H^s(\mathbb{T})$ norm $\|v\|_{s,2} = (\sum_{k=0}^s |v|_{k,2}^2)^{1/2}$. -/
noncomputable def sobolevNormT (s : ℕ) (v : UnitAddCircle → ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 v ^ 2)

/-- Unfolding identity for `sobolevNormT`. -/
theorem sobolevNormT_def (s : ℕ) (v : UnitAddCircle → ℝ) :
    sobolevNormT s v = Real.sqrt (∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 v ^ 2) := by rfl

/-- Nonnegativity of `sobolevNormT`. -/
theorem sobolevNormT_nonneg (s : ℕ) (v : UnitAddCircle → ℝ) : 0 ≤ sobolevNormT s v := by
  rw [sobolevNormT_def]
  exact Real.sqrt_nonneg _

/-- Squared $H^s(\mathbb{T})$ norm as a sum of squared seminorms. -/
theorem sobolevNormT_sq (s : ℕ) (v : UnitAddCircle → ℝ) :
    sobolevNormT s v ^ 2 = ∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 v ^ 2 := by
  rw [sobolevNormT_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The equivalent $H^s(\mathbb{T})$ norm $\|v\|_{s,2,*} = (\|v\|_{0,2}^2 + |v|_{s,2}^2)^{1/2}$. -/
noncomputable def hsStarNorm (s : ℕ) (v : UnitAddCircle → ℝ) : ℝ :=
  Real.sqrt (lpNormT 2 v ^ 2 + sobolevSeminormT s 2 v ^ 2)

/-- Unfolding identity for `hsStarNorm`. -/
theorem hsStarNorm_def (s : ℕ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s v = Real.sqrt (lpNormT 2 v ^ 2 + sobolevSeminormT s 2 v ^ 2) := by rfl

/-- Nonnegativity of `hsStarNorm`. -/
theorem hsStarNorm_nonneg (s : ℕ) (v : UnitAddCircle → ℝ) : 0 ≤ hsStarNorm s v := by
  rw [hsStarNorm_def]
  exact Real.sqrt_nonneg _

/-- Squared `hsStarNorm` identity. -/
theorem hsStarNorm_sq (s : ℕ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s v ^ 2 = lpNormT 2 v ^ 2 + sobolevSeminormT s 2 v ^ 2 := by
  rw [hsStarNorm_def]
  exact Real.sq_sqrt (by positivity)

/-- The mesh-and-timestep weighted $H^s(\mathbb{T})$ norm
$\|v\|_{s,2,\Delta} = (\|v\|_{0,2}^2 + (h^{2s}/\Delta t) |v|_{s,2}^2)^{1/2}$. -/
noncomputable def hsWeightedNorm (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ) : ℝ :=
  Real.sqrt (lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 v ^ 2)

/-- Unfolding identity for `hsWeightedNorm`. -/
theorem hsWeightedNorm_def (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ) :
    hsWeightedNorm s h dt v =
      Real.sqrt (lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 v ^ 2) := by rfl

/-- Nonnegativity of `hsWeightedNorm`. -/
theorem hsWeightedNorm_nonneg (s : ℕ) (h dt : ℝ) (v : UnitAddCircle → ℝ) :
    0 ≤ hsWeightedNorm s h dt v := by
  rw [hsWeightedNorm_def]
  exact Real.sqrt_nonneg _

/-- Squared `hsWeightedNorm` identity for $h \ge 0$ and $\Delta t > 0$. -/
theorem hsWeightedNorm_sq {h dt : ℝ} (s : ℕ) (hh : 0 ≤ h) (hdt : 0 < dt)
    (v : UnitAddCircle → ℝ) :
    hsWeightedNorm s h dt v ^ 2 =
      lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * sobolevSeminormT s 2 v ^ 2 := by
  rw [hsWeightedNorm_def]
  apply Real.sq_sqrt
  positivity

/-- The periodic $W^{s,\infty}(\mathbb{T})$ norm $\max_{0 \le k \le s} |v|_{k,\infty}$. -/
noncomputable def wInftyNormT (s : ℕ) (v : UnitAddCircle → ℝ) : ℝ :=
  (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ sobolevSeminormT k ∞ v)

/-- Unfolding identity for `wInftyNormT`. -/
theorem wInftyNormT_def (s : ℕ) (v : UnitAddCircle → ℝ) :
    wInftyNormT s v =
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ sobolevSeminormT k ∞ v) := by rfl

/-- Each seminorm $|v|_{k,\infty}$ for $k \le s$ is bounded by $\|v\|_{s,\infty}$. -/
theorem sobolevSeminormT_top_le_wInftyNormT {s k : ℕ} (hk : k ≤ s) (v : UnitAddCircle → ℝ) :
    sobolevSeminormT k ∞ v ≤ wInftyNormT s v := by
  rw [wInftyNormT_def]
  exact Finset.le_sup' (fun j ↦ sobolevSeminormT j ∞ v)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Nonnegativity of `wInftyNormT`. -/
theorem wInftyNormT_nonneg (s : ℕ) (v : UnitAddCircle → ℝ) : 0 ≤ wInftyNormT s v :=
  (sobolevSeminormT_nonneg 0 ∞ v).trans (sobolevSeminormT_top_le_wInftyNormT (Nat.zero_le s) v)

/-- The $W^{k,\infty}(\mathbb{R})$ seminorm
$|f|_{k,\infty} = \|\partial_\xi^k f\|_{L^\infty(\mathbb{R})}$ for a real-valued flux
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def wInftySeminormR (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  MeasureTheory.lpNorm (iteratedDeriv k f) ∞ (volume : Measure ℝ)

/-- Unfolding identity for `wInftySeminormR`. -/
theorem wInftySeminormR_def (k : ℕ) (f : ℝ → ℝ) :
    wInftySeminormR k f = MeasureTheory.lpNorm (iteratedDeriv k f) ∞ (volume : Measure ℝ) := by rfl

/-- Nonnegativity of `wInftySeminormR`. -/
theorem wInftySeminormR_nonneg (k : ℕ) (f : ℝ → ℝ) : 0 ≤ wInftySeminormR k f := by
  rw [wInftySeminormR_def]
  exact MeasureTheory.lpNorm_nonneg

/-- The $W^{s,\infty}(\mathbb{R})$ norm $\max_{0 \le k \le s} |f|_{k,\infty}$. -/
noncomputable def wInftyNormR (s : ℕ) (f : ℝ → ℝ) : ℝ :=
  (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ wInftySeminormR k f)

/-- Unfolding identity for `wInftyNormR`. -/
theorem wInftyNormR_def (s : ℕ) (f : ℝ → ℝ) :
    wInftyNormR s f =
      (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ wInftySeminormR k f) := by rfl

/-- Each seminorm $|f|_{k,\infty}$ for $k \le s$ is bounded by $\|f\|_{s,\infty}$. -/
theorem wInftySeminormR_le_wInftyNormR {s k : ℕ} (hk : k ≤ s) (f : ℝ → ℝ) :
    wInftySeminormR k f ≤ wInftyNormR s f := by
  rw [wInftyNormR_def]
  exact Finset.le_sup' (fun j ↦ wInftySeminormR j f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Nonnegativity of `wInftyNormR`. -/
theorem wInftyNormR_nonneg (s : ℕ) (f : ℝ → ℝ) : 0 ≤ wInftyNormR s f :=
  (wInftySeminormR_nonneg 0 f).trans (wInftySeminormR_le_wInftyNormR (Nat.zero_le s) f)

/-- Monotonicity of `wInftyNormR` in the differentiation order $s$. -/
theorem wInftyNormR_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (f : ℝ → ℝ) :
    wInftyNormR s₁ f ≤ wInftyNormR s₂ f := by
  rw [wInftyNormR_def]
  apply Finset.sup'_le
  intro k hk
  exact wInftySeminormR_le_wInftyNormR ((Finset.mem_range_succ_iff.mp hk).trans h) f

/-- Membership in the periodic Sobolev space $H^s(\mathbb{T})$ for continuous representatives:
at order $0$ this is $L^2(\mathbb{T})$, and at order $m + 1$ the 1-periodic lift is $C^m$ with
locally absolutely continuous $m$-th derivative whose $(m+1)$-th derivative lies in
$L^2(\mathbb{T})$. -/
def MemPeriodicHs (s : ℕ) (v : UnitAddCircle → ℝ) : Prop :=
  match s with
  | 0 => MeasureTheory.MemLp v 2 (volume : Measure UnitAddCircle)
  | m + 1 =>
      ContDiff ℝ m (periodicLift v) ∧
      (∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv m (periodicLift v)) a b) ∧
      MeasureTheory.MemLp (periodicIteratedDeriv (m + 1) v) 2 (volume : Measure UnitAddCircle)

@[simp]
theorem memPeriodicHs_zero_iff (v : UnitAddCircle → ℝ) :
    MemPeriodicHs 0 v ↔ MeasureTheory.MemLp v 2 (volume : Measure UnitAddCircle) := by rfl

@[simp]
theorem memPeriodicHs_succ_iff (m : ℕ) (v : UnitAddCircle → ℝ) :
    MemPeriodicHs (m + 1) v ↔
      ContDiff ℝ m (periodicLift v) ∧
      (∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv m (periodicLift v)) a b) ∧
      MeasureTheory.MemLp (periodicIteratedDeriv (m + 1) v) 2 (volume : Measure UnitAddCircle) := by
  rfl

/-- Membership in the periodic Sobolev space $W^{s,\infty}(\mathbb{T})$. -/
def MemPeriodicWInfty (s : ℕ) (v : UnitAddCircle → ℝ) : Prop :=
  match s with
  | 0 => MeasureTheory.MemLp v ∞ (volume : Measure UnitAddCircle)
  | m + 1 =>
      ContDiff ℝ m (periodicLift v) ∧
      (∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv m (periodicLift v)) a b) ∧
      MeasureTheory.MemLp (periodicIteratedDeriv (m + 1) v) ∞ (volume : Measure UnitAddCircle)

@[simp]
theorem memPeriodicWInfty_zero_iff (v : UnitAddCircle → ℝ) :
    MemPeriodicWInfty 0 v ↔ MeasureTheory.MemLp v ∞ (volume : Measure UnitAddCircle) := by rfl

@[simp]
theorem memPeriodicWInfty_succ_iff (m : ℕ) (v : UnitAddCircle → ℝ) :
    MemPeriodicWInfty (m + 1) v ↔
      ContDiff ℝ m (periodicLift v) ∧
      (∀ a b : ℝ, a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv m (periodicLift v)) a b) ∧
      MeasureTheory.MemLp (periodicIteratedDeriv (m + 1) v) ∞ (volume : Measure UnitAddCircle) := by
  rfl

/-- Membership in $W^{s,\infty}(\mathbb{R})$ for flux functions $f : \mathbb{R} \to \mathbb{R}$.
Every $f_{\mathbb{T}} \in W^{s,\infty}(\mathbb{T})$ lifts via `periodicLift` to an element of
`MemWInftyR s` with identical seminorms and norm. -/
def MemWInftyR (s : ℕ) (f : ℝ → ℝ) : Prop :=
  match s with
  | 0 => MeasureTheory.MemLp f ∞ (volume : Measure ℝ)
  | m + 1 =>
      ContDiff ℝ m f ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b) ∧
      ∀ k ≤ m + 1, MeasureTheory.MemLp (iteratedDeriv k f) ∞ (volume : Measure ℝ)

@[simp]
theorem memWInftyR_zero_iff (f : ℝ → ℝ) :
    MemWInftyR 0 f ↔ MeasureTheory.MemLp f ∞ (volume : Measure ℝ) := by rfl

@[simp]
theorem memWInftyR_succ_iff (m : ℕ) (f : ℝ → ℝ) :
    MemWInftyR (m + 1) f ↔
      ContDiff ℝ m f ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b) ∧
      ∀ k ≤ m + 1, MeasureTheory.MemLp (iteratedDeriv k f) ∞ (volume : Measure ℝ) := by rfl

/-! ### 3. Spatial grids, piecewise polynomial spaces $V_h^{k,l}$, and interpolation operators -/

/-- A spatial partition $0 = x_0 < x_1 < \cdots < x_{N_x} = 1$ of the fundamental domain
$[0, 1]$ of $\mathbb{T}$. -/
@[ext]
structure PeriodicMesh (Nx : ℕ) where
  /-- Ordered node coordinates $x_0, \ldots, x_{N_x} \in [0, 1]$. -/
  nodes : Fin (Nx + 1) → ℝ
  /-- Positive number of mesh cells $N_x \ge 1$. -/
  pos : 0 < Nx
  /-- Left endpoint $x_0 = 0$. -/
  nodes_zero : nodes 0 = 0
  /-- Right endpoint $x_{N_x} = 1$. -/
  nodes_last : nodes (Fin.last Nx) = 1
  /-- Strictly increasing node coordinates. -/
  strictMono : StrictMono nodes

/-- The $m$-th closed cell $E_m = [x_m, x_{m+1}]$ of a `PeriodicMesh`. -/
def PeriodicMesh.cell {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) : Set ℝ :=
  Set.Icc (mesh.nodes m.castSucc) (mesh.nodes m.succ)

/-- Unfolding identity for `PeriodicMesh.cell`. -/
theorem PeriodicMesh.cell_def {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) :
    mesh.cell m = Set.Icc (mesh.nodes m.castSucc) (mesh.nodes m.succ) := by rfl

/-- Length $x_{m+1} - x_m$ of the $m$-th mesh cell. -/
def PeriodicMesh.cellLen {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) : ℝ :=
  mesh.nodes m.succ - mesh.nodes m.castSucc

/-- Unfolding identity for `PeriodicMesh.cellLen`. -/
theorem PeriodicMesh.cellLen_def {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) :
    mesh.cellLen m = mesh.nodes m.succ - mesh.nodes m.castSucc := by rfl

/-- Positivity of every cell length in a `PeriodicMesh`. -/
theorem PeriodicMesh.cellLen_pos {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) :
    0 < mesh.cellLen m := by
  rw [PeriodicMesh.cellLen_def]
  exact sub_pos.mpr (mesh.strictMono m.castSucc_lt_succ)

/-- Maximum cell width $h = \max_m (x_{m+1} - x_m)$ of a `PeriodicMesh`. -/
def PeriodicMesh.meshSize {Nx : ℕ} (mesh : PeriodicMesh Nx) : ℝ :=
  (Finset.univ : Finset (Fin Nx)).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, mesh.pos⟩⟩) mesh.cellLen

/-- Unfolding identity for `PeriodicMesh.meshSize`. -/
theorem PeriodicMesh.meshSize_def {Nx : ℕ} (mesh : PeriodicMesh Nx) :
    mesh.meshSize =
      (Finset.univ : Finset (Fin Nx)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, mesh.pos⟩⟩) mesh.cellLen := by rfl

/-- Every cell width is bounded by `mesh.meshSize`. -/
theorem PeriodicMesh.cellLen_le_meshSize {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) :
    mesh.cellLen m ≤ mesh.meshSize := by
  rw [PeriodicMesh.meshSize_def]
  exact Finset.le_sup' mesh.cellLen (Finset.mem_univ m)

/-- Positivity of `mesh.meshSize`. -/
theorem PeriodicMesh.meshSize_pos {Nx : ℕ} (mesh : PeriodicMesh Nx) :
    0 < mesh.meshSize :=
  (mesh.cellLen_pos ⟨0, mesh.pos⟩).trans_le (mesh.cellLen_le_meshSize ⟨0, mesh.pos⟩)

/-- The $m$-th active grid node $x_{m+1} \in \mathbb{T}$ ($m \in \{0, \ldots, N_x - 1\}$,
corresponding to $x_1, \ldots, x_{N_x}$). -/
def PeriodicMesh.gridPoint {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) : UnitAddCircle :=
  (mesh.nodes m.succ : UnitAddCircle)

/-- Unfolding identity for `PeriodicMesh.gridPoint`. -/
theorem PeriodicMesh.gridPoint_def {Nx : ℕ} (mesh : PeriodicMesh Nx) (m : Fin Nx) :
    mesh.gridPoint m = (mesh.nodes m.succ : UnitAddCircle) := by rfl

/-- Membership in the periodic piecewise polynomial space
$V_h^{k,l} = \{v \in C^k(\mathbb{T}) \mid v|_{E_m} \in \mathbb{P}_l(E_m)\}$. -/
def MemPiecewisePolySpace {Nx : ℕ} (mesh : PeriodicMesh Nx) (k l : ℕ)
    (v : UnitAddCircle → ℝ) : Prop :=
  ContDiff ℝ k (periodicLift v) ∧
    ∀ m : Fin Nx, ∃ p : Polynomial ℝ, p.natDegree ≤ l ∧
      ∀ x ∈ mesh.cell m, periodicLift v x = p.eval x

@[simp]
theorem memPiecewisePolySpace_iff {Nx : ℕ} (mesh : PeriodicMesh Nx) (k l : ℕ)
    (v : UnitAddCircle → ℝ) :
    MemPiecewisePolySpace mesh k l v ↔
      ContDiff ℝ k (periodicLift v) ∧
        ∀ m : Fin Nx, ∃ p : Polynomial ℝ, p.natDegree ≤ l ∧
          ∀ x ∈ mesh.cell m, periodicLift v x = p.eval x := by rfl

/-- Specification of the periodic spline interpolation operator
$\mathcal{I}_h^{\mathrm{S}} : C(\mathbb{T}) \to V_h^{2s-2, 2s-1}$ of degree $2s - 1$. -/
def IsPeriodicSplineInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  1 ≤ s ∧ ∀ v : UnitAddCircle → ℝ, Continuous v →
    MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) (Ih v) ∧
      ∀ m : Fin Nx, Ih v (mesh.gridPoint m) = v (mesh.gridPoint m)

@[simp]
theorem isPeriodicSplineInterp_iff {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    IsPeriodicSplineInterp mesh s Ih ↔
      1 ≤ s ∧ ∀ v : UnitAddCircle → ℝ, Continuous v →
        MemPiecewisePolySpace mesh (2 * s - 2) (2 * s - 1) (Ih v) ∧
          ∀ m : Fin Nx, Ih v (mesh.gridPoint m) = v (mesh.gridPoint m) := by rfl

/-- Specification of the periodic Hermite interpolation operator
$\mathcal{I}_h^{\mathrm{H}} : C^{s-1}(\mathbb{T}) \to V_h^{s-1, 2s-1}$ of degree $2s - 1$. -/
def IsPeriodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  1 ≤ s ∧ ∀ v : UnitAddCircle → ℝ, ContDiff ℝ (s - 1 : ℕ) (periodicLift v) →
    MemPiecewisePolySpace mesh (s - 1) (2 * s - 1) (Ih v) ∧
      ∀ (m : Fin Nx) (k : ℕ), k < s →
        periodicIteratedDeriv k (Ih v) (mesh.gridPoint m) =
          periodicIteratedDeriv k v (mesh.gridPoint m)

@[simp]
theorem isPeriodicHermiteInterp_iff {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    IsPeriodicHermiteInterp mesh s Ih ↔
      1 ≤ s ∧ ∀ v : UnitAddCircle → ℝ, ContDiff ℝ (s - 1 : ℕ) (periodicLift v) →
        MemPiecewisePolySpace mesh (s - 1) (2 * s - 1) (Ih v) ∧
          ∀ (m : Fin Nx) (k : ℕ), k < s →
            periodicIteratedDeriv k (Ih v) (mesh.gridPoint m) =
              periodicIteratedDeriv k v (mesh.gridPoint m) := by rfl

/-- Property `(P1)`: seminorm orthogonality
$|(I - \mathcal{I}_h)v - \mathcal{I}_h w|_{s,2}^2 =
  |(I - \mathcal{I}_h)v|_{s,2}^2 + |\mathcal{I}_h w|_{s,2}^2$
for all $v, w \in H^s(\mathbb{T})$. -/
def HasOrthogonalSeminorm (s : ℕ) (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  ∀ v w : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s w →
    sobolevSeminormT s 2 (fun x ↦ (v x - Ih v x) - Ih w x) ^ 2 =
      sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ^ 2 + sobolevSeminormT s 2 (Ih w) ^ 2

@[simp]
theorem hasOrthogonalSeminorm_iff (s : ℕ) (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    HasOrthogonalSeminorm s Ih ↔
      ∀ v w : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s w →
        sobolevSeminormT s 2 (fun x ↦ (v x - Ih v x) - Ih w x) ^ 2 =
          sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ^ 2 +
            sobolevSeminormT s 2 (Ih w) ^ 2 := by rfl

/-- Property `(P2)`: $L^2$ approximation bound
$\|(I - \mathcal{I}_h) v\|_{0,2} \le C_s h^s |v|_{s,2}$ for all $v \in H^s(\mathbb{T})$. -/
def HasL2InterpBound (s : ℕ) (h Cs : ℝ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  0 < Cs ∧ ∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v →
    lpNormT 2 (fun x ↦ v x - Ih v x) ≤ Cs * h ^ s * sobolevSeminormT s 2 v

@[simp]
theorem hasL2InterpBound_iff (s : ℕ) (h Cs : ℝ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    HasL2InterpBound s h Cs Ih ↔
      0 < Cs ∧ ∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v →
        lpNormT 2 (fun x ↦ v x - Ih v x) ≤ Cs * h ^ s * sobolevSeminormT s 2 v := by rfl

/-- Property `(P3)`: high-order $H^s$-seminorm approximation bound
$|(I - \mathcal{I}_h) v|_{s,2} \le C_q h^{q-s} |v|_{q,2}$ for $q > s$ and
$v \in H^q(\mathbb{T})$. -/
def HasHsInterpBound (s q : ℕ) (h Cq : ℝ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  s < q ∧ 0 < Cq ∧ ∀ v : UnitAddCircle → ℝ, MemPeriodicHs q v →
    sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ≤ Cq * h ^ (q - s) * sobolevSeminormT q 2 v

@[simp]
theorem hasHsInterpBound_iff (s q : ℕ) (h Cq : ℝ)
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    HasHsInterpBound s q h Cq Ih ↔
      s < q ∧ 0 < Cq ∧ ∀ v : UnitAddCircle → ℝ, MemPeriodicHs q v →
        sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ≤
          Cq * h ^ (q - s) * sobolevSeminormT q 2 v := by rfl

/-- Linear idempotent projection property on $H^s(\mathbb{T})$: $\mathcal{I}_h$ maps
$H^s(\mathbb{T})$ to itself linearly and satisfies
$\mathcal{I}_h(\mathcal{I}_h v) = \mathcal{I}_h v$. -/
def IsHsProjection (s : ℕ) (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) : Prop :=
  (∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s (Ih v)) ∧
  (∀ (a b : ℝ) (v w : UnitAddCircle → ℝ), MemPeriodicHs s v → MemPeriodicHs s w →
    Ih (fun x ↦ a * v x + b * w x) = fun x ↦ a * Ih v x + b * Ih w x) ∧
  (∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v → Ih (Ih v) = Ih v)

@[simp]
theorem isHsProjection_iff (s : ℕ) (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) :
    IsHsProjection s Ih ↔
      (∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s (Ih v)) ∧
      (∀ (a b : ℝ) (v w : UnitAddCircle → ℝ), MemPeriodicHs s v → MemPeriodicHs s w →
        Ih (fun x ↦ a * v x + b * w x) = fun x ↦ a * Ih v x + b * Ih w x) ∧
      (∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v → Ih (Ih v) = Ih v) := by rfl

/-! ### 4. Semi-Lagrangian characteristic, diffusive, advective, and full-step operators -/

/-- Approximate backward characteristic map $X_{\Delta t}^1[v](x) = x - v(x)\Delta t$ on
$\mathbb{T}$. -/
def approxChar (dt : ℝ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) : UnitAddCircle :=
  x - ((v x * dt : ℝ) : UnitAddCircle)

/-- Unfolding identity for `approxChar`. -/
theorem approxChar_def (dt : ℝ) (v : UnitAddCircle → ℝ) :
    approxChar dt v = fun x ↦ x - ((v x * dt : ℝ) : UnitAddCircle) := by rfl

@[simp]
theorem approxChar_apply (dt : ℝ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    approxChar dt v x = x - ((v x * dt : ℝ) : UnitAddCircle) := by rfl

/-- Real lift $x \mapsto x - v(x)\Delta t$ of `approxChar dt v`. -/
def approxCharLift (dt : ℝ) (v : UnitAddCircle → ℝ) (x : ℝ) : ℝ :=
  x - v (x : UnitAddCircle) * dt

/-- Unfolding identity for `approxCharLift`. -/
theorem approxCharLift_def (dt : ℝ) (v : UnitAddCircle → ℝ) :
    approxCharLift dt v = fun x : ℝ ↦ x - v (x : UnitAddCircle) * dt := by rfl

@[simp]
theorem approxCharLift_apply (dt : ℝ) (v : UnitAddCircle → ℝ) (x : ℝ) :
    approxCharLift dt v x = x - v (x : UnitAddCircle) * dt := by rfl

/-- Quotient projection of `approxCharLift` agrees with `approxChar`. -/
theorem coe_approxCharLift (dt : ℝ) (v : UnitAddCircle → ℝ) (x : ℝ) :
    ((approxCharLift dt v x : ℝ) : UnitAddCircle) = approxChar dt v (x : UnitAddCircle) := by
  simp [approxCharLift_apply, approxChar_apply]

/-- Degree-1 periodicity $X_{\Delta t}^1[v](x + 1) = X_{\Delta t}^1[v](x) + 1$ of
`approxCharLift`. -/
theorem approxCharLift_add_one (dt : ℝ) (v : UnitAddCircle → ℝ) (x : ℝ) :
    approxCharLift dt v (x + 1) = approxCharLift dt v x + 1 := by
  simp [approxCharLift_apply]
  ring

/-- Diffusive semi-Lagrangian averaging operator
$\mathcal{S}_{\Delta t}^{\mathrm{V}}(v)(x) =
  \frac{1}{2}(v(x - \sqrt{2}\delta) + v(x + \sqrt{2}\delta))$
with $\delta = (\nu \Delta t)^{1/2}$. -/
noncomputable def diffusiveStep (ν dt : ℝ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  (1 / 2 : ℝ) *
    (v (x - ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
      v (x + ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)))

/-- Unfolding identity for `diffusiveStep`. -/
theorem diffusiveStep_def (ν dt : ℝ) (v : UnitAddCircle → ℝ) :
    diffusiveStep ν dt v = fun x ↦
      (1 / 2 : ℝ) *
        (v (x - ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
          v (x + ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle))) := by rfl

@[simp]
theorem diffusiveStep_apply (ν dt : ℝ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    diffusiveStep ν dt v x =
      (1 / 2 : ℝ) *
        (v (x - ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
          v (x + ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle))) := by rfl

/-- Time-step threshold $\Delta t_1 = \min\{(3 |f|_{1,\infty} |v|_{1,\infty})^{-1}, 1\}$ for
well-definedness of the implicit advective step, defined without division-by-zero degeneracy when
$|f|_{1,\infty} |v|_{1,\infty} = 0$. -/
noncomputable def advectiveThreshold (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) : ℝ :=
  if 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v ≤ 1 then 1
  else (3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v)⁻¹

/-- Unfolding identity for `advectiveThreshold`. -/
theorem advectiveThreshold_def (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) :
    advectiveThreshold f v =
      if 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v ≤ 1 then 1
      else (3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v)⁻¹ := by rfl

/-- Positivity of `advectiveThreshold`. -/
theorem advectiveThreshold_pos (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) :
    0 < advectiveThreshold f v := by
  rw [advectiveThreshold_def]
  split_ifs with h
  · norm_num
  · push Not at h
    exact inv_pos.mpr (by linarith)

/-- Upper bound `advectiveThreshold f v ≤ 1`. -/
theorem advectiveThreshold_le_one (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) :
    advectiveThreshold f v ≤ 1 := by
  rw [advectiveThreshold_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact inv_le_one_of_one_le₀ h.le

/-- Characterization of $\Delta t < \Delta t_1$ for $\Delta t \ge 0$. -/
theorem lt_advectiveThreshold_iff {dt : ℝ} (hdt : 0 ≤ dt) (f : ℝ → ℝ)
    (v : UnitAddCircle → ℝ) :
    dt < advectiveThreshold f v ↔
      dt < 1 ∧ 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt < 1 := by
  rw [advectiveThreshold_def]
  set A := 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v
  split_ifs with hA
  · constructor
    · intro hlt
      refine ⟨hlt, ?_⟩
      calc A * dt ≤ 1 * dt := mul_le_mul_of_nonneg_right hA hdt
        _ = dt := one_mul dt
        _ < 1 := hlt
    · exact And.left
  · push Not at hA
    have hApos : 0 < A := by linarith
    constructor
    · intro hlt
      have hmul : A * dt < 1 := by
        have hmul' := mul_lt_mul_of_pos_left hlt hApos
        rwa [mul_inv_cancel₀ hApos.ne'] at hmul'
      refine ⟨?_, hmul⟩
      rcases hdt.eq_or_lt with rfl | hdtpos
      · norm_num
      · have hlt' : 1 * dt < A * dt := mul_lt_mul_of_pos_right hA hdtpos
        linarith
    · rintro ⟨_, hmul⟩
      exact (lt_div_iff₀' hApos).mpr hmul |>.trans_eq (one_div A)

/-- Implicit advective fixed-point equation $w = v \circ X_{\Delta t}^1[f \circ w]$. -/
def IsAdvectiveFixedPoint (dt : ℝ) (f : ℝ → ℝ) (v w : UnitAddCircle → ℝ) : Prop :=
  ∀ x : UnitAddCircle, w x = v (approxChar dt (f ∘ w) x)

@[simp]
theorem isAdvectiveFixedPoint_iff (dt : ℝ) (f : ℝ → ℝ) (v w : UnitAddCircle → ℝ) :
    IsAdvectiveFixedPoint dt f v w ↔
      ∀ x : UnitAddCircle, w x = v (approxChar dt (f ∘ w) x) := by rfl

/-- Implicit advective semi-Lagrangian operator $\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$ selecting
the fixed point of `IsAdvectiveFixedPoint dt f v` when one exists (and defaulting to `v`
otherwise). -/
noncomputable def advectiveStep (dt : ℝ) (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) :
    UnitAddCircle → ℝ := by
  classical
  exact if h : ∃ w : UnitAddCircle → ℝ, IsAdvectiveFixedPoint dt f v w then Classical.choose h
    else v

/-- Any inhabited fixed-point equation is satisfied by `advectiveStep dt f v`. -/
theorem isAdvectiveFixedPoint_advectiveStep {dt : ℝ} {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (h : ∃ w : UnitAddCircle → ℝ, IsAdvectiveFixedPoint dt f v w) :
    IsAdvectiveFixedPoint dt f v (advectiveStep dt f v) := by
  unfold advectiveStep
  split_ifs
  exact Classical.choose_spec h

/-- Uniqueness characterization of `advectiveStep dt f v`. -/
theorem advectiveStep_eq_of_unique {dt : ℝ} {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ}
    (hw : IsAdvectiveFixedPoint dt f v w)
    (huniq : ∀ z : UnitAddCircle → ℝ, IsAdvectiveFixedPoint dt f v z → z = w) :
    advectiveStep dt f v = w :=
  huniq _ (isAdvectiveFixedPoint_advectiveStep ⟨w, hw⟩)

/-- Fully semi-Lagrangian functional iteration $u_h^0 = \mathcal{I}_h u_0$ and
$u_h^{n+1} =
  \mathcal{I}_h(\mathcal{S}_{\Delta t}^{\mathrm{A}}(\mathcal{S}_{\Delta t}^{\mathrm{V}} u_h^n))$
matching the grid scheme `\label{dSL-V}`, Section 3.1 `\label{def_tau}`, Section 3.2, and the
convergence proofs of `\label{thm:1}` and `\label{thm:2}`. -/
noncomputable def semiLagrangianIter
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
    (u₀ : UnitAddCircle → ℝ) : ℕ → (UnitAddCircle → ℝ)
  | 0 => Ih u₀
  | n + 1 => Ih (advectiveStep dt f (diffusiveStep ν dt (semiLagrangianIter Ih ν dt f u₀ n)))

@[simp]
theorem semiLagrangianIter_zero (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ)
    (f : ℝ → ℝ) (u₀ : UnitAddCircle → ℝ) :
    semiLagrangianIter Ih ν dt f u₀ 0 = Ih u₀ := by rfl

@[simp]
theorem semiLagrangianIter_succ (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ)
    (f : ℝ → ℝ) (u₀ : UnitAddCircle → ℝ) (n : ℕ) :
    semiLagrangianIter Ih ν dt f u₀ (n + 1) =
      Ih (advectiveStep dt f (diffusiveStep ν dt (semiLagrangianIter Ih ν dt f u₀ n))) := by rfl

/-- One-step operator with the reversed composition order
$\mathcal{I}_h(\mathcal{S}_{\Delta t}^{\mathrm{V}}(\mathcal{S}_{\Delta t}^{\mathrm{A}} v))$ as
printed in `\label{SL-V}`, recorded to compare against `\label{dSL-V}`. -/
noncomputable def printedSemiLagrangianStep
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
    (v : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  Ih (diffusiveStep ν dt (advectiveStep dt f v))

/-- Unfolding identity for `printedSemiLagrangianStep`. -/
theorem printedSemiLagrangianStep_def
    (Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
    (v : UnitAddCircle → ℝ) :
    printedSemiLagrangianStep Ih ν dt f v =
      Ih (diffusiveStep ν dt (advectiveStep dt f v)) := by rfl

/-- Grid-function formulation `\label{dSL-V}` of the fully semi-Lagrangian scheme for nodal values
$U^n = (u_1^n, \ldots, u_{N_x}^n)$. -/
def IsGridSemiLagrangianSeq {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (tildeIh : (Fin Nx → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
    (u₀ : UnitAddCircle → ℝ) (U : ℕ → Fin Nx → ℝ) : Prop :=
  (∀ m : Fin Nx, U 0 m = u₀ (mesh.gridPoint m)) ∧
    ∀ (n : ℕ) (m : Fin Nx),
      U (n + 1) m =
        (1 / 2 : ℝ) *
          tildeIh (U n)
            (mesh.gridPoint m -
              ((f (U (n + 1) m) * dt + Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
        (1 / 2 : ℝ) *
          tildeIh (U n)
            (mesh.gridPoint m -
              ((f (U (n + 1) m) * dt - Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle))

@[simp]
theorem isGridSemiLagrangianSeq_iff {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (tildeIh : (Fin Nx → ℝ) → (UnitAddCircle → ℝ)) (ν dt : ℝ) (f : ℝ → ℝ)
    (u₀ : UnitAddCircle → ℝ) (U : ℕ → Fin Nx → ℝ) :
    IsGridSemiLagrangianSeq mesh tildeIh ν dt f u₀ U ↔
      (∀ m : Fin Nx, U 0 m = u₀ (mesh.gridPoint m)) ∧
        ∀ (n : ℕ) (m : Fin Nx),
          U (n + 1) m =
            (1 / 2 : ℝ) *
              tildeIh (U n)
                (mesh.gridPoint m -
                  ((f (U (n + 1) m) * dt +
                    Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
            (1 / 2 : ℝ) *
              tildeIh (U n)
                (mesh.gridPoint m -
                  ((f (U (n + 1) m) * dt -
                    Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) := by rfl

/-! ### 5. Diffusive conservation PDE, space-time regularity, and truncation error -/

/-- Classical solution of the periodic diffusive conservation law
$\partial_t u + f(u)\partial_x u - \nu \partial_x^2 u = 0$ on $\mathbb{T} \times [0, T]$ with
initial data $u(0) = u_0$. -/
def IsDiffusiveConservationSolution (ν : ℝ) (f : ℝ → ℝ) (T : ℝ)
    (u₀ : UnitAddCircle → ℝ) (u : ℝ → UnitAddCircle → ℝ) : Prop :=
  u 0 = u₀ ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddCircle,
      deriv (fun τ ↦ u τ x) t + f (u t x) * periodicDeriv (u t) x -
        ν * periodicIteratedDeriv 2 (u t) x = 0

@[simp]
theorem isDiffusiveConservationSolution_iff (ν : ℝ) (f : ℝ → ℝ) (T : ℝ)
    (u₀ : UnitAddCircle → ℝ) (u : ℝ → UnitAddCircle → ℝ) :
    IsDiffusiveConservationSolution ν f T u₀ u ↔
      u 0 = u₀ ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddCircle,
          deriv (fun τ ↦ u τ x) t + f (u t x) * periodicDeriv (u t) x -
            ν * periodicIteratedDeriv 2 (u t) x = 0 := by rfl

/-- Regularity hypothesis
$u \in W^{1,\infty}(0,T; H^{s+2}(\mathbb{T})) \cap L^\infty(0,T; H^{s+4}(\mathbb{T})) \cap
L^\infty(0,T; H^q(\mathbb{T}))$ for classical solutions of `\label{ad}` used in Theorems
`\label{thm:1}` and `\label{thm:2}`: each spatial slice $u(t)$ lies in
$H^{s+4}(\mathbb{T}) \cap H^q(\mathbb{T})$ with $\partial_t u(t) \in H^{s+2}(\mathbb{T})$,
spatial derivatives up to order $s + 2$ commute continuously with $\partial_t$ on $[0, T]$, and
the corresponding slice norms are uniformly bounded on $[0, T]$. -/
def SolutionBochnerRegularity (T : ℝ) (s q : ℕ) (u : ℝ → UnitAddCircle → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T,
    MemPeriodicHs (s + 4) (u t) ∧
    MemPeriodicHs q (u t) ∧
    MemPeriodicHs (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t)) ∧
  (∀ k ≤ s + 2,
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (periodicLift (u p.1)) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        iteratedDeriv k (periodicLift (fun y ↦ deriv (fun τ ↦ u τ y) p.1)) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun τ ↦ iteratedDeriv k (periodicLift (u τ)) x)
        (iteratedDeriv k (periodicLift (fun y ↦ deriv (fun τ ↦ u τ y) t)) x) t) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T,
    sobolevNormT (s + 4) (u t) ≤ M ∧
    sobolevNormT q (u t) ≤ M ∧
    sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M

@[simp]
theorem solutionBochnerRegularity_iff (T : ℝ) (s q : ℕ) (u : ℝ → UnitAddCircle → ℝ) :
    SolutionBochnerRegularity T s q u ↔
      (∀ t ∈ Set.Icc 0 T,
        MemPeriodicHs (s + 4) (u t) ∧
        MemPeriodicHs q (u t) ∧
        MemPeriodicHs (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t)) ∧
      (∀ k ≤ s + 2,
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (periodicLift (u p.1)) p.2)
          (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn
          (fun p : ℝ × ℝ ↦
            iteratedDeriv k (periodicLift (fun y ↦ deriv (fun τ ↦ u τ y) p.1)) p.2)
          (Set.Icc 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun τ ↦ iteratedDeriv k (periodicLift (u τ)) x)
            (iteratedDeriv k (periodicLift (fun y ↦ deriv (fun τ ↦ u τ y) t)) x) t) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T,
        sobolevNormT (s + 4) (u t) ≤ M ∧
        sobolevNormT q (u t) ≤ M ∧
        sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M := by rfl

/-- Consistency truncation error
$\tau_h^n =
  \frac{1}{\Delta t}\{u^n - (\mathcal{S}_{\Delta t}^{\mathrm{V}} u^{n-1}) \circ
    X_{\Delta t}^1[f \circ u^n]\}$
excluding interpolation error. -/
noncomputable def truncationError (ν dt : ℝ) (f : ℝ → ℝ)
    (uPrev uCurr : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  (1 / dt) * (uCurr x - diffusiveStep ν dt uPrev (approxChar dt (f ∘ uCurr) x))

/-- Unfolding identity for `truncationError`. -/
theorem truncationError_def (ν dt : ℝ) (f : ℝ → ℝ) (uPrev uCurr : UnitAddCircle → ℝ) :
    truncationError ν dt f uPrev uCurr = fun x ↦
      (1 / dt) * (uCurr x - diffusiveStep ν dt uPrev (approxChar dt (f ∘ uCurr) x)) := by rfl

@[simp]
theorem truncationError_apply (ν dt : ℝ) (f : ℝ → ℝ)
    (uPrev uCurr : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    truncationError ν dt f uPrev uCurr x =
      (1 / dt) * (uCurr x - diffusiveStep ν dt uPrev (approxChar dt (f ∘ uCurr) x)) := by rfl

/-! ### 6. Partial Bell polynomials and Faà di Bruno jets -/

/-- Index set $\mathcal{A}_{l,k} = \{\alpha \in \mathbb{N}_0^l \mid \sum_{i=1}^l i \alpha_i = l,\;
\sum_{i=1}^l \alpha_i = k\}$ of partial Bell polynomial multi-indices. -/
def bellIndices (l k : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.range (l + 1)).filter fun α ↦
    (∑ i : Fin l, (i.1 + 1) * α i = l) ∧ (∑ i : Fin l, α i = k)

/-- Unfolding identity for `bellIndices`. -/
theorem bellIndices_def (l k : ℕ) :
    bellIndices l k =
      (Fintype.piFinset fun _ : Fin l ↦ Finset.range (l + 1)).filter fun α ↦
        (∑ i : Fin l, (i.1 + 1) * α i = l) ∧ (∑ i : Fin l, α i = k) := by rfl

@[simp]
theorem mem_bellIndices_iff {l k : ℕ} (α : Fin l → ℕ) :
    α ∈ bellIndices l k ↔
      (∑ i : Fin l, (i.1 + 1) * α i = l) ∧ (∑ i : Fin l, α i = k) := by
  rw [bellIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : (i.1 + 1) * α i ≤ ∑ j : Fin l, (j.1 + 1) * α j :=
    Finset.single_le_sum (f := fun j : Fin l ↦ (j.1 + 1) * α j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hle : α i ≤ (i.1 + 1) * α i := Nat.le_mul_of_pos_left (α i) (Nat.succ_pos i.1)
  omega

/-- Multinomial-factorial Bell coefficient
$C_{l,\alpha} = l! / \prod_{j=1}^l (\alpha_j!\, (j!)^{\alpha_j})$. -/
noncomputable def bellCoeff (l : ℕ) (α : Fin l → ℕ) : ℝ :=
  (l.factorial : ℝ) /
    ∏ j : Fin l, ((α j).factorial : ℝ) * (((j.1 + 1).factorial : ℝ) ^ α j)

/-- Unfolding identity for `bellCoeff`. -/
theorem bellCoeff_def (l : ℕ) (α : Fin l → ℕ) :
    bellCoeff l α =
      (l.factorial : ℝ) /
        ∏ j : Fin l, ((α j).factorial : ℝ) * (((j.1 + 1).factorial : ℝ) ^ α j) := by rfl

/-- Positivity of `bellCoeff`. -/
theorem bellCoeff_pos (l : ℕ) (α : Fin l → ℕ) : 0 < bellCoeff l α := by
  rw [bellCoeff_def]
  apply div_pos (Nat.cast_pos.mpr (Nat.factorial_pos l))
  apply Finset.prod_pos
  intro j _
  have h1 : (0 : ℝ) < ((α j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < ((j.1 + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Partial Bell polynomial $B_{l,k}(\xi_1, \ldots, \xi_{l-k+1})$ indexed by sequences
$\xi : \mathbb{N} \to \mathbb{R}$ (reading $\xi(1), \ldots, \xi(l-k+1)$). -/
noncomputable def bellPoly (l k : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ α ∈ bellIndices l k, bellCoeff l α * ∏ j : Fin l, (ξ (j.1 + 1)) ^ α j

/-- Unfolding identity for `bellPoly`. -/
theorem bellPoly_def (l k : ℕ) (ξ : ℕ → ℝ) :
    bellPoly l k ξ =
      ∑ α ∈ bellIndices l k, bellCoeff l α * ∏ j : Fin l, (ξ (j.1 + 1)) ^ α j := by rfl

/-- Faà di Bruno Bell jet $\mathcal{B}_{l,k}(g)(x) = B_{l,k}(\partial_x g(x), \ldots,
\partial_x^{l-k+1} g(x))$ for a function $g : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def bellJet (l k : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  bellPoly l k (fun j ↦ iteratedDeriv j g x)

/-- Unfolding identity for `bellJet`. -/
theorem bellJet_def (l k : ℕ) (g : ℝ → ℝ) :
    bellJet l k g = fun x ↦ bellPoly l k (fun j ↦ iteratedDeriv j g x) := by rfl

@[simp]
theorem bellJet_apply (l k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    bellJet l k g x = bellPoly l k (fun j ↦ iteratedDeriv j g x) := by rfl

/-- Periodic Bell jet $\mathcal{B}_{l,k}(v)(x)$ on $\mathbb{T}$. -/
noncomputable def periodicBellJet (l k : ℕ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ :=
  bellPoly l k (fun j ↦ periodicIteratedDeriv j v x)

/-- Unfolding identity for `periodicBellJet`. -/
theorem periodicBellJet_def (l k : ℕ) (v : UnitAddCircle → ℝ) :
    periodicBellJet l k v = fun x ↦ bellPoly l k (fun j ↦ periodicIteratedDeriv j v x) := by rfl

@[simp]
theorem periodicBellJet_apply (l k : ℕ) (v : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    periodicBellJet l k v x = bellPoly l k (fun j ↦ periodicIteratedDeriv j v x) := by rfl

/-- Evaluating `periodicBellJet` at `(x : UnitAddCircle)` agrees with `bellJet` of
`periodicLift`. -/
theorem periodicBellJet_coe (l k : ℕ) (v : UnitAddCircle → ℝ) (x : ℝ) :
    periodicBellJet l k v (x : UnitAddCircle) = bellJet l k (periodicLift v) x := by
  simp [periodicBellJet_apply, bellJet_apply]

end Papers.arxiv_2508_03455
