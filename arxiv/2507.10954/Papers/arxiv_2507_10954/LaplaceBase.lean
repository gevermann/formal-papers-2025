module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Analysis.Convex.LogConvex
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laplace Transform Operators, Log-Convexity Criteria, and Complete Monotonicity

This module develops the foundational Laplace-moment operators, logarithmic concavity and convexity
criteria on `(0, ∞)` and convex subsets (building on the canonical `Convex.LogConcaveOn` and
`Convex.LogConvexOn` predicates alongside strict log-concavity/convexity predicates and
midpoint/derivative criteria), and complete monotonicity and strict positivity theorems for
half-line Laplace integrals in Zhen-Hang Yang's extension of the complete monotonicity theorem
(`arXiv:2507.10954v1`):

1. **Laplace-moment operators and Gamma multipliers** (Section 1, Eqs. (1.1), (1.3), (1.4)):
   `laplaceMoment`, `mathcalD`, and `lambdaTheta`, with positivity and denominator-clearing lemmas.
2. **Logarithmic concavity and convexity on `(0, ∞)` and convex sets**:
   continuity and second-derivative tests for `Convex.LogConcaveOn` and `Convex.LogConvexOn` on
   `(0, ∞)`, strict predicates `StrictLogConcaveOnIoi`, `StrictLogConvexOnIoi`,
   `StrictLogConvexOnSet`, `StrictLogConcaveOnSet` with bridge projections to `Convex.LogConcaveOn`
   and `Convex.LogConvexOn`, midpoint convexity/log-convexity upgrade theorems, and shift-ratio
   monotonicity lemmas.
3. **Complete monotonicity and strict positivity of Laplace integrals**:
   `isCompletelyMonotoneOnIoi_integral_mul_exp`, `integral_mul_exp_pos_of_pos`,
   `integral_mul_exp_pos_of_nonneg_ae_pos`, `isCompletelyMonotoneOnIoi_laplaceMoment`, and
   `laplaceMoment_pos`.

## Main declarations

* `Papers.arxiv_2507_10954.laplaceMoment`, `Papers.arxiv_2507_10954.mathcalD`,
  `Papers.arxiv_2507_10954.lambdaTheta`
* `Papers.arxiv_2507_10954.StrictLogConcaveOnIoi`,
  `Papers.arxiv_2507_10954.StrictLogConvexOnIoi`,
  `Papers.arxiv_2507_10954.continuousOn_of_logConcaveOn_Ioi`,
  `Papers.arxiv_2507_10954.continuousOn_of_logConvexOn_Ioi`,
  `Papers.arxiv_2507_10954.logConcaveOn_Ioi_of_deriv2_nonpos`,
  `Papers.arxiv_2507_10954.logConvexOn_Ioi_of_deriv2_nonneg`
* `Papers.arxiv_2507_10954.StrictLogConvexOnSet`,
  `Papers.arxiv_2507_10954.StrictLogConcaveOnSet`,
  `Papers.arxiv_2507_10954.strictLogConvexOnSet_of_midpoint`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_of_midpoint`
* `Papers.arxiv_2507_10954.isCompletelyMonotoneOnIoi_integral_mul_exp`,
  `Papers.arxiv_2507_10954.integral_mul_exp_pos_of_pos`,
  `Papers.arxiv_2507_10954.integral_mul_exp_pos_of_nonneg_ae_pos`,
  `Papers.arxiv_2507_10954.isCompletelyMonotoneOnIoi_laplaceMoment`,
  `Papers.arxiv_2507_10954.laplaceMoment_pos`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 1, Eqs. (1.1), (1.3), (1.4): `laplaceMoment`, `mathcalD`, `lambdaTheta`.
* Section 1 & Section 4, complete monotonicity and log-convexity/concavity criteria:
  `Convex.LogConcaveOn`, `Convex.LogConvexOn`, `StrictLogConcaveOnIoi`, `StrictLogConvexOnIoi`,
  `StrictLogConvexOnSet`, `StrictLogConcaveOnSet`, `isCompletelyMonotoneOnIoi_integral_mul_exp`,
  `isCompletelyMonotoneOnIoi_laplaceMoment`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Laplace-moment operators and Gamma multipliers -/

/-- The `p`-th power-weighted Laplace transform `F_p(x) = ∫₀^∞ t^p f(t) e^{-xt} dt`. -/
noncomputable def laplaceMoment (f : ℝ → ℝ) (p x : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, t ^ p * f t * Real.exp (-(x * t))

/-- Unfolding lemma for `laplaceMoment`. -/
theorem laplaceMoment_def (f : ℝ → ℝ) (p x : ℝ) :
    laplaceMoment f p x = ∫ t in Set.Ioi 0, t ^ p * f t * Real.exp (-(x * t)) := rfl

/-- The majorization difference operator
`mathcalD f p q lam x = ∏ j, F_{p j}(x) - lam * ∏ j, F_{q j}(x)`. -/
noncomputable def mathcalD (f : ℝ → ℝ) {n : ℕ} (p q : Fin n → ℝ) (lam x : ℝ) : ℝ :=
  (∏ j, laplaceMoment f (p j) x) - lam * (∏ j, laplaceMoment f (q j) x)

/-- Unfolding lemma for `mathcalD`. -/
theorem mathcalD_def (f : ℝ → ℝ) {n : ℕ} (p q : Fin n → ℝ) (lam x : ℝ) :
    mathcalD f p q lam x =
      (∏ j, laplaceMoment f (p j) x) - lam * (∏ j, laplaceMoment f (q j) x) := rfl

/-- At `lam = 0`, `mathcalD f p q 0 x` reduces to `∏ j, laplaceMoment f (p j) x`. -/
@[simp]
theorem mathcalD_zero_right (f : ℝ → ℝ) {n : ℕ} (p q : Fin n → ℝ) (x : ℝ) :
    mathcalD f p q 0 x = ∏ j, laplaceMoment f (p j) x := by simp [mathcalD_def]

/-- When `p = q` and `lam = 1`, `mathcalD f p p 1 x` vanishes identically. -/
@[simp]
theorem mathcalD_self (f : ℝ → ℝ) {n : ℕ} (p : Fin n → ℝ) (x : ℝ) :
    mathcalD f p p 1 x = 0 := by simp [mathcalD_def]

/-- The Gamma-ratio multiplier
`lambdaTheta p q theta = ∏ j, Γ(p j - theta + 1) / Γ(q j - theta + 1)`. -/
noncomputable def lambdaTheta {n : ℕ} (p q : Fin n → ℝ) (theta : ℝ) : ℝ :=
  ∏ j, Real.Gamma (p j - theta + 1) / Real.Gamma (q j - theta + 1)

/-- Unfolding lemma for `lambdaTheta`. -/
theorem lambdaTheta_def {n : ℕ} (p q : Fin n → ℝ) (theta : ℝ) :
    lambdaTheta p q theta =
      ∏ j, Real.Gamma (p j - theta + 1) / Real.Gamma (q j - theta + 1) := rfl

/-- For `n = 0`, `lambdaTheta p q theta = 1`. -/
@[simp]
theorem lambdaTheta_zero_fin (p q : Fin 0 → ℝ) (theta : ℝ) :
    lambdaTheta p q theta = 1 := by simp [lambdaTheta_def]

/-- Positivity of `lambdaTheta p q theta` when `theta < 1 + p j` and `theta < 1 + q j`
for all indices `j`. -/
theorem lambdaTheta_pos {n : ℕ} (p q : Fin n → ℝ) (theta : ℝ)
    (hp : ∀ j, theta < 1 + p j) (hq : ∀ j, theta < 1 + q j) :
    0 < lambdaTheta p q theta := by
  rw [lambdaTheta_def]
  exact Finset.prod_pos fun j _ =>
    div_pos (Real.Gamma_pos_of_pos (by linarith [hp j]))
      (Real.Gamma_pos_of_pos (by linarith [hq j]))

/-- Clearing denominators in `lambdaTheta p q theta`:
`lambdaTheta p q theta * ∏ j, Γ(q j - theta + 1) = ∏ j, Γ(p j - theta + 1)`. -/
theorem lambdaTheta_mul_prod_gamma {n : ℕ} (p q : Fin n → ℝ) (theta : ℝ)
    (hq : ∀ j, theta < 1 + q j) :
    lambdaTheta p q theta * (∏ j, Real.Gamma (q j - theta + 1)) =
      ∏ j, Real.Gamma (p j - theta + 1) := by
  rw [lambdaTheta_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ =>
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (by linarith [hq j])).ne'

/-- When `p = q` and `theta < 1 + p j` for all `j`, `lambdaTheta p p theta = 1`. -/
theorem lambdaTheta_self {n : ℕ} (p : Fin n → ℝ) (theta : ℝ)
    (hp : ∀ j, theta < 1 + p j) : lambdaTheta p p theta = 1 := by
  rw [lambdaTheta_def]
  exact Finset.prod_eq_one fun j _ => div_self (Real.Gamma_pos_of_pos (by linarith [hp j])).ne'

/-! ### Section 2: Logarithmic concavity and convexity on `(0, ∞)` and convex sets -/

/-- A function `h : ℝ → ℝ` is strictly logarithmically concave on `(0, ∞)` if it is positive
on `(0, ∞)` and `Real.log ∘ h` is strictly concave on `(0, ∞)`. -/
def StrictLogConcaveOnIoi (h : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < h t) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (h t))

/-- Unfolding lemma for `StrictLogConcaveOnIoi`. -/
theorem strictLogConcaveOnIoi_def (h : ℝ → ℝ) :
    StrictLogConcaveOnIoi h ↔
      (∀ t > 0, 0 < h t) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (h t)) := Iff.rfl

/-- A strictly log-concave function on `(0, ∞)` is strictly positive on `(0, ∞)`. -/
theorem StrictLogConcaveOnIoi.pos {h : ℝ → ℝ} (hh : StrictLogConcaveOnIoi h) {t : ℝ}
    (ht : 0 < t) : 0 < h t := hh.1 t ht

/-- Strict log-concavity on `(0, ∞)` implies `Convex.LogConcaveOn (Set.Ioi 0)`. -/
theorem StrictLogConcaveOnIoi.logConcaveOn {h : ℝ → ℝ} (hh : StrictLogConcaveOnIoi h) :
    Convex.LogConcaveOn (Set.Ioi 0) h :=
  Convex.ConcaveOn.logConcaveOn_of_log hh.1 hh.2.concaveOn

/-- A function `h : ℝ → ℝ` is strictly logarithmically convex on `(0, ∞)` if it is positive
on `(0, ∞)` and `Real.log ∘ h` is strictly convex on `(0, ∞)`. -/
def StrictLogConvexOnIoi (h : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < h t) ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (h t))

/-- Unfolding lemma for `StrictLogConvexOnIoi`. -/
theorem strictLogConvexOnIoi_def (h : ℝ → ℝ) :
    StrictLogConvexOnIoi h ↔
      (∀ t > 0, 0 < h t) ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (h t)) := Iff.rfl

/-- A strictly log-convex function on `(0, ∞)` is strictly positive on `(0, ∞)`. -/
theorem StrictLogConvexOnIoi.pos {h : ℝ → ℝ} (hh : StrictLogConvexOnIoi h) {t : ℝ}
    (ht : 0 < t) : 0 < h t := hh.1 t ht

/-- Strict log-convexity on `(0, ∞)` implies `Convex.LogConvexOn (Set.Ioi 0)`. -/
theorem StrictLogConvexOnIoi.logConvexOn {h : ℝ → ℝ} (hh : StrictLogConvexOnIoi h) :
    Convex.LogConvexOn (Set.Ioi 0) h :=
  Convex.ConvexOn.logConvexOn_of_log hh.1 hh.2.convexOn

/-- A log-concave function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem continuousOn_of_logConcaveOn_Ioi {h : ℝ → ℝ} (hh : Convex.LogConcaveOn (Set.Ioi 0) h) :
    ContinuousOn h (Set.Ioi 0) := by
  have hlog : ContinuousOn (fun t ↦ Real.log (h t)) (Set.Ioi 0) := by
    simpa using hh.concaveOn_log.neg.continuousOn isOpen_Ioi
  exact (Real.continuous_exp.comp_continuousOn hlog).congr fun _ ht =>
    (Real.exp_log (hh.pos ht)).symm

/-- A positive log-convex function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem continuousOn_of_logConvexOn_Ioi {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hh : Convex.LogConvexOn (Set.Ioi 0) h) : ContinuousOn h (Set.Ioi 0) :=
  (Real.continuous_exp.comp_continuousOn ((hh.convexOn_log hpos).continuousOn isOpen_Ioi)).congr
    fun _ ht => (Real.exp_log (hpos _ ht)).symm

/-- Second-derivative test for `Convex.LogConcaveOn` on `(0, ∞)`. -/
theorem logConcaveOn_Ioi_of_deriv2_nonpos {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hd1 : DifferentiableOn ℝ (Real.log ∘ h) (Set.Ioi 0))
    (hd2 : DifferentiableOn ℝ (deriv (Real.log ∘ h)) (Set.Ioi 0))
    (hd2_nonpos : ∀ t > 0, deriv^[2] (Real.log ∘ h) t ≤ 0) :
    Convex.LogConcaveOn (Set.Ioi 0) h :=
  Convex.ConcaveOn.logConcaveOn_of_log hpos
    (concaveOn_of_deriv2_nonpos' (convex_Ioi 0) hd1 hd2 fun t ht => hd2_nonpos t ht)

/-- Second-derivative test for strict log-concavity on `(0, ∞)`. -/
theorem strictLogConcaveOnIoi_of_deriv2_neg {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hc : ContinuousOn (Real.log ∘ h) (Set.Ioi 0))
    (hd2_neg : ∀ t > 0, deriv^[2] (Real.log ∘ h) t < 0) : StrictLogConcaveOnIoi h :=
  ⟨hpos, strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) hc fun t ht => hd2_neg t ht⟩

/-- Second-derivative test for `Convex.LogConvexOn` on `(0, ∞)`. -/
theorem logConvexOn_Ioi_of_deriv2_nonneg {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hd1 : DifferentiableOn ℝ (Real.log ∘ h) (Set.Ioi 0))
    (hd2 : DifferentiableOn ℝ (deriv (Real.log ∘ h)) (Set.Ioi 0))
    (hd2_nonneg : ∀ t > 0, 0 ≤ deriv^[2] (Real.log ∘ h) t) :
    Convex.LogConvexOn (Set.Ioi 0) h :=
  Convex.ConvexOn.logConvexOn_of_log hpos
    (convexOn_of_deriv2_nonneg' (convex_Ioi 0) hd1 hd2 fun t ht => hd2_nonneg t ht)

/-- Second-derivative test for strict log-convexity on `(0, ∞)`. -/
theorem strictLogConvexOnIoi_of_deriv2_pos {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hc : ContinuousOn (Real.log ∘ h) (Set.Ioi 0))
    (hd2_pos : ∀ t > 0, 0 < deriv^[2] (Real.log ∘ h) t) : StrictLogConvexOnIoi h :=
  ⟨hpos, strictConvexOn_of_deriv2_pos' (convex_Ioi 0) hc fun t ht => hd2_pos t ht⟩

/-- Second-derivative test for strict log-convexity on `(0, ∞)` allowing a single isolated
zero of the second derivative. -/
theorem strictLogConvexOnIoi_of_deriv2_pos_except {h : ℝ → ℝ} (hpos : ∀ t > 0, 0 < h t)
    (hc : ContinuousOn (Real.log ∘ h) (Set.Ioi 0))
    (hc' : ContinuousOn (deriv (Real.log ∘ h)) (Set.Ioi 0))
    (hexcept : ∃ t₀ > 0, ∀ t > 0, t ≠ t₀ → 0 < deriv^[2] (Real.log ∘ h) t) :
    StrictLogConvexOnIoi h := by
  refine ⟨hpos, ?_⟩
  rcases hexcept with ⟨t₀, ht₀, hpos2⟩
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hc ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  have hsub : ∀ a b : ℝ, 0 < a → a < b → (∀ z ∈ Set.Ioo a b, z ≠ t₀) →
      deriv (Real.log ∘ h) a < deriv (Real.log ∘ h) b := fun a b ha hab haz =>
    (strictMonoOn_of_deriv_pos (convex_Icc a b) (hc'.mono fun _ hz => ha.trans_le hz.1)
      fun z hz => by rw [interior_Icc] at hz; exact hpos2 z (ha.trans hz.1) (haz z hz))
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  rcases le_or_gt y t₀ with hyt | hty
  · exact hsub x y hx hxy fun z hz => (hz.2.trans_le hyt).ne
  · rcases le_or_gt t₀ x with htx | hxt
    · exact hsub x y hx hxy fun z hz => (htx.trans_lt hz.1).ne'
    · exact (hsub x t₀ hx hxt fun _ hz => hz.2.ne).trans (hsub t₀ y ht₀ hty fun _ hz => hz.1.ne')

/-- A function `h : ℝ → ℝ` is strictly logarithmically convex on `s ⊆ ℝ` if `0 < h t` for all
`t ∈ s` and `t ↦ Real.log (h t)` is strictly convex on `s`. -/
def StrictLogConvexOnSet (s : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ t ∈ s, 0 < h t) ∧ StrictConvexOn ℝ s (fun t ↦ Real.log (h t))

/-- Unfolding lemma for `StrictLogConvexOnSet`. -/
theorem strictLogConvexOnSet_def (s : Set ℝ) (h : ℝ → ℝ) :
    StrictLogConvexOnSet s h ↔
      (∀ t ∈ s, 0 < h t) ∧ StrictConvexOn ℝ s (fun t ↦ Real.log (h t)) := Iff.rfl

/-- A function `h : ℝ → ℝ` is strictly logarithmically concave on `s ⊆ ℝ` if `0 < h t` for all
`t ∈ s` and `t ↦ Real.log (h t)` is strictly concave on `s`. -/
def StrictLogConcaveOnSet (s : Set ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ t ∈ s, 0 < h t) ∧ StrictConcaveOn ℝ s (fun t ↦ Real.log (h t))

/-- Unfolding lemma for `StrictLogConcaveOnSet`. -/
theorem strictLogConcaveOnSet_def (s : Set ℝ) (h : ℝ → ℝ) :
    StrictLogConcaveOnSet s h ↔
      (∀ t ∈ s, 0 < h t) ∧ StrictConcaveOn ℝ s (fun t ↦ Real.log (h t)) := Iff.rfl

/-- Strict log-convexity on `s` implies `Convex.LogConvexOn s`. -/
theorem StrictLogConvexOnSet.logConvexOn {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConvexOnSet s h) : Convex.LogConvexOn s h :=
  Convex.ConvexOn.logConvexOn_of_log hh.1 hh.2.convexOn

/-- Strict log-concavity on `s` implies `Convex.LogConcaveOn s`. -/
theorem StrictLogConcaveOnSet.logConcaveOn {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConcaveOnSet s h) : Convex.LogConcaveOn s h :=
  Convex.ConcaveOn.logConcaveOn_of_log hh.1 hh.2.concaveOn

/-- Restriction of `StrictLogConvexOnSet` to a convex subset. -/
theorem StrictLogConvexOnSet.mono {s₁ s₂ : Set ℝ} {h : ℝ → ℝ} (hh : StrictLogConvexOnSet s₂ h)
    (hsub : s₁ ⊆ s₂) (hs₁ : Convex ℝ s₁) : StrictLogConvexOnSet s₁ h :=
  ⟨fun t ht ↦ hh.1 t (hsub ht), StrictConvexOn.subset hh.2 hsub hs₁⟩

/-- Restriction of `StrictLogConcaveOnSet` to a convex subset. -/
theorem StrictLogConcaveOnSet.mono {s₁ s₂ : Set ℝ} {h : ℝ → ℝ} (hh : StrictLogConcaveOnSet s₂ h)
    (hsub : s₁ ⊆ s₂) (hs₁ : Convex ℝ s₁) : StrictLogConcaveOnSet s₁ h :=
  ⟨fun t ht ↦ hh.1 t (hsub ht), StrictConcaveOn.subset hh.2 hsub hs₁⟩

/-- A strictly log-convex function on `s` is strictly convex on `s`. -/
theorem StrictLogConvexOnSet.strictConvexOn {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConvexOnSet s h) : StrictConvexOn ℝ s h := by
  refine ⟨hh.2.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hh.2.1 hx hy ha.le hb.le hab
  have hpos_comb : 0 < h (a • x + b • y) := hh.1 _ hmem
  have hpos_x : 0 < h x := hh.1 x hx
  have hpos_y : 0 < h y := hh.1 y hy
  have hlog : Real.log (h (a • x + b • y)) < a * Real.log (h x) + b * Real.log (h y) := by
    simpa [smul_eq_mul] using hh.2.2 hx hy hxy ha hb hab
  have hexp1 : h (a • x + b • y) < Real.exp (a * Real.log (h x) + b * Real.log (h y)) := by
    calc h (a • x + b • y)
        = Real.exp (Real.log (h (a • x + b • y))) := (Real.exp_log hpos_comb).symm
      _ < Real.exp (a * Real.log (h x) + b * Real.log (h y)) := Real.exp_strictMono hlog
  have hexp2 : Real.exp (a * Real.log (h x) + b * Real.log (h y)) ≤ a * h x + b * h y := by
    have hc := convexOn_exp.2 (Set.mem_univ (Real.log (h x))) (Set.mem_univ (Real.log (h y)))
      ha.le hb.le hab
    simpa [smul_eq_mul, Real.exp_log hpos_x, Real.exp_log hpos_y] using hc
  exact hexp1.trans_le hexp2

/-- The reciprocal of a strictly log-concave function on `s` is strictly log-convex on `s`. -/
theorem StrictLogConcaveOnSet.inv {s : Set ℝ} {h : ℝ → ℝ} (hh : StrictLogConcaveOnSet s h) :
    StrictLogConvexOnSet s (fun t ↦ (h t)⁻¹) := by
  refine ⟨fun t ht ↦ inv_pos.mpr (hh.1 t ht), ?_⟩
  convert hh.2.neg using 1
  ext t
  rw [Pi.neg_apply, Real.log_inv]

/-- The reciprocal of a strictly log-convex function on `s` is strictly log-concave on `s`. -/
theorem StrictLogConvexOnSet.inv {s : Set ℝ} {h : ℝ → ℝ} (hh : StrictLogConvexOnSet s h) :
    StrictLogConcaveOnSet s (fun t ↦ (h t)⁻¹) := by
  refine ⟨fun t ht ↦ inv_pos.mpr (hh.1 t ht), ?_⟩
  convert hh.2.neg using 1
  ext t
  rw [Pi.neg_apply, Real.log_inv]

/-- A continuous function on a convex subset `s ⊆ ℝ` satisfying strict midpoint convexity is
strictly convex on `s`. -/
theorem strictConvexOn_of_continuousOn_midpoint {s : Set ℝ} {φ : ℝ → ℝ}
    (hs : Convex ℝ s) (hc : ContinuousOn φ s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → φ ((x + y) / 2) < (φ x + φ y) / 2) :
    StrictConvexOn ℝ s φ := by
  have hconv : ConvexOn ℝ s φ := by
    refine TauCeti.convexOn_of_midpoint hs hc.upperSemicontinuousOn fun x hx y hy ↦ ?_
    rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
    rcases eq_or_ne x y with rfl | hne
    · rw [add_self_div_two, add_self_div_two]
    · exact (hmid x hx y hy hne).le
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hle_case : ∀ ⦃u v : ℝ⦄, u ∈ s → v ∈ s → u ≠ v →
      ∀ ⦃α β : ℝ⦄, 0 < α → 0 < β → α + β = 1 → α ≤ β →
      φ (α • u + β • v) < α * φ u + β * φ v := by
    intro u v hu hv huv α β hα hβ hαβ hle
    have hmid_mem : (u + v) / 2 ∈ s := by
      have h := hs hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa [smul_eq_mul, ← div_eq_inv_mul, add_div] using h
    have hcomb : α • u + β • v = (β - α) • v + (2 * α) • ((u + v) / 2) := by
      simp only [smul_eq_mul]; ring
    have hw1 : 0 ≤ β - α := sub_nonneg.mpr hle
    have hw2 : 0 ≤ 2 * α := by positivity
    have hc1 := hconv.2 hv hmid_mem hw1 hw2 (by linarith)
    have hm := mul_lt_mul_of_pos_left (hmid u hu v hv huv) (by positivity : 0 < 2 * α)
    rw [hcomb]
    simp only [smul_eq_mul] at hc1 ⊢
    linarith
  simp only [smul_eq_mul]
  rcases le_total a b with hab_le | hba_le
  · simpa only [smul_eq_mul] using hle_case hx hy hxy ha hb hab hab_le
  · rw [add_comm (a * x) (b * y), add_comm (a * φ x) (b * φ y)]
    simpa only [smul_eq_mul] using hle_case hy hx hxy.symm hb ha (add_comm a b ▸ hab) hba_le

/-- A continuous function on a convex subset `s ⊆ ℝ` satisfying strict midpoint concavity is
strictly concave on `s`. -/
theorem strictConcaveOn_of_continuousOn_midpoint {s : Set ℝ} {φ : ℝ → ℝ}
    (hs : Convex ℝ s) (hc : ContinuousOn φ s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (φ x + φ y) / 2 < φ ((x + y) / 2)) :
    StrictConcaveOn ℝ s φ := by
  have hconv : StrictConvexOn ℝ s (-φ) := by
    refine strictConvexOn_of_continuousOn_midpoint hs hc.neg fun x hx y hy hxy ↦ ?_
    dsimp only [Pi.neg_apply]
    linarith [hmid x hx y hy hxy]
  convert hconv.neg using 1
  ext t
  simp

/-- A positive continuous function `h` on a convex subset `s ⊆ ℝ` satisfying
`h ((x + y) / 2) ^ 2 < h x * h y` for all distinct `x, y ∈ s` is strictly log-convex on `s`. -/
theorem strictLogConvexOnSet_of_midpoint {s : Set ℝ} {h : ℝ → ℝ}
    (hs : Convex ℝ s) (hpos : ∀ t ∈ s, 0 < h t) (hc : ContinuousOn h s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → h ((x + y) / 2) ^ 2 < h x * h y) :
    StrictLogConvexOnSet s h := by
  refine ⟨hpos, strictConvexOn_of_continuousOn_midpoint hs
    (hc.log fun t ht ↦ (hpos t ht).ne') fun x hx y hy hxy ↦ ?_⟩
  have hmid_mem : (x + y) / 2 ∈ s := by
    have hmem := hs hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [smul_eq_mul, ← div_eq_inv_mul, add_div] using hmem
  have h1 : 0 < h ((x + y) / 2) := hpos _ hmid_mem
  have h2 : 0 < h x := hpos x hx
  have h3 : 0 < h y := hpos y hy
  have hlog := Real.log_lt_log (sq_pos_of_pos h1) (hmid x hx y hy hxy)
  rw [Real.log_pow, Nat.cast_two, Real.log_mul h2.ne' h3.ne'] at hlog
  linarith

/-- A positive continuous function `h` on a convex subset `s ⊆ ℝ` satisfying
`h x * h y < h ((x + y) / 2) ^ 2` for all distinct `x, y ∈ s` is strictly log-concave on `s`. -/
theorem strictLogConcaveOnSet_of_midpoint {s : Set ℝ} {h : ℝ → ℝ}
    (hs : Convex ℝ s) (hpos : ∀ t ∈ s, 0 < h t) (hc : ContinuousOn h s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → h x * h y < h ((x + y) / 2) ^ 2) :
    StrictLogConcaveOnSet s h := by
  refine ⟨hpos, strictConcaveOn_of_continuousOn_midpoint hs
    (hc.log fun t ht ↦ (hpos t ht).ne') fun x hx y hy hxy ↦ ?_⟩
  have hmid_mem : (x + y) / 2 ∈ s := by
    have hmem := hs hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [smul_eq_mul, ← div_eq_inv_mul, add_div] using hmem
  have h1 : 0 < h ((x + y) / 2) := hpos _ hmid_mem
  have h2 : 0 < h x := hpos x hx
  have h3 : 0 < h y := hpos y hy
  have hlog := Real.log_lt_log (mul_pos h2 h3) (hmid x hx y hy hxy)
  rw [Real.log_pow, Nat.cast_two, Real.log_mul h2.ne' h3.ne'] at hlog
  linarith

/-- Multiplying a strictly log-convex function `h` on `s` by `p ↦ x ^ (a * p + b)` (`0 < x`)
preserves strict log-convexity on `s`. -/
theorem StrictLogConvexOnSet.rpow_mul {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConvexOnSet s h) {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    StrictLogConvexOnSet s (fun p ↦ x ^ (a * p + b) * h p) := by
  refine ⟨fun p hp ↦ mul_pos (Real.rpow_pos_of_pos hx _) (hh.1 p hp), ⟨hh.2.1, ?_⟩⟩
  intro p hp q hq hpq α β hα hβ hαβ
  have hmem : α • p + β • q ∈ s := hh.2.1 hp hq hα.le hβ.le hαβ
  have heq : ∀ u ∈ s, Real.log (x ^ (a * u + b) * h u) =
      (a * u + b) * Real.log x + Real.log (h u) := fun u hu ↦ by
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (hh.1 u hu).ne', Real.log_rpow hx]
  dsimp only
  rw [heq _ hmem, heq p hp, heq q hq]
  have hstrict := hh.2.2 hp hq hpq hα hβ hαβ
  simp only [smul_eq_mul] at hstrict ⊢
  have hlin : (a * (α * p + β * q) + b) * Real.log x =
      α * ((a * p + b) * Real.log x) + β * ((a * q + b) * Real.log x) := by
    calc (a * (α * p + β * q) + b) * Real.log x
        = (a * (α * p + β * q) + (α + β) * b) * Real.log x := by rw [hαβ, one_mul]
      _ = α * ((a * p + b) * Real.log x) + β * ((a * q + b) * Real.log x) := by ring
  linarith

/-- Multiplying a strictly log-concave function `h` on `s` by `p ↦ x ^ (a * p + b)` (`0 < x`)
preserves strict log-concavity on `s`. -/
theorem StrictLogConcaveOnSet.rpow_mul {s : Set ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConcaveOnSet s h) {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    StrictLogConcaveOnSet s (fun p ↦ x ^ (a * p + b) * h p) := by
  have hinv := hh.inv.rpow_mul hx (-a) (-b)
  have heq : (fun p ↦ (x ^ (-a * p + -b) * (h p)⁻¹)⁻¹) =
      (fun p ↦ x ^ (a * p + b) * h p) := by
    ext p
    rw [mul_inv, inv_inv, ← Real.rpow_neg hx.le]
    congr 2
    ring
  simpa only [heq] using hinv.inv

/-- For a strictly log-convex function `h` on `(c, ∞)` and any shift `r > 0`, the ratio
`p ↦ h (p + r) / h p` is strictly increasing on `(c, ∞)`. -/
theorem StrictLogConvexOnSet.strictMonoOn_div_shift {c : ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConvexOnSet (Set.Ioi c) h) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun p ↦ h (p + r) / h p) (Set.Ioi c) := by
  intro p (hp : c < p) q (hq : c < q) hpq
  have hpr : p + r ∈ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
  have hqr : q + r ∈ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
  have hp_qr : p ≠ q + r := by linarith
  set δ : ℝ := q - p
  have hδ : 0 < δ := sub_pos.mpr hpq
  have hden : 0 < δ + r := add_pos hδ hr
  set t : ℝ := δ / (δ + r)
  have ht0 : 0 < t := div_pos hδ hden
  have h1t0 : 0 < 1 - t := by
    rw [sub_pos]
    exact (div_lt_one hden).mpr (lt_add_of_pos_right δ hr)
  have hcomb1 : (1 - t) • p + t • (q + r) = q := by
    simp only [smul_eq_mul, t, δ]
    field_simp
    ring
  have hcomb2 : t • p + (1 - t) • (q + r) = p + r := by
    simp only [smul_eq_mul, t, δ]
    field_simp
    ring
  have hc1 := hh.2.2 hp hqr hp_qr h1t0 ht0 (sub_add_cancel 1 t)
  have hc2 := hh.2.2 hp hqr hp_qr ht0 h1t0 (add_sub_cancel t 1)
  rw [hcomb1] at hc1
  rw [hcomb2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  have hlog : Real.log (h (p + r) / h p) < Real.log (h (q + r) / h q) := by
    rw [Real.log_div (hh.1 _ hpr).ne' (hh.1 p hp).ne',
      Real.log_div (hh.1 _ hqr).ne' (hh.1 q hq).ne']
    linarith
  exact (Real.log_lt_log_iff (div_pos (hh.1 _ hpr) (hh.1 p hp))
    (div_pos (hh.1 _ hqr) (hh.1 q hq))).mp hlog

/-- For a strictly log-concave function `h` on `(c, ∞)` and any shift `r > 0`, the ratio
`p ↦ h (p + r) / h p` is strictly decreasing on `(c, ∞)`. -/
theorem StrictLogConcaveOnSet.strictAntiOn_div_shift {c : ℝ} {h : ℝ → ℝ}
    (hh : StrictLogConcaveOnSet (Set.Ioi c) h) {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun p ↦ h (p + r) / h p) (Set.Ioi c) := by
  intro p (hp : c < p) q (hq : c < q) hpq
  have hmono := hh.inv.strictMonoOn_div_shift hr hp hq hpq
  dsimp only at hmono ⊢
  have hpr : p + r ∈ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
  have hqr : q + r ∈ Set.Ioi c := by simp only [Set.mem_Ioi]; linarith
  have hp_div : (h (p + r))⁻¹ / (h p)⁻¹ = (h (p + r) / h p)⁻¹ := by
    rw [inv_div_inv, inv_div]
  have hq_div : (h (q + r))⁻¹ / (h q)⁻¹ = (h (q + r) / h q)⁻¹ := by
    rw [inv_div_inv, inv_div]
  rw [hp_div, hq_div] at hmono
  exact (inv_lt_inv₀ (div_pos (hh.1 _ hpr) (hh.1 p hp))
    (div_pos (hh.1 _ hqr) (hh.1 q hq))).mp hmono

/-! ### Section 3: Complete monotonicity and positivity of Laplace integrals -/

/-- The Laplace transform `x ↦ ∫ t in Set.Ioi 0, g t * exp (-(x * t))` of a nonnegative
measurable function `g` on `(0, ∞)` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_integral_mul_exp {g : ℝ → ℝ}
    (hm : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hg : ∀ t > 0, 0 ≤ g t)
    (hint : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ g t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ ∫ t in Set.Ioi 0, g t * Real.exp (-(x * t))) := by
  let ν : Measure ℝ := (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity
    (fun t ↦ ((Real.toNNReal (g t) : ℝ≥0) : ℝ≥0∞))
  let μ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmeas_nn : AEMeasurable (fun t ↦ Real.toNNReal (g t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := hm.aemeasurable.real_toNNReal
  have hφ : ∀ x : ℝ, AEStronglyMeasurable (fun p : ℝ≥0 ↦ Real.exp (-(x * (p : ℝ)))) μ :=
    fun x => (by fun_prop : Continuous fun p : ℝ≥0 ↦ Real.exp (-(x * (p : ℝ)))).aestronglyMeasurable
  have hrep : TauCeti.RepresentsLaplaceOnIoi μ
      (fun x ↦ ∫ t in Set.Ioi 0, g t * Real.exp (-(x * t))) := by
    rw [TauCeti.representsLaplaceOnIoi_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [integrable_map_measure (hφ x) continuous_real_toNNReal.measurable.aemeasurable]
      change Integrable (fun t ↦ Real.exp (-(x * (Real.toNNReal t : ℝ)))) ν
      rw [integrable_withDensity_iff_integrable_coe_smul₀ hmeas_nn]
      exact (hint x hx).congr_fun (fun t (ht : 0 < t) => by
        simp only [smul_eq_mul, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (g t) (hg t ht)])
        measurableSet_Ioi
    · rw [TauCeti.laplaceTransform_apply,
        integral_map continuous_real_toNNReal.measurable.aemeasurable (hφ x)]
      change (∫ t in Set.Ioi 0, g t * Real.exp (-(x * t))) =
        ∫ t, Real.exp (-(x * (Real.toNNReal t : ℝ))) ∂ν
      rw [integral_withDensity_eq_integral_smul₀ hmeas_nn]
      exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [NNReal.smul_def, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (g t) (hg t ht),
          smul_eq_mul]
  exact hrep.isCompletelyMonotoneOnIoi

/-- Strict positivity of `∫ t in Set.Ioi 0, g t * exp (-(x * t))` when `g` is nonnegative
and positive almost everywhere on `(0, ∞)`. -/
theorem integral_mul_exp_pos_of_nonneg_ae_pos {g : ℝ → ℝ}
    (hg_nonneg : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), 0 ≤ g t)
    (hg_pos : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), 0 < g t)
    {x : ℝ}
    (hint : MeasureTheory.IntegrableOn (fun t ↦ g t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    0 < ∫ t in Set.Ioi 0, g t * Real.exp (-(x * t)) := by
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      (fun t ↦ g t * Real.exp (-(x * t))) :=
    hg_nonneg.mono fun t ht => mul_nonneg ht (Real.exp_pos _).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  set s : Set ℝ := Function.support (fun t ↦ g t * Real.exp (-(x * t)))
  have hs_null : NullMeasurableSet s (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hint.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton 0).compl
  have hcompl_zero : MeasureTheory.volume.restrict (Set.Ioi 0) sᶜ = 0 :=
    ae_iff.mp (hg_pos.mono fun t ht => by simp [s, ht.ne'])
  have huniv := measure_add_measure_compl₀ hs_null
  rw [hcompl_zero, add_zero, Measure.restrict_apply_univ, Real.volume_Ioi] at huniv
  rw [← Measure.restrict_apply₀ hs_null, huniv]; exact ENNReal.zero_lt_top

/-- Strict positivity of `∫ t in Set.Ioi 0, g t * exp (-(x * t))` when `g > 0` on `(0, ∞)`. -/
theorem integral_mul_exp_pos_of_pos {g : ℝ → ℝ} (hg : ∀ t > 0, 0 < g t)
    {x : ℝ} (hx : 0 < x)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ g t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    0 < ∫ t in Set.Ioi 0, g t * Real.exp (-(x * t)) := by
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      (fun t ↦ g t * Real.exp (-(x * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (hg t ht).le (Real.exp_pos _).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      Function.support (fun t ↦ g t * Real.exp (-(x * t))) ∩ Set.Ioi 0 := fun t ht =>
    ⟨(mul_pos (hg t ht.1) ((Real.exp_pos (-x)).trans
      (Real.exp_lt_exp.mpr (neg_lt_neg (by nlinarith [ht.2]))))).ne', ht.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]; exact zero_lt_one

/-- Complete monotonicity of `laplaceMoment f p` on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_laplaceMoment {f : ℝ → ℝ} {p : ℝ}
    (hm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hf : ∀ t > 0, 0 ≤ f t)
    (hint : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi (laplaceMoment f p) :=
  isCompletelyMonotoneOnIoi_integral_mul_exp
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ p).aestronglyMeasurable.mul hm)
    (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le p) (hf t ht)) hint

/-- Strict positivity of `laplaceMoment f p x` for `x > 0` when `f > 0` on `(0, ∞)`. -/
theorem laplaceMoment_pos {f : ℝ → ℝ} {p x : ℝ} (hf : ∀ t > 0, 0 < f t) (hx : 0 < x)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ t ^ p * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    0 < laplaceMoment f p x :=
  integral_mul_exp_pos_of_pos (fun t ht => mul_pos (Real.rpow_pos_of_pos ht p) (hf t ht)) hx hint

end Papers.arxiv_2507_10954
