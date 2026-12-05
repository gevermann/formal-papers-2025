module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Steven D Miller,
"The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes", arXiv:2502.16859 (v1),
https://arxiv.org/abs/2502.16859. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Finance.KellyPortfolio.ClosedForm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Kelly Utility, Critical Ruin-Threshold Fraction, and Small-Edge Asymptotics

This module formalizes Section 3 (lines 377–626) of Steven D Miller, *The Kelly Criterion And
Utility Function Optimisation For Stochastic Binary Games: Submartingale And Supermartingale
Regimes*, `arXiv:2502.16859v1`, under standard Lean axioms:

1. **Kelly utility function and Kelly fraction**:
   - `kellyUtility`: analytic logarithmic growth-rate utility
     $U(F, p) = p \log(1 + F) + (1 - p) \log(1 - F)$, connected to
     `ProbabilityTheory.expectedLogGrowth` on `ProbabilityTheory.binaryBetReturn 1 1` via
     `kellyUtility_eq_expectedLogGrowth`.
   - `kellyFraction`: signed edge $F_K(p) = p - (1 - p) = 2p - 1$, identified
     with `ProbabilityTheory.binaryKellyFraction p 1 1`.
2. **Concavity, derivatives, and unique global optimization**:
   - First and second derivatives of `kellyUtility` on $(-1, 1)$, strict concavity for
     $p \in (0, 1)$, strict monotonicity on $[0, F_K(p)]$ and strict antimonotonicity on
     $[F_K(p), 1)$ for $p \in [1/2, 1)$, and unique global optimality on $(-1, 1)$ and $[0, 1)$.
3. **Shannon binary entropy identity and zero-growth critical fraction**:
   - Optimal growth rate $U(F_K(p), p) = \log 2 - H(p)$ in terms of `Real.binEntropy`, divergence
     $U(F, p) \to -\infty$ as $F \to 1^-$, unique positive zero
     `criticalFraction` $F_*(p) \in (F_K(p), 1)$ for $p \in (1/2, 1)$, log-ratio
     characterization, and full sign decomposition of $[0, 1)$.
4. **Monotonicity in win probability and sharp small-edge asymptotics**:
   - Exact difference identity and strict monotonicity in $p$ for $F \in (0, 1)$.
   - Universal strict upper bound $F_*(p) < 2 F_K(p)$ on $(1/2, 1)$, explicit fifth-order sandwich
     $2 F_K(p) - \frac{4}{3} F_K(p)^3 < F_*(p) < 2 F_K(p) - \frac{4}{3} F_K(p)^3 + F_K(p)^5$ on
     $(1/2, 3/4)$, and sharp $p \to (1/2)^+$ asymptotics.

## Main declarations

* `kellyUtility`, `kellyFraction`, `kellyFraction_eq_binaryKellyFraction`,
  `kellyUtility_eq_expectedLogGrowth`
* `hasDerivAt_kellyUtility`, `deriv_kellyUtility_eq`, `deriv_kellyUtility_kellyFraction`,
  `deriv_deriv_kellyUtility`, `strictConcaveOn_kellyUtility`, `kellyUtility_le_kellyFraction`,
  `kellyUtility_eq_kellyFraction_iff`, `isMaxOn_kellyUtility_Ico_abs`
* `kellyUtility_kellyFraction_eq_log_two_sub_binEntropy`, `kellyUtility_kellyFraction_pos`,
  `tendsto_kellyUtility_nhdsWithin_one`
* `existsUnique_criticalFraction`, `criticalFraction`, `criticalFraction_mem_Ioo`,
  `kellyUtility_criticalFraction`, `eq_criticalFraction_iff`,
  `log_one_add_criticalFraction_div_log_one_sub`
* `Ico_zero_one_eq_union_kellyFraction_criticalFraction`, `kellyUtility_pos_iff`,
  `kellyUtility_nonneg_iff`, `kellyUtility_neg_iff`, `kellyUtility_eq_zero_iff`
* `kellyUtility_sub_kellyUtility`, `kellyUtility_lt_kellyUtility_of_lt`,
  `strictMonoOn_kellyUtility_sub`
* `criticalFraction_lt_two_mul_kellyFraction`, `tendsto_criticalFraction_div_kellyFraction`,
  `isBigO_criticalFraction_sub_two_kellyFraction`, `isBigO_criticalFraction_cubic`,
  `tendsto_criticalFraction_cubic_coeff`

## Source correspondence

Anchored to `KELLYBINARYFINAL.tex` (`arXiv:2502.16859v1`, Section 3,
lines 377–626):
* **Definition 3.2 & Lemma 3.3 (lines 377–399)**: `kellyUtility`,
  `kellyUtility_eq_expectedLogGrowth`, `kellyFraction`, `kellyFraction_eq_binaryKellyFraction`.
* **Theorem 3.4 (lines 401–422)**: `hasDerivAt_kellyUtility`, `deriv_kellyUtility_eq`,
  `deriv_kellyUtility_kellyFraction`, `deriv_deriv_kellyUtility`, `deriv_deriv_kellyUtility_neg`,
  `strictConcaveOn_kellyUtility`, `strictMonoOn_kellyUtility`, `strictAntiOn_kellyUtility`,
  `kellyUtility_le_kellyFraction`, `kellyUtility_eq_kellyFraction_iff`,
  `isMaxOn_kellyUtility_Ico_abs`, `errata_thm_3_4_abs_suboptimal_of_lt_half`.
* **Lemma 3.5 & Corollary 3.6 (lines 423–444)**:
  `kellyUtility_kellyFraction_eq`, `kellyUtility_kellyFraction_eq_log_two_sub_binEntropy`,
  `kellyFraction_mem_Ioc_iff`, `kellyFraction_neg_iff`, `kellyUtility_kellyFraction_one_half`,
  `kellyUtility_kellyFraction_pos`.
* **Corollaries 3.7–3.8 & Proposition 3.9 (lines 445–478)**:
  `tendsto_kellyUtility_nhdsWithin_one`, `existsUnique_criticalFraction`, `criticalFraction`,
  `criticalFraction_mem_Ioo`, `kellyUtility_criticalFraction`, `eq_criticalFraction_iff`,
  `log_one_add_criticalFraction_div_log_one_sub`,
  `log_one_add_criticalFraction_div_log_one_sub_eq`,
  `Ico_zero_one_eq_union_kellyFraction_criticalFraction`, `kellyUtility_pos_iff`,
  `kellyUtility_nonneg_iff`, `kellyUtility_neg_iff`, `kellyUtility_eq_zero_iff`.
* **Lemma 3.11 (lines 526–555)**: `kellyUtility_sub_kellyUtility`,
  `kellyUtility_lt_kellyUtility_of_lt`, `kellyUtility_le_kellyUtility_of_le`,
  `strictMonoOn_kellyUtility_sub`, `errata_lem_3_11_at_zero`.
* **Lemma 3.12 (lines 565–626)**: `criticalFraction_lt_two_mul_kellyFraction`,
  `two_mul_kellyFraction_sub_cubic_lt_criticalFraction`,
  `criticalFraction_lt_two_mul_kellyFraction_sub_cubic_add_quintic`, `errata_lem_3_12_cubic_sign`,
  `errata_lem_3_12_at_thirteen_twentyfifths`, `errata_lem_3_12_tendsto_paper_cubic_error`,
  `tendsto_criticalFraction_div_kellyFraction`, `isBigO_criticalFraction_sub_two_kellyFraction`,
  `isBigO_criticalFraction_cubic`, `tendsto_criticalFraction_cubic_coeff`.
-/

@[expose] public section

namespace Papers.arxiv_2502_16859

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Kelly utility function and Kelly fraction -/

section Definitions

/-- Analytic logarithmic growth-rate utility function
$U(F, p) = p \log(1 + F) + (1 - p) \log(1 - F)$ of betting fraction $F$ in an even-money binary
game with win probability $p$. -/
noncomputable def kellyUtility (F p : ℝ) : ℝ :=
  p * Real.log (1 + F) + (1 - p) * Real.log (1 - F)

lemma kellyUtility_def (F p : ℝ) :
    kellyUtility F p = p * Real.log (1 + F) + (1 - p) * Real.log (1 - F) := rfl

@[simp, grind =]
lemma kellyUtility_zero (p : ℝ) : kellyUtility 0 p = 0 := by
  simp [kellyUtility_def]

lemma kellyUtility_neg (F p : ℝ) : kellyUtility (-F) p = kellyUtility F (1 - p) := by
  rw [kellyUtility_def, kellyUtility_def]
  have h1 : 1 + -F = 1 - F := by ring
  have h2 : 1 - -F = 1 + F := by ring
  rw [h1, h2]
  ring

/-- For $p \in [0, 1]$, `kellyUtility F p` agrees with the single-period `expectedLogGrowth` of the
two-asset portfolio placing weight $F$ on the risky even-money wager and $1 - F$ on cash in
`binaryBetReturn 1 1`. -/
theorem kellyUtility_eq_expectedLogGrowth {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : ℝ) :
    kellyUtility F p =
      expectedLogGrowth
        (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false)
        (binaryBetReturn 1 1) (fun j : Bool ↦ if j then F else 1 - F) := by
  have hP : ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false =
      bernoulliMeasure true false ⟨p, hp0, hp1⟩ := by
    rw [bernoulliMeasure_def, ENNReal.ofReal_eq_coe_nnreal hp0,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
    rfl
  rw [expectedLogGrowth_def, hP, integral_bernoulliMeasure]
  simp only [smul_eq_mul, portfolioLogGrowth_apply, portfolioGrossReturn_apply, Fintype.sum_bool,
    binaryBetReturn_apply, ↓reduceIte, Bool.false_eq_true]
  rw [kellyUtility_def]
  congr 2 <;> congr 1 <;> ring

/-- Signed Kelly betting fraction $F_K(p) = p - (1 - p)$ for an even-money binary game with win
probability $p$. -/
def kellyFraction (p : ℝ) : ℝ := p - (1 - p)

lemma kellyFraction_def (p : ℝ) : kellyFraction p = p - (1 - p) := rfl

lemma kellyFraction_eq_two_mul_sub_one (p : ℝ) : kellyFraction p = 2 * p - 1 := by
  rw [kellyFraction_def]; ring

lemma kellyFraction_eq_abs_of_ge {p : ℝ} (hp : 1 / 2 ≤ p) :
    kellyFraction p = |p - (1 - p)| := by
  rw [kellyFraction_def, abs_of_nonneg (by linarith)]

@[simp, grind =]
lemma kellyFraction_two_inv : kellyFraction 2⁻¹ = 0 := by
  rw [kellyFraction_def]; norm_num

@[grind =]
lemma kellyFraction_one_half : kellyFraction (1 / 2) = 0 := by
  simp

@[simp, grind =]
lemma kellyFraction_zero : kellyFraction 0 = -1 := by
  rw [kellyFraction_def]; norm_num

@[simp, grind =]
lemma kellyFraction_one : kellyFraction 1 = 1 := by
  rw [kellyFraction_def]; norm_num

lemma kellyFraction_one_sub (p : ℝ) : kellyFraction (1 - p) = -kellyFraction p := by
  rw [kellyFraction_def, kellyFraction_def]; ring

/-- Agreement of `kellyFraction p` with the general closed-form `binaryKellyFraction p 1 1` at unit
win/loss odds $a = b = 1$. -/
theorem kellyFraction_eq_binaryKellyFraction (p : ℝ) :
    kellyFraction p = binaryKellyFraction p 1 1 := by
  rw [kellyFraction_def, binaryKellyFraction_def]; ring

lemma kellyFraction_pos_iff {p : ℝ} : 0 < kellyFraction p ↔ 1 / 2 < p := by
  rw [kellyFraction_eq_two_mul_sub_one]; constructor <;> intro h <;> linarith

/-- The Kelly fraction `kellyFraction p` is strictly negative if and only if $p < 1/2$. -/
theorem kellyFraction_neg_iff {p : ℝ} : kellyFraction p < 0 ↔ p < 1 / 2 := by
  rw [kellyFraction_eq_two_mul_sub_one]; constructor <;> intro h <;> linarith

lemma kellyFraction_nonneg_iff {p : ℝ} : 0 ≤ kellyFraction p ↔ 1 / 2 ≤ p := by
  rw [kellyFraction_eq_two_mul_sub_one]; constructor <;> intro h <;> linarith

lemma kellyFraction_lt_one_iff {p : ℝ} : kellyFraction p < 1 ↔ p < 1 := by
  rw [kellyFraction_eq_two_mul_sub_one]; constructor <;> intro h <;> linarith

lemma neg_one_lt_kellyFraction_iff {p : ℝ} : -1 < kellyFraction p ↔ 0 < p := by
  rw [kellyFraction_eq_two_mul_sub_one]; constructor <;> intro h <;> linarith

lemma kellyFraction_mem_Ioo_iff {p : ℝ} :
    kellyFraction p ∈ Set.Ioo (-1 : ℝ) 1 ↔ p ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [Set.mem_Ioo, neg_one_lt_kellyFraction_iff, kellyFraction_lt_one_iff]

/-- The Kelly fraction `kellyFraction p` lies in $(0, 1]$ if and only if $p \in (1/2, 1]$. -/
theorem kellyFraction_mem_Ioc_iff {p : ℝ} :
    kellyFraction p ∈ Set.Ioc 0 1 ↔ p ∈ Set.Ioc (1 / 2) 1 := by
  rw [kellyFraction_eq_two_mul_sub_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end Definitions

/-! ### Concavity, derivatives, and unique global optimization -/

section Optimization

/-- Pointwise continuity of `F ↦ kellyUtility F p` at every interior fraction $F \in (-1, 1)$. -/
theorem continuousAt_kellyUtility {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    ContinuousAt (fun x ↦ kellyUtility x p) F := by
  have h1 : 1 + F ≠ 0 := by linarith [hF.1]
  have h2 : 1 - F ≠ 0 := by linarith [hF.2]
  rw [funext fun x ↦ kellyUtility_def x p]
  exact ((continuousAt_const.add continuousAt_id).log h1 |>.const_mul p).add
    ((continuousAt_const.sub continuousAt_id).log h2 |>.const_mul (1 - p))

/-- Continuity of `F ↦ kellyUtility F p` on the open interval $(-1, 1)$. -/
theorem continuousOn_kellyUtility (p : ℝ) :
    ContinuousOn (fun F ↦ kellyUtility F p) (Set.Ioo (-1 : ℝ) 1) :=
  fun _ hF ↦ (continuousAt_kellyUtility hF p).continuousWithinAt

/-- First derivative of `F ↦ kellyUtility F p` at any $F \in (-1, 1)$. -/
theorem hasDerivAt_kellyUtility {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    HasDerivAt (fun x ↦ kellyUtility x p) (p / (1 + F) - (1 - p) / (1 - F)) F := by
  have h1 : 1 + F ≠ 0 := by linarith [hF.1]
  have h2 : 1 - F ≠ 0 := by linarith [hF.2]
  rw [funext fun x ↦ kellyUtility_def x p]
  have hd1 : HasDerivAt (fun x ↦ p * Real.log (1 + x)) (p * (1 / (1 + F))) F :=
    (((hasDerivAt_id F).const_add 1).log h1).const_mul p
  have hd2 : HasDerivAt (fun x ↦ (1 - p) * Real.log (1 - x))
      ((1 - p) * ((0 - 1) / (1 - F))) F :=
    (((hasDerivAt_const F (1 : ℝ)).sub (hasDerivAt_id F)).log h2).const_mul (1 - p)
  convert hd1.add hd2 using 1
  ring

/-- Pointwise first derivative formula for `F ↦ kellyUtility F p` on $(-1, 1)$. -/
theorem deriv_kellyUtility {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    deriv (fun x ↦ kellyUtility x p) F = p / (1 + F) - (1 - p) / (1 - F) :=
  (hasDerivAt_kellyUtility hF p).deriv

/-- Factored first derivative formula
$\frac{\mathrm{d}}{\mathrm{d}F} U(F, p) = \frac{F_K(p) - F}{(1 + F)(1 - F)}$ on $(-1, 1)$. -/
theorem deriv_kellyUtility_eq {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    deriv (fun x ↦ kellyUtility x p) F = (kellyFraction p - F) / ((1 + F) * (1 - F)) := by
  have h1 : 1 + F ≠ 0 := by linarith [hF.1]
  have h2 : 1 - F ≠ 0 := by linarith [hF.2]
  rw [deriv_kellyUtility hF p, kellyFraction_def]
  field_simp [h1, h2]
  ring

/-- Stationarity of `kellyUtility` at `kellyFraction p` for $p \in (0, 1)$. -/
theorem deriv_kellyUtility_kellyFraction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (fun x ↦ kellyUtility x p) (kellyFraction p) = 0 := by
  rw [deriv_kellyUtility_eq (kellyFraction_mem_Ioo_iff.mpr ⟨hp0, hp1⟩) p, sub_self, zero_div]

/-- Second derivative `HasDerivAt` for `F ↦ kellyUtility F p` on $(-1, 1)$. -/
theorem hasDerivAt_deriv_kellyUtility {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    HasDerivAt (deriv (fun x ↦ kellyUtility x p))
      (-p / (1 + F) ^ 2 - (1 - p) / (1 - F) ^ 2) F := by
  have h1 : 1 + F ≠ 0 := by linarith [hF.1]
  have h2 : 1 - F ≠ 0 := by linarith [hF.2]
  have heq : deriv (fun x ↦ kellyUtility x p) =ᶠ[𝓝 F]
      fun x ↦ p * (1 + x)⁻¹ - (1 - p) * (1 - x)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx
    rw [deriv_kellyUtility hx p, div_eq_mul_inv, div_eq_mul_inv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun x ↦ p * (1 + x)⁻¹) (p * (-1 / (1 + F) ^ 2)) F :=
    (((hasDerivAt_id F).const_add 1).inv h1).const_mul p
  have hd2 : HasDerivAt (fun x ↦ (1 - p) * (1 - x)⁻¹)
      ((1 - p) * (-(0 - 1) / (1 - F) ^ 2)) F :=
    (((hasDerivAt_const F (1 : ℝ)).sub (hasDerivAt_id F)).inv h2).const_mul (1 - p)
  convert hd1.sub hd2 using 1
  ring

/-- Second derivative formula
$\frac{\mathrm{d}^2}{\mathrm{d}F^2} U(F, p) = -\frac{p}{(1 + F)^2} - \frac{1 - p}{(1 - F)^2}$
for $F \in (-1, 1)$. -/
theorem deriv_deriv_kellyUtility {F : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    deriv (deriv (fun x ↦ kellyUtility x p)) F = -p / (1 + F) ^ 2 - (1 - p) / (1 - F) ^ 2 :=
  (hasDerivAt_deriv_kellyUtility hF p).deriv

/-- Strict negativity of the second derivative of `kellyUtility` on $(-1, 1)$ for $p \in (0, 1)$. -/
theorem deriv_deriv_kellyUtility_neg {F p : ℝ} (hF : F ∈ Set.Ioo (-1 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (deriv (fun x ↦ kellyUtility x p)) F < 0 := by
  rw [deriv_deriv_kellyUtility hF p]
  have h1 : 0 < (1 + F) ^ 2 := sq_pos_of_pos (by linarith [hF.1])
  have h2 : 0 < (1 - F) ^ 2 := sq_pos_of_pos (by linarith [hF.2])
  have hneg1 : -p / (1 + F) ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp0) h1
  have hpos2 : 0 < (1 - p) / (1 - F) ^ 2 := div_pos (sub_pos.mpr hp1) h2
  linarith

/-- Strict concavity of `F ↦ kellyUtility F p` on $(-1, 1)$ for $p \in (0, 1)$. -/
theorem strictConcaveOn_kellyUtility {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun F ↦ kellyUtility F p) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo (-1) 1) (continuousOn_kellyUtility p)
    fun F hF ↦ ?_
  rw [interior_Ioo] at hF
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply] using deriv_deriv_kellyUtility_neg hF hp0 hp1

/-- When $p < 1$, `F ↦ kellyUtility F p` is strictly increasing on $(-1, F_K(p)]$. -/
theorem strictMonoOn_kellyUtility_Ioc {p : ℝ} (hp1 : p < 1) :
    StrictMonoOn (fun F ↦ kellyUtility F p) (Set.Ioc (-1) (kellyFraction p)) := by
  have hk1 : kellyFraction p < 1 := kellyFraction_lt_one_iff.mpr hp1
  refine strictMonoOn_of_deriv_pos (convex_Ioc (-1) (kellyFraction p))
    ((continuousOn_kellyUtility p).mono fun F hF ↦ ⟨hF.1, hF.2.trans_lt hk1⟩) fun F hF ↦ ?_
  rw [interior_Ioc] at hF
  have hF_Ioo : F ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hF.1, hF.2.trans hk1⟩
  rw [deriv_kellyUtility_eq hF_Ioo p]
  exact div_pos (sub_pos.mpr hF.2) (mul_pos (by linarith [hF_Ioo.1]) (by linarith [hF_Ioo.2]))

/-- When $p < 1$, `F ↦ kellyUtility F p` is strictly increasing on $[0, F_K(p)]$. -/
theorem strictMonoOn_kellyUtility {p : ℝ} (hp1 : p < 1) :
    StrictMonoOn (fun F ↦ kellyUtility F p) (Set.Icc 0 (kellyFraction p)) :=
  (strictMonoOn_kellyUtility_Ioc hp1).mono fun F hF ↦ ⟨by linarith [hF.1], hF.2⟩

/-- When $0 < p$, `F ↦ kellyUtility F p` is strictly decreasing on $[F_K(p), 1)$. -/
theorem strictAntiOn_kellyUtility {p : ℝ} (hp0 : 0 < p) :
    StrictAntiOn (fun F ↦ kellyUtility F p) (Set.Ico (kellyFraction p) 1) := by
  have hk0 : -1 < kellyFraction p := neg_one_lt_kellyFraction_iff.mpr hp0
  refine strictAntiOn_of_deriv_neg (convex_Ico (kellyFraction p) 1)
    ((continuousOn_kellyUtility p).mono fun F hF ↦ ⟨hk0.trans_le hF.1, hF.2⟩) fun F hF ↦ ?_
  rw [interior_Ico] at hF
  have hF_Ioo : F ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hk0.trans hF.1, hF.2⟩
  rw [deriv_kellyUtility_eq hF_Ioo p]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hF.1)
    (mul_pos (by linarith [hF_Ioo.1]) (by linarith [hF_Ioo.2]))

/-- Strict global optimality of `kellyFraction p` on $(-1, 1)$ for $p \in (0, 1)$: every
$F \in (-1, 1)$ with $F \neq F_K(p)$ has strictly smaller utility. -/
theorem kellyUtility_lt_kellyFraction {F p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ioo (-1 : ℝ) 1) (hne : F ≠ kellyFraction p) :
    kellyUtility F p < kellyUtility (kellyFraction p) p := by
  have hk : kellyFraction p ∈ Set.Ioo (-1 : ℝ) 1 := kellyFraction_mem_Ioo_iff.mpr ⟨hp0, hp1⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_kellyUtility_Ioc hp1 ⟨hF.1, hlt.le⟩ ⟨hk.1, le_rfl⟩ hlt
  · exact strictAntiOn_kellyUtility hp0 ⟨le_rfl, hk.2⟩ ⟨hgt.le, hF.2⟩ hgt

/-- Global upper bound `kellyUtility F p ≤ kellyUtility (kellyFraction p) p` for $F \in (-1, 1)$
and $p \in (0, 1)$. -/
theorem kellyUtility_le_kellyFraction {F p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ioo (-1 : ℝ) 1) :
    kellyUtility F p ≤ kellyUtility (kellyFraction p) p := by
  rcases eq_or_ne F (kellyFraction p) with rfl | hne
  · exact le_rfl
  · exact (kellyUtility_lt_kellyFraction hp0 hp1 hF hne).le

/-- Unique equality characterization for the global maximum of `kellyUtility` on $(-1, 1)$. -/
theorem kellyUtility_eq_kellyFraction_iff {F p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ioo (-1 : ℝ) 1) :
    kellyUtility F p = kellyUtility (kellyFraction p) p ↔ F = kellyFraction p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  exact (kellyUtility_lt_kellyFraction hp0 hp1 hF hne).ne heq

/-- `kellyFraction p` maximizes `F ↦ kellyUtility F p` over $(-1, 1)$ when $p \in (0, 1)$. -/
theorem isMaxOn_kellyUtility_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsMaxOn (fun F ↦ kellyUtility F p) (Set.Ioo (-1 : ℝ) 1) (kellyFraction p) :=
  fun _ hF ↦ kellyUtility_le_kellyFraction hp0 hp1 hF

/-- When $1/2 \le p < 1$, the absolute edge $|p - (1 - p)|$ maximizes `F ↦ kellyUtility F p` over
the non-ruin betting interval $[0, 1)$. -/
theorem isMaxOn_kellyUtility_Ico_abs {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    IsMaxOn (fun F ↦ kellyUtility F p) (Set.Ico 0 1) |p - (1 - p)| := by
  rw [← kellyFraction_eq_abs_of_ge hp]
  exact fun F hF ↦ kellyUtility_le_kellyFraction (by linarith) hp1 ⟨by linarith [hF.1], hF.2⟩

/-- Unique maximizer characterization on $[0, 1)$ for $1/2 \le p < 1$: utility equals
`kellyUtility |p - (1 - p)| p` if and only if $F = |p - (1 - p)|$. -/
theorem kellyUtility_eq_kellyUtility_abs_iff {F p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1)
    (hF : F ∈ Set.Ico 0 1) :
    kellyUtility F p = kellyUtility |p - (1 - p)| p ↔ F = |p - (1 - p)| := by
  rw [← kellyFraction_eq_abs_of_ge hp]
  exact kellyUtility_eq_kellyFraction_iff (by linarith) hp1 ⟨by linarith [hF.1], hF.2⟩

/-- In an unfavorable binary game ($0 < p < 1/2$), betting the positive fraction $|p - (1 - p)|$
yields strictly negative expected log-growth, strictly below abstaining ($F = 0$). -/
theorem errata_thm_3_4_abs_suboptimal_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    kellyUtility |p - (1 - p)| p < 0 := by
  have habs_eq : |p - (1 - p)| = 1 - 2 * p := by
    rw [abs_of_neg (by linarith)]; ring
  have hk_neg : kellyFraction p < 0 := kellyFraction_neg_iff.mpr hp
  have hanti := strictAntiOn_kellyUtility hp0
  have h0_mem : (0 : ℝ) ∈ Set.Ico (kellyFraction p) 1 := ⟨hk_neg.le, zero_lt_one⟩
  have habs_mem : |p - (1 - p)| ∈ Set.Ico (kellyFraction p) 1 := by
    rw [habs_eq]; exact ⟨by linarith, by linarith⟩
  have habs_pos : 0 < |p - (1 - p)| := by rw [habs_eq]; linarith
  simpa only [kellyUtility_zero] using hanti h0_mem habs_mem habs_pos

/-- When $0 < p < 1/2$, $|p - (1 - p)|$ does not maximize `kellyUtility · p` on $[0, 1)$. -/
theorem not_isMaxOn_kellyUtility_Ico_abs_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ¬ IsMaxOn (fun F ↦ kellyUtility F p) (Set.Ico 0 1) |p - (1 - p)| := by
  intro hmax
  have hle : kellyUtility 0 p ≤ kellyUtility |p - (1 - p)| p :=
    hmax ⟨le_rfl, zero_lt_one⟩
  rw [kellyUtility_zero] at hle
  exact (errata_thm_3_4_abs_suboptimal_of_lt_half hp0 hp).not_ge hle

end Optimization

/-! ### Shannon binary entropy identity and zero-growth critical fraction -/

section EntropyAndCriticalFraction

/-- Explicit logarithmic expansion of the optimal Kelly growth rate
$U(F_K(p), p) = \log 2 + p \log p + (1 - p) \log(1 - p)$ for $p \in (0, 1)$. -/
theorem kellyUtility_kellyFraction_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    kellyUtility (kellyFraction p) p =
      Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have h1 : 1 + kellyFraction p = 2 * p := by rw [kellyFraction_eq_two_mul_sub_one]; ring
  have h2 : 1 - kellyFraction p = 2 * (1 - p) := by rw [kellyFraction_eq_two_mul_sub_one]; ring
  rw [kellyUtility_def, h1, h2, Real.log_mul two_ne_zero hp0.ne',
    Real.log_mul two_ne_zero (sub_pos.mpr hp1).ne']
  ring

/-- Shannon binary entropy identity $U(F_K(p), p) = \log 2 - H(p)$ for $p \in (0, 1)$. -/
theorem kellyUtility_kellyFraction_eq_log_two_sub_binEntropy {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    kellyUtility (kellyFraction p) p = Real.log 2 - Real.binEntropy p := by
  rw [kellyUtility_kellyFraction_eq hp0 hp1, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- At a fair coin ($p = 1/2$), the optimal Kelly utility vanishes. -/
theorem kellyUtility_kellyFraction_one_half :
    kellyUtility (kellyFraction (1 / 2)) (1 / 2) = 0 := by
  simp

/-- Strict positivity of the optimal Kelly utility $U(F_K(p), p) > 0$ when $1/2 < p < 1$. -/
theorem kellyUtility_kellyFraction_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 < kellyUtility (kellyFraction p) p := by
  rw [kellyUtility_kellyFraction_eq_log_two_sub_binEntropy (by linarith) hp1, sub_pos,
    Real.binEntropy_lt_log_two]
  linarith

/-- As the betting fraction approaches full bankroll ($F \to 1^-$) with $p < 1$, the logarithmic
utility diverges to $-\infty$. -/
theorem tendsto_kellyUtility_nhdsWithin_one {p : ℝ} (hp1 : p < 1) :
    Tendsto (fun F ↦ kellyUtility F p) (𝓝[<] 1) atBot := by
  have hsub_tendsto : Tendsto (fun F : ℝ ↦ 1 - F) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, eventually_nhdsWithin_of_forall fun F hF ↦ sub_pos.mpr hF⟩
    have hcont : ContinuousAt (fun F : ℝ ↦ 1 - F) 1 := continuousAt_const.sub continuousAt_id
    simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_bot : Tendsto (fun F ↦ Real.log (1 - F)) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub_tendsto
  have hmul_bot : Tendsto (fun F ↦ (1 - p) * Real.log (1 - F)) (𝓝[<] 1) atBot :=
    Tendsto.const_mul_atBot (sub_pos.mpr hp1) hlog_bot
  have h1_cont : Tendsto (fun F ↦ p * Real.log (1 + F)) (𝓝[<] 1) (𝓝 (p * Real.log 2)) := by
    have hcont : ContinuousAt (fun F : ℝ ↦ p * Real.log (1 + F)) 1 :=
      ((continuousAt_const.add continuousAt_id).log (by norm_num)).const_mul p
    simpa only [one_add_one_eq_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [funext fun F ↦ kellyUtility_def F p]
  exact h1_cont.add_atBot hmul_bot

/-- For $1/2 < p < 1$, there exists a unique interior betting fraction $F_* \in (0, 1)$ at which
`kellyUtility F_* p = 0`. -/
theorem existsUnique_criticalFraction {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∃! F, F ∈ Set.Ioo (0 : ℝ) 1 ∧ kellyUtility F p = 0 := by
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hk_lt1 : kellyFraction p < 1 := kellyFraction_lt_one_iff.mpr hp1
  have hk_val : 0 < kellyUtility (kellyFraction p) p := kellyUtility_kellyFraction_pos hp hp1
  have hev_neg : ∀ᶠ F in 𝓝[<] (1 : ℝ), kellyUtility F p < 0 :=
    (tendsto_kellyUtility_nhdsWithin_one hp1).eventually (eventually_lt_atBot 0)
  have hev : ∀ᶠ F in 𝓝[<] (1 : ℝ), F ∈ Set.Ioo (kellyFraction p) 1 ∧ kellyUtility F p < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hk_lt1, hev_neg] with F h1 h2 using ⟨h1, h2⟩
  obtain ⟨b, hb_mem, hb_neg⟩ := hev.exists
  have hcont_kb : ContinuousOn (fun F ↦ kellyUtility F p) (Set.Icc (kellyFraction p) b) :=
    (continuousOn_kellyUtility p).mono
      fun F hF ↦ ⟨by linarith [hF.1], hF.2.trans_lt hb_mem.2⟩
  obtain ⟨F₀, hF₀_Icc, hF₀_zero⟩ := intermediate_value_Icc' hb_mem.1.le hcont_kb
    ⟨hb_neg.le, hk_val.le⟩
  dsimp only at hF₀_zero
  have hF₀_gt_k : kellyFraction p < F₀ := lt_of_le_of_ne hF₀_Icc.1 fun h ↦ by
    rw [h, hF₀_zero] at hk_val; exact lt_irrefl 0 hk_val
  have hF₀_lt_1 : F₀ < 1 := hF₀_Icc.2.trans_lt hb_mem.2
  refine ⟨F₀, ⟨⟨hk_pos.trans hF₀_gt_k, hF₀_lt_1⟩, hF₀_zero⟩, fun F ⟨hF_Ioo, hF_zero⟩ ↦ ?_⟩
  have hF_gt_k : kellyFraction p < F := by
    by_contra hle
    push Not at hle
    have hpos : kellyUtility 0 p < kellyUtility F p :=
      strictMonoOn_kellyUtility hp1 ⟨le_rfl, hk_pos.le⟩ ⟨hF_Ioo.1.le, hle⟩ hF_Ioo.1
    rw [kellyUtility_zero, hF_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (strictAntiOn_kellyUtility (by linarith)).injOn
    ⟨hF_gt_k.le, hF_Ioo.2⟩ ⟨hF₀_gt_k.le, hF₀_lt_1⟩ (hF_zero.trans hF₀_zero.symm)

/-- Critical non-trivial zero-growth betting fraction $F_*(p) \in (0, 1)$ solving $U(F_*(p), p) = 0$
for $p \in (1/2, 1)$, extended by $0$ outside $(1/2, 1)$. -/
noncomputable def criticalFraction (p : ℝ) : ℝ :=
  if h : 1 / 2 < p ∧ p < 1 then (existsUnique_criticalFraction h.1 h.2).choose else 0

lemma criticalFraction_def (p : ℝ) :
    criticalFraction p =
      if h : 1 / 2 < p ∧ p < 1 then (existsUnique_criticalFraction h.1 h.2).choose else 0 := rfl

lemma criticalFraction_of_not_mem_Ioo {p : ℝ} (hp : ¬ (1 / 2 < p ∧ p < 1)) :
    criticalFraction p = 0 := by
  rw [criticalFraction_def]; split_ifs; rfl

@[simp, grind =]
lemma criticalFraction_two_inv : criticalFraction 2⁻¹ = 0 := by
  rw [criticalFraction_of_not_mem_Ioo]; norm_num

@[grind =]
lemma criticalFraction_one_half : criticalFraction (1 / 2) = 0 := by
  simp

private lemma criticalFraction_spec {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    criticalFraction p ∈ Set.Ioo (0 : ℝ) 1 ∧ kellyUtility (criticalFraction p) p = 0 := by
  have hmem : 1 / 2 < p ∧ p < 1 := ⟨hp, hp1⟩
  simp only [criticalFraction_def, hmem]
  exact (existsUnique_criticalFraction hp hp1).choose_spec.1

/-- For $1/2 < p < 1$, `kellyUtility (criticalFraction p) p = 0`. -/
@[grind =]
theorem kellyUtility_criticalFraction {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    kellyUtility (criticalFraction p) p = 0 :=
  (criticalFraction_spec hp hp1).2

@[simp, grind =]
lemma kellyUtility_criticalFraction_of_two_inv_lt {p : ℝ} (hp : 2⁻¹ < p) (hp1 : p < 1) :
    kellyUtility (criticalFraction p) p = 0 :=
  kellyUtility_criticalFraction (by linarith) hp1

/-- Strict positivity of `criticalFraction p` for $1/2 < p < 1$. -/
theorem criticalFraction_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 < criticalFraction p :=
  (criticalFraction_spec hp hp1).1.1

/-- Upper bound `criticalFraction p < 1` for $1/2 < p < 1$. -/
theorem criticalFraction_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    criticalFraction p < 1 :=
  (criticalFraction_spec hp hp1).1.2

/-- For $1/2 < p < 1$, the critical zero-growth fraction strictly exceeds `kellyFraction p`. -/
theorem kellyFraction_lt_criticalFraction {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    kellyFraction p < criticalFraction p := by
  by_contra hle
  push Not at hle
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hc_pos : 0 < criticalFraction p := criticalFraction_pos hp hp1
  have hpos : kellyUtility 0 p < kellyUtility (criticalFraction p) p :=
    strictMonoOn_kellyUtility hp1 ⟨le_rfl, hk_pos.le⟩ ⟨hc_pos.le, hle⟩ hc_pos
  rw [kellyUtility_zero, kellyUtility_criticalFraction hp hp1] at hpos
  exact lt_irrefl 0 hpos

/-- For $1/2 < p < 1$, `criticalFraction p` lies strictly between `kellyFraction p` and $1$. -/
theorem criticalFraction_mem_Ioo {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    criticalFraction p ∈ Set.Ioo (kellyFraction p) 1 :=
  ⟨kellyFraction_lt_criticalFraction hp hp1, criticalFraction_lt_one hp hp1⟩

/-- Uniqueness characterization of `criticalFraction p` among interior fractions $F \in (0, 1)$. -/
theorem eq_criticalFraction_iff {p F : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ioo (0 : ℝ) 1) :
    kellyUtility F p = 0 ↔ F = criticalFraction p := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ kellyUtility_criticalFraction hp hp1⟩
  exact (existsUnique_criticalFraction hp hp1).unique ⟨hF, hzero⟩ (criticalFraction_spec hp hp1)

/-- Log-ratio equation $\frac{\log(1 + F_*(p))}{\log(1 - F_*(p))} = -\frac{1 - p}{p}$ for
$1/2 < p < 1$. -/
theorem log_one_add_criticalFraction_div_log_one_sub {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    Real.log (1 + criticalFraction p) / Real.log (1 - criticalFraction p) = -(1 - p) / p := by
  have hc_pos : 0 < criticalFraction p := criticalFraction_pos hp hp1
  have hc_lt1 : criticalFraction p < 1 := criticalFraction_lt_one hp hp1
  have hlog_neg : Real.log (1 - criticalFraction p) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  have hp_ne : p ≠ 0 := by linarith
  have hzero := kellyUtility_criticalFraction hp hp1
  rw [kellyUtility_def] at hzero
  rw [div_eq_div_iff hlog_neg.ne hp_ne]
  linarith

/-- Equivalent log-ratio equation $\frac{\log(1 + F_*(p))}{\log(1 - F_*(p))} = \frac{p - 1}{p}$
for $1/2 < p < 1$. -/
theorem log_one_add_criticalFraction_div_log_one_sub_eq {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    Real.log (1 + criticalFraction p) / Real.log (1 - criticalFraction p) = (p - 1) / p := by
  rw [log_one_add_criticalFraction_div_log_one_sub hp hp1]; ring

/-! ### Regime decomposition of $[0, 1)$ -/

/-- Partition of the non-ruin betting interval $[0, 1)$ into the Kelly-ascent subinterval
$[0, F_K(p)]$, the overbetting positive-growth subinterval $(F_K(p), F_*(p))$, the zero-growth
threshold $\{F_*(p)\}$, and the negative-growth subinterval $(F_*(p), 1)$. -/
theorem Ico_zero_one_eq_union_kellyFraction_criticalFraction {p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) :
    Set.Ico (0 : ℝ) 1 =
      Set.Icc 0 (kellyFraction p) ∪ Set.Ioo (kellyFraction p) (criticalFraction p) ∪
        {criticalFraction p} ∪ Set.Ioo (criticalFraction p) 1 := by
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hkc : kellyFraction p < criticalFraction p := kellyFraction_lt_criticalFraction hp hp1
  have hc1 : criticalFraction p < 1 := criticalFraction_lt_one hp hp1
  ext F
  simp only [Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hF0, hF1⟩
    rcases le_or_gt F (kellyFraction p) with hFk | hFk
    · exact Or.inl (Or.inl (Or.inl ⟨hF0, hFk⟩))
    · rcases lt_trichotomy F (criticalFraction p) with hFc | rfl | hFc
      · exact Or.inl (Or.inl (Or.inr ⟨hFk, hFc⟩))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hFc, hF1⟩
  · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | rfl) | ⟨h0, h1⟩)
    · exact ⟨h0, h1.trans_lt (hkc.trans hc1)⟩
    · exact ⟨(hk_pos.trans h0).le, h1.trans hc1⟩
    · exact ⟨(hk_pos.trans hkc).le, hc1⟩
    · exact ⟨(hk_pos.trans (hkc.trans h0)).le, h1⟩

/-- On $[0, 1)$ with $1/2 < p < 1$, `kellyUtility F p` vanishes if and only if $F = 0$ or
$F = F_*(p)$. -/
theorem kellyUtility_eq_zero_iff {p F : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ico 0 1) :
    kellyUtility F p = 0 ↔ F = 0 ∨ F = criticalFraction p := by
  rcases eq_or_lt_of_le hF.1 with rfl | hF_pos
  · simp
  · rw [eq_criticalFraction_iff hp hp1 ⟨hF_pos, hF.2⟩]
    simp [hF_pos.ne']

/-- On $[0, 1)$ with $1/2 < p < 1$, `0 < kellyUtility F p` if and only if $F \in (0, F_*(p))$. -/
theorem kellyUtility_pos_iff {p F : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ico 0 1) :
    0 < kellyUtility F p ↔ F ∈ Set.Ioo 0 (criticalFraction p) := by
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hkc : kellyFraction p < criticalFraction p := kellyFraction_lt_criticalFraction hp hp1
  have hc1 : criticalFraction p < 1 := criticalFraction_lt_one hp hp1
  rcases eq_or_lt_of_le hF.1 with rfl | hF_pos
  · simp
  · rcases le_or_gt F (kellyFraction p) with hFk | hFk
    · have hpos : kellyUtility 0 p < kellyUtility F p :=
        strictMonoOn_kellyUtility hp1 ⟨le_rfl, hk_pos.le⟩ ⟨hF_pos.le, hFk⟩ hF_pos
      rw [kellyUtility_zero] at hpos
      exact ⟨fun _ ↦ ⟨hF_pos, hFk.trans_lt hkc⟩, fun _ ↦ hpos⟩
    · have hanti := strictAntiOn_kellyUtility (p := p) (by linarith)
      have hF_mem : F ∈ Set.Ico (kellyFraction p) 1 := ⟨hFk.le, hF.2⟩
      have hc_mem : criticalFraction p ∈ Set.Ico (kellyFraction p) 1 := ⟨hkc.le, hc1⟩
      nth_rw 1 [← kellyUtility_criticalFraction hp hp1]
      rw [hanti.lt_iff_gt hc_mem hF_mem]
      exact ⟨fun hlt ↦ ⟨hF_pos, hlt⟩, fun h ↦ h.2⟩

/-- On $[0, 1)$ with $1/2 < p < 1$, `0 ≤ kellyUtility F p` if and only if $F \in [0, F_*(p)]$. -/
theorem kellyUtility_nonneg_iff {p F : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ico 0 1) :
    0 ≤ kellyUtility F p ↔ F ∈ Set.Icc 0 (criticalFraction p) := by
  rw [le_iff_lt_or_eq, eq_comm, kellyUtility_pos_iff hp hp1 hF,
    kellyUtility_eq_zero_iff hp hp1 hF]
  have hc_pos : 0 < criticalFraction p := criticalFraction_pos hp hp1
  simp only [Set.mem_Ioo, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | rfl | rfl)
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨le_rfl, hc_pos.le⟩
    · exact ⟨hc_pos.le, le_rfl⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h1', h2'⟩

/-- On $[0, 1)$ with $1/2 < p < 1$, `kellyUtility F p < 0` if and only if $F \in (F_*(p), 1)$. -/
theorem kellyUtility_neg_iff {p F : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hF : F ∈ Set.Ico 0 1) :
    kellyUtility F p < 0 ↔ F ∈ Set.Ioo (criticalFraction p) 1 := by
  rw [← not_le, kellyUtility_nonneg_iff hp hp1 hF]
  simp only [Set.mem_Icc, Set.mem_Ioo, not_and, not_le]
  exact ⟨fun h ↦ ⟨h hF.1, hF.2⟩, fun ⟨h1, _⟩ _ ↦ h1⟩

end EntropyAndCriticalFraction

/-! ### Monotonicity in the win probability -/

section ProbabilityMonotonicity

/-- Exact difference identity
$U(F, p) - U(F, q) = (p - q) (\log(1 + F) - \log(1 - F))$ for any betting fraction $F$ and
parameters $p, q$. -/
theorem kellyUtility_sub_kellyUtility (F p q : ℝ) :
    kellyUtility F p - kellyUtility F q =
      (p - q) * (Real.log (1 + F) - Real.log (1 - F)) := by
  rw [kellyUtility_def, kellyUtility_def]; ring

/-- Strict monotonicity of `kellyUtility F ·` for every strictly positive fraction
$F \in (0, 1)$. -/
theorem kellyUtility_lt_kellyUtility_of_lt {F p q : ℝ} (hF : F ∈ Set.Ioo (0 : ℝ) 1)
    (hpq : q < p) :
    kellyUtility F q < kellyUtility F p := by
  rw [← sub_pos, kellyUtility_sub_kellyUtility]
  have hlog : Real.log (1 - F) < Real.log (1 + F) :=
    Real.log_lt_log (by linarith [hF.2]) (by linarith [hF.1])
  exact mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hlog)

/-- Monotonicity of `kellyUtility F ·` on $[0, 1)$ whenever $q \le p$. -/
theorem kellyUtility_le_kellyUtility_of_le {F p q : ℝ} (hF : F ∈ Set.Ico (0 : ℝ) 1)
    (hpq : q ≤ p) :
    kellyUtility F q ≤ kellyUtility F p := by
  rw [← sub_nonneg, kellyUtility_sub_kellyUtility]
  have hlog : Real.log (1 - F) ≤ Real.log (1 + F) :=
    Real.log_le_log (by linarith [hF.2]) (by linarith [hF.1])
  exact mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hlog)

/-- For $q < p$, the utility advantage $F \mapsto U(F, p) - U(F, q)$ is strictly increasing on
$[0, 1)$. -/
theorem strictMonoOn_kellyUtility_sub {p q : ℝ} (hpq : q < p) :
    StrictMonoOn (fun F ↦ kellyUtility F p - kellyUtility F q) (Set.Ico 0 1) := by
  intro a ha b hb hab
  dsimp only
  rw [kellyUtility_sub_kellyUtility, kellyUtility_sub_kellyUtility]
  refine mul_lt_mul_of_pos_left ?_ (sub_pos.mpr hpq)
  have h1 : Real.log (1 + a) < Real.log (1 + b) :=
    Real.log_lt_log (by linarith [ha.1]) (by linarith)
  have h2 : Real.log (1 - b) < Real.log (1 - a) :=
    Real.log_lt_log (by linarith [hb.2]) (by linarith)
  linarith

/-- At $F = 0$, both `kellyUtility 0 q` and `kellyUtility 0 p` vanish, so strict inequality fails
at the left endpoint of $[0, 1)$. -/
theorem errata_lem_3_11_at_zero (p q : ℝ) : ¬ kellyUtility 0 q < kellyUtility 0 p := by
  simp

end ProbabilityMonotonicity

/-! ### Small-edge asymptotics of `criticalFraction` and cubic-term repair -/

section SmallEdgeAsymptotics

private noncomputable def edgeTestUtility (F : ℝ → ℝ) (k : ℝ) : ℝ :=
  (1 + k) * Real.log (1 + F k) + (1 - k) * Real.log (1 - F k)

private noncomputable def edgeTestUtilityDeriv (F dF : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.log (1 + F k) - Real.log (1 - F k) + 2 * dF k * (k - F k) / (1 - F k ^ 2)

private def edgeTestUtilityNum (F dF ddF : ℝ → ℝ) (k : ℝ) : ℝ :=
  2 * dF k * (1 - F k ^ 2) +
    (2 * ddF k * (k - F k) + 2 * dF k * (1 - dF k)) * (1 - F k ^ 2) +
    4 * F k * dF k ^ 2 * (k - F k)

private lemma edgeTestUtility_eq_two_mul_kellyUtility (F : ℝ → ℝ) (p : ℝ) :
    edgeTestUtility F (kellyFraction p) = 2 * kellyUtility (F (kellyFraction p)) p := by
  dsimp only [edgeTestUtility]
  rw [kellyUtility_def, kellyFraction_eq_two_mul_sub_one]
  ring

private lemma hasDerivAt_edgeTestUtility {F dF : ℝ → ℝ} {k : ℝ}
    (hF : HasDerivAt F (dF k) k) (hab : |F k| < 1) :
    HasDerivAt (edgeTestUtility F) (edgeTestUtilityDeriv F dF k) k := by
  obtain ⟨hgt, hlt⟩ := abs_lt.mp hab
  have h1 : 1 + F k ≠ 0 := by linarith
  have h2 : 1 - F k ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + F x))
      (1 * Real.log (1 + F k) + (1 + k) * (dF k / (1 + F k))) k :=
    ((hasDerivAt_id k).const_add 1).mul ((hF.const_add 1).log h1)
  have hd2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - F x))
      ((0 - 1) * Real.log (1 - F k) + (1 - k) * ((0 - dF k) / (1 - F k))) k :=
    ((hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_id k)).mul
      (((hasDerivAt_const k (1 : ℝ)).sub hF).log h2)
  refine (hd1.add hd2).congr_deriv ?_
  dsimp only [edgeTestUtilityDeriv]
  rw [show 1 - F k ^ 2 = (1 + F k) * (1 - F k) by ring]
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_edgeTestUtilityDeriv {F dF ddF : ℝ → ℝ} {k : ℝ}
    (hF : HasDerivAt F (dF k) k) (hdF : HasDerivAt dF (ddF k) k) (hab : |F k| < 1) :
    HasDerivAt (edgeTestUtilityDeriv F dF)
      (edgeTestUtilityNum F dF ddF k / (1 - F k ^ 2) ^ 2) k := by
  obtain ⟨hgt, hlt⟩ := abs_lt.mp hab
  have h1 : 1 + F k ≠ 0 := by linarith
  have h2 : 1 - F k ≠ 0 := by linarith
  have hD : 1 - F k ^ 2 ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun x ↦ Real.log (1 + F x) - Real.log (1 - F x))
      (dF k / (1 + F k) - (0 - dF k) / (1 - F k)) k :=
    ((hF.const_add 1).log h1).sub (((hasDerivAt_const k (1 : ℝ)).sub hF).log h2)
  have hN : HasDerivAt (fun x ↦ 2 * dF x * (x - F x))
      (2 * ddF k * (k - F k) + 2 * dF k * (1 - dF k)) k :=
    ((hdF.const_mul (2 : ℝ)).mul ((hasDerivAt_id' k).sub hF)).congr_deriv
      (by simp only [Pi.sub_apply])
  have hDen : HasDerivAt (fun x ↦ 1 - F x ^ 2) (0 - 2 * F k ^ (2 - 1) * dF k) k :=
    (hasDerivAt_const k (1 : ℝ)).sub (hF.pow 2)
  refine (hlog.add (hN.div hDen hD)).congr_deriv ?_
  dsimp only [edgeTestUtilityNum]
  rw [show 1 - F k ^ 2 = (1 + F k) * (1 - F k) by ring]
  field_simp [h1, h2]
  ring

private lemma edgeTestUtility_neg_of_num_neg {F dF ddF : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF : ∀ k, HasDerivAt F (dF k) k) (hdF : ∀ k, HasDerivAt dF (ddF k) k)
    (hab : ∀ k ∈ Set.Ico (0 : ℝ) (1 / 2), |F k| < 1)
    (hnum : ∀ k ∈ Set.Ioo (0 : ℝ) (1 / 2), edgeTestUtilityNum F dF ddF k < 0)
    {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    edgeTestUtility F k < 0 := by
  have hanti_d : StrictAntiOn (edgeTestUtilityDeriv F dF) (Set.Ico 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 (1 / 2))
      (fun x hx ↦ (hasDerivAt_edgeTestUtilityDeriv (hF x) (hdF x)
        (hab x hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2⟩
    obtain ⟨hgt, hlt⟩ := abs_lt.mp (hab x hx_Ico)
    rw [(hasDerivAt_edgeTestUtilityDeriv (hF x) (hdF x) (hab x hx_Ico)).deriv]
    exact div_neg_of_neg_of_pos (hnum x hx) (sq_pos_of_pos (by nlinarith))
  have hd0 : edgeTestUtilityDeriv F dF 0 = 0 := by simp [edgeTestUtilityDeriv, hF0]
  have hanti : StrictAntiOn (edgeTestUtility F) (Set.Ico 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 (1 / 2))
      (fun x hx ↦ (hasDerivAt_edgeTestUtility (hF x) (hab x hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2⟩
    rw [(hasDerivAt_edgeTestUtility (hF x) (hab x hx_Ico)).deriv, ← hd0]
    exact hanti_d ⟨le_rfl, by norm_num⟩ hx_Ico hx.1
  have h0 : edgeTestUtility F 0 = 0 := by simp [edgeTestUtility, hF0]
  exact h0 ▸ hanti ⟨le_rfl, by norm_num⟩ ⟨hk.1.le, hk.2⟩ hk.1

private lemma edgeTestUtility_pos_of_num_pos {F dF ddF : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF : ∀ k, HasDerivAt F (dF k) k) (hdF : ∀ k, HasDerivAt dF (ddF k) k)
    (hab : ∀ k ∈ Set.Ico (0 : ℝ) (1 / 2), |F k| < 1)
    (hnum : ∀ k ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < edgeTestUtilityNum F dF ddF k)
    {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < edgeTestUtility F k := by
  have hmono_d : StrictMonoOn (edgeTestUtilityDeriv F dF) (Set.Ico 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (1 / 2))
      (fun x hx ↦ (hasDerivAt_edgeTestUtilityDeriv (hF x) (hdF x)
        (hab x hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2⟩
    obtain ⟨hgt, hlt⟩ := abs_lt.mp (hab x hx_Ico)
    rw [(hasDerivAt_edgeTestUtilityDeriv (hF x) (hdF x) (hab x hx_Ico)).deriv]
    exact div_pos (hnum x hx) (sq_pos_of_pos (by nlinarith))
  have hd0 : edgeTestUtilityDeriv F dF 0 = 0 := by simp [edgeTestUtilityDeriv, hF0]
  have hmono : StrictMonoOn (edgeTestUtility F) (Set.Ico 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (1 / 2))
      (fun x hx ↦ (hasDerivAt_edgeTestUtility (hF x) (hab x hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2⟩
    rw [(hasDerivAt_edgeTestUtility (hF x) (hab x hx_Ico)).deriv, ← hd0]
    exact hmono_d ⟨le_rfl, by norm_num⟩ hx_Ico hx.1
  have h0 : edgeTestUtility F 0 = 0 := by simp [edgeTestUtility, hF0]
  exact h0 ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hk.1.le, hk.2⟩ hk.1

/-- Universal strict upper bound $F_*(p) < 2 F_K(p)$ for every $p \in (1/2, 1)$. -/
theorem criticalFraction_lt_two_mul_kellyFraction {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    criticalFraction p < 2 * kellyFraction p := by
  rcases le_or_gt 1 (2 * kellyFraction p) with hge1 | hlt1
  · exact (criticalFraction_lt_one hp hp1).trans_le hge1
  · have hk0 : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
    have hneg2 : edgeTestUtility (fun k ↦ 2 * k) (kellyFraction p) < 0 := by
      refine edgeTestUtility_neg_of_num_neg (dF := fun _ ↦ 2) (ddF := fun _ ↦ 0) (by norm_num)
        (fun k ↦ by simpa using (hasDerivAt_id k).const_mul (2 : ℝ))
        (fun k ↦ hasDerivAt_const k (2 : ℝ))
        (fun k hk ↦ abs_lt.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩)
        (fun k hk ↦ ?_) ⟨hk0, by linarith⟩
      have hnum_eq : edgeTestUtilityNum (fun x ↦ 2 * x) (fun _ ↦ 2) (fun _ ↦ 0) k =
          -32 * k ^ 2 := by dsimp only [edgeTestUtilityNum]; ring
      rw [hnum_eq]; nlinarith [sq_pos_of_pos hk.1]
    rw [edgeTestUtility_eq_two_mul_kellyUtility] at hneg2
    exact ((kellyUtility_neg_iff hp hp1 ⟨by linarith, hlt1⟩).mp (by linarith)).1

private lemma hasDerivAt_quinticTest (c k : ℝ) :
    HasDerivAt (fun x ↦ 2 * x - 4 / 3 * x ^ 3 + c * x ^ 5)
      (2 - 4 * k ^ 2 + 5 * c * k ^ 4) k := by
  convert (((hasDerivAt_id k).const_mul (2 : ℝ)).sub
    (((hasDerivAt_id k).pow 3).const_mul (4 / 3 : ℝ))).add
    (((hasDerivAt_id k).pow 5).const_mul c) using 1
  · ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]; ring

private lemma hasDerivAt_quinticTestDeriv (c k : ℝ) :
    HasDerivAt (fun x ↦ 2 - 4 * x ^ 2 + 5 * c * x ^ 4) (-8 * k + 20 * c * k ^ 3) k := by
  convert ((hasDerivAt_const k (2 : ℝ)).sub (((hasDerivAt_id k).pow 2).const_mul (4 : ℝ))).add
    (((hasDerivAt_id k).pow 4).const_mul (5 * c)) using 1
  · ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]; ring

private lemma quinticTest_mem_Ico {c k : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hk : k ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    2 * k - 4 / 3 * k ^ 3 + c * k ^ 5 ∈ Set.Ico (0 : ℝ) 1 := by
  have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith [hk.1, hk.2]
  have hlo : 0 ≤ 2 * k - 4 / 3 * k ^ 3 + c * k ^ 5 := by
    rw [show 2 * k - 4 / 3 * k ^ 3 + c * k ^ 5 = k * (2 - 4 / 3 * k ^ 2) + c * k ^ 5 by ring]
    exact add_nonneg (mul_nonneg hk.1 (by linarith)) (mul_nonneg hc0 (pow_nonneg hk.1 5))
  have hhi : 2 * k - 4 / 3 * k ^ 3 + c * k ^ 5 ≤ 2 * k := by
    have hle5 : c * k ^ 5 ≤ k ^ 5 := mul_le_of_le_one_left (pow_nonneg hk.1 5) hc1
    have hdiff : k ^ 5 - 4 / 3 * k ^ 3 ≤ 0 := by
      rw [show k ^ 5 - 4 / 3 * k ^ 3 = k ^ 3 * (k ^ 2 - 4 / 3) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hk.1 3) (by linarith)
    linarith
  exact ⟨hlo, by linarith [hk.2]⟩

private lemma abs_quinticTest_lt_one {c k : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hk : k ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    |2 * k - 4 / 3 * k ^ 3 + c * k ^ 5| < 1 := by
  obtain ⟨h0, h1⟩ := quinticTest_mem_Ico hc0 hc1 hk
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Explicit cubic lower bound $2 F_K(p) - \frac{4}{3} F_K(p)^3 < F_*(p)$ for every
$p \in (1/2, 3/4)$. -/
theorem two_mul_kellyFraction_sub_cubic_lt_criticalFraction {p : ℝ}
    (hp : 1 / 2 < p) (hp34 : p < 3 / 4) :
    2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3 < criticalFraction p := by
  have hp1 : p < 1 := by linarith
  have hk0 : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hk_half : kellyFraction p < 1 / 2 := by rw [kellyFraction_eq_two_mul_sub_one]; linarith
  have hpos2 : 0 < edgeTestUtility (fun k ↦ 2 * k - 4 / 3 * k ^ 3 + 0 * k ^ 5)
      (kellyFraction p) := by
    refine edgeTestUtility_pos_of_num_pos (by norm_num) (hasDerivAt_quinticTest 0)
      (hasDerivAt_quinticTestDeriv 0) (fun _ ↦ abs_quinticTest_lt_one le_rfl zero_le_one)
      (fun k hk ↦ ?_) ⟨hk0, hk_half⟩
    rw [show edgeTestUtilityNum (fun x ↦ 2 * x - 4 / 3 * x ^ 3 + 0 * x ^ 5)
        (fun x ↦ 2 - 4 * x ^ 2 + 5 * 0 * x ^ 4) (fun x ↦ -8 * x + 20 * 0 * x ^ 3) k =
        k ^ 4 * ((32 / 3 - 256 / 9 * k ^ 2) + k ^ 4 * (256 / 9 - 512 / 27 * k ^ 2)) by
      dsimp only [edgeTestUtilityNum]; ring]
    have hk2 : k ^ 2 < 1 / 4 := by nlinarith [hk.1, hk.2]
    have hk4_pos : 0 < k ^ 4 := pow_pos hk.1 4
    exact mul_pos hk4_pos (add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg hk4_pos.le (by linarith)))
  rw [edgeTestUtility_eq_two_mul_kellyUtility] at hpos2
  simp only [zero_mul, add_zero] at hpos2
  have hF0_Ico : 2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3 ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_mul, add_zero] using
      quinticTest_mem_Ico (c := 0) le_rfl zero_le_one ⟨hk0.le, hk_half⟩
  exact ((kellyUtility_pos_iff hp hp1 hF0_Ico).mp (by linarith)).2

/-- Explicit quintic upper bound
$F_*(p) < 2 F_K(p) - \frac{4}{3} F_K(p)^3 + F_K(p)^5$ for every $p \in (1/2, 3/4)$. -/
theorem criticalFraction_lt_two_mul_kellyFraction_sub_cubic_add_quintic {p : ℝ}
    (hp : 1 / 2 < p) (hp34 : p < 3 / 4) :
    criticalFraction p <
      2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3 + (kellyFraction p) ^ 5 := by
  have hp1 : p < 1 := by linarith
  have hk0 : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hk_half : kellyFraction p < 1 / 2 := by rw [kellyFraction_eq_two_mul_sub_one]; linarith
  have hneg2 : edgeTestUtility (fun k ↦ 2 * k - 4 / 3 * k ^ 3 + 1 * k ^ 5)
      (kellyFraction p) < 0 := by
    refine edgeTestUtility_neg_of_num_neg (by norm_num) (hasDerivAt_quinticTest 1)
      (hasDerivAt_quinticTestDeriv 1) (fun _ ↦ abs_quinticTest_lt_one zero_le_one le_rfl)
      (fun k hk ↦ ?_) ⟨hk0, hk_half⟩
    rw [show edgeTestUtilityNum (fun x ↦ 2 * x - 4 / 3 * x ^ 3 + 1 * x ^ 5)
        (fun x ↦ 2 - 4 * x ^ 2 + 5 * 1 * x ^ 4) (fun x ↦ -8 * x + 20 * 1 * x ^ 3) k =
        k ^ 4 * ((-148 / 3 + 1376 / 9 * k ^ 2) +
          k ^ 4 * (-2090 / 9 + 4912 / 27 * k ^ 2) - 1744 / 27 * k ^ 8 +
          k ^ 10 * (-152 / 9 + 112 / 3 * k ^ 2) - 10 * k ^ 14) by
      dsimp only [edgeTestUtilityNum]; ring]
    have hk2 : k ^ 2 < 1 / 4 := by nlinarith [hk.1, hk.2]
    have hk4 : 0 < k ^ 4 := pow_pos hk.1 4
    have ht2 : k ^ 4 * (-2090 / 9 + 4912 / 27 * k ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk4.le (by linarith)
    have ht3 : k ^ 10 * (-152 / 9 + 112 / 3 * k ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hk.1.le 10) (by linarith)
    exact mul_neg_of_pos_of_neg hk4
      (by linarith [pow_nonneg hk.1.le 8, pow_nonneg hk.1.le 14])
  rw [edgeTestUtility_eq_two_mul_kellyUtility] at hneg2
  simp only [one_mul] at hneg2
  have hF1_Ico :
      2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3 + (kellyFraction p) ^ 5 ∈
        Set.Ico (0 : ℝ) 1 := by
    simpa only [one_mul] using quinticTest_mem_Ico (c := 1) zero_le_one le_rfl ⟨hk0.le, hk_half⟩
  exact ((kellyUtility_neg_iff hp hp1 hF1_Ico).mp (by linarith)).1

/-- Sign discrepancy of the positive cubic correction $\frac{F_K(p)^3}{3/8 - F_K(p)^2}$: for every
$p \in (1/2, 1)$ with $F_K(p)^2 < 3/8$, $F_*(p) < 2 F_K(p)$ while
$2 F_K(p) + \frac{F_K(p)^3}{3/8 - F_K(p)^2} > 2 F_K(p)$. -/
theorem errata_lem_3_12_cubic_sign {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hk : (kellyFraction p) ^ 2 < 3 / 8) :
    criticalFraction p < 2 * kellyFraction p ∧
      2 * kellyFraction p <
        2 * kellyFraction p + (kellyFraction p) ^ 3 / (3 / 8 - (kellyFraction p) ^ 2) := by
  refine ⟨criticalFraction_lt_two_mul_kellyFraction hp hp1, ?_⟩
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  linarith [div_pos (pow_pos hk_pos 3) (sub_pos.mpr hk)]

/-- Concrete instance of `errata_lem_3_12_cubic_sign` at $p = 13/25$ ($F_K = 1/25 = 0.04$). -/
theorem errata_lem_3_12_at_thirteen_twentyfifths :
    criticalFraction (13 / 25) < 2 * kellyFraction (13 / 25) ∧
      2 * kellyFraction (13 / 25) <
        2 * kellyFraction (13 / 25) +
          (kellyFraction (13 / 25)) ^ 3 / (3 / 8 - (kellyFraction (13 / 25)) ^ 2) :=
  errata_lem_3_12_cubic_sign (by norm_num) (by norm_num)
    (by rw [kellyFraction_eq_two_mul_sub_one]; norm_num)

private lemma tendsto_kellyFraction_nhdsGT_half :
    Tendsto kellyFraction (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
  have hcont : Continuous kellyFraction := by
    rw [funext kellyFraction_eq_two_mul_sub_one]
    exact (continuous_const.mul continuous_id).sub continuous_const
  simpa only [kellyFraction_one_half] using
    (hcont.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- First-order small-edge limit $\lim_{p \to (1/2)^+} \frac{F_*(p)}{F_K(p)} = 2$. -/
theorem tendsto_criticalFraction_div_kellyFraction :
    Tendsto (fun p ↦ criticalFraction p / kellyFraction p) (𝓝[>] (1 / 2 : ℝ)) (𝓝 2) := by
  have hlow_tendsto :
      Tendsto (fun p ↦ 2 - 4 / 3 * (kellyFraction p) ^ 2) (𝓝[>] (1 / 2 : ℝ)) (𝓝 2) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_kellyFraction_nhdsGT_half.pow 2).const_mul (4 / 3 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
    have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp.1
    rw [le_div_iff₀ hk_pos]
    linarith [two_mul_kellyFraction_sub_cubic_lt_criticalFraction hp.1 hp.2,
      show (2 - 4 / 3 * (kellyFraction p) ^ 2) * kellyFraction p =
        2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3 by ring]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with p hp
    have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp.1
    exact ((div_lt_iff₀ hk_pos).mpr (criticalFraction_lt_two_mul_kellyFraction hp.1 hp.2)).le

/-- Cubic error bound $F_*(p) - 2 F_K(p) = O(F_K(p)^3)$ as $p \to (1/2)^+$. -/
theorem isBigO_criticalFraction_sub_two_kellyFraction :
    Asymptotics.IsBigO (𝓝[>] (1 / 2 : ℝ))
      (fun p ↦ criticalFraction p - 2 * kellyFraction p)
      (fun p ↦ (kellyFraction p) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (4 / 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp.1
  have hlo := two_mul_kellyFraction_sub_cubic_lt_criticalFraction hp.1 hp.2
  have hhi := criticalFraction_lt_two_mul_kellyFraction hp.1 (by linarith [hp.2])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hk_pos 3), abs_le]
  exact ⟨by linarith, by linarith [pow_pos hk_pos 3]⟩

/-- Sharp fifth-order error bound
$F_*(p) - \left(2 F_K(p) - \frac{4}{3} F_K(p)^3\right) = O(F_K(p)^5)$ as $p \to (1/2)^+$. -/
theorem isBigO_criticalFraction_cubic :
    Asymptotics.IsBigO (𝓝[>] (1 / 2 : ℝ))
      (fun p ↦ criticalFraction p - (2 * kellyFraction p - 4 / 3 * (kellyFraction p) ^ 3))
      (fun p ↦ (kellyFraction p) ^ 5) := by
  refine Asymptotics.IsBigO.of_bound' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp.1
  have hlo := two_mul_kellyFraction_sub_cubic_lt_criticalFraction hp.1 hp.2
  have hhi := criticalFraction_lt_two_mul_kellyFraction_sub_cubic_add_quintic hp.1 hp.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hk_pos 5), abs_le]
  exact ⟨by linarith [pow_pos hk_pos 5], by linarith⟩

/-- Exact cubic asymptotic coefficient
$\lim_{p \to (1/2)^+} \frac{F_*(p) - 2 F_K(p)}{F_K(p)^3} = -\frac{4}{3}$. -/
theorem tendsto_criticalFraction_cubic_coeff :
    Tendsto (fun p ↦ (criticalFraction p - 2 * kellyFraction p) / (kellyFraction p) ^ 3)
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-4 / 3)) := by
  have hhi_tendsto :
      Tendsto (fun p ↦ -4 / 3 + (kellyFraction p) ^ 2) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-4 / 3)) := by
    simpa using tendsto_const_nhds.add (tendsto_kellyFraction_nhdsGT_half.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tendsto ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
    have hk3_pos : 0 < (kellyFraction p) ^ 3 := pow_pos (kellyFraction_pos_iff.mpr hp.1) 3
    rw [le_div_iff₀ hk3_pos]
    linarith [two_mul_kellyFraction_sub_cubic_lt_criticalFraction hp.1 hp.2]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
    have hk3_pos : 0 < (kellyFraction p) ^ 3 := pow_pos (kellyFraction_pos_iff.mpr hp.1) 3
    rw [div_le_iff₀ hk3_pos]
    linarith [criticalFraction_lt_two_mul_kellyFraction_sub_cubic_add_quintic hp.1 hp.2,
      show (-4 / 3 + (kellyFraction p) ^ 2) * (kellyFraction p) ^ 3 =
        -4 / 3 * (kellyFraction p) ^ 3 + (kellyFraction p) ^ 5 by ring]

/-- Scaled cubic-order residual of $2 F_K(p) + \frac{F_K(p)^3}{3/8 - F_K(p)^2}$ converges to
$-4 \neq 0$ as $p \to (1/2)^+$. -/
theorem errata_lem_3_12_tendsto_paper_cubic_error :
    Tendsto
      (fun p ↦
        (criticalFraction p -
            (2 * kellyFraction p +
              (kellyFraction p) ^ 3 / (3 / 8 - (kellyFraction p) ^ 2))) /
          (kellyFraction p) ^ 3)
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-4)) := by
  have hden : Tendsto (fun p ↦ (3 / 8 : ℝ) - (kellyFraction p) ^ 2)
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 (3 / 8)) := by
    simpa using tendsto_const_nhds.sub (tendsto_kellyFraction_nhdsGT_half.pow 2)
  have hdiff :
      Tendsto
        (fun p ↦ (criticalFraction p - 2 * kellyFraction p) / (kellyFraction p) ^ 3 -
          ((3 / 8 : ℝ) - (kellyFraction p) ^ 2)⁻¹)
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 (-4 / 3 - (3 / 8 : ℝ)⁻¹)) :=
    tendsto_criticalFraction_cubic_coeff.sub (hden.inv₀ (by norm_num))
  rw [show (-4 / 3 : ℝ) - (3 / 8 : ℝ)⁻¹ = -4 by norm_num] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with p hp
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp.1
  have hk_half : kellyFraction p < 1 / 2 := by
    rw [kellyFraction_eq_two_mul_sub_one]; linarith [hp.2]
  have hk3_ne : (kellyFraction p) ^ 3 ≠ 0 := (pow_pos hk_pos 3).ne'
  have hden_ne : (3 / 8 : ℝ) - (kellyFraction p) ^ 2 ≠ 0 := by nlinarith
  field_simp [hk3_ne, hden_ne]
  ring

end SmallEdgeAsymptotics

end Papers.arxiv_2502_16859
