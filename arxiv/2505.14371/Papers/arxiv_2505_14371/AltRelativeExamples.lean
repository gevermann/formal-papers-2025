module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.AltBoundedExecution
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Cocoercive Examples, Joint Relative-Noise Witness, and Appendix G Errata

Operator witnesses and Appendix G errata counterexamples for the alternative learning-rate schedule
and relative-noise analysis in `arXiv:2505.14371v1`, proved under standard Lean axioms:

1. **Bilinear game operator** (`asb_model.tex`): `bilinearGameOperator` on $\mathbb{R}^2$
   (monotone, $1$-Lipschitz, vanishing at $0$, non-cocoercive for all $\beta \in \mathbb{R}$).
2. **Bounded smooth non-cocoercive operator & RCD witness**: `boundedNonCocoerciveOp` (bounded by
   $3$, monotone, $12$-Lipschitz, vanishing at $0$, non-cocoercive) and joint two-coordinate RCD
   witness (`boundedNonCocoerciveOp_rcd_joint_witness`).
3. **Appendix G errata** (`asb_model.tex`, `appendix.tex`):
   `errata_rel_alt_q_vs_qHat_counterexample` ($2q$ vs. $2\hat{q}$),
   `errata_rel_alt_sum_V_vs_lambda_counterexample` ($\sum \|V\|^2$ vs. $\lambda_T$), and
   `errata_rel_noise_alt_zero_numerator_counterexample` (vanishing zero-noise numerator).
-/

public section
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology MeasureTheory ENNReal
  Papers.arxiv_2505_14371
open MeasureTheory Filter
open Finset (Icc)

namespace Papers.arxiv_2505_14371

/-! ### 1. Bilinear Game Operator -/

section BilinearGame

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma planarSkew_add (x y : Plane) :
    GameTheory.planarSkew (x + y) = GameTheory.planarSkew x + GameTheory.planarSkew y := by
  ext i; fin_cases i <;> [exact (by change -(x 1 + y 1) = -x 1 + -y 1; ring); rfl]
private lemma planarSkew_smul (c : ℝ) (x : Plane) :
    GameTheory.planarSkew (c • x) = c • GameTheory.planarSkew x := by
  ext i; fin_cases i <;> [exact (by change -(c * x 1) = c * -x 1; ring); rfl]
private lemma planarSkew_sub (x y : Plane) :
    GameTheory.planarSkew (x - y) = GameTheory.planarSkew x - GameTheory.planarSkew y := by
  rw [sub_eq_add_neg, planarSkew_add, ← neg_one_smul ℝ y, planarSkew_smul, neg_one_smul,
    ← sub_eq_add_neg]
private lemma planarSkew_zero : GameTheory.planarSkew 0 = 0 := by simpa using planarSkew_smul 0 0
private lemma inner_planarSkew_self (x : Plane) : ⟪GameTheory.planarSkew x, x⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring
private lemma inner_sq_add_inner_planarSkew_sq (z d : Plane) :
    ⟪z, d⟫ ^ 2 + ⟪GameTheory.planarSkew z, d⟫ ^ 2 = ‖z‖ ^ 2 * ‖d‖ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs,
    GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring

/-- The unconstrained planar bilinear game operator $A(x_0, x_1) = (x_1, -x_0)$ on
$\mathbb{R}^2$, opposite to `GameTheory.planarSkew` (`asb_model.tex`). -/
def bilinearGameOperator (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -GameTheory.planarSkew x

/-- Definitional unfolding of `bilinearGameOperator`. -/
lemma bilinearGameOperator_def :
    bilinearGameOperator = fun x : EuclideanSpace ℝ (Fin 2) ↦ -GameTheory.planarSkew x := by
  unfold bilinearGameOperator; rfl

/-- Coordinate formulas for `bilinearGameOperator`: $(A(x))_0 = x_1$ and $(A(x))_1 = -x_0$. -/
lemma bilinearGameOperator_ofLp (x : EuclideanSpace ℝ (Fin 2)) :
    (bilinearGameOperator x).ofLp 0 = x.ofLp 1 ∧ (bilinearGameOperator x).ofLp 1 = -x.ofLp 0 :=
  ⟨by change -(GameTheory.planarSkew x 0) = x 1; rw [GameTheory.planarSkew_apply_zero, neg_neg],
   by change -(GameTheory.planarSkew x 1) = -x 0; rw [GameTheory.planarSkew_apply_one]⟩

private lemma bilinearGameOperator_sub (x y : Plane) :
    bilinearGameOperator x - bilinearGameOperator y = -GameTheory.planarSkew (x - y) := by
  simp only [bilinearGameOperator, planarSkew_sub]; abel

/-- `bilinearGameOperator` is monotone on $\mathbb{R}^2$. -/
theorem bilinearGameOperator_isMonotoneOperator : IsMonotoneOperator bilinearGameOperator :=
  fun x y ↦ by rw [bilinearGameOperator_sub, inner_neg_left, inner_planarSkew_self, neg_zero]

/-- `bilinearGameOperator` is $1$-Lipschitz on $\mathbb{R}^2$. -/
theorem bilinearGameOperator_isLipschitzOperator : IsLipschitzOperator 1 bilinearGameOperator :=
  ⟨zero_lt_one, fun _ _ ↦ by
    rw [bilinearGameOperator_sub, norm_neg, GameTheory.norm_planarSkew, one_mul]⟩

/-- The origin $0 \in \mathbb{R}^2$ is a VI solution for `bilinearGameOperator`. -/
theorem bilinearGameOperator_isVISolution_zero : IsVISolution bilinearGameOperator 0 := by
  rw [isVISolution_iff_eq_zero, bilinearGameOperator, planarSkew_zero, neg_zero]

/-- `bilinearGameOperator` is not $\beta$-cocoercive for any $\beta \in \mathbb{R}$. -/
theorem bilinearGameOperator_not_isCocoerciveOperator :
    ∀ β : ℝ, ¬ IsCocoerciveOperator β bilinearGameOperator := fun β hβ ↦ by
  let e₀ : Plane := EuclideanSpace.single 0 (1 : ℝ)
  have hspec := hβ.2 e₀ 0
  rw [(isVISolution_iff_eq_zero _ _).mp bilinearGameOperator_isVISolution_zero, sub_zero,
    sub_zero, bilinearGameOperator, norm_neg, GameTheory.norm_planarSkew, inner_neg_left,
    inner_planarSkew_self, neg_zero, show ‖e₀‖ = 1 by simp [e₀], one_pow, mul_one] at hspec
  linarith [hβ.pos]

end BilinearGame

/-! ### 2. Bounded Smooth Monotone Lipschitz Non-Cocoercive 2D Operator and Joint RCD Witness -/

section BoundedNonCocoercive

private def radialCoeff (u : ℝ) : ℝ := 2 * u / ((1 + u) * Real.sqrt (1 + u))
private def skewCoeff (u : ℝ) : ℝ := 1 / (1 + u) ^ 2

/-- Smooth, globally bounded, monotone, $12$-Lipschitz, non-cocoercive operator on $\mathbb{R}^2$:
$A(x) = \frac{2 \|x\|^2}{(1 + \|x\|^2)\sqrt{1 + \|x\|^2}} x +
\frac{1}{(1 + \|x\|^2)^2} J(x)$. -/
def boundedNonCocoerciveOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * ‖x‖ ^ 2 / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2))) • x +
    (1 / (1 + ‖x‖ ^ 2) ^ 2) • GameTheory.planarSkew x

/-- Definitional unfolding of `boundedNonCocoerciveOp`. -/
lemma boundedNonCocoerciveOp_def :
    boundedNonCocoerciveOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 * ‖x‖ ^ 2 / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2))) • x +
        (1 / (1 + ‖x‖ ^ 2) ^ 2) • GameTheory.planarSkew x := by
  unfold boundedNonCocoerciveOp; rfl

/-- Global norm bound $\|A(x)\| \le 3$ for `boundedNonCocoerciveOp`. -/
theorem boundedNonCocoerciveOp_norm_le : ∀ x : EuclideanSpace ℝ (Fin 2),
    ‖boundedNonCocoerciveOp x‖ ≤ 3 := by
  intro x
  set r : ℝ := 1 + ‖x‖ ^ 2; set q : ℝ := Real.sqrt r
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hr_pos
  have hnx_le_q : ‖x‖ ≤ q := by
    rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt (by dsimp [r]; linarith)
  have ht1 : ‖(2 * ‖x‖ ^ 2 / (r * q)) • x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hr_pos hq_pos)]
    nlinarith [mul_le_mul (by dsimp [r]; linarith : ‖x‖ ^ 2 ≤ r) hnx_le_q (norm_nonneg x) hr_pos.le]
  have ht2 : ‖(1 / r ^ 2) • GameTheory.planarSkew x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), GameTheory.norm_planarSkew,
      one_div_mul_eq_div, div_le_one (sq_pos_of_pos hr_pos)]
    nlinarith [sq_nonneg (‖x‖ - 1), show 1 ≤ r by dsimp [r]; linarith [sq_nonneg ‖x‖]]
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasDerivAt_radialCoeff {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt radialCoeff ((2 - u) / ((1 + u) ^ 2 * Real.sqrt (1 + u))) u := by
  have hr_pos : 0 < 1 + u := by linarith
  have hq_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr hr_pos
  have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := (hasDerivAt_id u).const_add 1
  refine (((by simpa using (hasDerivAt_id u).const_mul (2 : ℝ) :
      HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u)).div
    (h1.mul (h1.sqrt hr_pos.ne')) (mul_pos hr_pos hq_pos).ne').congr_deriv ?_
  dsimp only [Pi.mul_apply]; field_simp [hr_pos.ne', hq_pos.ne']; nlinarith [Real.sq_sqrt hr_pos.le]
private lemma hasDerivAt_skewCoeff {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt skewCoeff (-2 / (1 + u) ^ 3) u := by
  have hr_pos : 0 < 1 + u := by linarith
  refine ((hasDerivAt_const u (1 : ℝ)).div (((hasDerivAt_id u).const_add 1).pow 2)
    (sq_pos_of_pos hr_pos).ne').congr_deriv ?_
  norm_num; field_simp [hr_pos.ne']
private lemma hasDerivAt_norm_sq_line (y d : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖y + s • d‖ ^ 2) (2 * ⟪y + t • d, d⟫) t := by
  rw [show (fun s : ℝ ↦ ‖y + s • d‖ ^ 2) =
      fun s : ℝ ↦ (‖y‖ ^ 2 + 2 * ⟪y, d⟫ * s) + ‖d‖ ^ 2 * s ^ 2 from funext fun s ↦ by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  refine (((by simpa using ((hasDerivAt_id t).const_mul (2 * ⟪y, d⟫)).const_add (‖y‖ ^ 2) :
      HasDerivAt (fun s : ℝ ↦ ‖y‖ ^ 2 + 2 * ⟪y, d⟫ * s) (2 * ⟪y, d⟫) t)).add
    (by simpa using ((hasDerivAt_id t).pow 2).const_mul (‖d‖ ^ 2) :
      HasDerivAt (fun s : ℝ ↦ ‖d‖ ^ 2 * s ^ 2) (‖d‖ ^ 2 * (2 * t)) t)).congr_deriv ?_
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp only [conj_trivial]; ring
private lemma hasDerivAt_boundedNonCocoerciveOp_line (y d : Plane) (t : ℝ) :
    let z := y + t • d; let u := ‖z‖ ^ 2; let r := 1 + u; let q := Real.sqrt r; let s := ⟪z, d⟫
    HasDerivAt (fun τ : ℝ ↦ boundedNonCocoerciveOp (y + τ • d))
      ((((2 - u) / (r ^ 2 * q)) * (2 * s)) • z + radialCoeff u • d +
        (((-2 / r ^ 3) * (2 * s)) • GameTheory.planarSkew z +
          skewCoeff u • GameTheory.planarSkew d)) t := by
  intro z u r q s
  have hγ : HasDerivAt (fun τ : ℝ ↦ y + τ • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add y
  have hJγ : HasDerivAt (fun τ : ℝ ↦ GameTheory.planarSkew (y + τ • d))
      (GameTheory.planarSkew d) t := by
    rw [show (fun τ : ℝ ↦ GameTheory.planarSkew (y + τ • d)) =
        fun τ : ℝ ↦ GameTheory.planarSkew y + τ • GameTheory.planarSkew d from
      funext fun τ ↦ by rw [planarSkew_add, planarSkew_smul]]
    simpa using ((hasDerivAt_id t).smul_const (GameTheory.planarSkew d)).const_add
      (GameTheory.planarSkew y)
  have hu := hasDerivAt_norm_sq_line y d t
  have ha : HasDerivAt (fun τ : ℝ ↦ radialCoeff (‖y + τ • d‖ ^ 2))
      (((2 - u) / (r ^ 2 * q)) * (2 * s)) t := by
    change HasDerivAt (radialCoeff ∘ fun τ : ℝ ↦ ‖y + τ • d‖ ^ 2) _ t
    exact (hasDerivAt_radialCoeff (sq_nonneg ‖z‖)).comp t hu
  have hb : HasDerivAt (fun τ : ℝ ↦ skewCoeff (‖y + τ • d‖ ^ 2)) ((-2 / r ^ 3) * (2 * s)) t := by
    change HasDerivAt (skewCoeff ∘ fun τ : ℝ ↦ ‖y + τ • d‖ ^ 2) _ t
    exact (hasDerivAt_skewCoeff (sq_nonneg ‖z‖)).comp t hu
  exact ((ha.fun_smul hγ).fun_add (hb.fun_smul hJγ)).congr_deriv (by abel)

/-- `boundedNonCocoerciveOp` is monotone on $\mathbb{R}^2$. -/
theorem boundedNonCocoerciveOp_isMonotoneOperator :
    IsMonotoneOperator boundedNonCocoerciveOp := by
  intro x y
  set d : Plane := x - y
  let φ : ℝ → ℝ := fun τ ↦ ⟪boundedNonCocoerciveOp (y + τ • d), d⟫
  have hderiv : ∀ t : ℝ, ∃ v : ℝ, HasDerivAt φ v t ∧ 0 ≤ v := by
    intro t
    set z : Plane := y + t • d; set u : ℝ := ‖z‖ ^ 2; set r : ℝ := 1 + u
    set q : ℝ := Real.sqrt r; set s : ℝ := ⟪z, d⟫; set w : ℝ := ⟪GameTheory.planarSkew z, d⟫
    have hcomp := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_boundedNonCocoerciveOp_line y d t)
    rw [show ((innerSL ℝ d) ∘ fun τ ↦ boundedNonCocoerciveOp (y + τ • d)) = φ from
      funext fun τ ↦ real_inner_comm _ d, innerSL_apply_apply, real_inner_comm] at hcomp
    refine ⟨_, hcomp, ?_⟩
    have hr1 : 1 ≤ r := by dsimp [r, u]; linarith [sq_nonneg ‖z‖]
    have hr_pos : 0 < r := by linarith
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hr_pos
    have hq1 : 1 ≤ q := by simpa [q] using Real.sqrt_le_sqrt hr1
    have hinner :
        ⟪(((2 - u) / (r ^ 2 * q)) * (2 * s)) • z + radialCoeff u • d +
            (((-2 / r ^ 3) * (2 * s)) • GameTheory.planarSkew z +
              skewCoeff u • GameTheory.planarSkew d), d⟫ =
          (6 * q * s ^ 2 - 4 * s * w + 2 * r * q * w ^ 2) / r ^ 3 := by
      simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        inner_planarSkew_self, mul_zero, add_zero, radialCoeff]
      change ((2 - u) / (r ^ 2 * q)) * (2 * s) * s + (2 * u / (r * q)) * ‖d‖ ^ 2 +
        (-2 / r ^ 3) * (2 * s) * w = _
      field_simp [hr_pos.ne', hq_pos.ne']
      calc 2 * (r * ((2 - u) * s ^ 2 + u * r * ‖d‖ ^ 2) + -(2 * q * s * w))
          = 2 * (r * ((2 - u) * s ^ 2 + r * (s ^ 2 + w ^ 2)) - 2 * q * s * w) := by
              rw [← (inner_sq_add_inner_planarSkew_sq z d).symm]; ring
        _ = 6 * q ^ 2 * s ^ 2 - 4 * q * s * w + 2 * r * q ^ 2 * w ^ 2 := by
              rw [Real.sq_sqrt hr_pos.le, show r = 1 + u from rfl]; ring
        _ = q * (s * (q * s * 6 - w * 4) + 2 * r * q * w ^ 2) := by ring
    rw [hinner]; refine div_nonneg ?_ (pow_nonneg hr_pos.le 3)
    nlinarith [sq_nonneg s, sq_nonneg (s - w), sq_nonneg w,
      mul_le_mul hr1 hq1 zero_le_one hr_pos.le]
  have hle := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ ↦ (hderiv t).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hderiv t).choose_spec.1.deriv]; exact (hderiv t).choose_spec.2)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [inner_sub_left]; linarith [show φ 0 = ⟪boundedNonCocoerciveOp y, x - y⟫ by simp [φ, d],
    show φ 1 = ⟪boundedNonCocoerciveOp x, x - y⟫ by simp [φ, d]]

/-- `boundedNonCocoerciveOp` is $12$-Lipschitz on $\mathbb{R}^2$. -/
theorem boundedNonCocoerciveOp_isLipschitzOperator :
    IsLipschitzOperator 12 boundedNonCocoerciveOp := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  set d : Plane := x - y
  let f : ℝ → Plane := fun τ ↦ boundedNonCocoerciveOp (y + τ • d)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (s := Set.Icc (0 : ℝ) 1)
    (C := 12 * ‖d‖) (fun t _ ↦ (hasDerivAt_boundedNonCocoerciveOp_line y d t).hasDerivWithinAt)
    (fun t _ ↦ by
      set z : Plane := y + t • d; set u : ℝ := ‖z‖ ^ 2; set r : ℝ := 1 + u
      set q : ℝ := Real.sqrt r; set s : ℝ := ⟪z, d⟫
      have hu_nn : 0 ≤ u := sq_nonneg ‖z‖
      have hr1 : 1 ≤ r := by dsimp [r]; linarith
      have hr_pos : 0 < r := by linarith
      have hq1 : 1 ≤ q := by simpa [q] using Real.sqrt_le_sqrt hr1
      have hq_pos : 0 < q := by linarith
      have hsz : |s| * ‖z‖ ≤ u * ‖d‖ :=
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z d) (norm_nonneg z)).trans_eq
          (by dsimp [u]; ring)
      have ht1 : ‖(((2 - u) / (r ^ 2 * q)) * (2 * s)) • z‖ ≤ 4 * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul,
          abs_of_pos (sq_pos_of_pos hr_pos), abs_of_pos hq_pos, show |(2 : ℝ)| = 2 by norm_num,
          show |2 - u| / (r ^ 2 * q) * (2 * |s|) * ‖z‖ =
            (|2 - u| * (2 * |s|) * ‖z‖) / (r ^ 2 * q) by ring, div_le_iff₀ (by positivity)]
        have h2u : |2 - u| ≤ 2 * r := abs_le.mpr ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
        calc |2 - u| * (2 * |s|) * ‖z‖ = 2 * |2 - u| * (|s| * ‖z‖) := by ring
          _ ≤ 2 * (2 * r) * (u * ‖d‖) :=
            mul_le_mul (by linarith) hsz (by positivity) (by positivity)
          _ ≤ 4 * r ^ 2 * ‖d‖ := by nlinarith [norm_nonneg d, show u ≤ r by dsimp [r]; linarith]
          _ ≤ 4 * ‖d‖ * (r ^ 2 * q) := by nlinarith [show 0 ≤ 4 * r ^ 2 * ‖d‖ by positivity]
      have ht2 : ‖radialCoeff u • d‖ ≤ 2 * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [radialCoeff]; positivity)]
        exact mul_le_mul_of_nonneg_right (by
          dsimp [radialCoeff]; rw [div_le_iff₀ (mul_pos hr_pos hq_pos)]
          nlinarith [show u ≤ r by dsimp [r]; linarith]) (norm_nonneg d)
      have ht3 : ‖(((-2 / r ^ 3) * (2 * s)) • GameTheory.planarSkew z)‖ ≤ 4 * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, GameTheory.norm_planarSkew, abs_mul, abs_div, abs_neg,
          abs_of_pos zero_lt_two, abs_of_pos (pow_pos hr_pos 3), abs_mul, abs_of_pos zero_lt_two,
          show 2 / r ^ 3 * (2 * |s|) * ‖z‖ = 4 * (|s| * ‖z‖) / r ^ 3 by ring,
          div_le_iff₀ (pow_pos hr_pos 3)]
        nlinarith [norm_nonneg d, show u ≤ r by dsimp [r]; linarith,
          show r ≤ r ^ 3 by nlinarith [sq_nonneg (r - 1)]]
      have ht4 : ‖skewCoeff u • GameTheory.planarSkew d‖ ≤ 1 * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [skewCoeff]; positivity),
          GameTheory.norm_planarSkew]
        exact mul_le_mul_of_nonneg_right
          (by dsimp [skewCoeff]; rw [div_le_one (sq_pos_of_pos hr_pos)]; nlinarith) (norm_nonneg d)
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
        (by linarith [norm_nonneg d]))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f, d] using hmvt

/-- The origin $0 \in \mathbb{R}^2$ is a VI solution for `boundedNonCocoerciveOp`. -/
theorem boundedNonCocoerciveOp_isVISolution_zero : IsVISolution boundedNonCocoerciveOp 0 := by
  rw [isVISolution_iff_eq_zero, boundedNonCocoerciveOp, planarSkew_zero]; simp

/-- `boundedNonCocoerciveOp` is not $\beta$-cocoercive for any $\beta \in \mathbb{R}$. -/
theorem boundedNonCocoerciveOp_not_isCocoerciveOperator :
    ∀ β : ℝ, ¬ IsCocoerciveOperator β boundedNonCocoerciveOp := by
  intro β hβ
  have hβ_pos : 0 < β := hβ.pos
  let r : ℝ := min 1 (β / 64)
  have hr_pos : 0 < r := lt_min zero_lt_one (by linarith)
  set x : Plane := r • EuclideanSpace.single 0 (1 : ℝ)
  have hnx : ‖x‖ = r := by simp [x, norm_smul, abs_of_pos hr_pos]
  set R : ℝ := 1 + r ^ 2
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [sq_nonneg r]
  have hR_pos : 0 < R := by linarith
  have hspec := hβ.2 x 0
  rw [(isVISolution_iff_eq_zero _ _).mp boundedNonCocoerciveOp_isVISolution_zero,
    sub_zero, sub_zero] at hspec
  have hinner : ⟪boundedNonCocoerciveOp x, x⟫ = (2 * r ^ 2 / (R * Real.sqrt R)) * r ^ 2 := by
    rw [boundedNonCocoerciveOp, hnx, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      hnx, inner_smul_left, inner_planarSkew_self]; simp [R]
  have hnorm_ge : r ^ 2 / R ^ 4 ≤ ‖boundedNonCocoerciveOp x‖ ^ 2 := by
    rw [boundedNonCocoerciveOp, hnx, norm_add_sq_real, inner_smul_left, inner_smul_right,
      real_inner_comm, inner_planarSkew_self, mul_zero, mul_zero, mul_zero, add_zero]
    have ht2 : ‖(1 / R ^ 2) • GameTheory.planarSkew x‖ ^ 2 = r ^ 2 / R ^ 4 := by
      rw [norm_smul, GameTheory.norm_planarSkew, hnx, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / R ^ 2)]; ring
    linarith [sq_nonneg ‖(2 * r ^ 2 / (R * Real.sqrt R)) • x‖]
  have hstep2 : β / R ^ 4 ≤ 2 * r ^ 2 / (R * Real.sqrt R) :=
    le_of_mul_le_mul_left (by
      have h0 := le_trans (mul_le_mul_of_nonneg_left hnorm_ge hβ_pos.le) (hinner ▸ hspec)
      linarith [show β * (r ^ 2 / R ^ 4) = r ^ 2 * (β / R ^ 4) by ring,
        show (2 * r ^ 2 / (R * Real.sqrt R)) * r ^ 2 =
          r ^ 2 * (2 * r ^ 2 / (R * Real.sqrt R)) by ring]) (sq_pos_of_pos hr_pos)
  have hupper : 2 * r ^ 2 / (R * Real.sqrt R) ≤ 2 * r ^ 2 :=
    div_le_self (by positivity) (by nlinarith [Real.sqrt_le_sqrt hR_ge1, Real.sqrt_one])
  have hR2 : R ≤ 2 := by dsimp [R]; nlinarith [min_le_left 1 (β / 64)]
  have hlower : β / 16 ≤ β / R ^ 4 := div_le_div_of_nonneg_left hβ_pos.le (pow_pos hR_pos 4)
    ((pow_le_pow_left₀ hR_pos.le hR2 4).trans_eq (by norm_num))
  nlinarith [min_le_left 1 (β / 64), min_le_right 1 (β / 64)]

private def uniformFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
private lemma integral_uniform_fin2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Fin 2 → F) :
    (∫ i : Fin 2, f i ∂uniformFin2PMF.toMeasure) = (1 / (2 : ℝ)) • ∑ i : Fin 2, f i := by
  rw [integral_fintype (.of_finite)]
  have hwt : ∀ i : Fin 2, uniformFin2PMF.toMeasure.real {i} = 1 / (2 : ℝ) := fun i ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    change ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2; simp
  simp_rw [hwt]; rw [Finset.smul_sum]

/-- Joint non-vacuity witness for the relative-noise almost-surely-bounded setting without
cocoercivity: `boundedNonCocoerciveOp` paired with two-coordinate Random Coordinate Descent on
uniform `Fin 2` satisfies all standing hypotheses while failing $\beta$-cocoercivity for all
$\beta \in \mathbb{R}$. -/
theorem boundedNonCocoerciveOp_rcd_joint_witness :
    let μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
      (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)).toMeasure
    let U : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun x i ↦ rcdOracle boundedNonCocoerciveOp x i - boundedNonCocoerciveOp x
    IsProbabilityMeasure μ ∧ StronglyMeasurableNoise U ∧
      IsMonotoneOperator boundedNonCocoerciveOp ∧
      IsLipschitzOperator 12 boundedNonCocoerciveOp ∧
      IsVISolution boundedNonCocoerciveOp 0 ∧
      IsRelativeNoise μ boundedNonCocoerciveOp U 1 ∧
      IsAlmostSureBounded μ (stochasticDualVector boundedNonCocoerciveOp U) 6 ∧
      ∀ β : ℝ, ¬ IsCocoerciveOperator β boundedNonCocoerciveOp := by
  intro μ U
  have hrel : IsRelativeNoise μ boundedNonCocoerciveOp U 1 := by
    refine ⟨zero_le_one, fun _ ↦ .of_finite, fun _ ↦ .of_finite, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [show μ = uniformFin2PMF.toMeasure from rfl, integral_uniform_fin2]; dsimp only [U]
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hunb := rcdOracle_unbiased (d := 2) (by decide) boundedNonCocoerciveOp x
      norm_num at hunb ⊢; rw [hunb, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    · rw [show μ = uniformFin2PMF.toMeasure from rfl, integral_uniform_fin2, smul_eq_mul]
      have hvar := rcdOracle_relative_variance (d := 2) (by decide) boundedNonCocoerciveOp x
      norm_num at hvar ⊢; linarith
  have hasb : IsAlmostSureBounded μ (stochasticDualVector boundedNonCocoerciveOp U) 6 := by
    refine ⟨by norm_num, fun x ↦ Eventually.of_forall fun i ↦ ?_⟩
    rw [show stochasticDualVector boundedNonCocoerciveOp U x i =
      rcdOracle boundedNonCocoerciveOp x i by simp [stochasticDualVector_apply, U]]
    have hsq : ‖rcdOracle boundedNonCocoerciveOp x i‖ ^ 2 =
        (2 * |(boundedNonCocoerciveOp x).ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
      · simp [rcdOracle_ofLp, mul_pow]
      · intro j _ hji; simp [rcdOracle_ofLp, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hle : |(boundedNonCocoerciveOp x).ofLp i| ≤ ‖boundedNonCocoerciveOp x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (boundedNonCocoerciveOp x) i
    nlinarith [norm_nonneg (rcdOracle boundedNonCocoerciveOp x i),
      abs_nonneg ((boundedNonCocoerciveOp x).ofLp i), boundedNonCocoerciveOp_norm_le x]
  exact ⟨PMF.toMeasure.isProbabilityMeasure _,
    stronglyMeasurableNoise_rcdOracle boundedNonCocoerciveOp_isLipschitzOperator.continuous,
    boundedNonCocoerciveOp_isMonotoneOperator, boundedNonCocoerciveOp_isLipschitzOperator,
    boundedNonCocoerciveOp_isVISolution_zero, hrel, hasb,
    boundedNonCocoerciveOp_not_isCocoerciveOperator⟩

end BoundedNonCocoercive

/-! ### 3. Appendix G Errata Counterexamples -/

section AppendixGErrata

/-- Counterexample refuting the printed exponent $1 + \frac{1}{2q}$ (missing hat on $\hat{q}$) in
`\label{lem:key_inequalities_relative}` (`appendix.tex`) at $q = 2$, $\hat{q} = 1/4$,
$\sigma_R = 0$, $a = b = 1/2$, $Y = 16$. -/
theorem errata_rel_alt_q_vs_qHat_counterexample :
    let q : ℝ := 2; let qHat : ℝ := 1 / 4; let σR : ℝ := 0
    let a : ℝ := 1 / 2; let b : ℝ := 1 / 2; let Y : ℝ := 16
    0 < Y ∧
      Y ^ (1 / 2 + qHat) ≤ ((1 + σR) * (a + b) + 1) * Y ^ (1 / 2 : ℝ) ∧
      ((1 + σR) * (a + b) + 1) ^ (1 + 1 / (2 * q)) < Y ^ (1 / 2 + qHat) := by
  intro q qHat σR a b Y
  have hY16 : Y = (2 : ℝ) ^ (4 : ℝ) := by dsimp [Y]; norm_num
  have hY34 : Y ^ (1 / 2 + qHat) = 8 := by
    rw [hY16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; dsimp [qHat]; norm_num
  have hY12 : Y ^ (1 / 2 : ℝ) = 4 := by
    rw [hY16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs : (1 + σR) * (a + b) + 1 = 2 := by dsimp [σR, a, b]; norm_num
  refine ⟨by dsimp [Y]; norm_num, by rw [hY34, hY12, hs]; norm_num, ?_⟩
  rw [hs, hY34, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by dsimp [q]; norm_num)

private lemma altQodaMidpointX_one_eq_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → Type*} {K : ℕ} (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {n : ℕ} (ω : RunHistory B n) : altQodaMidpointX X1 qHat oracle ω 1 = X1 := by
  rw [altQodaMidpointX_def, odaMidpointX_def, odaPrimalX_one, show (1 : ℕ) - 1 = 0 from rfl,
    avgFeedback_eq_zero_of_forall_zero (altQodaFeedback_zero_step X1 qHat oracle ω),
    smul_zero, sub_zero]

/-- Counterexample refuting the conflation of noise-free $\sum_{t=1}^T \|\bar{V}_t\|^2$ with
noisy $\lambda_T$ in `appendix.tex:1323` (proof of Lemma G.2) on $\mathbb{R}$ under **all**
standing hypotheses of
Lemma G.2: clipped $A(x) = \max(-2, \min(2, x))$, $X_1 = 1$, $x^\star = 0$, $K = T = 1$,
$\hat{q} = 1/4$, and Rademacher relative noise $U(x, \pm) = \pm A(x)$ ($\sigma_R = 1$, $J = 4$). -/
theorem errata_rel_alt_sum_V_vs_lambda_counterexample :
    let A : ℝ → ℝ := fun x ↦ max (-2) (min 2 x)
    let μ := (PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹)
      (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)).toMeasure
    let U : ℝ → Bool → ℝ := fun x b ↦ if b then A x else -A x
    let oracle := uncompressedBatchOracle (K := 1) A U
    let ν : ℕ → Measure (NodeBatch Bool 1) := fun _ ↦ nodeBatchMeasure μ 1
    let μ₁ := runHistoryMeasure ν 1
    IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsVISolution A 0 ∧
      IsRelativeNoise μ A U 1 ∧ StronglyMeasurableNoise U ∧
      IsAlmostSureBounded μ (stochasticDualVector A U) 4 ∧
      (∑ t ∈ Icc 1 1, ∫ ω, ‖A (altQodaMidpointX (1 : ℝ) (1 / 4) oracle ω t)‖ ^ 2 ∂μ₁) <
        ∫ ω, cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1 ∂μ₁ ∧
      (1 / (1 + 1 : ℝ)) * ∫ ω,
          (∑ t ∈ Icc 1 1, ‖A (altQodaMidpointX (1 : ℝ) (1 / 4) oracle ω t)‖ ^ 2) /
            (1 + cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1) ^
              (1 / 2 - 1 / 4 : ℝ) ∂μ₁ <
        (1 / (1 + 1 : ℝ)) * ∫ ω,
          cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1 /
            (1 + cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1) ^
              (1 / 2 - 1 / 4 : ℝ) ∂μ₁ := by
  intro A μ U oracle ν μ₁
  have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hwt : ∀ b : Bool, μ.real {b} = 1 / (2 : ℝ) := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
    change ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2; simp
  have hmono : IsMonotoneOperator A := fun x y ↦ by
    have hle : Monotone A := fun _ _ h ↦ max_le_max_left _ (min_le_min_left _ h)
    rw [RCLike.inner_apply, conj_trivial]
    rcases le_total x y with h | h <;> nlinarith [hle h]
  have hL : IsLipschitzOperator 1 A := ⟨zero_lt_one, fun x y ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact abs_le.mpr ⟨by grind, by grind⟩⟩
  have hA_bdd : ∀ x : ℝ, ‖A x‖ ≤ 2 := fun x ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hrel : IsRelativeNoise μ A U 1 := by
    refine ⟨zero_le_one, fun _ ↦ .of_finite, fun _ ↦ .of_finite, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [integral_fintype (.of_finite), Fintype.sum_bool]; simp [U, hwt]
    · rw [integral_fintype (.of_finite), Fintype.sum_bool]; simp [U, hwt]; ring_nf; exact le_rfl
  have hsm : StronglyMeasurableNoise U :=
    stronglyMeasurableNoise_of_continuous_left
      (fun b ↦ by dsimp only [U]; split_ifs; exacts [hL.continuous, hL.continuous.neg])
      fun _ ↦ .of_discrete
  have hJ : IsAlmostSureBounded μ (stochasticDualVector A U) 4 :=
    ⟨by norm_num, fun x ↦ ae_of_all _ fun b ↦ by
      rw [stochasticDualVector_apply]
      have hu : ‖U x b‖ ≤ 2 := by dsimp only [U]; split_ifs <;> simpa [norm_neg] using hA_bdd x
      exact (norm_add_le _ _).trans (by linarith [hA_bdd x])⟩
  have hmid : ∀ ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 1,
      altQodaMidpointX (1 : ℝ) (1 / 4) oracle ω 1 = 1 := fun ω ↦ altQodaMidpointX_one_eq_init ..
  have hA1 : A 1 = 1 := by dsimp only [A]; norm_num
  have hlam : ∀ ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 1,
      cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1 =
        if ω.2.2 then (4 : ℝ) else 0 := fun ω ↦ by
    rw [cumFeedbackSq_def, Finset.Icc_self, Finset.sum_singleton, nodeAvgVec_def]
    simp only [Nat.cast_one, one_div_one, one_smul, Fin.sum_univ_one]
    rw [altQodaFeedback_succ_eq_oracle (s := 0) (T := 1) (1 : ℝ) (1 / 4) oracle (by decide) ω 0,
      hmid]
    have hstep : runStep (by decide : 0 < 1) ω =
        (ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 0 × NodeBatch Bool 1).2 := by
      rw [runStep_def]
      exact congrArg (fun x : RunHistory (fun _ ↦ NodeBatch Bool 1) 1 ↦
        (x : RunHistory (fun _ ↦ NodeBatch Bool 1) 0 × NodeBatch Bool 1).2)
        (runPrefix_rfl ω)
    rw [hstep]
    have hns : oracle 0 1
        (ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 0 × NodeBatch Bool 1).2 0 =
        stochasticDualVector A U 1 ω.2.2 := rfl
    rw [hns, stochasticDualVector_apply]
    dsimp only [U]; rw [hA1]; split_ifs <;> norm_num
  have hint_bool : ∀ f : Bool → ℝ,
      (∫ ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 1, f ω.2.2 ∂μ₁) =
        (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := fun f ↦ by
    have h1 : (∫ ω : RunHistory (fun _ ↦ NodeBatch Bool 1) 1, f ω.2.2 ∂μ₁) =
        ∫ x : NodeBatch Bool 1, f x.2 ∂nodeBatchMeasure μ 1 :=
      integral_comp_snd_prob (Measure.dirac PUnit.unit) (nodeBatchMeasure μ 1)
        ((Integrable.of_finite : Integrable f μ).comp_snd (Measure.dirac PUnit.unit))
    have h2 : (∫ x : NodeBatch Bool 1, f x.2 ∂nodeBatchMeasure μ 1) = ∫ b : Bool, f b ∂μ :=
      integral_comp_snd_prob (Measure.dirac PUnit.unit) μ (.of_finite)
    rw [h1, h2, integral_fintype (.of_finite), Fintype.sum_bool]
    simp only [smul_eq_mul, hwt]
  have hlhs_V : (∑ t ∈ Icc 1 1,
      ∫ ω, ‖A (altQodaMidpointX (1 : ℝ) (1 / 4) oracle ω t)‖ ^ 2 ∂μ₁) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]; simp_rw [hmid, hA1]
    rw [integral_const, probReal_univ]; norm_num
  have hrhs_lam : (∫ ω, cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1 ∂μ₁) = 2 := by
    simp_rw [hlam]; rw [hint_bool (fun b : Bool ↦ if b then (4 : ℝ) else 0)]; norm_num
  have hden_lhs : (∫ ω, (∑ t ∈ Icc 1 1, ‖A (altQodaMidpointX (1 : ℝ) (1 / 4) oracle ω t)‖ ^ 2) /
      (1 + cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1) ^
        (1 / 2 - 1 / 4 : ℝ) ∂μ₁) =
      (1 / 2 : ℝ) * (1 / (5 : ℝ) ^ (1 / 4 : ℝ)) + 1 / 2 := by
    simp_rw [Finset.Icc_self, Finset.sum_singleton, hmid, hA1, hlam, norm_one, one_pow]
    rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
      hint_bool (fun b : Bool ↦ (1 : ℝ) / (1 + if b then (4 : ℝ) else 0) ^ (1 / 4 : ℝ))]
    norm_num
  have hden_rhs : (∫ ω, cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1 /
      (1 + cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4) oracle ω) 1) ^
        (1 / 2 - 1 / 4 : ℝ) ∂μ₁) =
      (1 / 2 : ℝ) * (4 / (5 : ℝ) ^ (1 / 4 : ℝ)) := by
    simp_rw [hlam]
    rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
      hint_bool (fun b : Bool ↦ (if b then (4 : ℝ) else 0) /
        (1 + if b then (4 : ℝ) else 0) ^ (1 / 4 : ℝ))]
    norm_num
  have h5_lt : (5 : ℝ) ^ (1 / 4 : ℝ) < 3 := by
    have hpow : (5 : ℝ) ^ (1 / 4 : ℝ) < (81 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
      rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5_pos : 0 < (5 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hfrac : (1 : ℝ) < 3 / (5 : ℝ) ^ (1 / 4 : ℝ) := (one_lt_div h5_pos).mpr h5_lt
  have h1x : 1 / (5 : ℝ) ^ (1 / 4 : ℝ) + 1 < 4 / (5 : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [show (4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) - 1 / (5 : ℝ) ^ (1 / 4 : ℝ) =
      3 / (5 : ℝ) ^ (1 / 4 : ℝ) by ring]
  refine ⟨hmono, hL, (isVISolution_iff_eq_zero _ _).mpr (by dsimp only [A]; norm_num),
    hrel, hsm, hJ, by rw [hlhs_V, hrhs_lam]; norm_num, ?_⟩
  rw [hden_lhs, hden_rhs]
  linarith

/-- Counterexample refuting the zero-noise vanishing numerator
$(\sigma_R \overline{\varepsilon_Q} + \overline{\varepsilon_Q} + \sigma_R) D^4 / T$ in the
relative-noise `(Alt)` theorem (`asb_model.tex`, `appendix.tex`): on $\mathbb{R}$ with
$A(x) = \max(-3/2, \min(3/2, x - 1/2))$ on $\mathcal{X} = [-1, 1]$, $X_1 = 0$, $x^\star = 1/2$,
noiseless oracle ($\sigma_R = \overline{\varepsilon_Q} = 0$, $J = 3/2$), $K = T = 1$, and
$\hat{q} = 1/4$, all standing hypotheses hold while the expected restricted gap is positive. -/
theorem errata_rel_noise_alt_zero_numerator_counterexample :
    let A : ℝ → ℝ := fun x ↦ max (-3 / 2) (min (3 / 2) (x - 1 / 2))
    let Xcal : Set ℝ := Set.Icc (-1 : ℝ) 1
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let U : ℝ → PUnit → ℝ := fun _ _ ↦ 0
    let oracle := uncompressedBatchOracle (K := 1) A U
    let ν : ℕ → Measure (NodeBatch PUnit 1) := fun _ ↦ nodeBatchMeasure μ 1
    (∀ x ∈ Xcal, A x = x - 1 / 2) ∧ IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧
      IsVISolution A (1 / 2) ∧ IsCompact Xcal ∧ Xcal ∈ 𝓝 (1 / 2 : ℝ) ∧
      (∀ p ∈ Xcal, ‖(0 : ℝ) - p‖ ≤ 1) ∧ IsRelativeNoise μ A U 0 ∧
      StronglyMeasurableNoise U ∧ IsAlmostSureBounded μ (stochasticDualVector A U) (3 / 2) ∧
      (0 * 0 + 0 + 0) * (1 : ℝ) ^ 4 / 1 <
        ∫ ω, restrictedGap A Xcal
          (altQodaErgodicMidpoint (0 : ℝ) (1 / 4) oracle 1 ω) ∂runHistoryMeasure ν 1 ∧
      ∀ C : ℝ, C * ((0 * 0 + 0 + 0) * (1 : ℝ) ^ 4 / 1) <
        ∫ ω, restrictedGap A Xcal
          (altQodaErgodicMidpoint (0 : ℝ) (1 / 4) oracle 1 ω) ∂runHistoryMeasure ν 1 := by
  intro A Xcal μ U oracle ν
  have hagree : ∀ x ∈ Xcal, A x = x - 1 / 2 := fun x hx ↦ by
    have ⟨h1, h2⟩ := Set.mem_Icc.mp hx; dsimp [A]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hmono : IsMonotoneOperator A := fun x y ↦ by
    have hle : Monotone A := fun _ _ h ↦ max_le_max_left _ (min_le_min_left _ (by linarith))
    rw [RCLike.inner_apply, conj_trivial]
    rcases le_total x y with h | h <;> nlinarith [hle h]
  have hlip : IsLipschitzOperator 1 A := ⟨zero_lt_one, fun x y ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact abs_le.mpr ⟨by grind, by grind⟩⟩
  have hint_pos : (0 : ℝ) < ∫ ω, restrictedGap A Xcal
      (altQodaErgodicMidpoint (0 : ℝ) (1 / 4) oracle 1 ω) ∂runHistoryMeasure ν 1 := by
    have herg : ∀ ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) 1,
        altQodaErgodicMidpoint (0 : ℝ) (1 / 4) oracle 1 ω = 0 := fun ω ↦ by
      rw [altQodaErgodicMidpoint_def, ergodicMidpoint_def, Finset.Icc_self, Finset.sum_singleton,
        altQodaMidpointX_one_eq_init]; simp
    simp_rw [herg]; rw [integral_const, probReal_univ, one_smul]
    have hmem : (1 / 4 : ℝ) ∈ Xcal := by norm_num [Xcal]
    have hle := le_restrictedGap_of_mem hmem (bddAbove_restrictedGap_image_of_isCompact
      (X := Xcal) isCompact_Icc hlip.continuous.continuousOn (0 : ℝ))
    rw [hagree (1 / 4) hmem, RCLike.inner_apply, conj_trivial] at hle; linarith
  exact ⟨hagree, hmono, hlip,
    by rw [isVISolution_iff_eq_zero, hagree (1 / 2) (by norm_num [Xcal])]; norm_num,
    isCompact_Icc, Icc_mem_nhds (by norm_num) (by norm_num),
    fun p hp ↦ by rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_le]; exact Set.mem_Icc.mp hp,
    ⟨le_rfl, fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp [U],
      fun _ ↦ by simp [U], fun _ ↦ by simp [U]⟩,
    stronglyMeasurableNoise_zero,
    ⟨by norm_num, fun x ↦ Eventually.of_forall fun _ ↦ by
      simp only [stochasticDualVector_apply, U, add_zero, A, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_max_left (-3 / 2 : ℝ) (min (3 / 2) (x - 1 / 2))],
        max_le (by norm_num) (min_le_left _ _)⟩⟩,
    by simpa using hint_pos, fun _ ↦ by simpa using hint_pos⟩

end AppendixGErrata

end Papers.arxiv_2505_14371
