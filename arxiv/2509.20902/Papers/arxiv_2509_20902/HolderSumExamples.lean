module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20902.UniversalOracle
public import PaperLib.Optimization.FirstOrder.HolderSmoothness

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complexity Bounds for Hölder-Gradient and Composite-Sum Classes

Specializes the universal complexity gauge $s_f(\varepsilon)$ to:
1. `ex-CN` (`SelfGMArXiv.tex:687–710`): functions in $C^{1,\nu}_{L_\nu}(\mathbb{E})$, showing
   $\hat{\mu}_f(t) \le L_\nu t^{1+\nu}$, $s_f(\varepsilon) \ge (\varepsilon / L_\nu)^{1/(1+\nu)}$,
   and the inverse bound
   $r_0^2 / s_f(\varepsilon / 2)^2 \le r_0^2 (2 L_\nu / \varepsilon)^{2/(1+\nu)}$.
2. `ex-Sum` (`SelfGMArXiv.tex:713–740`): additive sums $f = f_0 + f_1$ with $f_0 \in C^{1,0}$ and
   $f_1 \in C^{1,1}$, proving $\hat{\mu}_f(r) \le L_0 r + \frac{1}{2} L_1 r^2$, the explicit
   quadratic-root lower bound `sumGaugeLowerBound L₀ L₁ ε ≤ complexityGauge (f₀ + f₁) ε`, and
   the resulting $O(r_0^2 (L_0^2 / \varepsilon^2 + L_1 / \varepsilon))$ complexity estimate.

## Main declarations

- **Hölder-gradient class (`ex-CN`, `eq-SBound`)**:
  `Papers.«arxiv-2509.20902».globalCurvatureBound_le_mul_rpow_of_holderGrad`,
  `Papers.«arxiv-2509.20902».rpow_le_complexityGauge_of_holderGrad`,
  `Papers.«arxiv-2509.20902».div_complexityGauge_sq_le_of_holderGrad`.
- **Composite sum class (`ex-Sum`, `eq-FAdd`, `eq-Sum`, `eq-KSuff`)**:
  `Papers.«arxiv-2509.20902».globalCurvatureBound_add_le_linear_add_quad`,
  `Papers.«arxiv-2509.20902».sumGaugeLowerBound`,
  `Papers.«arxiv-2509.20902».sumGaugeLowerBound_def`,
  `Papers.«arxiv-2509.20902».sumGaugeLowerBound_le_complexityGauge`,
  `Papers.«arxiv-2509.20902».sumGaugeLowerBound_le_complexityGauge_of_convexOn`,
  `Papers.«arxiv-2509.20902».div_complexityGauge_sq_le_of_add_holderGrad`,
  `Papers.«arxiv-2509.20902».div_complexityGauge_sq_le_of_add_holderGrad_of_convexOn`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 3 (`\label{sc-CompGM}`, lines 687–740): `\label{ex-CN}`, `\label{eq-SBound}`,
  `\label{ex-Sum}`, `\label{eq-FAdd}`, `\label{eq-Sum}`, `\label{eq-KSuff}`.
-/

public section

noncomputable section

open Metric Optimization Set

namespace Papers.arxiv_2509_20902

/-! ### Example `ex-CN`: complexity gauge lower bound for `C^{1,ν}_{L_ν}(E)` -/

section ExCN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hölder-gradient upper curvature estimate (`ex-CN`). -/
theorem globalCurvatureBound_le_mul_rpow_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) {ν Lν : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) {t : ℝ} (ht : 0 ≤ t) :
    globalCurvatureBound f univ t ≤ Lν * t ^ (1 + ν) :=
  (globalCurvatureBound_le_of_holderGrad convex_univ (fun x _ ↦ (hf' x).hasFDerivWithinAt)
    hν₀ hL (fun x _ y _ ↦ hhold x y) ht).trans
    (mul_le_mul_of_nonneg_right (div_le_self hL (by linarith)) (Real.rpow_nonneg ht _))

/-- Lower bound on `complexityGauge` for `C^{1,ν}_{L_ν}(E)` functions (`ex-CN`). -/
theorem rpow_le_complexityGauge_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) (hf' : ∀ x : E, HasFDerivAt f (g x) x)
    {ν Lν ε : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 < Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) (hε : 0 ≤ ε) :
    (ε / Lν) ^ (1 / (1 + ν)) ≤ complexityGauge f ε := by
  have h1p_pos : 0 < 1 + ν := by linarith
  have hs_nn := complexityGauge_nonneg f ε
  have hbound : ε ≤ Lν * complexityGauge f ε ^ (1 + ν) :=
    (globalCurvatureBound_complexityGauge h hconv hne hε).symm.trans_le
      (globalCurvatureBound_le_mul_rpow_of_holderGrad hf' hν₀ hL.le hhold hs_nn)
  calc (ε / Lν) ^ (1 / (1 + ν))
      ≤ (complexityGauge f ε ^ (1 + ν)) ^ (1 / (1 + ν)) :=
        Real.rpow_le_rpow (div_nonneg hε hL.le) ((div_le_iff₀' hL).2 hbound)
          (div_nonneg zero_le_one h1p_pos.le)
    _ = complexityGauge f ε := by
        rw [← Real.rpow_mul hs_nn, mul_one_div_cancel h1p_pos.ne', Real.rpow_one]

/-- Inverse complexity bound specialization for `C^{1,ν}_{L_ν}(E)` (`ex-CN`, `eq-SBound`). -/
theorem div_complexityGauge_sq_le_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) (hf' : ∀ x : E, HasFDerivAt f (g x) x)
    {ν Lν ε : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 < Lν)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) (hε : 0 < ε) (r₀ : ℝ) :
    r₀ ^ 2 / complexityGauge f (ε / 2) ^ 2 ≤ r₀ ^ 2 * (2 * Lν / ε) ^ (2 / (1 + ν)) := by
  have hlow := rpow_le_complexityGauge_of_holderGrad h hconv hne hf' hν₀ hL hhold (half_pos hε).le
  have hlow_pos := Real.rpow_pos_of_pos (div_pos (half_pos hε) hL) (1 / (1 + ν))
  have hsq : ((ε / 2 / Lν) ^ (1 / (1 + ν))) ^ 2 ≤ complexityGauge f (ε / 2) ^ 2 :=
    sq_le_sq' (by linarith [hlow_pos, complexityGauge_pos h hconv hne (half_pos hε)]) hlow
  rw [show ((ε / 2 / Lν) ^ (1 / (1 + ν))) ^ 2 = ((2 * Lν / ε) ^ (2 / (1 + ν)))⁻¹ by
    rw [← Real.rpow_two, ← Real.rpow_mul (div_nonneg (half_pos hε).le hL.le),
      show (1 / (1 + ν)) * (2 : ℝ) = 2 / (1 + ν) by ring,
      show ε / 2 / Lν = (2 * Lν / ε)⁻¹ by field_simp [hε.ne', hL.ne'],
      Real.inv_rpow (div_pos (mul_pos zero_lt_two hL) hε).le]] at hsq
  have hinv : 1 / complexityGauge f (ε / 2) ^ 2 ≤ (2 * Lν / ε) ^ (2 / (1 + ν)) := by
    calc 1 / complexityGauge f (ε / 2) ^ 2
        ≤ 1 / ((2 * Lν / ε) ^ (2 / (1 + ν)))⁻¹ := one_div_le_one_div_of_le
          (inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)) hsq
      _ = (2 * Lν / ε) ^ (2 / (1 + ν)) := by rw [one_div, inv_inv]
  calc r₀ ^ 2 / complexityGauge f (ε / 2) ^ 2
      = r₀ ^ 2 * (1 / complexityGauge f (ε / 2) ^ 2) := by ring
    _ ≤ r₀ ^ 2 * (2 * Lν / ε) ^ (2 / (1 + ν)) := mul_le_mul_of_nonneg_left hinv (sq_nonneg r₀)

end ExCN

/-! ### Example `ex-Sum`: additive sum $f = f_0 + f_1$ ($f_0 \in C^{1,0}$, $f_1 \in C^{1,1}$) -/

section ExSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bddAbove_globalCurvatureSet_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hf' : ∀ x : E, HasFDerivAt f (g x) x) {ν L : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ L)
    (hhold : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν) {r : ℝ} (hr : 0 ≤ r) :
    BddAbove (globalCurvatureSet f univ r) := by
  refine ⟨2 * L * r ^ (1 + ν), fun d hd ↦ ?_⟩
  rcases hd with ⟨x, _, y, _, α, hα, hxy, rfl⟩
  have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
  set z : E := α • x + (1 - α) • y
  have hseg : ∀ u : E, ‖u - z‖ ≤ r → |f u - f z - g z (u - z)| ≤ L * r ^ ν * ‖u - z‖ :=
    fun u huz ↦ by
      have hlip := (convex_closedBall z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun w ↦ f w - g z (w - z)) (f' := fun w ↦ g w - g z)
        (fun w _ ↦ ((hf' w).sub ((g z).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const z))).hasFDerivWithinAt)
        (fun w hw ↦ (hhold w z).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.1 hw) hν₀) hL))
        (mem_closedBall_self hr) (mem_closedBall_iff_norm.2 huz)
      have heq : f u - f z - g z (u - z) = (f u - g z (u - z)) - (f z - g z (z - z)) := by
        simp; ring
      rw [heq]; exact (Real.norm_eq_abs _).symm.trans_le hlip
  have hnx : ‖x - z‖ = (1 - α) * ‖x - y‖ := by
    rw [show x - z = (1 - α) • (x - y) by dsimp only [z]; module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hα.2.le)]
  have hny : ‖y - z‖ = α * ‖x - y‖ := by
    rw [show y - z = (-α) • (x - y) by dsimp only [z]; module, norm_smul, norm_neg,
      Real.norm_of_nonneg hα.1.le]
  have h1 := hseg x (by rw [hnx]; exact (mul_le_of_le_one_left (norm_nonneg _)
    (by linarith [hα.1])).trans hxy)
  have h2 := hseg y (by rw [hny]; exact (mul_le_of_le_one_left (norm_nonneg _) hα.2.le).trans hxy)
  have hlin0 : α * g z (x - z) + (1 - α) * g z (y - z) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
      show α • (x - z) + (1 - α) • (y - z) = 0 by dsimp only [z]; module, map_zero]
  rw [show α * f x + (1 - α) * f y - f z =
      α * (f x - f z - g z (x - z)) + (1 - α) * (f y - f z - g z (y - z)) by linarith,
    div_le_iff₀ hprod, hnx] at *; rw [hny] at h2
  have htri : |α * (f x - f z - g z (x - z)) + (1 - α) * (f y - f z - g z (y - z))| ≤
      2 * L * r ^ ν * ‖x - y‖ * (α * (1 - α)) := by
    calc |α * (f x - f z - g z (x - z)) + (1 - α) * (f y - f z - g z (y - z))|
        ≤ α * |f x - f z - g z (x - z)| + (1 - α) * |f y - f z - g z (y - z)| := by
          simpa [abs_mul, abs_of_nonneg hα.1.le, abs_of_nonneg (sub_nonneg.2 hα.2.le)] using
            abs_add_le (α * (f x - f z - g z (x - z))) ((1 - α) * (f y - f z - g z (y - z)))
      _ ≤ α * (L * r ^ ν * ((1 - α) * ‖x - y‖)) + (1 - α) * (L * r ^ ν * (α * ‖x - y‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα.1.le)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hα.2.le))
      _ = 2 * L * r ^ ν * ‖x - y‖ * (α * (1 - α)) := by ring
  have hrpow : r ^ ν * r = r ^ (1 + ν) := by
    rcases hr.eq_or_lt with rfl | hr_pos
    · rw [mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add hr_pos, Real.rpow_one]; ring
  calc |α * (f x - f z - g z (x - z)) + (1 - α) * (f y - f z - g z (y - z))|
      ≤ 2 * L * r ^ ν * ‖x - y‖ * (α * (1 - α)) := htri
    _ ≤ 2 * L * r ^ ν * r * (α * (1 - α)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxy (mul_nonneg (mul_nonneg zero_le_two hL)
          (Real.rpow_nonneg hr ν))) hprod.le
    _ = 2 * L * r ^ (1 + ν) * (α * (1 - α)) := by rw [mul_assoc (2 * L), hrpow]

/-- Composite curvature bound for $f = f_0 + f_1$ (`ex-Sum`, `eq-FAdd`, `eq-Sum`). -/
theorem globalCurvatureBound_add_le_linear_add_quad {f₀ f₁ : E → ℝ} {g₀ g₁ : E → StrongDual ℝ E}
    (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x) (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀)
    (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖) {r : ℝ} (hr : 0 ≤ r) :
    globalCurvatureBound (f₀ + f₁) univ r ≤ L₀ * r + (1 / 2 : ℝ) * L₁ * r ^ 2 := by
  have hadd := globalCurvatureBound_add_le
    (bddAbove_globalCurvatureSet_of_holderGrad hf₀ le_rfl hL₀
      (fun x y ↦ by simpa using hhold₀ x y) hr)
    (bddAbove_globalCurvatureSet_of_holderGrad hf₁ zero_le_one hL₁
      (fun x y ↦ by simpa using hhold₁ x y) hr)
  have h0 := globalCurvatureBound_le_of_holderGrad convex_univ
    (fun x _ ↦ (hf₀ x).hasFDerivWithinAt) le_rfl hL₀ (fun x _ y _ ↦ by simpa using hhold₀ x y) hr
  have h1 := globalCurvatureBound_le_of_holderGrad convex_univ
    (fun x _ ↦ (hf₁ x).hasFDerivWithinAt) zero_le_one hL₁
    (fun x _ y _ ↦ by simpa using hhold₁ x y) hr
  simp only [add_zero, div_one, Real.rpow_one] at h0
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, div_eq_mul_inv] at h1; linarith

/-- Positive root $r_\varepsilon = \frac{2\varepsilon}{L_0 + \sqrt{2\varepsilon L_1 + L_0^2}}$ of
$L_0 r + \frac{1}{2} L_1 r^2 = \varepsilon$ (`ex-Sum`). -/
def sumGaugeLowerBound (L₀ L₁ ε : ℝ) : ℝ :=
  2 * ε / (L₀ + Real.sqrt (2 * ε * L₁ + L₀ ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».sumGaugeLowerBound`. -/
theorem sumGaugeLowerBound_def (L₀ L₁ ε : ℝ) :
    sumGaugeLowerBound L₀ L₁ ε = 2 * ε / (L₀ + Real.sqrt (2 * ε * L₁ + L₀ ^ 2)) := by
  rfl

private lemma sumGaugeLowerBound_quad_eq {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hpos : 0 < L₀ + L₁) (hε : 0 < ε) :
    0 < sumGaugeLowerBound L₀ L₁ ε ∧
      L₀ * sumGaugeLowerBound L₀ L₁ ε + (1 / 2 : ℝ) * L₁ * sumGaugeLowerBound L₀ L₁ ε ^ 2 = ε := by
  set D : ℝ := Real.sqrt (2 * ε * L₁ + L₀ ^ 2)
  have hD2 : D ^ 2 = 2 * ε * L₁ + L₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < L₀ + D := by
    rcases hL₀.eq_or_lt with rfl | hL₀_pos
    · have : 0 < L₁ := by linarith
      have : 0 < D := Real.sqrt_pos.2 (by positivity)
      linarith
    · linarith [Real.sqrt_nonneg (2 * ε * L₁ + L₀ ^ 2)]
  refine ⟨div_pos (mul_pos zero_lt_two hε) hden_pos, ?_⟩
  rw [sumGaugeLowerBound_def]
  change L₀ * (2 * ε / (L₀ + D)) + (1 / 2 : ℝ) * L₁ * (2 * ε / (L₀ + D)) ^ 2 = ε
  have hnum : L₀ * (2 * ε) * (L₀ + D) + (1 / 2 : ℝ) * L₁ * (2 * ε) ^ 2 = ε * (L₀ + D) ^ 2 := by
    linear_combination -ε * hD2
  calc L₀ * (2 * ε / (L₀ + D)) + (1 / 2 : ℝ) * L₁ * (2 * ε / (L₀ + D)) ^ 2
      = (L₀ * (2 * ε) * (L₀ + D) + (1 / 2 : ℝ) * L₁ * (2 * ε) ^ 2) / (L₀ + D) ^ 2 := by
          field_simp [hden_pos.ne']
    _ = ε * (L₀ + D) ^ 2 / (L₀ + D) ^ 2 := by rw [hnum]
    _ = ε := mul_div_cancel_right₀ ε (pow_ne_zero 2 hden_pos.ne')

/-- Complexity gauge lower bound for $f = f_0 + f_1$ (`ex-Sum`). -/
theorem sumGaugeLowerBound_le_complexityGauge {f₀ f₁ : E → ℝ} {g₀ g₁ : E → StrongDual ℝ E}
    (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x) (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hpos : 0 < L₀ + L₁) (hε : 0 < ε)
    (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀) (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
    (hne_set : {r : ℝ | 0 ≤ r ∧ ε ≤ globalCurvatureBound (f₀ + f₁) univ r}.Nonempty) :
    sumGaugeLowerBound L₀ L₁ ε ≤ complexityGauge (f₀ + f₁) ε := by
  obtain ⟨hr_pos, hr_eq⟩ := sumGaugeLowerBound_quad_eq hL₀ hL₁ hpos hε
  rw [complexityGauge_def]; refine le_csInf hne_set fun r hr ↦ ?_
  have hup := globalCurvatureBound_add_le_linear_add_quad hf₀ hf₁ hL₀ hL₁ hhold₀ hhold₁ hr.1
  have hq : L₀ * sumGaugeLowerBound L₀ L₁ ε + (1 / 2 : ℝ) * L₁ * sumGaugeLowerBound L₀ L₁ ε ^ 2 ≤
      L₀ * r + (1 / 2 : ℝ) * L₁ * r ^ 2 := by linarith [hr.2, hup]
  by_contra hlt; push Not at hlt
  have hlt2 : (1 / 2 : ℝ) * L₁ * r ^ 2 ≤ (1 / 2 : ℝ) * L₁ * sumGaugeLowerBound L₀ L₁ ε ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hr.1]) hlt.le) (by positivity)
  rcases hL₀.eq_or_lt with rfl | hL₀_pos
  · have hL₁_pos : 0 < L₁ := by linarith
    have hsq_lt : r ^ 2 < sumGaugeLowerBound 0 L₁ ε ^ 2 := sq_lt_sq' (by linarith [hr.1]) hlt
    nlinarith
  · have : L₀ * r < L₀ * sumGaugeLowerBound L₀ L₁ ε := mul_lt_mul_of_pos_left hlt hL₀_pos
    linarith

private lemma nonempty_gaugeSet_of_convexOn {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) (ε : ℝ) :
    {r : ℝ | 0 ≤ r ∧ ε ≤ globalCurvatureBound f univ r}.Nonempty := by
  obtain ⟨R, hR⟩ := ((tendsto_globalCurvatureBound_atTop h hconv hne).eventually_ge_atTop ε).exists
  exact ⟨max R 0, le_max_right R 0, hR.trans (h.mono (le_max_left R 0))⟩

/-- Complexity gauge lower bound for convex non-affine $f = f_0 + f_1$ (`ex-Sum`), deriving
attainability of the gauge set automatically via `tendsto_globalCurvatureBound_atTop`. -/
theorem sumGaugeLowerBound_le_complexityGauge_of_convexOn {f₀ f₁ : E → ℝ}
    {g₀ g₁ : E → StrongDual ℝ E} (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x)
    (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    (hdom : HasGlobalCurvatureDom (f₀ + f₁) univ) (hconv : ConvexOn ℝ univ (f₀ + f₁))
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound (f₀ + f₁) univ t₀)
    {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hpos : 0 < L₀ + L₁) (hε : 0 < ε)
    (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀) (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖) :
    sumGaugeLowerBound L₀ L₁ ε ≤ complexityGauge (f₀ + f₁) ε :=
  sumGaugeLowerBound_le_complexityGauge hf₀ hf₁ hL₀ hL₁ hpos hε hhold₀ hhold₁
    (nonempty_gaugeSet_of_convexOn hdom hconv hne ε)

/-- Inverse complexity bound specialization for $f = f_0 + f_1$ (`ex-Sum`, `eq-KSuff`). -/
theorem div_complexityGauge_sq_le_of_add_holderGrad {f₀ f₁ : E → ℝ} {g₀ g₁ : E → StrongDual ℝ E}
    (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x) (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hpos : 0 < L₀ + L₁) (hε : 0 < ε)
    (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀) (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
    (hne_set : {r : ℝ | 0 ≤ r ∧ ε / 2 ≤ globalCurvatureBound (f₀ + f₁) univ r}.Nonempty)
    (r₀ : ℝ) :
    r₀ ^ 2 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2 ≤
        r₀ ^ 2 * (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ∧
      r₀ ^ 2 * (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ≤
        r₀ ^ 2 * (4 * (L₀ ^ 2 / ε ^ 2) + 2 * (L₁ / ε)) := by
  have hlow := sumGaugeLowerBound_le_complexityGauge hf₀ hf₁ hL₀ hL₁ hpos (half_pos hε)
    hhold₀ hhold₁ hne_set
  obtain ⟨hr_pos, _⟩ := sumGaugeLowerBound_quad_eq hL₀ hL₁ hpos (half_pos hε)
  have hs_pos : 0 < complexityGauge (f₀ + f₁) (ε / 2) := hr_pos.trans_le hlow
  have hinv_eq : (sumGaugeLowerBound L₀ L₁ (ε / 2))⁻¹ =
      L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2) := by
    rw [sumGaugeLowerBound_def, inv_div, show 2 * (ε / 2) = ε by ring,
      show ε * L₁ + L₀ ^ 2 = ε ^ 2 * (L₁ / ε + L₀ ^ 2 / ε ^ 2) by field_simp [hε.ne'],
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, add_div, mul_div_cancel_left₀ _ hε.ne']
  have hinv_le : 1 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2 ≤
      (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 := by
    calc 1 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2
        ≤ 1 / sumGaugeLowerBound L₀ L₁ (ε / 2) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hr_pos)
            (sq_le_sq' (by linarith [hr_pos, hs_pos]) hlow)
      _ = ((sumGaugeLowerBound L₀ L₁ (ε / 2))⁻¹) ^ 2 := by rw [one_div, inv_pow]
      _ = (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 := by rw [hinv_eq]
  have hO_le : (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ≤
      4 * (L₀ ^ 2 / ε ^ 2) + 2 * (L₁ / ε) := by
    have hsq_r : Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2) ^ 2 = L₁ / ε + L₀ ^ 2 / ε ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2ab : (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ≤
        2 * (L₀ / ε) ^ 2 + 2 * Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (L₀ / ε - Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2))]
    rw [hsq_r, div_pow] at h2ab; linarith
  refine ⟨?_, mul_le_mul_of_nonneg_left hO_le (sq_nonneg r₀)⟩
  calc r₀ ^ 2 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2
      = r₀ ^ 2 * (1 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2) := by ring
    _ ≤ r₀ ^ 2 * (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hinv_le (sq_nonneg r₀)

/-- Inverse complexity bound specialization for convex non-affine $f = f_0 + f_1$ (`ex-Sum`,
`eq-KSuff`), deriving `hne_set` automatically. -/
theorem div_complexityGauge_sq_le_of_add_holderGrad_of_convexOn {f₀ f₁ : E → ℝ}
    {g₀ g₁ : E → StrongDual ℝ E} (hf₀ : ∀ x : E, HasFDerivAt f₀ (g₀ x) x)
    (hf₁ : ∀ x : E, HasFDerivAt f₁ (g₁ x) x)
    (hdom : HasGlobalCurvatureDom (f₀ + f₁) univ) (hconv : ConvexOn ℝ univ (f₀ + f₁))
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound (f₀ + f₁) univ t₀)
    {L₀ L₁ ε : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hpos : 0 < L₀ + L₁) (hε : 0 < ε)
    (hhold₀ : ∀ x y : E, ‖g₀ x - g₀ y‖ ≤ L₀) (hhold₁ : ∀ x y : E, ‖g₁ x - g₁ y‖ ≤ L₁ * ‖x - y‖)
    (r₀ : ℝ) :
    r₀ ^ 2 / complexityGauge (f₀ + f₁) (ε / 2) ^ 2 ≤
        r₀ ^ 2 * (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ∧
      r₀ ^ 2 * (L₀ / ε + Real.sqrt (L₁ / ε + L₀ ^ 2 / ε ^ 2)) ^ 2 ≤
        r₀ ^ 2 * (4 * (L₀ ^ 2 / ε ^ 2) + 2 * (L₁ / ε)) :=
  div_complexityGauge_sq_le_of_add_holderGrad hf₀ hf₁ hL₀ hL₁ hpos hε hhold₀ hhold₁
    (nonempty_gaugeSet_of_convexOn hdom hconv hne (ε / 2)) r₀

end ExSum

end Papers.arxiv_2509_20902

end
