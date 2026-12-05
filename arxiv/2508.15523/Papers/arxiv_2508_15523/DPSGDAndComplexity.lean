module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15523.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp

import Papers.arxiv_2508_15523.TaylorAndNoiselessSPOF
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# DP-SGD Sensitivity, Perturbation Complexity, and Optimization Bounds (`arXiv:2508.15523v1`)

This module formalizes Sections VI, Appendices G and H of Habib, Chou, and Kim,
*Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise*,
`arXiv:2508.15523v1` (`main.tex:429-484, 523, 618-680, 1094-1295`):

1. **DA gradients, clipped gradients, and DP-SGD $\varepsilon$-DP**: exact first-order derivative
   `daGrad` of the binary cross-entropy loss `lossTerm₁ + lossTerm₂`, environmental-noise scaled
   gradient `daNoisyGrad`, $\ell_2$-clipped gradient `daClippedGrad`, uniform $\ell_1$-sensitivity
   bounds ($2nC$ in general, $n$ at $a = 0$ in the unclipped regime, and $b_j$-scaled noisy
   sensitivity bounds), and $\varepsilon$-differential privacy of the DP-SGD Laplace mechanism.
2. **Perturbation complexity (Appendix G)**: macro-operation cost model instantiated on the AMD K7
   costs (`oAdd = 1`, `oSub = 1`, `oMul = 3`, `oDiv = 32`, `oNot = 1`, `oAnd = 1`, `oOr = 1`,
   `oExp = 0`), yielding $C_N = 6$, $C_{\mathrm{SPOF}}(n, l) = (19 + l)n$, $C = 34$,
   $C_{\mathrm{DP-SGD}}(n) = 80n + 283$ for $n \ge 1$, and $> 74\%$ complexity reduction on the
   WBAN configuration ($n = 14$, $l = 7$).
3. **Appendix H sensitivity bounds and errata**: exact coordinate sensitivity bound for SPOF via
   0th/1st/2nd loss derivatives ($2\log 2 + 3/2$ at $a = 0$), exact unclipped DP-SGD coordinate
   sensitivity $2 \max(\frac{e^a}{1+e^a}, \frac{1}{1+e^a}) \ge 1$, clipped bound $2C$, and
   refutations of two algebraic errors in Appendix H (`main.tex:1160` at $a = 0$ and
   `main.tex:1233` for $a < 0$).

## Main declarations

- `Papers.arxiv_2508_15523.daGrad`, `Papers.arxiv_2508_15523.daNoisyGrad`,
  `Papers.arxiv_2508_15523.daClippedGrad`, `Papers.arxiv_2508_15523.daNoisyClippedGrad`.
- `Papers.arxiv_2508_15523.daGrad_eq_deriv_lossTerm`,
  `Papers.arxiv_2508_15523.daClippedGrad_norm_le`,
  `Papers.arxiv_2508_15523.dpsgd_clipped_l1_sensitivity_le`,
  `Papers.arxiv_2508_15523.dpsgd_unclipped_zero_l1_sensitivity_le`,
  `Papers.arxiv_2508_15523.dpsgd_isDifferentiallyPrivate`,
  `Papers.arxiv_2508_15523.dpsgd_noisy_l1_sensitivity_le`.
- `Papers.arxiv_2508_15523.MacroOpCosts`, `Papers.arxiv_2508_15523.amdK7Costs`,
  `Papers.arxiv_2508_15523.noiseGenComplexity_eq`,
  `Papers.arxiv_2508_15523.spofComplexity_eq`,
  `Papers.arxiv_2508_15523.gradTermComplexity_eq`,
  `Papers.arxiv_2508_15523.dpsgdComplexity_eq`,
  `Papers.arxiv_2508_15523.wban_complexity_reduction_gt_74pct`.
- `Papers.arxiv_2508_15523.spof_coord_sensitivity_bound`,
  `Papers.arxiv_2508_15523.spof_coord_sensitivity_bound_zero`,
  `Papers.arxiv_2508_15523.erratum_appH_spof_formula`,
  `Papers.arxiv_2508_15523.dpsgd_coord_unclipped_exact`,
  `Papers.arxiv_2508_15523.dpsgd_coord_clipped_le_2C`,
  `Papers.arxiv_2508_15523.erratum_appH_dpsgd_neg_a`.

## Source correspondence

- `main.tex:431-456`:
  `daGrad`, `daGrad_eq_deriv_lossTerm`, `daNoisyGrad`, `daClippedGrad`, `daClippedGrad_norm_le`.
- `main.tex:456, 618-680`: `dpsgd_clipped_l1_sensitivity_le`,
  `dpsgd_unclipped_zero_l1_sensitivity_le`, `dpsgd_isDifferentiallyPrivate`,
  `dpsgd_hasPDFRatioDP`, `dpsgd_noisy_l1_sensitivity_le`,
  `dpsgd_noisy_unclipped_zero_l1_sensitivity_le`.
- `main.tex:523, 1094-1143`: `MacroOpCosts`, `amdK7Costs`,
  `noiseGenComplexity_eq`, `spofComplexity_eq`, `gradTermComplexity_eq`, `dpsgdComplexity_eq`,
  `wban_complexity_reduction_gt_74pct`.
- `main.tex:1146-1295`: `spofTermDeriv`, `spofCoordAbsSum`, `spof_coord_sensitivity_bound`,
  `spof_coord_sensitivity_bound_zero`, `erratum_appH_spof_formula`, `dpsgd_coord_unclipped_exact`,
  `dpsgd_coord_clipped_le_2C`, `erratum_appH_dpsgd_neg_a`.

## Formalization Notes

1. `main.tex:1159-1160`: the simplified SPOF coordinate bound
   `paperAppHSpofFormula` evaluates to $\log 2 + 4$ at $a = 0$, whereas the true value of
   `main.tex:1157` at $a = 0$ is $2 \log 2 + 3/2$ (`erratum_appH_spof_formula`).
2. `main.tex:1233`: claims $\Delta_{\mathrm{SGD}(1)}(i) =
   \frac{2 e^a}{1 + e^a}$, which only holds for $a \ge 0$; for $a < 0$ the maximum over
   $x \in [0, 1]$ is attained at $x = 1$ with value $\frac{2}{1 + e^a} > \frac{2 e^a}{1 + e^a}$
   (`dpsgd_coord_unclipped_exact`, `erratum_appH_dpsgd_neg_a`).
3. Section VI claims depending on refuted Proposition 4 (`main.tex:460` probability bounds) are
   omitted.
-/

public section

open InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2508_15523

/-! ### DA gradients, gradient clipping, and DP-SGD sensitivity -/

section DPSGDGradients

/-- Unclipped per-feature gradient $\nabla \hat{L}_{j,i}(a, x) = \frac{e^a}{1 + e^a} - x_i$
(`main.tex:433-440`). -/
noncomputable def daGrad {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp a / (1 + Real.exp a) - x i

/-- Unfolding formula for `daGrad`. -/
lemma daGrad_def {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    daGrad a x = fun i ↦ Real.exp a / (1 + Real.exp a) - x i := by rfl

/-- Evaluation lemma for `daGrad`. -/
@[simp] lemma daGrad_apply {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daGrad a x i = Real.exp a / (1 + Real.exp a) - x i := by rfl

/-- Specialization of `daGrad` at $a = 0$. -/
lemma daGrad_zero {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    daGrad 0 x i = 1 / 2 - x i := by
  simp only [daGrad_apply, Real.exp_zero]
  norm_num

private lemma exp_neg_div_one_add_exp_neg (a : ℝ) :
    Real.exp (-a) / (1 + Real.exp (-a)) = 1 / (1 + Real.exp a) := by
  have hmul : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hpos1 : 1 + Real.exp a ≠ 0 := by positivity
  have hpos2 : 1 + Real.exp (-a) ≠ 0 := by positivity
  rw [Real.exp_neg]
  field_simp [hmul, hpos1, hpos2]
  ring

private lemma exp_div_one_add_exp (a : ℝ) :
    Real.exp a / (1 + Real.exp a) = 1 / (1 + Real.exp (-a)) := by
  have h := exp_neg_div_one_add_exp_neg (-a)
  rw [neg_neg] at h
  exact h

/-- Derivative of `lossTerm₁ x z + lossTerm₂ x z` at `z = a` equals
$\frac{e^a}{1 + e^a} - x$ (`main.tex:438-440`). -/
theorem hasDerivAt_lossTerm_sum (x a : ℝ) :
    HasDerivAt (fun z ↦ lossTerm₁ x z + lossTerm₂ x z)
      (Real.exp a / (1 + Real.exp a) - x) a := by
  have h2 : HasDerivAt (lossTerm₂ x) ((1 - x) * Real.exp a / (1 + Real.exp a)) a := by
    convert hasDerivAt_lossTerm₂ x a using 1
    rw [mul_div_assoc, exp_div_one_add_exp a, mul_div_assoc', mul_one]
  convert (hasDerivAt_lossTerm₁ x a).add h2 using 1
  have hpos : 1 + Real.exp a ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- `daGrad a x i` equals the sum of the first derivatives $f_{j,i,1}^{(1)}(a) +
f_{j,i,2}^{(1)}(a)$ (`main.tex:438-440`). -/
theorem daGrad_eq_deriv_lossTerm {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daGrad a x i = deriv (lossTerm₁ (x i)) a + deriv (lossTerm₂ (x i)) a := by
  have h2 : deriv (lossTerm₂ (x i)) a = (1 - x i) * Real.exp a / (1 + Real.exp a) := by
    rw [(hasDerivAt_lossTerm₂ (x i) a).deriv, mul_div_assoc, exp_div_one_add_exp a,
      div_eq_mul_inv, div_eq_mul_inv, one_mul]
  rw [(hasDerivAt_lossTerm₁ (x i) a).deriv, h2, daGrad_apply]
  have hpos : 1 + Real.exp a ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- `daGrad a x i` equals the derivative of the total feature loss at `a`. -/
theorem daGrad_eq_deriv_sum {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daGrad a x i = deriv (fun z ↦ lossTerm₁ (x i) z + lossTerm₂ (x i) z) a := by
  rw [(hasDerivAt_lossTerm_sum (x i) a).deriv, daGrad_apply]

/-- Environmental-noise scaled DA gradient
$\tilde{\nabla}\hat{L}_{j,i} = b_j \nabla \hat{L}_{j,i}$ (`main.tex:446-447`). -/
noncomputable def daNoisyGrad {n : ℕ} (b a : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  b * daGrad a x i

/-- Unfolding formula for `daNoisyGrad`. -/
lemma daNoisyGrad_def {n : ℕ} (b a : ℝ) (x : Fin n → ℝ) :
    daNoisyGrad b a x = fun i ↦ b * daGrad a x i := by rfl

/-- Evaluation lemma for `daNoisyGrad`. -/
@[simp] lemma daNoisyGrad_apply {n : ℕ} (b a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daNoisyGrad b a x i = b * daGrad a x i := by rfl

/-- $\ell_2$-clipped DP-SGD gradient
$\nabla \bar{L}_{j,i} = \frac{\frac{e^a}{1 + e^a} - x_{j,i}}{\max(1, \|\nabla \hat{L}_j\|_2 / C)}$
(`main.tex:451`). -/
noncomputable def daClippedGrad {n : ℕ} (a C : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  daGrad a x i / max 1 (‖WithLp.toLp 2 (daGrad a x)‖ / C)

/-- Unfolding formula for `daClippedGrad`. -/
lemma daClippedGrad_def {n : ℕ} (a C : ℝ) (x : Fin n → ℝ) :
    daClippedGrad a C x = fun i ↦ daGrad a x i / max 1 (‖WithLp.toLp 2 (daGrad a x)‖ / C) := by
  rfl

/-- Evaluation lemma for `daClippedGrad`. -/
@[simp] lemma daClippedGrad_apply {n : ℕ} (a C : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daClippedGrad a C x i = daGrad a x i / max 1 (‖WithLp.toLp 2 (daGrad a x)‖ / C) := by rfl

/-- When $\|\nabla \hat{L}_j\|_2 \le C$ and $C > 0$, gradient clipping acts as the identity. -/
lemma daClippedGrad_eq_of_norm_le {n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C) {x : Fin n → ℝ}
    (hx : ‖WithLp.toLp 2 (daGrad a x)‖ ≤ C) (i : Fin n) :
    daClippedGrad a C x i = daGrad a x i := by
  rw [daClippedGrad_apply]
  have hle : ‖WithLp.toLp 2 (daGrad a x)‖ / C ≤ 1 := (div_le_one hC).mpr hx
  rw [max_eq_left hle, div_one]

/-- When $\|\nabla \hat{L}_j\|_2 < C$ and $C > 0$, gradient clipping acts as the identity. -/
lemma daClippedGrad_eq_of_norm_lt {n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C) {x : Fin n → ℝ}
    (hx : ‖WithLp.toLp 2 (daGrad a x)‖ < C) (i : Fin n) :
    daClippedGrad a C x i = daGrad a x i :=
  daClippedGrad_eq_of_norm_le a hC hx.le i

private lemma vec_clipped_norm_le {n : ℕ} (u : Fin n → ℝ) {C : ℝ} (hC : 0 < C) :
    ‖WithLp.toLp 2 (fun i ↦ u i / max 1 (‖WithLp.toLp 2 u‖ / C))‖ ≤ C := by
  set s : ℝ := max 1 (‖WithLp.toLp 2 u‖ / C)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hvec : WithLp.toLp 2 (fun i ↦ u i / s) = s⁻¹ • WithLp.toLp 2 u := by
    ext i
    simp [div_eq_inv_mul]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), inv_mul_le_iff₀ hspos]
  calc
    ‖WithLp.toLp 2 u‖ = C * (‖WithLp.toLp 2 u‖ / C) := by field_simp [hC.ne']
    _ ≤ C * s := mul_le_mul_of_nonneg_left (le_max_right _ _) hC.le
    _ = s * C := mul_comm C s

private lemma abs_apply_le_toLp_norm {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    |u i| ≤ ‖WithLp.toLp 2 u‖ := by
  have hpi := PiLp.norm_apply_le (WithLp.toLp 2 u) i
  simpa [Real.norm_eq_abs] using hpi

/-- Euclidean norm bound $\|\nabla \bar{L}_j\|_2 \le C$ for clipped gradients (`main.tex:451,
1280`). -/
theorem daClippedGrad_norm_le {m n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C)
    (D : Fin m → Fin n → ℝ) (j : Fin m) :
    ‖WithLp.toLp 2 (daClippedGrad a C (D j))‖ ≤ C := by
  rw [daClippedGrad_def]
  exact vec_clipped_norm_le (daGrad a (D j)) hC

/-- Coordinatewise bound $|\nabla \bar{L}_{j,i}| \le C$ for clipped gradients
(`app:sensitivity_optimize`, `main.tex:1280`). -/
theorem daClippedGrad_abs_le {m n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C)
    (D : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    |daClippedGrad a C (D j) i| ≤ C :=
  (abs_apply_le_toLp_norm (daClippedGrad a C (D j)) i).trans (daClippedGrad_norm_le a hC D j)

/-- Unconditional $\ell_1$-sensitivity upper bound $2nC$ for clipped DP-SGD gradients
(`eq:dpsgd_noisl`, `main.tex:654`). -/
theorem dpsgd_clipped_l1_sensitivity_le {m n : ℕ} (D D' : Fin m → Fin n → ℝ) (j : Fin m)
    (a : ℝ) {C : ℝ} (hC : 0 < C) :
    ∑ i : Fin n, |daClippedGrad a C (D j) i - daClippedGrad a C (D' j) i| ≤ 2 * (n : ℝ) * C := by
  calc
    ∑ i : Fin n, |daClippedGrad a C (D j) i - daClippedGrad a C (D' j) i|
      ≤ ∑ _i : Fin n, (2 * C) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |daClippedGrad a C (D j) i - daClippedGrad a C (D' j) i|
            ≤ |daClippedGrad a C (D j) i| + |daClippedGrad a C (D' j) i| := abs_sub _ _
          _ ≤ C + C := add_le_add (daClippedGrad_abs_le a hC D j i)
              (daClippedGrad_abs_le a hC D' j i)
          _ = 2 * C := by ring
    _ = 2 * (n : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Global $\ell_1$-sensitivity `l1Sensitivity` of clipped DP-SGD gradients is at most $2nC$. -/
theorem dpsgd_l1Sensitivity_le {m n : ℕ} (j : Fin m) (a : ℝ) {C : ℝ} (hC : 0 < C) :
    l1Sensitivity (fun D : Fin m → Fin n → ℝ ↦ daClippedGrad a C (D j)) ≤ 2 * (n : ℝ) * C :=
  l1Sensitivity_le (by positivity) fun D D' _ _ _ ↦ dpsgd_clipped_l1_sensitivity_le D D' j a hC

/-- Tighter $\ell_1$-sensitivity bound $n$ at $a = 0$ when both normalized datasets are unclipped
($\|\nabla \hat{L}_j\|_2 < C$, `eq:dpsgd_noisl`, `main.tex:653`). -/
theorem dpsgd_unclipped_zero_l1_sensitivity_le {m n : ℕ} {D D' : Fin m → Fin n → ℝ}
    (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') (j : Fin m) {C : ℝ} (hC : 0 < C)
    (hnormD : ‖WithLp.toLp 2 (daGrad 0 (D j))‖ < C)
    (hnormD' : ‖WithLp.toLp 2 (daGrad 0 (D' j))‖ < C) :
    ∑ i : Fin n, |daClippedGrad 0 C (D j) i - daClippedGrad 0 C (D' j) i| ≤ (n : ℝ) := by
  calc
    ∑ i : Fin n, |daClippedGrad 0 C (D j) i - daClippedGrad 0 C (D' j) i|
      = ∑ i : Fin n, |D' j i - D j i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [daClippedGrad_eq_of_norm_lt 0 hC hnormD i, daClippedGrad_eq_of_norm_lt 0 hC hnormD' i,
          daGrad_zero, daGrad_zero]
        ring_nf
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hx := (isNormalizedDataset_iff D).mp hD j i
        have hx' := (isNormalizedDataset_iff D').mp hD' j i
        exact abs_le.mpr ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩
    _ = (n : ℝ) := by simp

/-- Measure-theoretic $\varepsilon$-differential privacy of the clipped DP-SGD Laplace mechanism
(`main.tex:456`). -/
theorem dpsgd_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) (j : Fin m) (a : ℝ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (fun D : Fin m → Fin n → ℝ ↦ daClippedGrad a C (D j))
        (2 * (n : ℝ) * C / ε)) ε 0 :=
  isDifferentiallyPrivate_laplaceVecMechanism (by positivity) hε
    fun D D' _ _ _ ↦ dpsgd_clipped_l1_sensitivity_le D D' j a hC

/-- PDF-ratio $\varepsilon$-differential privacy of the clipped DP-SGD Laplace mechanism
(`main.tex:456`). -/
theorem dpsgd_hasPDFRatioDP {m n : ℕ} (hn : 0 < n) (j : Fin m) (a : ℝ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    HasPDFRatioDP
      (fun (D : Fin m → Fin n → ℝ) (q : Fin n → ℝ) ↦
        laplaceVecPDF (daClippedGrad a C (D j)) (2 * (n : ℝ) * C / ε) q) ε :=
  hasPDFRatioDP_laplaceVecPDF (by positivity) hε
    fun D D' _ _ _ ↦ dpsgd_clipped_l1_sensitivity_le D D' j a hC

/-- $\ell_2$-clipped noisy gradient $\tilde{\nabla}\bar{L}_{j,i} =
\frac{b_j \nabla \hat{L}_{j,i}}{\max(1, \|\tilde{\nabla}\hat{L}_j\|_2 / C)}$. -/
noncomputable def daNoisyClippedGrad {n : ℕ} (b a C : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  daNoisyGrad b a x i / max 1 (‖WithLp.toLp 2 (daNoisyGrad b a x)‖ / C)

/-- Unfolding formula for `daNoisyClippedGrad`. -/
lemma daNoisyClippedGrad_def {n : ℕ} (b a C : ℝ) (x : Fin n → ℝ) :
    daNoisyClippedGrad b a C x =
      fun i ↦ daNoisyGrad b a x i / max 1 (‖WithLp.toLp 2 (daNoisyGrad b a x)‖ / C) := by rfl

/-- Evaluation lemma for `daNoisyClippedGrad`. -/
@[simp] lemma daNoisyClippedGrad_apply {n : ℕ} (b a C : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    daNoisyClippedGrad b a C x i =
      daNoisyGrad b a x i / max 1 (‖WithLp.toLp 2 (daNoisyGrad b a x)‖ / C) := by rfl

/-- Noisy-gradient $\ell_1$-sensitivity bound for data-independent $b_j > 0$ under the
scaled clipped formula `main.tex:631` (`eq:dpsgd_noise`, `main.tex:673-678`). -/
theorem dpsgd_noisy_l1_sensitivity_le {m n : ℕ} (D D' : Fin m → Fin n → ℝ) (j : Fin m)
    (a : ℝ) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) :
    ∑ i : Fin n, |b * daClippedGrad a C (D j) i - b * daClippedGrad a C (D' j) i| ≤
      2 * b * (n : ℝ) * C := by
  calc
    ∑ i : Fin n, |b * daClippedGrad a C (D j) i - b * daClippedGrad a C (D' j) i|
      = b * ∑ i : Fin n, |daClippedGrad a C (D j) i - daClippedGrad a C (D' j) i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_pos hb]
    _ ≤ b * (2 * (n : ℝ) * C) :=
        mul_le_mul_of_nonneg_left (dpsgd_clipped_l1_sensitivity_le D D' j a hC) hb.le
    _ = 2 * b * (n : ℝ) * C := by ring

/-- Unclipped noisy-gradient $\ell_1$-sensitivity bound $b_j n$ at $a = 0$ for data-independent
$b_j > 0$ (`eq:dpsgd_noise`, `main.tex:675`). -/
theorem dpsgd_noisy_unclipped_zero_l1_sensitivity_le {m n : ℕ} {D D' : Fin m → Fin n → ℝ}
    (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') (j : Fin m) {b C : ℝ}
    (hb : 0 < b) (hC : 0 < C) (hnormD : ‖WithLp.toLp 2 (daGrad 0 (D j))‖ < C)
    (hnormD' : ‖WithLp.toLp 2 (daGrad 0 (D' j))‖ < C) :
    ∑ i : Fin n, |b * daClippedGrad 0 C (D j) i - b * daClippedGrad 0 C (D' j) i| ≤
      b * (n : ℝ) := by
  calc
    ∑ i : Fin n, |b * daClippedGrad 0 C (D j) i - b * daClippedGrad 0 C (D' j) i|
      = b * ∑ i : Fin n, |daClippedGrad 0 C (D j) i - daClippedGrad 0 C (D' j) i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_pos hb]
    _ ≤ b * (n : ℝ) :=
        mul_le_mul_of_nonneg_left
          (dpsgd_unclipped_zero_l1_sensitivity_le hD hD' j hC hnormD hnormD') hb.le

/-- Universal $\ell_1$-sensitivity bound $2nC$ when clipping `daNoisyGrad` directly at $C$
(`eq:dpsgd_noise`, `main.tex:676`). -/
theorem dpsgd_noisyClipped_l1_sensitivity_le {m n : ℕ} (D D' : Fin m → Fin n → ℝ) (j : Fin m)
    (b a : ℝ) {C : ℝ} (hC : 0 < C) :
    ∑ i : Fin n, |daNoisyClippedGrad b a C (D j) i - daNoisyClippedGrad b a C (D' j) i| ≤
      2 * (n : ℝ) * C := by
  have hnorm : ∀ x : Fin n → ℝ, ‖WithLp.toLp 2 (daNoisyClippedGrad b a C x)‖ ≤ C := fun x ↦ by
    rw [daNoisyClippedGrad_def]
    exact vec_clipped_norm_le (daNoisyGrad b a x) hC
  have habs : ∀ x : Fin n → ℝ, ∀ i : Fin n, |daNoisyClippedGrad b a C x i| ≤ C := fun x i ↦
    (abs_apply_le_toLp_norm (daNoisyClippedGrad b a C x) i).trans (hnorm x)
  calc
    ∑ i : Fin n, |daNoisyClippedGrad b a C (D j) i - daNoisyClippedGrad b a C (D' j) i|
      ≤ ∑ _i : Fin n, (2 * C) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |daNoisyClippedGrad b a C (D j) i - daNoisyClippedGrad b a C (D' j) i|
            ≤ |daNoisyClippedGrad b a C (D j) i| + |daNoisyClippedGrad b a C (D' j) i| :=
              abs_sub _ _
          _ ≤ C + C := add_le_add (habs (D j) i) (habs (D' j) i)
          _ = 2 * C := by ring
    _ = 2 * (n : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Measure-theoretic $\varepsilon$-differential privacy of the clipped noisy DP-SGD Laplace
mechanism for data-independent $b_j$. -/
theorem dpsgd_noisyClipped_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) (j : Fin m)
    (b a : ℝ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (fun D : Fin m → Fin n → ℝ ↦ daNoisyClippedGrad b a C (D j))
        (2 * (n : ℝ) * C / ε)) ε 0 :=
  isDifferentiallyPrivate_laplaceVecMechanism (by positivity) hε
    fun D D' _ _ _ ↦ dpsgd_noisyClipped_l1_sensitivity_le D D' j b a hC

end DPSGDGradients

/-! ### Appendix G: Perturbation complexity comparison -/

section Complexity

/-- Macro-operation counts for primitive arithmetic, logic, and lookup operations
(`app:complexity`, `main.tex:1096-1126`). -/
@[ext] structure MacroOpCosts where
  /-- Cost of a single addition ($O_{\mathrm{ADD}}$). -/
  oAdd : ℕ
  /-- Cost of a single subtraction ($O_{\mathrm{SUB}}$). -/
  oSub : ℕ
  /-- Cost of a single multiplication ($O_{\mathrm{MUL}}$). -/
  oMul : ℕ
  /-- Cost of a single division ($O_{\mathrm{DIV}}$). -/
  oDiv : ℕ
  /-- Cost of a single logical NOT ($O_{\mathrm{NOT}}$). -/
  oNot : ℕ
  /-- Cost of a single logical AND ($O_{\mathrm{AND}}$). -/
  oAnd : ℕ
  /-- Cost of a single logical OR ($O_{\mathrm{OR}}$). -/
  oOr : ℕ
  /-- Cost of a hardware table-lookup exponential ($O_{\mathrm{exp}}$). -/
  oExp : ℕ

/-- AMD K7 macro-operation cost model (`main.tex:1096, 1126`). -/
def amdK7Costs : MacroOpCosts :=
  { oAdd := 1, oSub := 1, oMul := 3, oDiv := 32, oNot := 1, oAnd := 1, oOr := 1, oExp := 0 }

/-- Unfolding formula for `amdK7Costs`. -/
lemma amdK7Costs_def :
    amdK7Costs =
      { oAdd := 1, oSub := 1, oMul := 3, oDiv := 32,
        oNot := 1, oAnd := 1, oOr := 1, oExp := 0 } := by rfl

/-- Complexity $C_N$ of generating one pre-fetched noise sample (`main.tex:1101-1104`). -/
def noiseGenComplexity (c : MacroOpCosts) : ℕ :=
  2 * c.oAdd + 1 * c.oNot + 2 * c.oAnd + 1 * c.oOr

/-- Unfolding formula for `noiseGenComplexity`. -/
lemma noiseGenComplexity_def (c : MacroOpCosts) :
    noiseGenComplexity c = 2 * c.oAdd + 1 * c.oNot + 2 * c.oAnd + 1 * c.oOr := by rfl

/-- Per-user perturbation complexity $C_{\mathrm{SPOF}}(n, l)$ (`main.tex:1109-1115`). -/
def spofComplexity (c : MacroOpCosts) (n l : ℕ) : ℕ :=
  (2 * n * c.oAdd + 2 * n * noiseGenComplexity c) + (2 * n * c.oSub + n * c.oMul) +
    n * l * c.oAdd

/-- Unfolding formula for `spofComplexity`. -/
lemma spofComplexity_def (c : MacroOpCosts) (n l : ℕ) :
    spofComplexity c n l =
      (2 * n * c.oAdd + 2 * n * noiseGenComplexity c) + (2 * n * c.oSub + n * c.oMul) +
        n * l * c.oAdd := by rfl

/-- Complexity $C$ of evaluating a single gradient coordinate $A_{j,i}$ (`main.tex:1122-1131`). -/
def gradTermComplexity (c : MacroOpCosts) : ℕ :=
  c.oAdd + c.oSub + c.oDiv + c.oExp

/-- Unfolding formula for `gradTermComplexity`. -/
lemma gradTermComplexity_def (c : MacroOpCosts) :
    gradTermComplexity c = c.oAdd + c.oSub + c.oDiv + c.oExp := by rfl

/-- Per-user perturbation complexity $C_{\mathrm{DP-SGD}}(n)$ (`main.tex:1135-1143`). -/
def dpsgdComplexity (c : MacroOpCosts) (n : ℕ) : ℕ :=
  (n * c.oAdd + n * noiseGenComplexity c) + (n + 1) * c.oDiv + (n - 1) * c.oAdd +
    2 * n * c.oMul + 7 * (c.oAdd + c.oMul + c.oDiv) + n * gradTermComplexity c

/-- Unfolding formula for `dpsgdComplexity`. -/
lemma dpsgdComplexity_def (c : MacroOpCosts) (n : ℕ) :
    dpsgdComplexity c n =
      (n * c.oAdd + n * noiseGenComplexity c) + (n + 1) * c.oDiv + (n - 1) * c.oAdd +
        2 * n * c.oMul + 7 * (c.oAdd + c.oMul + c.oDiv) + n * gradTermComplexity c := by rfl

/-- Under `amdK7Costs`, noise generation complexity is $C_N = 6$ (`main.tex:1103`). -/
theorem noiseGenComplexity_eq : noiseGenComplexity amdK7Costs = 6 := by
  rw [noiseGenComplexity_def, amdK7Costs_def]
  rfl

/-- Under `amdK7Costs`, SPOF complexity is $C_{\mathrm{SPOF}}(n, l) = (19 + l)n$
(`main.tex:1114`). -/
theorem spofComplexity_eq (n l : ℕ) :
    spofComplexity amdK7Costs n l = (19 + l) * n := by
  rw [spofComplexity_def, noiseGenComplexity_eq, amdK7Costs_def]
  ring

/-- Under `amdK7Costs`, single gradient term complexity is $C = 34$ (`main.tex:1130`). -/
theorem gradTermComplexity_eq : gradTermComplexity amdK7Costs = 34 := by
  rw [gradTermComplexity_def, amdK7Costs_def]
  rfl

/-- Under `amdK7Costs` and $n \ge 1$, DP-SGD complexity is $C_{\mathrm{DP-SGD}}(n) = 80n + 283$
(`main.tex:1142`). -/
theorem dpsgdComplexity_eq {n : ℕ} (hn : 0 < n) :
    dpsgdComplexity amdK7Costs n = 80 * n + 283 := by
  rw [dpsgdComplexity_def, noiseGenComplexity_eq, gradTermComplexity_eq, amdK7Costs_def]
  dsimp only
  omega

/-- On the WBAN benchmark ($n = 14$, $l = 7$), $C_{\mathrm{SPOF}} = 364$,
$C_{\mathrm{DP-SGD}} = 1403$, and SPOF reduces perturbation complexity by more than $74\%$
(`main.tex:523`). -/
theorem wban_complexity_reduction_gt_74pct :
    spofComplexity amdK7Costs 14 7 = 364 ∧
      dpsgdComplexity amdK7Costs 14 = 1403 ∧
      ((dpsgdComplexity amdK7Costs 14 : ℝ) - spofComplexity amdK7Costs 14 7) /
        (dpsgdComplexity amdK7Costs 14 : ℝ) > 74 / 100 := by
  have h1 : spofComplexity amdK7Costs 14 7 = 364 := by
    rw [spofComplexity_eq]
  have h2 : dpsgdComplexity amdK7Costs 14 = 1403 := by
    rw [dpsgdComplexity_eq (by omega)]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Complexity

/-! ### Appendix H: Sensitivity bounds and errata -/

section SensitivityOptimization

/-- The $r$-th derivative ($r \in \{0, 1, 2\}$) of the $k$-th cross-entropy summand
($k \in \{1, 2\}$) with feature value $x$ evaluated at $a$ (`main.tex:1151-1157`). -/
noncomputable def spofTermDeriv (k : Fin 2) (r : Fin 3) (x a : ℝ) : ℝ :=
  match k, r with
  | 0, 0 => lossTerm₁ x a
  | 0, 1 => deriv (lossTerm₁ x) a
  | 0, 2 => deriv (deriv (lossTerm₁ x)) a
  | 1, 0 => lossTerm₂ x a
  | 1, 1 => deriv (lossTerm₂ x) a
  | 1, 2 => deriv (deriv (lossTerm₂ x)) a

/-- Unfolding formula for `spofTermDeriv`. -/
lemma spofTermDeriv_def (k : Fin 2) (r : Fin 3) (x a : ℝ) :
    spofTermDeriv k r x a =
      match k, r with
      | 0, 0 => lossTerm₁ x a
      | 0, 1 => deriv (lossTerm₁ x) a
      | 0, 2 => deriv (deriv (lossTerm₁ x)) a
      | 1, 0 => lossTerm₂ x a
      | 1, 1 => deriv (lossTerm₂ x) a
      | 1, 2 => deriv (deriv (lossTerm₂ x)) a := by rfl

/-- Sum of absolute 0th/1st/2nd loss derivatives at `(x, a)`:
$\sum_{k=1}^2 \sum_{r=0}^2 |f_k^{(r)}(x, a)|$ (`main.tex:1153-1157`). -/
noncomputable def spofCoordAbsSum (x a : ℝ) : ℝ :=
  ∑ k : Fin 2, ∑ r : Fin 3, |spofTermDeriv k r x a|

/-- Unfolding formula for `spofCoordAbsSum`. -/
lemma spofCoordAbsSum_def (x a : ℝ) :
    spofCoordAbsSum x a = ∑ k : Fin 2, ∑ r : Fin 3, |spofTermDeriv k r x a| := by rfl

/-- Closed-form expression of `spofCoordAbsSum x a` for $x \in [0, 1]$ matching
`main.tex:1157`. -/
theorem spofCoordAbsSum_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    spofCoordAbsSum x a =
      x * Real.log (1 + Real.exp (-a)) + x / (1 + Real.exp a) +
        x * Real.exp a / (1 + Real.exp a) ^ 2 + (1 - x) * Real.log (1 + Real.exp a) +
        (1 - x) / (1 + Real.exp (-a)) + (1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 := by
  rw [spofCoordAbsSum_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [spofTermDeriv_def, lossTerm₁_apply, lossTerm₂_apply,
    (hasDerivAt_lossTerm₁ x a).deriv, (hasDerivAt_lossTerm₂ x a).deriv,
    (hasDerivAt_deriv_lossTerm₁ x a).deriv, (hasDerivAt_deriv_lossTerm₂ x a).deriv]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hlog1 : 0 ≤ Real.log (1 + Real.exp (-a)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-a)])
  have hlog2 : 0 ≤ Real.log (1 + Real.exp a) :=
    Real.log_nonneg (by linarith [Real.exp_pos a])
  have ha1 : |x * Real.log (1 + Real.exp (-a))| = x * Real.log (1 + Real.exp (-a)) :=
    abs_of_nonneg (mul_nonneg hx0 hlog1)
  have ha2 : |-x / (1 + Real.exp a)| = x / (1 + Real.exp a) := by
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hx0 (by positivity))]
  have ha3 : |x * Real.exp a / (1 + Real.exp a) ^ 2| =
      x * Real.exp a / (1 + Real.exp a) ^ 2 :=
    abs_of_nonneg (div_nonneg (mul_nonneg hx0 (Real.exp_pos a).le) (by positivity))
  have ha4 : |(1 - x) * Real.log (1 + Real.exp a)| = (1 - x) * Real.log (1 + Real.exp a) :=
    abs_of_nonneg (mul_nonneg hx1 hlog2)
  have ha5 : |(1 - x) / (1 + Real.exp (-a))| = (1 - x) / (1 + Real.exp (-a)) :=
    abs_of_nonneg (div_nonneg hx1 (by positivity))
  have ha6 : |(1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2| =
      (1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 :=
    abs_of_nonneg (div_nonneg (mul_nonneg hx1 (Real.exp_pos (-a)).le) (by positivity))
  rw [ha1, ha2, ha3, ha4, ha5, ha6]
  ring

private lemma spofCoordAbsSum_le_max {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    spofCoordAbsSum y a ≤ max (spofCoordAbsSum 0 a) (spofCoordAbsSum 1 a) := by
  rw [spofCoordAbsSum_eq hy a,
    spofCoordAbsSum_eq ⟨le_rfl, zero_le_one⟩ a,
    spofCoordAbsSum_eq ⟨zero_le_one, le_rfl⟩ a]
  set A : ℝ := Real.log (1 + Real.exp (-a)) + 1 / (1 + Real.exp a) +
    Real.exp a / (1 + Real.exp a) ^ 2
  set B : ℝ := Real.log (1 + Real.exp a) + 1 / (1 + Real.exp (-a)) +
    Real.exp (-a) / (1 + Real.exp (-a)) ^ 2
  have hL : y * Real.log (1 + Real.exp (-a)) + y / (1 + Real.exp a) +
      y * Real.exp a / (1 + Real.exp a) ^ 2 + (1 - y) * Real.log (1 + Real.exp a) +
      (1 - y) / (1 + Real.exp (-a)) + (1 - y) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 =
      y * A + (1 - y) * B := by
    simp only [A, B]; ring
  have h0 : (0 : ℝ) * Real.log (1 + Real.exp (-a)) + 0 / (1 + Real.exp a) +
      0 * Real.exp a / (1 + Real.exp a) ^ 2 + (1 - 0) * Real.log (1 + Real.exp a) +
      (1 - 0) / (1 + Real.exp (-a)) + (1 - 0) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 =
      B := by
    simp only [B]; ring
  have h1 : (1 : ℝ) * Real.log (1 + Real.exp (-a)) + 1 / (1 + Real.exp a) +
      1 * Real.exp a / (1 + Real.exp a) ^ 2 + (1 - 1) * Real.log (1 + Real.exp a) +
      (1 - 1) / (1 + Real.exp (-a)) + (1 - 1) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 =
      A := by
    simp only [A]; ring
  rw [hL, h0, h1]
  rcases le_total A B with hAB | hBA
  · rw [max_eq_left hAB]
    nlinarith [hy.1, hy.2]
  · rw [max_eq_right hBA]
    nlinarith [hy.1, hy.2]

private lemma spofCoordAbsSum_bddAbove (a : ℝ) :
    BddAbove ((fun y ↦ spofCoordAbsSum y a) '' Set.Icc 0 1) := by
  refine ⟨max (spofCoordAbsSum 0 a) (spofCoordAbsSum 1 a), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact spofCoordAbsSum_le_max hy a

/-- Coordinate sensitivity bound for SPOF (`main.tex:1152-1157`):
$\sum_{k=1}^2 \sum_{r=0}^2 |f_k^{(r)}(x, a) - f_k^{(r)}(x', a)| \le
2 \sup_{y \in [0, 1]} \sum_{k=1}^2 \sum_{r=0}^2 |f_k^{(r)}(y, a)|$. -/
theorem spof_coord_sensitivity_bound {x x' : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx' : x' ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    ∑ k : Fin 2, ∑ r : Fin 3, |spofTermDeriv k r x a - spofTermDeriv k r x' a| ≤
      2 * sSup ((fun y ↦ spofCoordAbsSum y a) '' Set.Icc 0 1) := by
  have hbdd := spofCoordAbsSum_bddAbove a
  have hx_le : spofCoordAbsSum x a ≤ sSup ((fun y ↦ spofCoordAbsSum y a) '' Set.Icc 0 1) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hx'_le : spofCoordAbsSum x' a ≤ sSup ((fun y ↦ spofCoordAbsSum y a) '' Set.Icc 0 1) :=
    le_csSup hbdd ⟨x', hx', rfl⟩
  calc
    ∑ k : Fin 2, ∑ r : Fin 3, |spofTermDeriv k r x a - spofTermDeriv k r x' a|
      ≤ ∑ k : Fin 2, ∑ r : Fin 3, (|spofTermDeriv k r x a| + |spofTermDeriv k r x' a|) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦ abs_sub _ _
    _ = spofCoordAbsSum x a + spofCoordAbsSum x' a := by
        simp only [spofCoordAbsSum_def, Finset.sum_add_distrib]
    _ ≤ 2 * sSup ((fun y ↦ spofCoordAbsSum y a) '' Set.Icc 0 1) := by linarith

/-- Exact value of the SPOF coordinate sensitivity bound at $a = 0$: $2 \log 2 + \frac{3}{2}$. -/
theorem spof_coord_sensitivity_bound_zero :
    2 * sSup ((fun y ↦ spofCoordAbsSum y 0) '' Set.Icc 0 1) = 2 * Real.log 2 + 3 / 2 := by
  have hval : ∀ y ∈ Set.Icc (0 : ℝ) 1, spofCoordAbsSum y 0 = Real.log 2 + 3 / 4 := by
    intro y hy
    rw [spofCoordAbsSum_eq hy 0]
    simp only [neg_zero, Real.exp_zero]
    norm_num
    ring
  have hsup : sSup ((fun y ↦ spofCoordAbsSum y 0) '' Set.Icc 0 1) = Real.log 2 + 3 / 4 := by
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      rintro _ ⟨y, hy, rfl⟩
      exact (hval y hy).le
    · refine le_csSup (spofCoordAbsSum_bddAbove 0) ?_
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, hval 0 ⟨le_rfl, zero_le_one⟩⟩
  rw [hsup]
  ring

/-- Paper's simplified formula for $\Delta_{\mathrm{SPOF}}(i)$
(`main.tex:1160`). -/
noncomputable def paperAppHSpofFormula (a : ℝ) : ℝ :=
  Real.log (1 + Real.exp a) +
    2 * (Real.log (1 + Real.exp (-a)) / Real.log (1 + Real.exp a) +
      2 * Real.exp a / (1 + Real.exp a) ^ 2 + Real.exp a / (1 + Real.exp a))

/-- Unfolding formula for `paperAppHSpofFormula`. -/
lemma paperAppHSpofFormula_def (a : ℝ) :
    paperAppHSpofFormula a =
      Real.log (1 + Real.exp a) +
        2 * (Real.log (1 + Real.exp (-a)) / Real.log (1 + Real.exp a) +
          2 * Real.exp a / (1 + Real.exp a) ^ 2 + Real.exp a / (1 + Real.exp a)) := by rfl

/-- Erratum (`main.tex:1159-1160`): at $a = 0$, the paper's simplified formula evaluates to
$\log 2 + 4 \neq 2 \log 2 + \frac{3}{2}$, disagreeing with `spof_coord_sensitivity_bound_zero`. -/
theorem erratum_appH_spof_formula :
    paperAppHSpofFormula 0 = Real.log 2 + 4 ∧
      paperAppHSpofFormula 0 ≠ 2 * sSup ((fun y ↦ spofCoordAbsSum y 0) '' Set.Icc 0 1) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h0 : paperAppHSpofFormula 0 = Real.log 2 + 4 := by
    rw [paperAppHSpofFormula_def]
    simp only [neg_zero, Real.exp_zero]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, div_self hlog2_ne]
    ring
  refine ⟨h0, ?_⟩
  rw [h0, spof_coord_sensitivity_bound_zero]
  intro hEq
  have hlog2_eq : Real.log 2 = 5 / 2 := by linarith
  have hexp_lt : (7 / 2 : ℝ) < Real.exp (5 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  have hexp_eq : Real.exp (5 / 2) = 2 := by
    rw [← hlog2_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Exact unclipped coordinate sensitivity of DP-SGD over $x \in [0, 1]$ (`main.tex:1232`):
$2 \sup_{x \in [0, 1]} \left|\frac{e^a}{1 + e^a} - x\right| =
2 \max\left(\frac{e^a}{1 + e^a}, \frac{1}{1 + e^a}\right) \ge 1$. -/
theorem dpsgd_coord_unclipped_exact (a : ℝ) :
    2 * sSup ((fun x : ℝ ↦ |Real.exp a / (1 + Real.exp a) - x|) '' Set.Icc 0 1) =
        2 * max (Real.exp a / (1 + Real.exp a)) (1 / (1 + Real.exp a)) ∧
      1 ≤ 2 * max (Real.exp a / (1 + Real.exp a)) (1 / (1 + Real.exp a)) := by
  set p : ℝ := Real.exp a / (1 + Real.exp a)
  have hpos : 0 < 1 + Real.exp a := by positivity
  have h1sub : 1 - p = 1 / (1 + Real.exp a) := by
    simp only [p]
    field_simp [hpos.ne']
    ring
  have hp_nonneg : 0 ≤ p := div_nonneg (Real.exp_pos a).le hpos.le
  have h1p_nonneg : 0 ≤ 1 - p := by rw [h1sub]; positivity
  have hgreatest : IsGreatest ((fun x : ℝ ↦ |p - x|) '' Set.Icc 0 1) (max p (1 - p)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total p (1 - p) with h | h
      · rw [max_eq_right h]
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        dsimp only
        rw [abs_sub_comm, abs_of_nonneg h1p_nonneg]
      · rw [max_eq_left h]
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        dsimp only
        rw [sub_zero, abs_of_nonneg hp_nonneg]
    · rintro _ ⟨x, hx, rfl⟩
      exact abs_le.mpr
        ⟨by linarith [hx.2, le_max_right p (1 - p)], by linarith [hx.1, le_max_left p (1 - p)]⟩
  have hsup : sSup ((fun x : ℝ ↦ |p - x|) '' Set.Icc 0 1) = max p (1 - p) :=
    hgreatest.csSup_eq
  rw [hsup, ← h1sub]
  refine ⟨rfl, ?_⟩
  linarith [le_max_left p (1 - p), le_max_right p (1 - p)]

/-- Clipped coordinatewise bound $2C$ for DP-SGD (`main.tex:1280`). -/
theorem dpsgd_coord_clipped_le_2C {n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C)
    (x x' : Fin n → ℝ) (i : Fin n) :
    2 * |daClippedGrad a C x i| ≤ 2 * C ∧
      |daClippedGrad a C x i - daClippedGrad a C x' i| ≤ 2 * C := by
  have hx : |daClippedGrad a C x i| ≤ C :=
    (abs_apply_le_toLp_norm (daClippedGrad a C x) i).trans
      (by rw [daClippedGrad_def]; exact vec_clipped_norm_le (daGrad a x) hC)
  have hx' : |daClippedGrad a C x' i| ≤ C :=
    (abs_apply_le_toLp_norm (daClippedGrad a C x') i).trans
      (by rw [daClippedGrad_def]; exact vec_clipped_norm_le (daGrad a x') hC)
  refine ⟨by linarith, (abs_sub _ _).trans (by linarith)⟩

/-- Exact clipped-branch expression $2 \frac{|\nabla \hat{L}_{j,i}| C}{\|\nabla \hat{L}_j\|_2}$
when $\|\nabla \hat{L}_j\|_2 \ge C > 0$, bounded by $2C$ (`main.tex:1238, 1280`). -/
theorem dpsgd_coord_clipped_eq_of_norm_ge {n : ℕ} (a : ℝ) {C : ℝ} (hC : 0 < C)
    {x : Fin n → ℝ} (hnorm : C ≤ ‖WithLp.toLp 2 (daGrad a x)‖) (i : Fin n) :
    2 * |daClippedGrad a C x i| =
        2 * (|daGrad a x i| * C / ‖WithLp.toLp 2 (daGrad a x)‖) ∧
      2 * (|daGrad a x i| * C / ‖WithLp.toLp 2 (daGrad a x)‖) ≤ 2 * C := by
  have hpos : 0 < ‖WithLp.toLp 2 (daGrad a x)‖ := lt_of_lt_of_le hC hnorm
  have hge1 : 1 ≤ ‖WithLp.toLp 2 (daGrad a x)‖ / C := (one_le_div hC).mpr hnorm
  have heq : 2 * |daClippedGrad a C x i| =
      2 * (|daGrad a x i| * C / ‖WithLp.toLp 2 (daGrad a x)‖) := by
    rw [daClippedGrad_apply, max_eq_right hge1, abs_div, abs_of_pos (div_pos hpos hC)]
    field_simp [hpos.ne', hC.ne']
  have hle : |daGrad a x i| ≤ ‖WithLp.toLp 2 (daGrad a x)‖ :=
    abs_apply_le_toLp_norm (daGrad a x) i
  have hdiv : |daGrad a x i| * C / ‖WithLp.toLp 2 (daGrad a x)‖ ≤ C := by
    rw [div_le_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right hle hC.le).trans_eq (mul_comm _ _)
  exact ⟨heq, by linarith⟩

/-- Refutation of `main.tex:1233` for every $a < 0$: the claimed formula
$\frac{2e^a}{1 + e^a}$ is strictly smaller than the value $2\left|\frac{e^a}{1 + e^a} - 1\right|$
attained at $x = 1$. -/
theorem erratum_appH_dpsgd_neg_a_of_neg {a : ℝ} (ha : a < 0) :
    2 * Real.exp a / (1 + Real.exp a) < 2 * |Real.exp a / (1 + Real.exp a) - 1| := by
  have hexp_lt : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
  have hden : 0 < 1 + Real.exp a := by positivity
  have heq : |Real.exp a / (1 + Real.exp a) - 1| = 1 / (1 + Real.exp a) := by
    have hsub : Real.exp a / (1 + Real.exp a) - 1 = -(1 / (1 + Real.exp a)) := by
      field_simp [hden.ne']
      ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  rw [heq]
  have h1 : 2 * Real.exp a / (1 + Real.exp a) < 2 * (1 / (1 + Real.exp a)) := by
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hden]
    linarith
  exact h1

/-- Concrete refutation at $a = -1$ of `main.tex:1233`. -/
theorem erratum_appH_dpsgd_neg_a :
    2 * Real.exp (-1) / (1 + Real.exp (-1)) < 2 * |Real.exp (-1) / (1 + Real.exp (-1)) - 1| :=
  erratum_appH_dpsgd_neg_a_of_neg (by norm_num)

end SensitivityOptimization

end Papers.arxiv_2508_15523
