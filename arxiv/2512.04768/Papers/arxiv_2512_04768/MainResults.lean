module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.Defs
public import Papers.arxiv_2512_04768.AreaBounds
public import Papers.arxiv_2512_04768.AlgebraicOptimaBase
public import Papers.arxiv_2512_04768.AlgebraicOptimaThm21
public import Papers.arxiv_2512_04768.AlgebraicOptimaThm22
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Bohr–Rogosinski Theorems for Bounded Analytic Functions

This module formalizes Lemma A, Theorems C and D, and the main results of
Section 2 (Theorems 2.1 and 2.2, equality attainment, sharpness, errata witnesses, and joint
non-vacuity) from `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2512_04768.lemmaA_refinedBohrTail`,
  `Papers.arxiv_2512_04768.lemmaA_refinedBohrTail_two`: Liu–Liu–Ponnusamy refined Bohr tail
  inequality for all $N \ge 1$ and its $N = 2$ specialization.
- `Papers.arxiv_2512_04768.theorem_C`, `Papers.arxiv_2512_04768.theorem_C_sharp`,
  `Papers.arxiv_2512_04768.theorem_D`, `Papers.arxiv_2512_04768.theorem_D_sharp`: derivative
  Bohr–Rogosinski inequalities on $|z| \le r \le (\sqrt{17} - 3) / 4$ and sharpness of $r_0$.
- `Papers.arxiv_2512_04768.bohrRogosinskiAreaOp`,
  `Papers.arxiv_2512_04768.thm21_bohrRogosinski_area`,
  `Papers.arxiv_2512_04768.thm21_bohrRogosinski_area_eq`,
  `Papers.arxiv_2512_04768.thm21_bohrRogosinski_area_sharp`: Theorem 2.1 ($S_r / \pi$ quadratic
  area-augmented Bohr–Rogosinski inequality), extremal attainment at $(a_*, r_0)$, and sharpness.
- `Papers.arxiv_2512_04768.thm21_counterexample_unrestricted_radius`,
  `Papers.arxiv_2512_04768.thm21_printed_polyA2_strict`,
  `Papers.arxiv_2512_04768.thm21_rounded_18_0215_counterexample`: Theorem 2.1 errata witnesses.
- `Papers.arxiv_2512_04768.bohrRogosinskiPseudoAreaOp`,
  `Papers.arxiv_2512_04768.thm22_bohrRogosinski_pseudoArea`,
  `Papers.arxiv_2512_04768.thm22_bohrRogosinski_pseudoArea_eq`,
  `Papers.arxiv_2512_04768.thm22_bohrRogosinski_pseudoArea_sharp`,
  `Papers.arxiv_2512_04768.thm22_bohrRogosinski_pseudoArea_radius_sharp`,
  `Papers.arxiv_2512_04768.thm22_printed_psiTwoStar_strict`: Theorem 2.2 ($S_r / (\pi - S_r)$
  quadratic pseudo-area Bohr–Rogosinski inequality), attainment, sharpness, and printed typo
  witness.
- `Papers.arxiv_2512_04768.nonvacuity_bohrRogosinski_witness`: joint non-vacuity witness on
  `Complex.diskMoebiusSub (1 / 2)`.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1 (Theorems C and D): `theorem_C`, `theorem_C_sharp`, `theorem_D`, `theorem_D_sharp`.
- Section 2: `lemmaA_refinedBohrTail`, `lemmaA_refinedBohrTail_two`.
- Section 2: `bohrRogosinskiAreaOp`,
  `thm21_bohrRogosinski_area`, `thm21_bohrRogosinski_area_eq`,
  `thm21_bohrRogosinski_area_sharp`, `thm21_counterexample_unrestricted_radius`,
  `thm21_printed_polyA2_strict`, `thm21_rounded_18_0215_counterexample`.
- Section 2: `bohrRogosinskiPseudoAreaOp`,
  `thm22_bohrRogosinski_pseudoArea`, `thm22_bohrRogosinski_pseudoArea_eq`,
  `thm22_bohrRogosinski_pseudoArea_sharp`, `thm22_bohrRogosinski_pseudoArea_radius_sharp`,
  `thm22_printed_psiTwoStar_strict`.

## Formalization Notes

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), Section 2:

1. Theorem 2.1 omits the radius restriction $r \le (\sqrt{17} - 3) / 4$, and
   fails for every $r \in ((\sqrt{17} - 3) / 4, 1)$ (`thm21_counterexample_unrestricted_radius`).
2. Theorem 2.1 prints $(79457 - 1927\sqrt{17}) a^3$ for $(79457 - 19271\sqrt{17}) a^3$ in $A_2$,
   making the resulting weight negative and the operator strictly below $1$ whenever $|f(0)| < 1$
   (`thm21_printed_polyA2_strict`); the rounded constant $18.0215$ exceeds $\lambda$ and makes
   the operator strictly exceed $1$ at $(f_{a_*}, -r_0, r_0)$
   (`thm21_rounded_18_0215_counterexample`).
3. Theorem 2.2 prints $-32(-129741581 + 314668555\sqrt{17})t^2$
   for $-32(-1297411581 + 314668555\sqrt{17})t^2$ in $\Psi_2^*(t)$, yielding $\mu < 8$ and keeping
   the operator strictly below $1$ whenever $|f(0)| < 1$ (`thm22_printed_psiTwoStar_strict`).
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Private Möbius Evaluation and Boundary Helpers -/

private lemma coeff221_nonneg : 0 ≤ (221 - 43 * Real.sqrt 17) / 64 := by
  linarith [sqrt17_bounds.2]

private lemma norm_neg_ofReal_eq {r : ℝ} (hr : 0 ≤ r) : ‖-(r : ℂ)‖ = r := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma norm_diskMoebiusSub_neg_ofReal {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = (r + a) / (1 + r * a) := by
  have hden : 0 < 1 + a * r := by nlinarith
  rw [diskMoebiusSub_neg_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by linarith) hden.le), add_comm a r, mul_comm a r]

private lemma norm_deriv_diskMoebiusSub_neg_ofReal_mul {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 ≤ r) :
    ‖deriv (Complex.diskMoebiusSub a) (-(r : ℂ))‖ * r = r * (1 - a ^ 2) / (1 + a * r) ^ 2 := by
  have hden : 0 < 1 + a * r := by nlinarith
  rw [deriv_diskMoebiusSub_neg_ofReal hden.ne', norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)), div_mul_eq_mul_div,
    mul_comm _ r]

private lemma refinedQuadTerm_zero_right (f : ℂ → ℂ) : refinedQuadTerm f 0 = 0 := by
  rw [refinedQuadTerm_def, normSqSubConst_def]
  have h0 : (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * (0 : ℝ) ^ (2 * (n + 1))) =
      fun _ ↦ 0 := funext fun n ↦ by rw [zero_pow (by omega), mul_zero]
  rw [h0, tsum_zero, mul_zero]

private lemma diskDirichletArea_zero_right {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    Complex.diskDirichletArea f 0 = 0 := by
  have hle := IsDiskSchur.diskDirichletArea_div_pi_le hf le_rfl
    (bohrRogosinskiSharpRadius_pos.le.trans bohrRogosinskiSharpRadius_lt_inv_sqrt_two.le)
  have hnn : 0 ≤ Complex.diskDirichletArea f 0 / Real.pi :=
    div_nonneg (Complex.diskDirichletArea_nonneg f 0) Real.pi_pos.le
  have h0 : Complex.diskDirichletArea f 0 / Real.pi = 0 := by
    nlinarith [show (0 : ℝ) ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * 0 ^ 2) ^ 2 = 0 by ring]
  exact (div_eq_zero_iff.mp h0).resolve_right Real.pi_pos.ne'

private lemma pseudoAreaRatio_zero_right {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    pseudoAreaRatio f 0 = 0 := by
  rw [pseudoAreaRatio_def, diskDirichletArea_zero_right hf, zero_div]

/-! ### Lemma A and Theorems C and D -/

/-- **Lemma A (`\label{lem-44.1}`, Liu–Liu–Ponnusamy refined Bohr tail inequality)**: for every
`f` in `Complex.IsDiskSchur`, every `1 ≤ N`, and every `r ∈ [0, 1)`,
$B_N(f, r) + \mathrm{sgn}(t) \sum_{n=1}^t |a_n|^2 \frac{r^N}{1 - r} +
(\frac{1}{1 + |a_0|} + \frac{r}{1 - r}) \sum_{n=t+1}^\infty |a_n|^2 r^{2n} \le
\frac{(1 - |a_0|^2) r^N}{1 - r}$, where $t = \lfloor (N - 1) / 2 \rfloor$. -/
theorem lemmaA_refinedBohrTail {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {N : ℕ}
    (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    bohrTail f N r +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2),
          ‖Complex.taylorCoeffZero f n‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + (N - 1) / 2 + 1)‖ ^ 2 *
          r ^ (2 * (n + (N - 1) / 2 + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * r ^ N / (1 - r) := by
  simpa only [bohrTail_def, Complex.taylorCoeffZero_zero] using
    hf.refined_bohr_tail_sign_le hN hr

/-- Specialization of `lemmaA_refinedBohrTail` to `N = 2`:
$B_2(f, r) + A(f_0, r) \le (1 - |a_0|^2) r^2 / (1 - r)$ for `f` in `Complex.IsDiskSchur` and
`r ∈ [0, 1)`. -/
theorem lemmaA_refinedBohrTail_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    bohrTail f 2 r + refinedQuadTerm f r ≤ (1 - ‖f 0‖ ^ 2) * r ^ 2 / (1 - r) := by
  simpa only [bohrTail_def, refinedQuadTerm_def, normSqSubConst_def,
    Complex.taylorCoeffZero_zero] using hf.refined_bohr_tail_two_le hr

/-- **Theorem D (Liu–Liu–Ponnusamy)**: for every `f` in `Complex.IsDiskSchur`, `‖z‖ ≤ r`, and
`r ≤ bohrRogosinskiSharpRadius`, $|f(z)| + |f'(z)| r + B_2(f, r) + A(f_0, r) \le 1$. -/
theorem theorem_D {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiSharpRadius) :
    ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
  have h1 := IsDiskSchur.norm_add_norm_deriv_mul_le hf hz
    (hr.trans bohrRogosinskiSharpRadius_lt_sqrt_two_sub_one.le)
  have h2 := lemmaA_refinedBohrTail_two hf ⟨hr0, hr1⟩
  have hmaj : bohrRogosinskiDerivMajorant ‖f 0‖ r ≤ 1 :=
    bohrRogosinskiDerivMajorant_le_one ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩
      ⟨hr0, hr⟩
  rw [bohrRogosinskiDerivMajorant_def] at hmaj
  linarith

/-- **Theorem C (Liu–Shang–Xu)**: for every `f` in `Complex.IsDiskSchur`, `‖z‖ ≤ r`, and
`r ≤ bohrRogosinskiSharpRadius`, $|f(z)| + |f'(z)| r + B_2(f, r) \le 1$. -/
theorem theorem_C {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiSharpRadius) :
    ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
  have hD := theorem_D hf hz hr
  linarith [refinedQuadTerm_nonneg f hr0 hr1]

/-- **Sharpness of `bohrRogosinskiSharpRadius` in Theorem C**: for every
`r ∈ (bohrRogosinskiSharpRadius, 1)`, there exist `f` in `Complex.IsDiskSchur` and `z` with
`‖z‖ = r` for which $|f(z)| + |f'(z)| r + B_2(f, r) > 1$. -/
theorem theorem_C_sharp {r : ℝ} (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r := by
  obtain ⟨a, ha, hgt⟩ := one_lt_bohrRogosinskiDerivNoQuadMajorant_of_gt hr0 hr1
  have hr_nn : 0 ≤ r := (bohrRogosinskiSharpRadius_pos.trans hr0).le
  refine ⟨Complex.diskMoebiusSub a, -(r : ℂ),
    Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩, norm_neg_ofReal_eq hr_nn, ?_⟩
  rw [norm_diskMoebiusSub_neg_ofReal ha.1 hr_nn,
    norm_deriv_diskMoebiusSub_neg_ofReal_mul ha.1 ha.2.le hr_nn,
    bohrTail_diskMoebiusSub ha ⟨hr_nn, hr1⟩ (by decide)]
  simpa [bohrRogosinskiDerivNoQuadMajorant_def, mul_comm a (1 - a ^ 2)] using hgt

/-- **Sharpness of `bohrRogosinskiSharpRadius` in Theorem D**: for every
`r ∈ (bohrRogosinskiSharpRadius, 1)`, there exist `f` in `Complex.IsDiskSchur` and `z` with
`‖z‖ = r` for which $|f(z)| + |f'(z)| r + B_2(f, r) + A(f_0, r) > 1$. -/
theorem theorem_D_sharp {r : ℝ} (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧ ‖z‖ = r ∧
      1 < ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r := by
  obtain ⟨f, z, hf, hz, hgt⟩ := theorem_C_sharp hr0 hr1
  have hr_nn : 0 ≤ r := (bohrRogosinskiSharpRadius_pos.trans hr0).le
  exact ⟨f, z, hf, hz, by linarith [refinedQuadTerm_nonneg f hr_nn hr1]⟩

/-! ### Theorem 2.1 and Errata Witnesses -/

/-- The area-augmented Bohr–Rogosinski operator
$\mathcal{A}_f(z, r, \lambda) = |f(z)| + |f'(z)| r + B_2(f, r) + A(f_0, r) +
\frac{221 - 43\sqrt{17}}{64} (S_r / \pi) + \lambda (S_r / \pi)^2$. -/
noncomputable def bohrRogosinskiAreaOp (f : ℂ → ℂ) (z : ℂ) (r lam : ℝ) : ℝ :=
  ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
    ((221 - 43 * Real.sqrt 17) / 64) * (Complex.diskDirichletArea f r / Real.pi) +
    lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2

/-- Function-level definitional formula for `bohrRogosinskiAreaOp`. -/
theorem bohrRogosinskiAreaOp_def :
    bohrRogosinskiAreaOp = fun (f : ℂ → ℂ) (z : ℂ) (r lam : ℝ) ↦
      ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
        ((221 - 43 * Real.sqrt 17) / 64) * (Complex.diskDirichletArea f r / Real.pi) +
        lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `bohrRogosinskiAreaOp`. -/
@[simp, grind =]
theorem bohrRogosinskiAreaOp_apply (f : ℂ → ℂ) (z : ℂ) (r lam : ℝ) :
    bohrRogosinskiAreaOp f z r lam =
      ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
        ((221 - 43 * Real.sqrt 17) / 64) * (Complex.diskDirichletArea f r / Real.pi) +
        lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 := by
  rfl

private lemma bohrRogosinskiAreaOp_diskMoebiusSub {a r : ℝ} (ha : a ∈ Ico 0 1)
    (hr : r ∈ Ico 0 1) (lam : ℝ) :
    bohrRogosinskiAreaOp (Complex.diskMoebiusSub a) (-(r : ℂ)) r lam = areaMajorant lam a r := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [bohrRogosinskiAreaOp_apply, areaMajorant_def, add_assoc _ (bohrTail _ 2 r),
    bohrTail_two_add_refinedQuadTerm_diskMoebiusSub ha hr,
    norm_diskMoebiusSub_neg_ofReal ha.1 hr.1,
    norm_deriv_diskMoebiusSub_neg_ofReal_mul ha.1 ha.2.le hr.1,
    diskDirichletArea_diskMoebiusSub_div_pi ha_abs hr.1 hr.2]

private lemma bohrRogosinskiAreaOp_le_areaMajorant {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {z : ℂ} {r lam : ℝ} (hlam : 0 ≤ lam) (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiSharpRadius) :
    bohrRogosinskiAreaOp f z r lam ≤ areaMajorant lam ‖f 0‖ r := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
  have h1 := IsDiskSchur.norm_add_norm_deriv_mul_le hf hz
    (hr.trans bohrRogosinskiSharpRadius_lt_sqrt_two_sub_one.le)
  have h2 := lemmaA_refinedBohrTail_two hf ⟨hr0, hr1⟩
  have h3 := IsDiskSchur.diskDirichletArea_div_pi_le hf hr0
    (hr.trans bohrRogosinskiSharpRadius_lt_inv_sqrt_two.le)
  have hS_nn : 0 ≤ Complex.diskDirichletArea f r / Real.pi :=
    div_nonneg (Complex.diskDirichletArea_nonneg f r) Real.pi_pos.le
  have hS_sq := pow_le_pow_left₀ hS_nn h3 2
  have hlin := mul_le_mul_of_nonneg_left h3 coeff221_nonneg
  have hquad := mul_le_mul_of_nonneg_left hS_sq hlam
  rw [bohrRogosinskiAreaOp_apply, areaMajorant_def]
  linarith

/-- **Theorem 2.1**: for every `f` in `Complex.IsDiskSchur`, `‖z‖ ≤ r`, and
`r ≤ bohrRogosinskiSharpRadius`, `bohrRogosinskiAreaOp f z r bohrRogosinskiAreaLambda ≤ 1`. -/
theorem thm21_bohrRogosinski_area {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiSharpRadius) :
    bohrRogosinskiAreaOp f z r bohrRogosinskiAreaLambda ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  exact (bohrRogosinskiAreaOp_le_areaMajorant hf bohrRogosinskiAreaLambda_pos.le hz hr).trans
    (areaMajorant_le_one ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩ ⟨hr0, hr⟩)

/-- **Equality attainment in Theorem 2.1**: on `Complex.diskMoebiusSub bohrRogosinskiAreaRoot` at
`z = -(bohrRogosinskiSharpRadius : ℂ)` and `r = bohrRogosinskiSharpRadius`,
`bohrRogosinskiAreaOp` attains `1`. -/
theorem thm21_bohrRogosinski_area_eq :
    let a := bohrRogosinskiAreaRoot
    let r0 := bohrRogosinskiSharpRadius
    Complex.IsDiskSchur (Complex.diskMoebiusSub a) ∧
      ‖-(r0 : ℂ)‖ = r0 ∧
      bohrRogosinskiAreaOp (Complex.diskMoebiusSub a) (-(r0 : ℂ)) r0
        bohrRogosinskiAreaLambda = 1 := by
  have ha := bohrRogosinskiAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  refine ⟨Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr0.le, ?_⟩
  rw [bohrRogosinskiAreaOp_diskMoebiusSub ⟨ha.1.le, ha.2⟩
    ⟨hr0.le, bohrRogosinskiSharpRadius_lt_one⟩]
  exact areaMajorant_bohrRogosinskiAreaRoot_eq_one

/-- **Sharpness of `bohrRogosinskiAreaLambda` in Theorem 2.1**: for any
`lam' > bohrRogosinskiAreaLambda`, `bohrRogosinskiAreaOp` strictly exceeds `1` on
`Complex.diskMoebiusSub bohrRogosinskiAreaRoot` at `r = bohrRogosinskiSharpRadius`. -/
theorem thm21_bohrRogosinski_area_sharp {lam' : ℝ}
    (hlam : bohrRogosinskiAreaLambda < lam') :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧
      ‖z‖ = bohrRogosinskiSharpRadius ∧
      1 < bohrRogosinskiAreaOp f z bohrRogosinskiSharpRadius lam' := by
  have ha := bohrRogosinskiAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  refine ⟨Complex.diskMoebiusSub bohrRogosinskiAreaRoot, -(bohrRogosinskiSharpRadius : ℂ),
    Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr0.le, ?_⟩
  rw [bohrRogosinskiAreaOp_diskMoebiusSub ⟨ha.1.le, ha.2⟩
    ⟨hr0.le, bohrRogosinskiSharpRadius_lt_one⟩]
  exact one_lt_areaMajorant_bohrRogosinskiAreaRoot_of_gt hlam

/-- **Erratum 1 for Theorem 2.1 (unrestricted radius)**: because `\label{th-3.2}` omits the radius
condition $r \le (\sqrt{17} - 3) / 4$, the inequality fails for every
$r \in ((\sqrt{17} - 3) / 4, 1)$. -/
theorem thm21_counterexample_unrestricted_radius {r : ℝ}
    (hr : r ∈ Ioo bohrRogosinskiSharpRadius 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧ ‖z‖ = r ∧
      1 < bohrRogosinskiAreaOp f z r bohrRogosinskiAreaLambda := by
  obtain ⟨f, z, hf, hz, hC⟩ := theorem_C_sharp hr.1 hr.2
  have hr_nn : 0 ≤ r := (bohrRogosinskiSharpRadius_pos.trans hr.1).le
  have hQ : 0 ≤ refinedQuadTerm f r := refinedQuadTerm_nonneg f hr_nn hr.2
  have hS : 0 ≤ Complex.diskDirichletArea f r / Real.pi :=
    div_nonneg (Complex.diskDirichletArea_nonneg f r) Real.pi_pos.le
  have hL : 0 ≤ ((221 - 43 * Real.sqrt 17) / 64) * (Complex.diskDirichletArea f r / Real.pi) :=
    mul_nonneg coeff221_nonneg hS
  have hM : 0 ≤ bohrRogosinskiAreaLambda * (Complex.diskDirichletArea f r / Real.pi) ^ 2 :=
    mul_nonneg bohrRogosinskiAreaLambda_pos.le (sq_nonneg _)
  refine ⟨f, z, hf, hz, ?_⟩
  rw [bohrRogosinskiAreaOp_apply]
  linarith

/-- **Erratum 2 for Theorem 2.1 (printed `polyA2Printed` cubic typo)**: the printed denominator
$(79457 - 1927\sqrt{17}) a^3$ yields a negative weight `lamPr`, so `bohrRogosinskiAreaOp` stays
strictly below `1` for every `f` in `Complex.IsDiskSchur` with `‖f 0‖ < 1` (and in particular on
`Complex.diskMoebiusSub a` for all `a ∈ [0, 1)`), never attaining equality `1`. -/
theorem thm21_printed_polyA2_strict :
    let lamPr :=
      polyA1 bohrRogosinskiAreaRoot /
        (128 * (1 + bohrRogosinskiAreaRoot) ^ 3 * polyA2Printed bohrRogosinskiAreaRoot)
    lamPr < 0 ∧
      (∀ {f : ℂ → ℂ} {z : ℂ} {r : ℝ}, Complex.IsDiskSchur f → ‖f 0‖ < 1 →
        ‖z‖ ≤ r → r ≤ bohrRogosinskiSharpRadius →
        bohrRogosinskiAreaOp f z r lamPr < 1) ∧
      (∀ {a r : ℝ}, a ∈ Ico 0 1 → r ∈ Icc 0 bohrRogosinskiSharpRadius →
        bohrRogosinskiAreaOp (Complex.diskMoebiusSub a) (-(r : ℂ)) r lamPr < 1) := by
  intro lamPr
  have hneg : lamPr < 0 := printed_lambda_lt_zero
  refine ⟨hneg, ?_, ?_⟩
  · intro f z r hf hf0 hz hr
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have hz0 : z = 0 := norm_le_zero_iff.mp hz
      rw [bohrRogosinskiAreaOp_apply, hz0, mul_zero, add_zero, bohrTail_zero_right f (by decide),
        add_zero, refinedQuadTerm_zero_right, add_zero, diskDirichletArea_zero_right hf, zero_div,
        mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact hf0
    · have hle_zero : bohrRogosinskiAreaOp f z r lamPr ≤ bohrRogosinskiAreaOp f z r 0 := by
        rw [bohrRogosinskiAreaOp_apply, bohrRogosinskiAreaOp_apply]
        nlinarith [sq_nonneg (Complex.diskDirichletArea f r / Real.pi)]
      have hmaj0 := bohrRogosinskiAreaOp_le_areaMajorant hf le_rfl hz hr
      have ha_nn : 0 ≤ ‖f 0‖ := norm_nonneg _
      have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
      have hy_pos : 0 < (r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r ^ 2) ^ 2) ^ 2 := by
        have h1a2 : 0 < 1 - ‖f 0‖ ^ 2 := by nlinarith
        have ha2 : ‖f 0‖ ^ 2 < 1 := by nlinarith
        have h1a2r2 : 0 < 1 - ‖f 0‖ ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
        positivity
      have hmaj_lt : areaMajorant 0 ‖f 0‖ r < areaMajorant bohrRogosinskiAreaLambda ‖f 0‖ r := by
        rw [areaMajorant_def, areaMajorant_def]
        nlinarith [bohrRogosinskiAreaLambda_pos]
      exact (hle_zero.trans hmaj0).trans_lt
        (hmaj_lt.trans_le (areaMajorant_le_one ⟨ha_nn, hf0.le⟩ ⟨hr0, hr⟩))
  · intro a r ha hr
    rw [bohrRogosinskiAreaOp_diskMoebiusSub ha
      ⟨hr.1, hr.2.trans_lt bohrRogosinskiSharpRadius_lt_one⟩]
    exact areaMajorant_printed_lt_one ha hr

/-- **Erratum 3 for Theorem 2.1 (rounded weight `18.0215`)**: because
`bohrRogosinskiAreaLambda < 18.0215`, the rounded constant `18.0215` makes `bohrRogosinskiAreaOp`
strictly exceed `1` on `Complex.diskMoebiusSub bohrRogosinskiAreaRoot` at
`z = -(bohrRogosinskiSharpRadius : ℂ)` and `r = bohrRogosinskiSharpRadius`. -/
theorem thm21_rounded_18_0215_counterexample :
    let a := bohrRogosinskiAreaRoot
    let r0 := bohrRogosinskiSharpRadius
    Complex.IsDiskSchur (Complex.diskMoebiusSub a) ∧
      ‖-(r0 : ℂ)‖ = r0 ∧
      1 < bohrRogosinskiAreaOp (Complex.diskMoebiusSub a) (-(r0 : ℂ)) r0 18.0215 := by
  have ha := bohrRogosinskiAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  refine ⟨Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr0.le, ?_⟩
  rw [bohrRogosinskiAreaOp_diskMoebiusSub ⟨ha.1.le, ha.2⟩
    ⟨hr0.le, bohrRogosinskiSharpRadius_lt_one⟩]
  exact areaMajorant_rounded_18_0215_gt_one

/-! ### Theorem 2.2 and Erratum Witness -/

/-- The pseudo-area-augmented Bohr–Rogosinski operator
$\mathcal{J}_f(z, r, \mu) = |f(z)| + |f'(z)| r + B_2(f, r) + A(f_0, r) +
\frac{221 - 43\sqrt{17}}{64} \frac{S_r}{\pi - S_r} + \mu \left(\frac{S_r}{\pi - S_r}\right)^2$. -/
noncomputable def bohrRogosinskiPseudoAreaOp (f : ℂ → ℂ) (z : ℂ) (r mu : ℝ) : ℝ :=
  ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
    ((221 - 43 * Real.sqrt 17) / 64) * pseudoAreaRatio f r +
    mu * (pseudoAreaRatio f r) ^ 2

/-- Function-level definitional formula for `bohrRogosinskiPseudoAreaOp`. -/
theorem bohrRogosinskiPseudoAreaOp_def :
    bohrRogosinskiPseudoAreaOp = fun (f : ℂ → ℂ) (z : ℂ) (r mu : ℝ) ↦
      ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
        ((221 - 43 * Real.sqrt 17) / 64) * pseudoAreaRatio f r +
        mu * (pseudoAreaRatio f r) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `bohrRogosinskiPseudoAreaOp`. -/
@[simp, grind =]
theorem bohrRogosinskiPseudoAreaOp_apply (f : ℂ → ℂ) (z : ℂ) (r mu : ℝ) :
    bohrRogosinskiPseudoAreaOp f z r mu =
      ‖f z‖ + ‖deriv f z‖ * r + bohrTail f 2 r + refinedQuadTerm f r +
        ((221 - 43 * Real.sqrt 17) / 64) * pseudoAreaRatio f r +
        mu * (pseudoAreaRatio f r) ^ 2 := by
  rfl

private lemma bohrRogosinskiPseudoAreaOp_diskMoebiusSub {a r : ℝ} (ha : a ∈ Ico 0 1)
    (hr : r ∈ Ico 0 1) (mu : ℝ) :
    bohrRogosinskiPseudoAreaOp (Complex.diskMoebiusSub a) (-(r : ℂ)) r mu =
      pseudoAreaMajorant mu a r := by
  rw [bohrRogosinskiPseudoAreaOp_apply, pseudoAreaMajorant_def, add_assoc _ (bohrTail _ 2 r),
    bohrTail_two_add_refinedQuadTerm_diskMoebiusSub ha hr,
    norm_diskMoebiusSub_neg_ofReal ha.1 hr.1,
    norm_deriv_diskMoebiusSub_neg_ofReal_mul ha.1 ha.2.le hr.1,
    pseudoAreaRatio_diskMoebiusSub ha hr]

private lemma bohrRogosinskiPseudoAreaOp_le_pseudoAreaMajorant {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) {z : ℂ} {r mu : ℝ} (hmu : 0 ≤ mu) (hz : ‖z‖ ≤ r)
    (hr : r ≤ bohrRogosinskiSharpRadius) :
    bohrRogosinskiPseudoAreaOp f z r mu ≤ pseudoAreaMajorant mu ‖f 0‖ r := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
  have hr_inv : r ≤ 1 / Real.sqrt 2 := hr.trans bohrRogosinskiSharpRadius_lt_inv_sqrt_two.le
  have h1 := IsDiskSchur.norm_add_norm_deriv_mul_le hf hz
    (hr.trans bohrRogosinskiSharpRadius_lt_sqrt_two_sub_one.le)
  have h2 := lemmaA_refinedBohrTail_two hf ⟨hr0, hr1⟩
  have h3 := IsDiskSchur.pseudoAreaRatio_le hf hr0 hr_inv
  have hp_nn : 0 ≤ pseudoAreaRatio f r :=
    pseudoAreaRatio_nonneg_of_lt_pi f (IsDiskSchur.diskDirichletArea_lt_pi hf hr0 hr_inv)
  have hp_sq := pow_le_pow_left₀ hp_nn h3 2
  have hlin := mul_le_mul_of_nonneg_left h3 coeff221_nonneg
  have hquad := mul_le_mul_of_nonneg_left hp_sq hmu
  rw [bohrRogosinskiPseudoAreaOp_apply, pseudoAreaMajorant_def]
  linarith

/-- **Theorem 2.2**: for every `f` in `Complex.IsDiskSchur`, `‖z‖ ≤ r`, and
`r ≤ bohrRogosinskiSharpRadius`,
`bohrRogosinskiPseudoAreaOp f z r bohrRogosinskiPseudoAreaMu ≤ 1`. -/
theorem thm22_bohrRogosinski_pseudoArea {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {z : ℂ}
    {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ bohrRogosinskiSharpRadius) :
    bohrRogosinskiPseudoAreaOp f z r bohrRogosinskiPseudoAreaMu ≤ 1 := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  exact (bohrRogosinskiPseudoAreaOp_le_pseudoAreaMajorant hf
    bohrRogosinskiPseudoAreaMu_pos.le hz hr).trans
    (pseudoAreaMajorant_le_one ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩ ⟨hr0, hr⟩)

/-- **Equality attainment in Theorem 2.2**: on
`Complex.diskMoebiusSub bohrRogosinskiPseudoAreaRoot` at `z = -(bohrRogosinskiSharpRadius : ℂ)`
and `r = bohrRogosinskiSharpRadius`, `bohrRogosinskiPseudoAreaOp` attains `1`. -/
theorem thm22_bohrRogosinski_pseudoArea_eq :
    let a := bohrRogosinskiPseudoAreaRoot
    let r0 := bohrRogosinskiSharpRadius
    Complex.IsDiskSchur (Complex.diskMoebiusSub a) ∧
      ‖-(r0 : ℂ)‖ = r0 ∧
      bohrRogosinskiPseudoAreaOp (Complex.diskMoebiusSub a) (-(r0 : ℂ)) r0
        bohrRogosinskiPseudoAreaMu = 1 := by
  have ha := bohrRogosinskiPseudoAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  refine ⟨Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr0.le, ?_⟩
  rw [bohrRogosinskiPseudoAreaOp_diskMoebiusSub ⟨ha.1.le, ha.2⟩
    ⟨hr0.le, bohrRogosinskiSharpRadius_lt_one⟩]
  exact pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_eq_one

/-- **Sharpness of `bohrRogosinskiPseudoAreaMu` in Theorem 2.2**: for any
`mu' > bohrRogosinskiPseudoAreaMu`, `bohrRogosinskiPseudoAreaOp` strictly exceeds `1` on
`Complex.diskMoebiusSub bohrRogosinskiPseudoAreaRoot` at `r = bohrRogosinskiSharpRadius`. -/
theorem thm22_bohrRogosinski_pseudoArea_sharp {mu' : ℝ}
    (hmu : bohrRogosinskiPseudoAreaMu < mu') :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧
      ‖z‖ = bohrRogosinskiSharpRadius ∧
      1 < bohrRogosinskiPseudoAreaOp f z bohrRogosinskiSharpRadius mu' := by
  have ha := bohrRogosinskiPseudoAreaRoot_mem_Ioo
  have hr0 := bohrRogosinskiSharpRadius_pos
  refine ⟨Complex.diskMoebiusSub bohrRogosinskiPseudoAreaRoot, -(bohrRogosinskiSharpRadius : ℂ),
    Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr0.le, ?_⟩
  rw [bohrRogosinskiPseudoAreaOp_diskMoebiusSub ⟨ha.1.le, ha.2⟩
    ⟨hr0.le, bohrRogosinskiSharpRadius_lt_one⟩]
  exact one_lt_pseudoAreaMajorant_bohrRogosinskiPseudoAreaRoot_of_gt hmu

/-- **Sharpness of `bohrRogosinskiSharpRadius` in Theorem 2.2**: for every
`r ∈ (bohrRogosinskiSharpRadius, 1)`, there exist `f` in `Complex.IsDiskSchur` and `z` with
`‖z‖ = r` and `Complex.diskDirichletArea f r < Real.pi` such that
`bohrRogosinskiPseudoAreaOp f z r bohrRogosinskiPseudoAreaMu > 1`. -/
theorem thm22_bohrRogosinski_pseudoArea_radius_sharp {r : ℝ}
    (hr : r ∈ Ioo bohrRogosinskiSharpRadius 1) :
    ∃ f : ℂ → ℂ, ∃ z : ℂ, Complex.IsDiskSchur f ∧ ‖z‖ = r ∧
      Complex.diskDirichletArea f r < Real.pi ∧
      1 < bohrRogosinskiPseudoAreaOp f z r bohrRogosinskiPseudoAreaMu := by
  obtain ⟨a, ha, hC⟩ := one_lt_bohrRogosinskiDerivNoQuadMajorant_of_gt hr.1 hr.2
  have hr_nn : 0 ≤ r := (bohrRogosinskiSharpRadius_pos.trans hr.1).le
  have hlt_pi := diskDirichletArea_diskMoebiusSub_lt_pi ha ⟨hr_nn, hr.2⟩
  have hQ : 0 ≤ refinedQuadTerm (Complex.diskMoebiusSub a) r :=
    refinedQuadTerm_nonneg _ hr_nn hr.2
  have hp : 0 ≤ pseudoAreaRatio (Complex.diskMoebiusSub a) r :=
    pseudoAreaRatio_nonneg_of_lt_pi _ hlt_pi
  have hL : 0 ≤ ((221 - 43 * Real.sqrt 17) / 64) *
      pseudoAreaRatio (Complex.diskMoebiusSub a) r := mul_nonneg coeff221_nonneg hp
  have hM : 0 ≤ bohrRogosinskiPseudoAreaMu *
      (pseudoAreaRatio (Complex.diskMoebiusSub a) r) ^ 2 :=
    mul_nonneg bohrRogosinskiPseudoAreaMu_pos.le (sq_nonneg _)
  refine ⟨Complex.diskMoebiusSub a, -(r : ℂ),
    Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩,
    norm_neg_ofReal_eq hr_nn, hlt_pi, ?_⟩
  rw [bohrRogosinskiPseudoAreaOp_apply, norm_diskMoebiusSub_neg_ofReal ha.1 hr_nn,
    norm_deriv_diskMoebiusSub_neg_ofReal_mul ha.1 ha.2.le hr_nn,
    bohrTail_diskMoebiusSub ha ⟨hr_nn, hr.2⟩ (by decide),
    show (1 - a ^ 2) * a ^ (2 - 1) = a * (1 - a ^ 2) by ring]
  rw [bohrRogosinskiDerivNoQuadMajorant_def] at hC
  linarith

/-- **Erratum for Theorem 2.2 (printed `psiTwoStarPrinted` quadratic typo)**: the printed $t^2$
coefficient in `\label{e-3.2}` produces a weight `muPr < 8`, so `bohrRogosinskiPseudoAreaOp`
stays strictly below `1` for every `f` in `Complex.IsDiskSchur` with `‖f 0‖ < 1` (and in
particular on `Complex.diskMoebiusSub a` for all `a ∈ [0, 1)`), never attaining equality `1`. -/
theorem thm22_printed_psiTwoStar_strict :
    let muPr :=
      polyE1 bohrRogosinskiPseudoAreaRootPrinted /
        (128 * (1 + bohrRogosinskiPseudoAreaRootPrinted) ^ 3 *
          polyE2 bohrRogosinskiPseudoAreaRootPrinted)
    muPr < 8 ∧
      (∀ {f : ℂ → ℂ} {z : ℂ} {r : ℝ}, Complex.IsDiskSchur f → ‖f 0‖ < 1 →
        ‖z‖ ≤ r → r ≤ bohrRogosinskiSharpRadius →
        bohrRogosinskiPseudoAreaOp f z r muPr < 1) ∧
      (∀ {a r : ℝ}, a ∈ Ico 0 1 → r ∈ Icc 0 bohrRogosinskiSharpRadius →
        bohrRogosinskiPseudoAreaOp (Complex.diskMoebiusSub a) (-(r : ℂ)) r muPr < 1) := by
  intro muPr
  have hlt8 : muPr < 8 := printed_mu_lt_eight
  refine ⟨hlt8, ?_, ?_⟩
  · intro f z r hf hf0 hz hr
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have hz0 : z = 0 := norm_le_zero_iff.mp hz
      rw [bohrRogosinskiPseudoAreaOp_apply, hz0, mul_zero, add_zero,
        bohrTail_zero_right f (by decide), add_zero, refinedQuadTerm_zero_right, add_zero,
        pseudoAreaRatio_zero_right hf, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero,
        add_zero]
      exact hf0
    · have hle8 : bohrRogosinskiPseudoAreaOp f z r muPr ≤ bohrRogosinskiPseudoAreaOp f z r 8 := by
        rw [bohrRogosinskiPseudoAreaOp_apply, bohrRogosinskiPseudoAreaOp_apply]
        nlinarith [sq_nonneg (pseudoAreaRatio f r)]
      have hmaj8 :=
        bohrRogosinskiPseudoAreaOp_le_pseudoAreaMajorant hf (mu := 8) (by norm_num) hz hr
      have ha_nn : 0 ≤ ‖f 0‖ := norm_nonneg _
      have hr1 : r < 1 := hr.trans_lt bohrRogosinskiSharpRadius_lt_one
      have h8_lt_mu : (8 : ℝ) < bohrRogosinskiPseudoAreaMu := by
        linarith [bohrRogosinskiPseudoAreaMu_bounds.1]
      have hy_pos : 0 < (r ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 /
          ((1 - r ^ 2) * (1 - r ^ 2 * ‖f 0‖ ^ 4))) ^ 2 := by
        have h1a2 : 0 < 1 - ‖f 0‖ ^ 2 := by nlinarith
        have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
        have ha2 : ‖f 0‖ ^ 2 < 1 := by nlinarith
        have ha4 : ‖f 0‖ ^ 4 < 1 := by nlinarith [sq_nonneg ‖f 0‖]
        have h1r2a4 : 0 < 1 - r ^ 2 * ‖f 0‖ ^ 4 := by
          nlinarith [sq_nonneg r, sq_nonneg (‖f 0‖ ^ 2)]
        positivity
      have hmaj_lt : pseudoAreaMajorant 8 ‖f 0‖ r <
          pseudoAreaMajorant bohrRogosinskiPseudoAreaMu ‖f 0‖ r := by
        rw [pseudoAreaMajorant_def, pseudoAreaMajorant_def]
        nlinarith
      exact (hle8.trans hmaj8).trans_lt
        (hmaj_lt.trans_le (pseudoAreaMajorant_le_one ⟨ha_nn, hf0.le⟩ ⟨hr0, hr⟩))
  · intro a r ha hr
    rw [bohrRogosinskiPseudoAreaOp_diskMoebiusSub ha
      ⟨hr.1, hr.2.trans_lt bohrRogosinskiSharpRadius_lt_one⟩]
    exact pseudoAreaMajorant_printed_lt_one ha hr

/-! ### Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness**: the non-degenerate disk Schur function
`Complex.diskMoebiusSub (1 / 2)` at `z = -(bohrRogosinskiSharpRadius : ℂ)` satisfies
`0 < ‖f 0‖ < 1`, `0 < Complex.diskDirichletArea f r0`, `0 < pseudoAreaRatio f r0`, and all four
main bounds (Theorems C, D, 2.1, and 2.2) simultaneously. -/
theorem nonvacuity_bohrRogosinski_witness :
    let f : ℂ → ℂ := Complex.diskMoebiusSub (1 / 2)
    let r0 : ℝ := bohrRogosinskiSharpRadius
    let z : ℂ := -(r0 : ℂ)
    Complex.IsDiskSchur f ∧
      0 < ‖f 0‖ ∧ ‖f 0‖ < 1 ∧
      ‖z‖ = r0 ∧
      0 < Complex.diskDirichletArea f r0 ∧
      0 < pseudoAreaRatio f r0 ∧
      ‖f z‖ + ‖deriv f z‖ * r0 + bohrTail f 2 r0 ≤ 1 ∧
      ‖f z‖ + ‖deriv f z‖ * r0 + bohrTail f 2 r0 + refinedQuadTerm f r0 ≤ 1 ∧
      bohrRogosinskiAreaOp f z r0 bohrRogosinskiAreaLambda ≤ 1 ∧
      bohrRogosinskiPseudoAreaOp f z r0 bohrRogosinskiPseudoAreaMu ≤ 1 := by
  let f : ℂ → ℂ := Complex.diskMoebiusSub (1 / 2)
  let r0 : ℝ := bohrRogosinskiSharpRadius
  let z : ℂ := -(r0 : ℂ)
  have ha_co : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hf : Complex.IsDiskSchur f :=
    Complex.isDiskSchur_diskMoebiusSub ⟨by norm_num, by norm_num⟩
  have hf0_norm : ‖f 0‖ = 1 / 2 := by
    rw [show f 0 = Complex.diskMoebiusSub (1 / 2) 0 from rfl, Complex.diskMoebiusSub_zero,
      Complex.norm_real]
    norm_num
  have hr0_pos : 0 < r0 := bohrRogosinskiSharpRadius_pos
  have hr0_lt : r0 < 1 := bohrRogosinskiSharpRadius_lt_one
  have hz_norm : ‖z‖ = r0 := norm_neg_ofReal_eq hr0_pos.le
  have hS_pos : 0 < Complex.diskDirichletArea f r0 := by
    have hdiv := diskDirichletArea_diskMoebiusSub_div_pi
      (by norm_num : |(1 / 2 : ℝ)| < 1) hr0_pos.le hr0_lt
    have hr0_4 : r0 ^ 2 < 1 := by nlinarith
    have hden_pos : 0 < (1 - (1 / 2 : ℝ) ^ 2 * r0 ^ 2) ^ 2 := by
      have : 0 < 1 - (1 / 2 : ℝ) ^ 2 * r0 ^ 2 := by nlinarith [sq_nonneg r0]
      positivity
    have hpos_div : 0 < Complex.diskDirichletArea f r0 / Real.pi := by
      change 0 < Complex.diskDirichletArea (Complex.diskMoebiusSub (1 / 2)) r0 / Real.pi
      rw [hdiv]
      positivity
    exact (div_pos_iff_of_pos_right Real.pi_pos).mp hpos_div
  have hp_pos : 0 < pseudoAreaRatio f r0 := by
    change 0 < pseudoAreaRatio (Complex.diskMoebiusSub (1 / 2)) r0
    rw [pseudoAreaRatio_diskMoebiusSub ha_co ⟨hr0_pos.le, hr0_lt⟩]
    have h1r2 : 0 < 1 - r0 ^ 2 := by nlinarith
    have h1r2a4 : 0 < 1 - r0 ^ 2 * (1 / 2 : ℝ) ^ 4 := by nlinarith [sq_nonneg r0]
    positivity
  exact ⟨hf, by linarith, by linarith, hz_norm, hS_pos, hp_pos,
    theorem_C hf hz_norm.le le_rfl, theorem_D hf hz_norm.le le_rfl,
    thm21_bohrRogosinski_area hf hz_norm.le le_rfl,
    thm22_bohrRogosinski_pseudoArea hf hz_norm.le le_rfl⟩

end Papers.arxiv_2512_04768
