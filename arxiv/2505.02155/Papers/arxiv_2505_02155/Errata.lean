module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02155.DiodeSystem
public import Papers.arxiv_2505_02155.InsulatedCubic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Refutations for `arXiv:2505.02155`

This module formalizes compiling counterexamples and general refutations on genuine mathematical
carriers (satisfying all standing hypotheses $j_x > 0$, $\beta > 0$, $\hat{\beta} > 0$, and
$\theta > 0$ on $(0, \varepsilon)$) for the compiled source discrepancies in
`sidsin1251arxivNEW.tex` (`arXiv:2505.02155`), proved in Lean with
standard axioms.

## Main declarations

* `paperEffectivePotGamma`, `erratum_gamma_sign_diff`, `erratum_gamma_sign_refutation`:
  refutation of $\gamma = -\beta^2 / (2 j_x)$ in Proposition `prop:effectivePot` (line 186).
* `paperFirstOrderRHS`, `erratum_first_order_at_zero`, `erratum_first_order_diff_on_Ioo`,
  `erratum_first_order_near_zero_refutation`:
  refutation of the $+ 4\beta^2$ constant term in the first-order ODE of Section 3 (line 222).
* `paperCase1Roots`, `erratum_case1_beta_sq_mismatch`, `erratum_case1_missing_half_u2_u3`:
  refutation at $(\hat{k}, \hat{\beta}) = (0, 2)$ ($\Delta_u = -112 < 0$, physical $j_x = 1,
  \beta = 2$) of the $\hat{\beta}^2$-vs-$\hat{\beta}$ mismatch and the missing $1/2$ factor in
  the real parts of $u_2, u_3$ in Proposition `prop:u_sol` (lines 240–249).
* `erratum_case2_swapped_params_discrim_ne_zero`, `erratum_case3_fails_at_triple_root`,
  `erratum_case3_beta_sq_mismatch`:
  refutation of the swapped triple-root conditions in Proposition `prop:u_sol` (lines 251–258),
  showing $\Delta_u < 0$ at $(\pm \sqrt{3}/9, \pm \sqrt{3})$, vanishing denominators at the true
  triple-root parameter $(\sqrt{3}, \sqrt{3}/9)$, and $\hat{\beta}^2$-mismatch at
  $(7/4, 3/16)$.
* `paperCase4A4`, `paperCase4Roots`, `erratum_case4_A4_lt_neg_one`, `erratum_case4_refutation`:
  refutation at $(\hat{k}, \hat{\beta}) = (3, 1/27)$ ($\Delta_u = 80/27 > 0$, physical $j_x = 1,
  \beta = \sqrt{2/27}, k = 24$) of the $4\hat{k}^3$ numerator error in $A_4$ in Proposition
  `prop:u_sol` (lines 260–266), where $A_4 < -1$ falls outside $[-1, 1]$ and all three printed
  root formulas fail both the $\hat{\beta}$ and $\hat{\beta}^2$ cubics.

## Source correspondence

* `sidsin1251arxivNEW.tex`:
  - Section 3, Proposition `prop:effectivePot`, line 186
  - Section 3 (*Insulated case*), displayed first-order ODE, line 222
  - Section 3 (*Insulated case*), Proposition `prop:u_sol`, lines 240–268
-/

@[expose] public section

namespace Papers.arxiv_2505_02155

open Polynomial Set

/-! ### 1. Sign of `γ` in the second-order effective-potential ODE -/

section GammaSign

/-- Parameter `γ = -β ^ 2 / (2 * j_x)` from the unadapted second-order effective-potential ODE. -/
noncomputable def paperEffectivePotGamma (j_x β : ℝ) : ℝ :=
  -(1 / (2 * j_x)) * β ^ 2

/-- Definitional expansion of `paperEffectivePotGamma`. -/
theorem paperEffectivePotGamma_def (j_x β : ℝ) :
    paperEffectivePotGamma j_x β = -(1 / (2 * j_x)) * β ^ 2 := rfl

/-- Exact discrepancy `-4 * β ^ 2` between the true second derivative of `θ = u ^ 2 - 1 - v ^ 2`
for any diode IVP solution and the unadapted formula with `γ = -β ^ 2 / (2 * j_x)`. -/
theorem erratum_gamma_sign_diff {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hj : 0 < j_x) (hε : 0 < ε) (hsol : IsDiodeIVPSol j_x β ε u v)
    {x : ℝ} (hx : x ∈ Ioo 0 ε) :
    let θ := effectivePotentialUV u v
    deriv (deriv θ) x -
        j_x * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) -
          4 * paperEffectivePotGamma j_x β) =
      -4 * β ^ 2 := by
  dsimp only
  have hprop := effectivePotential_properties hε hj.ne' hsol
  dsimp only at hprop
  rw [hprop.2.2.1 x hx, paperEffectivePotGamma_def]
  field_simp [hj.ne']
  ring

/-- For any diode IVP solution with `j_x > 0`, `β > 0`, and `ε > 0`, the second-order ODE with
`γ = -β ^ 2 / (2 * j_x)` fails strictly at every point `x ∈ (0, ε)`. -/
theorem erratum_gamma_sign_refutation {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hj : 0 < j_x) (hβ : 0 < β) (hε : 0 < ε) (hsol : IsDiodeIVPSol j_x β ε u v)
    {x : ℝ} (hx : x ∈ Ioo 0 ε) :
    let θ := effectivePotentialUV u v
    deriv (deriv θ) x <
      j_x * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) -
        4 * paperEffectivePotGamma j_x β) ∧
    deriv (deriv θ) x ≠
      j_x * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) -
        4 * paperEffectivePotGamma j_x β) := by
  have hdiff := erratum_gamma_sign_diff hj hε hsol hx
  dsimp only at hdiff ⊢
  have hneg : -4 * β ^ 2 < 0 := by linarith [sq_pos_of_pos hβ]
  have hlt :
      deriv (deriv (effectivePotentialUV u v)) x <
        j_x * (6 * Real.sqrt (effectivePotentialUV u v x) +
          2 / Real.sqrt (effectivePotentialUV u v x) -
          4 * paperEffectivePotGamma j_x β) := by
    linarith
  exact ⟨hlt, hlt.ne⟩

end GammaSign

/-! ### 2. Constant term `+ 4 β ^ 2` in the first-order effective-potential ODE -/

section FirstOrderConstTerm

/-- Right-hand side `k * y + 8 * j_x * y ^ (3/2) + 8 * j_x * y ^ (1/2) + 4 * β ^ 2` of the
unadapted first-order ODE for the effective potential. -/
noncomputable def paperFirstOrderRHS (j_x β k y : ℝ) : ℝ :=
  k * y + 8 * j_x * y ^ (3 / 2 : ℝ) + 8 * j_x * y ^ (1 / 2 : ℝ) + 4 * β ^ 2

/-- Definitional expansion of `paperFirstOrderRHS`. -/
theorem paperFirstOrderRHS_def (j_x β k y : ℝ) :
    paperFirstOrderRHS j_x β k y =
      k * y + 8 * j_x * y ^ (3 / 2 : ℝ) + 8 * j_x * y ^ (1 / 2 : ℝ) + 4 * β ^ 2 := rfl

/-- At `x = 0`, any diode IVP solution satisfies `θ(0) = θ'(0) = 0`, so `(θ'(0)) ^ 2 = 0`
while the unadapted first-order right-hand side equals `4 * β ^ 2 > 0` for every `k : ℝ`. -/
theorem erratum_first_order_at_zero {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hj : 0 < j_x) (hβ : 0 < β) (hε : 0 < ε) (hsol : IsDiodeIVPSol j_x β ε u v) (k : ℝ) :
    let θ := effectivePotentialUV u v
    derivWithin θ (Ici 0) 0 ^ 2 = 0 ∧
      paperFirstOrderRHS j_x β k (θ 0) = 4 * β ^ 2 ∧
      derivWithin θ (Ici 0) 0 ^ 2 ≠ paperFirstOrderRHS j_x β k (θ 0) := by
  dsimp only
  have hprop := effectivePotential_properties hε hj.ne' hsol
  dsimp only at hprop
  have hθ0 : effectivePotentialUV u v 0 = 0 := hprop.2.1.1
  have hθ'0 : derivWithin (effectivePotentialUV u v) (Ici 0) 0 = 0 := hprop.2.1.2.1
  have hlhs : derivWithin (effectivePotentialUV u v) (Ici 0) 0 ^ 2 = 0 := by
    rw [hθ'0]
    norm_num
  have hrhs : paperFirstOrderRHS j_x β k (effectivePotentialUV u v 0) = 4 * β ^ 2 := by
    rw [paperFirstOrderRHS_def, hθ0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  have hne : derivWithin (effectivePotentialUV u v) (Ici 0) 0 ^ 2 ≠
      paperFirstOrderRHS j_x β k (effectivePotentialUV u v 0) := by
    rw [hlhs, hrhs]
    exact (by positivity : (0 : ℝ) < 4 * β ^ 2).ne
  exact ⟨hlhs, hrhs, hne⟩

/-- Exact discrepancy between `(θ'(x)) ^ 2` and `paperFirstOrderRHS j_x β k (θ x)` on `(0, ε)`
for any diode IVP solution. -/
theorem erratum_first_order_diff_on_Ioo {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hj : 0 < j_x) (hε : 0 < ε) (hsol : IsDiodeIVPSol j_x β ε u v)
    (k : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 ε) :
    let θ := effectivePotentialUV u v
    deriv θ x ^ 2 - paperFirstOrderRHS j_x β k (θ x) =
      -((k + 4 * β ^ 2) * θ x + 4 * β ^ 2) := by
  dsimp only
  have hprop := effectivePotential_properties hε hj.ne' hsol
  dsimp only at hprop
  rw [hprop.2.2.2 x hx, paperFirstOrderRHS_def, Real.sqrt_eq_rpow]
  ring

/-- For any diode IVP solution with `j_x > 0`, `β > 0`, and `ε > 0`, and for every choice of
integration constant `k : ℝ`, there exists `δ ∈ (0, ε]` such that the unadapted first-order ODE
fails strictly at every point `x ∈ (0, δ)`. -/
theorem erratum_first_order_near_zero_refutation {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hj : 0 < j_x) (hβ : 0 < β) (hε : 0 < ε) (hsol : IsDiodeIVPSol j_x β ε u v) (k : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ x ∈ Ioo 0 δ,
      deriv (effectivePotentialUV u v) x ^ 2 <
        paperFirstOrderRHS j_x β k (effectivePotentialUV u v x) ∧
      deriv (effectivePotentialUV u v) x ^ 2 ≠
        paperFirstOrderRHS j_x β k (effectivePotentialUV u v x) := by
  have hprop := effectivePotential_properties hε hj.ne' hsol
  dsimp only at hprop
  set θ := effectivePotentialUV u v
  have hθ_cont : ContinuousOn θ (Ico 0 ε) := hprop.1.1.continuousOn
  have hθ_cwa : ContinuousWithinAt θ (Ico 0 ε) 0 := hθ_cont 0 (left_mem_Ico.mpr hε)
  let g : ℝ → ℝ := fun x ↦ (k + 4 * β ^ 2) * θ x + 4 * β ^ 2
  have hg_cwa : ContinuousWithinAt g (Ico 0 ε) 0 :=
    (continuousWithinAt_const.mul hθ_cwa).add continuousWithinAt_const
  have hg0 : 0 < g 0 := by
    dsimp only [g]
    rw [hprop.2.1.1]
    simp only [mul_zero, zero_add]
    positivity
  have hmem : {x | 0 < g x} ∈ nhdsWithin (0 : ℝ) (Ico 0 ε) :=
    hg_cwa.tendsto (isOpen_Ioi.mem_nhds hg0)
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨r, hr_pos, hr_sub⟩ := hmem
  refine ⟨min r ε, lt_min hr_pos hε, min_le_right r ε, fun x hx ↦ ?_⟩
  have hx_Ioo : x ∈ Ioo 0 ε := ⟨hx.1, hx.2.trans_le (min_le_right r ε)⟩
  have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_left r ε)
  have hgx_pos : 0 < g x := hr_sub ⟨hx_ball, Ioo_subset_Ico_self hx_Ioo⟩
  have hdiff := erratum_first_order_diff_on_Ioo hj hε hsol k hx_Ioo
  dsimp only at hdiff
  have hlt : deriv θ x ^ 2 < paperFirstOrderRHS j_x β k (θ x) := by
    dsimp only [g] at hgx_pos
    linarith
  exact ⟨hlt, hlt.ne⟩

end FirstOrderConstTerm

/-! ### 3. Unadapted cubic root formulas in `ℝ × ℝ` with `βHat > 0` -/

section CubicCase1

/-- Unadapted Case 1 (`Δ_u < 0`) root triple `(u₁, u₂, u₃)` in `ℂ × ℂ × ℂ`, using `/ 18` instead of
`/ 36` in the real parts of `u₂, u₃`. -/
noncomputable def paperCase1Roots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  let A₁ := case1A1 kHat βHat
  let A₂ := case1A2 kHat βHat
  let s₁ := realCbrt (A₁ + A₂)
  let s₂ := realCbrt (A₁ - A₂)
  let c₄ := realCbrt 4
  let u₁ : ℂ := ((-kHat / 3 + c₄ / 18 * (s₁ + s₂) : ℝ) : ℂ)
  let u₂ : ℂ := ⟨-kHat / 3 - c₄ / 18 * (s₁ + s₂), Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)⟩
  let u₃ : ℂ := ⟨-kHat / 3 - c₄ / 18 * (s₁ + s₂), -(Real.sqrt 3 * c₄ / 36 * (s₁ - s₂))⟩
  (u₁, u₂, u₃)

/-- Definitional expansion of `paperCase1Roots`. -/
theorem paperCase1Roots_def (kHat βHat : ℝ) :
    paperCase1Roots kHat βHat =
      let A₁ := case1A1 kHat βHat
      let A₂ := case1A2 kHat βHat
      let s₁ := realCbrt (A₁ + A₂)
      let s₂ := realCbrt (A₁ - A₂)
      let c₄ := realCbrt 4
      ( ((-kHat / 3 + c₄ / 18 * (s₁ + s₂) : ℝ) : ℂ),
        ⟨-kHat / 3 - c₄ / 18 * (s₁ + s₂), Real.sqrt 3 * c₄ / 36 * (s₁ - s₂)⟩,
        ⟨-kHat / 3 - c₄ / 18 * (s₁ + s₂), -(Real.sqrt 3 * c₄ / 36 * (s₁ - s₂))⟩ ) := rfl

private lemma case1_zero_two_discrim : cubicDiscrim 0 2 = -112 := by
  rw [cubicDiscrim_def]
  norm_num

private lemma eval_cubicPoly_zero_im (c : ℝ) (z : ℂ) :
    ((cubicPoly (0 : ℂ) (c : ℂ)).eval z).im = z.im * (3 * z.re ^ 2 - z.im ^ 2 + 1) := by
  rw [eval_cubicPoly, zero_mul, add_zero]
  have hpow3 : (z ^ 3).im = 3 * z.re ^ 2 * z.im - z.im ^ 3 := by
    simp [pow_succ, Complex.mul_im, Complex.mul_re]
    ring
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, hpow3]
  ring

private lemma case1_zero_two_u1_re :
    ((case1Roots 0 2).1).re = -1 := by
  have hΔ : cubicDiscrim 0 2 < 0 := by rw [case1_zero_two_discrim]; norm_num
  have hroot := (case1Roots_isRoot hΔ).1
  rw [eval_cubicPoly] at hroot
  set x₁ : ℝ := realCbrt 4 / 18 *
    (realCbrt (case1A1 0 2 + case1A2 0 2) + realCbrt (case1A1 0 2 - case1A2 0 2))
  have hr1 : (case1Roots 0 2).1 = (x₁ : ℂ) := by
    simp [case1Roots_def, x₁]
  have hC : ((x₁ ^ 3 + x₁ + 2 : ℝ) : ℂ) = 0 := by
    rw [hr1] at hroot
    push_cast at hroot ⊢
    linear_combination hroot
  have hreal : x₁ ^ 3 + x₁ + 2 = 0 := by exact_mod_cast hC
  have hfac : (x₁ + 1) * ((x₁ - 1 / 2) ^ 2 + 7 / 4) = 0 := by
    linarith
  have hpos : 0 < (x₁ - 1 / 2) ^ 2 + 7 / 4 := by positivity
  have hx1 : x₁ + 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  have hre_eq : ((case1Roots 0 2).1).re = x₁ := by
    rw [hr1]
    simp
  linarith

private lemma case1_zero_two_im_sq :
    let y := ((case1Roots 0 2).2.1).im
    y ^ 2 = 7 / 4 ∧ y ≠ 0 := by
  have hΔ : cubicDiscrim 0 2 < 0 := by rw [case1_zero_two_discrim]; norm_num
  have hrad_pos : 0 < case1Rad 0 2 := case1Rad_pos hΔ
  have hA2_pos : 0 < case1A2 0 2 := by
    rw [case1A2_def]
    exact Real.sqrt_pos.mpr hrad_pos
  set s₁ := realCbrt (case1A1 0 2 + case1A2 0 2)
  set s₂ := realCbrt (case1A1 0 2 - case1A2 0 2)
  have hs_ne : s₁ - s₂ ≠ 0 := by
    intro hs_eq
    have hs3 : s₁ ^ 3 = s₂ ^ 3 := congrArg (fun t ↦ t ^ 3) (sub_eq_zero.mp hs_eq)
    rw [realCbrt_pow_three, realCbrt_pow_three] at hs3
    linarith
  have hc4_ne : realCbrt 4 ≠ 0 := by
    intro hc0
    have hpow : realCbrt 4 ^ 3 = 0 := by rw [hc0]; norm_num
    rw [realCbrt_pow_three] at hpow
    norm_num at hpow
  have hy_def : ((case1Roots 0 2).2.1).im = Real.sqrt 3 * realCbrt 4 / 36 * (s₁ - s₂) := by
    simp [case1Roots_def, s₁, s₂]
  have hy_ne : ((case1Roots 0 2).2.1).im ≠ 0 := by
    rw [hy_def]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hc4_ne)
      (by norm_num)) hs_ne
  have hroots := case1Roots_isRoot hΔ
  have hre2 : ((case1Roots 0 2).2.1).re = 1 / 2 := by
    have hre1 : ((case1Roots 0 2).1).re = -1 := case1_zero_two_u1_re
    simp only [case1Roots_def] at hre1 ⊢
    norm_num at hre1 ⊢
    linarith
  have him2 : ((cubicPoly (0 : ℂ) ((2 : ℝ) : ℂ)).eval (case1Roots 0 2).2.1).im = 0 := by
    have h2 : (cubicPoly (0 : ℂ) ((2 : ℝ) : ℂ)).eval (case1Roots 0 2).2.1 = 0 := by
      simpa using hroots.2.1
    rw [h2]
    rfl
  rw [eval_cubicPoly_zero_im, hre2] at him2
  set y := ((case1Roots 0 2).2.1).im
  have hfac : 3 * (1 / 2 : ℝ) ^ 2 - y ^ 2 + 1 = 0 := (mul_eq_zero.mp him2).resolve_left hy_ne
  exact ⟨by linarith, hy_ne⟩

private lemma paperCase1_zero_two_u2_u3_eval_im_ne_zero (c : ℝ) :
    let r := paperCase1Roots 0 2
    ((cubicPoly (0 : ℂ) (c : ℂ)).eval r.2.1).im ≠ 0 ∧
      ((cubicPoly (0 : ℂ) (c : ℂ)).eval r.2.2).im ≠ 0 := by
  have hu1 := case1_zero_two_u1_re
  have him := case1_zero_two_im_sq
  set y := ((case1Roots 0 2).2.1).im
  have hre2 : (paperCase1Roots 0 2).2.1.re = 1 := by
    simp only [case1Roots_def] at hu1
    simp only [paperCase1Roots_def]
    norm_num at hu1 ⊢
    linarith
  have hre3 : (paperCase1Roots 0 2).2.2.re = 1 := by
    simp only [case1Roots_def] at hu1
    simp only [paperCase1Roots_def]
    norm_num at hu1 ⊢
    linarith
  have him2 : (paperCase1Roots 0 2).2.1.im = y := by
    simp [paperCase1Roots_def, case1Roots_def, y]
  have him3 : (paperCase1Roots 0 2).2.2.im = -y := by
    simp [paperCase1Roots_def, case1Roots_def, y]
  have eval_im (z : ℂ) (hz_re : z.re = 1) (hz_im : z.im = y ∨ z.im = -y) :
      ((cubicPoly (0 : ℂ) (c : ℂ)).eval z).im ≠ 0 := by
    rw [eval_cubicPoly_zero_im, hz_re]
    rcases hz_im with h | h <;> rw [h]
    · rw [him.1]
      intro hz
      apply him.2
      linarith
    · have hsq : (-y) ^ 2 = 7 / 4 := by linarith [him.1]
      rw [hsq]
      intro hz
      apply him.2
      linarith
  exact ⟨eval_im _ hre2 (Or.inl him2), eval_im _ hre3 (Or.inr him3)⟩

/-- Refutation at the physically admissible point `(kHat, βHat) = (0, 2)` (`j_x = 1 > 0`,
`β = 2 > 0`, `Δ_u = -112 < 0`) of the `βHat ^ 2` constant-term mismatch: none of the three
unadapted Case 1 root formulas solves `u ^ 3 + 0 * u ^ 2 + u + 2 ^ 2 = 0`. -/
theorem erratum_case1_beta_sq_mismatch :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) = (2 : ℝ) ^ 2 / (2 * 1) ∧
    cubicDiscrim 0 2 < 0 ∧
    let r := paperCase1Roots 0 2
    (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval r.1 = 2 ∧
    (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval r.1 ≠ 0 ∧
    (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval r.2.1 ≠ 0 ∧
    (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval r.2.2 ≠ 0 := by
  have hΔ : cubicDiscrim 0 2 < 0 := by rw [case1_zero_two_discrim]; norm_num
  have hr1_eq : (paperCase1Roots 0 2).1 = (case1Roots 0 2).1 := by
    simp [paperCase1Roots_def, case1Roots_def]
  have hroot1 : (cubicPoly (0 : ℂ) (2 : ℂ)).eval (paperCase1Roots 0 2).1 = 0 := by
    rw [hr1_eq]
    simpa using (case1Roots_isRoot hΔ).1
  have heval1 : (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval (paperCase1Roots 0 2).1 = 2 := by
    rw [eval_cubicPoly] at hroot1 ⊢
    norm_num at hroot1 ⊢
    linear_combination hroot1
  have hne1 : (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval (paperCase1Roots 0 2).1 ≠ 0 := by
    rw [heval1]
    norm_num
  have him := paperCase1_zero_two_u2_u3_eval_im_ne_zero ((2 : ℝ) ^ 2)
  have hsq_cast : (((2 : ℝ) : ℂ) ^ 2) = ((((2 : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hne2 : (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval (paperCase1Roots 0 2).2.1 ≠ 0 := by
    intro h
    apply him.1
    rw [← hsq_cast, h]
    rfl
  have hne3 : (cubicPoly (0 : ℂ) (((2 : ℝ) : ℂ) ^ 2)).eval (paperCase1Roots 0 2).2.2 ≠ 0 := by
    intro h
    apply him.2
    rw [← hsq_cast, h]
    rfl
  exact ⟨by norm_num, by norm_num, by norm_num, hΔ, heval1, hne1, hne2, hne3⟩

/-- Refutation at `(kHat, βHat) = (0, 2)` (`Δ_u = -112 < 0`) of the missing `1 / 2` factor in the
real parts of `u₂, u₃`: even in the `βHat`-corrected polynomial `u ^ 3 + u + 2 = 0`, the unadapted
`u₂` and `u₃` are not roots. -/
theorem erratum_case1_missing_half_u2_u3 :
    cubicDiscrim 0 2 < 0 ∧
    let r := paperCase1Roots 0 2
    r.1 = (-1 : ℂ) ∧
    (cubicPoly (0 : ℂ) (2 : ℂ)).eval r.1 = 0 ∧
    (cubicPoly (0 : ℂ) (2 : ℂ)).eval r.2.1 ≠ 0 ∧
    (cubicPoly (0 : ℂ) (2 : ℂ)).eval r.2.2 ≠ 0 := by
  have hΔ : cubicDiscrim 0 2 < 0 := by rw [case1_zero_two_discrim]; norm_num
  have hr1_eq : (paperCase1Roots 0 2).1 = (case1Roots 0 2).1 := by
    simp [paperCase1Roots_def, case1Roots_def]
  have hu1_val : (paperCase1Roots 0 2).1 = (-1 : ℂ) := by
    have hre := case1_zero_two_u1_re
    rw [← hr1_eq] at hre
    have him : (paperCase1Roots 0 2).1.im = 0 := by simp [paperCase1Roots_def]
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have hroot1 : (cubicPoly (0 : ℂ) (2 : ℂ)).eval (paperCase1Roots 0 2).1 = 0 := by
    rw [hr1_eq]
    simpa using (case1Roots_isRoot hΔ).1
  have him := paperCase1_zero_two_u2_u3_eval_im_ne_zero 2
  have h2_cast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_cast
  have hne2 : (cubicPoly (0 : ℂ) (2 : ℂ)).eval (paperCase1Roots 0 2).2.1 ≠ 0 := by
    intro h
    apply him.1
    rw [← h2_cast, h]
    rfl
  have hne3 : (cubicPoly (0 : ℂ) (2 : ℂ)).eval (paperCase1Roots 0 2).2.2 ≠ 0 := by
    intro h
    apply him.2
    rw [← h2_cast, h]
    rfl
  exact ⟨hΔ, hu1_val, hroot1, hne2, hne3⟩

end CubicCase1

section CubicCase2And3

/-- Refutation of the unadapted Case 2 parameter condition (`kHat = ± √3 / 9`, `βHat = ± √3`): for
every sign pair `(± √3 / 9, ± √3)` (in particular at the physically positive point `(√3 / 9, √3)`),
`cubicDiscrim kHat βHat < 0`, so `cubicDiscrim kHat βHat ≠ 0`; moreover at `(√3 / 9, √3)`,
`-(√3 / 3)` is a root of neither `u ^ 3 + kHat u ^ 2 + u + βHat` nor
`u ^ 3 + kHat u ^ 2 + u + βHat ^ 2`. -/
theorem erratum_case2_swapped_params_discrim_ne_zero :
    (∀ kHat βHat : ℝ,
      (kHat = Real.sqrt 3 / 9 ∨ kHat = -(Real.sqrt 3 / 9)) →
      (βHat = Real.sqrt 3 ∨ βHat = -Real.sqrt 3) →
      cubicDiscrim kHat βHat < 0 ∧ cubicDiscrim kHat βHat ≠ 0) ∧
    (0 : ℝ) < Real.sqrt 3 ∧
    cubicDiscrim (Real.sqrt 3 / 9) (Real.sqrt 3) = -6400 / 81 ∧
    (cubicPoly ((Real.sqrt 3 / 9 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ)).eval
      ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) ≠ 0 ∧
    (cubicPoly ((Real.sqrt 3 / 9 : ℝ) : ℂ) (((Real.sqrt 3 : ℝ) : ℂ) ^ 2)).eval
      ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) ≠ 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hval_pos : cubicDiscrim (Real.sqrt 3 / 9) (Real.sqrt 3) = -6400 / 81 := by
    rw [cubicDiscrim_def]
    calc
      18 * (Real.sqrt 3 / 9) * Real.sqrt 3 + (Real.sqrt 3 / 9) ^ 2 - 4 -
          4 * (Real.sqrt 3 / 9) ^ 3 * Real.sqrt 3 - 27 * Real.sqrt 3 ^ 2
        = 2 * Real.sqrt 3 ^ 2 + Real.sqrt 3 ^ 2 / 81 - 4 -
            4 * (Real.sqrt 3 ^ 2) ^ 2 / 729 - 27 * Real.sqrt 3 ^ 2 := by ring
      _ = 2 * 3 + 3 / 81 - 4 - 4 * 3 ^ 2 / 729 - 27 * 3 := by rw [hsq3]
      _ = -6400 / 81 := by norm_num
  have hdisc_all : ∀ kHat βHat : ℝ,
      (kHat = Real.sqrt 3 / 9 ∨ kHat = -(Real.sqrt 3 / 9)) →
      (βHat = Real.sqrt 3 ∨ βHat = -Real.sqrt 3) →
      cubicDiscrim kHat βHat < 0 ∧ cubicDiscrim kHat βHat ≠ 0 := by
    intro kHat βHat hk hβ
    have hlt : cubicDiscrim kHat βHat < 0 := by
      rcases hk with rfl | rfl <;> rcases hβ with rfl | rfl
      · rw [hval_pos]; norm_num
      · rw [cubicDiscrim_def]
        nlinarith [hsq3]
      · rw [cubicDiscrim_def]
        nlinarith [hsq3]
      · rw [cubicDiscrim_def]
        nlinarith [hsq3]
    exact ⟨hlt, hlt.ne⟩
  have hne_lin :
      (cubicPoly ((Real.sqrt 3 / 9 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ)).eval
        ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [eval_cubicPoly] at h
    have hreal : (-(Real.sqrt 3 / 3)) ^ 3 + Real.sqrt 3 / 9 * (-(Real.sqrt 3 / 3)) ^ 2 +
        -(Real.sqrt 3 / 3) + Real.sqrt 3 = 0 := by exact_mod_cast h
    have hsimp : 16 / 27 * Real.sqrt 3 = 0 := by
      calc
        16 / 27 * Real.sqrt 3 =
            (-(Real.sqrt 3 / 3)) ^ 3 + Real.sqrt 3 / 9 * Real.sqrt 3 ^ 2 / 9 +
              -(Real.sqrt 3 / 3) + Real.sqrt 3 := by
            nlinarith [hsq3]
        _ = (-(Real.sqrt 3 / 3)) ^ 3 + Real.sqrt 3 / 9 * (-(Real.sqrt 3 / 3)) ^ 2 +
              -(Real.sqrt 3 / 3) + Real.sqrt 3 := by ring
        _ = 0 := hreal
    linarith
  have hne_sq :
      (cubicPoly ((Real.sqrt 3 / 9 : ℝ) : ℂ) (((Real.sqrt 3 : ℝ) : ℂ) ^ 2)).eval
        ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [eval_cubicPoly] at h
    have hreal : (-(Real.sqrt 3 / 3)) ^ 3 + Real.sqrt 3 / 9 * (-(Real.sqrt 3 / 3)) ^ 2 +
        -(Real.sqrt 3 / 3) + Real.sqrt 3 ^ 2 = 0 := by exact_mod_cast h
    have hsimp : 11 / 27 * Real.sqrt 3 = 3 := by
      have hpow : (-(Real.sqrt 3 / 3)) ^ 3 = -(Real.sqrt 3) / 9 := by
        calc
          (-(Real.sqrt 3 / 3)) ^ 3 = -((Real.sqrt 3 ^ 2) * Real.sqrt 3) / 27 := by ring
          _ = -(3 * Real.sqrt 3) / 27 := by rw [hsq3]
          _ = -(Real.sqrt 3) / 9 := by ring
      have hmid : Real.sqrt 3 / 9 * (-(Real.sqrt 3 / 3)) ^ 2 = Real.sqrt 3 / 27 := by
        calc
          Real.sqrt 3 / 9 * (-(Real.sqrt 3 / 3)) ^ 2 = Real.sqrt 3 * Real.sqrt 3 ^ 2 / 81 := by
            ring
          _ = Real.sqrt 3 * 3 / 81 := by rw [hsq3]
          _ = Real.sqrt 3 / 27 := by ring
      rw [hpow, hmid, hsq3] at hreal
      linarith
    have hsq_eq : (11 / 27 * Real.sqrt 3) ^ 2 = (3 : ℝ) ^ 2 := by rw [hsimp]
    rw [mul_pow, hsq3] at hsq_eq
    norm_num at hsq_eq
  exact ⟨hdisc_all, hsq3_pos, hval_pos, hne_lin, hne_sq⟩

/-- Refutation of the unadapted Case 3 condition (`Δ_u = 0`, `kHat ≠ ± √3 / 9`, `βHat ≠ ± √3`) at
the genuine triple-root point `(kHat, βHat) = (√3, √3 / 9)` (`0 < βHat`): all hypotheses of the
unadapted Case 3 branch hold, yet both denominators `3 - kHat ^ 2` and `2 * kHat ^ 2 - 6` vanish
(so the totalized formulas give `0`, which is not a root of either cubic). -/
theorem erratum_case3_fails_at_triple_root :
    let kHat := Real.sqrt 3
    let βHat := Real.sqrt 3 / 9
    0 < βHat ∧
    cubicDiscrim kHat βHat = 0 ∧
    (kHat ≠ Real.sqrt 3 / 9 ∧ kHat ≠ -(Real.sqrt 3 / 9)) ∧
    (βHat ≠ Real.sqrt 3 ∧ βHat ≠ -Real.sqrt 3) ∧
    (3 - kHat ^ 2 = 0 ∧ 2 * kHat ^ 2 - 6 = 0) ∧
    (case3Roots kHat βHat).1 = 0 ∧ (case3Roots kHat βHat).2.1 = 0 ∧
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval (case3Roots kHat βHat).1 ≠ 0 ∧
    (cubicPoly (kHat : ℂ) ((βHat : ℂ) ^ 2)).eval (case3Roots kHat βHat).1 ≠ 0 ∧
    (cubicPoly (kHat : ℂ) (βHat : ℂ)).eval ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) = 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hβ_pos : 0 < Real.sqrt 3 / 9 := by positivity
  have hcond := (case2_cond_iff (Real.sqrt 3) (Real.sqrt 3 / 9)).mpr (Or.inl ⟨rfl, rfl⟩)
  have hk_ne : Real.sqrt 3 ≠ Real.sqrt 3 / 9 ∧ Real.sqrt 3 ≠ -(Real.sqrt 3 / 9) :=
    ⟨by linarith, by linarith⟩
  have hβ_ne : Real.sqrt 3 / 9 ≠ Real.sqrt 3 ∧ Real.sqrt 3 / 9 ≠ -Real.sqrt 3 :=
    ⟨by linarith, by linarith⟩
  have hden : 3 - Real.sqrt 3 ^ 2 = 0 ∧ 2 * Real.sqrt 3 ^ 2 - 6 = 0 :=
    ⟨by linarith, by linarith⟩
  have hr1 : (case3Roots (Real.sqrt 3) (Real.sqrt 3 / 9)).1 = 0 := by
    rw [case3Roots_def]
    dsimp only
    rw [hden.1, div_zero]
    rfl
  have hr2 : (case3Roots (Real.sqrt 3) (Real.sqrt 3 / 9)).2.1 = 0 := by
    rw [case3Roots_def]
    dsimp only
    rw [hden.2, div_zero]
    rfl
  have hne_lin :
      (cubicPoly (Real.sqrt 3 : ℂ) ((Real.sqrt 3 / 9 : ℝ) : ℂ)).eval
        (case3Roots (Real.sqrt 3) (Real.sqrt 3 / 9)).1 ≠ 0 := by
    rw [hr1, eval_cubicPoly]
    norm_num
  have hne_sq :
      (cubicPoly (Real.sqrt 3 : ℂ) (((Real.sqrt 3 / 9 : ℝ) : ℂ) ^ 2)).eval
        (case3Roots (Real.sqrt 3) (Real.sqrt 3 / 9)).1 ≠ 0 := by
    rw [hr1, eval_cubicPoly]
    norm_num
  have htriple :
      (cubicPoly (Real.sqrt 3 : ℂ) ((Real.sqrt 3 / 9 : ℝ) : ℂ)).eval
        ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) = 0 := by
    have hroot := (case2Roots_isRoot hcond.1 hcond.2).1
    have hval : (case2Roots (Real.sqrt 3)).1 = ((-(Real.sqrt 3 / 3) : ℝ) : ℂ) := by
      simp [case2Roots_def]
      ring
    rwa [hval] at hroot
  exact ⟨hβ_pos, hcond.1, hk_ne, hβ_ne, hden, hr1, hr2, hne_lin, hne_sq, htriple⟩

/-- Refutation of the `βHat ^ 2` mismatch in Case 3 at a genuine simple+double-root point
`(kHat, βHat) = (7 / 4, 3 / 16)` (`0 < βHat`, `Δ_u = 0`, `kHat ^ 2 ≠ 3`). -/
theorem erratum_case3_beta_sq_mismatch :
    (0 : ℝ) < 3 / 16 ∧
    cubicDiscrim (7 / 4) (3 / 16) = 0 ∧
    (7 / 4 : ℝ) ^ 2 ≠ 3 ∧
    let r := case3Roots (7 / 4) (3 / 16)
    r.1 = (-3 / 4 : ℂ) ∧ r.2.1 = (-1 / 2 : ℂ) ∧
    (cubicPoly (7 / 4 : ℂ) ((3 / 16 : ℝ) : ℂ)).eval r.1 = 0 ∧
    (cubicPoly (7 / 4 : ℂ) ((3 / 16 : ℝ) : ℂ)).eval r.2.1 = 0 ∧
    (cubicPoly (7 / 4 : ℂ) (((3 / 16 : ℝ) : ℂ) ^ 2)).eval r.1 ≠ 0 ∧
    (cubicPoly (7 / 4 : ℂ) (((3 / 16 : ℝ) : ℂ) ^ 2)).eval r.2.1 ≠ 0 := by
  have hΔ : cubicDiscrim (7 / 4) (3 / 16) = 0 := by
    rw [cubicDiscrim_def]
    norm_num
  have hk : (7 / 4 : ℝ) ^ 2 ≠ 3 := by norm_num
  have hroots := case3Roots_isRoot hΔ hk
  have hr1 : (case3Roots (7 / 4) (3 / 16)).1 = (-3 / 4 : ℂ) := by
    simp [case3Roots_def]
    norm_num
  have hr2 : (case3Roots (7 / 4) (3 / 16)).2.1 = (-1 / 2 : ℂ) := by
    simp [case3Roots_def]
    norm_num
  have hne1 :
      (cubicPoly (7 / 4 : ℂ) (((3 / 16 : ℝ) : ℂ) ^ 2)).eval
        (case3Roots (7 / 4) (3 / 16)).1 ≠ 0 := by
    rw [hr1, eval_cubicPoly]
    norm_num
  have hne2 :
      (cubicPoly (7 / 4 : ℂ) (((3 / 16 : ℝ) : ℂ) ^ 2)).eval
        (case3Roots (7 / 4) (3 / 16)).2.1 ≠ 0 := by
    rw [hr2, eval_cubicPoly]
    norm_num
  exact ⟨by norm_num, hΔ, hk, hr1, hr2, by simpa using hroots.1, by simpa using hroots.2.1,
    hne1, hne2⟩

end CubicCase2And3

section CubicCase4

/-- Unadapted Case 4 (`Δ_u > 0`) cosine argument `A₄` using `4 * kHat ^ 3` in the numerator
instead of `2 * kHat ^ 3`. -/
noncomputable def paperCase4A4 (kHat βHat : ℝ) : ℝ :=
  (4 * kHat ^ 3 - 9 * kHat + 27 * βHat) / (6 - 2 * kHat ^ 2) * (kHat ^ 2 - 3) ^ (-1 / 2 : ℝ)

/-- Definitional expansion of `paperCase4A4`. -/
theorem paperCase4A4_def (kHat βHat : ℝ) :
    paperCase4A4 kHat βHat =
      (4 * kHat ^ 3 - 9 * kHat + 27 * βHat) / (6 - 2 * kHat ^ 2) * (kHat ^ 2 - 3) ^ (-1 / 2 : ℝ) :=
  rfl

/-- Unadapted Case 4 (`Δ_u > 0`) root triple `(u₁, u₂, u₃)` in `ℂ × ℂ × ℂ` built from
`paperCase4A4`. -/
noncomputable def paperCase4Roots (kHat βHat : ℝ) : ℂ × ℂ × ℂ :=
  let A₃ := case4A3 kHat
  let θ := Real.arccos (paperCase4A4 kHat βHat) / 3
  let u₁ : ℂ := ((A₃ * Real.cos θ - kHat / 3 : ℝ) : ℂ)
  let u₂ : ℂ := ((A₃ * Real.cos (θ + 2 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ)
  let u₃ : ℂ := ((A₃ * Real.cos (θ + 4 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ)
  (u₁, u₂, u₃)

/-- Definitional expansion of `paperCase4Roots`. -/
theorem paperCase4Roots_def (kHat βHat : ℝ) :
    paperCase4Roots kHat βHat =
      let A₃ := case4A3 kHat
      let θ := Real.arccos (paperCase4A4 kHat βHat) / 3
      ( ((A₃ * Real.cos θ - kHat / 3 : ℝ) : ℂ),
        ((A₃ * Real.cos (θ + 2 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ),
        ((A₃ * Real.cos (θ + 4 * Real.pi / 3) - kHat / 3 : ℝ) : ℂ) ) := rfl

private lemma case4_three_one_27_discrim : cubicDiscrim 3 (1 / 27) = 80 / 27 := by
  rw [cubicDiscrim_def]
  norm_num

/-- At `(kHat, βHat) = (3, 1 / 27)` (`j_x = 1 > 0`, `β = √(2/27) > 0`, `k = 24`, `Δ_u = 80/27 > 0`),
the unadapted cosine argument `A₄` equals `-41 / (6 * √6) < -1`, lying strictly outside the real
domain `[-1, 1]` of `arccos`. -/
theorem erratum_case4_A4_lt_neg_one :
    0 < (1 / 27 : ℝ) ∧
    cubicDiscrim 3 (1 / 27) = 80 / 27 ∧
    paperCase4A4 3 (1 / 27) = -(41 / (6 * Real.sqrt 6)) ∧
    paperCase4A4 3 (1 / 27) < -1 ∧
    1 < |paperCase4A4 3 (1 / 27)| := by
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hrpow : ((3 : ℝ) ^ 2 - 3) ^ (-1 / 2 : ℝ) = (Real.sqrt 6)⁻¹ := by
    rw [show (3 : ℝ) ^ 2 - 3 = 6 by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hA4 : paperCase4A4 3 (1 / 27) = -(41 / (6 * Real.sqrt 6)) := by
    rw [paperCase4A4_def, hrpow]
    field_simp [hsq6_pos.ne']
    ring
  have hsq6_lt : Real.sqrt 6 < 41 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : paperCase4A4 3 (1 / 27) < -1 := by
    rw [hA4]
    have h6sq_pos : 0 < 6 * Real.sqrt 6 := by positivity
    have hgt : 1 < 41 / (6 * Real.sqrt 6) := by
      rw [lt_div_iff₀ h6sq_pos]
      linarith
    linarith
  have habs : 1 < |paperCase4A4 3 (1 / 27)| := by
    rw [abs_of_neg (by linarith)]
    linarith
  exact ⟨by norm_num, case4_three_one_27_discrim, hA4, hlt, habs⟩

/-- At `(kHat, βHat) = (3, 1 / 27)` (`Δ_u = 80/27 > 0`, `kHat ≠ ± √3 / 9`, `βHat ≠ ± √3`), even
under totalized `Real.arccos`, none of the three unadapted formulas `paperCase4Roots 3 (1/27)`
solves either the `βHat`-cubic `u ^ 3 + 3 u ^ 2 + u + 1/27 = 0` or the `βHat ^ 2`-cubic
`u ^ 3 + 3 u ^ 2 + u + (1/27) ^ 2 = 0`. -/
theorem erratum_case4_refutation :
    0 < cubicDiscrim 3 (1 / 27) ∧
    ((3 : ℝ) ≠ Real.sqrt 3 / 9 ∧ (3 : ℝ) ≠ -(Real.sqrt 3 / 9)) ∧
    ((1 / 27 : ℝ) ≠ Real.sqrt 3 ∧ (1 / 27 : ℝ) ≠ -Real.sqrt 3) ∧
    let r := paperCase4Roots 3 (1 / 27)
    (cubicPoly (3 : ℂ) ((1 / 27 : ℝ) : ℂ)).eval r.1 ≠ 0 ∧
    (cubicPoly (3 : ℂ) ((1 / 27 : ℝ) : ℂ)).eval r.2.1 ≠ 0 ∧
    (cubicPoly (3 : ℂ) ((1 / 27 : ℝ) : ℂ)).eval r.2.2 ≠ 0 ∧
    (cubicPoly (3 : ℂ) (((1 / 27 : ℝ) : ℂ) ^ 2)).eval r.1 ≠ 0 ∧
    (cubicPoly (3 : ℂ) (((1 / 27 : ℝ) : ℂ) ^ 2)).eval r.2.1 ≠ 0 ∧
    (cubicPoly (3 : ℂ) (((1 / 27 : ℝ) : ℂ) ^ 2)).eval r.2.2 ≠ 0 := by
  have hΔ : 0 < cubicDiscrim 3 (1 / 27) := by rw [case4_three_one_27_discrim]; norm_num
  have hsq3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hk_ne : (3 : ℝ) ≠ Real.sqrt 3 / 9 ∧ (3 : ℝ) ≠ -(Real.sqrt 3 / 9) :=
    ⟨by linarith, by linarith⟩
  have hβ_ne : (1 / 27 : ℝ) ≠ Real.sqrt 3 ∧ (1 / 27 : ℝ) ≠ -Real.sqrt 3 := by
    have hsq3_gt1 : 1 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact ⟨by linarith, by linarith⟩
  have hA4_le : paperCase4A4 3 (1 / 27) ≤ -1 := erratum_case4_A4_lt_neg_one.2.2.2.1.le
  have harccos : Real.arccos (paperCase4A4 3 (1 / 27)) = Real.pi :=
    Real.arccos_of_le_neg_one hA4_le
  have hA3 : case4A3 3 = 2 / 3 * Real.sqrt 6 := by
    rw [case4A3_def]
    norm_num
  have hcos1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hcos2 : Real.cos (Real.pi / 3 + 2 * Real.pi / 3) = -1 := by
    rw [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring, Real.cos_pi]
  have hcos3 : Real.cos (Real.pi / 3 + 4 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi / 3 + 4 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hr1 : (paperCase4Roots 3 (1 / 27)).1 = ((Real.sqrt 6 / 3 - 1 : ℝ) : ℂ) := by
    simp only [paperCase4Roots_def, harccos, hA3, hcos1]
    norm_num
    ring_nf
  have hr2 : (paperCase4Roots 3 (1 / 27)).2.1 = ((-(2 * Real.sqrt 6 / 3) - 1 : ℝ) : ℂ) := by
    simp only [paperCase4Roots_def, harccos, hA3, hcos2]
    norm_num
    ring_nf
  have hr3 : (paperCase4Roots 3 (1 / 27)).2.2 = ((Real.sqrt 6 / 3 - 1 : ℝ) : ℂ) := by
    simp only [paperCase4Roots_def, harccos, hA3, hcos3]
    norm_num
    ring_nf
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have not_root_t1 (c : ℝ) (hc1 : c = 1 / 27 ∨ c = 1 / 729) :
      (cubicPoly (3 : ℂ) (c : ℂ)).eval ((Real.sqrt 6 / 3 - 1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [eval_cubicPoly] at h
    have hreal : (Real.sqrt 6 / 3 - 1) ^ 3 + 3 * (Real.sqrt 6 / 3 - 1) ^ 2 +
        (Real.sqrt 6 / 3 - 1) + c = 0 := by exact_mod_cast h
    have hpoly : -(4 / 9 : ℝ) * Real.sqrt 6 + (1 + c) = 0 := by
      have hcub : (Real.sqrt 6 / 3) ^ 3 = 2 / 9 * Real.sqrt 6 := by
        calc
          (Real.sqrt 6 / 3) ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 / 27 := by ring
          _ = 6 * Real.sqrt 6 / 27 := by rw [hsq6]
          _ = 2 / 9 * Real.sqrt 6 := by ring
      linarith [show (Real.sqrt 6 / 3 - 1) ^ 3 + 3 * (Real.sqrt 6 / 3 - 1) ^ 2 +
          (Real.sqrt 6 / 3 - 1) + c =
          (Real.sqrt 6 / 3) ^ 3 - 2 * (Real.sqrt 6 / 3) + 1 + c by ring]
    have hsq_eq : (4 / 9 * Real.sqrt 6) ^ 2 = (1 + c) ^ 2 := by
      have h1 : 4 / 9 * Real.sqrt 6 = 1 + c := by linarith
      rw [h1]
    rw [mul_pow, hsq6] at hsq_eq
    rcases hc1 with rfl | rfl <;> norm_num at hsq_eq
  have not_root_t2 (c : ℝ) (hc1 : c = 1 / 27 ∨ c = 1 / 729) :
      (cubicPoly (3 : ℂ) (c : ℂ)).eval ((-(2 * Real.sqrt 6 / 3) - 1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [eval_cubicPoly] at h
    have hreal : (-(2 * Real.sqrt 6 / 3) - 1) ^ 3 + 3 * (-(2 * Real.sqrt 6 / 3) - 1) ^ 2 +
        (-(2 * Real.sqrt 6 / 3) - 1) + c = 0 := by exact_mod_cast h
    have hpoly : -(4 / 9 : ℝ) * Real.sqrt 6 + (1 + c) = 0 := by
      have hcub : (-(2 * Real.sqrt 6 / 3)) ^ 3 = -(16 / 9) * Real.sqrt 6 := by
        calc
          (-(2 * Real.sqrt 6 / 3)) ^ 3 = -8 * Real.sqrt 6 ^ 2 * Real.sqrt 6 / 27 := by ring
          _ = -8 * 6 * Real.sqrt 6 / 27 := by rw [hsq6]
          _ = -(16 / 9) * Real.sqrt 6 := by ring
      linarith [show (-(2 * Real.sqrt 6 / 3) - 1) ^ 3 + 3 * (-(2 * Real.sqrt 6 / 3) - 1) ^ 2 +
          (-(2 * Real.sqrt 6 / 3) - 1) + c =
          (-(2 * Real.sqrt 6 / 3)) ^ 3 - 2 * (-(2 * Real.sqrt 6 / 3)) + 1 + c by ring]
    have hsq_eq : (4 / 9 * Real.sqrt 6) ^ 2 = (1 + c) ^ 2 := by
      have h1 : 4 / 9 * Real.sqrt 6 = 1 + c := by linarith
      rw [h1]
    rw [mul_pow, hsq6] at hsq_eq
    rcases hc1 with rfl | rfl <;> norm_num at hsq_eq
  have hsq_cast : (((1 / 27 : ℝ) : ℂ) ^ 2) = (((1 / 729 : ℝ) : ℂ)) := by norm_num
  refine ⟨hΔ, hk_ne, hβ_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr1]; exact not_root_t1 (1 / 27) (Or.inl rfl)
  · rw [hr2]; exact not_root_t2 (1 / 27) (Or.inl rfl)
  · rw [hr3]; exact not_root_t1 (1 / 27) (Or.inl rfl)
  · rw [hr1, hsq_cast]; exact not_root_t1 (1 / 729) (Or.inr rfl)
  · rw [hr2, hsq_cast]; exact not_root_t2 (1 / 729) (Or.inr rfl)
  · rw [hr3, hsq_cast]; exact not_root_t1 (1 / 729) (Or.inr rfl)

end CubicCase4

end Papers.arxiv_2505_02155
