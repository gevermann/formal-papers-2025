module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15180.SingularityFormation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2511.15180`

This module provides concrete, machine-checked counterexamples on genuine carriers satisfying the
standing hypotheses of `arXiv:2511.15180` (`gamma3_Nov12.tex`, Section 3) for each discrepancy
recorded in `README.md#formalization-notes`:

1. **`erratum1_initial_weighted_gradient_factor` (`\eqref{3.2}`, line 351)**:
   For $\gamma > 3$ and $h_0'(r) \ne 0$, the literal `\eqref{3.2}` expression using $u_0'(r) \pm
   h_0'(r)$ disagrees with $\tilde{\alpha}|_{t=0}, \tilde{\beta}|_{t=0}$ defined in `\eqref{2.5}`
   and `\eqref{a3}` with coefficient $\frac{2}{\gamma - 1}$.
2. **`erratum2_lower_sound_speed_exponent_bound` (`\eqref{3.4}`, `\eqref{3.5}`, `\eqref{3.13}`,
   `\eqref{3.16}`, `\eqref{3.21}`, lines 360, 368–372, 478, 513, 548)**:
   For $\gamma > 3$ and $h \in (e^{-1}\underline{h}, \underline{h})$, one has
   $h^{-\frac{\gamma - 3}{2(\gamma - 1)}} > \underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}}$,
   falsifying bounds that replace $(e^{-1}\underline{h})^{-\frac{\gamma - 3}{2(\gamma - 1)}}$ by
   $\underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}}$.
3. **`erratum3_beta_threshold_and_gamma_above_three_estimate` (`\eqref{3.4}`, `\eqref{3.21}`,
   `\eqref{3.23}`, lines 360, 550, 563)**:
   (a) Along states satisfying $-(\underline{u} + \overline{h}) \le u \le -\overline{u}$ and
   $0 < h < \frac{1}{2}\overline{u}$, the lower bound in `\eqref{3.21}` can be strictly smaller
   than $\frac{m \underline{u}}{2 r_2}$ (the sharp bound is $\frac{m \overline{u}}{2 r_2}$).
   (b) For $\gamma > 3$, the inequality `\eqref{3.23}` can fail under `\eqref{3.1}` alone unless
   $\overline{h} \le \frac{1}{3(\gamma - 1)} \overline{u}$ holds.
4. **`erratum4_blowup_threshold_gamma_above_three` (`\eqref{3.26}`, `\eqref{3.28}`, lines 598,
   624)**:
   For $\gamma > 3$ and $\overline{h} > 1$, taking $\tilde{\beta}_0(r_*) = -N(T, r_*)$ without the
   factor $\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$ leaves
   $1 + \tilde{\beta}_0(r_*)\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t > 0$ at
   $t = 1 / N(T, r_*)$.

## Main declarations

- `Papers.arxiv_2511_15180.erratum1_initial_weighted_gradient_factor`
- `Papers.arxiv_2511_15180.erratum2_lower_sound_speed_exponent_bound`
- `Papers.arxiv_2511_15180.erratum3a_beta_threshold_denominator`
- `Papers.arxiv_2511_15180.erratum3b_gamma_above_three_bracket_sign`
- `Papers.arxiv_2511_15180.erratum4_blowup_threshold_gamma_above_three`

## Source correspondence

- `README.md#formalization-notes` (Items 1–4), referring to `arXiv:2511.15180`
  (`gamma3_Nov12.tex`, Section 3).

## Formalization Notes

- Companion counterexample witnesses for `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

/-! ### 1. Discrepancy in `\eqref{3.2}`: Missing $\frac{2}{\gamma - 1}$ Factor on $h_0'(r)$ -/

/-- Counterexample to `\eqref{3.2}` for $\gamma = 5 > 3$: with $m = 1$, $r = 1$, $h_0(x) = x$, and
$u_0(x) = -3$, the literal `\eqref{3.2}` expression using $u_0'(1) + h_0'(1)$ equals $\frac{5}{2}$,
whereas `weightedAlphaAt 1 5 h u 1 0` (defined via `\eqref{2.5}` and `\eqref{a3}`) equals $2$. -/
theorem erratum1_initial_weighted_gradient_factor :
    let m : ℕ := 1
    let γ : ℝ := 5
    let r : ℝ := 1
    let h : ℝ → ℝ → ℝ := fun x _ ↦ x
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ -3
    let literalAlpha0 :=
      (partialR u r 0 + partialR h r 0 +
        (m : ℝ) * h r 0 * u r 0 / (r * (u r 0 + h r 0))) * h r 0 ^ weightExponent γ
    weightedAlphaAt m γ h u r 0 = 2 ∧
      literalAlpha0 = 5 / 2 ∧
      weightedAlphaAt m γ h u r 0 ≠ literalAlpha0 := by
  intro m γ r h u literalAlpha0
  have hhr : partialR h r 0 = 1 := by
    rw [partialR_def]
    exact (hasDerivAt_id' r).deriv
  have hur : partialR u r 0 = 0 := by
    rw [partialR_def]
    exact (hasDerivAt_const r (-3 : ℝ)).deriv
  have h1 : weightedAlphaAt m γ h u r 0 = 2 := by
    rw [weightedAlphaAt_def]
    dsimp only [m, γ, r]
    rw [weightedAlpha_def, gradAlpha_def, charSpeed2_def, hhr, hur]
    dsimp only [h, u]
    norm_num
  have h2 : literalAlpha0 = 5 / 2 := by
    dsimp only [literalAlpha0, m, γ, r]
    rw [hhr, hur]
    dsimp only [h, u]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-! ### 2. Discrepancy in `\eqref{3.4}`, `\eqref{3.5}`, `\eqref{3.13}`, `\eqref{3.16}`,
`\eqref{3.21}`: $\underline{h}$ vs. $e^{-1}\underline{h}$ -/

/-- Counterexample showing that for $\gamma = 5 > 3$ and $\underline{h} = 1$, the point
$h = \frac{1}{2}$ lies inside the invariant-region interval $(e^{-1}\underline{h}, \underline{h})$
yet satisfies
$h^{-\frac{\gamma - 3}{2(\gamma - 1)}} > \underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}}$. -/
theorem erratum2_lower_sound_speed_exponent_bound :
    let γ : ℝ := 5
    let hBarLo : ℝ := 1
    let h : ℝ := 1 / 2
    Real.exp (-1) * hBarLo < h ∧
      h < hBarLo ∧
      hBarLo ^ (-weightExponent γ) < h ^ (-weightExponent γ) := by
  intro γ hBarLo h
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hpow_gt : (1 : ℝ) < (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (1 : ℝ) = (1 : ℝ) ^ (-(1 / 4 : ℝ)) := (Real.one_rpow _).symm
    conv_lhs => rw [h1]
    exact Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : -(1 / 4 : ℝ) < 0)
  refine ⟨by dsimp only [hBarLo, h]; linarith, by norm_num [h, hBarLo], ?_⟩
  dsimp only [γ, hBarLo, h]
  rw [weightExponent_def]
  norm_num
  exact hpow_gt

/-! ### 3. Discrepancies in `\eqref{3.4}`, `\eqref{3.21}`, and `\eqref{3.23}` -/

/-- Counterexample to the $2 m \underline{u}$ denominator in `\eqref{3.4}` and `\eqref{3.21}`:
for $m = 1$, $r = r_2 = 2$, $\overline{u} = 4$, $\underline{u} = 10$, $\overline{h} = 1$,
$u = -4$, and $h = 1$, all invariant-region inequalities hold yet
$\frac{-m c_1}{2 r c_2^2}(u^2 - h^2) = \frac{5}{12} < \frac{5}{2} = \frac{m \underline{u}}{2 r_2}$.
-/
theorem erratum3a_beta_threshold_denominator :
    let m : ℕ := 1
    let r : ℝ := 2
    let r₂ : ℝ := 2
    let hBarHi : ℝ := 1
    let uBarHi : ℝ := 4
    let uBarLo : ℝ := 10
    let u : ℝ := -4
    let h : ℝ := 1;
    -(uBarLo + hBarHi) ≤ u ∧ u ≤ -uBarHi ∧ 0 < h ∧ h < hBarHi + 1 ∧
      (-(m : ℝ) * charSpeed1 u h / (2 * r * charSpeed2 u h ^ 2)) * (u ^ 2 - h ^ 2) <
        (m : ℝ) * uBarLo / (2 * r₂) := by
  intro m r r₂ hBarHi uBarHi uBarLo u h
  refine ⟨by norm_num [uBarLo, hBarHi, u], by norm_num [u, uBarHi],
    by norm_num [h], by norm_num [h, hBarHi], ?_⟩
  rw [charSpeed1_def, charSpeed2_def]
  norm_num [m, r, r₂, uBarLo, u, h]

/-- Counterexample to `\eqref{3.23}` for $\gamma > 3$ without the weakly-sonic bound
$\overline{h} \le \frac{1}{3(\gamma - 1)}\overline{u}$: for $m = 1$, $\gamma = 41$,
$r = r_0 = 1$, $\overline{h} = 1$, $\overline{u} = 3$, $\underline{u} = \frac{31}{10}$,
$u = -3$, $h = 1$, and $\tilde{\alpha} = \alpha_* = \frac{41}{5}$, all hypotheses of `\eqref{3.1}`
and `\eqref{3.8}` hold yet the bracket in `\eqref{3.23}` is strictly negative ($-\frac{17}{5}$). -/
theorem erratum3b_gamma_above_three_bracket_sign :
    let m : ℕ := 1
    let γ : ℝ := 41
    let r : ℝ := 1
    let r₀ : ℝ := 1
    let hBarHi : ℝ := 1
    let uBarHi : ℝ := 3
    let uBarLo : ℝ := 31 / 10
    let u : ℝ := -3
    let h : ℝ := 1
    let αTilde : ℝ := alphaLowerStar m γ r₀ hBarHi uBarLo
    hBarHi < (1 / 2) * uBarHi ∧ uBarHi < uBarLo ∧
      ((γ + 1) / 4) * h ^ (-weightExponent γ) * αTilde +
        ((m : ℝ) * charSpeed1 u h / (2 * r * charSpeed2 u h ^ 2)) *
          (((γ - 1) / 2) * u ^ 2 - h ^ 2) < 0 := by
  intro m γ r r₀ hBarHi uBarHi uBarLo u h αTilde
  refine ⟨by norm_num [hBarHi, uBarHi], by norm_num [uBarHi, uBarLo], ?_⟩
  dsimp only [αTilde]
  rw [alphaLowerStar_def, charSpeed1_def, charSpeed2_def, weightExponent_def]
  norm_num [m, γ, r, r₀, hBarHi, uBarLo, u, h]

/-! ### 4. Discrepancy in `\eqref{3.26}`: Missing $\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$
Factor in the Blowup Threshold -/

/-- Counterexample to the unscaled blowup threshold `\eqref{3.26}` when $\gamma = 5 > 3$ and
$\overline{h} = 16$: with $r_1 = 2$, $r_* = \frac{5}{2}$, $\underline{u} = 4$,
$\overline{\beta} = 1$, and $T = \frac{1}{1000}$, we have $N(T, r_*) = 1000$, so setting
$\tilde{\beta}_0(r_*) = -N(T, r_*)$ leaves the Riccati blowup denominator
$1 + \tilde{\beta}_0(r_*)\,\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t$ strictly positive
($\frac{1}{2} > 0$) at $t = 1 / N(T, r_*)$. -/
theorem erratum4_blowup_threshold_gamma_above_three :
    let γ : ℝ := 5
    let r₁ : ℝ := 2
    let rStar : ℝ := 5 / 2
    let hBarHi : ℝ := 16
    let uBarLo : ℝ := 4
    let βBarHi : ℝ := 1
    let T : ℝ := 1 / 1000
    let N := blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar
    let βTilde0 := -N
    N = 1000 ∧
      0 < 1 + βTilde0 * hBarHi ^ (-weightExponent γ) * (1 / N) := by
  intro γ r₁ rStar hBarHi uBarLo βBarHi T N βTilde0
  have hN : N = 1000 := by
    dsimp only [N]
    rw [blowupConstantN_def, weightExponent_def]
    dsimp only [γ, r₁, rStar, hBarHi, uBarLo, βBarHi, T]
    norm_num
  refine ⟨hN, ?_⟩
  dsimp only [βTilde0]
  rw [hN, weightExponent_def]
  dsimp only [γ, hBarHi]
  norm_num

end

end

end Papers.arxiv_2511_15180
