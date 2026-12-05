module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17232.Defs
public import Papers.arxiv_2511_17232.ClassicalKernels
public import Papers.arxiv_2511_17232.CubicLinearKernel
public import Papers.arxiv_2511_17232.QuarticZeroDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quartic/Linear Kernels with Nonzero Derivative at $t = 1$ ($S_4$ and $S_{4/1}^4$)

Formalization of the first half of Section 4.2 (`arXiv:2511.17232v1`, lines 958–1008):

1. **Shared linear-denominator higher derivatives**: `divLinearDeriv1`, `divLinearDeriv2`,
   `divLinearDeriv3`, `continuousOn_divLinearDeriv1`, `continuousOn_divLinearDeriv2`,
   `divLinear_hasDerivAt`, `divLinear_deriv1_hasDerivAt`, and `divLinear_deriv2_hasDerivAt`.
2. **Quartic polynomial kernel (`S4`)**: cardinal interpolation, $C^1(\mathbb{R})$ regularity with
   slope `-(4 + 2 * a02 + a03)` at `t = 1`, exact $C^2(\mathbb{R})$ locus `(-3, 5/2)`, global
   $C^3(\mathbb{R})$ impossibility, partition of unity, $\int_{\mathbb{R}} S_4 = 1$, degeneration
   to `S3`, and exact characterizations of approximation orders `2` and `3` (failing `4`).
3. **First nonzero-derivative quartic/linear kernel (`S41_4`)**: specialization from `S41Branch2`,
   denominator positivity (`S41_4_inner_denom_pos`, `S41_4_outer_denom_pos`) for `-1 < a01`,
   cardinal interpolation, $C^1(\mathbb{R})$ slope at `t = 1`, degenerations to `S31`, `S3`, and
   `S4`, exact $C^2(\mathbb{R})$ characterization, global $C^3(\mathbb{R})$ impossibility,
   partition of unity, $\int_{\mathbb{R}} S_{4/1}^4 = 1$, and exact characterizations of
   approximation orders `2` and `3` (failing `4`).

## Formalization Notes

* Lines 1006–1007 and Table 1 (line 1058) state that $S^4_{4/1}$ can be made $C^3$ continuous
  for suitable $(a_{01}, a_{02}, a_{03})$. Under the unique $C^2$ constraints with `-1 < a01`,
  the left third derivative at `t = 2` is `18 / ((a01 + 1) * (a01 + 6)) > 0 ≠ 0`, so
  `not_contDiff_three_S41_4` proves $S^4_{4/1}$ is never $C^3(\mathbb{R})$.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology

/-! ### 1. Shared Higher-Derivative Helpers for Linear-Denominator Quotients -/

/-- First derivative formula for a quotient $N(r) / (c_0 + c_1 r)$ with linear denominator. -/
noncomputable def divLinearDeriv1 (N N1 : ℝ → ℝ) (c0 c1 r : ℝ) : ℝ :=
  (N1 r * (c0 + c1 * r) - c1 * N r) / (c0 + c1 * r) ^ 2

/-- Definitional unfolding of `divLinearDeriv1`. -/
theorem divLinearDeriv1_def (N N1 : ℝ → ℝ) (c0 c1 r : ℝ) :
    divLinearDeriv1 N N1 c0 c1 r =
      (N1 r * (c0 + c1 * r) - c1 * N r) / (c0 + c1 * r) ^ 2 := by rfl

/-- Second derivative formula for a quotient $N(r) / (c_0 + c_1 r)$ with linear denominator. -/
noncomputable def divLinearDeriv2 (N N1 N2 : ℝ → ℝ) (c0 c1 r : ℝ) : ℝ :=
  (N2 r * (c0 + c1 * r) ^ 2 - 2 * c1 * N1 r * (c0 + c1 * r) + 2 * c1 ^ 2 * N r) /
    (c0 + c1 * r) ^ 3

/-- Definitional unfolding of `divLinearDeriv2`. -/
theorem divLinearDeriv2_def (N N1 N2 : ℝ → ℝ) (c0 c1 r : ℝ) : divLinearDeriv2 N N1 N2 c0 c1 r =
    (N2 r * (c0 + c1 * r) ^ 2 - 2 * c1 * N1 r * (c0 + c1 * r) + 2 * c1 ^ 2 * N r) /
      (c0 + c1 * r) ^ 3 := by rfl

/-- Third derivative formula for a quotient $N(r) / (c_0 + c_1 r)$ with linear denominator. -/
noncomputable def divLinearDeriv3 (N N1 N2 N3 : ℝ → ℝ) (c0 c1 r : ℝ) : ℝ :=
  (N3 r * (c0 + c1 * r) ^ 3 - 3 * c1 * (N2 r * (c0 + c1 * r) ^ 2 -
    2 * c1 * N1 r * (c0 + c1 * r) + 2 * c1 ^ 2 * N r)) / (c0 + c1 * r) ^ 4

/-- Definitional unfolding of `divLinearDeriv3`. -/
theorem divLinearDeriv3_def (N N1 N2 N3 : ℝ → ℝ) (c0 c1 r : ℝ) :
    divLinearDeriv3 N N1 N2 N3 c0 c1 r =
      (N3 r * (c0 + c1 * r) ^ 3 - 3 * c1 * (N2 r * (c0 + c1 * r) ^ 2 -
        2 * c1 * N1 r * (c0 + c1 * r) + 2 * c1 ^ 2 * N r)) / (c0 + c1 * r) ^ 4 := by rfl

/-- Continuity on `s` of `divLinearDeriv1` when `N`, `N1` are continuous on `s` and the linear
denominator does not vanish on `s`. -/
theorem continuousOn_divLinearDeriv1 {N N1 : ℝ → ℝ} {c0 c1 : ℝ} {s : Set ℝ}
    (hN : ContinuousOn N s) (hN1 : ContinuousOn N1 s) (hD : ∀ r ∈ s, c0 + c1 * r ≠ 0) :
    ContinuousOn (divLinearDeriv1 N N1 c0 c1) s := by
  unfold divLinearDeriv1
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hD r hr)

/-- Continuity on `s` of `divLinearDeriv2` when `N`, `N1`, `N2` are continuous on `s` and the
linear denominator does not vanish on `s`. -/
theorem continuousOn_divLinearDeriv2 {N N1 N2 : ℝ → ℝ} {c0 c1 : ℝ} {s : Set ℝ}
    (hN : ContinuousOn N s) (hN1 : ContinuousOn N1 s) (hN2 : ContinuousOn N2 s)
    (hD : ∀ r ∈ s, c0 + c1 * r ≠ 0) :
    ContinuousOn (divLinearDeriv2 N N1 N2 c0 c1) s := by
  unfold divLinearDeriv2
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 3 (hD r hr)

private lemma hasDerivAt_lin (c0 c1 r : ℝ) : HasDerivAt (fun x ↦ c0 + c1 * x) c1 r := by
  simpa using ((hasDerivAt_id' r).const_mul c1).const_add c0

/-- First derivative `HasDerivAt` for `x ↦ N x / (c0 + c1 * x)` at `r` when `c0 + c1 * r ≠ 0`. -/
theorem divLinear_hasDerivAt {N N1 : ℝ → ℝ} {c0 c1 r : ℝ}
    (hN1 : HasDerivAt N (N1 r) r) (hD : c0 + c1 * r ≠ 0) :
    HasDerivAt (fun x ↦ N x / (c0 + c1 * x)) (divLinearDeriv1 N N1 c0 c1 r) r := by
  refine (hN1.div (hasDerivAt_lin c0 c1 r) hD).congr_deriv ?_
  rw [divLinearDeriv1_def]; ring

/-- Second derivative `HasDerivAt` for `divLinearDeriv1 N N1 c0 c1` at `r` when
`c0 + c1 * r ≠ 0`. -/
theorem divLinear_deriv1_hasDerivAt {N N1 N2 : ℝ → ℝ} {c0 c1 r : ℝ}
    (hN1 : HasDerivAt N (N1 r) r) (hN2 : HasDerivAt N1 (N2 r) r) (hD : c0 + c1 * r ≠ 0) :
    HasDerivAt (divLinearDeriv1 N N1 c0 c1) (divLinearDeriv2 N N1 N2 c0 c1 r) r := by
  unfold divLinearDeriv1
  have hlin := hasDerivAt_lin c0 c1 r
  refine (((hN2.fun_mul hlin).fun_sub (hN1.const_mul c1)).div (hlin.fun_pow 2)
    (pow_ne_zero 2 hD)).congr_deriv ?_
  rw [divLinearDeriv2_def, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hD)) (pow_ne_zero 3 hD)]
  ring

/-- Third derivative `HasDerivAt` for `divLinearDeriv2 N N1 N2 c0 c1` at `r` when
`c0 + c1 * r ≠ 0`. -/
theorem divLinear_deriv2_hasDerivAt {N N1 N2 N3 : ℝ → ℝ} {c0 c1 r : ℝ}
    (hN1 : HasDerivAt N (N1 r) r) (hN2 : HasDerivAt N1 (N2 r) r)
    (hN3 : HasDerivAt N2 (N3 r) r) (hD : c0 + c1 * r ≠ 0) :
    HasDerivAt (divLinearDeriv2 N N1 N2 c0 c1) (divLinearDeriv3 N N1 N2 N3 c0 c1 r) r := by
  unfold divLinearDeriv2
  have hlin := hasDerivAt_lin c0 c1 r
  have hnum := ((hN3.fun_mul (hlin.fun_pow 2)).fun_sub
    ((hN2.const_mul (2 * c1)).fun_mul hlin)).fun_add (hN1.const_mul (2 * c1 ^ 2))
  refine (hnum.div (hlin.fun_pow 3) (pow_ne_zero 3 hD)).congr_deriv ?_
  rw [divLinearDeriv3_def, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hD)) (pow_ne_zero 4 hD)]
  ring

private noncomputable def poly4 (c0 c1 c2 c3 c4 r : ℝ) : ℝ :=
  c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4
private noncomputable def poly4D1 (c1 c2 c3 c4 r : ℝ) : ℝ :=
  c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3
private noncomputable def poly4D2 (c2 c3 c4 r : ℝ) : ℝ :=
  2 * c2 + 6 * c3 * r + 12 * c4 * r ^ 2
private noncomputable def poly4D3 (c3 c4 r : ℝ) : ℝ := 6 * c3 + 24 * c4 * r

private lemma continuousOn_poly4 (c0 c1 c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4 c0 c1 c2 c3 c4) s := by unfold poly4; fun_prop
private lemma continuousOn_poly4D1 (c1 c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4D1 c1 c2 c3 c4) s := by unfold poly4D1; fun_prop
private lemma continuousOn_poly4D2 (c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4D2 c2 c3 c4) s := by unfold poly4D2; fun_prop

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4 c0 c1 c2 c3 c4) (poly4D1 c1 c2 c3 c4 r) r := by
  refine ((((((hasDerivAt_id' r).const_mul c1).const_add c0).fun_add
    ((hasDerivAt_pow 2 r).const_mul c2)).fun_add ((hasDerivAt_pow 3 r).const_mul c3)).fun_add
    ((hasDerivAt_pow 4 r).const_mul c4)).congr_deriv (by simp [poly4D1]; ring)

private lemma hasDerivAt_poly4D1 (c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4D1 c1 c2 c3 c4) (poly4D2 c2 c3 c4 r) r := by
  refine (((((hasDerivAt_id' r).const_mul (2 * c2)).const_add c1).fun_add
    ((hasDerivAt_pow 2 r).const_mul (3 * c3))).fun_add
    ((hasDerivAt_pow 3 r).const_mul (4 * c4))).congr_deriv (by simp [poly4D2]; ring)

private lemma hasDerivAt_poly4D2 (c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4D2 c2 c3 c4) (poly4D3 c3 c4 r) r := by
  refine ((((hasDerivAt_id' r).const_mul (6 * c3)).const_add (2 * c2)).fun_add
    ((hasDerivAt_pow 2 r).const_mul (12 * c4))).congr_deriv (by simp [poly4D3]; ring)

private lemma radialKernel_contDiff_two_conds {p₀ p₁ d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hc2 : ContDiff ℝ 2 (radialKernel p₀ p₁)) : dd₀ 1 = dd₁ 1 ∧ dd₁ 2 = 0 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
  have hcont1 := hc2.2.2.continuous; have hdiff1 := hc2.2.2.differentiable one_ne_zero
  have hL1 := hasDerivWithinAt_deriv_Iic (by norm_num : (0 : ℝ) < 1) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_inner_of_Icc h01 hx.1.le hx.2.le)
    (fun x hx ↦ hp₀ x ⟨hx.1.le, hx.2.le⟩) (hd₀ 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  have hR1 := hasDerivWithinAt_deriv_Ici (by norm_num : (1 : ℝ) < 2) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (hd₁ 1 ⟨le_rfl, by norm_num⟩).hasDerivWithinAt
  have hL2 := hasDerivWithinAt_deriv_Iic (by norm_num : (1 : ℝ) < 2) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (hd₁ 2 ⟨by norm_num, le_rfl⟩).hasDerivWithinAt
  have hR2 : HasDerivWithinAt (deriv (radialKernel p₀ p₁)) 0 (Ici 2) 2 := by
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 x,
        radialDeriv_eq_zero_of_two_le _ _ (le_trans (mem_Ici.mp hx) (le_abs_self x))]
    · rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 2, radialDeriv_two]
  exact ⟨((uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _
      (hdiff1 1).hasDerivAt.hasDerivWithinAt hL1).symm.trans
    ((uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ (hdiff1 1).hasDerivAt.hasDerivWithinAt hR1),
    ((uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _
      (hdiff1 2).hasDerivAt.hasDerivWithinAt hL2).symm.trans
    ((uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ (hdiff1 2).hasDerivAt.hasDerivWithinAt hR2)⟩

private lemma not_contDiff_three_radialKernel_at_two {p₀ p₁ d₁ dd₁ : ℝ → ℝ} {v : ℝ}
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (h12 : p₁ 2 = 0) (hdd₁ : HasDerivWithinAt dd₁ v (Iic 2) 2) (hv : v ≠ 0)
    (hc3 : ContDiff ℝ 3 (radialKernel p₀ p₁)) : False := by
  have hcont2 : ContinuousAt (iteratedDeriv 2 (radialKernel p₀ p₁)) 2 :=
    (hc3.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
  have hL := hasDerivWithinAt_iteratedDeriv_two_Iic (by norm_num : (1 : ℝ) < 2) hcont2
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (fun x hx ↦ hd₁ x ⟨hx.1.le, hx.2.le⟩) hdd₁
  have hgt2 : ∀ x : ℝ, 2 < x → iteratedDeriv 2 (radialKernel p₀ p₁) x = 0 := fun x hx ↦ by
    have hev : radialKernel p₀ p₁ =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans (mem_Ioi.mp hy).le (le_abs_self y))
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_zero]
  have h2_eq_0 : iteratedDeriv 2 (radialKernel p₀ p₁) 2 = 0 := by
    have _ : (𝓝[Ioi (2 : ℝ)] (2 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have htend : Tendsto (iteratedDeriv 2 (radialKernel p₀ p₁)) (𝓝[Ioi 2] 2) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hgt2 x (mem_Ioi.mp hx)).symm
    exact tendsto_nhds_unique hcont2.continuousWithinAt htend
  have hR : HasDerivWithinAt (iteratedDeriv 2 (radialKernel p₀ p₁)) 0 (Ici 2) 2 :=
    (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ (mem_Ici.mp hx).eq_or_lt.elim (fun h ↦ h ▸ h2_eq_0) (hgt2 x)) h2_eq_0
  exact not_contDiff_three_of_thirdDeriv_jump hL hR hv hc3

/-! ### 2. Quartic Polynomial Interpolation Kernel ($S_4$) -/

/-- The 2-parameter $C^1$ piecewise quartic polynomial interpolation kernel
$S_4(a_{02}, a_{03}, t)$ supported on $[-2, 2]$ (equation (986) of the source). -/
noncomputable def S4 (a02 a03 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2 + (1 + a02 + a03) * r ^ 3))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 3 * a02 + 2 * a03 - (1 + a02 + a03) * r)) t

/-- Definitional unfolding of `S4`. -/
theorem S4_def (a02 a03 t : ℝ) :
    S4 a02 a03 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2 + (1 + a02 + a03) * r ^ 3))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 3 * a02 + 2 * a03 - (1 + a02 + a03) * r)) t := by
  rfl

/-- Evenness of `S4`. -/
@[simp] theorem S4_neg (a02 a03 t : ℝ) : S4 a02 a03 (-t) = S4 a02 a03 t := by simp [S4_def]

/-- Value of `S4` at `0`. -/
@[simp] theorem S4_zero (a02 a03 : ℝ) : S4 a02 a03 0 = 1 := by simp [S4_def]

/-- Value of `S4` at `1`. -/
@[simp] theorem S4_one (a02 a03 : ℝ) : S4 a02 a03 1 = 0 := by simp [S4_def]

/-- Value of `S4` at `2`. -/
@[simp] theorem S4_two (a02 a03 : ℝ) : S4 a02 a03 2 = 0 := by simp [S4_def]

/-- At $a_{03} = -1 - a_{02}$, `S4` degenerates to the cubic interpolation kernel `S3 a02`. -/
theorem S4_eq_S3 (a02 : ℝ) : S4 a02 (-1 - a02) = S3 a02 := by
  ext t; rw [S4_def, S3_def]
  exact congr_fun (radialKernel_congr (fun r _ ↦ by ring) (fun r _ ↦ by ring)) t

/-- At $(a_{02}, a_{03}) = (-5/2, 3/2)$, `S4` equals Keys's cubic kernel `S3 (-5 / 2)`. -/
theorem S4_neg_five_halves_eq_S3 : S4 (-5 / 2) (3 / 2) = S3 (-5 / 2) := by
  rw [show (3 / 2 : ℝ) = -1 - (-5 / 2) by norm_num, S4_eq_S3]

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S4`. -/
theorem hasSincInterp_S4 (a02 a03 : ℝ) : HasSincInterp (S4 a02 a03) := by
  rw [show S4 a02 a03 = _ from funext (S4_def a02 a03)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

private lemma s4_poly_eq (a02 a03 : ℝ) :
    let A0 := 5 + 3 * a02 + 2 * a03; let B0 := -(1 + a02 + a03)
    (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2 + (1 + a02 + a03) * r ^ 3)) =
        poly4 1 0 a02 a03 (-1 - a02 - a03) ∧
      (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 3 * a02 + 2 * a03 - (1 + a02 + a03) * r)) =
        poly4 (4 * A0) (-8 * A0 + 4 * B0) (5 * A0 - 8 * B0) (-A0 + 5 * B0) (-B0) := by
  constructor <;> (ext r; simp only [poly4]; ring)

private lemma s4_deriv_match (a02 a03 : ℝ) :
    let A0 := 5 + 3 * a02 + 2 * a03; let B0 := -(1 + a02 + a03)
    let p₀ := poly4 1 0 a02 a03 (-1 - a02 - a03)
    let p₁ := poly4 (4 * A0) (-8 * A0 + 4 * B0) (5 * A0 - 8 * B0) (-A0 + 5 * B0) (-B0)
    let d₀ := poly4D1 0 a02 a03 (-1 - a02 - a03)
    let d₁ := poly4D1 (-8 * A0 + 4 * B0) (5 * A0 - 8 * B0) (-A0 + 5 * B0) (-B0)
    p₀ 1 = p₁ 1 ∧ p₁ 2 = 0 ∧ d₀ 0 = 0 ∧ d₀ 1 = d₁ 1 ∧ d₁ 2 = 0 ∧
      d₁ 1 = -(4 + 2 * a02 + a03) := by
  simp only [poly4, poly4D1]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Global $C^1(\mathbb{R})$ regularity of `S4 a02 a03`. -/
theorem contDiff_one_S4 (a02 a03 : ℝ) : ContDiff ℝ 1 (S4 a02 a03) := by
  obtain ⟨hp0, hp1⟩ := s4_poly_eq a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s4_deriv_match a02 a03
  rw [show S4 a02 a03 = _ from funext (S4_def a02 a03), hp0, hp1]
  exact contDiff_one_radialKernel
    (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r)
    (continuousOn_poly4D1 _ _ _ _ _) (continuousOn_poly4D1 _ _ _ _ _) h01 h12 hd0 hd1 hd2

/-- First derivative of `S4 a02 a03` at $t = 1$ equals `-(4 + 2 * a02 + a03)`. -/
theorem deriv_S4_one (a02 a03 : ℝ) : deriv (S4 a02 a03) 1 = -(4 + 2 * a02 + a03) := by
  obtain ⟨hp0, hp1⟩ := s4_poly_eq a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, hslope⟩ := s4_deriv_match a02 a03
  rw [show S4 a02 a03 = _ from funext (S4_def a02 a03), hp0, hp1, deriv_radialKernel
    (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r)
    h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  exact hslope

/-- Exact characterization of $C^2(\mathbb{R})$ regularity for `S4 a02 a03`: it holds if and
only if $a_{02} = -3$ and $a_{03} = 5/2$. -/
theorem contDiff_two_S4_iff (a02 a03 : ℝ) :
    ContDiff ℝ 2 (S4 a02 a03) ↔ a02 = -3 ∧ a03 = 5 / 2 := by
  obtain ⟨hp0, hp1⟩ := s4_poly_eq a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s4_deriv_match a02 a03
  let A0 := 5 + 3 * a02 + 2 * a03; let B0 := -(1 + a02 + a03)
  let dd₀ := poly4D2 a02 a03 (-1 - a02 - a03)
  let dd₁ := poly4D2 (5 * A0 - 8 * B0) (-A0 + 5 * B0) (-B0)
  rw [show S4 a02 a03 = _ from funext (S4_def a02 a03), hp0, hp1]
  constructor
  · intro hc2
    obtain ⟨hdd1, hdd2⟩ := radialKernel_contDiff_two_conds
      (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r)
      (fun r _ ↦ hasDerivAt_poly4D1 _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4D1 _ _ _ _ r)
      h01 h12 hd0 hd1 hd2 hc2
    have h1eq : dd₀ 1 - dd₁ 1 = -2 * (10 * a02 + 6 * a03 + 15) := by
      simp only [dd₀, dd₁, A0, B0, poly4D2]; ring
    have h2eq : dd₁ 2 = -2 * (a02 + 3) := by simp only [dd₁, A0, B0, poly4D2]; ring
    dsimp only [dd₀, dd₁, A0, B0] at h1eq h2eq; rw [hdd1, sub_self] at h1eq; rw [hdd2] at h2eq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact contDiff_two_radialKernel
      (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r)
      (fun r _ ↦ hasDerivAt_poly4D1 _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4D1 _ _ _ _ r)
      (continuousOn_poly4D2 _ _ _ _) (continuousOn_poly4D2 _ _ _ _) h01 h12 hd0 hd1 hd2
      (by simp only [poly4D2]; norm_num) (by simp only [poly4D2]; norm_num)

/-- `S4 a02 a03` is never globally $C^3(\mathbb{R})$ for any `(a02, a03)`. -/
theorem not_contDiff_three_S4 (a02 a03 : ℝ) : ¬ ContDiff ℝ 3 (S4 a02 a03) := by
  intro hc3
  obtain ⟨rfl, rfl⟩ := (contDiff_two_S4_iff a02 a03).mp (hc3.of_le (by norm_num))
  obtain ⟨hp0, hp1⟩ := s4_poly_eq (-3 : ℝ) (5 / 2 : ℝ)
  obtain ⟨_, h12, _, _, _, _⟩ := s4_deriv_match (-3 : ℝ) (5 / 2 : ℝ)
  rw [show S4 (-3) (5 / 2) = _ from funext (S4_def _ _), hp0, hp1] at hc3
  let A0 := 5 + 3 * (-3 : ℝ) + 2 * (5 / 2 : ℝ); let B0 := -(1 + (-3 : ℝ) + (5 / 2 : ℝ))
  refine not_contDiff_three_radialKernel_at_two (v := 3)
    (fun r _ ↦ hasDerivAt_poly4 _ _ _ _ _ r) (fun r _ ↦ hasDerivAt_poly4D1 _ _ _ _ r)
    h12 ?_ (by norm_num) hc3
  convert (hasDerivAt_poly4D2 (5 * A0 - 8 * B0) (-A0 + 5 * B0) (-B0) 2).hasDerivWithinAt using 1
  simp only [poly4D3, A0, B0]; norm_num

/-- `S4 a02 a03` satisfies the pointwise partition of unity property for every `(a02, a03)`. -/
theorem hasPartitionOfUnity_S4 (a02 a03 : ℝ) : HasPartitionOfUnity (S4 a02 a03) := by
  rw [show S4 a02 a03 = _ from funext (S4_def a02 a03)]
  exact hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t _ ↦ by ring

/-- `S4 a02 a03` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_4 = 1$. -/
theorem integrable_S4_and_integral_eq_one (a02 a03 : ℝ) :
    Integrable (S4 a02 a03) ∧ ∫ t : ℝ, S4 a02 a03 t = 1 :=
  integral_radialKernel_eq_one_of_partition (contDiff_one_S4 a02 a03).continuous
    (hasPartitionOfUnity_S4 a02 a03)

/-- On the line $a_{03} = (-7 - 4 a_{02}) / 2$, `S4` attains approximation order `2`. -/
theorem hasApproxOrder_two_S4 (a02 : ℝ) : HasApproxOrder (S4 a02 ((-7 - 4 * a02) / 2)) 2 := by
  obtain ⟨hint, hne⟩ := integrable_S4_and_integral_eq_one a02 ((-7 - 4 * a02) / 2)
  rw [show S4 a02 ((-7 - 4 * a02) / 2) = _ from funext (S4_def a02 _)] at hint hne ⊢
  refine hasApproxOrder_radialKernel_of_moments hint (by rw [hne]; norm_num) fun k hk ↦ ?_
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · refine ⟨1, fun t ht ↦ ?_⟩; rw [radialKernel_moment_eq (by ring) (by ring) 0 ht.1 ht.2]; ring
  · refine ⟨0, fun t ht ↦ ?_⟩; rw [radialKernel_moment_eq (by ring) (by ring) 1 ht.1 ht.2]; ring

/-- Characterization of approximation order `2` for `S4 a02 a03`: it holds if and only if
$a_{03} = (-7 - 4 a_{02}) / 2$. -/
theorem hasApproxOrder_two_S4_iff (a02 a03 : ℝ) :
    HasApproxOrder (S4 a02 a03) 2 ↔ a03 = (-7 - 4 * a02) / 2 := by
  constructor
  · intro hao
    have hcont := (contDiff_one_S4 a02 a03).continuous
    rw [show S4 a02 a03 = _ from funext (S4_def a02 a03)] at hcont hao
    have hm := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont (by norm_num) (by ring) hao
      (t := 1 / 4) ⟨by norm_num, by norm_num⟩
    rw [radialKernel_moment_eq (by ring) (by ring) 1 (by norm_num) (by norm_num)] at hm
    linarith
  · rintro rfl; exact hasApproxOrder_two_S4 a02

/-- Characterization of approximation order `3` for `S4 a02 a03`: it holds if and only if
$a_{02} = -5/2$ and $a_{03} = 3/2$ (where `S4` coincides with `S3 (-5 / 2)`). -/
theorem hasApproxOrder_three_S4_iff (a02 a03 : ℝ) :
    HasApproxOrder (S4 a02 a03) 3 ↔ a02 = -5 / 2 ∧ a03 = 3 / 2 := by
  constructor
  · intro hao3
    have ha03 := (hasApproxOrder_two_S4_iff a02 a03).mp (hasApproxOrder_mono (by norm_num) hao3)
    subst ha03
    have hcont := (contDiff_one_S4 a02 ((-7 - 4 * a02) / 2)).continuous
    rw [show S4 a02 ((-7 - 4 * a02) / 2) = _ from funext (S4_def a02 _)] at hcont hao3
    have hm := moment_eq_zero_of_hasApproxOrder (k := 2) (by norm_num) hcont
      (by norm_num) (by ring) hao3 (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [radialKernel_moment_eq (by ring) (by ring) 2 (by norm_num) (by norm_num)] at hm
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rw [S4_neg_five_halves_eq_S3]; exact hasApproxOrder_three_S3

/-- No quartic polynomial kernel `S4 a02 a03` attains approximation order `4` (`3` is the highest
achievable order). -/
theorem not_hasApproxOrder_four_S4 (a02 a03 : ℝ) : ¬ HasApproxOrder (S4 a02 a03) 4 := by
  intro hao4
  obtain ⟨rfl, rfl⟩ :=
    (hasApproxOrder_three_S4_iff a02 a03).mp (hasApproxOrder_mono (by norm_num) hao4)
  rw [S4_neg_five_halves_eq_S3] at hao4
  exact not_hasApproxOrder_four_S3_neg_five_halves hao4

/-! ### 3. First Nonzero-Derivative Quartic/Linear Kernel ($S_{4/1}^4$) -/

/-- Constant coefficient $A$ in the outer numerator of `S41_4` (line 977 of the source). -/
noncomputable def s41_4A (a01 a02 a03 : ℝ) : ℝ :=
  5 - a01 - 3 * a01 ^ 2 + 3 * a02 - 3 * a01 * a02 + 2 * a03 - a01 * a03

/-- Definitional unfolding of `s41_4A`. -/
theorem s41_4A_def (a01 a02 a03 : ℝ) :
    s41_4A a01 a02 a03 =
      5 - a01 - 3 * a01 ^ 2 + 3 * a02 - 3 * a01 * a02 + 2 * a03 - a01 * a03 := by rfl

/-- Linear coefficient $B$ in the outer numerator of `S41_4` (line 978 of the source). -/
noncomputable def s41_4B (a01 a02 a03 : ℝ) : ℝ :=
  -1 + 4 * a01 + 3 * a01 ^ 2 - a02 + 3 * a01 * a02 - a03 + a01 * a03

/-- Definitional unfolding of `s41_4B`. -/
theorem s41_4B_def (a01 a02 a03 : ℝ) :
    s41_4B a01 a02 a03 =
      -1 + 4 * a01 + 3 * a01 ^ 2 - a02 + 3 * a01 * a02 - a03 + a01 * a03 := by rfl

/-- The first 3-parameter $C^1$ quartic/linear interpolation kernel
$S_{4/1}^4(a_{01}, a_{02}, a_{03}, t)$ with nonzero derivative at $t = 1$ (equation (967) of the
source). -/
noncomputable def S41_4 (a01 a02 a03 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * r) /
      ((1 + a01) * (1 - a01 + a01 * r))) t

/-- Definitional unfolding of `S41_4`. -/
theorem S41_4_def (a01 a02 a03 t : ℝ) :
    S41_4 a01 a02 a03 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
          (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 * (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * r) /
          ((1 + a01) * (1 - a01 + a01 * r))) t := by rfl

/-- Evenness of `S41_4`. -/
@[simp] theorem S41_4_neg (a01 a02 a03 t : ℝ) : S41_4 a01 a02 a03 (-t) = S41_4 a01 a02 a03 t := by
  simp [S41_4_def]

/-- Value of `S41_4` at `0`. -/
@[simp] theorem S41_4_zero (a01 a02 a03 : ℝ) : S41_4 a01 a02 a03 0 = 1 := by simp [S41_4_def]

/-- Value of `S41_4` at `1`. -/
@[simp] theorem S41_4_one (a01 a02 a03 : ℝ) : S41_4 a01 a02 a03 1 = 0 := by simp [S41_4_def]

/-- Value of `S41_4` at `2`. -/
@[simp] theorem S41_4_two (a01 a02 a03 : ℝ) : S41_4 a01 a02 a03 2 = 0 := by simp [S41_4_def]

/-- Derivation of `S41_4` from `S41Branch2`: when `-1 + a01 ^ 2 ≠ 0` and
`branch2Denom a01 a02 a03 ≠ 0`, substituting the solution of lines 960–963 specializes
`S41Branch2` to `S41_4`. -/
theorem S41Branch2_eq_S41_4 {a01 a02 a03 a10 a11 : ℝ}
    (ha : -1 + a01 ^ 2 ≠ 0) (hD : branch2Denom a01 a02 a03 ≠ 0)
    (ha10 : a10 = 4 * (-5 + a01 + 3 * a01 ^ 2 - 3 * a02 + 3 * a01 * a02 - 2 * a03 +
      a01 * a03) / (-1 + a01 ^ 2))
    (ha11 : a11 = 4 * (-11 + 6 * a01 + 9 * a01 ^ 2 - 7 * a02 + 9 * a01 * a02 - 5 * a03 +
      3 * a01 * a03) / (1 - a01 ^ 2)) :
    S41Branch2 a01 a02 a03 a10 a11 = S41_4 a01 a02 a03 := by
  have ha_sub : 1 - a01 ≠ 0 := fun h ↦ ha (by linear_combination -(1 + a01) * h)
  have ha_add : 1 + a01 ≠ 0 := fun h ↦ ha (by linear_combination -(1 - a01) * h)
  have ha10' : (-1 + a01 ^ 2) * a10 =
      4 * (-5 + a01 + 3 * a01 ^ 2 - 3 * a02 + 3 * a01 * a02 - 2 * a03 + a01 * a03) := by
    rw [ha10, mul_div_cancel₀ _ ha]
  have ha11' : (-1 + a01 ^ 2) * a11 = -4 * (-11 + 6 * a01 + 9 * a01 ^ 2 - 7 * a02 +
      9 * a01 * a02 - 5 * a03 + 3 * a01 * a03) := by
    rw [ha11, show (1 - a01 ^ 2 : ℝ) = -(-1 + a01 ^ 2) by ring, div_neg, mul_neg,
      mul_div_cancel₀ _ ha]; ring
  have hb11 : branch2B11 a01 a02 a03 a10 a11 = a01 / (1 - a01) := by
    rw [branch2B11_def, div_eq_div_iff (mul_ne_zero (by norm_num) hD) ha_sub, branch2Denom_def]
    apply mul_right_cancel₀ ha
    linear_combination (3 + 3 * a01) * (1 - a01) * ha10' + (1 + a01) * (1 - a01) * ha11'
  ext t; rw [S41Branch2_def, S41_4_def]
  refine congr_fun (radialKernel_congr (fun _ _ ↦ rfl) (fun r _ ↦ ?_)) t
  have hnum_rel : (1 + a01) * (1 - a01) * (a10 + (2 * a10 + a11) * r) =
      4 * (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * r) := by
    rw [s41_4A_def, s41_4B_def]; linear_combination -(1 + 2 * r) * ha10' - r * ha11'
  have hden_eq : 4 * (1 + a01 / (1 - a01) * r) = 4 * (1 - a01 + a01 * r) / (1 - a01) := by
    rw [eq_div_iff ha_sub]; linear_combination 4 * r * div_mul_cancel₀ a01 ha_sub
  rw [hb11, hden_eq]
  by_cases hden : 1 - a01 + a01 * r = 0
  · rw [hden, mul_zero, zero_div, mul_zero, div_zero, div_zero]
  · rw [div_div_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (by norm_num) hden) (mul_ne_zero ha_add hden)]
    linear_combination (1 - r) * (2 - r) ^ 2 * (1 - a01 + a01 * r) * hnum_rel

/-- Strict positivity of the inner denominator `1 + a01 * r` on $[0, 1]$ for `-1 < a01`. -/
theorem S41_4_inner_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 + a01 * r := S31_inner_den_pos ha ⟨hr0, hr1⟩

/-- Strict positivity of the outer denominator `(1 + a01) * (1 - a01 + a01 * r)` on $[1, 2]$ for
`-1 < a01`. -/
theorem S41_4_outer_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    0 < (1 + a01) * (1 - a01 + a01 * r) :=
  mul_pos (by linarith) (S31_outer_den_pos ha ⟨hr1, hr2⟩)

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S41_4`. -/
theorem hasSincInterp_S41_4 (a01 a02 a03 : ℝ) : HasSincInterp (S41_4 a01 a02 a03) := by
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

private lemma s41_4_hd0_ne {a01 : ℝ} (ha : -1 < a01) : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0 :=
  fun r hr ↦ (S41_4_inner_denom_pos ha (r := r) hr.1 hr.2).ne'

private lemma s41_4_hd1_ne {a01 : ℝ} (ha : -1 < a01) :
    ∀ r ∈ Icc (1 : ℝ) 2, (1 + a01) * (1 - a01) + (1 + a01) * a01 * r ≠ 0 := fun r hr ↦ by
  rw [show (1 + a01) * (1 - a01) + (1 + a01) * a01 * r = (1 + a01) * (1 - a01 + a01 * r) by ring]
  exact (S41_4_outer_denom_pos ha hr.1 hr.2).ne'

private noncomputable def s41N0 (a01 a02 a03 : ℝ) := poly4 1 a01 a02 a03 (-1 - a01 - a02 - a03)
private noncomputable def s41N01 (a01 a02 a03 : ℝ) := poly4D1 a01 a02 a03 (-1 - a01 - a02 - a03)
private noncomputable def s41N02 (a01 a02 a03 : ℝ) := poly4D2 a02 a03 (-1 - a01 - a02 - a03)

private noncomputable def s41N1 (a01 a02 a03 : ℝ) := let A := s41_4A a01 a02 a03;
  let B := s41_4B a01 a02 a03; poly4 (4 * A) (-8 * A + 4 * B) (5 * A - 8 * B) (-A + 5 * B) (-B)
private noncomputable def s41N11 (a01 a02 a03 : ℝ) := let A := s41_4A a01 a02 a03;
  let B := s41_4B a01 a02 a03; poly4D1 (-8 * A + 4 * B) (5 * A - 8 * B) (-A + 5 * B) (-B)
private noncomputable def s41N12 (a01 a02 a03 : ℝ) := let A := s41_4A a01 a02 a03;
  let B := s41_4B a01 a02 a03; poly4D2 (5 * A - 8 * B) (-A + 5 * B) (-B)
private noncomputable def s41N13 (a01 a02 a03 : ℝ) := let A := s41_4A a01 a02 a03;
  let B := s41_4B a01 a02 a03; poly4D3 (-A + 5 * B) (-B)

private lemma s41_4_deriv0 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ s41N0 a01 a02 a03 x / (1 + a01 * x))
      (divLinearDeriv1 (s41N0 a01 a02 a03) (s41N01 a01 a02 a03) 1 a01 r) r :=
  fun r hr ↦ divLinear_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r) (s41_4_hd0_ne ha r hr)

private lemma s41_4_deriv1 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (1 : ℝ) 2,
      HasDerivAt (fun x ↦ s41N1 a01 a02 a03 x / ((1 + a01) * (1 - a01) + (1 + a01) * a01 * x))
        (divLinearDeriv1 (s41N1 a01 a02 a03) (s41N11 a01 a02 a03)
          ((1 + a01) * (1 - a01)) ((1 + a01) * a01) r) r :=
  fun r hr ↦ divLinear_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r) (s41_4_hd1_ne ha r hr)

private lemma s41_4_dderiv0 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt
      (divLinearDeriv1 (s41N0 a01 a02 a03) (s41N01 a01 a02 a03) 1 a01)
      (divLinearDeriv2 (s41N0 a01 a02 a03) (s41N01 a01 a02 a03) (s41N02 a01 a02 a03) 1 a01 r) r :=
  fun r hr ↦ divLinear_deriv1_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r)
    (hasDerivAt_poly4D1 _ _ _ _ r) (s41_4_hd0_ne ha r hr)

private lemma s41_4_dderiv1 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt
      (divLinearDeriv1 (s41N1 a01 a02 a03) (s41N11 a01 a02 a03)
        ((1 + a01) * (1 - a01)) ((1 + a01) * a01))
      (divLinearDeriv2 (s41N1 a01 a02 a03) (s41N11 a01 a02 a03) (s41N12 a01 a02 a03)
        ((1 + a01) * (1 - a01)) ((1 + a01) * a01) r) r :=
  fun r hr ↦ divLinear_deriv1_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r)
    (hasDerivAt_poly4D1 _ _ _ _ r) (s41_4_hd1_ne ha r hr)

private lemma s41_4_poly_eq (a01 a02 a03 : ℝ) :
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
        (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r)) =
      (fun r ↦ s41N0 a01 a02 a03 r / (1 + a01 * r)) ∧
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * r) /
        ((1 + a01) * (1 - a01 + a01 * r))) =
      (fun r ↦ s41N1 a01 a02 a03 r / ((1 + a01) * (1 - a01) + (1 + a01) * a01 * r)) := by
  refine ⟨?_, ?_⟩
  · ext r; congr 1; simp only [s41N0, poly4]; ring
  · ext r; congr 1 <;> [simp only [s41N1, poly4]; skip] <;> ring

private lemma s41_4_deriv_match {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    let d₀ := divLinearDeriv1 (s41N0 a01 a02 a03) (s41N01 a01 a02 a03) 1 a01
    let d₁ := divLinearDeriv1 (s41N1 a01 a02 a03) (s41N11 a01 a02 a03)
      ((1 + a01) * (1 - a01)) ((1 + a01) * a01)
    s41N0 a01 a02 a03 1 / (1 + a01 * 1) =
        s41N1 a01 a02 a03 1 / ((1 + a01) * (1 - a01) + (1 + a01) * a01 * 1) ∧
      s41N1 a01 a02 a03 2 / ((1 + a01) * (1 - a01) + (1 + a01) * a01 * 2) = 0 ∧
      d₀ 0 = 0 ∧ d₀ 1 = d₁ 1 ∧ d₁ 2 = 0 ∧ d₁ 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
  have h1 : 1 + a01 ≠ 0 := by linarith
  have hd01 : (1 + a01 * 1 : ℝ) = 1 + a01 := by ring
  have hd11 : (1 + a01) * (1 - a01) + (1 + a01) * a01 * 1 = 1 + a01 := by ring
  simp only [divLinearDeriv1_def, s41N0, s41N01, s41N1, s41N11, s41_4A_def, s41_4B_def,
    poly4, poly4D1, hd01, hd11]
  refine ⟨by ring, by ring, by ring, ?_, by ring, ?_⟩
  · rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h1)]; ring
  · rw [div_eq_div_iff (pow_ne_zero 2 h1) h1]; ring

/-- Global $C^1(\mathbb{R})$ regularity of `S41_4 a01 a02 a03` for `-1 < a01`. -/
theorem contDiff_one_S41_4 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ContDiff ℝ 1 (S41_4 a01 a02 a03) := by
  obtain ⟨hp0, hp1⟩ := s41_4_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s41_4_deriv_match ha a02 a03
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03), hp0, hp1]
  exact contDiff_one_radialKernel (s41_4_deriv0 ha a02 a03) (s41_4_deriv1 ha a02 a03)
    (continuousOn_divLinearDeriv1 (continuousOn_poly4 _ _ _ _ _ _)
      (continuousOn_poly4D1 _ _ _ _ _) (s41_4_hd0_ne ha))
    (continuousOn_divLinearDeriv1 (continuousOn_poly4 _ _ _ _ _ _)
      (continuousOn_poly4D1 _ _ _ _ _) (s41_4_hd1_ne ha))
    h01 h12 hd0 hd1 hd2

/-- First derivative of `S41_4 a01 a02 a03` at $t = 1$ equals
`-(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01)` for `-1 < a01`. -/
theorem deriv_S41_4_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    deriv (S41_4 a01 a02 a03) 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
  obtain ⟨hp0, hp1⟩ := s41_4_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, hslope⟩ := s41_4_deriv_match ha a02 a03
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03), hp0, hp1,
    deriv_radialKernel (s41_4_deriv0 ha a02 a03) (s41_4_deriv1 ha a02 a03) h01 h12 hd0 hd1 hd2 1,
    radialDeriv_one]
  exact hslope

/-- For `-1 < a01`, specializing `S41_4` to `a02 = -2 - a01` and `a03 = 1` recovers `S31 a01`. -/
theorem S41_4_eq_S31 {a01 : ℝ} (ha : -1 < a01) : S41_4 a01 (-2 - a01) 1 = S31 a01 := by
  have h1 : 1 + a01 ≠ 0 := by linarith
  ext t; rw [S41_4_def, S31_def]
  refine congr_fun (radialKernel_congr (fun r _ ↦ ?_) (fun r hr ↦ ?_)) t
  · congr 1; ring
  · have hden := (S31_outer_den_pos ha ⟨hr.1, hr.2.le⟩).ne'
    rw [s41_4A_def, s41_4B_def, div_eq_div_iff (mul_ne_zero h1 hden) hden]; ring

/-- For `-1 < a01`, specializing `S41_4` to `a03 = -1 - a02 + a01 * a02` recovers the cubic
kernel `S3 a02`. -/
theorem S41_4_eq_S3 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    S41_4 a01 a02 (-1 - a02 + a01 * a02) = S3 a02 := by
  ext t; rw [S41_4_def, S3_def]
  refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)) t
  · rw [div_eq_iff (S41_4_inner_denom_pos ha hr.1 hr.2.le).ne']; ring
  · rw [s41_4A_def, s41_4B_def, div_eq_iff (S41_4_outer_denom_pos ha hr.1 hr.2.le).ne']; ring

/-- At `a01 = 0`, `S41_4 0 a02 a03` degenerates to the quartic polynomial kernel `S4 a02 a03`. -/
theorem S41_4_zero_eq_S4 (a02 a03 : ℝ) : S41_4 0 a02 a03 = S4 a02 a03 := by
  ext t; rw [S41_4_def, S4_def, s41_4A_def, s41_4B_def]
  exact congr_fun (radialKernel_congr (fun r _ ↦ by ring) (fun r _ ↦ by ring)) t

/-- Exact characterization of $C^2(\mathbb{R})$ regularity for `S41_4 a01 a02 a03` when
`-1 < a01`: it holds if and only if $a_{02} = -6(3 + a_{01})/(6 + a_{01})$ and
$a_{03} = (-36 - 18 a_{01} - 17 a_{02})/6$. -/
theorem contDiff_two_S41_4_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ContDiff ℝ 2 (S41_4 a01 a02 a03) ↔
      a02 = -6 * (3 + a01) / (6 + a01) ∧ a03 = (-36 - 18 * a01 - 17 * a02) / 6 := by
  have ⟨h1, h6⟩ : a01 + 1 ≠ 0 ∧ 6 + a01 ≠ 0 := ⟨by linarith, by linarith⟩
  obtain ⟨hp0, hp1⟩ := s41_4_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s41_4_deriv_match ha a02 a03
  let dd₀ := divLinearDeriv2 (s41N0 a01 a02 a03) (s41N01 a01 a02 a03) (s41N02 a01 a02 a03) 1 a01
  let dd₁ := divLinearDeriv2 (s41N1 a01 a02 a03) (s41N11 a01 a02 a03) (s41N12 a01 a02 a03)
    ((1 + a01) * (1 - a01)) ((1 + a01) * a01)
  have ⟨hd0_1, hd1_1⟩ : (1 + a01 * 1 : ℝ) = a01 + 1 ∧
      (1 + a01) * (1 - a01) + (1 + a01) * a01 * 1 = a01 + 1 := ⟨by ring, by ring⟩
  have hd1_2 : (1 + a01) * (1 - a01) + (1 + a01) * a01 * 2 = (a01 + 1) ^ 2 := by ring
  have hdd1_eq : dd₀ 1 - dd₁ 1 =
      2 * (a01 ^ 2 * a02 - 9 * a01 ^ 2 - 7 * a01 * a02 - 5 * a01 * a03 - 23 * a01 -
        10 * a02 - 6 * a03 - 15) / (a01 + 1) ^ 2 := by
    simp only [dd₀, dd₁, divLinearDeriv2_def, s41N0, s41N01, s41N02, s41N1, s41N11, s41N12,
      s41_4A_def, s41_4B_def, poly4, poly4D1, poly4D2, hd0_1, hd1_1]
    rw [div_sub_div_same, div_eq_div_iff (pow_ne_zero 3 h1) (pow_ne_zero 2 h1)]; ring
  have hdd2_eq : dd₁ 2 =
      -2 * (3 * a01 ^ 2 + 3 * a01 * a02 + a01 * a03 + 7 * a01 + a02 + 3) / (a01 + 1) ^ 2 := by
    simp only [dd₁, divLinearDeriv2_def, s41N1, s41N11, s41N12, s41_4A_def, s41_4B_def,
      poly4, poly4D1, poly4D2, hd1_2]
    rw [div_eq_div_iff (pow_ne_zero 3 (pow_ne_zero 2 h1)) (pow_ne_zero 2 h1)]; ring
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03), hp0, hp1]
  constructor
  · intro hc2
    obtain ⟨hdd1, hdd2⟩ := radialKernel_contDiff_two_conds (s41_4_deriv0 ha a02 a03)
      (s41_4_deriv1 ha a02 a03) (s41_4_dderiv0 ha a02 a03) (s41_4_dderiv1 ha a02 a03)
      h01 h12 hd0 hd1 hd2 hc2
    dsimp only [dd₀, dd₁] at hdd1_eq hdd2_eq; rw [hdd1, sub_self] at hdd1_eq; rw [hdd2] at hdd2_eq
    have heq2 : a01 ^ 2 * a02 - 9 * a01 ^ 2 - 7 * a01 * a02 - 5 * a01 * a03 - 23 * a01 -
        10 * a02 - 6 * a03 - 15 = 0 := by
      have h := (div_eq_zero_iff.mp hdd1_eq.symm).resolve_right (pow_ne_zero 2 h1); linarith
    have heq1 : 3 * a01 ^ 2 + 3 * a01 * a02 + a01 * a03 + 7 * a01 + a02 + 3 = 0 := by
      have h := (div_eq_zero_iff.mp hdd2_eq.symm).resolve_right (pow_ne_zero 2 h1); linarith
    have ha02_lin : (6 + a01) * a02 + 6 * (3 + a01) = 0 :=
      (mul_eq_zero.mp (by linear_combination (5 * a01 + 6) * heq1 + a01 * heq2 :
        (a01 + 1) ^ 2 * ((6 + a01) * a02 + 6 * (3 + a01)) = 0)).resolve_left (pow_ne_zero 2 h1)
    exact ⟨(eq_div_iff h6).mpr (by linear_combination ha02_lin),
      by linear_combination ((a01 + 2) * ha02_lin - 5 * heq1 - heq2) / 6⟩
  · rintro ⟨ha02, ha03⟩
    have ha02_lin : (6 + a01) * a02 + 6 * (3 + a01) = 0 := by rw [ha02, mul_div_cancel₀ _ h6]; ring
    have heq1 : 3 * a01 ^ 2 + 3 * a01 * a02 + a01 * a03 + 7 * a01 + a02 + 3 = 0 := by
      linear_combination (ha02_lin + a01 * (6 * ha03)) / 6
    have heq2 : a01 ^ 2 * a02 - 9 * a01 ^ 2 - 7 * a01 * a02 - 5 * a01 * a03 - 23 * a01 -
        10 * a02 - 6 * a03 - 15 = 0 := by
      linear_combination (a01 + 2) * ha02_lin - 6 * ha03 - 5 * heq1
    exact contDiff_two_radialKernel (s41_4_deriv0 ha a02 a03) (s41_4_deriv1 ha a02 a03)
      (s41_4_dderiv0 ha a02 a03) (s41_4_dderiv1 ha a02 a03)
      (continuousOn_divLinearDeriv2 (continuousOn_poly4 _ _ _ _ _ _)
        (continuousOn_poly4D1 _ _ _ _ _) (continuousOn_poly4D2 _ _ _ _) (s41_4_hd0_ne ha))
      (continuousOn_divLinearDeriv2 (continuousOn_poly4 _ _ _ _ _ _)
        (continuousOn_poly4D1 _ _ _ _ _) (continuousOn_poly4D2 _ _ _ _) (s41_4_hd1_ne ha))
      h01 h12 hd0 hd1 hd2 (by rw [heq2, mul_zero, zero_div] at hdd1_eq; linarith)
      (by rw [heq1, mul_zero, zero_div] at hdd2_eq; exact hdd2_eq)

/-- For every `-1 < a01` and all `(a02, a03)`, `S41_4 a01 a02 a03` is never globally
$C^3(\mathbb{R})$: under the unique $C^2$ parameters, the left third derivative at $t = 2$ equals
$18 / ((a_{01} + 1)(a_{01} + 6)) > 0 \ne 0$. -/
theorem not_contDiff_three_S41_4 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ¬ ContDiff ℝ 3 (S41_4 a01 a02 a03) := by
  intro hc3
  obtain ⟨ha02, ha03⟩ := (contDiff_two_S41_4_iff ha a02 a03).mp (hc3.of_le (by norm_num))
  have ⟨h1, h6⟩ : a01 + 1 ≠ 0 ∧ a01 + 6 ≠ 0 := ⟨by linarith, by linarith⟩
  obtain ⟨hp0, hp1⟩ := s41_4_poly_eq a01 a02 a03
  obtain ⟨_, h12, _, _, _, _⟩ := s41_4_deriv_match ha a02 a03
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03), hp0, hp1] at hc3
  refine not_contDiff_three_radialKernel_at_two (v := 18 / ((a01 + 1) * (a01 + 6)))
    (s41_4_deriv1 ha a02 a03) (s41_4_dderiv1 ha a02 a03) h12 ?_
    (div_ne_zero (by norm_num) (mul_ne_zero h1 h6)) hc3
  refine (divLinear_deriv2_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ 2)
    (hasDerivAt_poly4D1 _ _ _ _ 2) (hasDerivAt_poly4D2 _ _ _ 2)
    (s41_4_hd1_ne ha 2 ⟨by norm_num, le_rfl⟩)).hasDerivWithinAt.congr_deriv ?_
  have hd1_2 : (1 + a01) * (1 - a01) + (1 + a01) * a01 * 2 = (a01 + 1) ^ 2 := by ring
  have ha02_lin : (6 + a01) * a02 + 6 * (3 + a01) = 0 := by
    rw [ha02, show 6 + a01 = a01 + 6 by ring, mul_div_cancel₀ _ h6]; ring
  simp only [divLinearDeriv3_def, s41_4A_def, s41_4B_def, poly4, poly4D1, poly4D2, poly4D3, hd1_2]
  rw [div_eq_div_iff (pow_ne_zero 4 (pow_ne_zero 2 h1)) (mul_ne_zero h1 h6)]
  linear_combination -(a01 + 1) ^ 6 * (a01 ^ 2 + 13 * a01 + 17) * ha02_lin -
    (a01 + 1) ^ 6 * (a01 + 6) * (a01 ^ 2 + a01 - 1) * (6 * ha03)

private lemma s41_4_pu_pair {a01 a02 a03 t : ℝ} (h1 : 1 + a01 ≠ 0) (hd : 1 + a01 * t ≠ 0) :
    (1 - (t + 1)) * (2 - (t + 1)) ^ 2 * (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * (t + 1)) /
        ((1 + a01) * (1 - a01 + a01 * (t + 1))) +
      (1 - t) * (1 + (1 + a01) * t + (1 + a01 + a02) * t ^ 2 +
        (1 + a01 + a02 + a03) * t ^ 3) / (1 + a01 * t) =
      (1 - t) * (1 + a01 + (2 * a01 + 2 * a02 + a03 + 3) * t * (2 * t - 1)) / (1 + a01) := by
  rw [show 1 - a01 + a01 * (t + 1) = 1 + a01 * t by ring, s41_4A_def, s41_4B_def,
    div_add_div _ _ (mul_ne_zero h1 hd) hd,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 hd) hd) h1]; ring

/-- `S41_4 a01 a02 a03` satisfies the pointwise partition of unity property for `-1 < a01`. -/
theorem hasPartitionOfUnity_S41_4 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasPartitionOfUnity (S41_4 a01 a02 a03) := by
  have h1 : 1 + a01 ≠ 0 := by linarith
  rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03)]
  refine hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t ht ↦ ?_
  have hd1 := (S41_4_inner_denom_pos ha ht.1 ht.2).ne'
  have hd2 := (S41_4_inner_denom_pos ha (r := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])).ne'
  have hA := s41_4_pu_pair (a02 := a02) (a03 := a03) h1 hd1
  have hB := s41_4_pu_pair (a02 := a02) (a03 := a03) (t := 1 - t) h1 hd2
  rw [show (1 - t : ℝ) + 1 = 2 - t by ring] at hB
  have hsum : (1 - t) * (1 + a01 + (2 * a01 + 2 * a02 + a03 + 3) * t * (2 * t - 1)) / (1 + a01) +
      (1 - (1 - t)) * (1 + a01 + (2 * a01 + 2 * a02 + a03 + 3) * (1 - t) *
        (2 * (1 - t) - 1)) / (1 + a01) = 1 := by rw [← add_div, div_eq_one_iff_eq h1]; ring
  linear_combination hA + hB + hsum

/-- `S41_4 a01 a02 a03` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_{4/1}^4 = 1$
for `-1 < a01`. -/
theorem integrable_S41_4_and_integral_eq_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    Integrable (S41_4 a01 a02 a03) ∧ ∫ t : ℝ, S41_4 a01 a02 a03 t = 1 :=
  integral_radialKernel_eq_one_of_partition (contDiff_one_S41_4 ha a02 a03).continuous
    (hasPartitionOfUnity_S41_4 ha a02 a03)

private lemma s41_4_moment1_eq {a01 a02 a03 t : ℝ} (h1 : a01 + 1 ≠ 0)
    (hd1 : 1 + a01 * t ≠ 0) (hd2 : 1 + a01 * (1 - t) ≠ 0) :
    let p₀ := fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r)
    let p₁ := fun r ↦ (1 - r) * (2 - r) ^ 2 *
      (s41_4A a01 a02 a03 + s41_4B a01 a02 a03 * r) / ((1 + a01) * (1 - a01 + a01 * r))
    let C0 := -(a01 + 1) * (5 * a01 + 4 * a02 + 2 * a03 + 7)
    let C1 := (a01 * (a01 + 1) * (2 * a02 + 5) +
      a01 * (2 * a01 - 1) * (5 * a01 + 4 * a02 + 2 * a03 + 7)) / 2
    (t + 1) * p₁ (t + 1) + t * p₀ t + (t - 1) * p₀ (1 - t) + (t - 2) * p₁ (2 - t) =
      t * (t - 1) * (2 * t - 1) * (C0 + C1 * t * (t - 1)) /
        ((a01 + 1) * (1 + a01 * t) * (1 + a01 * (1 - t))) := by
  intro p₀ p₁ C0 C1
  have hd3 : (1 + a01) * (1 - a01 + a01 * (t + 1)) = (a01 + 1) * (1 + a01 * t) := by ring
  have hd4 : (1 + a01) * (1 - a01 + a01 * (2 - t)) = (a01 + 1) * (1 + a01 * (1 - t)) := by ring
  have hc1 : ∀ a b c d : ℝ, c ≠ 0 → a * (b / c) * (c * d) = a * b * d := fun _ _ _ _ h ↦ by
    rw [mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ h]
  have hc2 : ∀ a b c d e : ℝ, d ≠ 0 → a * (b / d) * (c * d * e) = a * b * (c * e) :=
    fun a b c d e h ↦ by
      calc a * (b / d) * (c * d * e) = a * (b / d) * d * (c * e) := by ring
        _ = a * b * (c * e) := by rw [mul_div_assoc', div_mul_cancel₀ _ h]
  have hc3 : ∀ a b c d e : ℝ, e ≠ 0 → a * (b / e) * (c * d * e) = a * b * (c * d) :=
    fun a b c d e h ↦ by
      calc a * (b / e) * (c * d * e) = a * (b / e) * e * (c * d) := by ring
        _ = a * b * (c * d) := by rw [mul_div_assoc', div_mul_cancel₀ _ h]
  have hc4 : ∀ a b c d e : ℝ, c ≠ 0 → e ≠ 0 →
      a * (b / (c * e)) * (c * d * e) = a * b * d := fun a b c d e h hc ↦ by
    calc a * (b / (c * e)) * (c * d * e) = a * (b / (c * e)) * (c * e) * d := by ring
      _ = a * b * d := by rw [mul_div_assoc', div_mul_cancel₀ _ (mul_ne_zero h hc)]
  dsimp only [p₀, p₁]
  rw [hd3, hd4, eq_div_iff (mul_ne_zero (mul_ne_zero h1 hd1) hd2), add_mul, add_mul, add_mul,
    hc1 _ _ _ _ (mul_ne_zero h1 hd1), hc2 _ _ _ _ _ hd1, hc3 _ _ _ _ _ hd2,
    hc4 _ _ _ _ _ h1 hd2]
  dsimp only [C0, C1]; rw [s41_4A_def, s41_4B_def]; ring

/-- Characterization of approximation order `2` for `S41_4 a01 a02 a03` when `-1 < a01`:
either `a01 = 0` and $a_{03} = (-7 - 4 a_{02})/2$ (degenerating to `S4`), or
$(a_{02}, a_{03}) = (-5/2, 3/2 - 5 a_{01}/2)$ (degenerating to `S3 (-5 / 2)`). -/
theorem hasApproxOrder_two_S41_4_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasApproxOrder (S41_4 a01 a02 a03) 2 ↔
      (a01 = 0 ∧ a03 = (-7 - 4 * a02) / 2) ∨ (a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2) := by
  constructor
  · intro hao
    have h1 : a01 + 1 ≠ 0 := by linarith
    have hcont := (contDiff_one_S41_4 ha a02 a03).continuous
    rw [show S41_4 a01 a02 a03 = _ from funext (S41_4_def a01 a02 a03)] at hcont hao
    let C0 := -(a01 + 1) * (5 * a01 + 4 * a02 + 2 * a03 + 7)
    let C1 := (a01 * (a01 + 1) * (2 * a02 + 5) +
      a01 * (2 * a01 - 1) * (5 * a01 + 4 * a02 + 2 * a03 + 7)) / 2
    have hpt : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ≠ 1 / 2 → C0 + C1 * t * (t - 1) = 0 := by
      intro t ht hhalf
      have hm := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont (by norm_num) (by ring)
        hao ht
      rw [radialKernel_moment_eq (by ring) (by ring) 1 ht.1.le ht.2.le] at hm
      simp only [pow_one] at hm
      have hda := (S41_4_inner_denom_pos ha (r := t) ht.1.le ht.2.le).ne'
      have hdb := (S41_4_inner_denom_pos ha (r := 1 - t) (by linarith [ht.2])
        (by linarith [ht.1])).ne'
      rw [s41_4_moment1_eq h1 hda hdb] at hm
      have hn := (div_eq_zero_iff.mp hm).resolve_right (mul_ne_zero (mul_ne_zero h1 hda) hdb)
      refine (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (mul_ne_zero ht.1.ne'
        (sub_ne_zero.mpr ht.2.ne)) (fun h ↦ hhalf (by linarith)))
    have hnum3 := hpt (t := 1 / 3) ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hnum4 := hpt (t := 1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num)
    have ⟨hC0, hC1⟩ : C0 = 0 ∧ C1 = 0 := ⟨by linarith, by linarith⟩
    have hlin : 5 * a01 + 4 * a02 + 2 * a03 + 7 = 0 :=
      (mul_eq_zero.mp (by dsimp only [C0] at hC0; linarith)).resolve_left h1
    have hfac : a01 * (a01 + 1) * (2 * a02 + 5) = 0 := by
      dsimp only [C1] at hC1; linear_combination 2 * hC1 - a01 * (2 * a01 - 1) * hlin
    rcases mul_eq_zero.mp hfac with ha1 | ha2
    · left; have ha01 : a01 = 0 := (mul_eq_zero.mp ha1).resolve_right h1
      exact ⟨ha01, by rw [ha01] at hlin; linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [S41_4_zero_eq_S4]; exact hasApproxOrder_two_S4 a02
    · rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
        S41_4_eq_S3 ha (-5 / 2)]
      exact hasApproxOrder_mono (by norm_num) hasApproxOrder_three_S3

/-- Characterization of approximation order `3` for `S41_4 a01 a02 a03` when `-1 < a01`:
it holds if and only if $a_{02} = -5/2$ and $a_{03} = 3/2 - 5 a_{01}/2$ (in which case `S41_4`
degenerates to Keys's cubic kernel `S3 (-5 / 2)`). -/
theorem hasApproxOrder_three_S41_4_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasApproxOrder (S41_4 a01 a02 a03) 3 ↔ a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2 := by
  constructor
  · intro hao3
    rcases (hasApproxOrder_two_S41_4_iff ha a02 a03).mp (hasApproxOrder_mono (by norm_num) hao3)
      with ⟨rfl, _⟩ | h
    · rw [S41_4_zero_eq_S4] at hao3
      obtain ⟨rfl, rfl⟩ := (hasApproxOrder_three_S4_iff a02 a03).mp hao3; exact ⟨rfl, by norm_num⟩
    · exact h
  · rintro ⟨rfl, rfl⟩
    rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
      S41_4_eq_S3 ha (-5 / 2)]
    exact hasApproxOrder_three_S3

/-- No member `S41_4 a01 a02 a03` (`-1 < a01`) attains approximation order `4` (`3` is the highest
achievable order). -/
theorem not_hasApproxOrder_four_S41_4 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ¬ HasApproxOrder (S41_4 a01 a02 a03) 4 := by
  intro hao4
  obtain ⟨rfl, rfl⟩ :=
    (hasApproxOrder_three_S41_4_iff ha a02 a03).mp (hasApproxOrder_mono (by norm_num) hao4)
  rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
    S41_4_eq_S3 ha (-5 / 2)] at hao4
  exact not_hasApproxOrder_four_S3_neg_five_halves hao4

end

end Papers.arxiv_2511_17232
