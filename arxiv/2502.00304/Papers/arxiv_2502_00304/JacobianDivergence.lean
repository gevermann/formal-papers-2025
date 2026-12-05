module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2502_00304.SphereJacobian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Measure Distortion and Regularization of Jacobian Divergence

This module formalizes Appendix B.2 of HoP (*Homeomorphic Polar Learning*), analyzing the volume
distortion factor $\tan(\psi)^{d-1}\sec^2(\psi)$ of the polar-spherical transformation as
$\psi \to (\pi/2)^-$ and proving its $\epsilon$-regularized smoothness and polynomial upper bound
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00304.jacobianDistortionFactor`: the scalar Jacobian distortion factor
  $J_d(\psi) = \tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$, bridged to `sphericalJacobianMatrix` via
  `det_sphericalJacobianMatrix_eq_jacobianDistortionFactor` and
  `abs_det_sphericalJacobianMatrix_eq_jacobianDistortionFactor`.
- `Papers.arxiv_2502_00304.tendsto_tan_mul_sub_pi_div_two`,
  `Papers.arxiv_2502_00304.tendsto_inv_cos_sq_mul_sq_sub_pi_div_two`,
  `Papers.arxiv_2502_00304.tendsto_jacobianDistortionFactor_div`,
  `Papers.arxiv_2502_00304.isEquivalent_jacobianDistortionFactor`, and
  `Papers.arxiv_2502_00304.tendsto_jacobianDistortionFactor_atTop`: exact asymptotic equivalence
  $J_d(\psi) \sim (\pi/2 - \psi)^{-(d+1)}$ and divergence to $+\infty$ as $\psi \to (\pi/2)^-$.
- `Papers.arxiv_2502_00304.contDiffAt_sphericalHopChart` and
  `Papers.arxiv_2502_00304.contDiffOn_sphericalHopChart_Ioc_sub`: $C^\infty$ smoothness of
  `sphericalHopChart` on $(-\pi/2, \pi/2 - \epsilon] \times E$ for every $\epsilon > 0$.
- `Papers.arxiv_2502_00304.jacobianDistortionFactor_le_cot_mul_inv_sin_sq`,
  `Papers.arxiv_2502_00304.jacobianDistortionFactor_le_regularized_bound`,
  `Papers.arxiv_2502_00304.abs_jacobianDistortionFactor_le_symmetric_Icc`, and
  `Papers.arxiv_2502_00304.regularization_of_jacobian_divergence`: sharp trigonometric bound
  $\cot(\epsilon)^{d-1}\csc^2(\epsilon)$ and explicit Jordan-inequality polynomial bound
  $J_d(\psi) \le (\pi/2)^{d+1} \epsilon^{-(d+1)}$ on $[0, \pi/2 - \epsilon]$ and
  $[-(\pi/2 - \epsilon), \pi/2 - \epsilon]$.
- `Papers.arxiv_2502_00304.jacobian_unbounded_near_neg_pi_div_two` and
  `Papers.arxiv_2502_00304.not_exists_uniform_bound_on_asymmetric_Ioc`: genuine-domain ($d = 3$,
  $S^2 \subset \mathbb{R}^3$) counterexample showing that on the unregularized lower endpoint of
  $(-\pi/2, \pi/2 - \epsilon]$, $J_3(\psi) \to +\infty$ as $\psi \to (-\pi/2)^+$.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`), Appendix B.2
  (lines 1117–1169), Theorem *Regularization of Jacobian Divergence*:
  - Distortion formula and complementarity: `jacobianDistortionFactor`,
    `det_sphericalJacobianMatrix_eq_distortion`,
    `det_sphericalJacobianMatrix_eq_jacobianDistortionFactor`,
    `abs_det_sphericalJacobianMatrix_eq_jacobianDistortionFactor`,
    `jacobianDistortionFactor_pi_div_two_sub`.
  - Asymptotic divergence as $\psi \to (\pi/2)^-$: `tendsto_tan_mul_sub_pi_div_two`,
    `isEquivalent_tan_sub_pi_div_two`, `tendsto_inv_cos_sq_mul_sq_sub_pi_div_two`,
    `isEquivalent_inv_cos_sq_sub_pi_div_two`, `tendsto_jacobianDistortionFactor_div`,
    `isEquivalent_jacobianDistortionFactor`, `tendsto_jacobianDistortionFactor_atTop`.
  - Item 1 (smoothness on $(-\pi/2, \pi/2 - \epsilon]$): `contDiffAt_sphericalHopChart`,
    `contDiffOn_sphericalHopChart_Ioo`, `contDiffOn_sphericalHopChart_Ioc_sub`.
  - Item 2 (regularized upper bound $C \cdot \epsilon^{-(d+1)}$):
    `jacobianDistortionFactor_le_cot_mul_inv_sin_sq`,
    `cot_mul_inv_sin_sq_le_pi_div_two_pow`,
    `jacobianDistortionFactor_le_regularized_bound`,
    `abs_jacobianDistortionFactor_le_symmetric_Icc`,
    `regularization_of_jacobian_divergence`.

## Formalization Notes

- In Appendix B.2, item 1 states smoothness on $\psi \in (-\pi/2, \pi/2 - \epsilon]$ and item 2
  states $\det(\mathrm{D}\hat{\mathbf{y}}(\psi, \mathbf{v}_\theta)) \le C \cdot \epsilon^{-(d+1)}$
  without restricting the lower endpoint away from $-\pi/2$. While the theorem's preamble fixes
  the HoP parameter range $\psi \in (0, \pi/2)$ (where $[0, \pi/2 - \epsilon]$ is bounded at $0$),
  on the asymmetric interval $(-\pi/2, \pi/2 - \epsilon]$ the factor
  $\tan(\psi)^2\sec^2(\psi) > 0$ for $d = 3$ diverges to $+\infty$ as $\psi \to (-\pi/2)^+$
  (`jacobian_unbounded_near_neg_pi_div_two`, `not_exists_uniform_bound_on_asymmetric_Ioc`). The
  $C(d)\epsilon^{-(d+1)}$ bound holds with explicit constant $C(d) = (\pi/2)^{d+1}$ on
  $[0, \pi/2 - \epsilon]$ (`jacobianDistortionFactor_le_regularized_bound`) and symmetrically on
  $[-(\pi/2 - \epsilon), \pi/2 - \epsilon]$ (`abs_jacobianDistortionFactor_le_symmetric_Icc`).
-/

public section

namespace Papers.arxiv_2502_00304

open Asymptotics Filter InnerProductSpace Metric Real Set Topology
open scoped RealInnerProductSpace

/-! ### Distortion Factor and Bridge to the Spherical Jacobian Matrix -/

section DistortionFactor

/-- The scalar Jacobian volume-distortion factor $J_d(\psi) = \tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$
of the polar-spherical transformation in dimension $d$. -/
noncomputable def jacobianDistortionFactor (d : ℕ) (ψ : ℝ) : ℝ :=
  Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹

/-- Unapplied definitional unfolding of `jacobianDistortionFactor`. -/
theorem jacobianDistortionFactor_def :
    jacobianDistortionFactor = fun d ψ ↦ Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ :=
  (rfl)

@[simp, grind =]
theorem jacobianDistortionFactor_apply (d : ℕ) (ψ : ℝ) :
    jacobianDistortionFactor d ψ = Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ :=
  (rfl)

/-- Signed determinant of `sphericalJacobianMatrix` in terms of `jacobianDistortionFactor`. -/
theorem det_sphericalJacobianMatrix_eq_distortion {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    (sphericalJacobianMatrix hd ψ v w).det =
      (sphereFrameMatrix hd v w).det * jacobianDistortionFactor d ψ := by
  rw [det_sphericalJacobianMatrix, jacobianDistortionFactor_apply]

/-- For a positively oriented orthonormal frame ($\det Q = 1$), the Jacobian determinant equals
`jacobianDistortionFactor d ψ`. -/
theorem det_sphericalJacobianMatrix_eq_jacobianDistortionFactor {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (horient : (sphereFrameMatrix hd v w).det = 1) :
    (sphericalJacobianMatrix hd ψ v w).det = jacobianDistortionFactor d ψ := by
  rw [det_sphericalJacobianMatrix_of_pos_orientation hd ψ horient, jacobianDistortionFactor_apply]

/-- For any orthonormal tangent basis $w$ on $[0, \pi/2)$, the absolute Jacobian determinant
equals `jacobianDistortionFactor d ψ`. -/
theorem abs_det_sphericalJacobianMatrix_eq_jacobianDistortionFactor {d : ℕ} (hd : 1 ≤ d)
    {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (Real.pi / 2))
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    |(sphericalJacobianMatrix hd ψ v w).det| = jacobianDistortionFactor d ψ := by
  rw [abs_det_sphericalJacobianMatrix_of_mem_Ico hd hψ hv horth hw,
    jacobianDistortionFactor_apply]

/-- On $[0, \pi/2)$, `jacobianDistortionFactor d ψ` is nonnegative. -/
theorem jacobianDistortionFactor_nonneg (d : ℕ) {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 ≤ jacobianDistortionFactor d ψ := by
  rw [jacobianDistortionFactor_apply, Real.tan_eq_sin_div_cos]
  have hsin : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
  exact mul_nonneg (pow_nonneg (div_nonneg hsin hcos.le) _) (inv_nonneg.mpr (sq_nonneg _))

/-- On $(0, \pi/2)$, `jacobianDistortionFactor d ψ` is strictly positive. -/
theorem jacobianDistortionFactor_pos (d : ℕ) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < jacobianDistortionFactor d ψ := by
  rw [jacobianDistortionFactor_apply]
  have htan : 0 < Real.tan ψ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ.1 hψ.2
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
  exact mul_pos (pow_pos htan _) (inv_pos.mpr (sq_pos_of_pos hcos))

/-- Complementarity identity at $\psi = \pi/2 - \epsilon$:
$J_d(\pi/2 - \epsilon) = \cot(\epsilon)^{d-1}(\sin^2 \epsilon)^{-1}$. -/
theorem jacobianDistortionFactor_pi_div_two_sub (d : ℕ) (ε : ℝ) :
    jacobianDistortionFactor d (Real.pi / 2 - ε) =
      Real.cot ε ^ (d - 1) * (Real.sin ε ^ 2)⁻¹ := by
  rw [jacobianDistortionFactor_apply, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, Real.cot_eq_cos_div_sin]

/-- Absolute value of `jacobianDistortionFactor` in terms of $|\tan \psi|$ and
$(\cos^2 \psi)^{-1}$. -/
theorem abs_jacobianDistortionFactor (d : ℕ) (ψ : ℝ) :
    |jacobianDistortionFactor d ψ| = |Real.tan ψ| ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  have hinv : |(Real.cos ψ ^ 2)⁻¹| = (Real.cos ψ ^ 2)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
  rw [jacobianDistortionFactor_apply, abs_mul, abs_pow, hinv]

/-- When $|\psi| < \pi/2$, $|J_d(\psi)| = J_d(|\psi|)$. -/
theorem abs_jacobianDistortionFactor_eq_of_abs_lt (d : ℕ) {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) :
    |jacobianDistortionFactor d ψ| = jacobianDistortionFactor d |ψ| := by
  have htan_abs : |Real.tan ψ| = Real.tan |ψ| := by
    rcases le_or_gt 0 ψ with h0 | hneg
    · have hmem : ψ ∈ Set.Ico 0 (Real.pi / 2) := ⟨h0, by rwa [abs_of_nonneg h0] at hψ⟩
      have htan0 : 0 ≤ Real.tan ψ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩).le
      rw [abs_of_nonneg h0, abs_of_nonneg htan0]
    · have hpos : 0 < -ψ := neg_pos.mpr hneg
      have hlt : -ψ < Real.pi / 2 := by rwa [abs_of_neg hneg] at hψ
      have htan_pos : 0 < Real.tan (-ψ) := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt
      rw [abs_of_neg hneg, ← abs_neg (Real.tan ψ), ← Real.tan_neg, abs_of_pos htan_pos]
  rw [abs_jacobianDistortionFactor, htan_abs, ← Real.cos_abs ψ, jacobianDistortionFactor_apply]

end DistortionFactor

/-! ### Asymptotic Divergence as $\psi \to (\pi/2)^-$ -/

section AsymptoticDivergence

private lemma tendsto_sub_pi_div_two_nhdsWithin :
    Filter.Tendsto (fun ψ : ℝ ↦ Real.pi / 2 - ψ) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous fun ψ : ℝ ↦ Real.pi / 2 - ψ := continuous_const.sub continuous_id
    simpa [sub_self] using (hcont.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ψ hψ
    exact sub_pos.mpr hψ

private lemma tendsto_div_sin_nhdsWithin_zero_gt :
    Filter.Tendsto (fun ε : ℝ ↦ ε / Real.sin ε) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hslope : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ • (Real.sin (0 + ε) - Real.sin 0))
      (𝓝[≠] 0) (𝓝 1) := hderiv.tendsto_slope_zero
  have hsin_div : Filter.Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    refine (hslope.mono_left hsub).congr fun ε ↦ ?_
    simp [div_eq_inv_mul]
  simpa using hsin_div.inv₀ one_ne_zero

/-- First-order tangent blow-up: $\lim_{\psi \to (\pi/2)^-} \tan(\psi)(\pi/2 - \psi) = 1$. -/
theorem tendsto_tan_mul_sub_pi_div_two :
    Filter.Tendsto (fun ψ ↦ Real.tan ψ * (Real.pi / 2 - ψ)) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hcos : Filter.Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Filter.Tendsto (fun ε : ℝ ↦ Real.cos ε * (ε / Real.sin ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcos.mul tendsto_div_sin_nhdsWithin_zero_gt
  refine (hprod.comp tendsto_sub_pi_div_two_nhdsWithin).congr fun ψ ↦ ?_
  dsimp only [Function.comp_apply]
  have hsin : Real.sin ψ = Real.cos (Real.pi / 2 - ψ) := by
    conv_lhs => rw [← sub_sub_cancel (Real.pi / 2) ψ, Real.sin_pi_div_two_sub]
  have hcos_eq : Real.cos ψ = Real.sin (Real.pi / 2 - ψ) := by
    conv_lhs => rw [← sub_sub_cancel (Real.pi / 2) ψ, Real.cos_pi_div_two_sub]
  rw [Real.tan_eq_sin_div_cos, hsin, hcos_eq]
  ring

/-- Asymptotic equivalence $\tan(\psi) \sim (\pi/2 - \psi)^{-1}$ as $\psi \to (\pi/2)^-$. -/
theorem isEquivalent_tan_sub_pi_div_two :
    Asymptotics.IsEquivalent (𝓝[<] (Real.pi / 2)) Real.tan (fun ψ ↦ 1 / (Real.pi / 2 - ψ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_tan_mul_sub_pi_div_two.congr fun ψ ↦ ?_
  rw [Pi.div_apply, one_div, div_inv_eq_mul]

/-- Second-order secant blow-up:
$\lim_{\psi \to (\pi/2)^-} (\cos^2 \psi)^{-1}(\pi/2 - \psi)^2 = 1$. -/
theorem tendsto_inv_cos_sq_mul_sq_sub_pi_div_two :
    Filter.Tendsto (fun ψ ↦ (Real.cos ψ ^ 2)⁻¹ * (Real.pi / 2 - ψ) ^ 2)
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hsq : Filter.Tendsto (fun ε : ℝ ↦ (ε / Real.sin ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_div_sin_nhdsWithin_zero_gt.pow 2
  refine (hsq.comp tendsto_sub_pi_div_two_nhdsWithin).congr fun ψ ↦ ?_
  dsimp only [Function.comp_apply]
  have hcos_eq : Real.cos ψ = Real.sin (Real.pi / 2 - ψ) := by
    conv_lhs => rw [← sub_sub_cancel (Real.pi / 2) ψ, Real.cos_pi_div_two_sub]
  rw [hcos_eq, div_pow, inv_mul_eq_div]

/-- Asymptotic equivalence $(\cos^2 \psi)^{-1} \sim (\pi/2 - \psi)^{-2}$ as $\psi \to (\pi/2)^-$.
-/
theorem isEquivalent_inv_cos_sq_sub_pi_div_two :
    Asymptotics.IsEquivalent (𝓝[<] (Real.pi / 2)) (fun ψ ↦ (Real.cos ψ ^ 2)⁻¹)
      (fun ψ ↦ 1 / (Real.pi / 2 - ψ) ^ 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_inv_cos_sq_mul_sq_sub_pi_div_two.congr fun ψ ↦ ?_
  rw [Pi.div_apply, one_div, div_inv_eq_mul]

/-- Exact asymptotic ratio limit for $d \ge 1$:
$\lim_{\psi \to (\pi/2)^-} J_d(\psi) / (\pi/2 - \psi)^{-(d+1)} = 1$. -/
theorem tendsto_jacobianDistortionFactor_div {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun ψ ↦ jacobianDistortionFactor d ψ / (1 / (Real.pi / 2 - ψ) ^ (d + 1)))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
  have hpow : Filter.Tendsto (fun ψ ↦ (Real.tan ψ * (Real.pi / 2 - ψ)) ^ (d - 1))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa using tendsto_tan_mul_sub_pi_div_two.pow (d - 1)
  have hmul : Filter.Tendsto
      (fun ψ ↦ (Real.tan ψ * (Real.pi / 2 - ψ)) ^ (d - 1) *
        ((Real.cos ψ ^ 2)⁻¹ * (Real.pi / 2 - ψ) ^ 2))
      (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    simpa using hpow.mul tendsto_inv_cos_sq_mul_sq_sub_pi_div_two
  refine hmul.congr fun ψ ↦ ?_
  have hexp : (d - 1) + 2 = d + 1 := by omega
  rw [jacobianDistortionFactor_apply, one_div, div_inv_eq_mul, mul_pow, ← hexp, pow_add]
  ring

/-- Asymptotic equivalence $J_d(\psi) \sim (\pi/2 - \psi)^{-(d+1)}$ as $\psi \to (\pi/2)^-$ for
$d \ge 1$. -/
theorem isEquivalent_jacobianDistortionFactor {d : ℕ} (hd : 1 ≤ d) :
    Asymptotics.IsEquivalent (𝓝[<] (Real.pi / 2)) (jacobianDistortionFactor d)
      (fun ψ ↦ 1 / (Real.pi / 2 - ψ) ^ (d + 1)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_jacobianDistortionFactor_div hd)

/-- Unbounded divergence of the Jacobian distortion factor:
$\lim_{\psi \to (\pi/2)^-} J_d(\psi) = +\infty$ for $d \ge 1$. -/
theorem tendsto_jacobianDistortionFactor_atTop {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (jacobianDistortionFactor d) (𝓝[<] (Real.pi / 2)) Filter.atTop := by
  have hpow_zero : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (d + 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun ε : ℝ ↦ ε ^ (d + 1) := continuous_pow (d + 1)
      simpa [zero_pow (by omega : d + 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_pos hε (d + 1)
  have hinv_atTop : Filter.Tendsto (fun ψ : ℝ ↦ ((Real.pi / 2 - ψ) ^ (d + 1))⁻¹)
      (𝓝[<] (Real.pi / 2)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp (hpow_zero.comp tendsto_sub_pi_div_two_nhdsWithin)
  have hratio := tendsto_jacobianDistortionFactor_div hd
  have hhalf : ∀ᶠ ψ in 𝓝[<] (Real.pi / 2),
      1 / 2 < jacobianDistortionFactor d ψ / (1 / (Real.pi / 2 - ψ) ^ (d + 1)) :=
    hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hpos_sub : ∀ᶠ ψ in 𝓝[<] (Real.pi / 2), 0 < Real.pi / 2 - ψ := by
    filter_upwards [self_mem_nhdsWithin] with ψ hψ
    exact sub_pos.mpr hψ
  refine Filter.tendsto_atTop_mono' _ ?_
    (hinv_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hhalf, hpos_sub] with ψ hψ hpos
  have hinv_pos : 0 < ((Real.pi / 2 - ψ) ^ (d + 1))⁻¹ := inv_pos.mpr (pow_pos hpos _)
  simp only [one_div] at hψ ⊢
  exact le_of_lt ((lt_div_iff₀ hinv_pos).mp hψ)

end AsymptoticDivergence

/-! ### Smoothness and $\epsilon$-Regularized Polynomial Upper Bounds -/

section Regularization

/-- The polar-spherical chart $(\psi, \mathbf{v}) \mapsto \mathbf{y}_0 + \tan(\psi)\mathbf{v}$
(`sphericalHopChart`) is $C^\infty$ smooth at every point with $\psi \in (-\pi/2, \pi/2)$. -/
theorem contDiffAt_sphericalHopChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) {p : ℝ × E} (hp : p.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2) p := by
  have hcos : Real.cos p.1 ≠ 0 := (Real.cos_pos_of_mem_Ioo hp).ne'
  have htan : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ Real.tan q.1) p :=
    (Real.contDiffAt_tan.mpr hcos).comp p contDiffAt_fst
  have hfun : (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2) =
      fun q ↦ y₀ + Real.tan q.1 • q.2 := by
    ext q
    rw [sphericalHopChart_apply]
  rw [hfun]
  exact contDiffAt_const.add (htan.smul contDiffAt_snd)

/-- Smoothness of `sphericalHopChart` on the full open strip $(-\pi/2, \pi/2) \times E$. -/
theorem contDiffOn_sphericalHopChart_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.univ) :=
  fun _ hp ↦ (contDiffAt_sphericalHopChart y₀ hp.1).contDiffWithinAt

/-- Regularized $C^\infty$ smoothness: for every $\epsilon > 0$, `sphericalHopChart y₀` is smooth
on $(-\pi/2, \pi/2 - \epsilon] \times E$. -/
theorem contDiffOn_sphericalHopChart_Ioc_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2)
      (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2 - ε) ×ˢ Set.univ) := by
  refine (contDiffOn_sphericalHopChart_Ioo y₀).mono ?_
  rintro ⟨ψ, _⟩ ⟨hψ, _⟩
  exact ⟨⟨hψ.1, by linarith [hψ.2]⟩, trivial⟩

/-- Monotonicity of `jacobianDistortionFactor d` on $[0, \pi/2)$. -/
theorem monotoneOn_jacobianDistortionFactor_Ico (d : ℕ) :
    MonotoneOn (jacobianDistortionFactor d) (Set.Ico 0 (Real.pi / 2)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hle
  rw [jacobianDistortionFactor_apply, jacobianDistortionFactor_apply]
  have hIoo₁ : ψ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hψ₁.1, Real.pi_pos], hψ₁.2⟩
  have hIoo₂ : ψ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hψ₂.1, Real.pi_pos], hψ₂.2⟩
  have htan₁ : 0 ≤ Real.tan ψ₁ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ₁.1 (by linarith [hψ₁.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo hIoo₁).le
  have htan_le : Real.tan ψ₁ ≤ Real.tan ψ₂ :=
    Real.strictMonoOn_tan.monotoneOn hIoo₁ hIoo₂ hle
  have hcos₂_pos : 0 < Real.cos ψ₂ := Real.cos_pos_of_mem_Ioo hIoo₂
  have hcos_le : Real.cos ψ₂ ≤ Real.cos ψ₁ :=
    Real.antitoneOn_cos
      ⟨hψ₁.1, by linarith [hψ₁.2, Real.pi_pos]⟩
      ⟨hψ₂.1, by linarith [hψ₂.2, Real.pi_pos]⟩ hle
  have hsq_le : Real.cos ψ₂ ^ 2 ≤ Real.cos ψ₁ ^ 2 :=
    pow_le_pow_left₀ hcos₂_pos.le hcos_le 2
  have hinv_le : (Real.cos ψ₁ ^ 2)⁻¹ ≤ (Real.cos ψ₂ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hcos₂_pos) hsq_le
  exact mul_le_mul (pow_le_pow_left₀ htan₁ htan_le _) hinv_le
    (inv_nonneg.mpr (sq_nonneg _)) (pow_nonneg (htan₁.trans htan_le) _)

/-- Sharp trigonometric upper bound on $[0, \pi/2 - \epsilon]$ ($\epsilon > 0$):
$J_d(\psi) \le \cot(\epsilon)^{d-1}(\sin^2 \epsilon)^{-1}$. -/
theorem jacobianDistortionFactor_le_cot_mul_inv_sin_sq (d : ℕ) {ε ψ : ℝ} (hε : 0 < ε)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2 - ε)) :
    jacobianDistortionFactor d ψ ≤ Real.cot ε ^ (d - 1) * (Real.sin ε ^ 2)⁻¹ := by
  rw [← jacobianDistortionFactor_pi_div_two_sub d ε]
  refine monotoneOn_jacobianDistortionFactor_Ico d
    ⟨hψ.1, by linarith [hψ.2]⟩ ⟨by linarith [hψ.1, hψ.2], by linarith⟩ hψ.2

/-- Explicit Jordan-inequality bound for $d \ge 1$ and $\epsilon \in (0, \pi/2]$:
$\cot(\epsilon)^{d-1}(\sin^2 \epsilon)^{-1} \le (\pi/2)^{d+1} \epsilon^{-(d+1)}$. -/
theorem cot_mul_inv_sin_sq_le_pi_div_two_pow {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε_pi : ε ≤ Real.pi / 2) :
    Real.cot ε ^ (d - 1) * (Real.sin ε ^ 2)⁻¹ ≤
      (Real.pi / 2) ^ (d + 1) * (1 / ε ^ (d + 1)) := by
  have hjordan : 2 / Real.pi * ε ≤ Real.sin ε := Real.mul_le_sin hε₀.le hε_pi
  have hlhs_pos : 0 < 2 / Real.pi * ε := mul_pos (div_pos zero_lt_two Real.pi_pos) hε₀
  have hsin_pos : 0 < Real.sin ε := lt_of_lt_of_le hlhs_pos hjordan
  have hinv_sin : (Real.sin ε)⁻¹ ≤ Real.pi / 2 * ε⁻¹ := by
    have h1 := inv_anti₀ hlhs_pos hjordan
    have h2 : (2 / Real.pi * ε)⁻¹ = Real.pi / 2 * ε⁻¹ := by
      field_simp [Real.pi_pos.ne', hε₀.ne']
    exact h1.trans_eq h2
  have hcos_nonneg : 0 ≤ Real.cos ε :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hε_pi⟩
  have hcot_nonneg : 0 ≤ Real.cot ε := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg hcos_nonneg hsin_pos.le
  have hcot_le : Real.cot ε ≤ Real.pi / 2 * ε⁻¹ := by
    rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
    calc Real.cos ε * (Real.sin ε)⁻¹
        ≤ 1 * (Real.sin ε)⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one ε) (inv_nonneg.mpr hsin_pos.le)
      _ = (Real.sin ε)⁻¹ := one_mul _
      _ ≤ Real.pi / 2 * ε⁻¹ := hinv_sin
  have hinv_sq : (Real.sin ε ^ 2)⁻¹ ≤ (Real.pi / 2 * ε⁻¹) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_sin 2
  have hrhs_nonneg : 0 ≤ Real.pi / 2 * ε⁻¹ :=
    mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two) (inv_nonneg.mpr hε₀.le)
  have hexp : (d - 1) + 2 = d + 1 := by omega
  calc Real.cot ε ^ (d - 1) * (Real.sin ε ^ 2)⁻¹
      ≤ (Real.pi / 2 * ε⁻¹) ^ (d - 1) * (Real.pi / 2 * ε⁻¹) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hcot_nonneg hcot_le _) hinv_sq
          (inv_nonneg.mpr (sq_nonneg _)) (pow_nonneg hrhs_nonneg _)
    _ = (Real.pi / 2 * ε⁻¹) ^ (d + 1) := by rw [← pow_add, hexp]
    _ = (Real.pi / 2) ^ (d + 1) * (1 / ε ^ (d + 1)) := by
        rw [mul_pow, inv_pow, one_div]

/-- Regularized polynomial upper bound on $[0, \pi/2 - \epsilon]$ for $d \ge 1$ and
$\epsilon > 0$: $|J_d(\psi)| = J_d(\psi) \le (\pi/2)^{d+1} \cdot \epsilon^{-(d+1)}$. -/
theorem jacobianDistortionFactor_le_regularized_bound {d : ℕ} (hd : 1 ≤ d) {ε ψ : ℝ}
    (hε : 0 < ε) (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2 - ε)) :
    |jacobianDistortionFactor d ψ| = jacobianDistortionFactor d ψ ∧
      jacobianDistortionFactor d ψ ≤ (Real.pi / 2) ^ (d + 1) * (1 / ε ^ (d + 1)) := by
  have hIco : ψ ∈ Set.Ico 0 (Real.pi / 2) := ⟨hψ.1, by linarith [hψ.2]⟩
  have hε_pi : ε ≤ Real.pi / 2 := by linarith [hψ.1, hψ.2]
  exact ⟨abs_of_nonneg (jacobianDistortionFactor_nonneg d hIco),
    (jacobianDistortionFactor_le_cot_mul_inv_sin_sq d hε hψ).trans
      (cot_mul_inv_sin_sq_le_pi_div_two_pow hd hε hε_pi)⟩

/-- Symmetric regularized polynomial upper bound on $[-(\pi/2 - \epsilon), \pi/2 - \epsilon]$ for
$d \ge 1$ and $\epsilon > 0$: $|J_d(\psi)| \le (\pi/2)^{d+1} \cdot \epsilon^{-(d+1)}$. -/
theorem abs_jacobianDistortionFactor_le_symmetric_Icc {d : ℕ} (hd : 1 ≤ d) {ε ψ : ℝ}
    (hε : 0 < ε) (hψ : ψ ∈ Set.Icc (-(Real.pi / 2) + ε) (Real.pi / 2 - ε)) :
    |jacobianDistortionFactor d ψ| ≤ (Real.pi / 2) ^ (d + 1) * (1 / ε ^ (d + 1)) := by
  have habs_le : |ψ| ≤ Real.pi / 2 - ε := abs_le.mpr ⟨by linarith [hψ.1], hψ.2⟩
  have habs_lt : |ψ| < Real.pi / 2 := by linarith
  rw [abs_jacobianDistortionFactor_eq_of_abs_lt d habs_lt]
  exact (jacobianDistortionFactor_le_regularized_bound hd hε ⟨abs_nonneg ψ, habs_le⟩).2

/-- Combined theorem on regularization of Jacobian divergence for $d \ge 1$:
1. $J_d(\psi) \sim (\pi/2 - \psi)^{-(d+1)}$ as $\psi \to (\pi/2)^-$;
2. For every $\epsilon > 0$, `sphericalHopChart y₀` is $C^\infty$ smooth on
   $(-\pi/2, \pi/2 - \epsilon] \times \mathbb{R}^d$;
3. With explicit dimension-only constant $C = (\pi/2)^{d+1} > 0$, both $J_d(\psi)$ and
   $|\det(\mathrm{D}\hat{\mathbf{y}}(\psi, \mathbf{v}))|$ are bounded above by
   $C \cdot \epsilon^{-(d+1)}$ for all $\epsilon > 0$ and $\psi \in [0, \pi/2 - \epsilon]$. -/
theorem regularization_of_jacobian_divergence {d : ℕ} (hd : 1 ≤ d)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    Asymptotics.IsEquivalent (𝓝[<] (Real.pi / 2)) (jacobianDistortionFactor d)
      (fun ψ ↦ 1 / (Real.pi / 2 - ψ) ^ (d + 1)) ∧
    (∀ ε > 0, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sphericalHopChart y₀ q.1 q.2)
      (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2 - ε) ×ˢ Set.univ)) ∧
    ∃ C > 0, ∀ ε > 0, ∀ ψ ∈ Set.Icc 0 (Real.pi / 2 - ε),
      jacobianDistortionFactor d ψ ≤ C * (1 / ε ^ (d + 1)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)),
        v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        (∀ i, ⟪v, w i⟫_ℝ = 0) → Orthonormal ℝ w →
        |(sphericalJacobianMatrix hd ψ v w).det| ≤ C * (1 / ε ^ (d + 1)) := by
  refine ⟨isEquivalent_jacobianDistortionFactor hd,
    fun ε hε ↦ contDiffOn_sphericalHopChart_Ioc_sub y₀ hε,
    (Real.pi / 2) ^ (d + 1), pow_pos (div_pos Real.pi_pos zero_lt_two) _, ?_⟩
  intro ε hε ψ hψ
  have hbound := (jacobianDistortionFactor_le_regularized_bound hd hε hψ).2
  refine ⟨hbound, fun v w hv horth hw ↦ ?_⟩
  have hIco : ψ ∈ Set.Ico 0 (Real.pi / 2) := ⟨hψ.1, by linarith [hψ.2]⟩
  rw [abs_det_sphericalJacobianMatrix_eq_jacobianDistortionFactor hd hIco hv horth hw]
  exact hbound

end Regularization

/-! ### Unregularized Lower-Endpoint Counterexample on $(-\pi/2, \pi/2 - \epsilon]$ -/

section LowerEndpointCounterexample

/-- In dimension $d = 3$ ($S^2 \subset \mathbb{R}^3$),
$J_3(\psi) = \tan(\psi)^2(\cos^2 \psi)^{-1}$ is an even function of $\psi$ and diverges to
$+\infty$ as $\psi \to (-\pi/2)^+$. -/
theorem tendsto_jacobianDistortionFactor_three_neg_pi_div_two :
    Filter.Tendsto (jacobianDistortionFactor 3) (𝓝[>] (-(Real.pi / 2))) Filter.atTop := by
  have hneg : Filter.Tendsto (fun ψ : ℝ ↦ -ψ) (𝓝[>] (-(Real.pi / 2))) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (-(Real.pi / 2))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ψ hψ
      rw [mem_Iio]
      have hgt : -(Real.pi / 2) < ψ := hψ
      linarith
  refine ((tendsto_jacobianDistortionFactor_atTop (by omega : 1 ≤ 3)).comp hneg).congr fun ψ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [jacobianDistortionFactor_apply, jacobianDistortionFactor_apply, Real.tan_neg, Real.cos_neg]
  ring

/-- Counterexample in dimension $d = 3$ ($S^2 \subset \mathbb{R}^3$): on the asymmetric half-open
interval $(-\pi/2, \pi/2 - \epsilon]$ ($\epsilon < \pi$), $J_3(\psi)$ exceeds every real bound $M$
near $-\pi/2$. -/
theorem jacobian_unbounded_near_neg_pi_div_two {ε : ℝ} (hε_pi : ε < Real.pi) (M : ℝ) :
    ∃ ψ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2 - ε), M < jacobianDistortionFactor 3 ψ := by
  have hdiv := tendsto_jacobianDistortionFactor_three_neg_pi_div_two
  have hev_M : ∀ᶠ ψ in 𝓝[>] (-(Real.pi / 2)), M < jacobianDistortionFactor 3 ψ :=
    hdiv.eventually (Filter.eventually_gt_atTop M)
  have hev_lt : ∀ᶠ ψ in 𝓝[>] (-(Real.pi / 2)), ψ < Real.pi / 2 - ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have hev : ∀ᶠ ψ in 𝓝[>] (-(Real.pi / 2)),
      ψ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2 - ε) ∧ M < jacobianDistortionFactor 3 ψ := by
    filter_upwards [self_mem_nhdsWithin, hev_lt, hev_M] with ψ hgt hlt hM
    exact ⟨⟨hgt, hlt.le⟩, hM⟩
  have _ : (𝓝[>] (-(Real.pi / 2))).NeBot := nhdsGT_neBot (-(Real.pi / 2))
  exact hev.exists

/-- Refutation of a uniform $C / \epsilon^{d+1}$ bound on the unregularized asymmetric interval
$(-\pi/2, \pi/2 - \epsilon]$ in dimension $d = 3$. -/
theorem not_exists_uniform_bound_on_asymmetric_Ioc :
    ¬ ∃ C : ℝ, ∀ ε > 0, ∀ ψ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2 - ε),
      jacobianDistortionFactor 3 ψ ≤ C * (1 / ε ^ (3 + 1)) := by
  rintro ⟨C, hC⟩
  let ε : ℝ := Real.pi / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith [Real.pi_pos]
  have hε_pi : ε < Real.pi := by dsimp [ε]; linarith [Real.pi_pos]
  obtain ⟨ψ, hψ, hgt⟩ := jacobian_unbounded_near_neg_pi_div_two hε_pi (C * (1 / ε ^ (3 + 1)))
  exact not_le_of_gt hgt (hC ε hε_pos ψ hψ)

end LowerEndpointCounterexample

end Papers.arxiv_2502_00304
