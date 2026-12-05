module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19160.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Fundamental Properties of $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ for `arXiv:2505.19160`

Sharp coefficient bounds, equivalence with $\mathcal{D}(\alpha, M)$, growth estimates, Jacobian
bounds, and sufficient coefficient conditions for $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ from
Section 2 of Raju Biswas, *"On certain subclasses of analytic and harmonic mappings"*
(`arXiv:2505.19160`).

## Main declarations

* `isClassDH0_iff_forall_unit_isClassD`, `isClassDH0_iff_forall_unit_isClassD_of_parts`:
  equivalence between $f = h + \overline{g} \in \mathcal{D}_{\mathcal{H}}^0(\alpha, M)$ and
  $h + \varepsilon g \in \mathcal{D}(\alpha, M)$ for all $|\varepsilon| = 1$.
* `IsClassD.norm_taylorCoeffZero_le`, `IsClassDH0.norm_taylorCoeffZero_add_le`,
  `IsClassDH0.norm_taylorCoeffZero_analyticPart_le`,
  `IsClassDH0.norm_taylorCoeffZero_coAnalyticPart_le`, `isClassDH0_extremalAnalytic`,
  `isClassDH0_extremalCoAnalytic`, `IsClassBH0.norm_taylorCoeffZero_add_le`,
  `IsClassBH0.norm_taylorCoeffZero_analyticPart_le`,
  `IsClassBH0.norm_taylorCoeffZero_coAnalyticPart_le`: sharp coefficient bounds and $\alpha = 1$
  specialization.
* `IsClassD.norm_alphaDiffOp_sub_le`, `IsClassD.norm_deriv_sub_one_le`,
  `IsClassDH0.norm_deriv_analyticPart_add_coAnalyticPart_le`, `IsClassDH0.norm_sub_id_le`,
  `IsClassDH0.norm_le_and_ge`, `IsClassBH0.norm_le_and_ge`: derivative and growth bounds via
  real radial fencing, sharpness (repaired with $M r \le 2$ for the lower bound), and the
  counterexample at $M = 4$, $z = -3/4$.
* `IsClassDH0.isClassD_analyticPart`, `IsClassDH0.complexJacobian_le`,
  `complexJacobian_quad_analytic_eq`: sharp upper bound on the complex Jacobian.
* `isClassDH0_of_hasSum_coeff_le`, `isClassDH0_of_tsum_coeff_le`: sufficient coefficient
  condition.

## Source correspondence

Corresponds to Section 2 of `Biswas.tex` (`arXiv:2505.19160`,
submitted 2025-05-25):
* Lines 131–147 (`\label{T2}`, Theorem 2.1, Remark 2.1): `IsClassDH0.norm_taylorCoeffZero_*_le`,
  `isClassDH0_extremalAnalytic`, `isClassDH0_extremalCoAnalytic`,
  `IsClassBH0.norm_taylorCoeffZero_*`.
* Lines 151–167 (`\label{T1}`, Theorem 2.2): `isClassDH0_iff_forall_unit_isClassD*`.
* Lines 169–217 (`\label{T3}`, Theorem 2.3, Remark 2.2): `IsClassDH0.norm_le_and_ge`,
  `norm_quad_analytic_*`, `lt_norm_of_two_lt_mul_norm`, `counterexample_growth_lower_bound`,
  `IsClassBH0.norm_le_and_ge`.
* Lines 219–227 (Theorem 2.4): `IsClassDH0.complexJacobian_le`, `complexJacobian_quad_analytic_eq`.
* Lines 229–241 (`\label{TT1}`, Theorem 2.5): `isClassDH0_of_{hasSum,tsum}_coeff_le`.

## Formalization Notes

Theorem 2.3 (`Biswas.tex:170–171, 215`) states that `|z| - M |z|^2 / 2 = |f(z)|` for
`f(z) = z + M z^2 / 2` across all nonzero `z ∈ \mathbb{D}`; this fails when `M |z| > 2`
(`counterexample_growth_lower_bound`) and is repaired under `M * r ≤ 2`
(`norm_quad_analytic_eq_lower`).
-/

public section

namespace Papers.arxiv_2505_19160

open Complex Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Auxiliary lemmas -/

section Helpers

private lemma norm_taylorCoeffZero_le_of_norm_le {ψ : ℂ → ℂ} {C : ℝ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ C) (k : ℕ) :
    ‖taylorCoeffZero ψ k‖ ≤ C := by
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖taylorCoeffZero ψ k‖ ≤ C / r ^ k := fun r hr ↦ by
    have hci :=
      (hψ.mono (Metric.closedBall_subset_ball hr.2)).circleIntegral_one_div_sub_center_pow_smul
        hr.1 k
    have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hcoeff : taylorCoeffZero ψ k =
        (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • ψ z := by
      rw [hci, taylorCoeffZero_def, smul_eq_mul, smul_eq_mul]; field_simp [h2pi_ne]
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r,
        ‖(1 / (z - 0) ^ (k + 1)) • ψ z‖ ≤ C / r ^ (k + 1) := fun z hz ↦ by
      have hznorm : ‖z‖ = r := by simpa using hz
      have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hznorm]; exact hr.2
      rw [smul_eq_mul, norm_mul, sub_zero, one_div, norm_inv, norm_pow, hznorm, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hbd z hzball) (pow_nonneg hr.1.le (k + 1))
    have hnorm :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.1.le hsphere
    rw [← hcoeff] at hnorm
    refine hnorm.trans_eq ?_
    rw [pow_succ']; field_simp [hr.1.ne']
  have htend : Tendsto (fun r : ℝ ↦ C / r ^ k) (𝓝[<] (1 : ℝ)) (𝓝 C) := by
    have hlim : Tendsto (fun r : ℝ ↦ C / r ^ k) (𝓝 (1 : ℝ)) (𝓝 (C / (1 : ℝ) ^ k)) :=
      tendsto_const_nhds.div (tendsto_id.pow k) (by norm_num)
    simpa using hlim.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle)

private lemma taylorCoeffZero_sub_const {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (fun z ↦ ψ z - c) k = taylorCoeffZero ψ k := by
  let a : ℕ → ℂ := fun m ↦ taylorCoeffZero ψ m - if m = 0 then c else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ a m * z ^ m) (ψ z - c) := fun z hz ↦ by
    have h2 : HasSum (fun m : ℕ ↦ (if m = 0 then c else 0) * z ^ m) c := by
      simpa using hasSum_single (0 : ℕ)
        (f := fun m : ℕ ↦ (if m = 0 then c else 0) * z ^ m) (fun b hb ↦ by simp [hb])
    refine ((hasSum_taylorCoeffZero_mul_pow hψ hz).sub h2).congr_fun fun m ↦ ?_
    simp only [a]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
  simp [a, Nat.ne_of_gt hk]

private lemma exists_unit_norm_add_mul_eq (u v : ℂ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ‖u + ε * v‖ = ‖u‖ + ‖v‖ := by
  classical
  by_cases hu : u = 0
  · subst hu; exact ⟨1, norm_one, by simp⟩
  by_cases hv : v = 0
  · subst hv; exact ⟨1, norm_one, by simp⟩
  refine ⟨(u / (‖u‖ : ℂ)) * ((‖v‖ : ℂ) / v), ?_, ?_⟩
  · rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u), Real.norm_of_nonneg (norm_nonneg v),
      div_self (norm_ne_zero_iff.mpr hu), div_self (norm_ne_zero_iff.mpr hv), one_mul]
  · have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have heq : u + (u / (‖u‖ : ℂ)) * ((‖v‖ : ℂ) / v) * v =
        ((1 + ‖v‖ / ‖u‖ : ℝ) : ℂ) * u := by push_cast; field_simp [hv, hu_norm]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [hu_norm]

private lemma alphaDiffOp_weight_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : 0 ≤ (n : ℝ) ^ 2 - 2 * (n : ℝ) := by nlinarith
  linarith [mul_nonneg hsq hα.le]

private lemma hasDerivAt_z_add_const_pow (c : ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w + c * w ^ (k + 1)) (1 + ((k + 1 : ℕ) : ℂ) * c * z ^ k) z := by
  have h : HasDerivAt (fun w : ℂ ↦ w + c * w ^ (k + 1))
      (1 + c * (((k + 1 : ℕ) : ℂ) * z ^ (k + 1 - 1))) z :=
    (hasDerivAt_id z).add ((hasDerivAt_pow (k + 1) z).const_mul c)
  exact h.congr_deriv (by simp only [Nat.add_sub_cancel]; ring)

private lemma hasDerivAt_const_pow (c : ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c * w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * c * z ^ k) z := by
  have h : HasDerivAt (fun w : ℂ ↦ c * w ^ (k + 1))
      (c * (((k + 1 : ℕ) : ℂ) * z ^ (k + 1 - 1))) z :=
    (hasDerivAt_pow (k + 1) z).const_mul c
  exact h.congr_deriv (by simp only [Nat.add_sub_cancel]; ring)

private lemma alphaDiffOp_const_pow (α : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    alphaDiffOp α (fun w ↦ c * w ^ (m + 2)) z =
      (((m + 2 : ℝ) + ((m + 2 : ℝ) ^ 2 - 2 * (m + 2 : ℝ)) * α : ℝ) : ℂ) * c * z ^ (m + 1) := by
  have hd1 : deriv (fun u : ℂ ↦ c * u ^ (m + 2)) =
      fun w ↦ ((m + 2 : ℕ) : ℂ) * c * w ^ (m + 1) :=
    funext fun w ↦ (hasDerivAt_const_pow c (m + 1) w).deriv
  have hd2 : deriv (deriv (fun u ↦ c * u ^ (m + 2))) z =
      ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * c * z ^ m := by
    rw [hd1]
    exact (hasDerivAt_const_pow (((m + 2 : ℕ) : ℂ) * c) m z).deriv.trans (by ring)
  rw [alphaDiffOp_apply, (hasDerivAt_const_pow c (m + 1) z).deriv, hd2, pow_succ']
  push_cast; ring

private lemma alphaDiffOp_z_add_const_pow (α : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    alphaDiffOp α (fun w ↦ w + c * w ^ (m + 2)) z - ((1 - α : ℝ) : ℂ) =
      (((m + 2 : ℝ) + ((m + 2 : ℝ) ^ 2 - 2 * (m + 2 : ℝ)) * α : ℝ) : ℂ) * c * z ^ (m + 1) := by
  have hd1 : deriv (fun u : ℂ ↦ u + c * u ^ (m + 2)) z =
      1 + ((m + 2 : ℕ) : ℂ) * c * z ^ (m + 1) :=
    (hasDerivAt_z_add_const_pow c (m + 1) z).deriv
  have hd1_eq : deriv (fun u : ℂ ↦ u + c * u ^ (m + 2)) =
      fun w ↦ 1 + ((m + 2 : ℕ) : ℂ) * c * w ^ (m + 1) :=
    funext fun w ↦ (hasDerivAt_z_add_const_pow c (m + 1) w).deriv
  have hd2 : deriv (deriv (fun u ↦ u + c * u ^ (m + 2))) z =
      ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * c * z ^ m := by
    rw [hd1_eq]
    have h := (hasDerivAt_const z (1 : ℂ)).add
      (hasDerivAt_const_pow (((m + 2 : ℕ) : ℂ) * c) m z)
    have h' : HasDerivAt (fun w : ℂ ↦ 1 + ((m + 2 : ℕ) : ℂ) * c * w ^ (m + 1))
        (0 + ((m + 1 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) * c) * z ^ m) z := h
    rw [h'.deriv]; ring
  rw [alphaDiffOp_apply, hd1, hd2, pow_succ']; push_cast; ring

private lemma isClassD_congr_eqOn {α M : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball 0 1)) (hD : IsClassD α M φ₁) : IsClassD α M φ₂ := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1.congr heq, fun z hz ↦ ?_⟩
  have hnhd : φ₁ =ᶠ[𝓝 z] φ₂ := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hd : deriv φ₁ =ᶠ[𝓝 z] deriv φ₂ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
  have hop : alphaDiffOp α φ₂ z = alphaDiffOp α φ₁ z := by
    simp only [alphaDiffOp_apply, hnhd.deriv_eq, hd.deriv_eq]
  rw [hop]
  exact hD.2.2.2 z hz

end Helpers

/-! ### Theorem 2.2: Equivalence with $\mathcal{D}(\alpha, M)$ -/

section Equivalence

/-- Equivalence with $\mathcal{D}(\alpha, M)$: a normalized harmonic mapping `f ∈ \mathcal{H}`
belongs to `IsClassDH0 α M` if and only if `F_ε = h + ε g` belongs to `IsClassD α M` for every
unit complex number `ε` (`‖ε‖ = 1`). -/
theorem isClassDH0_iff_forall_unit_isClassD {α M : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonic f) :
    IsClassDH0 α M f ↔
      ∀ ε : ℂ, ‖ε‖ = 1 →
        IsClassD α M (fun z ↦ harmonicAnalyticPart f z + ε * harmonicCoAnalyticPart f z) := by
  let h := harmonicAnalyticPart f
  let g := harmonicCoAnalyticPart f
  have hh := hf.isNormalizedAnalytic_analyticPart
  have hg := hf.differentiableOn_coAnalyticPart
  have hg0 := hf.coAnalyticPart_zero
  constructor
  · intro hfD ε hε
    obtain ⟨hM, hα, hf0, hbd⟩ := hfD
    refine ⟨hM, hα, isNormalizedAnalytic_iff.mpr ⟨hh.differentiableOn.add (hg.const_mul ε),
      by simp [hh.map_zero, hg0], ?_⟩, fun z hz ↦ ?_⟩
    · have hh0 := hh.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hg0' := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hd : HasDerivAt (fun z ↦ h z + ε * g z) (deriv h 0 + ε * deriv g 0) 0 :=
        hh0.hasDerivAt.add (hg0'.hasDerivAt.const_mul ε)
      rw [hd.deriv, hh.deriv_zero, hf0.deriv_coAnalyticPart_zero, mul_zero, add_zero]
    · rw [alphaDiffOp_add α hh.differentiableOn (hg.const_mul ε) hz,
        alphaDiffOp_const_mul α ε hg hz]
      have hre : alphaDiffOp α h z + ε * alphaDiffOp α g z - ((1 - α : ℝ) : ℂ) =
          (alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)) + ε * alphaDiffOp α g z := by ring
      rw [hre]
      calc ‖(alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)) + ε * alphaDiffOp α g z‖
          ≤ ‖alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)‖ + ‖ε * alphaDiffOp α g z‖ := norm_add_le _ _
        _ = ‖alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)‖ + ‖alphaDiffOp α g z‖ := by
          rw [norm_mul, hε, one_mul]
        _ ≤ M := by linarith [hbd z hz]
  · intro hF
    obtain ⟨hM, hα, hF1A, _⟩ := hF 1 norm_one
    have hdg0 : deriv g 0 = 0 := by
      have hh0 := hh.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hg0' := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hd : HasDerivAt (fun z ↦ h z + (1 : ℂ) * g z) (deriv h 0 + (1 : ℂ) * deriv g 0) 0 :=
        hh0.hasDerivAt.add (hg0'.hasDerivAt.const_mul 1)
      have h1 := hF1A.deriv_zero
      rw [hd.deriv, hh.deriv_zero, one_mul] at h1
      calc deriv g 0 = (1 + deriv g 0) - 1 := by ring
        _ = 1 - 1 := by rw [h1]
        _ = 0 := by ring
    have hf0 : IsNormalizedHarmonicZero f := by
      refine isNormalizedHarmonicZero_iff.mpr ⟨hf, ?_⟩
      rw [planarWirtingerDerivBar_eq_conj_deriv_harmonicCoAnalyticPart
        (isNormalizedHarmonic_iff.mp hf).1 (mem_ball_self one_pos)]
      change conj (deriv g 0) = 0; rw [hdg0, map_zero]
    refine ⟨hM, hα, hf0, fun z hz ↦ ?_⟩
    obtain ⟨ε, hε, halign⟩ := exists_unit_norm_add_mul_eq
      (alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)) (alphaDiffOp α g z)
    have hFε := (hF ε hε).2.2.2 z hz
    have h_eq : alphaDiffOp α (fun w ↦ h w + ε * g w) z - ((1 - α : ℝ) : ℂ) =
        (alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)) + ε * alphaDiffOp α g z := by
      rw [alphaDiffOp_add α hh.differentiableOn (hg.const_mul ε) hz,
        alphaDiffOp_const_mul α ε hg hz]
      ring
    rw [h_eq, halign] at hFε; linarith

/-- Explicit decomposition form of the $\mathcal{D}(\alpha, M)$ equivalence: for
`f = h + conj g` on the open unit disk with `IsNormalizedAnalytic h`, `g` holomorphic, and
`g 0 = 0`, `IsClassDH0 α M f` holds if and only if `h + ε g ∈ IsClassD α M` for every
`‖ε‖ = 1`. -/
theorem isClassDH0_iff_forall_unit_isClassD_of_parts {α M : ℝ} {f h g : ℂ → ℂ}
    (hh : IsNormalizedAnalytic h) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    IsClassDH0 α M f ↔ ∀ ε : ℂ, ‖ε‖ = 1 → IsClassD α M (fun z ↦ h z + ε * g z) := by
  have hfH := isNormalizedHarmonic_iff_exists.mpr ⟨h, g, hh, hg, hg0, heq⟩
  obtain ⟨heq_h, heq_g⟩ := eqOn_harmonicParts hh.differentiableOn hg hg0 heq
  rw [isClassDH0_iff_forall_unit_isClassD hfH]
  refine forall₂_congr fun ε _ ↦ ?_
  have heq_sum : Set.EqOn
      (fun z ↦ harmonicAnalyticPart f z + ε * harmonicCoAnalyticPart f z)
      (fun z ↦ h z + ε * g z) (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only; rw [heq_h hz, heq_g hz]
  exact ⟨isClassD_congr_eqOn heq_sum, isClassD_congr_eqOn heq_sum.symm⟩

end Equivalence

/-! ### Theorem 2.1 and Remark 2.1: Sharp coefficient bounds -/

section CoefficientBounds

/-- Coefficient bound for the analytic class $\mathcal{D}(\alpha, M)$: every `φ ∈ IsClassD α M`
satisfies `‖taylorCoeffZero φ n‖ ≤ M / (n + (n^2 - 2n)α)` for `n ≥ 2`. -/
theorem IsClassD.norm_taylorCoeffZero_le {α M : ℝ} {φ : ℂ → ℂ} (hφ : IsClassD α M φ)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero φ n‖ ≤ M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) := by
  obtain ⟨_, hα, hφA, hbd⟩ := hφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdiff : DifferentiableOn ℂ (fun z ↦ alphaDiffOp α φ z - ((1 - α : ℝ) : ℂ))
      (Metric.ball 0 1) :=
    (differentiableOn_alphaDiffOp α hφA.differentiableOn).sub (differentiableOn_const _)
  have hcauchy := norm_taylorCoeffZero_le_of_norm_le hdiff hbd (m + 1)
  rw [taylorCoeffZero_sub_const (differentiableOn_alphaDiffOp α hφA.differentiableOn)
      ((1 - α : ℝ) : ℂ) (by omega),
    taylorCoeffZero_alphaDiffOp α hφA.differentiableOn (m + 1)] at hcauchy
  have hpos := alphaDiffOp_weight_pos hα.1 (by omega : 2 ≤ m + 2)
  have hpos' : 0 ≤ (((m + 1 : ℕ) : ℝ) + 1) +
      ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 2 * (((m + 1 : ℕ) : ℝ) + 1)) * α := by
    push_cast at hpos ⊢; linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos'] at hcauchy
  have hmul : (((m + 2 : ℕ) : ℝ) + (((m + 2 : ℕ) : ℝ) ^ 2 - 2 * ((m + 2 : ℕ) : ℝ)) * α) *
      ‖taylorCoeffZero φ (m + 2)‖ ≤ M := by
    convert hcauchy using 2; push_cast; ring
  exact (le_div_iff₀' hpos).mpr hmul

/-- Combined coefficient bound on $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: for
`f ∈ IsClassDH0 α M` and `n ≥ 2`, `‖a_n‖ + ‖b_n‖ ≤ M / (n + (n^2 - 2n)α)`. -/
theorem IsClassDH0.norm_taylorCoeffZero_add_le {α M : ℝ} {f : ℂ → ℂ} (hf : IsClassDH0 α M f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
      ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖ ≤
      M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) := by
  let h := harmonicAnalyticPart f
  let g := harmonicCoAnalyticPart f
  have hfH := (isNormalizedHarmonicZero_iff.mp hf.2.2.1).1
  have hh := hfH.isNormalizedAnalytic_analyticPart
  have hg := hfH.differentiableOn_coAnalyticPart
  obtain ⟨ε, hε, halign⟩ :=
    exists_unit_norm_add_mul_eq (taylorCoeffZero h n) (taylorCoeffZero g n)
  have hcoeff_bd :=
    ((isClassDH0_iff_forall_unit_isClassD hfH).mp hf ε hε).norm_taylorCoeffZero_le hn
  have hcoeff_eq : taylorCoeffZero (fun z ↦ h z + ε * g z) n =
      taylorCoeffZero h n + ε * taylorCoeffZero g n := by
    refine taylorCoeffZero_eq_of_hasSum_on_ball
      (f := fun z ↦ h z + ε * g z) (a := fun k ↦ taylorCoeffZero h k + ε * taylorCoeffZero g k)
      (fun z hz ↦ ?_) n
    have h1 := hasSum_taylorCoeffZero_mul_pow hh.differentiableOn hz
    have h2 := (hasSum_taylorCoeffZero_mul_pow hg hz).mul_left ε
    exact (h1.add h2).congr_fun fun k ↦ by ring
  rw [hcoeff_eq, halign] at hcoeff_bd; exact hcoeff_bd

/-- Analytic-part coefficient bound on $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: for
`f ∈ IsClassDH0 α M` and `n ≥ 2`, `‖a_n‖ ≤ M / (n + (n^2 - 2n)α)`. -/
theorem IsClassDH0.norm_taylorCoeffZero_analyticPart_le {α M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ ≤
      M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hf.norm_taylorCoeffZero_add_le hn)

/-- Co-analytic-part coefficient bound on $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: for
`f ∈ IsClassDH0 α M` and `n ≥ 2`, `‖b_n‖ ≤ M / (n + (n^2 - 2n)α)`. -/
theorem IsClassDH0.norm_taylorCoeffZero_coAnalyticPart_le {α M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖ ≤
      M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hf.norm_taylorCoeffZero_add_le hn)

/-- Sharpness witness for the analytic-part coefficient bound: for `n ≥ 2`, `M > 0`, and
`α ∈ (0, 1]`, the function `f₁(z) = z + (M / (n + (n^2 - 2n)α)) z^n` belongs to
`IsClassDH0 α M` and achieves equality in the `n`-th analytic coefficient bound. -/
theorem isClassDH0_extremalAnalytic {α M : ℝ} (hM : 0 < M) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) :
    let c : ℝ := M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α)
    let f₁ : ℂ → ℂ := fun z ↦ z + (c : ℂ) * z ^ n
    IsClassDH0 α M f₁ ∧ ‖taylorCoeffZero (harmonicAnalyticPart f₁) n‖ = c := by
  intro c f₁
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos := alphaDiffOp_weight_pos hα.1 hn
  have hdiff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    (differentiable_id.add
      (differentiable_const _ |>.mul (differentiable_pow (m + 2)))).differentiableOn
  have hf₁A : IsNormalizedAnalytic f₁ :=
    isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [f₁], by
      simpa [f₁] using (hasDerivAt_z_add_const_pow (c : ℂ) (m + 1) 0).deriv⟩
  have hmem : IsClassDH0 α M f₁ := by
    refine isClassDH0_iff_exists.mpr
      ⟨hM, hα, f₁, 0, hf₁A, differentiableOn_const 0, rfl, by simp, fun z _ ↦ by simp [f₁],
        fun z hz ↦ ?_⟩
    have hop_g : alphaDiffOp α (0 : ℂ → ℂ) z = 0 := by
      simp [alphaDiffOp_apply, show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]
    rw [hop_g, norm_zero, sub_zero]
    have hc_eq : (((m + 2 : ℝ) + ((m + 2 : ℝ) ^ 2 - 2 * (m + 2 : ℝ)) * α : ℝ) : ℂ) * (c : ℂ) =
        (M : ℂ) := by
      dsimp only [c]; push_cast
      have hne : ((m : ℝ) + 2 + (((m : ℝ) + 2) ^ 2 - 2 * ((m : ℝ) + 2)) * α) ≠ 0 := by
        push_cast at hpos; linarith
      exact_mod_cast mul_div_cancel₀ M hne
    have hop_h : alphaDiffOp α f₁ z - ((1 - α : ℝ) : ℂ) = (M : ℂ) * z ^ (m + 1) := by
      dsimp only [f₁]; rw [alphaDiffOp_z_add_const_pow α (c : ℂ) m z, hc_eq]
    rw [hop_h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM.le]
    have hzn : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    nlinarith
  refine ⟨hmem, ?_⟩
  have hcoeff_eq := taylorCoeffZero_harmonicAnalyticPart_eq (f := f₁) hdiff
    (differentiableOn_const 0) rfl (fun z _ ↦ by simp [f₁]) (m + 2)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦
        ((if k = 1 then (1 : ℂ) else 0) + (if k = m + 2 then (c : ℂ) else 0)) * z ^ k)
        (f₁ z) := fun z _ ↦ by
    have h1 : HasSum (fun k : ℕ ↦ (if k = 1 then (1 : ℂ) else 0) * z ^ k) z := by
      simpa using hasSum_single (1 : ℕ)
        (f := fun k : ℕ ↦ (if k = 1 then (1 : ℂ) else 0) * z ^ k) (fun b hb ↦ by simp [hb])
    have h2 : HasSum (fun k : ℕ ↦ (if k = m + 2 then (c : ℂ) else 0) * z ^ k)
        ((c : ℂ) * z ^ (m + 2)) := by
      simpa using hasSum_single (m + 2)
        (f := fun k : ℕ ↦ (if k = m + 2 then (c : ℂ) else 0) * z ^ k) (fun b hb ↦ by simp [hb])
    exact (h1.add h2).congr_fun fun k ↦ by ring
  rw [hcoeff_eq, taylorCoeffZero_eq_of_hasSum_on_ball hsum (m + 2)]
  have h1ne : m + 2 ≠ 1 := by omega
  simp only [h1ne, ↓reduceIte, zero_add, Complex.norm_real]
  exact Real.norm_of_nonneg (div_nonneg hM.le (by push_cast at hpos ⊢; linarith))

/-- Sharpness witness for the co-analytic-part coefficient bound: for `n ≥ 2`, `M > 0`, and
`α ∈ (0, 1]`, the function `f₂(z) = z + (M / (n + (n^2 - 2n)α)) conj (z^n)` belongs to
`IsClassDH0 α M` and achieves equality in the `n`-th co-analytic coefficient bound. -/
theorem isClassDH0_extremalCoAnalytic {α M : ℝ} (hM : 0 < M) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) :
    let c : ℝ := M / ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α)
    let f₂ : ℂ → ℂ := fun z ↦ z + conj ((c : ℂ) * z ^ n)
    IsClassDH0 α M f₂ ∧ ‖taylorCoeffZero (harmonicCoAnalyticPart f₂) n‖ = c := by
  intro c f₂
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos := alphaDiffOp_weight_pos hα.1 hn
  let g : ℂ → ℂ := fun z ↦ (c : ℂ) * z ^ (m + 2)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiable_const _ |>.mul (differentiable_pow (m + 2))).differentiableOn
  have hdg0 : deriv g 0 = 0 := by simp [g, (hasDerivAt_const_pow (c : ℂ) (m + 1) 0).deriv]
  have hmem : IsClassDH0 α M f₂ := by
    refine isClassDH0_iff_exists.mpr
      ⟨hM, hα, id, g, isNormalizedAnalytic_id, hg_diff, by simp [g], hdg0,
        fun z _ ↦ rfl, fun z hz ↦ ?_⟩
    have hop_id : alphaDiffOp α id z - ((1 - α : ℝ) : ℂ) = 0 := by
      simp [alphaDiffOp_apply, deriv_id]
    have hc_eq : (((m + 2 : ℝ) + ((m + 2 : ℝ) ^ 2 - 2 * (m + 2 : ℝ)) * α : ℝ) : ℂ) * (c : ℂ) =
        (M : ℂ) := by
      dsimp only [c]; push_cast
      have hne : ((m : ℝ) + 2 + (((m : ℝ) + 2) ^ 2 - 2 * ((m : ℝ) + 2)) * α) ≠ 0 := by
        push_cast at hpos; linarith
      exact_mod_cast mul_div_cancel₀ M hne
    have hop_g : alphaDiffOp α g z = (M : ℂ) * z ^ (m + 1) := by
      dsimp only [g]; rw [alphaDiffOp_const_pow α (c : ℂ) m z, hc_eq]
    rw [hop_id, norm_zero, hop_g, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hM.le]
    have hzn : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    nlinarith
  refine ⟨hmem, ?_⟩
  have hcoeff_eq := taylorCoeffZero_harmonicCoAnalyticPart_eq (f := f₂)
    isNormalizedAnalytic_id.differentiableOn hg_diff (by simp [g]) (fun z _ ↦ rfl) (m + 2)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = m + 2 then (c : ℂ) else 0) * z ^ k) (g z) := fun z _ ↦ by
    simpa [g] using hasSum_single (m + 2)
      (f := fun k : ℕ ↦ (if k = m + 2 then (c : ℂ) else 0) * z ^ k) (fun b hb ↦ by simp [hb])
  rw [hcoeff_eq, taylorCoeffZero_eq_of_hasSum_on_ball hsum (m + 2)]
  simp only [↓reduceIte, Complex.norm_real]
  exact Real.norm_of_nonneg (div_nonneg hM.le (by push_cast at hpos ⊢; linarith))

/-- Combined coefficient bound for $\mathcal{B}_{\mathcal{H}}^0(M)$ (`α = 1`): for
`f ∈ IsClassBH0 M` and `n ≥ 2`, `‖a_n‖ + ‖b_n‖ ≤ M / (n * (n - 1))`. -/
theorem IsClassBH0.norm_taylorCoeffZero_add_le {M : ℝ} {f : ℂ → ℂ} (hf : IsClassBH0 M f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
      ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖ ≤ M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hbd := (isClassDH0_one_iff_isClassBH0.mpr hf).norm_taylorCoeffZero_add_le hn
  have halg : (n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * 1 = (n : ℝ) * ((n : ℝ) - 1) := by ring
  rwa [halg] at hbd

/-- Analytic-part coefficient bound for $\mathcal{B}_{\mathcal{H}}^0(M)$ (`α = 1`). -/
theorem IsClassBH0.norm_taylorCoeffZero_analyticPart_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassBH0 M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicAnalyticPart f) n‖ ≤ M / ((n : ℝ) * ((n : ℝ) - 1)) :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hf.norm_taylorCoeffZero_add_le hn)

/-- Co-analytic-part coefficient bound for $\mathcal{B}_{\mathcal{H}}^0(M)$ (`α = 1`). -/
theorem IsClassBH0.norm_taylorCoeffZero_coAnalyticPart_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassBH0 M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖ ≤ M / ((n : ℝ) * ((n : ℝ) - 1)) :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hf.norm_taylorCoeffZero_add_le hn)

end CoefficientBounds

/-! ### Theorem 2.3 and Remark 2.2: Derivative and growth estimates -/

section GrowthEstimates

/-- Schwarz lemma bound for the differential operator on $\mathcal{D}(\alpha, M)$:
`‖alphaDiffOp α φ z - (1 - α)‖ ≤ M * ‖z‖` on `Metric.ball 0 1`. -/
theorem IsClassD.norm_alphaDiffOp_sub_le {α M : ℝ} {φ : ℂ → ℂ} (hφ : IsClassD α M φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖alphaDiffOp α φ z - ((1 - α : ℝ) : ℂ)‖ ≤ M * ‖z‖ := by
  obtain ⟨_, _, hφA, hbd⟩ := hφ
  let ψ : ℂ → ℂ := fun w ↦ alphaDiffOp α φ w - ((1 - α : ℝ) : ℂ)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_alphaDiffOp α hφA.differentiableOn).sub (differentiableOn_const _)
  have hψ0 : ψ 0 = 0 := by simp [ψ, alphaDiffOp_apply, hφA.deriv_zero]
  have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.closedBall (ψ 0) M) := fun w hw ↦ by
    rw [hψ0, mem_closedBall, dist_zero_right]; exact hbd w hw
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψ_diff hmaps hz
  rw [hψ0, div_one] at hsch
  simpa [ψ, dist_zero_right] using hsch

/-- Derivative deviation bound for $\mathcal{D}(\alpha, M)$: every `φ ∈ IsClassD α M` satisfies
`‖deriv φ z - 1‖ ≤ M * ‖z‖` on `Metric.ball 0 1`. -/
theorem IsClassD.norm_deriv_sub_one_le {α M : ℝ} {φ : ℂ → ℂ} (hφ : IsClassD α M φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv φ z - 1‖ ≤ M * ‖z‖ := by
  have hα := hφ.2.1
  have hφA := hφ.2.2.1
  have hα_pos : 0 < α := hα.1
  have hexp_nonneg : 0 ≤ 1 / α - 1 := sub_nonneg.mpr ((one_le_div hα_pos).mpr hα.2)
  have hd1 := hφA.differentiableOn.deriv isOpen_ball
  have hznorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hfence : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖deriv φ z - 1‖ ≤
      M * ‖z‖ - M * ‖z‖ * ε ^ (1 / α) + ε ^ (1 / α - 1) * ‖deriv φ ((ε : ℂ) * z) - 1‖ := by
    intro ε hε
    let v : ℝ → ℂ := fun t ↦ ((t ^ (1 / α - 1) : ℝ) : ℂ) * (deriv φ ((t : ℂ) * z) - 1)
    let v' : ℝ → ℂ := fun t ↦ ((1 / α * t ^ (1 / α - 2) : ℝ) : ℂ) *
      (alphaDiffOp α φ ((t : ℂ) * z) - ((1 - α : ℝ) : ℂ))
    let B : ℝ → ℝ := fun t ↦ M * ‖z‖ * t ^ (1 / α) - M * ‖z‖ * ε ^ (1 / α) + ‖v ε‖
    let B' : ℝ → ℝ := fun t ↦ M * ‖z‖ / α * t ^ (1 / α - 1)
    have hseg : ∀ t ∈ Set.Icc ε 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hε.1.le.trans ht.1)]
      nlinarith [ht.2, norm_nonneg z]
    have hv_deriv : ∀ t ∈ Set.Icc ε 1, HasDerivAt v (v' t) t := fun t ht ↦ by
      have ht_pos : 0 < t := hε.1.trans_le ht.1
      have hpow : HasDerivAt (fun s : ℝ ↦ ((s ^ (1 / α - 1) : ℝ) : ℂ))
          (((1 / α - 1) * t ^ (1 / α - 1 - 1) : ℝ) : ℂ) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).ofReal_comp
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
      have hcomp : HasDerivAt (fun s : ℝ ↦ deriv φ ((s : ℂ) * z) - 1)
          (deriv (deriv φ) ((t : ℂ) * z) * z) t := by
        have hcomp0 : HasDerivAt (fun s : ℝ ↦ deriv φ ((s : ℂ) * z))
            (deriv (deriv φ) ((t : ℂ) * z) * z) t := by
          change HasDerivAt (deriv φ ∘ fun s : ℝ ↦ (s : ℂ) * z) _ t
          exact (hd1.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt.comp t hlin
        exact hcomp0.sub_const (1 : ℂ)
      refine (hpow.mul hcomp).congr_deriv ?_
      have hrpow_rel : t ^ (1 / α - 1) = t * t ^ (1 / α - 2) := by
        calc t ^ (1 / α - 1) = t ^ ((1 : ℝ) + (1 / α - 2)) := by ring_nf
          _ = t ^ (1 : ℝ) * t ^ (1 / α - 2) := Real.rpow_add ht_pos 1 (1 / α - 2)
          _ = t * t ^ (1 / α - 2) := by rw [Real.rpow_one]
      have hrpow_sub : t ^ (1 / α - 1 - 1) = t ^ (1 / α - 2) := by ring_nf
      dsimp only [v']; rw [hrpow_rel, hrpow_sub, alphaDiffOp_apply]
      push_cast; field_simp [hα_pos.ne']; ring
    have hB_deriv : ∀ t ∈ Set.Icc ε 1, HasDerivAt B (B' t) t := fun t ht ↦ by
      have hpow := (Real.hasDerivAt_rpow_const (p := 1 / α)
        (Or.inl (hε.1.trans_le ht.1).ne')).const_mul (M * ‖z‖)
      have hsub : HasDerivAt B (M * ‖z‖ * ((1 / α) * t ^ (1 / α - 1))) t :=
        (hpow.sub_const (M * ‖z‖ * ε ^ (1 / α))).add_const ‖v ε‖
      exact hsub.congr_deriv (by dsimp only [B']; ring)
    have hbd_deriv : ∀ t ∈ Set.Ico ε 1, ‖v' t‖ ≤ B' t := fun t ht ↦ by
      have ht_pos : 0 < t := hε.1.trans_le ht.1
      have hop := hφ.norm_alphaDiffOp_sub_le (hseg t (Set.Ico_subset_Icc_self ht))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hop
      have hcoeff_nn : 0 ≤ 1 / α * t ^ (1 / α - 2) :=
        mul_nonneg (one_div_nonneg.mpr hα_pos.le) (Real.rpow_nonneg ht_pos.le (1 / α - 2))
      dsimp only [v', B']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
      have hrpow_rel : t * t ^ (1 / α - 2) = t ^ (1 / α - 1) := by
        calc t * t ^ (1 / α - 2) = t ^ (1 : ℝ) * t ^ (1 / α - 2) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (1 / α - 2)) := (Real.rpow_add ht_pos 1 (1 / α - 2)).symm
          _ = t ^ (1 / α - 1) := by ring_nf
      calc 1 / α * t ^ (1 / α - 2) * ‖alphaDiffOp α φ ((t : ℂ) * z) - ((1 - α : ℝ) : ℂ)‖
          ≤ 1 / α * t ^ (1 / α - 2) * (M * (t * ‖z‖)) :=
            mul_le_mul_of_nonneg_left hop hcoeff_nn
        _ = M * ‖z‖ / α * (t * t ^ (1 / α - 2)) := by ring
        _ = M * ‖z‖ / α * t ^ (1 / α - 1) := by rw [hrpow_rel]
    have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hv_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [B])
      (fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      hbd_deriv (show (1 : ℝ) ∈ Set.Icc ε 1 from ⟨hε.2.le, le_rfl⟩)
    have hv1 : ‖v 1‖ = ‖deriv φ z - 1‖ := by simp [v]
    have hB1 : B 1 = M * ‖z‖ - M * ‖z‖ * ε ^ (1 / α) + ‖v ε‖ := by simp [B]
    have hvε : ‖v ε‖ = ε ^ (1 / α - 1) * ‖deriv φ ((ε : ℂ) * z) - 1‖ := by
      simp [v, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
    linarith
  have hev : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
      ‖deriv φ z - 1‖ ≤ M * ‖z‖ - M * ‖z‖ * ε ^ (1 / α) + ‖deriv φ ((ε : ℂ) * z) - 1‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hmul_le : ε ^ (1 / α - 1) * ‖deriv φ ((ε : ℂ) * z) - 1‖ ≤
        ‖deriv φ ((ε : ℂ) * z) - 1‖ := by
      simpa using mul_le_mul_of_nonneg_right
        (Real.rpow_le_one hε.1.le hε.2.le hexp_nonneg) (norm_nonneg _)
    linarith [hfence ε hε]
  have hpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (1 / α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := Real.continuousAt_rpow_const (0 : ℝ) (1 / α) (Or.inr (by positivity))
    rw [ContinuousAt, Real.zero_rpow (one_div_pos.mpr hα_pos).ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hd_lim : Tendsto (fun ε : ℝ ↦ ‖deriv φ ((ε : ℂ) * z) - 1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont_d := hd1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hlin_c : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * z) 0 :=
      (Complex.continuous_ofReal.continuousAt).mul continuousAt_const
    have hcomp_c : Tendsto (fun ε : ℝ ↦ deriv φ ((ε : ℂ) * z)) (𝓝 (0 : ℝ)) (𝓝 (deriv φ 0)) :=
      hcont_d.tendsto.comp (by simpa using hlin_c.tendsto)
    have hsub_c : Tendsto (fun ε : ℝ ↦ ‖deriv φ ((ε : ℂ) * z) - 1‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [hφA.deriv_zero] using (hcomp_c.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    exact hsub_c.mono_left nhdsWithin_le_nhds
  have htot : Tendsto
      (fun ε : ℝ ↦ M * ‖z‖ - M * ‖z‖ * ε ^ (1 / α) + ‖deriv φ ((ε : ℂ) * z) - 1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (M * ‖z‖)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_lim)).add hd_lim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htot hev

/-- Derivative growth estimate for $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: for
`f ∈ IsClassDH0 α M` and `z ∈ Metric.ball 0 1`, `‖h'(z) - 1‖ + ‖g'(z)‖ ≤ M * ‖z‖`. -/
theorem IsClassDH0.norm_deriv_analyticPart_add_coAnalyticPart_le {α M : ℝ} {f : ℂ → ℂ}
    (hf : IsClassDH0 α M f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (harmonicAnalyticPart f) z - 1‖ + ‖deriv (harmonicCoAnalyticPart f) z‖ ≤
      M * ‖z‖ := by
  let h := harmonicAnalyticPart f
  let g := harmonicCoAnalyticPart f
  have hfH := (isNormalizedHarmonicZero_iff.mp hf.2.2.1).1
  obtain ⟨ε, hε, halign⟩ := exists_unit_norm_add_mul_eq (deriv h z - 1) (deriv g z)
  have hbd := ((isClassDH0_iff_forall_unit_isClassD hfH).mp hf ε hε).norm_deriv_sub_one_le hz
  have hh_at := hfH.isNormalizedAnalytic_analyticPart.differentiableOn.differentiableAt
    (isOpen_ball.mem_nhds hz)
  have hg_at := hfH.differentiableOn_coAnalyticPart.differentiableAt (isOpen_ball.mem_nhds hz)
  have hderiv : deriv (fun w ↦ h w + ε * g w) z = deriv h z + ε * deriv g z :=
    (hh_at.hasDerivAt.add (hg_at.hasDerivAt.const_mul ε)).deriv
  rw [hderiv, show deriv h z + ε * deriv g z - 1 = (deriv h z - 1) + ε * deriv g z by ring,
    halign] at hbd
  exact hbd

/-- Distortion estimate from the identity: for `f ∈ IsClassDH0 α M` and `z ∈ Metric.ball 0 1`,
`‖f z - z‖ ≤ M * ‖z‖ ^ 2 / 2`. -/
theorem IsClassDH0.norm_sub_id_le {α M : ℝ} {f : ℂ → ℂ} (hf : IsClassDH0 α M f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z - z‖ ≤ M * ‖z‖ ^ 2 / 2 := by
  have hfH := (isNormalizedHarmonicZero_iff.mp hf.2.2.1).1
  have hharm := (isNormalizedHarmonic_iff.mp hfH).1
  obtain ⟨hh_an, hg_an, _, heq⟩ := harmonicParts_spec hharm
  let δ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * z) - (t : ℂ) * z
  let δ' : ℝ → ℂ := fun t ↦ (deriv (harmonicAnalyticPart f) ((t : ℂ) * z) - 1) * z +
    conj (deriv (harmonicCoAnalyticPart f) ((t : ℂ) * z) * z)
  let B : ℝ → ℝ := fun t ↦ M * ‖z‖ ^ 2 * t ^ 2 / 2
  let B' : ℝ → ℝ := fun t ↦ M * ‖z‖ ^ 2 * t
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hδ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt δ (δ' t) t := fun t ht ↦ by
    let δ₁ : ℝ → ℂ := fun s ↦
      (harmonicAnalyticPart f ((s : ℂ) * z) - (s : ℂ) * z) +
        Complex.conjCLE (harmonicCoAnalyticPart f ((s : ℂ) * z))
    have hU : IsOpen {s : ℝ | (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1} :=
      isOpen_ball.preimage (Complex.continuous_ofReal.mul continuous_const)
    have hev : δ =ᶠ[𝓝 t] δ₁ := by
      filter_upwards [hU.mem_nhds (hmem t ht)] with s hs
      dsimp only [δ, δ₁]; rw [heq ((s : ℂ) * z) hs, Complex.conjCLE_apply]; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    have hh_comp : HasDerivAt (fun s : ℝ ↦ harmonicAnalyticPart f ((s : ℂ) * z))
        (deriv (harmonicAnalyticPart f) ((t : ℂ) * z) * z) t := by
      change HasDerivAt (harmonicAnalyticPart f ∘ fun s : ℝ ↦ (s : ℂ) * z) _ t
      exact (hh_an ((t : ℂ) * z) (hmem t ht)).differentiableAt.hasDerivAt.comp t hlin
    have hg_comp : HasDerivAt (fun s : ℝ ↦ harmonicCoAnalyticPart f ((s : ℂ) * z))
        (deriv (harmonicCoAnalyticPart f) ((t : ℂ) * z) * z) t := by
      change HasDerivAt (harmonicCoAnalyticPart f ∘ fun s : ℝ ↦ (s : ℂ) * z) _ t
      exact (hg_an ((t : ℂ) * z) (hmem t ht)).differentiableAt.hasDerivAt.comp t hlin
    have hconj := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hg_comp).congr_deriv
      (Complex.conjCLE_apply _)
    exact (((hh_comp.sub hlin).add hconj).congr_deriv
      (by dsimp only [δ']; ring)).congr_of_eventuallyEq hev
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul (M * ‖z‖ ^ 2)).div_const 2).congr_deriv
      (by dsimp only [B']; ring)
  have hbd_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖δ' t‖ ≤ B' t := fun t ht ↦ by
    have hd_bd := hf.norm_deriv_analyticPart_add_coAnalyticPart_le
      (hmem t (Set.Ico_subset_Icc_self ht))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hd_bd
    dsimp only [δ', B']
    calc ‖(deriv (harmonicAnalyticPart f) ((t : ℂ) * z) - 1) * z +
            conj (deriv (harmonicCoAnalyticPart f) ((t : ℂ) * z) * z)‖
        ≤ ‖(deriv (harmonicAnalyticPart f) ((t : ℂ) * z) - 1) * z‖ +
            ‖conj (deriv (harmonicCoAnalyticPart f) ((t : ℂ) * z) * z)‖ := norm_add_le _ _
      _ = (‖deriv (harmonicAnalyticPart f) ((t : ℂ) * z) - 1‖ +
            ‖deriv (harmonicCoAnalyticPart f) ((t : ℂ) * z)‖) * ‖z‖ := by
          rw [norm_conj, norm_mul, norm_mul]; ring
      _ ≤ (M * (t * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hd_bd (norm_nonneg z)
      _ = M * ‖z‖ ^ 2 * t := by ring
  have h0 : ‖δ 0‖ ≤ B 0 := by simp [δ, B, (isNormalizedHarmonic_iff.mp hfH).2.1]
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hδ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hδ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB_deriv hbd_deriv (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simpa [δ, B] using hmv

/-- Growth estimate on $\mathcal{D}_{\mathcal{H}}^0(\alpha, M)$: every `f ∈ IsClassDH0 α M`
satisfies `|z| - M |z|^2 / 2 ≤ |f(z)| ≤ |z| + M |z|^2 / 2` for all `z ∈ Metric.ball 0 1`. -/
theorem IsClassDH0.norm_le_and_ge {α M : ℝ} {f : ℂ → ℂ} (hf : IsClassDH0 α M f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ - M * ‖z‖ ^ 2 / 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ + M * ‖z‖ ^ 2 / 2 := by
  have hbd := hf.norm_sub_id_le hz
  constructor
  · have htri : ‖z‖ ≤ ‖f z‖ + ‖f z - z‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (f z) (f z - z)
    linarith
  · have htri : ‖f z‖ ≤ ‖z‖ + ‖f z - z‖ := by
      simpa [add_sub_cancel] using norm_add_le z (f z - z)
    linarith

/-- Sharpness of the upper growth bound (including rotations): for `M > 0`, `α ∈ (0, 1]`,
`0 ≤ r < 1`, and `θ : ℝ`, `f(z) = z + (M / 2) e^{-iθ} z^2` lies in `IsClassDH0 α M` and attains
`‖f (r e^{iθ})‖ = ‖r e^{iθ}‖ + M ‖r e^{iθ}‖^2 / 2`. -/
theorem norm_quad_analytic_rotate_eq_upper {α M r : ℝ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    let u : ℂ := Complex.exp (I * (θ : ℂ))
    let f : ℂ → ℂ := fun z ↦ z + ((M / 2 : ℝ) : ℂ) * u⁻¹ * z ^ 2
    let z : ℂ := (r : ℂ) * u
    IsClassDH0 α M f ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖f z‖ = ‖z‖ + M * ‖z‖ ^ 2 / 2 := by
  intro u f z
  have hu_norm : ‖u‖ = 1 := by simp [u, mul_comm I]
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiable_id.add
      (differentiable_const _ |>.mul (differentiable_pow 2))).differentiableOn
  have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [f], by
    simpa [f] using (hasDerivAt_z_add_const_pow (((M / 2 : ℝ) : ℂ) * u⁻¹) 1 0).deriv⟩
  have hmem : IsClassDH0 α M f := by
    refine isClassDH0_iff_exists.mpr
      ⟨hM, hα, f, 0, hfA, differentiableOn_const 0, rfl, by simp, fun w _ ↦ by simp [f],
        fun w hw ↦ ?_⟩
    have hop_g : alphaDiffOp α (0 : ℂ → ℂ) w = 0 := by
      simp [alphaDiffOp_apply, show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]
    rw [hop_g, norm_zero, sub_zero]
    have hop_h : alphaDiffOp α f w - ((1 - α : ℝ) : ℂ) = (M : ℂ) * u⁻¹ * w := by
      dsimp only [f]; rw [alphaDiffOp_z_add_const_pow α (((M / 2 : ℝ) : ℂ) * u⁻¹) 0 w]
      push_cast; ring
    rw [hop_h, norm_mul, norm_mul, norm_inv, hu_norm, inv_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hM.le]
    nlinarith [mem_ball_zero_iff.mp hw]
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hznorm : ‖z‖ = r := by
    rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hfz : f z = ((r + M * r ^ 2 / 2 : ℝ) : ℂ) * u := by
    dsimp only [f, z]; push_cast; field_simp [hu_ne]
  have hfnorm : ‖f z‖ = r + M * r ^ 2 / 2 := by
    rw [hfz, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact ⟨hmem, hzball, by rw [hznorm, hfnorm]⟩

/-- Sharpness of the upper growth bound at `z = r` (`0 ≤ r < 1`) for the extremal function
`f(z) = z + (M / 2) z^2`. -/
theorem norm_quad_analytic_eq_upper {α M r : ℝ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let f : ℂ → ℂ := fun z ↦ z + ((M / 2 : ℝ) : ℂ) * z ^ 2
    IsClassDH0 α M f ∧ (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖f (r : ℂ)‖ = ‖(r : ℂ)‖ + M * ‖(r : ℂ)‖ ^ 2 / 2 := by
  simpa using norm_quad_analytic_rotate_eq_upper hM hα hr0 hr1 0

/-- Sharpness of the lower growth bound under the repaired condition `M * r ≤ 2`: for `M > 0`,
`α ∈ (0, 1]`, `0 ≤ r < 1` with `M * r ≤ 2`, `f(z) = z + (M / 2) z^2` satisfies
`‖f (-r)‖ = ‖-r‖ - M ‖-r‖^2 / 2`. -/
theorem norm_quad_analytic_eq_lower {α M r : ℝ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hMr : M * r ≤ 2) :
    let f : ℂ → ℂ := fun z ↦ z + ((M / 2 : ℝ) : ℂ) * z ^ 2
    IsClassDH0 α M f ∧ (-(r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖f (-(r : ℂ))‖ = ‖(-(r : ℂ))‖ - M * ‖(-(r : ℂ))‖ ^ 2 / 2 := by
  intro f
  refine ⟨isClassDH0_quad_analytic hM hα, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  · have hznorm : ‖(-(r : ℂ))‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hfz : f (-(r : ℂ)) = ((-(r - M * r ^ 2 / 2) : ℝ) : ℂ) := by
      dsimp only [f]; push_cast; ring
    have hnonneg : 0 ≤ r - M * r ^ 2 / 2 := by nlinarith
    rw [hfz, hznorm, Complex.norm_real, norm_neg, Real.norm_of_nonneg hnonneg]

/-- Non-attainability of equality in the lower growth bound whenever `2 < M * ‖z‖`: for every
function `f : ℂ → ℂ`, `‖z‖ - M * ‖z‖ ^ 2 / 2 < ‖f z‖`. -/
theorem lt_norm_of_two_lt_mul_norm {M : ℝ} (f : ℂ → ℂ) {z : ℂ} (hMz : 2 < M * ‖z‖) :
    ‖z‖ - M * ‖z‖ ^ 2 / 2 < ‖f z‖ := by
  have hz_pos : 0 < ‖z‖ := by
    by_contra h
    have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg z)
    rw [hz0, mul_zero] at hMz; linarith
  exact (show ‖z‖ - M * ‖z‖ ^ 2 / 2 < 0 by nlinarith).trans_le (norm_nonneg (f z))

/-- Explicit counterexample to unrestricted lower-bound growth sharpness: for `M = 4`,
`f(z) = z + 2 z^2 ∈ IsClassDH0 α 4`, and `z = -3/4 ∈ Metric.ball 0 1`, we have
`‖z‖ - 4 * ‖z‖^2 / 2 = -3/8 < 3/8 = ‖f z‖`. -/
theorem counterexample_growth_lower_bound {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let f : ℂ → ℂ := fun z ↦ z + ((4 / 2 : ℝ) : ℂ) * z ^ 2
    let z : ℂ := -(3 / 4 : ℂ)
    IsClassDH0 α 4 f ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ - 4 * ‖z‖ ^ 2 / 2 = -(3 / 8 : ℝ) ∧ ‖f z‖ = (3 / 8 : ℝ) ∧
      ‖z‖ - 4 * ‖z‖ ^ 2 / 2 < ‖f z‖ := by
  intro f z
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z]
  have hznorm : ‖z‖ = 3 / 4 := by norm_num [z]
  have hfz : f z = (3 / 8 : ℂ) := by dsimp only [f, z]; norm_num
  have hfnorm : ‖f z‖ = 3 / 8 := by rw [hfz]; norm_num
  exact ⟨isClassDH0_quad_analytic (by norm_num) hα, hz, by rw [hznorm]; norm_num, hfnorm,
    by rw [hznorm, hfnorm]; norm_num⟩

/-- Growth estimate specialized to $\mathcal{B}_{\mathcal{H}}^0(M)$ (`α = 1`). -/
theorem IsClassBH0.norm_le_and_ge {M : ℝ} {f : ℂ → ℂ} (hf : IsClassBH0 M f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ - M * ‖z‖ ^ 2 / 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ + M * ‖z‖ ^ 2 / 2 :=
  (isClassDH0_one_iff_isClassBH0.mpr hf).norm_le_and_ge hz

end GrowthEstimates

/-! ### Theorem 2.4: Jacobian bound -/

section JacobianBound

/-- If `f ∈ IsClassDH0 α M`, its canonical analytic part belongs to `IsClassD α M`. -/
theorem IsClassDH0.isClassD_analyticPart {α M : ℝ} {f : ℂ → ℂ} (hf : IsClassDH0 α M f) :
    IsClassD α M (harmonicAnalyticPart f) := by
  obtain ⟨hM, hα, hf0, hbd⟩ := hf
  refine ⟨hM, hα, (isNormalizedHarmonicZero_iff.mp hf0).1.isNormalizedAnalytic_analyticPart,
    fun z hz ↦ ?_⟩
  linarith [hbd z hz, norm_nonneg (alphaDiffOp α (harmonicCoAnalyticPart f) z)]

/-- Upper bound on the complex Jacobian: every `f ∈ IsClassDH0 α M` satisfies
`complexJacobian f z ≤ (1 + M * ‖z‖) ^ 2` for all `z ∈ Metric.ball 0 1`. -/
theorem IsClassDH0.complexJacobian_le {α M : ℝ} {f : ℂ → ℂ} (hf : IsClassDH0 α M f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexJacobian f z ≤ (1 + M * ‖z‖) ^ 2 := by
  have hharm := (isNormalizedHarmonic_iff.mp (isNormalizedHarmonicZero_iff.mp hf.2.2.1).1).1
  rw [complexJacobian_eq_harmonicParts hharm hz]
  have hbd := hf.isClassD_analyticPart.norm_deriv_sub_one_le hz
  have hd_le : ‖deriv (harmonicAnalyticPart f) z‖ ≤ 1 + M * ‖z‖ := by
    have htri : ‖deriv (harmonicAnalyticPart f) z‖ ≤
        1 + ‖deriv (harmonicAnalyticPart f) z - 1‖ := by
      simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (deriv (harmonicAnalyticPart f) z - 1)
    linarith
  have hsq : ‖deriv (harmonicAnalyticPart f) z‖ ^ 2 ≤ (1 + M * ‖z‖) ^ 2 :=
    sq_le_sq'
      (by linarith [norm_nonneg (deriv (harmonicAnalyticPart f) z), hf.1, norm_nonneg z]) hd_le
  linarith [sq_nonneg ‖deriv (harmonicCoAnalyticPart f) z‖]

/-- Sharpness of the complex Jacobian upper bound: for `M > 0`, `α ∈ (0, 1]`, and `0 ≤ r < 1`,
`f(z) = z + (M / 2) z^2` satisfies `complexJacobian f r = (1 + M * ‖r‖) ^ 2`. -/
theorem complexJacobian_quad_analytic_eq {α M r : ℝ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let f : ℂ → ℂ := fun z ↦ z + ((M / 2 : ℝ) : ℂ) * z ^ 2
    IsClassDH0 α M f ∧ (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      complexJacobian f (r : ℂ) = (1 + M * ‖(r : ℂ)‖) ^ 2 := by
  intro f
  have hmem := isClassDH0_quad_analytic hM hα
  have hharm := (isNormalizedHarmonic_iff.mp (isNormalizedHarmonicZero_iff.mp hmem.2.2.1).1).1
  have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiable_id.add
      (differentiable_const _ |>.mul (differentiable_pow 2))).differentiableOn
  obtain ⟨heq_h, heq_g⟩ := eqOn_harmonicParts (f := f) hf_diff (differentiableOn_const 0) rfl
    (fun z _ ↦ by simp [f])
  have hdh : deriv (harmonicAnalyticPart f) (r : ℂ) = 1 + (M : ℂ) * (r : ℂ) := by
    rw [(heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hrball)).deriv_eq]
    rw [(hasDerivAt_z_add_const_pow ((M / 2 : ℝ) : ℂ) 1 (r : ℂ)).deriv]; push_cast; ring
  have hdg : deriv (harmonicCoAnalyticPart f) (r : ℂ) = 0 := by
    rw [(heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hrball)).deriv_eq]; simp
  refine ⟨hmem, hrball, ?_⟩
  rw [complexJacobian_eq_harmonicParts hharm hrball, hdh, hdg, norm_zero, zero_pow two_ne_zero,
    sub_zero]
  have hr_eq : 1 + (M : ℂ) * (r : ℂ) = ((1 + M * r : ℝ) : ℂ) := by push_cast; ring
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), hrnorm]

end JacobianBound

/-! ### Theorem 2.5: Sufficient coefficient condition -/

section SufficientCondition

/-- Sufficient coefficient condition for `IsClassDH0 α M` (shifted series form): if `M > 0`,
`α ∈ (0, 1]`, `f ∈ \mathcal{H}^0`, and `∑_{n=2}^∞ (n + (n^2 - 2n)α)(|a_n| + |b_n|) ≤ M`,
then `f ∈ IsClassDH0 α M`. -/
theorem isClassDH0_of_hasSum_coeff_le {α M S : ℝ} {f : ℂ → ℂ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hf : IsNormalizedHarmonicZero f) (hS : S ≤ M)
    (hsum : HasSum
      (fun n : ℕ ↦ ((n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) (n + 2)‖ +
          ‖taylorCoeffZero (harmonicCoAnalyticPart f) (n + 2)‖)) S) :
    IsClassDH0 α M f := by
  let h := harmonicAnalyticPart f
  let g := harmonicCoAnalyticPart f
  have hfH := (isNormalizedHarmonicZero_iff.mp hf).1
  have hh := hfH.isNormalizedAnalytic_analyticPart
  have hg := hfH.differentiableOn_coAnalyticPart
  let w : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by
    have hp := alphaDiffOp_weight_pos hα.1 (by omega : 2 ≤ n + 2)
    simpa [w, Nat.cast_add] using hp.le
  let A : ℕ → ℝ := fun n ↦ w n * ‖taylorCoeffZero h (n + 2)‖
  let B : ℕ → ℝ := fun n ↦ w n * ‖taylorCoeffZero g (n + 2)‖
  have hsum_AB : HasSum (fun n ↦ A n + B n) S :=
    hsum.congr_fun fun n ↦ by dsimp only [A, B, w]; ring
  have hA_summ := Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _))
    (fun n ↦ le_add_of_nonneg_right (mul_nonneg (hw_nn n) (norm_nonneg _))) hsum_AB.summable
  have hB_summ := Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _))
    (fun n ↦ le_add_of_nonneg_left (mul_nonneg (hw_nn n) (norm_nonneg _))) hsum_AB.summable
  refine ⟨hM, hα, hf, fun z hz ↦ ?_⟩
  have hzn_le : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ 1 := fun n ↦
    pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  let term : (ℂ → ℂ) → ℕ → ℂ := fun φ n ↦
    (((n + 1 : ℝ) + ((n + 1 : ℝ) ^ 2 - 2 * (n + 1 : ℝ)) * α : ℝ) : ℂ) *
      taylorCoeffZero φ (n + 1) * z ^ n
  have hsum_h : HasSum (fun n ↦ term h (n + 1)) (alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)) := by
    have h0 := (hasSum_nat_add_iff' (f := term h) 1).mpr
      (hasSum_alphaDiffOp α hh.differentiableOn hz)
    have ht0 : ∑ i ∈ Finset.range 1, term h i = ((1 - α : ℝ) : ℂ) := by
      simp only [Finset.sum_range_one, term, zero_add, taylorCoeffZero_one, pow_zero, mul_one]
      dsimp only [h]; rw [hh.deriv_zero]; push_cast; ring
    rwa [ht0] at h0
  have hsum_g : HasSum (fun n ↦ term g (n + 1)) (alphaDiffOp α g z) := by
    have h0 := (hasSum_nat_add_iff' (f := term g) 1).mpr (hasSum_alphaDiffOp α hg hz)
    have ht0 : ∑ i ∈ Finset.range 1, term g i = 0 := by
      simp only [Finset.sum_range_one, term, zero_add, taylorCoeffZero_one]
      dsimp only [g]; rw [hf.deriv_coAnalyticPart_zero]; simp
    rwa [ht0, sub_zero] at h0
  have hterm_bd : ∀ φ n, ‖term φ (n + 1)‖ ≤ w n * ‖taylorCoeffZero φ (n + 2)‖ := fun φ n ↦ by
    dsimp only [term, w]
    have hcast : ((n + 1 : ℝ) + 1) + (((n + 1 : ℝ) + 1) ^ 2 - 2 * ((n + 1 : ℝ) + 1)) * α =
        (n + 2 : ℝ) + ((n + 2 : ℝ) ^ 2 - 2 * (n + 2 : ℝ)) * α := by ring
    rw [norm_mul, norm_mul, Complex.norm_real, norm_pow]; push_cast
    rw [hcast, Real.norm_of_nonneg (hw_nn n)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hzn_le n)
      (mul_nonneg (hw_nn n) (norm_nonneg (taylorCoeffZero φ (n + 2))))
  have hnh := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_bd h) hA_summ
  have hng := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_bd g) hB_summ
  have hbd_h : ‖alphaDiffOp α h z - ((1 - α : ℝ) : ℂ)‖ ≤ ∑' n, A n := by
    rw [← hsum_h.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnh).trans (hnh.tsum_le_tsum (hterm_bd h) hA_summ)
  have hbd_g : ‖alphaDiffOp α g z‖ ≤ ∑' n, B n := by
    rw [← hsum_g.tsum_eq]
    exact (norm_tsum_le_tsum_norm hng).trans (hng.tsum_le_tsum (hterm_bd g) hB_summ)
  have htsum_eq : (∑' n, A n) + (∑' n, B n) = S := by
    rw [← hA_summ.tsum_add hB_summ, hsum_AB.tsum_eq]
  linarith

/-- Sufficient coefficient condition for `IsClassDH0 α M` (`tsum` form): if `M > 0`,
`α ∈ (0, 1]`, `f ∈ \mathcal{H}^0`, and
`∑' n : ℕ, if 2 ≤ n then (n + (n^2 - 2n)α)(|a_n| + |b_n|) else 0` is summable with sum
`≤ M`, then `f ∈ IsClassDH0 α M`. -/
theorem isClassDH0_of_tsum_coeff_le {α M : ℝ} {f : ℂ → ℂ} (hM : 0 < M)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hf : IsNormalizedHarmonicZero f)
    (hsumm : Summable (fun n : ℕ ↦
      if 2 ≤ n then ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
          ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖) else 0))
    (hle : (∑' n : ℕ,
      if 2 ≤ n then ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) *
        (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
          ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖) else 0) ≤ M) :
    IsClassDH0 α M f := by
  let u : ℕ → ℝ := fun n ↦
    if 2 ≤ n then ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (n : ℝ)) * α) *
      (‖taylorCoeffZero (harmonicAnalyticPart f) n‖ +
        ‖taylorCoeffZero (harmonicCoAnalyticPart f) n‖) else 0
  have hsum : HasSum (fun n : ℕ ↦ u (n + 2)) (∑' n : ℕ, u n) := by
    have h0 := (hasSum_nat_add_iff' (f := u) 2).mpr hsumm.hasSum
    have hrange : ∑ i ∈ Finset.range 2, u i = 0 := by simp [Finset.sum_range_succ, u]
    rwa [hrange, sub_zero] at h0
  exact isClassDH0_of_hasSum_coeff_le hM hα hf hle (hsum.congr_fun fun n ↦ by simp [u])

end SufficientCondition

end Papers.arxiv_2505_19160
