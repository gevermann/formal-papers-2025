module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08661.Operators
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.BilinearForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2505_08661.SpaceNorms
import Papers.arxiv_2505_08661.Theorem31Necessary
import Papers.arxiv_2505_08661.Theorem31Sufficient

/-!
# Automorphism Boundedness and Joint Non-Vacuity for Theorem 3.1 (`arXiv:2505.08661`)

This module proves Theorem 3.1(1) of Hongxin Chen and Xuejun Zhang, *Composition Operators on
$H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`): every biholomorphic automorphism `φ` of
`B_n` induces a bounded composition operator `C_φ` on `H^{p,q,s}(B_n)` for all `p > 0`,
`0 < s < n`, and `q ∈ ℝ` (via Cartan's classification `φ = U ∘ φ_b`, Poisson–Szegő dilation,
and the two-point spherical Forelli–Rudin estimate in the supercritical `δ = 2n` regime),
together with joint non-vacuity and sharpness checks on `B_2` exercising all six parts of
Theorem 3.1.

## Main declarations

* `theorem_3_1_part1`: boundedness of `C_φ` on `H^{p,q,s}(B_n)` for biholomorphic automorphisms.
* `theorem_3_1_nonvacuity_joint`: joint satisfiability and boundary sharpness checks on `B_2`
  for Theorem 3.1(1)–(6) in both `p > 1` and `0 < p ≤ 1` regimes.

## Source correspondence

Corresponds to `Composition_Operators.tex`, Section 3:
* Theorem 3.1(1) (lines 249, 252, 281).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

private abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-! ### 1. Elementary norm, continuity, and Poisson–Szegő dilation helpers -/

section Helpers

private lemma neZero_of_lt_aut {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsn : s < (n : ℝ)) : NeZero n :=
  ⟨fun h ↦ by have := hs0.trans hsn; simp [h] at this⟩

private lemma one_sub_norm_sq_pos_aut {n : ℕ} {z : Cn n} (hz : z ∈ ball (0 : Cn n) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

private lemma one_sub_sq_pos_aut {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

private lemma norm_smul_sphere_aut {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (ξ : Metric.sphere (0 : Cn n) 1) : ‖r • (ξ : Cn n)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr0]

private lemma smul_sphere_mem_ball_aut {n : ℕ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (ξ : Metric.sphere (0 : Cn n) 1) : r • (ξ : Cn n) ∈ ball 0 1 := by
  simpa [mem_ball_zero_iff, norm_smul_sphere_aut hr.1 ξ] using hr.2

private lemma smul_sphere_cont_aut {n : ℕ} (r : ℝ) :
    Continuous (fun ξ : Metric.sphere (0 : Cn n) 1 ↦ r • (ξ : Cn n)) :=
  (continuous_const (y := r)).smul continuous_subtype_val

private lemma sphere_int_cont_aut {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : Cn n) 1 → ℝ} (hf : Continuous f) :
    Integrable f (Complex.unitSphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma inner_real_smul_left_aut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (x y : E) : ⟪r • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

section InnerHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma norm_one_sub_inner_symm_aut (x y : E) : ‖1 - ⟪x, y⟫_ℂ‖ = ‖1 - ⟪y, x⟫_ℂ‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]

private lemma one_sub_norm_le_norm_one_sub_inner_aut {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at h1
  have := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x]

private lemma one_sub_norm_sq_le_two_inner_aut {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ^ 2 ≤ 2 * ‖1 - ⟪x, y⟫_ℂ‖ := by
  have := one_sub_norm_le_norm_one_sub_inner_aut (x := x) hy
  nlinarith [sq_nonneg (1 - ‖x‖)]

private lemma norm_one_sub_inner_pos_aut {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner_aut hy)

private lemma poissonSzego_dilate_kernel_le {w η : E} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw_lt : ‖w‖ < ρ) (hη : ‖η‖ ≤ 1)
    (h2ρ : 2 * (1 - ρ ^ 2) ≤ 1 - ‖w‖ ^ 2) :
    (1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) / ‖1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ‖ ^ 2 ≤
      18 * ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, η⟫_ℂ‖ ^ 2) := by
  have hw1 : ‖w‖ < 1 := hw_lt.trans hρ1
  have h1w_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hρw_lt1 : ‖(ρ⁻¹ : ℂ) • w‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr hρ0)).trans_eq (inv_mul_cancel₀ hρ0.ne')
  have h_diff : 1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2 = (ρ ^ 2 - ‖w‖ ^ 2) / ρ ^ 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow]
    field_simp [hρ0.ne']
  have h_lb : 1 - ρ ≤ 2 * ‖1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ‖ := by
    have h1 : 1 - ρ ≤ 1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2 := by
      rw [h_diff, le_div_iff₀ (sq_pos_of_pos hρ0)]
      nlinarith [show ρ ^ 2 ≤ 1 by nlinarith]
    linarith [one_sub_norm_sq_le_two_inner_aut (x := (ρ⁻¹ : ℂ) • w) hη]
  have h_tri : ‖1 - ⟪w, η⟫_ℂ‖ ≤ 3 * ‖1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ‖ := by
    have h1 := norm_add_le ((ρ : ℂ) * (1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ)) ((1 - ρ : ℝ) : ℂ)
    have hid : (ρ : ℂ) * (1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ) + ((1 - ρ : ℝ) : ℂ) = 1 - ⟪w, η⟫_ℂ := by
      rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hρ0.ne']
      ring
    rw [hid, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      Real.norm_of_nonneg (sub_nonneg.mpr hρ1.le)] at h1
    have := mul_le_of_le_one_left (norm_nonneg (1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ)) hρ1.le
    linarith
  have h_two_rho : 0 ≤ 2 * ρ ^ 2 - 1 := by linarith [h2ρ, sq_nonneg ‖w‖]
  have h_mul : 0 ≤ 2 * (1 - ‖w‖ ^ 2) * ρ ^ 2 - (1 - ‖w‖ ^ 2) :=
    (mul_nonneg h1w_nn h_two_rho).trans_eq (by ring)
  have h_num : (ρ ^ 2 - ‖w‖ ^ 2) / ρ ^ 2 ≤ 2 * (1 - ‖w‖ ^ 2) :=
    (div_le_iff₀ (sq_pos_of_pos hρ0)).mpr (by linarith [pow_le_one₀ (n := 2) hρ0.le hρ1.le, h_mul])
  have h_den : ‖1 - ⟪w, η⟫_ℂ‖ ^ 2 / 9 ≤ ‖1 - ⟪(ρ⁻¹ : ℂ) • w, η⟫_ℂ‖ ^ 2 :=
    (div_le_iff₀ (by norm_num)).mpr
      ((pow_le_pow_left₀ (norm_nonneg _) h_tri 2).trans_eq (by ring))
  have _ := norm_one_sub_inner_pos_aut hw1 hη
  rw [h_diff]
  exact (div_le_div₀ (by positivity) h_num (by positivity) h_den).trans_eq (by ring)

end InnerHelpers

private lemma continuous_one_sub_inner_rpow_aut {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : X → E}
    (hf : Continuous f) (hg : Continuous g) (hpos : ∀ x, 0 < ‖1 - ⟪f x, g x⟫_ℂ‖) (c : ℝ) :
    Continuous (fun x ↦ ‖1 - ⟪f x, g x⟫_ℂ‖ ^ c) :=
  (continuous_const.sub (hf.inner hg)).norm.rpow_const fun x ↦ Or.inl (hpos x).ne'

private lemma poissonSzego_dilate_eval_le {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {g : Cn n → ℂ} (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    {w : Cn n} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw_lt : ‖w‖ < ρ)
    (h2ρ : 2 * (1 - ρ ^ 2) ≤ 1 - ‖w‖ ^ 2) :
    ‖g w‖ ^ p ≤ 18 ^ n *
      ∫ η, ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
        ‖g (ρ • (η : Cn n))‖ ^ p ∂(Complex.unitSphereMeasure n) := by
  have hw1 : ‖w‖ < 1 := hw_lt.trans hρ1
  have hρw_lt1 : ‖(ρ⁻¹ : ℂ) • w‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (mul_lt_mul_of_pos_left hw_lt (inv_pos.mpr hρ0)).trans_eq (inv_mul_cancel₀ hρ0.ne')
  have h0 := Complex.norm_eval_rpow_le_integral_poissonSzego hg_diff hp hρ0 hρ1 hw_lt
  have hc_lhs : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
      ((1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) / ‖1 - ⟪(ρ⁻¹ : ℂ) • w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
        ‖g (ρ • (η : Cn n))‖ ^ p) := by
    have hnum : Continuous (fun _ : Metric.sphere (0 : Cn n) 1 ↦
        1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) := continuous_const
    have hden : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ‖1 - ⟪(ρ⁻¹ : ℂ) • w, (η : Cn n)⟫_ℂ‖ ^ 2) :=
      (continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm.pow 2
    have hdiv : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ((1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) / ‖1 - ⟪(ρ⁻¹ : ℂ) • w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n) :=
      (hnum.div hden fun η ↦ (sq_pos_of_pos
        (norm_one_sub_inner_pos_aut hρw_lt1 (norm_eq_of_mem_sphere η).le)).ne').pow n
    have hg_cont : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ‖g (ρ • (η : Cn n))‖ ^ p) :=
      ((hg_diff.continuousOn.comp_continuous (smul_sphere_cont_aut ρ)
        (smul_sphere_mem_ball_aut ⟨hρ0.le, hρ1⟩)).norm.rpow_const fun _ ↦ Or.inr hp.le)
    exact hdiv.mul hg_cont
  have hc_rhs : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
      ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
        ‖g (ρ • (η : Cn n))‖ ^ p) := by
    have hden : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) :=
      (continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm.pow 2
    have hdiv : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n) :=
      (continuous_const.div hden fun η ↦ (sq_pos_of_pos
        (norm_one_sub_inner_pos_aut hw1 (norm_eq_of_mem_sphere η).le)).ne').pow n
    have hg_cont : Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦
        ‖g (ρ • (η : Cn n))‖ ^ p) :=
      ((hg_diff.continuousOn.comp_continuous (smul_sphere_cont_aut ρ)
        (smul_sphere_mem_ball_aut ⟨hρ0.le, hρ1⟩)).norm.rpow_const fun _ ↦ Or.inr hp.le)
    exact hdiv.mul hg_cont
  have hpt : ∀ η : Metric.sphere (0 : Cn n) 1,
      ((1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) / ‖1 - ⟪(ρ⁻¹ : ℂ) • w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
          ‖g (ρ • (η : Cn n))‖ ^ p ≤
        18 ^ n * (((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
          ‖g (ρ • (η : Cn n))‖ ^ p) := fun η ↦ by
    have hη_le : ‖(η : Cn n)‖ ≤ 1 := (norm_eq_of_mem_sphere η).le
    have hker := poissonSzego_dilate_kernel_le hρ0 hρ1 hw_lt hη_le h2ρ
    have hnn : 0 ≤ (1 - ‖(ρ⁻¹ : ℂ) • w‖ ^ 2) / ‖1 - ⟪(ρ⁻¹ : ℂ) • w, (η : Cn n)⟫_ℂ‖ ^ 2 :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hρw_lt1.le)) (sq_nonneg _)
    have hpow := (pow_le_pow_left₀ hnn hker n).trans_eq (mul_pow 18 _ n)
    calc _ ≤ (18 ^ n * ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n) *
          ‖g (ρ • (η : Cn n))‖ ^ p :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) p)
      _ = _ := mul_assoc _ _ _
  have hint := integral_mono (sphere_int_cont_aut hc_lhs) ((sphere_int_cont_aut hc_rhs).const_mul _)
    hpt
  rw [integral_const_mul] at hint
  exact h0.trans hint

end Helpers

/-! ### 2. Theorem 3.1(1): Automorphism boundedness on `H^{p,q,s}(B_n)` -/

section AutomorphismBoundedness

private lemma lpqsENorm_comp_linearIsometryEquiv {n : ℕ} (p q s : ℝ)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n) (g : Cn n → ℂ) : lpqsENorm p q s (g ∘ U) = lpqsENorm p q s g := by
  let sl (h : Cn n → ℂ) (r : ℝ) (a : Cn n) :=
    (ENNReal.ofReal ((1 - r ^ 2) ^ q) * ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : Cn n))‖ ^ p *
      (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s)
      ∂(Complex.unitSphereMeasure n)) ^ (1 / p)
  have hsl : ∀ r a, sl (g ∘ U) r a = sl g r (U a) := fun r a ↦ by
    have hUr (ξ : Cn n) : U (r • ξ) = r • U ξ := by
      rw [← Complex.coe_smul, U.map_smul, Complex.coe_smul]
    dsimp [sl]
    congr 2
    refine (lintegral_congr fun ξ : Metric.sphere (0 : Cn n) 1 ↦ ?_).trans
      (Complex.lintegral_unitSphereMeasure_linearIsometryEquiv U fun η ↦ ENNReal.ofReal
        (‖g (r • η)‖ ^ p * (1 - ‖Complex.ballAutomorphism (U a) (r • η)‖ ^ 2) ^ s))
    have hnorm : ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ =
        ‖Complex.ballAutomorphism (U a) (r • U (ξ : Cn n))‖ := by
      rw [← U.norm_map, Complex.ballAutomorphism_linearIsometryEquiv, hUr]
    simp [hUr, hnorm]
  simp_rw [lpqsENorm_def, lpqsSliceMean_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ le_antisymm
    (iSup₂_le fun a ha ↦ (hsl r a).trans_le (le_biSup (sl g r) (by simpa [U.norm_map] using ha)))
    (iSup₂_le fun b hb ↦
      ((by simpa [U.apply_symm_apply] using (hsl r (U.symm b)).symm :
        sl g r b = sl (g ∘ U) r (U.symm b)).trans_le
      (le_biSup (sl (g ∘ U) r) (by simpa [U.symm.norm_map] using hb))))

private lemma rpow_n_mul_sub_2n_div {x d : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ (n : ℝ) * (x ^ ((n : ℝ) - 2 * (n : ℝ)) / d) = 1 / d := by
  rw [← mul_div_assoc, ← Real.rpow_add hx, show (n : ℝ) + ((n : ℝ) - 2 * n) = 0 by ring,
    Real.rpow_zero]

private lemma twoPointForelliRudin_sphere_gt_2s {n : ℕ} [NeZero n] {s : ℝ}
    (hs0 : 0 < s) (hsn : s < (n : ℝ)) :
    ∃ C_fr > 0, ∀ (w u : Cn n), w ∈ ball 0 1 → u ∈ ball 0 1 → 1 - ‖w‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 →
      (1 - ‖w‖ ^ 2) ^ (n : ℝ) * ∫ ξ, ‖1 - ⟪(ξ : Cn n), w⟫_ℂ‖ ^ (-(2 * (n : ℝ))) *
          ‖1 - ⟪(ξ : Cn n), u⟫_ℂ‖ ^ (-(2 * s)) ∂(Complex.unitSphereMeasure n) ≤
        C_fr / ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * s) := by
  have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have h2n : (n : ℝ) < 2 * (n : ℝ) := by linarith
  by_cases h2s_lt : 2 * s < (n : ℝ)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_gt_lt
      (n := n) (δ := 2 * (n : ℝ)) (l := 2 * s) h2n (by linarith) h2s_lt
    refine ⟨C₂, hC₂, fun w u hw hu _ ↦ ?_⟩
    have h1w := one_sub_norm_sq_pos_aut hw
    exact (mul_le_mul_of_nonneg_left (hFR w hw u hu).2 (Real.rpow_nonneg h1w.le _)).trans_eq
      (by rw [mul_left_comm, rpow_n_mul_sub_2n_div h1w n]; ring)
  · by_cases h2s_eq : 2 * s = (n : ℝ)
    · rw [h2s_eq]
      obtain ⟨_, _, C₂, hC₂, hFR⟩ :=
        Complex.twoPointForelliRudin_sphere_gt_eq (n := n) (δ := 2 * (n : ℝ)) h2n
      set γ : ℝ := (n : ℝ) / 2
      have hγ : 0 < γ := by positivity
      set C_log : ℝ := γ⁻¹ * Real.exp 1 ^ γ
      refine ⟨C₂ * (1 + C_log), by positivity, fun w u hw u_mem _ ↦ ?_⟩
      have hw_lt := mem_ball_zero_iff.mp hw
      have hu_lt := mem_ball_zero_iff.mp u_mem
      have h1w := one_sub_norm_sq_pos_aut hw
      have hd := norm_one_sub_inner_pos_aut hw_lt hu_lt.le
      set t : ℝ := 1 - ‖Complex.ballAutomorphism u w‖ ^ 2
      have ht_eq : t = (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪w, u⟫_ℂ‖ ^ 2 := by
        dsimp [t]
        rw [Complex.one_sub_norm_sq_ballAutomorphism hu_lt hw_lt, norm_one_sub_inner_symm_aut]
      have ht_pos : 0 < t := by
        have := one_sub_norm_sq_pos_aut u_mem
        rw [ht_eq]
        positivity
      have h_log_le : Real.log (Real.exp 1 / t) ≤ C_log * t ^ (-γ) := by
        have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos
          (div_pos (Real.exp_pos 1) ht_pos) γ)).trans (sub_le_self _ zero_le_one)
        rw [Real.log_rpow (by positivity), Real.div_rpow (Real.exp_pos 1).le ht_pos.le,
          div_eq_mul_inv (Real.exp 1 ^ γ), ← Real.rpow_neg ht_pos.le] at h1
        simpa [C_log, div_eq_inv_mul, mul_assoc] using (le_div_iff₀' hγ).mpr h1
      have h_t_inv : t ^ (-γ) ≤ (1 - ‖w‖ ^ 2) ^ (-(n : ℝ)) * ‖1 - ⟪w, u⟫_ℂ‖ ^ (n : ℝ) := by
        have hsq : ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, u⟫_ℂ‖) ^ (2 : ℝ) ≤ t := by
          rw [Real.rpow_two, div_pow, ht_eq]
          gcongr
          nlinarith [norm_nonneg u]
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (neg_nonpos.mpr hγ.le)
        rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * -γ = -(n : ℝ) by dsimp [γ]; ring,
          Real.div_rpow h1w.le hd.le, Real.rpow_neg hd.le, div_inv_eq_mul] at h1
      have hterm2 : (1 - ‖w‖ ^ 2) ^ (n : ℝ) * (Real.log (Real.exp 1 / t) /
            ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * (n : ℝ))) ≤ C_log / ‖1 - ⟪w, u⟫_ℂ‖ ^ (n : ℝ) := by
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h_log_le.trans
          (mul_le_mul_of_nonneg_left h_t_inv (by positivity))) (by positivity))
          (by positivity)).trans_eq ?_
        rw [← mul_div_assoc, mul_left_comm _ C_log, ← mul_assoc ((1 - ‖w‖ ^ 2) ^ (n : ℝ)),
          ← Real.rpow_add h1w, add_neg_cancel, Real.rpow_zero, one_mul, mul_div_assoc,
          ← Real.rpow_sub hd, show (n : ℝ) - 2 * n = -n by ring, Real.rpow_neg hd.le,
          div_eq_mul_inv]
      have h1 := mul_le_mul_of_nonneg_left (hFR w hw u u_mem).2
        (Real.rpow_nonneg h1w.le (n : ℝ))
      rw [mul_left_comm, mul_add, rpow_n_mul_sub_2n_div h1w n, ← Real.rpow_natCast _ n] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm2) hC₂.le).trans_eq
        (by ring))
    · have h2s_gt : (n : ℝ) < 2 * s := lt_of_le_of_ne (not_lt.mp h2s_lt) (Ne.symm h2s_eq)
      obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_gt_gt
        (n := n) (δ := 2 * (n : ℝ)) (l := 2 * s) h2n h2s_gt
      refine ⟨C₂ * (1 + 2 ^ (2 * (n : ℝ) - 2 * s)), by positivity, fun w u hw hu hwu ↦ ?_⟩
      have hw_lt := mem_ball_zero_iff.mp hw
      have hu_lt := mem_ball_zero_iff.mp hu
      have h1w := one_sub_norm_sq_pos_aut hw
      have hd := norm_one_sub_inner_pos_aut hw_lt hu_lt.le
      have hterm2 : (1 - ‖w‖ ^ 2) ^ (n : ℝ) * ((1 - ‖u‖ ^ 2) ^ ((n : ℝ) - 2 * s) /
            ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * (n : ℝ))) ≤
          2 ^ (2 * (n : ℝ) - 2 * s) / ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * s) :=
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h1w
          hwu (by linarith)) (by positivity)) (by positivity)).trans_eq (by
            rw [← mul_div_assoc, ← Real.rpow_add h1w]; congr 2; ring)).trans
          ((div_le_div_of_nonneg_right ((Real.rpow_le_rpow h1w.le
            (one_sub_norm_sq_le_two_inner_aut hu_lt.le) (z := 2 * (n : ℝ) - 2 * s)
            (by linarith)).trans_eq (Real.mul_rpow zero_le_two hd.le)) (by positivity)).trans_eq
            (by rw [mul_div_assoc, ← Real.rpow_sub hd, show 2 * (n : ℝ) - 2 * s - 2 * n =
              -(2 * s) by ring, Real.rpow_neg hd.le, div_eq_mul_inv]))
      have h1 := mul_le_mul_of_nonneg_left (hFR w hw u hu).2
        (Real.rpow_nonneg h1w.le (n : ℝ))
      rw [mul_left_comm, mul_add, rpow_n_mul_sub_2n_div h1w n] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm2) hC₂.le).trans_eq
        (by ring))

private lemma ballAutomorphism_ker_ξ_le {n : ℕ} {b y : Cn n} (hb_lt : ‖b‖ < 1) (hy_norm : ‖y‖ = 1)
    {η : Metric.sphere (0 : Cn n) 1} (hφy : Complex.ballAutomorphism b y = (η : Cn n))
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (ξ : Metric.sphere (0 : Cn n) 1) :
    (1 - ‖Complex.ballAutomorphism b (r • (ξ : Cn n))‖ ^ 2) /
        ‖1 - ⟪Complex.ballAutomorphism b (r • (ξ : Cn n)), (η : Cn n)⟫_ℂ‖ ^ 2 ≤
      (4 / (1 - ‖b‖ ^ 2)) * ((1 - r ^ 2) / ‖1 - ⟪(ξ : Cn n), r • y⟫_ℂ‖ ^ 2) := by
  set z : Cn n := r • (ξ : Cn n)
  have h1b2 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hz_le : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_smul_sphere_aut hr.1 ξ]
    exact hr.2.le
  have h_by4 : ‖1 - ⟪b, y⟫_ℂ‖ ^ 2 ≤ 4 := by
    have := norm_sub_le (1 : ℂ) ⟪b, y⟫_ℂ
    have := norm_inner_le_norm (𝕜 := ℂ) b y
    rw [norm_one, hy_norm, mul_one] at *
    nlinarith [norm_nonneg b, norm_nonneg (1 - ⟪b, y⟫_ℂ)]
  have h_eq : (1 - ‖Complex.ballAutomorphism b z‖ ^ 2) /
        ‖1 - ⟪Complex.ballAutomorphism b z, (η : Cn n)⟫_ℂ‖ ^ 2 =
      ((1 - r ^ 2) * ‖1 - ⟪b, y⟫_ℂ‖ ^ 2) /
        ((1 - ‖b‖ ^ 2) * ‖1 - ⟪(ξ : Cn n), r • y⟫_ℂ‖ ^ 2) := by
    have hzy : ‖1 - ⟪z, y⟫_ℂ‖ = ‖1 - ⟪(ξ : Cn n), r • y⟫_ℂ‖ := by
      dsimp [z]
      rw [inner_real_smul_left_aut, ← Complex.coe_smul r y, inner_smul_right]
    rw [Complex.one_sub_norm_sq_ballAutomorphism_closedBall hb_lt hz_le, ← hφy,
      Complex.one_sub_inner_ballAutomorphism hb_lt hz_le hy_norm.le, norm_div, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg h1b2.le, div_pow, mul_pow, mul_pow,
      norm_one_sub_inner_symm_aut z b, norm_smul_sphere_aut hr.1 ξ, hzy]
    field_simp [h1b2.ne', (norm_one_sub_inner_pos_aut hb_lt hz_le).ne',
      (norm_one_sub_inner_pos_aut hb_lt hy_norm.le).ne']
  rw [h_eq, mul_comm (1 - r ^ 2), ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h_by4 h1b2.le)
    (div_nonneg (one_sub_sq_pos_aut hr).le (sq_nonneg _))

private lemma ballAutomorphism_den_cmp {n : ℕ} {b a y : Cn n} {r ρ : ℝ}
    (hb_lt : ‖b‖ < 1) (ha_lt : ‖a‖ < 1) (hy_norm : ‖y‖ = 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h1ρ_le : 1 - ρ ^ 2 ≤ 1 - r ^ 2)
    {η : Metric.sphere (0 : Cn n) 1} (hφy : Complex.ballAutomorphism b y = (η : Cn n)) :
    ‖1 - ⟪ρ • (η : Cn n), Complex.ballAutomorphism b a⟫_ℂ‖ ≤
      (4 / (1 - ‖b‖) + 1) * ‖1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ‖ := by
  have h1b := sub_pos.mpr hb_lt
  have h1b2 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hcs : ‖⟪y, a⟫_ℂ‖ ≤ 1 :=
    (norm_inner_le_norm (𝕜 := ℂ) y a).trans (by rw [hy_norm, one_mul]; exact ha_lt.le)
  have h1r2_norm : 1 - r ^ 2 ≤ ‖1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((r ^ 2 : ℂ) * ⟪y, a⟫_ℂ)
    rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1] at h1
    linarith [mul_le_of_le_one_right (sq_nonneg r) hcs]
  have h_ya_bd : ‖1 - ⟪y, a⟫_ℂ‖ ≤ 2 * ‖1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ‖ := by
    have h1 := norm_add_le (1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ) (((-(1 - r ^ 2) : ℝ) : ℂ) * ⟪y, a⟫_ℂ)
    rw [show (1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ) + ((-(1 - r ^ 2) : ℝ) : ℂ) * ⟪y, a⟫_ℂ =
        1 - ⟪y, a⟫_ℂ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonpos (by nlinarith [hr.1, hr.2]), neg_neg] at h1
    nlinarith [mul_le_of_le_one_right (one_sub_sq_pos_aut hr).le hcs]
  have h_ηa'_bd : ‖1 - ⟪(η : Cn n), Complex.ballAutomorphism b a⟫_ℂ‖ ≤
      (4 / (1 - ‖b‖)) * ‖1 - (r ^ 2 : ℂ) * ⟪y, a⟫_ℂ‖ := by
    rw [← hφy, Complex.one_sub_inner_ballAutomorphism hb_lt hy_norm.le ha_lt.le, norm_div,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg h1b2.le, norm_mul]
    refine (div_le_div₀ (by positivity)
      (mul_le_mul (show 1 - ‖b‖ ^ 2 ≤ 2 * (1 - ‖b‖) by nlinarith [norm_nonneg b])
        h_ya_bd (norm_nonneg _) (by positivity))
      (mul_pos h1b h1b)
      (mul_le_mul (norm_one_sub_inner_symm_aut y b ▸
        one_sub_norm_le_norm_one_sub_inner_aut hy_norm.le)
        (one_sub_norm_le_norm_one_sub_inner_aut (x := b) ha_lt.le)
        h1b.le (norm_nonneg _))).trans_eq (by field_simp [h1b.ne']; ring)
  have h1 := norm_add_le ((1 - ρ : ℝ) : ℂ)
    ((ρ : ℂ) * (1 - ⟪(η : Cn n), Complex.ballAutomorphism b a⟫_ℂ))
  have hid : ((1 - ρ : ℝ) : ℂ) +
      (ρ : ℂ) * (1 - ⟪(η : Cn n), Complex.ballAutomorphism b a⟫_ℂ) =
      1 - ⟪ρ • (η : Cn n), Complex.ballAutomorphism b a⟫_ℂ := by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hρ1.le)] at h1
  have h1ρ_sq : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith
  have := (mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans h_ηa'_bd
  nlinarith

private noncomputable def autSliceKer {n : ℕ} (p s : ℝ) (b a : Cn n)
    (g : Cn n → ℂ) (r ρ : ℝ) (ξ η : Metric.sphere (0 : Cn n) 1) : ℝ :=
  ((1 - ‖Complex.ballAutomorphism b (r • (ξ : Cn n))‖ ^ 2) /
      ‖1 - ⟪Complex.ballAutomorphism b (r • (ξ : Cn n)), (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
    ‖g (ρ • (η : Cn n))‖ ^ p *
    ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s /
      ‖1 - ⟪r • (ξ : Cn n), a⟫_ℂ‖ ^ (2 * s))

private lemma autSliceKer_nonneg {n : ℕ} {p s : ℝ} {b a : Cn n} (hb : b ∈ ball 0 1)
    (ha : a ∈ ball 0 1) (g : Cn n → ℂ) {r ρ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (ξ η : Metric.sphere (0 : Cn n) 1) : 0 ≤ autSliceKer p s b a g r ρ ξ η := by
  have h1r := (one_sub_sq_pos_aut hr).le
  have h1a := (one_sub_norm_sq_pos_aut ha).le
  have h1ba := (one_sub_norm_sq_pos_aut
    (Complex.mapsTo_ballAutomorphism hb (smul_sphere_mem_ball_aut hr ξ))).le
  dsimp [autSliceKer]
  positivity

private lemma continuous_autSliceKer {n : ℕ} {p s : ℝ} (hp : 0 < p) {b a : Cn n}
    (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) {g : Cn n → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1))
    {r ρ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)) := by
  have ha_lt := mem_ball_zero_iff.mp ha
  have hc_φ : Continuous (fun ξ : Metric.sphere (0 : Cn n) 1 ↦
      Complex.ballAutomorphism b (r • (ξ : Cn n))) :=
    (Complex.differentiableOn_ballAutomorphism hb).continuousOn.comp_continuous
      (smul_sphere_cont_aut r) (smul_sphere_mem_ball_aut hr)
  have hφ_lt : ∀ ξ : Metric.sphere (0 : Cn n) 1,
      ‖Complex.ballAutomorphism b (r • (ξ : Cn n))‖ < 1 := fun ξ ↦
    mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism hb (smul_sphere_mem_ball_aut hr ξ))
  have hz_lt : ∀ ξ : Metric.sphere (0 : Cn n) 1, ‖r • (ξ : Cn n)‖ < 1 := fun ξ ↦
    mem_ball_zero_iff.mp (smul_sphere_mem_ball_aut hr ξ)
  have hc1 : Continuous (fun q : Metric.sphere (0 : Cn n) 1 × Metric.sphere (0 : Cn n) 1 ↦
      ((1 - ‖Complex.ballAutomorphism b (r • (q.1 : Cn n))‖ ^ 2) /
        ‖1 - ⟪Complex.ballAutomorphism b (r • (q.1 : Cn n)),
          (q.2 : Cn n)⟫_ℂ‖ ^ 2) ^ n) := by
    have hnum : Continuous (fun q : Metric.sphere (0 : Cn n) 1 × Metric.sphere (0 : Cn n) 1 ↦
        1 - ‖Complex.ballAutomorphism b (r • (q.1 : Cn n))‖ ^ 2) :=
      continuous_const.sub ((hc_φ.comp continuous_fst).norm.pow 2)
    have hden : Continuous (fun q : Metric.sphere (0 : Cn n) 1 × Metric.sphere (0 : Cn n) 1 ↦
        ‖1 - ⟪Complex.ballAutomorphism b (r • (q.1 : Cn n)), (q.2 : Cn n)⟫_ℂ‖ ^ 2) :=
      (continuous_const.sub ((hc_φ.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd))).norm.pow 2
    exact (hnum.div hden fun q ↦ (sq_pos_of_pos
      (norm_one_sub_inner_pos_aut (hφ_lt q.1) (norm_eq_of_mem_sphere q.2).le)).ne').pow n
  have hc2 : Continuous (fun q : Metric.sphere (0 : Cn n) 1 × Metric.sphere (0 : Cn n) 1 ↦
      ‖g (ρ • (q.2 : Cn n))‖ ^ p) :=
    ((hg_diff.continuousOn.comp_continuous (smul_sphere_cont_aut ρ)
      (smul_sphere_mem_ball_aut hρ)).comp continuous_snd).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hc3 : Continuous (fun q : Metric.sphere (0 : Cn n) 1 × Metric.sphere (0 : Cn n) 1 ↦
      (1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s /
        ‖1 - ⟪r • (q.1 : Cn n), a⟫_ℂ‖ ^ (2 * s)) :=
    Continuous.div continuous_const
      (continuous_one_sub_inner_rpow_aut ((smul_sphere_cont_aut r).comp continuous_fst)
        continuous_const (fun q ↦ norm_one_sub_inner_pos_aut (hz_lt q.1) ha_lt.le) (2 * s))
      fun q ↦ (Real.rpow_pos_of_pos (norm_one_sub_inner_pos_aut (hz_lt q.1) ha_lt.le) _).ne'
  exact (hc1.mul hc2).mul hc3

private lemma one_sub_ballAut_ge_two_one_sub_rho {n : ℕ} {b : Cn n} (hb : b ∈ ball 0 1)
    {r ρ cb : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hρ_sq : ρ ^ 2 = 1 - cb * (1 - r ^ 2))
    (hcb_le2 : 2 * (cb * (1 - r ^ 2)) ≤ (1 - ‖b‖ ^ 2) * (1 - r ^ 2) / (1 + ‖b‖) ^ 2)
    (ξ : Metric.sphere (0 : Cn n) 1) :
    2 * (1 - ρ ^ 2) ≤ 1 - ‖Complex.ballAutomorphism b (r • (ξ : Cn n))‖ ^ 2 := by
  have hb_lt := mem_ball_zero_iff.mp hb
  have h1r := (one_sub_sq_pos_aut hr).le
  have h1b2 := (one_sub_norm_sq_pos_aut hb).le
  set z : Cn n := r • (ξ : Cn n)
  have hz_le : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_smul_sphere_aut hr.1 ξ]
    exact hr.2.le
  have hden_le : ‖1 - ⟪b, z⟫_ℂ‖ ≤ 1 + ‖b‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) b z
    have := norm_sub_le (1 : ℂ) ⟪b, z⟫_ℂ
    rw [norm_one] at *
    nlinarith [norm_nonneg b]
  have h1 : (1 - ‖b‖ ^ 2) * (1 - r ^ 2) / (1 + ‖b‖) ^ 2 ≤
      1 - ‖Complex.ballAutomorphism b z‖ ^ 2 := by
    dsimp [z]
    rw [Complex.one_sub_norm_sq_ballAutomorphism_closedBall hb_lt hz_le,
      norm_smul_sphere_aut hr.1 ξ]
    exact div_le_div_of_nonneg_left (mul_nonneg h1b2 h1r)
      (sq_pos_of_pos (norm_one_sub_inner_pos_aut hb_lt hz_le)) (by gcongr)
  linarith [hρ_sq]

private lemma integrable_autSliceKer_η {n : ℕ} [NeZero n] {p s : ℝ} {b a : Cn n}
    {g : Cn n → ℂ} {r ρ : ℝ}
    (hK_cont : Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)))
    (ξ : Metric.sphere (0 : Cn n) 1) :
    Integrable (fun η ↦ autSliceKer p s b a g r ρ ξ η) (Complex.unitSphereMeasure n) := by
  have hc := hK_cont.comp (continuous_const.prodMk continuous_id :
    Continuous (fun η : Metric.sphere (0 : Cn n) 1 ↦ (ξ, η)))
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using sphere_int_cont_aut hc

private lemma integrable_autSliceKer_ξ {n : ℕ} [NeZero n] {p s : ℝ} {b a : Cn n}
    {g : Cn n → ℂ} {r ρ : ℝ}
    (hK_cont : Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)))
    (η : Metric.sphere (0 : Cn n) 1) :
    Integrable (fun ξ ↦ autSliceKer p s b a g r ρ ξ η) (Complex.unitSphereMeasure n) := by
  have hc := hK_cont.comp (continuous_id.prodMk continuous_const :
    Continuous (fun ξ : Metric.sphere (0 : Cn n) 1 ↦ (ξ, η)))
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using sphere_int_cont_aut hc

private lemma autSliceKer_pt_ξ_le {n : ℕ} [NeZero n] {p s : ℝ} (hp : 0 < p)
    {b a : Cn n} (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) {g : Cn n → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) {r ρ cb : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hρ_sq : ρ ^ 2 = 1 - cb * (1 - r ^ 2))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcb_le2 : 2 * (cb * (1 - r ^ 2)) ≤ (1 - ‖b‖ ^ 2) * (1 - r ^ 2) / (1 + ‖b‖) ^ 2)
    (hK_cont : Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)))
    (ξ : Metric.sphere (0 : Cn n) 1) :
    ENNReal.ofReal (‖compOp (Complex.ballAutomorphism b) g (r • (ξ : Cn n))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s) ≤
      ENNReal.ofReal (18 ^ n) *
        ∫⁻ η, ENNReal.ofReal (autSliceKer p s b a g r ρ ξ η)
          ∂(Complex.unitSphereMeasure n) := by
  set w := Complex.ballAutomorphism b (r • (ξ : Cn n))
  have h2ρ : 2 * (1 - ρ ^ 2) ≤ 1 - ‖w‖ ^ 2 :=
    one_sub_ballAut_ge_two_one_sub_rho hb hr hρ_sq hcb_le2 ξ
  have hw_lt_ρ : ‖w‖ < ρ := by nlinarith [norm_nonneg w, hρ0, hρ1]
  have heval := poissonSzego_dilate_eval_le hp hg_diff hρ0 hρ1 hw_lt_ρ h2ρ
  have hba_nn : 0 ≤ (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s :=
    Real.rpow_nonneg (one_sub_norm_sq_pos_aut
      (Complex.mapsTo_ballAutomorphism ha (smul_sphere_mem_ball_aut hr ξ))).le s
  have hmul := mul_le_mul_of_nonneg_right heval hba_nn
  have hint_K := integrable_autSliceKer_η hK_cont ξ
  have hcongr : (18 ^ n * ∫ η, ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n *
        ‖g (ρ • (η : Cn n))‖ ^ p ∂(Complex.unitSphereMeasure n)) *
      (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s =
      18 ^ n * ∫ η, autSliceKer p s b a g r ρ ξ η ∂(Complex.unitSphereMeasure n) := by
    have h_eq_pt : ∀ η : Metric.sphere (0 : Cn n) 1,
        ((1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (η : Cn n)⟫_ℂ‖ ^ 2) ^ n * ‖g (ρ • (η : Cn n))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s =
          autSliceKer p s b a g r ρ ξ η := fun η ↦ by
      dsimp only [autSliceKer, w]
      rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ]
    rw [mul_assoc, ← integral_mul_const, integral_congr_ae (ae_of_all _ h_eq_pt)]
  have h_real_le : ‖compOp (Complex.ballAutomorphism b) g (r • (ξ : Cn n))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s ≤
      18 ^ n * ∫ η, autSliceKer p s b a g r ρ ξ η ∂(Complex.unitSphereMeasure n) := by
    simpa only [compOp_apply] using hmul.trans_eq hcongr
  rw [← ofReal_integral_eq_lintegral_ofReal hint_K
      (ae_of_all _ fun η ↦ autSliceKer_nonneg hb ha g hr ξ η),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h_real_le

private lemma autSliceKer_pw_ξ_le {n : ℕ} {p s : ℝ} {b a : Cn n} (hb_lt : ‖b‖ < 1)
    (ha : a ∈ ball 0 1) {y : Cn n} (hy_norm : ‖y‖ = 1) {η : Metric.sphere (0 : Cn n) 1}
    (hφy : Complex.ballAutomorphism b y = (η : Cn n)) (g : Cn n → ℂ)
    {r ρ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (ξ : Metric.sphere (0 : Cn n) 1) :
    autSliceKer p s b a g r ρ ξ η ≤
      (4 / (1 - ‖b‖ ^ 2)) ^ n * (1 - r ^ 2) ^ (n : ℝ) * (1 - r ^ 2) ^ s *
        (1 - ‖a‖ ^ 2) ^ s * ‖g (ρ • (η : Cn n))‖ ^ p *
        (‖1 - ⟪(ξ : Cn n), r • y⟫_ℂ‖ ^ (-(2 * (n : ℝ))) *
          ‖1 - ⟪(ξ : Cn n), r • a⟫_ℂ‖ ^ (-(2 * s))) := by
  have hb : b ∈ ball (0 : Cn n) 1 := mem_ball_zero_iff.mpr hb_lt
  have hba_nn : 0 ≤ 1 - ‖Complex.ballAutomorphism b (r • (ξ : Cn n))‖ ^ 2 :=
    (one_sub_norm_sq_pos_aut (Complex.mapsTo_ballAutomorphism hb
      (smul_sphere_mem_ball_aut hr ξ))).le
  have hpow_n := pow_le_pow_left₀ (div_nonneg hba_nn (sq_nonneg _))
    (ballAutomorphism_ker_ξ_le hb_lt hy_norm hφy hr ξ) n
  have h1r := (one_sub_sq_pos_aut hr).le
  have h1a := (one_sub_norm_sq_pos_aut ha).le
  have hrhs_nn : 0 ≤ (1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s /
      ‖1 - ⟪r • (ξ : Cn n), a⟫_ℂ‖ ^ (2 * s) := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_n (Real.rpow_nonneg (norm_nonneg (g (ρ • (η : Cn n)))) p))
    hrhs_nn
  refine hmul.trans_eq ?_
  simp only [mul_pow, div_pow, ← pow_mul]
  rw [← Real.rpow_natCast (1 - r ^ 2) n,
    ← Real.rpow_natCast ‖1 - ⟪(ξ : Cn n), r • y⟫_ℂ‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat,
    div_eq_mul_inv ((1 - r ^ 2) ^ (n : ℝ)), ← Real.rpow_neg (norm_nonneg _),
    div_eq_mul_inv ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s), ← Real.rpow_neg (norm_nonneg _),
    inner_real_smul_left_aut, ← Complex.coe_smul r a, inner_smul_right]
  ring

private lemma autSliceKer_int_ξ_le {n : ℕ} [NeZero n] {p s C_fr : ℝ}
    (hFR : ∀ (w u : Cn n), w ∈ ball 0 1 → u ∈ ball 0 1 → 1 - ‖w‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 →
      (1 - ‖w‖ ^ 2) ^ (n : ℝ) * ∫ ξ, ‖1 - ⟪(ξ : Cn n), w⟫_ℂ‖ ^ (-(2 * (n : ℝ))) *
          ‖1 - ⟪(ξ : Cn n), u⟫_ℂ‖ ^ (-(2 * s)) ∂(Complex.unitSphereMeasure n) ≤
        C_fr / ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * s))
    {b a : Cn n} (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) (g : Cn n → ℂ)
    {r ρ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hK_cont : Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)))
    (η : Metric.sphere (0 : Cn n) 1) :
    let y : Cn n := Complex.ballAutomorphism b (η : Cn n)
    ∫ ξ, autSliceKer p s b a g r ρ ξ η ∂(Complex.unitSphereMeasure n) ≤
      (4 / (1 - ‖b‖ ^ 2)) ^ n * C_fr * (1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s *
        ‖g (ρ • (η : Cn n))‖ ^ p / ‖1 - ⟪r • y, r • a⟫_ℂ‖ ^ (2 * s) := by
  intro y
  have hb_lt := mem_ball_zero_iff.mp hb
  have ha_lt := mem_ball_zero_iff.mp ha
  have h1r := (one_sub_sq_pos_aut hr).le
  have h1a := (one_sub_norm_sq_pos_aut ha).le
  have hy_norm : ‖y‖ = 1 :=
    Complex.norm_ballAutomorphism_eq_one_of_norm_eq_one hb_lt (norm_eq_of_mem_sphere η)
  have hφy : Complex.ballAutomorphism b y = (η : Cn n) :=
    Complex.ballAutomorphism_invol hb_lt (norm_eq_of_mem_sphere η).le
  set wy : Cn n := r • y
  set ua : Cn n := r • a
  have hwy_norm : ‖wy‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.1, hy_norm, mul_one]
  have hua_lt : ‖ua‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    nlinarith [hr.1, hr.2, norm_nonneg a]
  have hfr_η := hFR wy ua (by rw [mem_ball_zero_iff, hwy_norm]; exact hr.2)
    (mem_ball_zero_iff.mpr hua_lt) (by
      rw [hwy_norm, norm_smul, Real.norm_of_nonneg hr.1]
      nlinarith [hr.1, hr.2, ha_lt])
  rw [hwy_norm] at hfr_η
  have hc_inn : ∀ (v : Cn n) (c : ℝ), ‖v‖ < 1 →
      Continuous (fun ξ : Metric.sphere (0 : Cn n) 1 ↦ ‖1 - ⟪(ξ : Cn n), v⟫_ℂ‖ ^ c) :=
    fun v c hv ↦ continuous_one_sub_inner_rpow_aut continuous_subtype_val continuous_const
      (fun ξ ↦ norm_one_sub_inner_symm_aut (ξ : Cn n) v ▸
        norm_one_sub_inner_pos_aut hv (norm_eq_of_mem_sphere ξ).le) c
  have hint_Kξ := integrable_autSliceKer_ξ hK_cont η
  have hint_rhs : Integrable (fun ξ : Metric.sphere (0 : Cn n) 1 ↦
      (4 / (1 - ‖b‖ ^ 2)) ^ n * (1 - r ^ 2) ^ (n : ℝ) * (1 - r ^ 2) ^ s *
        (1 - ‖a‖ ^ 2) ^ s * ‖g (ρ • (η : Cn n))‖ ^ p *
        (‖1 - ⟪(ξ : Cn n), wy⟫_ℂ‖ ^ (-(2 * (n : ℝ))) *
          ‖1 - ⟪(ξ : Cn n), ua⟫_ℂ‖ ^ (-(2 * s))))
      (Complex.unitSphereMeasure n) :=
    (sphere_int_cont_aut ((hc_inn wy (-(2 * (n : ℝ))) (by rw [hwy_norm]; exact hr.2)).mul
      (hc_inn ua (-(2 * s)) hua_lt))).const_mul _
  have hm := integral_mono hint_Kξ hint_rhs
    (fun ξ ↦ autSliceKer_pw_ξ_le hb_lt ha hy_norm hφy g hr ξ)
  simp only [integral_const_mul] at hm
  set P : ℝ := (4 / (1 - ‖b‖ ^ 2)) ^ n * (1 - r ^ 2) ^ s *
    (1 - ‖a‖ ^ 2) ^ s * ‖g (ρ • (η : Cn n))‖ ^ p
  have h1b2 := (one_sub_norm_sq_pos_aut hb).le
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hm2 := mul_le_mul_of_nonneg_left hfr_η hP_nn
  exact ((hm.trans_eq (by dsimp [P]; ring)).trans hm2).trans_eq (by dsimp [P]; ring)

private lemma one_sub_norm_sq_ballAut_inv_rpow_le {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    {b a : Cn n} (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) :
    (1 - ‖a‖ ^ 2) ^ s ≤
      ((1 + ‖b‖) / (1 - ‖b‖)) ^ s * (1 - ‖Complex.ballAutomorphism b a‖ ^ 2) ^ s := by
  have hb_lt := mem_ball_zero_iff.mp hb
  have ha_lt := mem_ball_zero_iff.mp ha
  have h1b_pos := sub_pos.mpr hb_lt
  have h1b2_pos := one_sub_norm_sq_pos_aut hb
  have h1a := one_sub_norm_sq_pos_aut ha
  have ha'_mem := Complex.mapsTo_ballAutomorphism hb ha
  have ha'_lt := mem_ball_zero_iff.mp ha'_mem
  have h1a'_pos := one_sub_norm_sq_pos_aut ha'_mem
  refine (Real.rpow_le_rpow h1a.le ?_ hs0.le).trans_eq
    (Real.mul_rpow (by positivity) h1a'_pos.le)
  conv_lhs => rw [← Complex.ballAutomorphism_invol hb_lt ha_lt.le,
    Complex.one_sub_norm_sq_ballAutomorphism hb_lt ha'_lt]
  exact (div_le_div_of_nonneg_left (mul_nonneg h1b2_pos.le h1a'_pos.le) (sq_pos_of_pos h1b_pos)
    (pow_le_pow_left₀ h1b_pos.le
      (one_sub_norm_le_norm_one_sub_inner_aut (x := b) ha'_lt.le) 2)).trans_eq
    (by field_simp [h1b_pos.ne']; ring)

private lemma inv_inner_ballAut_rpow_le {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    {b a : Cn n} (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) {r ρ : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h1ρ_le : 1 - ρ ^ 2 ≤ 1 - r ^ 2)
    (η : Metric.sphere (0 : Cn n) 1) :
    1 / ‖1 - ⟪r • Complex.ballAutomorphism b (η : Cn n), r • a⟫_ℂ‖ ^ (2 * s) ≤
      (4 / (1 - ‖b‖) + 1) ^ (2 * s) /
        ‖1 - ⟪ρ • (η : Cn n), Complex.ballAutomorphism b a⟫_ℂ‖ ^ (2 * s) := by
  have hb_lt := mem_ball_zero_iff.mp hb
  have ha_lt := mem_ball_zero_iff.mp ha
  have ha'_lt := mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism hb ha)
  have hy_norm :=
    Complex.norm_ballAutomorphism_eq_one_of_norm_eq_one hb_lt (norm_eq_of_mem_sphere η)
  have hφy := Complex.ballAutomorphism_invol hb_lt (norm_eq_of_mem_sphere η).le
  have hden := ballAutomorphism_den_cmp hb_lt ha_lt hy_norm hr hρ0 hρ1 h1ρ_le hφy
  have hid : (r ^ 2 : ℂ) * ⟪Complex.ballAutomorphism b (η : Cn n), a⟫_ℂ =
      ⟪r • Complex.ballAutomorphism b (η : Cn n), r • a⟫_ℂ := by
    simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  rw [hid] at hden
  have hry_lt : ‖r • Complex.ballAutomorphism b (η : Cn n)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.1, hy_norm, mul_one]
    exact hr.2
  have h2 := norm_one_sub_inner_pos_aut
    (by rw [norm_smul_sphere_aut hρ0.le η]; exact hρ1) ha'_lt.le
  have hden1 : 0 < ‖1 - ⟪r • Complex.ballAutomorphism b (η : Cn n), r • a⟫_ℂ‖ :=
    norm_one_sub_inner_pos_aut hry_lt (by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      nlinarith [hr.1, hr.2, norm_nonneg a])
  have hpow := (Real.rpow_le_rpow h2.le hden (by positivity : 0 ≤ 2 * s)).trans_eq
    (Real.mul_rpow (by positivity) (norm_nonneg _))
  rwa [div_le_div_iff₀ (Real.rpow_pos_of_pos hden1 _) (Real.rpow_pos_of_pos h2 _), one_mul]

private lemma one_sub_sq_split_rpow {q s r ρ cb : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hcb_pos : 0 < cb) (h1ρ_sq : 1 - ρ ^ 2 = cb * (1 - r ^ 2))
    (h1ρ : 0 < 1 - ρ ^ 2) :
    (1 - r ^ 2) ^ s = cb ^ (-(q + s)) / (1 - r ^ 2) ^ q * (1 - ρ ^ 2) ^ q * (1 - ρ ^ 2) ^ s := by
  have h1r := one_sub_sq_pos_aut hr
  rw [← mul_div_cancel_left₀ ((1 - r ^ 2) ^ s) (Real.rpow_pos_of_pos h1r q).ne',
    ← Real.rpow_add h1r, show 1 - r ^ 2 = cb⁻¹ * (1 - ρ ^ 2) by
      rw [h1ρ_sq]; field_simp [hcb_pos.ne'],
    Real.mul_rpow (inv_nonneg.mpr hcb_pos.le) h1ρ.le, Real.inv_rpow hcb_pos.le,
    ← Real.rpow_neg hcb_pos.le, Real.rpow_add h1ρ]
  ring

private lemma autSliceKer_integral_η_le {n : ℕ} [NeZero n] {p q s C_fr : ℝ}
    (hs0 : 0 < s) (hCFR_pos : 0 < C_fr)
    (hFR : ∀ (w u : Cn n), w ∈ ball 0 1 → u ∈ ball 0 1 → 1 - ‖w‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 →
      (1 - ‖w‖ ^ 2) ^ (n : ℝ) * ∫ ξ, ‖1 - ⟪(ξ : Cn n), w⟫_ℂ‖ ^ (-(2 * (n : ℝ))) *
          ‖1 - ⟪(ξ : Cn n), u⟫_ℂ‖ ^ (-(2 * s)) ∂(Complex.unitSphereMeasure n) ≤
        C_fr / ‖1 - ⟪w, u⟫_ℂ‖ ^ (2 * s))
    {b a : Cn n} (hb : b ∈ ball 0 1) (ha : a ∈ ball 0 1) (g : Cn n → ℂ)
    {r ρ cb : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hcb_pos : 0 < cb)
    (h1ρ_sq : 1 - ρ ^ 2 = cb * (1 - r ^ 2)) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h1ρ_le : 1 - ρ ^ 2 ≤ 1 - r ^ 2)
    (hK_cont : Continuous (Function.uncurry (autSliceKer (n := n) p s b a g r ρ)))
    (η : Metric.sphere (0 : Cn n) 1) :
    ∫⁻ ξ, ENNReal.ofReal (autSliceKer p s b a g r ρ ξ η)
        ∂(Complex.unitSphereMeasure n) ≤
      ENNReal.ofReal (((4 / (1 - ‖b‖ ^ 2)) ^ n * C_fr * cb ^ (-(q + s)) *
          ((1 + ‖b‖) / (1 - ‖b‖)) ^ s * (4 / (1 - ‖b‖) + 1) ^ (2 * s)) / (1 - r ^ 2) ^ q *
        ((1 - ρ ^ 2) ^ q * ‖g (ρ • (η : Cn n))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism (Complex.ballAutomorphism b a)
            (ρ • (η : Cn n))‖ ^ 2) ^ s)) := by
  have ha'_mem := Complex.mapsTo_ballAutomorphism hb ha
  have h1b := (sub_pos.mpr (mem_ball_zero_iff.mp hb)).le
  have h1a'_pos := one_sub_norm_sq_pos_aut ha'_mem
  have h_int_ξ := autSliceKer_int_ξ_le hFR hb ha g hr hK_cont η
  dsimp only at h_int_ξ
  have h1a_s := one_sub_norm_sq_ballAut_inv_rpow_le hs0 hb ha
  have h_inv_den := inv_inner_ballAut_rpow_le hs0 hb ha hr hρ0 hρ1 h1ρ_le η
  have h1r_qs := one_sub_sq_split_rpow (q := q) (s := s) hr hcb_pos h1ρ_sq (by nlinarith)
  have hint_Kξ := integrable_autSliceKer_ξ hK_cont η
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Kξ
    (ae_of_all _ fun ξ ↦ autSliceKer_nonneg hb ha g hr ξ η)]
  have h_inv_nn :
      0 ≤ 1 / ‖1 - ⟪r • Complex.ballAutomorphism b (η : Cn n), r • a⟫_ℂ‖ ^ (2 * s) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
  have h1a_s_nn :
      0 ≤ ((1 + ‖b‖) / (1 - ‖b‖)) ^ s * (1 - ‖Complex.ballAutomorphism b a‖ ^ 2) ^ s :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) h1b) s)
      (Real.rpow_nonneg h1a'_pos.le s)
  have h_prod := mul_le_mul h1a_s h_inv_den h_inv_nn h1a_s_nn
  have h1r := (one_sub_sq_pos_aut hr).le
  have h1b2 := (one_sub_norm_sq_pos_aut hb).le
  have h_pre : 0 ≤ (4 / (1 - ‖b‖ ^ 2)) ^ n * C_fr * (1 - r ^ 2) ^ s *
      ‖g (ρ • (η : Cn n))‖ ^ p := by
    have := hCFR_pos.le
    positivity
  have h_comb :
      ∫ ξ, autSliceKer p s b a g r ρ ξ η ∂(Complex.unitSphereMeasure n) ≤
        ((4 / (1 - ‖b‖ ^ 2)) ^ n * C_fr * cb ^ (-(q + s)) *
            ((1 + ‖b‖) / (1 - ‖b‖)) ^ s * (4 / (1 - ‖b‖) + 1) ^ (2 * s)) / (1 - r ^ 2) ^ q *
          ((1 - ρ ^ 2) ^ q * ‖g (ρ • (η : Cn n))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism (Complex.ballAutomorphism b a)
              (ρ • (η : Cn n))‖ ^ 2) ^ s) := by
    refine ((h_int_ξ.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h_prod h_pre)).trans_eq
      ?_
    rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha'_mem ⟨hρ0.le, hρ1⟩ s η, h1r_qs]
    ring
  exact ENNReal.ofReal_le_ofReal h_comb

private lemma lintegral_hpqs_slice_le {n : ℕ} {p q s : ℝ} (hp : 0 < p)
    {g : Cn n → ℂ} (hg_cont : ContinuousOn g (ball 0 1)) (hg_fin : lpqsENorm p q s g < ⊤)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {a : Cn n} (ha : a ∈ ball 0 1) :
    ∫⁻ η, ENNReal.ofReal ((1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (η : Cn n))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n) ≤
      ENNReal.ofReal (lpqsNorm p q s g ^ p) := by
  have hint : Integrable (fun η : Metric.sphere (0 : Cn n) 1 ↦
      (1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (η : Cn n))‖ ^ 2) ^ s)
      (Complex.unitSphereMeasure n) := by
    simpa [mul_assoc] using (integrable_hpqs_slice hp s hr ha hg_cont).const_mul ((1 - r ^ 2) ^ q)
  have hnn : 0 ≤ᵐ[Complex.unitSphereMeasure n] fun η : Metric.sphere (0 : Cn n) 1 ↦
      (1 - r ^ 2) ^ q * ‖g (r • (η : Cn n))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (η : Cn n))‖ ^ 2) ^ s :=
    ae_of_all _ fun η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (one_sub_sq_pos_aut hr).le q)
      (Real.rpow_nonneg (norm_nonneg _) p)) (Real.rpow_nonneg (one_sub_norm_sq_pos_aut
        (Complex.mapsTo_ballAutomorphism ha (smul_sphere_mem_ball_aut hr η))).le s)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal <| by
    simpa [mul_assoc, integral_const_mul] using
      slice_integral_le_lpqsNorm_rpow hp hg_cont hg_fin hr ha

private lemma isBoundedCompOpOnHpqs_ballAutomorphism {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) {b : Cn n} (hb : b ∈ ball 0 1) :
    IsBoundedCompOpOnHpqs p q s (Complex.ballAutomorphism b) := by
  have hb_lt := mem_ball_zero_iff.mp hb
  have h1b_pos := sub_pos.mpr hb_lt
  have h1b2_pos := one_sub_norm_sq_pos_aut hb
  set cb : ℝ := (1 - ‖b‖) / (2 * (1 + ‖b‖))
  have hcb_pos : 0 < cb := div_pos h1b_pos (by linarith [norm_nonneg b])
  have hcb_le : cb ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith [norm_nonneg b]) zero_lt_two]
    nlinarith [norm_nonneg b]
  obtain ⟨C_fr, hCFR_pos, hFR⟩ := twoPointForelliRudin_sphere_gt_2s (n := n) hs0 hsn
  set C_η : ℝ := (4 / (1 - ‖b‖ ^ 2)) ^ n * C_fr * cb ^ (-(q + s)) *
    ((1 + ‖b‖) / (1 - ‖b‖)) ^ s * (4 / (1 - ‖b‖) + 1) ^ (2 * s)
  set K_aut : ℝ := 18 ^ n * C_η
  have hCη_nn : 0 ≤ C_η := by positivity
  have hKaut_pos : 0 < K_aut := by positivity
  rw [isBoundedCompOpOnHpqs_iff]
  refine ⟨K_aut ^ (1 / p), Real.rpow_pos_of_pos hKaut_pos _, fun g hg ↦ ?_⟩
  obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg
  have hdiff := (isHolomorphicSelfMap_ballAutomorphism hb).compOp_differentiableOn hg_diff
  have hgn := lpqsNorm_nonneg p q s g
  have hM : lpqsENorm p q s (compOp (Complex.ballAutomorphism b) g) ≤
      ENNReal.ofReal (K_aut ^ (1 / p) * lpqsNorm p q s g) := by
    refine lpqsENorm_le_of_forall_slice_le hp (by positivity) hdiff.continuousOn fun r hr a ha ↦ ?_
    have h1r_pos := one_sub_sq_pos_aut hr
    set a' : Cn n := Complex.ballAutomorphism b a
    have ha'_mem := Complex.mapsTo_ballAutomorphism hb ha
    set ρ : ℝ := Real.sqrt (1 - cb * (1 - r ^ 2))
    have hρ_sq : ρ ^ 2 = 1 - cb * (1 - r ^ 2) := Real.sq_sqrt (by nlinarith [hr.1, hcb_le])
    have h1ρ_sq : 1 - ρ ^ 2 = cb * (1 - r ^ 2) := by linarith
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith [hr.1, hcb_le])
    have hρ1 : ρ < 1 := by nlinarith [hρ0, mul_pos hcb_pos h1r_pos]
    have hcb_le2 : 2 * (cb * (1 - r ^ 2)) = (1 - ‖b‖ ^ 2) * (1 - r ^ 2) / (1 + ‖b‖) ^ 2 := by
      dsimp [cb]
      field_simp [show 1 + ‖b‖ ≠ 0 by linarith [norm_nonneg b]]
      ring
    have hK_cont := continuous_autSliceKer (n := n) (p := p) (s := s) hp hb ha hg_diff hr
      ⟨hρ0.le, hρ1⟩
    have h_pt_ξ := autSliceKer_pt_ξ_le hp hb ha hg_diff hr hρ_sq hρ0 hρ1 hcb_le2.le hK_cont
    have h_η_bd := autSliceKer_integral_η_le (q := q) hs0 hCFR_pos hFR hb ha g hr hcb_pos
      h1ρ_sq hρ0 hρ1 (by rw [h1ρ_sq]; nlinarith [hcb_le, h1r_pos]) hK_cont
    have h_swap : ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (autSliceKer p s b a g r ρ ξ η)
          ∂(Complex.unitSphereMeasure n) ∂(Complex.unitSphereMeasure n) ≤
        ENNReal.ofReal (C_η / (1 - r ^ 2) ^ q * lpqsNorm p q s g ^ p) := by
      rw [lintegral_lintegral_swap
        (f := fun ξ η ↦ ENNReal.ofReal (autSliceKer p s b a g r ρ ξ η))
        (ENNReal.continuous_ofReal.comp hK_cont).measurable.aemeasurable]
      refine (lintegral_mono fun η ↦ (h_η_bd η).trans_eq (ENNReal.ofReal_mul
        (div_nonneg hCη_nn (Real.rpow_nonneg h1r_pos.le q)))).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_right (lintegral_hpqs_slice_le hp hg_diff.continuousOn hg_fin
        ⟨hρ0.le, hρ1⟩ ha'_mem) _).trans_eq
        (ENNReal.ofReal_mul (div_nonneg hCη_nn (Real.rpow_nonneg h1r_pos.le q))).symm
    have h_slice_nn : 0 ≤ᵐ[Complex.unitSphereMeasure n] fun ξ : Metric.sphere (0 : Cn n) 1 ↦
        ‖compOp (Complex.ballAutomorphism b) g (r • (ξ : Cn n))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (r • (ξ : Cn n))‖ ^ 2) ^ s :=
      ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg
        (one_sub_norm_sq_pos_aut (Complex.mapsTo_ballAutomorphism ha
          (smul_sphere_mem_ball_aut hr ξ))).le s)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1r_pos.le q),
      ofReal_integral_eq_lintegral_ofReal (integrable_hpqs_slice hp s hr ha hdiff.continuousOn)
        h_slice_nn]
    refine ((mul_le_mul_right ((lintegral_mono h_pt_ξ).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) _).trans
      (mul_le_mul_right (mul_le_mul_right h_swap _) _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h1r_pos.le q)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hKaut_pos.le _) hgn, ← Real.rpow_mul hKaut_pos.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
    dsimp [K_aut]
    field_simp [(Real.rpow_pos_of_pos h1r_pos q).ne']
  refine ⟨memHpqsSpace_iff.mpr ⟨hdiff, hM.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hKaut_pos.le _) hgn),
    ← lpqsNorm_def] at h1

/-- **Theorem 3.1(1)** (`arXiv:2505.08661`): if `φ` is a biholomorphic automorphism of `B_n`, then
`C_φ` is bounded on `H^{p,q,s}(B_n)` for every `p > 0`, `0 < s < n`, and `q ∈ ℝ`. -/
theorem theorem_3_1_part1 {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsBiholomorphicOn φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    IsBoundedCompOpOnHpqs p q s φ := by
  have _ : NeZero n := neZero_of_lt_aut hs0 hsn
  obtain ⟨U, b, hb, hφ_eq⟩ := Complex.exists_linearIsometryEquiv_comp_ballAutomorphism hφ
  obtain ⟨C, hC, hbdd_b⟩ := isBoundedCompOpOnHpqs_iff.mp
    (isBoundedCompOpOnHpqs_ballAutomorphism (p := p) (q := q) (s := s) hp hs0 hsn hb)
  rw [isBoundedCompOpOnHpqs_iff]
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨hd, hfin⟩ := memHpqsSpace_iff.mp hg
  obtain ⟨hmem_b, hnorm_b⟩ := hbdd_b (g ∘ U) (memHpqsSpace_iff.mpr ⟨hd.comp U.differentiableOn
    fun z hz ↦ by simpa [mem_ball_zero_iff, U.norm_map] using hz,
    lpqsENorm_comp_linearIsometryEquiv p q s U g ▸ hfin⟩)
  have hcongr : ∀ z ∈ ball (0 : Cn n) 1,
      compOp φ g z = compOp (Complex.ballAutomorphism b) (g ∘ U) z :=
    fun z hz ↦ by simp only [compOp_apply, Function.comp_apply, hφ_eq z hz]
  have h_enorm_eq : lpqsENorm p q s (compOp φ g) =
      lpqsENorm p q s (compOp (Complex.ballAutomorphism b) (g ∘ U)) := by
    simp only [lpqsENorm_def, lpqsSliceMean_def]
    refine iSup_congr fun r ↦ iSup_congr fun hr ↦ iSup_congr fun a ↦ iSup_congr fun _ ↦
      congrArg (· ^ (1 / p)) (congrArg _ (lintegral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; rw [hcongr _ (smul_sphere_mem_ball_aut hr ξ)])))
  refine ⟨memHpqsSpace_iff.mpr ⟨(memHpqsSpace_iff.mp hmem_b).1.congr hcongr,
    h_enorm_eq ▸ (memHpqsSpace_iff.mp hmem_b).2⟩, ?_⟩
  simpa [lpqsNorm_def, h_enorm_eq, lpqsENorm_comp_linearIsometryEquiv] using hnorm_b

end AutomorphismBoundedness

/-! ### 3. Joint non-vacuity and sharpness checks on `B_2` for Theorem 3.1 -/

section NonVacuityChecks

private lemma halfContraction_selfMap :
    let φ₁ : Cn 2 → Cn 2 := fun z ↦ (1 / 2 : ℂ) • z
    IsHolomorphicSelfMap φ₁ ∧ symbolSupNorm φ₁ ≤ 1 / 2 ∧ CompactBoundaryCondition φ₁ := by
  intro φ₁
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hφ₁ : IsHolomorphicSelfMap φ₁ := by
    refine (isHolomorphicSelfMap_iff).mpr
      ⟨(differentiable_id.const_smul (1 / 2 : ℂ)).differentiableOn, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [φ₁]
    rw [norm_smul, hnorm_half]
    linarith [norm_nonneg z]
  have hsup : symbolSupNorm φ₁ ≤ 1 / 2 := by
    rw [symbolSupNorm_def]
    have hne : ((fun z : Cn 2 ↦ ‖φ₁ z‖) '' ball 0 1).Nonempty :=
      ⟨_, ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
    refine csSup_le hne fun _ ⟨z, hz, hzeq⟩ ↦ ?_
    rw [← hzeq]
    dsimp only [φ₁]
    rw [norm_smul, hnorm_half]
    linarith [mem_ball_zero_iff.mp hz]
  exact ⟨hφ₁, hsup, compactBoundaryCondition_of_symbolSupNorm_lt_one hφ₁.mapsTo (by linarith)⟩

private lemma halfContraction_hpqsKernelCondition :
    HpqsKernelCondition (n := 2) 1 4 (fun z : Cn 2 ↦ (1 / 2 : ℂ) • z) := by
  let φ₁ : Cn 2 → Cn 2 := fun z ↦ (1 / 2 : ℂ) • z
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_zero (n := 2)
  have hC_pos : 0 < (800 / 3 : ℝ) * C₂ := by positivity
  rw [hpqsKernelCondition_iff]
  refine ⟨(800 / 3 : ℝ) * C₂, hC_pos, fun a ha r hr ρ hρ η ↦ ?_⟩
  have ha_lt := mem_ball_zero_iff.mp ha
  have h1a := one_sub_norm_sq_pos_aut ha
  have h1a_le1 : 1 - ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hφa_le : ‖φ₁ a‖ ≤ 1 / 2 := by
    dsimp only [φ₁]
    rw [norm_smul, hnorm_half]
    linarith
  have h1φa_ge : (3 / 4 : ℝ) ≤ 1 - ‖φ₁ a‖ ^ 2 := by nlinarith [norm_nonneg (φ₁ a)]
  have hrη_le : ‖r • (η : Cn 2)‖ ≤ 1 := by
    rw [norm_smul_sphere_aut hr.1 η]
    exact hr.2.le
  have hρa_mem : (ρ : ℂ) • a ∈ ball (0 : Cn 2) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.1]
    nlinarith [hρ.1, hρ.2, norm_nonneg a]
  have hρa_lt := mem_ball_zero_iff.mp hρa_mem
  have hker_pt : ∀ ξ : Metric.sphere (0 : Cn 2) 1,
      ((1 - ‖a‖ ^ 2) ^ (1 : ℝ) *
          ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), φ₁ a⟫_ℂ‖ ^ (2 * (1 : ℝ))) /
        ((1 - ‖φ₁ a‖ ^ 2) ^ (1 : ℝ) *
          ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ‖ ^ ((2 : ℕ) + 1 + (4 : ℝ)) *
          ‖1 - ⟪ρ • (ξ : Cn 2), a⟫_ℂ‖ ^ (2 * (1 : ℝ))) ≤
        (800 / 3 : ℝ) * (1 - ‖a‖ ^ 2) *
          ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ (-((2 : ℕ) : ℝ)) := fun ξ ↦ by
    have hφξ_le : ‖φ₁ (ρ • (ξ : Cn 2))‖ ≤ 1 / 2 := by
      dsimp only [φ₁]
      rw [norm_smul, hnorm_half, norm_smul_sphere_aut hρ.1 ξ]
      linarith [hρ.2]
    have hnum_le : ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), φ₁ a⟫_ℂ‖ ≤ 5 / 4 := by
      have h1 := norm_sub_le (1 : ℂ) ⟪φ₁ (ρ • (ξ : Cn 2)), φ₁ a⟫_ℂ
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (φ₁ (ρ • (ξ : Cn 2))) (φ₁ a)
      rw [norm_one] at h1
      nlinarith [norm_nonneg (φ₁ (ρ • (ξ : Cn 2))), norm_nonneg (φ₁ a)]
    have hden2_ge : (1 / 2 : ℝ) ≤ ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (φ₁ (ρ • (ξ : Cn 2))) (r • (η : Cn 2))
      rw [norm_one] at h1
      nlinarith [norm_nonneg (φ₁ (ρ • (ξ : Cn 2))), norm_nonneg (r • (η : Cn 2))]
    have hden2_pow : (1 / 128 : ℝ) ≤
        ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ‖ ^ ((2 : ℕ) + 1 + (4 : ℝ)) := by
      rw [show ((2 : ℕ) : ℝ) + 1 + 4 = (7 : ℕ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ (by norm_num) hden2_ge 7
      norm_num at this
      exact this
    have hinn_eq : ‖1 - ⟪ρ • (ξ : Cn 2), a⟫_ℂ‖ =
        ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ := by
      rw [norm_one_sub_inner_symm_aut (ρ • (ξ : Cn 2)) a, ← Complex.coe_smul,
        inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have hinn_pos : 0 < ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ :=
      norm_one_sub_inner_pos_aut hρa_lt (norm_eq_of_mem_sphere ξ).le
    rw [Real.rpow_one, Real.rpow_one, show 2 * (1 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, hinn_eq, Real.rpow_neg hinn_pos.le, Real.rpow_natCast]
    have hnum_sq : ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), φ₁ a⟫_ℂ‖ ^ 2 ≤ 25 / 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnum_le 2).trans_eq (by norm_num)
    have hden_ge : (3 / 4 : ℝ) * (1 / 128) * ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ 2 ≤
        (1 - ‖φ₁ a‖ ^ 2) *
          ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ‖ ^ ((2 : ℕ) + 1 + (4 : ℝ)) *
          ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ 2 := by
      gcongr
    have h1 := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hnum_sq h1a.le)
      (by positivity : 0 < (3 / 4 : ℝ) * (1 / 128) * ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ 2)
      hden_ge
    refine h1.trans_eq ?_
    field_simp [hinn_pos.ne']
    norm_num
  have hc_lhs : Continuous (fun ξ : Metric.sphere (0 : Cn 2) 1 ↦
      ((1 - ‖a‖ ^ 2) ^ (1 : ℝ) *
          ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), φ₁ a⟫_ℂ‖ ^ (2 * (1 : ℝ))) /
        ((1 - ‖φ₁ a‖ ^ 2) ^ (1 : ℝ) *
          ‖1 - ⟪φ₁ (ρ • (ξ : Cn 2)), r • (η : Cn 2)⟫_ℂ‖ ^ ((2 : ℕ) + 1 + (4 : ℝ)) *
          ‖1 - ⟪ρ • (ξ : Cn 2), a⟫_ℂ‖ ^ (2 * (1 : ℝ)))) := by
    have hφ_c : Continuous (fun ξ : Metric.sphere (0 : Cn 2) 1 ↦ φ₁ (ρ • (ξ : Cn 2))) :=
      (smul_sphere_cont_aut ρ).const_smul (1 / 2 : ℂ)
    have hφξ_lt : ∀ ξ : Metric.sphere (0 : Cn 2) 1, ‖φ₁ (ρ • (ξ : Cn 2))‖ < 1 := fun ξ ↦ by
      dsimp only [φ₁]
      rw [norm_smul, hnorm_half, norm_smul_sphere_aut hρ.1 ξ]
      linarith [hρ.2]
    have hξ_lt : ∀ ξ : Metric.sphere (0 : Cn 2) 1, ‖ρ • (ξ : Cn 2)‖ < 1 := fun ξ ↦ by
      rw [norm_smul_sphere_aut hρ.1 ξ]
      exact hρ.2
    have hnum := (continuous_const (y := (1 - ‖a‖ ^ 2) ^ (1 : ℝ))).mul
      (continuous_one_sub_inner_rpow_aut hφ_c (continuous_const (y := φ₁ a))
        (fun ξ ↦ norm_one_sub_inner_pos_aut (hφξ_lt ξ) (hφa_le.trans (by norm_num))) (2 * 1))
    have hden := ((continuous_const (y := (1 - ‖φ₁ a‖ ^ 2) ^ (1 : ℝ))).mul
      (continuous_one_sub_inner_rpow_aut hφ_c (continuous_const (y := r • (η : Cn 2)))
        (fun ξ ↦ norm_one_sub_inner_pos_aut (hφξ_lt ξ) hrη_le) ((2 : ℕ) + 1 + 4))).mul
      (continuous_one_sub_inner_rpow_aut (smul_sphere_cont_aut ρ) (continuous_const (y := a))
        (fun ξ ↦ norm_one_sub_inner_pos_aut (hξ_lt ξ) ha_lt.le) (2 * 1))
    exact hnum.div hden fun ξ ↦ by
      have : 0 < 1 - ‖φ₁ a‖ ^ 2 := by linarith
      have := norm_one_sub_inner_pos_aut (hφξ_lt ξ) hrη_le
      have := norm_one_sub_inner_pos_aut (hξ_lt ξ) ha_lt.le
      positivity
  have hc_rhs : Continuous (fun ξ : Metric.sphere (0 : Cn 2) 1 ↦
      (800 / 3 : ℝ) * (1 - ‖a‖ ^ 2) *
        ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ (-((2 : ℕ) : ℝ))) :=
    continuous_const.mul (continuous_one_sub_inner_rpow_aut continuous_const
      continuous_subtype_val (fun ξ ↦ norm_one_sub_inner_pos_aut hρa_lt
        (norm_eq_of_mem_sphere ξ).le) (-((2 : ℕ) : ℝ)))
  have hint_le := (integral_mono (sphere_int_cont_aut hc_lhs) (sphere_int_cont_aut hc_rhs)
    hker_pt).trans_eq (integral_const_mul _ _)
  have hfr := (hFR ((ρ : ℂ) • a) hρa_mem).2
  have hnorm_ρa : ‖(ρ : ℂ) • a‖ ^ 2 = ρ ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.1, mul_pow]
  rw [hnorm_ρa] at hfr
  set u : ℝ := 1 - ‖a‖ ^ 2
  have hu_le : u ≤ 1 - ρ ^ 2 * ‖a‖ ^ 2 := by
    dsimp [u]
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    nlinarith [sq_nonneg ‖a‖]
  have hlog_le : Real.log (Real.exp 1 / (1 - ρ ^ 2 * ‖a‖ ^ 2)) ≤ Real.log (Real.exp 1 / u) :=
    Real.log_le_log (div_pos (Real.exp_pos 1) (lt_of_lt_of_le h1a hu_le))
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le h1a hu_le)
  have hu_log : u * Real.log (Real.exp 1 / u) ≤ 1 := by
    rw [Real.log_div (Real.exp_pos 1).ne' h1a.ne', Real.log_exp, sub_eq_add_neg, ← Real.log_inv]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a)
    calc u * (1 + Real.log u⁻¹) ≤ u * (1 + (u⁻¹ - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1a.le
      _ = u * u⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ h1a.ne'
  have h1rρ_pos : 0 < 1 - r * ρ := by nlinarith [hr.1, hr.2, hρ.1, hρ.2]
  have h1rρ_le1 : 1 - r * ρ ≤ 1 := by nlinarith [hr.1, hr.2, hρ.1]
  have hpow_ge1 : 1 ≤ 1 / (1 - r * ρ) ^ ((4 : ℝ) + 1) :=
    (one_le_div (Real.rpow_pos_of_pos h1rρ_pos _)).mpr (Real.rpow_le_one h1rρ_pos.le h1rρ_le1
      (by norm_num))
  have h_all : (800 / 3 : ℝ) * u *
        ∫ ξ, ‖1 - ⟪(ρ : ℂ) • a, (ξ : Cn 2)⟫_ℂ‖ ^ (-((2 : ℕ) : ℝ))
          ∂(Complex.unitSphereMeasure 2) ≤ (800 / 3 : ℝ) * C₂ := by
    calc _ ≤ (800 / 3 : ℝ) * u * (C₂ * Real.log (Real.exp 1 / (1 - ρ ^ 2 * ‖a‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hfr (by positivity)
      _ ≤ (800 / 3 : ℝ) * u * (C₂ * Real.log (Real.exp 1 / u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hC₂.le) (by positivity)
      _ = (800 / 3 : ℝ) * C₂ * (u * Real.log (Real.exp 1 / u)) := by ring
      _ ≤ (800 / 3 : ℝ) * C₂ * 1 := mul_le_mul_of_nonneg_left hu_log hC_pos.le
      _ = _ := mul_one _
  exact (hint_le.trans h_all).trans ((le_mul_of_one_le_right hC_pos.le hpow_ge1).trans_eq
    (by ring))

private lemma ballAutomorphism_half_not_compactBoundary :
    let a₀ : Cn 2 := (1 / 2 : ℂ) • EuclideanSpace.single 0 1
    ¬ CompactBoundaryCondition (Complex.ballAutomorphism a₀) := by
  intro a₀ hcb
  obtain ⟨r, hr, hbd⟩ := (compactBoundaryCondition_iff.mp hcb) (1 / 4) (by norm_num)
  set t : ℝ := (r + 1) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [hr.1]
  have ht_lt : t < 1 := by dsimp [t]; linarith [hr.2]
  have ht_gt : r < t := by dsimp [t]; linarith [hr.2]
  have ha₀_norm : ‖a₀‖ = 1 / 2 := by
    dsimp [a₀]
    rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat, PiLp.norm_single, norm_one,
      mul_one]
  set w : Cn 2 := (t : ℂ) • EuclideanSpace.single 0 1
  have hw_norm : ‖w‖ = t := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, PiLp.norm_single, norm_one, mul_one]
  have hw_ball : w ∈ ball (0 : Cn 2) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    exact ht_lt
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_aut hw_ball
  have hratio := hbd w hw_ball (hw_norm ▸ ht_gt)
  have ha₀_lt : ‖a₀‖ < 1 := by linarith
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have h_e0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hinn_e0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h_e0]
    norm_num
  have hconj_half : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have hinn : ⟪a₀, w⟫_ℂ = ((t / 2 : ℝ) : ℂ) := by
    dsimp [a₀, w]
    rw [← Complex.coe_smul t, inner_smul_left, inner_smul_right, hinn_e0, hconj_half]
    push_cast
    ring
  have hden_gt : (1 / 2 : ℝ) < ‖1 - ⟪a₀, w⟫_ℂ‖ := by
    rw [hinn, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have h_eq_ratio : (1 - ‖w‖ ^ 2) / (1 - ‖Complex.ballAutomorphism a₀ w‖ ^ 2) =
      ‖1 - ⟪a₀, w⟫_ℂ‖ ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) := by
    rw [Complex.one_sub_norm_sq_ballAutomorphism ha₀_lt hw_lt, ha₀_norm]
    have hden_ne : ‖1 - ⟪a₀, w⟫_ℂ‖ ≠ 0 := by linarith
    field_simp [h1w.ne', hden_ne]
  rw [h_eq_ratio] at hratio
  norm_num at hratio
  have hsq : (1 / 4 : ℝ) < ‖1 - ⟪a₀, w⟫_ℂ‖ ^ 2 := by nlinarith
  linarith

/-- Joint non-vacuity and boundary sharpness check on `B_2` covering all six parts of
Theorem 3.1 (`(1)`–`(6)`), exercising both the `p > 1` (`p = 2`) and `0 < p ≤ 1` (`p = 1/2`)
parameter regimes alongside a biholomorphic automorphism `φ₀` that is bounded yet violates the
compactness boundary condition `(3.1)`. -/
theorem theorem_3_1_nonvacuity_joint :
    let a₀ : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 0 1
    let φ₀ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := Complex.ballAutomorphism a₀
    let φ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ (1 / 2 : ℂ) • z
    Complex.IsBiholomorphicOn φ₀ (ball 0 1) (ball 0 1) ∧
      IsBoundedCompOpOnHpqs 2 1 1 φ₀ ∧
      ¬ CompactBoundaryCondition φ₀ ∧
      IsHolomorphicSelfMap φ₁ ∧
      HpqsKernelCondition 1 4 φ₁ ∧
      IsBoundedCompOpOnHpqs 2 1 1 φ₁ ∧
      IsCompactCompOpOnHpqs 2 1 1 φ₁ ∧
      CompactBoundaryCondition φ₁ ∧
      (IsCompactCompOpOnHpqs 2 1 1 φ₁ ↔ CompactBoundaryCondition φ₁) ∧
      IsBoundedCompOpOnHpqs (1 / 2) 1 1 φ₁ ∧
      IsCompactCompOpOnHpqs (1 / 2) 1 1 φ₁ ∧
      (IsCompactCompOpOnHpqs (1 / 2) 1 1 φ₁ ↔ CompactBoundaryCondition φ₁) := by
  intro a₀ φ₀ φ₁
  have ha₀ : a₀ ∈ ball (0 : Cn 2) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [a₀]
    rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_ofNat, PiLp.norm_single, norm_one,
      mul_one]
    norm_num
  have hφ₀_bihol : Complex.IsBiholomorphicOn φ₀ (ball 0 1) (ball 0 1) :=
    Complex.isBiholomorphicOn_ballAutomorphism ha₀
  have hbdd₀ : IsBoundedCompOpOnHpqs 2 1 1 φ₀ :=
    theorem_3_1_part1 (by norm_num) (by norm_num) (by norm_num) hφ₀_bihol
  have _ := theorem_3_1_part4 (n := 2) (p := 2) (q := 1) (s := 1) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbdd₀
  have hncb₀ : ¬ CompactBoundaryCondition φ₀ := ballAutomorphism_half_not_compactBoundary
  obtain ⟨hφ₁, hsup₁, _⟩ := halfContraction_selfMap
  have hker₁ : HpqsKernelCondition (n := 2) 1 4 φ₁ := halfContraction_hpqsKernelCondition
  have hbdd_gt : IsBoundedCompOpOnHpqs 2 1 1 φ₁ :=
    theorem_3_1_part5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ hker₁
  have hcomp_gt : IsCompactCompOpOnHpqs 2 1 1 φ₁ :=
    theorem_3_1_part3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ (by linarith)
  have hcb₁ : CompactBoundaryCondition φ₁ :=
    theorem_3_1_part2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ hcomp_gt
  have hequiv_gt : IsCompactCompOpOnHpqs 2 1 1 φ₁ ↔ CompactBoundaryCondition φ₁ :=
    theorem_3_1_part6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ hker₁
  have hbdd_le : IsBoundedCompOpOnHpqs (1 / 2) 1 1 φ₁ :=
    theorem_3_1_part5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ hker₁
  have hcomp_le : IsCompactCompOpOnHpqs (1 / 2) 1 1 φ₁ :=
    theorem_3_1_part3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ (by linarith)
  have hequiv_le : IsCompactCompOpOnHpqs (1 / 2) 1 1 φ₁ ↔ CompactBoundaryCondition φ₁ :=
    theorem_3_1_part6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hφ₁ hker₁
  exact ⟨hφ₀_bihol, hbdd₀, hncb₀, hφ₁, hker₁, hbdd_gt, hcomp_gt, hcb₁, hequiv_gt,
    hbdd_le, hcomp_le, hequiv_le⟩

end NonVacuityChecks

end Papers.arxiv_2505_08661
