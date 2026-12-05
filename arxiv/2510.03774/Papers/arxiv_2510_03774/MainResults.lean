module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changchi Huang, Jigen Peng, Yuchao Tang,
   "Hölder property of the resolvent of a monotone operator in Banach spaces",
   arXiv:2510.03774v1, https://arxiv.org/abs/2510.03774. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_03774.Errata
public import Papers.arxiv_2510_03774.Preliminaries

import PaperLib.Analysis.NormedSpace.DualityMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Main Theorems of `arxiv-2510.03774` (Theorems 3.2, 3.3, 3.4, Remarks, and Witnesses)

Formalizes Section 3 ("Main results") of Changchi Huang, Jigen Peng, and Yuchao Tang,
*"Hölder property of the resolvent of a monotone operator in Banach spaces"* (`arXiv:2510.03774v1`).

## Main declarations

* `Papers.arxiv_2510_03774.dualityMap_holder_of_pUniformlySmooth` (Theorem 3.2):
  quantitative Hölder estimate
  `‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q)`
  in $q$-uniformly smooth spaces (`1 < q ≤ 2`), together with global Lipschitz continuity
  `dualityMap_lipschitz_of_two_uniformlySmooth` when `q = 2` (Theorem 3.2 and Remark 3.1).
* `Papers.arxiv_2510_03774.dualityMap_lipschitzWith_one_iff_innerProductSpaceable` (Remark 3.1):
  Kim–Xu characterization showing that a smooth real normed space satisfies the parallelogram law
  (hence is pre-Hilbert, and Hilbert when complete) iff `dualityMap ℝ` is $1$-Lipschitz.
* `Papers.arxiv_2510_03774.firmlyNonexpansiveType_norm_sub_le_dualityMap_sub`
  (Eq. (1.4)): Lipschitz-type comparison
  `(1 / μ) * ‖T x - T y‖ ≤ ‖dualityMap ℝ x - dualityMap ℝ y‖` (`μ ≥ 2`) on `C`.
* `Papers.arxiv_2510_03774.firmlyNonexpansiveType_holder_on_closedBall` (Theorem 3.3):
  bounded-ball Hölder continuity of exponent `q - 1` on `C ∩ closedBall 0 R` for mappings of
  firmly nonexpansive type in $2$-uniformly convex and $q$-uniformly smooth normed spaces
  (`1 < q ≤ 2`), together with global Lipschitz continuity `firmlyNonexpansiveType_lipschitzOn_two`
  at `q = 2` (Remark 3.2).
* `Papers.arxiv_2510_03774.dualResolvent_holder_on_closedBall` (Theorem 3.4):
  bounded-ball Hölder continuity of exponent `q - 1` on `C ∩ closedBall 0 R` for the Banach-space
  resolvent `dualResolvent A r` ($r > 0$) of a monotone operator satisfying
  `effectiveDomain A ⊆ C ⊆ J⁻¹ ran (J + rA)` for all `r > 0`, together with global Lipschitz
  continuity `dualResolvent_lipschitzOn_two` at `q = 2` (Remark 3.2).
* `Papers.arxiv_2510_03774.exists_infiniteDimensional_joint_main_thm2_witness`:
  infinite-dimensional intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2` verifying
  joint satisfiability of all hypotheses of Theorems 3.3 and 3.4 on a proper closed convex
  subset.

## Source correspondence

* Compiled TeX file `Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex`:
  - Eq. (3.4) (lines 222–232): private helper `norm_unit_sub_unit_le_max`.
  - Theorem 3.2 (lines 212–242) and Remark 3.1 (lines 243–245):
    `dualityMap_holder_of_pUniformlySmooth`, `dualityMap_lipschitz_of_two_uniformlySmooth`,
    `dualityMap_lipschitzWith_one_iff_innerProductSpaceable`.
  - Eq. (1.4) (lines 91–95, 278–290):
    `firmlyNonexpansiveType_norm_sub_le_dualityMap_sub`.
  - Theorem 3.3 (lines 266–297) and Remark 3.2 (lines 310–312):
    `firmlyNonexpansiveType_holder_on_closedBall`, `firmlyNonexpansiveType_lipschitzOn_two`.
  - Theorem 3.4 (lines 303–308) and Remark 3.2 (lines 310–312):
    `dualResolvent_holder_on_closedBall`, `dualResolvent_lipschitzOn_two`.
-/

public section

namespace Papers.arxiv_2510_03774

open MonotoneOperator NormedSpace Set
open scoped InnerProductSpace NNReal

section DualityMapMain

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hmul : ‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y) = (x - y) + ((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul, sub_mul, sub_smul,
      mul_inv_cancel₀ hy.ne', one_smul]
    abel
  have hnorm : ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ + |‖y‖ - ‖x‖| := by
    calc
      ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ = ‖‖x‖ • (‖x‖⁻¹ • x - ‖y‖⁻¹ • y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hx.le]
      _ = ‖(x - y) + ((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖ := by rw [hmul]
      _ ≤ ‖x - y‖ + ‖((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖ := norm_add_le _ _
      _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hy), mul_assoc,
          inv_mul_cancel₀ hy.ne', mul_one]
  have hle2 : ‖x - y‖ + |‖y‖ - ‖x‖| ≤ 2 * ‖x - y‖ := by
    rw [abs_sub_comm]
    linarith [abs_norm_sub_norm_le x y]
  exact (le_div_iff₀' hx).mpr (hnorm.trans hle2)

private lemma norm_unit_sub_unit_le_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / max ‖x‖ ‖y‖ := by
  rcases le_total ‖y‖ ‖x‖ with hxy | hyx
  · rw [max_eq_left hxy]
    exact norm_unit_sub_unit_le hx hy
  · rw [max_eq_right hyx, norm_sub_rev (‖x‖⁻¹ • x), norm_sub_rev x y]
    exact norm_unit_sub_unit_le hy hx

/-- In a uniformly smooth real normed space whose modulus of smoothness satisfies
`modulusOfSmoothness E τ ≤ K * τ ^ q` (`τ > 0`, `1 < q ≤ 2`), there exists `M > 0`
(explicitly `2 ^ (2 * q) * K + 2 ^ (2 - q)`) such that
`‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q)`
for all `x, y : E`. -/
theorem dualityMap_holder_of_pUniformlySmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsUniformlySmooth E] {q K : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hmod : ∀ τ : ℝ, 0 < τ → modulusOfSmoothness E τ ≤ K * τ ^ q) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : E,
      ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤
        M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
  have hK : 0 ≤ K := by
    have h1 := hmod 1 zero_lt_one
    rw [Real.one_rpow, mul_one] at h1
    exact (modulusOfSmoothness_nonneg E 1).trans h1
  let M : ℝ := 2 ^ (2 * q) * K + 2 ^ (2 - q)
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun x y ↦ ?_⟩
  have hq1_nonneg : 0 ≤ q - 1 := by linarith
  have h2q_nonneg : 0 ≤ 2 - q := by linarith
  have h1_le_2q : (1 : ℝ) ≤ 2 ^ (2 - q) :=
    Real.one_le_rpow (by norm_num) h2q_nonneg
  have h1_le_M : 1 ≤ M := by
    have : 0 ≤ 2 ^ (2 * q) * K := by positivity
    linarith
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, norm_zero]
    positivity
  · rcases eq_or_ne x 0 with rfl | hx
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Ne.symm hxy)
      rw [dualityMap_zero, zero_sub, norm_neg, norm_dualityMap, zero_sub, norm_neg,
        norm_zero, max_eq_right hy_pos.le]
      have hpow_eq : ‖y‖ ^ (q - 1) * ‖y‖ ^ (2 - q) = ‖y‖ := by
        rw [← Real.rpow_add hy_pos (q - 1) (2 - q)]
        ring_nf
        exact Real.rpow_one ‖y‖
      calc
        ‖y‖ = 1 * (‖y‖ ^ (q - 1) * ‖y‖ ^ (2 - q)) := by rw [hpow_eq, one_mul]
        _ ≤ M * (‖y‖ ^ (q - 1) * ‖y‖ ^ (2 - q)) :=
          mul_le_mul_of_nonneg_right h1_le_M (by positivity)
        _ = M * ‖y‖ ^ (q - 1) * ‖y‖ ^ (2 - q) := by ring
    · rcases eq_or_ne y 0 with rfl | hy
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [dualityMap_zero, sub_zero, norm_dualityMap, sub_zero, norm_zero,
          max_eq_left hx_pos.le]
        have hpow_eq : ‖x‖ ^ (q - 1) * ‖x‖ ^ (2 - q) = ‖x‖ := by
          rw [← Real.rpow_add hx_pos (q - 1) (2 - q)]
          ring_nf
          exact Real.rpow_one ‖x‖
        calc
          ‖x‖ = 1 * (‖x‖ ^ (q - 1) * ‖x‖ ^ (2 - q)) := by rw [hpow_eq, one_mul]
          _ ≤ M * (‖x‖ ^ (q - 1) * ‖x‖ ^ (2 - q)) :=
            mul_le_mul_of_nonneg_right h1_le_M (by positivity)
          _ = M * ‖x‖ ^ (q - 1) * ‖x‖ ^ (2 - q) := by ring
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hmax_pos : 0 < max ‖x‖ ‖y‖ := lt_max_of_lt_left hx_pos
        have hdiff_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hterm2 : |‖x‖ - ‖y‖| ≤ 2 ^ (2 - q) * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
          have h1 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
          have h2 : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
            calc
              ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
              _ = 2 * max ‖x‖ ‖y‖ := by ring
          have h3 : ‖x - y‖ ^ (2 - q) ≤ (2 * max ‖x‖ ‖y‖) ^ (2 - q) :=
            Real.rpow_le_rpow hdiff_pos.le h2 h2q_nonneg
          have h4 : (2 * max ‖x‖ ‖y‖) ^ (2 - q) = 2 ^ (2 - q) * (max ‖x‖ ‖y‖) ^ (2 - q) :=
            Real.mul_rpow (by norm_num) hmax_pos.le
          have hpow_eq : ‖x - y‖ ^ (q - 1) * ‖x - y‖ ^ (2 - q) = ‖x - y‖ := by
            rw [← Real.rpow_add hdiff_pos (q - 1) (2 - q)]
            ring_nf
            exact Real.rpow_one ‖x - y‖
          calc
            |‖x‖ - ‖y‖| ≤ ‖x - y‖ := h1
            _ = ‖x - y‖ ^ (q - 1) * ‖x - y‖ ^ (2 - q) := hpow_eq.symm
            _ ≤ ‖x - y‖ ^ (q - 1) * (2 ^ (2 - q) * (max ‖x‖ ‖y‖) ^ (2 - q)) := by
              rw [← h4]
              exact mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 2 ^ (2 - q) * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by ring
        by_cases hdir : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y
        · have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
            rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
          have hy_eq : y = ‖y‖ • (‖y‖⁻¹ • y) := by
            rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
          have hJx : dualityMap ℝ x = ‖x‖ • dualityMap ℝ (‖x‖⁻¹ • x) := by
            conv_lhs => rw [hx_eq]
            rw [dualityMap_smul, star_trivial]
          have hJy : dualityMap ℝ y = ‖y‖ • dualityMap ℝ (‖y‖⁻¹ • y) := by
            conv_lhs => rw [hy_eq]
            rw [dualityMap_smul, star_trivial]
          have hJ_diff : dualityMap ℝ x - dualityMap ℝ y =
              (‖x‖ - ‖y‖) • dualityMap ℝ (‖x‖⁻¹ • x) := by
            rw [hJx, hJy, hdir, sub_smul]
          have hunit_norm : ‖dualityMap ℝ (‖x‖⁻¹ • x)‖ = 1 := by
            rw [norm_dualityMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']
          have hnorm_eq : ‖dualityMap ℝ x - dualityMap ℝ y‖ = |‖x‖ - ‖y‖| := by
            rw [hJ_diff, norm_smul, Real.norm_eq_abs, hunit_norm, mul_one]
          rw [hnorm_eq]
          have hle_M : 2 ^ (2 - q) * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) ≤
              M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
            have h2qM : 2 ^ (2 - q) ≤ M := by
              have : 0 ≤ 2 ^ (2 * q) * K := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2qM (by positivity)) (by positivity)
          exact hterm2.trans hle_M
        · have hne_bound := keylem_1_general hx hy hdir
          set s : ℝ := ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
          have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hdir)
          have hmod_s : modulusOfSmoothness E (2 * s) ≤ K * (2 * s) ^ q :=
            hmod (2 * s) (mul_pos two_pos hs_pos)
          have hs_q : (2 * s) ^ q / s = 2 ^ q * s ^ (q - 1) := by
            rw [Real.mul_rpow (by norm_num) hs_pos.le]
            have hdiv : s ^ q / s = s ^ (q - 1) := by
              have hsq : s ^ q = s ^ (q - 1) * s := by
                calc
                  s ^ q = s ^ ((q - 1) + 1) := by ring_nf
                  _ = s ^ (q - 1) * s ^ (1 : ℝ) := Real.rpow_add hs_pos (q - 1) 1
                  _ = s ^ (q - 1) * s := by rw [Real.rpow_one]
              rw [hsq, mul_div_cancel_right₀ _ hs_pos.ne']
            calc
              2 ^ q * s ^ q / s = 2 ^ q * (s ^ q / s) := by ring
              _ = 2 ^ q * s ^ (q - 1) := by rw [hdiv]
          have hs_le : s ≤ 2 * ‖x - y‖ / max ‖x‖ ‖y‖ := norm_unit_sub_unit_le_max hx_pos hy_pos
          have hs_rpow : s ^ (q - 1) ≤ (2 * ‖x - y‖ / max ‖x‖ ‖y‖) ^ (q - 1) :=
            Real.rpow_le_rpow hs_pos.le hs_le hq1_nonneg
          have hs_expand : (2 * ‖x - y‖ / max ‖x‖ ‖y‖) ^ (q - 1) =
              2 ^ (q - 1) * ‖x - y‖ ^ (q - 1) / (max ‖x‖ ‖y‖) ^ (q - 1) := by
            rw [Real.div_rpow (by positivity) hmax_pos.le,
              Real.mul_rpow (by norm_num) (norm_nonneg _)]
          have h2_pow : (2 : ℝ) * (2 ^ q * 2 ^ (q - 1)) = 2 ^ (2 * q) := by
            nth_rw 1 [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1
            ring
          have hmax_pow : max ‖x‖ ‖y‖ / (max ‖x‖ ‖y‖) ^ (q - 1) = (max ‖x‖ ‖y‖) ^ (2 - q) := by
            have h1 : max ‖x‖ ‖y‖ = (max ‖x‖ ‖y‖) ^ (2 - q) * (max ‖x‖ ‖y‖) ^ (q - 1) := by
              rw [← Real.rpow_add hmax_pos (2 - q) (q - 1)]
              ring_nf
              exact (Real.rpow_one _).symm
            conv_lhs => arg 1; rw [h1]
            rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hmax_pos _).ne']
          have hterm1 : 2 * min ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * s) / s ≤
              2 ^ (2 * q) * K * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
            calc
              2 * min ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * s) / s
                  ≤ 2 * max ‖x‖ ‖y‖ * (K * (2 * s) ^ q) / s := by
                    gcongr
                    · exact modulusOfSmoothness_nonneg E _
                    · exact min_le_max
              _ = 2 * max ‖x‖ ‖y‖ * K * ((2 * s) ^ q / s) := by ring
              _ = 2 * max ‖x‖ ‖y‖ * K * (2 ^ q * s ^ (q - 1)) := by rw [hs_q]
              _ ≤ 2 * max ‖x‖ ‖y‖ * K *
                    (2 ^ q * (2 ^ (q - 1) * ‖x - y‖ ^ (q - 1) / (max ‖x‖ ‖y‖) ^ (q - 1))) := by
                    rw [← hs_expand]
                    gcongr
              _ = (2 * (2 ^ q * 2 ^ (q - 1))) * K * ‖x - y‖ ^ (q - 1) *
                    (max ‖x‖ ‖y‖ / (max ‖x‖ ‖y‖) ^ (q - 1)) := by ring
              _ = 2 ^ (2 * q) * K * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
                    rw [h2_pow, hmax_pow]
          have hcomb :
              2 * min ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * s) / s + |‖x‖ - ‖y‖| ≤
                M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) := by
            have hadd := add_le_add hterm1 hterm2
            dsimp [M]
            linarith
          exact hne_bound.trans hcomb

/-- In a $2$-uniformly smooth real normed space `E`, the normalized duality mapping `dualityMap ℝ`
is globally Lipschitz continuous. -/
theorem dualityMap_lipschitz_of_two_uniformlySmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hus : IsPUniformlySmooth E 2) :
    ∃ L : ℝ≥0, LipschitzWith L
      (@dualityMap ℝ E _ _ _ _ _ (hus.isUniformlySmooth one_lt_two).toIsSmoothNorm) := by
  let _ : IsUniformlySmooth E := hus.isUniformlySmooth one_lt_two
  obtain ⟨K, hK⟩ := isPUniformlySmooth_iff.mp hus
  obtain ⟨M, hM, hbound⟩ := dualityMap_holder_of_pUniformlySmooth (E := E) one_lt_two le_rfl
    (isPUniformlySmoothWith_iff.mp hK).2
  refine ⟨⟨M, hM.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have h22 : (2 : ℝ) - 2 = 0 := by norm_num
  have hb := hbound x y
  rw [h21, h22, Real.rpow_one, Real.rpow_zero, mul_one] at hb
  rw [dist_eq_norm, dist_eq_norm]
  exact hb

/-- A smooth real normed space `E` has a $1$-Lipschitz normalized duality mapping `dualityMap ℝ`
if and only if its norm satisfies the parallelogram law (`InnerProductSpaceable E`, hence `E`
admits an inner product inducing its norm and is a Hilbert space when complete). -/
theorem dualityMap_lipschitzWith_one_iff_innerProductSpaceable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E] :
    LipschitzWith 1 (dualityMap (E := E) ℝ) ↔ InnerProductSpaceable E := by
  constructor
  · intro hL
    have hbreg : ∀ a b : E, bregmanDist 2 a b ≤ 1 / 2 * ‖a - b‖ ^ 2 := by
      intro a b
      let φ : ℝ → ℝ := fun t ↦ bregmanDist 2 (b + t • (a - b)) b - 1 / 2 * t ^ 2 * ‖a - b‖ ^ 2
      let φ' : ℝ → ℝ := fun t ↦
        (dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b) (a - b) - t * ‖a - b‖ ^ 2
      have hcont : ContinuousOn φ (Set.Icc 0 1) := by
        have h1 : Continuous fun t : ℝ ↦ bregmanDist 2 (b + t • (a - b)) b :=
          (continuous_bregmanDist_left one_lt_two b).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        have h2 : Continuous fun t : ℝ ↦ 1 / 2 * t ^ 2 * ‖a - b‖ ^ 2 := by fun_prop
        exact (h1.sub h2).continuousOn
      have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
          HasDerivWithinAt φ (φ' t) (interior (Set.Icc (0 : ℝ) 1)) t := by
        intro t _
        have h0 := hasDerivAt_bregmanDist_left_add_smul (E := E) one_lt_two
          (b + t • (a - b)) b (a - b)
        have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have h0' :
            HasDerivAt (fun s : ℝ ↦ bregmanDist 2 ((b + t • (a - b)) + s • (a - b)) b)
              ((dualityMapP 2 (b + t • (a - b)) - dualityMapP 2 b) (a - b)) (t - t) := by
          simpa [sub_self] using h0
        have hshift := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0' hsub
        have hfun1 : ((fun s : ℝ ↦ bregmanDist 2 ((b + t • (a - b)) + s • (a - b)) b) ∘
              fun s : ℝ ↦ s - t) =
            fun s : ℝ ↦ bregmanDist 2 (b + s • (a - b)) b := by
          ext s
          simp only [Function.comp_apply]
          congr 1
          rw [sub_smul]
          abel
        rw [hfun1, mul_one, dualityMapP_two, dualityMapP_two] at hshift
        have hpow : HasDerivAt (fun s : ℝ ↦ 1 / 2 * s ^ 2 * ‖a - b‖ ^ 2) (t * ‖a - b‖ ^ 2) t := by
          have hsq := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (‖a - b‖ ^ 2)
          convert hsq using 1
          ring
        exact (hshift.sub hpow).hasDerivWithinAt
      have hnonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), φ' t ≤ 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have hpair : (dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b) (a - b) ≤
            ‖dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b‖ * ‖a - b‖ :=
          (le_abs_self _).trans
            ((dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b).le_opNorm (a - b))
        have hdist : ‖dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b‖ ≤ t * ‖a - b‖ := by
          have hl := hL.dist_le_mul (b + t • (a - b)) b
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg ht.1.le] at hl
          exact hl
        have hmul := mul_le_mul_of_nonneg_right hdist (norm_nonneg (a - b))
        have hle : (dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b) (a - b) ≤ t * ‖a - b‖ ^ 2 := by
          calc
            (dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b) (a - b)
                ≤ ‖dualityMap ℝ (b + t • (a - b)) - dualityMap ℝ b‖ * ‖a - b‖ := hpair
            _ ≤ (t * ‖a - b‖) * ‖a - b‖ := hmul
            _ = t * ‖a - b‖ ^ 2 := by ring
        dsimp [φ']
        linarith
      have hanti :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hcont hderiv hnonpos
      have h10 := hanti (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
      have hφ0 : φ 0 = 0 := by
        dsimp [φ]
        rw [zero_smul, add_zero, bregmanDist_self]
        norm_num
      have hφ1 : φ 1 = bregmanDist 2 a b - 1 / 2 * ‖a - b‖ ^ 2 := by
        dsimp [φ]
        rw [one_smul, add_sub_cancel, one_pow, mul_one]
      linarith
    have hlower : ∀ u v : E, 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 := by
      intro u v
      let m : E := (1 / 2 : ℝ) • (u + v)
      have hum : u - m = (1 / 2 : ℝ) • (u - v) := by
        dsimp [m]; rw [smul_add, smul_sub]; module
      have hvm : v - m = -(1 / 2 : ℝ) • (u - v) := by
        dsimp [m]; rw [smul_add, smul_sub]; module
      have hsum_vec : (u - m) + (v - m) = 0 := by rw [hum, hvm]; module
      have hnorm_um_sq : ‖u - m‖ ^ 2 = 1 / 4 * ‖u - v‖ ^ 2 := by
        rw [hum, norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      have hnorm_vm_sq : ‖v - m‖ ^ 2 = 1 / 4 * ‖u - v‖ ^ 2 := by
        rw [hvm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
        ring
      have hnorm_m_sq : ‖m‖ ^ 2 = 1 / 4 * ‖u + v‖ ^ 2 := by
        dsimp [m]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      have hbu := hbreg u m
      have hbv := hbreg v m
      rw [bregmanDist_def, dualityMapP_two, Real.rpow_two, Real.rpow_two] at hbu hbv
      have hadd := add_le_add hbu hbv
      have hlin : (dualityMap ℝ m) (u - m) + (dualityMap ℝ m) (v - m) = 0 := by
        rw [← map_add, hsum_vec, map_zero]
      rw [hnorm_um_sq, hnorm_vm_sq, hnorm_m_sq] at hadd
      linarith
    refine ⟨fun x y ↦ ?_⟩
    have h1 := hlower x y
    have h2 := hlower ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x - y))
    have hsum_xy : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by module
    have hsub_xy : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x - y) = y := by module
    have hnx : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = 1 / 4 * ‖x + y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hny : ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 = 1 / 4 * ‖x - y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hsum_xy, hsub_xy, hnx, hny] at h2
    have hsq : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by linarith
    simpa [sq] using hsq
  · intro hpar
    let _ : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar.parallelogram_identity
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hJ : ∀ z : E, dualityMap ℝ z = InnerProductSpace.toDualMap ℝ E z := fun z ↦ by
      rw [← dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDualMap]
    rw [hJ, hJ, ← map_sub, (InnerProductSpace.toDualMap ℝ E).norm_map]

end DualityMapMain

section FirmlyNonexpansiveAndResolvent

/-- In a smooth $2$-uniformly convex real normed space, every mapping `T` of firmly nonexpansive
type on `C` satisfies `(1 / μ) * ‖T x - T y‖ ≤ ‖dualityMap ℝ x - dualityMap ℝ y‖` on `C` for
some constant `μ ≥ 2`. -/
theorem firmlyNonexpansiveType_norm_sub_le_dualityMap_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] (huc : IsQUniformlyConvex E 2) {C : Set E} {T : E → E}
    (hT : IsFirmlyNonexpansiveType C T) :
    ∃ μ : ℝ, 2 ≤ μ ∧ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
      (1 / μ) * ‖T x - T y‖ ≤ ‖dualityMap ℝ x - dualityMap ℝ y‖ := by
  obtain ⟨μ, hμ2, hmono⟩ := exists_two_le_mul_norm_sub_sq_le_dualityMap huc
  refine ⟨μ, hμ2, fun x hx y hy ↦ ?_⟩
  by_cases heq : T x = T y
  · rw [heq, sub_self, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖T x - T y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have h1 := hmono (T x) (T y)
    have h2 := isFirmlyNonexpansiveType_iff.mp hT hx hy
    have h3 : (dualityMap ℝ x - dualityMap ℝ y) (T x - T y) ≤
        ‖dualityMap ℝ x - dualityMap ℝ y‖ * ‖T x - T y‖ :=
      (le_abs_self _).trans ((dualityMap ℝ x - dualityMap ℝ y).le_opNorm _)
    have hsq : ((1 / μ) * ‖T x - T y‖) * ‖T x - T y‖ ≤
        ‖dualityMap ℝ x - dualityMap ℝ y‖ * ‖T x - T y‖ := by
      calc
        ((1 / μ) * ‖T x - T y‖) * ‖T x - T y‖
            = (1 / μ) * ‖T x - T y‖ ^ 2 := by ring
        _ ≤ (dualityMap ℝ (T x) - dualityMap ℝ (T y)) (T x - T y) := h1
        _ ≤ (dualityMap ℝ x - dualityMap ℝ y) (T x - T y) := h2
        _ ≤ ‖dualityMap ℝ x - dualityMap ℝ y‖ * ‖T x - T y‖ := h3
    exact le_of_mul_le_mul_right hsq hpos

/-- Let `E` be a $q$-uniformly smooth (`1 < q ≤ 2`) and $2$-uniformly convex real normed space,
let `C : Set E`, and let `T : E → E` be of firmly nonexpansive type on `C`. Then for every
`R > 0`, there exists `L > 0` such that `‖T x - T y‖ ≤ L * ‖x - y‖ ^ (q - 1)` for all `x, y ∈ C`
with `‖x‖ ≤ R` and `‖y‖ ≤ R`. -/
theorem firmlyNonexpansiveType_holder_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hus : IsPUniformlySmooth E q) (huc : IsQUniformlyConvex E 2) {C : Set E} {T : E → E}
    (hT : @IsFirmlyNonexpansiveType E _ _ (hus.isUniformlySmooth hq1).toIsSmoothNorm C T)
    {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖T x - T y‖ ≤ L * ‖x - y‖ ^ (q - 1) := by
  let _ : IsUniformlySmooth E := hus.isUniformlySmooth hq1
  obtain ⟨μ, hμ2, hlin⟩ := firmlyNonexpansiveType_norm_sub_le_dualityMap_sub huc hT
  obtain ⟨K, hK⟩ := isPUniformlySmooth_iff.mp hus
  obtain ⟨M, hM, hJ⟩ := dualityMap_holder_of_pUniformlySmooth (E := E) hq1 hq2
    (isPUniformlySmoothWith_iff.mp hK).2
  have hμ_pos : 0 < μ := by linarith
  let L : ℝ := μ * M * R ^ (2 - q)
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, fun x hx y hy hxR hyR ↦ ?_⟩
  have hmax : max ‖x‖ ‖y‖ ≤ R := max_le hxR hyR
  have hmax_pow : (max ‖x‖ ‖y‖) ^ (2 - q) ≤ R ^ (2 - q) :=
    Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg x)) hmax (by linarith)
  have hJ_xy : ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ M * R ^ (2 - q) * ‖x - y‖ ^ (q - 1) := by
    have hb := hJ x y
    have hm : M * ‖x - y‖ ^ (q - 1) * (max ‖x‖ ‖y‖) ^ (2 - q) ≤
        M * ‖x - y‖ ^ (q - 1) * R ^ (2 - q) := by
      gcongr
    linarith
  have hlin_xy := hlin hx hy
  have hmul := mul_le_mul_of_nonneg_left (hlin_xy.trans hJ_xy) hμ_pos.le
  have hcancel : μ * ((1 / μ) * ‖T x - T y‖) = ‖T x - T y‖ := by
    field_simp [hμ_pos.ne']
  rw [hcancel] at hmul
  calc
    ‖T x - T y‖ ≤ μ * (M * R ^ (2 - q) * ‖x - y‖ ^ (q - 1)) := hmul
    _ = L * ‖x - y‖ ^ (q - 1) := by dsimp [L]; ring

/-- In a $2$-uniformly smooth and $2$-uniformly convex real normed space `E`, every mapping `T` of
firmly nonexpansive type on `C` is globally Lipschitz continuous on `C` without bounded-ball
restrictions. -/
theorem firmlyNonexpansiveType_lipschitzOn_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hus : IsPUniformlySmooth E 2) (huc : IsQUniformlyConvex E 2)
    {C : Set E} {T : E → E}
    (hT : @IsFirmlyNonexpansiveType E _ _
      (hus.isUniformlySmooth one_lt_two).toIsSmoothNorm C T) :
    ∃ L : ℝ≥0, LipschitzOnWith L T C := by
  let _ : IsUniformlySmooth E := hus.isUniformlySmooth one_lt_two
  obtain ⟨μ, hμ2, hlin⟩ := firmlyNonexpansiveType_norm_sub_le_dualityMap_sub huc hT
  obtain ⟨L₀, hL₀⟩ := dualityMap_lipschitz_of_two_uniformlySmooth (E := E) hus
  have hμ_pos : 0 < μ := by linarith
  let L : ℝ≥0 := ⟨μ * (L₀ : ℝ), by positivity⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hJ : ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ (L₀ : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hL₀.dist_le_mul x y
  have hmul := mul_le_mul_of_nonneg_left ((hlin hx hy).trans hJ) hμ_pos.le
  have hcancel : μ * ((1 / μ) * ‖T x - T y‖) = ‖T x - T y‖ := by
    field_simp [hμ_pos.ne']
  rw [hcancel] at hmul
  calc
    ‖T x - T y‖ ≤ μ * ((L₀ : ℝ) * ‖x - y‖) := hmul
    _ = (L : ℝ) * ‖x - y‖ := by
      change μ * ((L₀ : ℝ) * ‖x - y‖) = (μ * (L₀ : ℝ)) * ‖x - y‖
      ring

/-- Let `E` be a $q$-uniformly smooth (`1 < q ≤ 2`) and $2$-uniformly convex real normed space,
let `C : Set E`, let `A : E → Set (StrongDual ℝ E)` be dual monotone satisfying
`effectiveDomain A ⊆ C ⊆ J⁻¹ ran(J + rA)` for all `r > 0`, and let `r > 0`. Then for every
`R > 0`, there exists `L > 0` such that
`‖dualResolvent A r x - dualResolvent A r y‖ ≤ L * ‖x - y‖ ^ (q - 1)` for all `x, y ∈ C` with
`‖x‖ ≤ R` and `‖y‖ ≤ R`. -/
theorem dualResolvent_holder_on_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hus : IsPUniformlySmooth E q) (huc : IsQUniformlyConvex E 2)
    {C : Set E} {A : E → Set (StrongDual ℝ E)} (hA : IsDualMonotone A)
    (hC_ran : ∀ s : ℝ, 0 < s → effectiveDomain A ⊆ C ∧
      C ⊆ (@dualityMap ℝ E _ _ _ _ _ (hus.isUniformlySmooth hq1).toIsSmoothNorm) ⁻¹'
        operatorRange
          (opAdd (ofFun (@dualityMap ℝ E _ _ _ _ _ (hus.isUniformlySmooth hq1).toIsSmoothNorm))
            (opSmul s A)))
    {r : ℝ} (hr : 0 < r) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖@dualResolvent E _ _ (hus.isUniformlySmooth hq1).toIsSmoothNorm A r x -
          @dualResolvent E _ _ (hus.isUniformlySmooth hq1).toIsSmoothNorm A r y‖ ≤
        L * ‖x - y‖ ^ (q - 1) := by
  let _ : IsUniformlySmooth E := hus.isUniformlySmooth hq1
  have hT := (dualResolvent_isFirmlyNonexpansiveType_of_monotone hA hC_ran hr).2
  exact firmlyNonexpansiveType_holder_on_closedBall hq1 hq2 hus huc hT hR

/-- In a $2$-uniformly smooth and $2$-uniformly convex real normed space `E`, for any dual
monotone operator `A` satisfying `effectiveDomain A ⊆ C ⊆ J⁻¹ ran(J + sA)` for all `s > 0` and
any `r > 0`, `dualResolvent A r` is globally Lipschitz continuous on `C`. -/
theorem dualResolvent_lipschitzOn_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hus : IsPUniformlySmooth E 2) (huc : IsQUniformlyConvex E 2)
    {C : Set E} {A : E → Set (StrongDual ℝ E)} (hA : IsDualMonotone A)
    (hC_ran : ∀ s : ℝ, 0 < s → effectiveDomain A ⊆ C ∧
      C ⊆ (@dualityMap ℝ E _ _ _ _ _ (hus.isUniformlySmooth one_lt_two).toIsSmoothNorm) ⁻¹'
        operatorRange
          (opAdd
            (ofFun (@dualityMap ℝ E _ _ _ _ _ (hus.isUniformlySmooth one_lt_two).toIsSmoothNorm))
            (opSmul s A)))
    {r : ℝ} (hr : 0 < r) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (@dualResolvent E _ _ (hus.isUniformlySmooth one_lt_two).toIsSmoothNorm A r) C := by
  let _ : IsUniformlySmooth E := hus.isUniformlySmooth one_lt_two
  have hT := (dualResolvent_isFirmlyNonexpansiveType_of_monotone hA hC_ran hr).2
  exact firmlyNonexpansiveType_lipschitzOn_two hus huc hT

/-- On the infinite-dimensional space `lp (fun _ : ℕ ↦ ℝ) 2`, for every `1 < q ≤ 2`, there exist
a proper nonempty closed convex subset `C = Metric.closedBall 0 1 ≠ Set.univ` and a proper-domain
dual monotone operator `A` with `effectiveDomain A = C` satisfying all hypotheses of
`dualResolvent_holder_on_closedBall`, with distinct resolvent values on `C`. -/
theorem exists_infiniteDimensional_joint_main_thm2_witness {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsPUniformlySmooth (lp (fun _ : ℕ ↦ ℝ) 2) q ∧
      IsQUniformlyConvex (lp (fun _ : ℕ ↦ ℝ) 2) 2 ∧
      ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 2))
        (A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))),
        C.Nonempty ∧ C ≠ Set.univ ∧ IsClosed C ∧ Convex ℝ C ∧
          effectiveDomain A = C ∧ IsDualMonotone A ∧
          (∀ s : ℝ, 0 < s → effectiveDomain A ⊆ C ∧
            C ⊆ dualityMap ℝ ⁻¹' operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul s A))) ∧
          (∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ dualResolvent A 1 x ≠ dualResolvent A 1 y) ∧
          ∀ r > 0, ∀ R > 0, ∃ L : ℝ, 0 < L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x‖ ≤ R → ‖y‖ ≤ R →
            ‖dualResolvent A r x - dualResolvent A r y‖ ≤ L * ‖x - y‖ ^ (q - 1) := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  have hnd : ¬ FiniteDimensional ℝ H₂ := not_finiteDimensional_lp_two_nat
  let C : Set H₂ := Metric.closedBall 0 1
  let A : H₂ → Set (StrongDual ℝ H₂) := fun u ↦ {f | u ∈ C ∧ f = dualityMap ℝ u}
  have hJ : ∀ z : H₂, dualityMap ℝ z = InnerProductSpace.toDual ℝ H₂ z := fun z ↦ by
    rw [← dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDual]
  let e₀ : H₂ := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ), norm_one]
  have hC_ne_univ : C ≠ Set.univ := by
    intro huniv
    have hmem : (2 : ℝ) • e₀ ∈ C := huniv ▸ Set.mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm] at hmem
    norm_num at hmem
  have hdom : effectiveDomain A = C := by
    ext u
    rw [mem_effectiveDomain_iff]
    constructor
    · rintro ⟨f, hu, _⟩
      exact hu
    · intro hu
      exact ⟨dualityMap ℝ u, hu, rfl⟩
  have hA : IsDualMonotone A := by
    rintro x fx ⟨_, rfl⟩ y fy ⟨_, rfl⟩
    rw [← dualityMapP_two, ← dualityMapP_two, sub_apply,
      InnerProductSpace.dualityMapP_two_eq_toDualMap,
      InnerProductSpace.dualityMapP_two_eq_toDualMap,
      InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply,
      ← inner_sub_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hran : ∀ s : ℝ, 0 < s → effectiveDomain A ⊆ C ∧
      C ⊆ dualityMap ℝ ⁻¹' operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul s A)) := by
    intro s hs
    refine ⟨hdom.le, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    let u : H₂ := (1 + s)⁻¹ • x
    have hs1 : 0 < 1 + s := by linarith
    have huC : u ∈ C := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs1.le)]
      calc
        (1 + s)⁻¹ * ‖x‖ ≤ (1 + s)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hs1.le)
        _ ≤ 1 := by
          rw [mul_one]
          exact inv_le_one_of_one_le₀ (by linarith)
    have huA : dualityMap ℝ u ∈ A u := ⟨huC, rfl⟩
    have hsum : dualityMap ℝ u + s • dualityMap ℝ u = dualityMap ℝ x := by
      rw [hJ u, hJ x, ← map_smul, ← map_add]
      congr 1
      dsimp [u]
      rw [smul_smul, ← add_smul,
        show (1 + s)⁻¹ + s * (1 + s)⁻¹ = 1 by field_simp [hs1.ne'], one_smul]
    exact mem_operatorRange_iff.mpr ⟨u, mem_opAdd_iff.mpr
      ⟨_, rfl, _, ⟨dualityMap ℝ u, huA, rfl⟩, hsum⟩⟩
  have hdist_res : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ dualResolvent A 1 x ≠ dualResolvent A 1 y := by
    have h0C : (0 : H₂) ∈ C := Metric.mem_closedBall_self zero_le_one
    have he₀C : e₀ ∈ C := by
      rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have h0_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
    have hres0 : (0 : H₂) = dualResolvent A 1 0 :=
      (hA.eq_dualResolvent_iff zero_lt_one ((hran 1 zero_lt_one).2 h0C)).mpr
        ⟨0, ⟨h0C, dualityMap_zero.symm⟩, by simp [dualityMap_zero]⟩
    let u₁ : H₂ := (2 : ℝ)⁻¹ • e₀
    have hu₁C : u₁ ∈ C := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [u₁]
      rw [norm_smul, he₀_norm]
      norm_num
    have hrese₀ : u₁ = dualResolvent A 1 e₀ := by
      refine (hA.eq_dualResolvent_iff zero_lt_one ((hran 1 zero_lt_one).2 he₀C)).mpr
        ⟨dualityMap ℝ u₁, ⟨hu₁C, rfl⟩, ?_⟩
      rw [one_smul, hJ u₁, hJ e₀, ← map_add]
      congr 1
      dsimp [u₁]
      module
    have hu₁_ne : u₁ ≠ 0 := by
      intro h
      have hn := congrArg norm h
      dsimp [u₁] at hn
      rw [norm_smul, he₀_norm] at hn
      norm_num at hn
    refine ⟨e₀, he₀C, 0, h0C, h0_ne, ?_⟩
    rw [← hrese₀, ← hres0]
    exact hu₁_ne
  refine ⟨hnd, InnerProductSpace.isPUniformlySmooth hq1 hq2,
    InnerProductSpace.isQUniformlyConvex_two, C, A, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    hC_ne_univ, Metric.isClosed_closedBall, convex_closedBall 0 1, hdom, hA, hran, hdist_res,
    fun r hr R hR ↦ ?_⟩
  exact dualResolvent_holder_on_closedBall hq1 hq2 (InnerProductSpace.isPUniformlySmooth hq1 hq2)
    InnerProductSpace.isQUniformlyConvex_two hA hran hr hR

end FirmlyNonexpansiveAndResolvent

end Papers.arxiv_2510_03774
