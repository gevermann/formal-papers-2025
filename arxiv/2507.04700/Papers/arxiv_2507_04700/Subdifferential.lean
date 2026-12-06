module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04700.ExtremeCharacterization

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Subdifferential Set and One-Sided Gâteaux Derivatives for `(L(X)^d, w_p(·))`

Formalization of Section 3 (Theorem 3.1 and Corollaries 3.2–3.4) of Arpita Mal,
*Joint numerical radius of Tuples: Extreme points, subdifferential set and Gateaux derivative*
(`arXiv:2507.04700v1`, lines 302–388).

## Main declarations

* `Papers.arxiv_2507_04700.subdiffGeneratorSet`,
  `Papers.arxiv_2507_04700.supportingSet_eq_convexHull_subdiffGeneratorSet` (Theorem 3.1):
  `J_{w_p}(T) = co(B)` for `T ≠ 0` in finite dimensions.
* `Papers.arxiv_2507_04700.supportingSet_zero_ne_convexHull_subdiffGeneratorSet`:
  counterexample showing Theorem 3.1 fails at `T = 0`.
* `Papers.arxiv_2507_04700.dirConeSet`, `Papers.arxiv_2507_04700.rightGateaux_eq_sSup_dirCone`,
  `Papers.arxiv_2507_04700.isGreatest_rightGateaux_dirCone`,
  `Papers.arxiv_2507_04700.leftGateaux_eq_sInf_dirCone`,
  `Papers.arxiv_2507_04700.isLeast_leftGateaux_dirCone` (Corollary 3.2).
* `Papers.arxiv_2507_04700.supportingSet_p2`, `Papers.arxiv_2507_04700.rightGateaux_p2`,
  `Papers.arxiv_2507_04700.isGreatest_rightGateaux_p2`, `Papers.arxiv_2507_04700.leftGateaux_p2`,
  `Papers.arxiv_2507_04700.isLeast_leftGateaux_p2` (Corollary 3.3).
* `Papers.arxiv_2507_04700.supportingSet_fin_one` (Corollary 3.4).
* `Papers.arxiv_2507_04700.supportingSet_witness`: non-degenerate joint-hypothesis witness
  on `EuclideanSpace ℂ (Fin 2)` with `d = 2` and `p = 2`.

## Source correspondence

Read against `subdiff.tex` (Section 3, lines 302–388):
* Lines 306–332: `subdiffGeneratorSet`,
  `supportingSet_eq_convexHull_subdiffGeneratorSet`.
* Lines 335–357: `dirConeSet`, `rightGateaux_eq_sSup_dirCone`,
  `isGreatest_rightGateaux_dirCone`, `leftGateaux_eq_sInf_dirCone`,
  `isLeast_leftGateaux_dirCone`.
* Lines 361–376: `supportingSet_p2`, `rightGateaux_p2`, `isGreatest_rightGateaux_p2`,
  `leftGateaux_p2`, `isLeast_leftGateaux_p2`.
* Lines 381–388: `supportingSet_fin_one`.

## Formalization notes

Theorem 3.1 and Corollaries 3.2–3.4 omit the hypothesis `T ≠ 0`
(equivalently `w_p(T) ≠ 0`), which is required so that `w_p(T)^{p-1} ≠ 0` in the denominator.
See `supportingSet_zero_ne_convexHull_subdiffGeneratorSet` and `Papers/arxiv_2507_04700/README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_2507_04700

public section

open scoped InnerProductSpace
open ContinuousLinearMap

section SubdiffHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma ofReal_norm_eq_of_re_eq_norm {z : 𝕜} (h : RCLike.re z = ‖z‖) :
    (‖z‖ : 𝕜) = z := by
  have him : RCLike.im z = 0 := by
    have hsq : ‖z‖ ^ 2 = RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z :=
      RCLike.norm_sq_eq_def
    rw [← h] at hsq
    nlinarith [sq_nonneg (RCLike.im z)]
  apply RCLike.ext
  · simp [h]
  · simp [him]

private lemma young_weighted_eq_iff {w₁ w₂ a b : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w₁ + w₂ = 1) :
    a ^ w₁ * b ^ w₂ = w₁ * a + w₂ * b ↔ a = b := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow hw₁.ne', zero_mul, mul_zero, zero_add] at heq
      have hb0 : b = 0 := (mul_eq_zero.mp heq.symm).resolve_left hw₂.ne'
      exact hb0.symm
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [Real.zero_rpow hw₂.ne', mul_zero, mul_zero, add_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hw₁.ne'
      · let t : ℝ := a / b
        have ht_pos : 0 < t := div_pos ha_pos hb_pos
        have ha_eq : a = t * b := (div_mul_cancel₀ a hb_pos.ne').symm
        have h1 : t ^ w₁ = w₁ * t + w₂ := by
          have hpow : a ^ w₁ * b ^ w₂ = t ^ w₁ * b := by
            rw [ha_eq, Real.mul_rpow ht_pos.le hb_pos.le, mul_assoc,
              ← Real.rpow_add hb_pos, hw, Real.rpow_one]
          rw [hpow, ha_eq] at heq
          have hrhs : w₁ * (t * b) + w₂ * b = (w₁ * t + w₂) * b := by ring
          rw [hrhs] at heq
          exact mul_right_cancel₀ hb_pos.ne' heq
        have ht1 : t = 1 := by
          let c : ℝ := w₁ * t + w₂
          have hc_pos : 0 < c := by positivity
          have hc_eq : c = t ^ w₁ := h1.symm
          have hlog_c : Real.log c = w₁ * Real.log t := by
            rw [hc_eq, Real.log_rpow ht_pos]
          have hle1 : Real.log (t / c) ≤ t / c - 1 :=
            Real.log_le_sub_one_of_pos (div_pos ht_pos hc_pos)
          have hle2 : Real.log (1 / c) ≤ 1 / c - 1 :=
            Real.log_le_sub_one_of_pos (one_div_pos.mpr hc_pos)
          have hsum_eq : w₁ * Real.log (t / c) + w₂ * Real.log (1 / c) = 0 := by
            rw [Real.log_div ht_pos.ne' hc_pos.ne', Real.log_div one_ne_zero hc_pos.ne',
              Real.log_one, hlog_c]
            calc w₁ * (Real.log t - w₁ * Real.log t) + w₂ * (0 - w₁ * Real.log t)
                = (1 - (w₁ + w₂)) * (w₁ * Real.log t) := by ring
              _ = 0 := by rw [hw]; ring
          have hsum_rhs : w₁ * (t / c - 1) + w₂ * (1 / c - 1) = 0 := by
            have h1' : w₁ * (t / c - 1) + w₂ * (1 / c - 1) =
                (w₁ * t + w₂) / c - (w₁ + w₂) := by ring
            rw [h1', show w₁ * t + w₂ = c from rfl, div_self hc_pos.ne', hw, sub_self]
          have heq1 : Real.log (t / c) = t / c - 1 := by nlinarith
          have heq2 : Real.log (1 / c) = 1 / c - 1 := by nlinarith
          have h1c : 1 / c = 1 := by
            by_contra hne
            linarith [Real.log_lt_sub_one_of_pos (one_div_pos.mpr hc_pos) hne]
          have htc : t / c = 1 := by
            by_contra hne
            linarith [Real.log_lt_sub_one_of_pos (div_pos ht_pos hc_pos) hne]
          have hc1 : c = 1 := by
            have h := congrArg (· * c) h1c
            rw [one_div_mul_cancel hc_pos.ne', one_mul] at h
            exact h.symm
          calc t = (t / c) * c := (div_mul_cancel₀ t hc_pos.ne').symm
            _ = 1 * 1 := by rw [htc, hc1]
            _ = 1 := one_mul 1
        rw [ha_eq, ht1, one_mul]
  · rintro rfl
    rw [← Real.rpow_add_of_nonneg ha hw₁.le hw₂.le, hw, Real.rpow_one,
      ← add_mul, hw, one_mul]

private lemma holder_equality_coeff {d : ℕ} {p : ℝ} (hp : 1 < p)
    {α v : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) (hv : 0 < lpNorm p v)
    (hsum : ∑ i : Fin d, α i * v i = ((lpNorm p v : ℝ) : 𝕜)) :
    ∀ i : Fin d, α i = (((lpNorm p v ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
      (star (v i) * ((‖v i‖ ^ (p - 2) : ℝ) : 𝕜)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent hp
  have hq0 : 0 < Real.conjExponent p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  have h1_p : 0 < 1 / p := one_div_pos.mpr hp0
  have h1_q : 0 < 1 / Real.conjExponent p := one_div_pos.mpr hq0
  have hinv_sum : 1 / Real.conjExponent p + 1 / p = 1 := by
    simpa only [div_one] using hconj.symm.one_div_add_one_div
  let r : ℝ := lpNorm p v
  have hr : 0 < r := hv
  have hre_le : ∀ i : Fin d, RCLike.re (α i * v i) ≤ ‖α i * v i‖ :=
    fun i ↦ RCLike.re_le_norm (α i * v i)
  have hyoung : ∀ i : Fin d,
      ‖α i‖ * (‖v i‖ / r) ≤
        (1 / Real.conjExponent p) * ‖α i‖ ^ Real.conjExponent p +
          (1 / p) * (‖v i‖ / r) ^ p := fun i ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted h1_q.le h1_p.le
      (Real.rpow_nonneg (norm_nonneg (α i)) (Real.conjExponent p))
      (Real.rpow_nonneg (div_nonneg (norm_nonneg (v i)) hr.le) p) hinv_sum
    have ha_pow : (‖α i‖ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) = ‖α i‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hv_pow : ((‖v i‖ / r) ^ p) ^ (1 / p) = ‖v i‖ / r := by
      rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) hr.le), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rwa [ha_pow, hv_pow] at hgm
  have hsum_re : ∑ i : Fin d, RCLike.re (α i * v i) = r := by
    have h := congrArg RCLike.re hsum
    simpa [r] using h
  have hsum_young :
      ∑ i : Fin d,
        ((1 / Real.conjExponent p) * ‖α i‖ ^ Real.conjExponent p +
          (1 / p) * (‖v i‖ / r) ^ p) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← lpNorm_rpow hq0 α, hα, Real.one_rpow, mul_one]
    simp_rw [Real.div_rpow (norm_nonneg _) hr.le]
    rw [← Finset.sum_div, ← lpNorm_rpow hp0 v]
    have hrp : (lpNorm p v) ^ p ≠ 0 := (Real.rpow_pos_of_pos hv p).ne'
    dsimp only [r]
    rw [div_self hrp, mul_one, hinv_sum]
  have hsum_norm : ∑ i : Fin d, ‖α i * v i‖ = r := by
    refine le_antisymm ?_ (hsum_re ▸ Finset.sum_le_sum fun i _ ↦ hre_le i)
    have hdiv : ∑ i : Fin d, ‖α i‖ * (‖v i‖ / r) ≤ 1 := by
      calc ∑ i : Fin d, ‖α i‖ * (‖v i‖ / r)
          ≤ ∑ i : Fin d, ((1 / Real.conjExponent p) * ‖α i‖ ^ Real.conjExponent p +
              (1 / p) * (‖v i‖ / r) ^ p) := Finset.sum_le_sum fun i _ ↦ hyoung i
        _ = 1 := hsum_young
    have hmul : ∑ i : Fin d, ‖α i * v i‖ = r * ∑ i : Fin d, ‖α i‖ * (‖v i‖ / r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul]
      field_simp [hr.ne']
    rw [hmul]
    nlinarith
  have hre_eq_norm : ∀ i : Fin d, RCLike.re (α i * v i) = ‖α i * v i‖ := by
    have h0 : ∑ i : Fin d, (‖α i * v i‖ - RCLike.re (α i * v i)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_norm, hsum_re, sub_self]
    intro i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hre_le k)).mp h0 i (Finset.mem_univ i)
    linarith
  have hyoung_eq : ∀ i : Fin d,
      ‖α i‖ * (‖v i‖ / r) =
        (1 / Real.conjExponent p) * ‖α i‖ ^ Real.conjExponent p +
          (1 / p) * (‖v i‖ / r) ^ p := by
    have h0 : ∑ i : Fin d,
        (((1 / Real.conjExponent p) * ‖α i‖ ^ Real.conjExponent p +
          (1 / p) * (‖v i‖ / r) ^ p) -
          ‖α i‖ * (‖v i‖ / r)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_young]
      have h1 : ∑ i : Fin d, ‖α i‖ * (‖v i‖ / r) = 1 := by
        have hmul : ∑ i : Fin d, ‖α i * v i‖ = r * ∑ i : Fin d, ‖α i‖ * (‖v i‖ / r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul]
          field_simp [hr.ne']
        rw [hsum_norm] at hmul
        nlinarith
      linarith
    intro i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hyoung k)).mp h0 i (Finset.mem_univ i)
    linarith
  intro i
  have hpow_eq : ‖α i‖ ^ Real.conjExponent p = (‖v i‖ / r) ^ p := by
    have hiff := young_weighted_eq_iff h1_q h1_p
      (Real.rpow_nonneg (norm_nonneg (α i)) (Real.conjExponent p))
      (Real.rpow_nonneg (div_nonneg (norm_nonneg (v i)) hr.le) p) hinv_sum
    have ha_pow : (‖α i‖ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) = ‖α i‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hv_pow : ((‖v i‖ / r) ^ p) ^ (1 / p) = ‖v i‖ / r := by
      rw [← Real.rpow_mul (div_nonneg (norm_nonneg _) hr.le), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rw [ha_pow, hv_pow] at hiff
    exact hiff.mp (hyoung_eq i)
  have hnorm_α : ‖α i‖ = (‖v i‖ / r) ^ (p - 1) := by
    calc ‖α i‖ = (‖α i‖ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      _ = ((‖v i‖ / r) ^ p) ^ (1 / Real.conjExponent p) := by rw [hpow_eq]
      _ = (‖v i‖ / r) ^ (p * (1 / Real.conjExponent p)) :=
          (Real.rpow_mul (div_nonneg (norm_nonneg _) hr.le) _ _).symm
      _ = (‖v i‖ / r) ^ (p - 1) := by
          have hpq : p * (1 / Real.conjExponent p) = p - 1 := by
            have hq_ne : Real.conjExponent p ≠ 0 := hq0.ne'
            calc p * (1 / Real.conjExponent p) = p / Real.conjExponent p := by ring
              _ = ((p - 1) * Real.conjExponent p) / Real.conjExponent p := by
                    rw [hconj.sub_one_mul_conj]
              _ = p - 1 := mul_div_cancel_right₀ _ hq_ne
          rw [hpq]
  rcases eq_or_ne (v i) 0 with hvi | hvi
  · have hα0 : α i = 0 := by
      rw [← norm_eq_zero, hnorm_α, hvi, norm_zero, zero_div, Real.zero_rpow (by linarith)]
    simp [hα0, hvi]
  · have hv_pos : 0 < ‖v i‖ := (norm_pos_iff (a := v i)).mpr hvi
    have hprod_real : α i * v i = ((‖α i‖ * ‖v i‖ : ℝ) : 𝕜) := by
      have h := ofReal_norm_eq_of_re_eq_norm (hre_eq_norm i)
      rw [norm_mul] at h
      exact h.symm
    have hnorm_prod : ‖α i‖ * ‖v i‖ = (r ^ (p - 1))⁻¹ * ‖v i‖ ^ p := by
      rw [hnorm_α, Real.div_rpow (norm_nonneg _) hr.le, div_eq_inv_mul]
      calc ((r ^ (p - 1))⁻¹ * ‖v i‖ ^ (p - 1)) * ‖v i‖
          = (r ^ (p - 1))⁻¹ * (‖v i‖ ^ (p - 1) * ‖v i‖ ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = (r ^ (p - 1))⁻¹ * ‖v i‖ ^ ((p - 1) + 1) := by rw [← Real.rpow_add hv_pos]
        _ = (r ^ (p - 1))⁻¹ * ‖v i‖ ^ p := by ring_nf
    have hmul_star : (α i * v i) * star (v i) =
        (((r ^ (p - 1))⁻¹ : ℝ) : 𝕜) * (star (v i) * ((‖v i‖ ^ (p - 2) : ℝ) : 𝕜)) *
          (v i * star (v i)) := by
      rw [hprod_real, hnorm_prod, RCLike.ofReal_mul]
      have hvp : ((‖v i‖ ^ p : ℝ) : 𝕜) =
          ((‖v i‖ ^ (p - 2) : ℝ) : 𝕜) * ((‖v i‖ ^ (2 : ℝ) : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul, ← Real.rpow_add hv_pos]
        congr 2
        ring
      have hv2 : (v i * star (v i)) = ((‖v i‖ ^ (2 : ℝ) : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, Real.rpow_two]
      rw [hvp, hv2]
      ring
    have hvs_ne : v i * star (v i) ≠ 0 := by
      rw [RCLike.star_def, RCLike.mul_conj]
      exact pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hv_pos.ne')
    have hlin : α i * (v i * star (v i)) =
        (((r ^ (p - 1))⁻¹ : ℝ) : 𝕜) * (star (v i) * ((‖v i‖ ^ (p - 2) : ℝ) : 𝕜)) *
          (v i * star (v i)) := by
      calc α i * (v i * star (v i)) = (α i * v i) * star (v i) := by ring
        _ = _ := hmul_star
    simpa [r] using mul_right_cancel₀ hvs_ne hlin

end SubdiffHelpers

section SubdifferentialMain

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace.IsNumericalRadiusNorm 𝕜 X] {d : ℕ} {p : ℝ} [Fact (1 < p)]

/-- The generating set `B` of extreme-point rank-one tuple functionals in Theorem 3.1:
`(‖T‖ ^ (p - 1))⁻¹ • (star (x*(T_1 x)) ‖x*(T_1 x)‖^{p-2} x* ⊗ x, ...,
star (x*(T_d x)) ‖x*(T_d x)‖^{p-2} x* ⊗ x)` for `(x, x*) ∈ M_{w_p}(T)`, `x ∈ E_X`, `x* ∈ E_{X*}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def subdiffGeneratorSet (T : JointNumRadTuple 𝕜 X d p) :
    Set (StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) :=
  {f | ∃ (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ attainingSet 𝕜 T),
    x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
    f = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
      rankOneTupleFunctional (p := p) 𝕜
        (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
          ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜)) ((mem_attainingSet_iff 𝕜).mp hxx).1}

theorem subdiffGeneratorSet_def (T : JointNumRadTuple 𝕜 X d p) :
    subdiffGeneratorSet 𝕜 T =
      {f | ∃ (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ attainingSet 𝕜 T),
        x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        f = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
          rankOneTupleFunctional (p := p) 𝕜
            (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
              ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜))
            ((mem_attainingSet_iff 𝕜).mp hxx).1} := by
  unfold subdiffGeneratorSet; rfl

/-- **Theorem 3.1**: When `dim X < ∞` (`[FiniteDimensional 𝕜 X]`,
`[Nontrivial X]`, `[NeZero d]`) and `T ≠ 0` (so `w_p(T) ≠ 0`), `J_{w_p}(T) = co(B)`. -/
theorem supportingSet_eq_convexHull_subdiffGeneratorSet [FiniteDimensional 𝕜 X]
    [Nontrivial X] [NeZero d] {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) :
    supportingSet 𝕜 T = convexHull ℝ (subdiffGeneratorSet 𝕜 T) := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent hp
  have hq0 : 0 < Real.conjExponent p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hTp1_pos : 0 < ‖T‖ ^ (p - 1) := Real.rpow_pos_of_pos hT_pos _
  refine le_antisymm ?_
    (convexHull_min ?_ (convex_supportingSet 𝕜 hT))
  · intro f hf
    rw [mem_supportingSet_iff] at hf
    have hf_ball : f ∈ Metric.closedBall (0 : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)) 1 := by
      rw [mem_closedBall_zero_iff, hf.1]
    rw [closedBall_dual_eq_convexHull_udSet, mem_convexHull_iff_exists_fintype] at hf_ball
    obtain ⟨ι, _, w, g, hw_nn, hw_sum, hg_ud, rfl⟩ := hf_ball
    classical
    have hre_sum : ∑ j : ι, w j * RCLike.re (g j T) = ‖T‖ := by
      have h := congrArg RCLike.re hf.2
      simpa [sum_apply, smul_apply, RCLike.real_smul_eq_coe_mul] using h
    have hre_le : ∀ j : ι, RCLike.re (g j T) ≤ ‖T‖ := fun j ↦ by
      refine (RCLike.re_le_norm (g j T)).trans ?_
      calc ‖g j T‖ ≤ ‖g j‖ * ‖T‖ := (g j).le_opNorm T
        _ = 1 * ‖T‖ := by rw [norm_eq_one_of_mem_udSet (hg_ud j)]
        _ = ‖T‖ := one_mul _
    have h0 : ∑ j : ι, w j * (‖T‖ - RCLike.re (g j T)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, hre_sum,
        sub_self]
    refine convexHull_mono (s := {φ | φ ∈ udSet 𝕜 X d p ∧ φ T = (‖T‖ : 𝕜)}) ?_ ?_
    · rintro _ ⟨hmem, hval⟩
      rw [udSet_def] at hmem
      obtain ⟨α, x, xStar, hxx, hα, hx_ext, hxStar_ext, rfl⟩ := hmem
      let v : Fin d → 𝕜 := fun i ↦ xStar (T.toTuple i x)
      have hsum : ∑ i : Fin d, α i * v i = (‖T‖ : 𝕜) :=
        (rankOneTupleFunctional_apply 𝕜 α hxx T).symm.trans hval
      have hlp_le : lpNorm p v ≤ ‖T‖ := by
        rw [JointNumRadTuple.norm_def]
        exact lpNorm_pair_le_jointNumericalRadius 𝕜 hp0 T.toTuple hxx
      have hnorm_le : ‖T‖ ≤ lpNorm p v := by
        calc ‖T‖ = RCLike.re (∑ i : Fin d, α i * v i) := by
              rw [hsum, RCLike.ofReal_re]
          _ ≤ ‖∑ i : Fin d, α i * v i‖ := RCLike.re_le_norm _
          _ ≤ ∑ i : Fin d, ‖α i * v i‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, ‖α i‖ * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
          _ ≤ lpNorm (Real.conjExponent p) α * lpNorm p v := by
              rw [lpNorm_def, lpNorm_def]
              have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ ‖α i‖)
                (fun i ↦ ‖v i‖) hconj.symm
              simp only [abs_norm] at h
              exact h
          _ = lpNorm p v := by rw [hα, one_mul]
      have hlp_eq : lpNorm p v = ‖T‖ := le_antisymm hlp_le hnorm_le
      have hatt : (x, xStar) ∈ attainingSet 𝕜 T := (mem_attainingSet_iff 𝕜).mpr ⟨hxx, hlp_eq⟩
      have hsum_lp : ∑ i : Fin d, α i * v i = ((lpNorm p v : ℝ) : 𝕜) := by
        rw [hlp_eq]; exact hsum
      have hcoeff := holder_equality_coeff hp hα (hlp_eq ▸ hT_pos) hsum_lp
      rw [subdiffGeneratorSet_def]
      refine ⟨x, xStar, hatt, hx_ext, hxStar_ext, ?_⟩
      ext S
      rw [rankOneTupleFunctional_apply, smul_apply, rankOneTupleFunctional_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff i, hlp_eq]
      dsimp only [v]
      ring
    · rw [mem_convexHull_iff_exists_fintype]
      let ι' := {j : ι // w j ≠ 0}
      refine ⟨ι', inferInstance, fun j ↦ w j.1, fun j ↦ g j.1,
        fun j ↦ hw_nn j.1, ?_, fun j ↦ ?_, ?_⟩
      · refine (Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
          (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun _ _ ↦ rfl)).trans hw_sum
        by_contra hne
        exact hj ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
      · refine ⟨hg_ud j.1, ?_⟩
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hw_nn k) (sub_nonneg.mpr (hre_le k))).mp h0 j.1 (Finset.mem_univ j.1)
        have hre1 : RCLike.re (g j.1 T) = ‖T‖ := by
          have : ‖T‖ - RCLike.re (g j.1 T) = 0 := (mul_eq_zero.mp hterm).resolve_left j.2
          linarith
        have hscaled_norm : ‖((‖T‖⁻¹ : ℝ) : 𝕜) * g j.1 T‖ ≤ 1 := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
          calc ‖T‖⁻¹ * ‖g j.1 T‖ ≤ ‖T‖⁻¹ * (‖g j.1‖ * ‖T‖) :=
                mul_le_mul_of_nonneg_left ((g j.1).le_opNorm T) (inv_nonneg.mpr hT_pos.le)
            _ = ‖T‖⁻¹ * (1 * ‖T‖) := by rw [norm_eq_one_of_mem_udSet (hg_ud j.1)]
            _ = 1 := by field_simp [hT_pos.ne']
        have hscaled_re : RCLike.re (((‖T‖⁻¹ : ℝ) : 𝕜) * g j.1 T) = 1 := by
          rw [RCLike.re_ofReal_mul, hre1, inv_mul_cancel₀ hT_pos.ne']
        have hscaled := unit_of_norm_le_one_of_re_eq_one hscaled_norm hscaled_re
        calc g j.1 T = ((‖T‖ : ℝ) : 𝕜) * (((‖T‖⁻¹ : ℝ) : 𝕜) * g j.1 T) := by
              rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hT_pos.ne',
                RCLike.ofReal_one, one_mul]
          _ = (‖T‖ : 𝕜) := by rw [hscaled, mul_one]
      · refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
          (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun _ _ ↦ rfl)
        have hw0 : w j = 0 := by
          by_contra hne
          exact hj ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
        simp [hw0]
  · rw [subdiffGeneratorSet_def]
    rintro _ ⟨x, xStar, hatt, _, _, rfl⟩
    have hatt_mem := (mem_attainingSet_iff 𝕜).mp hatt
    let α : Fin d → 𝕜 := fun i ↦
      (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
        (star (xStar (T.toTuple i x)) * ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜))
    have heq_f : (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
        rankOneTupleFunctional (p := p) 𝕜
          (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
            ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜)) hatt_mem.1 =
        rankOneTupleFunctional (p := p) 𝕜 α hatt_mem.1 := by
      ext S
      simp only [rankOneTupleFunctional_apply, smul_apply, smul_eq_mul, Finset.mul_sum, α]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq_f, mem_supportingSet_iff]
    have hα_lp : lpNorm (Real.conjExponent p) α = 1 := by
      have hterm : ∀ i : Fin d,
          ‖α i‖ ^ Real.conjExponent p = (‖T‖ ^ p)⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p := fun i ↦ by
        rcases eq_or_ne (xStar (T.toTuple i x)) 0 with h0 | hne
        · simp [α, h0, Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne']
        · have hv_pos : 0 < ‖xStar (T.toTuple i x)‖ := (norm_pos_iff (a := _)).mpr hne
          have hnorm_i : ‖α i‖ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (p - 1) := by
            simp only [α, norm_mul, norm_star, RCLike.norm_ofReal,
              abs_of_nonneg (inv_nonneg.mpr hTp1_pos.le),
              abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
            calc (‖T‖ ^ (p - 1))⁻¹ * (‖xStar (T.toTuple i x)‖ * ‖xStar (T.toTuple i x)‖ ^ (p - 2))
                = (‖T‖ ^ (p - 1))⁻¹ *
                    (‖xStar (T.toTuple i x)‖ ^ (1 : ℝ) * ‖xStar (T.toTuple i x)‖ ^ (p - 2)) := by
                    rw [Real.rpow_one]
              _ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (1 + (p - 2)) := by
                    rw [← Real.rpow_add hv_pos]
              _ = (‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ (p - 1) := by ring_nf
          rw [hnorm_i, Real.mul_rpow (inv_nonneg.mpr hTp1_pos.le)
            (Real.rpow_nonneg hv_pos.le _), Real.inv_rpow hTp1_pos.le,
            ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hv_pos.le,
            hconj.sub_one_mul_conj]
      rw [lpNorm_def]
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← lpNorm_rpow hp0, hatt_mem.2,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hT_pos p).ne', Real.one_rpow]
    refine ⟨norm_rankOneTupleFunctional_eq_one 𝕜 hα_lp hatt_mem.1, ?_⟩
    rw [rankOneTupleFunctional_apply]
    have hterm_val : ∀ i : Fin d,
        α i * xStar (T.toTuple i x) =
          (((‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p : ℝ) : 𝕜) := fun i ↦ by
      rcases eq_or_ne (xStar (T.toTuple i x)) 0 with h0 | hne
      · simp [α, h0, Real.zero_rpow hp0.ne']
      · have hv_pos : 0 < ‖xStar (T.toTuple i x)‖ := (norm_pos_iff (a := _)).mpr hne
        calc α i * xStar (T.toTuple i x)
            = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
                ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) *
                (star (xStar (T.toTuple i x)) * xStar (T.toTuple i x)) := by
                simp only [α]; ring
          _ = (((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) *
                ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) *
                ((‖xStar (T.toTuple i x)‖ ^ (2 : ℝ) : ℝ) : 𝕜) := by
                rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, Real.rpow_two]
          _ = (((‖T‖ ^ (p - 1))⁻¹ * ‖xStar (T.toTuple i x)‖ ^ p : ℝ) : 𝕜) := by
                rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
                congr 1
                rw [mul_assoc, ← Real.rpow_add hv_pos]
                congr 2
                ring
    simp_rw [hterm_val, ← RCLike.ofReal_sum, ← Finset.mul_sum, ← lpNorm_rpow hp0, hatt_mem.2]
    congr 1
    calc (‖T‖ ^ (p - 1))⁻¹ * ‖T‖ ^ p
        = (‖T‖ ^ (p - 1))⁻¹ * (‖T‖ ^ (p - 1) * ‖T‖ ^ (1 : ℝ)) := by
            rw [← Real.rpow_add hT_pos]; congr 2; ring
      _ = ((‖T‖ ^ (p - 1))⁻¹ * ‖T‖ ^ (p - 1)) * ‖T‖ := by rw [Real.rpow_one]; ring
      _ = ‖T‖ := by rw [inv_mul_cancel₀ hTp1_pos.ne', one_mul]

/-- **Counterexample to Theorem 3.1 at `T = 0`**: On `H = EuclideanSpace ℂ (Fin 2)` with `d = 1`
and `p = 2`, at `T = 0` every generator in `subdiffGeneratorSet ℂ T` vanishes (so
`convexHull ℝ (subdiffGeneratorSet ℂ T) ⊆ {0}`), whereas `supportingSet ℂ T` is the entire dual
unit sphere (and hence nonempty). Thus `T ≠ 0` is strictly necessary in Theorem 3.1. -/
theorem supportingSet_zero_ne_convexHull_subdiffGeneratorSet :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    let H := EuclideanSpace ℂ (Fin 2)
    let T : JointNumRadTuple ℂ H 1 2 := 0
    supportingSet ℂ T ≠ convexHull ℝ (subdiffGeneratorSet ℂ T) := by
  intro _ H T h_eq
  have hT_norm : ‖T‖ = 0 := by simp [T]
  have hB_sub : subdiffGeneratorSet ℂ T ⊆
      ({0} : Set (StrongDual ℂ (JointNumRadTuple ℂ H 1 2))) := by
    rw [subdiffGeneratorSet_def]
    rintro _ ⟨x, xStar, hatt, _, _, rfl⟩
    simp only [hT_norm, Set.mem_singleton_iff, smul_eq_zero, Complex.coe_algebraMap,
      Complex.ofReal_eq_zero, inv_eq_zero]
    left
    norm_num
  have hco_sub : convexHull ℝ (subdiffGeneratorSet ℂ T) ⊆
      ({0} : Set (StrongDual ℂ (JointNumRadTuple ℂ H 1 2))) :=
    convexHull_min hB_sub (convex_singleton 0)
  have hsupp_ne : (supportingSet ℂ T).Nonempty := by
    let x₀ : H := EuclideanSpace.single 0 (1 : ℂ)
    have hx₀ : ‖x₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x₀, EuclideanSpace.single]
    have hxx : (x₀, innerSL ℂ x₀) ∈ piSet ℂ H :=
      (mem_piSet_innerProductSpace_iff ℂ).mpr ⟨hx₀, rfl⟩
    let α₀ : Fin 1 → ℂ := fun _ ↦ 1
    have hα₀ : lpNorm (Real.conjExponent 2) α₀ = 1 := by
      rw [lpNorm_def, Fin.sum_univ_one]
      simp [α₀]
    refine ⟨rankOneTupleFunctional (p := 2) ℂ α₀ hxx, ?_⟩
    rw [mem_supportingSet_iff]
    exact ⟨norm_rankOneTupleFunctional_eq_one ℂ hα₀ hxx, by simp [T]⟩
  obtain ⟨f, hf⟩ := hsupp_ne
  have hf0 : f = 0 := Set.mem_singleton_iff.mp (hco_sub (h_eq ▸ hf))
  have hf1 : ‖f‖ = 1 := ((mem_supportingSet_iff ℂ).mp hf).1
  simp [hf0] at hf1

/-- The directional cone set `C_p(T, S)` of Corollary 3.2:
`{ ∑_i Re(conj(x*(T_i x)) ‖x*(T_i x)‖^{p-2} x*(S_i x)) | (x, x*) ∈ M_{w_p(T)}, x ∈ E_X,
x* ∈ E_{X*} }`. -/
@[expose, nolint defsWithUnderscore] def dirConeSet (T S : JointNumRadTuple 𝕜 X d p) : Set ℝ :=
  {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
    (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
    μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) *
      ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) * xStar (S.toTuple i x))}

omit [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [Fact (1 < p)] in
theorem dirConeSet_def (T S : JointNumRadTuple 𝕜 X d p) :
    dirConeSet 𝕜 T S =
      {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
        (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) *
          ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) * xStar (S.toTuple i x))} := by
  unfold dirConeSet; rfl

private lemma re_subdiffGeneratorSet_image {T S : JointNumRadTuple 𝕜 X d p} :
    (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) ''
      subdiffGeneratorSet 𝕜 T =
    ((‖T‖ ^ (p - 1))⁻¹ * ·) '' dirConeSet 𝕜 T S := by
  ext y
  simp only [Set.mem_image, subdiffGeneratorSet_def, dirConeSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, xStar, hatt, hx, hxStar, rfl⟩, rfl⟩
    refine ⟨∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) *
        ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜) * xStar (S.toTuple i x)),
      ⟨x, xStar, hatt, hx, hxStar, rfl⟩, ?_⟩
    simp only [smul_apply, rankOneTupleFunctional_apply, smul_eq_mul, Finset.mul_sum, map_sum,
      RCLike.re_ofReal_mul]
  · rintro ⟨_, ⟨x, xStar, hatt, hx, hxStar, rfl⟩, rfl⟩
    refine ⟨(((‖T‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) •
        rankOneTupleFunctional (p := p) 𝕜
          (fun i : Fin d ↦ star (xStar (T.toTuple i x)) *
            ((‖xStar (T.toTuple i x)‖ ^ (p - 2) : ℝ) : 𝕜))
          ((mem_attainingSet_iff 𝕜).mp hatt).1,
      ⟨x, xStar, hatt, hx, hxStar, rfl⟩, ?_⟩
    simp only [smul_apply, rankOneTupleFunctional_apply, smul_eq_mul, Finset.mul_sum, map_sum,
      RCLike.re_ofReal_mul]

private lemma re_supportingSet_image_eq [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d p) :
    (fun f : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ RCLike.re (f S)) '' supportingSet 𝕜 T =
      convexHull ℝ (((‖T‖ ^ (p - 1))⁻¹ * ·) '' dirConeSet 𝕜 T S) := by
  let L : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ RCLike.re (g S)
      map_add' := fun g₁ g₂ ↦ by simp
      map_smul' := fun r g ↦ by simp [RCLike.real_smul_eq_coe_mul] }
  change L '' supportingSet 𝕜 T = _
  rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT, L.image_convexHull]
  exact congrArg (convexHull ℝ) (re_subdiffGeneratorSet_image 𝕜)

/-- **Corollary 3.2 (right-hand Gâteaux derivative)**: When `dim X < ∞`
and `T ≠ 0`, `G_+(T, S) = w_p(T)^{-(p-1)} sup C_p(T, S)`. -/
theorem rightGateaux_eq_sSup_dirCone [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d p) :
    rightGateaux 𝕜 T S = (‖T‖ ^ (p - 1))⁻¹ * sSup (dirConeSet 𝕜 T S) := by
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hTp1_pos : 0 < (‖T‖ ^ (p - 1))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  exact rightGateaux_eq_mul_sSup_of_image_eq 𝕜 hT hTp1_pos
    (re_supportingSet_image_eq 𝕜 hT S)

/-- **Corollary 3.2 (attainment of right-hand Gâteaux derivative)**: When
`dim X < ∞` and `T ≠ 0`, `G_+(T, S)` is attained as the greatest element of
`w_p(T)^{-(p-1)} * C_p(T, S)`. -/
theorem isGreatest_rightGateaux_dirCone [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d p) :
    IsGreatest (((‖T‖ ^ (p - 1))⁻¹ * ·) '' dirConeSet 𝕜 T S) (rightGateaux 𝕜 T S) :=
  isGreatest_of_image_eq 𝕜 hT (re_supportingSet_image_eq 𝕜 hT S)

/-- **Corollary 3.2 (left-hand Gâteaux derivative)**: When `dim X < ∞`
and `T ≠ 0`, `G_-(T, S) = w_p(T)^{-(p-1)} inf C_p(T, S)`. -/
theorem leftGateaux_eq_sInf_dirCone [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d p) :
    leftGateaux 𝕜 T S = (‖T‖ ^ (p - 1))⁻¹ * sInf (dirConeSet 𝕜 T S) := by
  have hT_pos : 0 < ‖T‖ := (norm_pos_iff (a := T)).mpr hT
  have hTp1_pos : 0 < (‖T‖ ^ (p - 1))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  exact leftGateaux_eq_mul_sInf_of_image_eq 𝕜 hT hTp1_pos
    (re_supportingSet_image_eq 𝕜 hT S)

/-- **Corollary 3.2 (attainment of left-hand Gâteaux derivative)**: When
`dim X < ∞` and `T ≠ 0`, `G_-(T, S)` is attained as the least element of
`w_p(T)^{-(p-1)} * C_p(T, S)`. -/
theorem isLeast_leftGateaux_dirCone [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d p} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d p) :
    IsLeast (((‖T‖ ^ (p - 1))⁻¹ * ·) '' dirConeSet 𝕜 T S) (leftGateaux 𝕜 T S) :=
  isLeast_of_image_eq 𝕜 hT (re_supportingSet_image_eq 𝕜 hT S)

/-- **Corollary 3.3 (subdifferential for `p = 2`)**: When `dim X < ∞`
and `T ≠ 0` in `(L(X)^d, w_2(·))`,
`J_{w_2}(T) = co { w_2(T)^{-1} (conj(x*(T_1 x)) x* ⊗ x, ..., conj(x*(T_d x)) x* ⊗ x) | ... }`. -/
theorem supportingSet_p2 [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d 2} (hT : T ≠ 0) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    supportingSet 𝕜 T =
      convexHull ℝ {f | ∃ (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ attainingSet 𝕜 T),
        x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        f = ((‖T‖⁻¹ : ℝ) : 𝕜) •
          rankOneTupleFunctional (p := 2) 𝕜
            (fun i : Fin d ↦ star (xStar (T.toTuple i x)))
            ((mem_attainingSet_iff 𝕜).mp hxx).1} := by
  intro _
  rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT]
  congr 1
  ext f
  simp only [subdiffGeneratorSet_def, Set.mem_ofPred_eq]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  simp [h1]

/-- **Corollary 3.3 (right-hand Gâteaux derivative for `p = 2`)**. -/
theorem rightGateaux_p2 [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    rightGateaux 𝕜 T S =
      ‖T‖⁻¹ * sSup {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
        (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))} := by
  intro _
  rw [rightGateaux_eq_sSup_dirCone 𝕜 hT S]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.rpow_one]
  congr 2
  ext μ
  simp [dirConeSet_def]

/-- **Corollary 3.3 (attainment of right-hand Gâteaux derivative for
`p = 2`)**. -/
theorem isGreatest_rightGateaux_p2 [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    IsGreatest ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
      (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
      μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))})
      (rightGateaux 𝕜 T S) := by
  intro _
  have hgr := isGreatest_rightGateaux_dirCone 𝕜 hT S
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.rpow_one] at hgr
  have hset :
      ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
        (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))}) =
      ((‖T‖⁻¹ * ·) '' dirConeSet 𝕜 T S) := by
    congr 1
    ext μ
    simp [dirConeSet_def]
  rw [hset]
  exact hgr

/-- **Corollary 3.3 (left-hand Gâteaux derivative for `p = 2`)**. -/
theorem leftGateaux_p2 [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    leftGateaux 𝕜 T S =
      ‖T‖⁻¹ * sInf {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
        (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))} := by
  intro _
  rw [leftGateaux_eq_sInf_dirCone 𝕜 hT S]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.rpow_one]
  congr 2
  ext μ
  simp [dirConeSet_def]

/-- **Corollary 3.3 (attainment of left-hand Gâteaux derivative for
`p = 2`)**. -/
theorem isLeast_leftGateaux_p2 [FiniteDimensional 𝕜 X] [Nontrivial X] [NeZero d]
    {T : JointNumRadTuple 𝕜 X d 2} (hT : T ≠ 0) (S : JointNumRadTuple 𝕜 X d 2) :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    IsLeast ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
      (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
      μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))})
      (leftGateaux 𝕜 T S) := by
  intro _
  have hle := isLeast_leftGateaux_dirCone 𝕜 hT S
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, Real.rpow_one] at hle
  have hset :
      ((‖T‖⁻¹ * ·) '' {μ | ∃ (x : X) (xStar : StrongDual 𝕜 X),
        (x, xStar) ∈ attainingSet 𝕜 T ∧ x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        μ = ∑ i : Fin d, RCLike.re (star (xStar (T.toTuple i x)) * xStar (S.toTuple i x))}) =
      ((‖T‖⁻¹ * ·) '' dirConeSet 𝕜 T S) := by
    congr 1
    ext μ
    simp [dirConeSet_def]
  rw [hset]
  exact hle

private lemma supportingSet_fin_one_aux [FiniteDimensional 𝕜 X] [Nontrivial X]
    {T₁ : JointNumRadTuple 𝕜 X 1 p} (hT₁ : T₁ ≠ 0) :
    supportingSet 𝕜 T₁ =
      convexHull ℝ {f | ∃ (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
        ‖xStar (T₁.toTuple 0 x)‖ = ‖T₁‖ ∧
        x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        f = (((‖T₁‖)⁻¹ : ℝ) : 𝕜) •
          rankOneTupleFunctional (p := p) 𝕜
            (fun _ : Fin 1 ↦ star (xStar (T₁.toTuple 0 x))) hxx} := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  have hw_pos : 0 < ‖T₁‖ := (norm_pos_iff (a := T₁)).mpr hT₁
  have hcoeff_eq :
      (((‖T₁‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜) * ((‖T₁‖ ^ (p - 2) : ℝ) : 𝕜) =
      (((‖T₁‖)⁻¹ : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_mul]
    congr 1
    have hp2 : ‖T₁‖ ^ (p - 1) = ‖T₁‖ ^ (p - 2) * ‖T₁‖ ^ (1 : ℝ) := by
      rw [← Real.rpow_add hw_pos]; congr 1; ring
    rw [hp2, Real.rpow_one, mul_inv,
      mul_right_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hw_pos _).ne', one_mul]
  rw [supportingSet_eq_convexHull_subdiffGeneratorSet 𝕜 hT₁, subdiffGeneratorSet_def]
  congr 1
  ext f
  constructor
  · rintro ⟨x, xStar, hatt, hx_ext, hxStar_ext, rfl⟩
    have hatt_mem := (mem_attainingSet_iff 𝕜).mp hatt
    have hatt_eq : ‖xStar (T₁.toTuple 0 x)‖ = ‖T₁‖ := by
      have hlp := hatt_mem.2
      rw [lpNorm_def, Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one] at hlp
      exact hlp
    refine ⟨x, xStar, hatt_mem.1, hatt_eq, hx_ext, hxStar_ext, ?_⟩
    ext S
    rw [smul_apply, smul_apply, rankOneTupleFunctional_apply, rankOneTupleFunctional_apply,
      smul_eq_mul, smul_eq_mul, Fin.sum_univ_one, Fin.sum_univ_one, hatt_eq]
    let c1 : 𝕜 := (((‖T₁‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜)
    let c2 : 𝕜 := ((‖T₁‖ ^ (p - 2) : ℝ) : 𝕜)
    let a : 𝕜 := star (xStar (T₁.toTuple 0 x))
    let b : 𝕜 := xStar (S.toTuple 0 x)
    change c1 * (a * c2 * b) = (((‖T₁‖)⁻¹ : ℝ) : 𝕜) * (a * b)
    calc c1 * (a * c2 * b) = (c1 * c2) * (a * b) := by ring
      _ = (((‖T₁‖)⁻¹ : ℝ) : 𝕜) * (a * b) := by dsimp only [c1, c2]; rw [hcoeff_eq]
  · rintro ⟨x, xStar, hxx, hatt_eq, hx_ext, hxStar_ext, rfl⟩
    have hatt : (x, xStar) ∈ attainingSet 𝕜 T₁ := by
      rw [mem_attainingSet_iff]
      refine ⟨hxx, ?_⟩
      rw [lpNorm_def, Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one]
      exact hatt_eq
    refine ⟨x, xStar, hatt, hx_ext, hxStar_ext, ?_⟩
    ext S
    rw [smul_apply, smul_apply, rankOneTupleFunctional_apply, rankOneTupleFunctional_apply,
      smul_eq_mul, smul_eq_mul, Fin.sum_univ_one, Fin.sum_univ_one, hatt_eq]
    let c1 : 𝕜 := (((‖T₁‖ ^ (p - 1))⁻¹ : ℝ) : 𝕜)
    let c2 : 𝕜 := ((‖T₁‖ ^ (p - 2) : ℝ) : 𝕜)
    let a : 𝕜 := star (xStar (T₁.toTuple 0 x))
    let b : 𝕜 := xStar (S.toTuple 0 x)
    change (((‖T₁‖)⁻¹ : ℝ) : 𝕜) * (a * b) = c1 * (a * c2 * b)
    calc (((‖T₁‖)⁻¹ : ℝ) : 𝕜) * (a * b) = (c1 * c2) * (a * b) := by
          dsimp only [c1, c2]; rw [← hcoeff_eq]
      _ = c1 * (a * c2 * b) := by ring

/-- **Corollary 3.4 (single operator `d = 1`)**: When `dim X < ∞` and
`w(T) ≠ 0`, `J_w(T) = co { w(T)^{-1} conj(x*(Tx)) x* ⊗ x | (x, x*) ∈ Π, x ∈ E_X, x* ∈ E_{X*},
|x*(Tx)| = w(T) }`. -/
theorem supportingSet_fin_one [FiniteDimensional 𝕜 X] [Nontrivial X]
    {T : X →L[𝕜] X} (hT : NormedSpace.spatialNumericalRadius 𝕜 T ≠ 0) :
    supportingSet 𝕜 (⟨fun _ : Fin 1 ↦ T⟩ : JointNumRadTuple 𝕜 X 1 p) =
      convexHull ℝ {f | ∃ (x : X) (xStar : StrongDual 𝕜 X) (hxx : (x, xStar) ∈ piSet 𝕜 X),
        ‖xStar (T x)‖ = NormedSpace.spatialNumericalRadius 𝕜 T ∧
        x ∈ unitBallExt 𝕜 X ∧ xStar ∈ dualUnitBallExt 𝕜 X ∧
        f = (((NormedSpace.spatialNumericalRadius 𝕜 T)⁻¹ : ℝ) : 𝕜) •
          rankOneTupleFunctional (p := p) 𝕜 (fun _ : Fin 1 ↦ star (xStar (T x))) hxx} := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  obtain ⟨T₁, hT₁_eq⟩ : ∃ T₁ : JointNumRadTuple 𝕜 X 1 p, T₁ = ⟨fun _ : Fin 1 ↦ T⟩ := ⟨_, rfl⟩
  have hT₁_tuple : T₁.toTuple = fun _ : Fin 1 ↦ T := by
    ext i x
    rw [hT₁_eq]
  have hT₁_apply : ∀ x : X, T₁.toTuple 0 x = T x := fun x ↦ by
    rw [hT₁_tuple]
  have hT₁_norm : ‖T₁‖ = NormedSpace.spatialNumericalRadius 𝕜 T := by
    rw [JointNumRadTuple.norm_def, hT₁_tuple]
    exact jointNumericalRadius_fin_one 𝕜 hp0 (fun _ : Fin 1 ↦ T)
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hT₁_norm
    exact hT hT₁_norm.symm
  rw [← hT₁_eq, supportingSet_fin_one_aux 𝕜 hT₁_ne]
  congr 1
  ext f
  constructor
  · rintro ⟨x, xStar, hxx, hatt, hx, hxS, rfl⟩
    refine ⟨x, xStar, hxx, ?_, hx, hxS, ?_⟩
    · rw [hT₁_apply, hT₁_norm] at hatt
      exact hatt
    · simp only [hT₁_apply, hT₁_norm]
  · rintro ⟨x, xStar, hxx, hatt, hx, hxS, rfl⟩
    refine ⟨x, xStar, hxx, ?_, hx, hxS, ?_⟩
    · rw [hT₁_apply, hT₁_norm]
      exact hatt
    · simp only [hT₁_apply, hT₁_norm]

/-- Non-degenerate joint-hypothesis witness instantiating
`supportingSet_eq_convexHull_subdiffGeneratorSet` on `H = EuclideanSpace ℂ (Fin 2)` with `d = 2`,
`p = 2`, and `T = ⟨fun _ ↦ ContinuousLinearMap.id ℂ H⟩`. -/
theorem supportingSet_witness :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    let H := EuclideanSpace ℂ (Fin 2)
    let T : JointNumRadTuple ℂ H 2 2 := ⟨fun _ ↦ ContinuousLinearMap.id ℂ H⟩
    T ≠ 0 ∧ supportingSet ℂ T = convexHull ℝ (subdiffGeneratorSet ℂ T) := by
  intro _ H T
  have hT : T ≠ 0 := by
    intro h0
    have happ := congrArg (fun S : JointNumRadTuple ℂ H 2 2 ↦
      S.toTuple 0 (EuclideanSpace.single 0 (1 : ℂ))) h0
    simp only [T, JointNumRadTuple.toTuple_zero, Pi.zero_apply, zero_apply,
      id_apply, EuclideanSpace.single] at happ
    have h1 := congrArg (fun v : H ↦ v 0) happ
    simp at h1
  exact ⟨hT, supportingSet_eq_convexHull_subdiffGeneratorSet ℂ hT⟩

end SubdifferentialMain

end

end Papers.arxiv_2507_04700
