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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08661.Operators
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Papers.arxiv_2505_08661.Compactness
import Papers.arxiv_2505_08661.Lemmas
import Papers.arxiv_2505_08661.SpaceNorms
import Papers.arxiv_2505_08661.Theorem31Necessary

/-!
# Theorem 3.2: Compactness `H^{pn/(q+n)} → H^{p,q,s}` (`arXiv:2505.08661`)

This module formalizes Theorem 3.2 of Hongxin Chen and Xuejun Zhang, *Composition Operators on
$H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`), together with the continuous embedding
`H^{pn/(q+n)}(B_n) ↪ H^{p,q,s}(B_n)` and non-vacuity checks on `B_2`:

* `hpqsNorm_le_hardyNorm_of_memHardySpace`: continuous inclusion
  `H^{pn/(q+n)}(B_n) ↪ H^{p,q,s}(B_n)` via Hölder's inequality and spherical Forelli–Rudin
  estimates (`q < 0`) and `p₀`-convexity interpolation (`0 ≤ q`).
* `theorem_3_2_part1`: compactness of `C_φ : H^{pn/(q+n)}(B_n) → H^{p,q,s}(B_n)` implies the
  boundary condition `(3.1)`.
* `theorem_3_2_part2`: compactness of `C_φ` on `H^{pn/(q+n)}(B_n)` implies compactness of
  `C_φ : H^{pn/(q+n)}(B_n) → H^{p,q,s}(B_n)`.
* Non-vacuity sanity checks on `B_2` for `p = 2`, `q = 1`, `s = 1`, `φ₁ z = (1 / 2 : ℂ) • z`, and
  the negative boundary check for `id`.

## Source correspondence

Corresponds to `Composition_Operators.tex`, Section 3:
* Theorem 3.2, first claim (`theorem_3_2_part1`, lines 478–482).
* Theorem 3.2, second claim and `H^{pn/(q+n)} ↪ H^{p,q,s}` embedding
  (`hpqsNorm_le_hardyNorm_of_memHardySpace`, `theorem_3_2_part2`, lines 479, 481–507).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Embedding `H^{pn/(q+n)}(B_n) ↪ H^{p,q,s}(B_n)` -/

section HardyToHpqsEmbedding

private lemma neZero_of_lt_natCast_t32 {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsn : s < (n : ℝ)) :
    NeZero n :=
  ⟨fun hn ↦ by subst hn; simp only [Nat.cast_zero] at hsn; linarith⟩

private lemma one_sub_norm_sq_pos_t32 {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

private lemma one_sub_norm_le_norm_one_sub_inner_t32 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) : 1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_one_sub_inner_pos_t32 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner_t32 hy)

private lemma norm_one_sub_inner_smul_sphere_t32 {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (r : ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ =
      ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]
  congr 2
  rw [← Complex.coe_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

private lemma norm_ofReal_smul_mem_ball_t32 {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    (r : ℂ) • a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  calc r * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg a)
    _ = ‖a‖ := one_mul _
    _ < 1 := ha_lt

private lemma hpqsNorm_le_hardyNorm_neg {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s) (hq : q < 0) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℂ (Fin n) → ℂ},
      MemHardySpace (p * (n : ℝ) / (q + (n : ℝ))) g →
      MemHpqsSpace p q s g ∧
        lpqsNorm p q s g ≤ C * hardyNorm (p * (n : ℝ) / (q + (n : ℝ))) g := by
  have _ : NeZero n := neZero_of_lt_natCast_t32 hs0 hsn
  have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have hqn_pos : 0 < q + (n : ℝ) := by linarith
  set p' : ℝ := p * (n : ℝ) / (q + (n : ℝ))
  have hp' : 0 < p' := by positivity
  set P : ℝ := (n : ℝ) / (q + (n : ℝ))
  set Q : ℝ := (n : ℝ) / (-q)
  have hq_neg : 0 < -q := neg_pos.mpr hq
  have hP_gt : 1 < P := (one_lt_div hqn_pos).mpr (by linarith)
  have hPQ_sum : P⁻¹ + Q⁻¹ = 1 := by
    dsimp only [P, Q]
    rw [inv_div, inv_div]
    field_simp [hn_pos.ne']
    ring
  have hconj : P.HolderConjugate Q := Real.holderConjugate_iff.mpr ⟨hP_gt, hPQ_sum⟩
  have hP_pos : 0 < P := hconj.pos
  have hQ_pos : 0 < Q := hconj.symm.pos
  set c : ℝ := 2 * s * (n : ℝ) / (-q) - (n : ℝ)
  have hc_eq : c = (2 * s + q) * (n : ℝ) / (-q) := by
    dsimp only [c]
    field_simp [hq.ne, hq_neg.ne']
    ring
  have hc_pos : 0 < c := by
    rw [hc_eq]
    have h2sq : 0 < 2 * s + q := by linarith
    positivity
  obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_pos (n := n) hc_pos
  set C : ℝ := C₂ ^ ((-q) / (p * (n : ℝ)))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₂ _
  have hCp : C ^ p = C₂ ^ ((-q) / (n : ℝ)) := by
    dsimp only [C]
    rw [← Real.rpow_mul hC₂.le]
    congr 1
    field_simp [hp.ne', hn_pos.ne']
  refine ⟨C, hC_pos, fun {g} hg ↦ ?_⟩
  obtain ⟨hg_diff, hg_fin⟩ := memHardySpace_iff.mp hg
  set M : ℝ := C * hardyNorm p' g
  have hM_nn : 0 ≤ M := mul_nonneg hC_pos.le (hardyNorm_nonneg p' g)
  have hMp : M ^ p = C₂ ^ ((-q) / (n : ℝ)) * hardyNorm p' g ^ p := by
    dsimp only [M]
    rw [Real.mul_rpow hC_pos.le (hardyNorm_nonneg p' g), hCp]
  have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ q *
          ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n) ≤ M ^ p := by
    intro r hr a ha
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t32 ha
    have hra_mem : (r : ℂ) • a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      norm_ofReal_smul_mem_ball_t32 hr ha
    have hra_lt : ‖(r : ℂ) • a‖ < 1 := mem_ball_zero_iff.mp hra_mem
    have hrew :
        ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ∂(Complex.unitSphereMeasure n) =
          ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) *
            ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
              ∂(Complex.unitSphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ,
        norm_one_sub_inner_smul_sphere_t32 a r ξ, div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg _)]
      ring
    have hcont_g : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        g (r • (ξ : EuclideanSpace ℂ (Fin n)))) :=
      hg_diff.continuousOn.comp_continuous
        ((continuous_const (y := r)).smul continuous_subtype_val)
        fun ξ ↦ by
          rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
            Real.norm_of_nonneg hr.1]
          exact hr.2
    have hcont_den : ∀ t : ℝ, Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ t) := fun t ↦
      (continuous_const.sub (continuous_const.inner continuous_subtype_val)).norm.rpow_const
        fun ξ ↦ Or.inl (norm_one_sub_inner_pos_t32 hra_lt
          (norm_eq_of_mem_sphere ξ).le).ne'
    have hint_prod : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s)))
        (Complex.unitSphereMeasure n) :=
      ((hcont_g.norm.rpow_const fun _ ↦ Or.inr hp.le).mul (hcont_den (-(2 * s))))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_gp' : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p')
        (Complex.unitSphereMeasure n) :=
      (hcont_g.norm.rpow_const fun _ ↦ Or.inr hp'.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_fr : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + c)))
        (Complex.unitSphereMeasure n) :=
      (hcont_den (-((n : ℝ) + c))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let F₁ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p)
    let F₂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s)))
    have hF₁_meas : AEMeasurable F₁ (Complex.unitSphereMeasure n) :=
      (hcont_g.norm.rpow_const fun _ ↦ Or.inr hp.le).measurable.ennreal_ofReal.aemeasurable
    have hF₂_meas : AEMeasurable F₂ (Complex.unitSphereMeasure n) :=
      (hcont_den (-(2 * s))).measurable.ennreal_ofReal.aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (Complex.unitSphereMeasure n)
      hconj hF₁_meas hF₂_meas
    have hlhs_eq : ENNReal.ofReal
        (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
          ∂(Complex.unitSphereMeasure n)) =
        ∫⁻ ξ, (F₁ * F₂) ξ ∂(Complex.unitSphereMeasure n) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun ξ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
      refine lintegral_congr fun ξ ↦ ?_
      dsimp only [F₁, F₂, Pi.mul_apply]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    have hF₁_int : (∫⁻ ξ, F₁ ξ ^ P ∂(Complex.unitSphereMeasure n)) ^ (1 / P) ≤
        ENNReal.ofReal (hardyNorm p' g ^ p) := by
      have h_eq : ∫⁻ ξ, F₁ ξ ^ P ∂(Complex.unitSphereMeasure n) =
          ENNReal.ofReal (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p'
            ∂(Complex.unitSphereMeasure n)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_gp'
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ξ ↦ ?_
        dsimp only [F₁]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hP_pos.le,
          ← Real.rpow_mul (norm_nonneg _),
          show p * P = p' by dsimp only [p', P]; ring]
      have hslice_g := slice_integral_le_hardyNorm_rpow hp' hg_diff.continuousOn hg_fin hr
      rw [h_eq]
      calc (ENNReal.ofReal (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p'
              ∂(Complex.unitSphereMeasure n))) ^ (1 / P)
          ≤ (ENNReal.ofReal (hardyNorm p' g ^ p')) ^ (1 / P) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hslice_g) (one_div_pos.mpr hP_pos).le
        _ = ENNReal.ofReal ((hardyNorm p' g ^ p') ^ (1 / P)) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hardyNorm_nonneg p' g) _)
              (one_div_pos.mpr hP_pos).le
        _ = ENNReal.ofReal (hardyNorm p' g ^ p) := by
            rw [← Real.rpow_mul (hardyNorm_nonneg p' g),
              show p' * (1 / P) = p by
                dsimp only [p', P]; field_simp [hqn_pos.ne', hn_pos.ne']]
    have hnorm_ra : ‖(r : ℂ) • a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
    set u : ℝ := 1 - r ^ 2 * ‖a‖ ^ 2
    have hu_pos : 0 < u := by dsimp only [u]; nlinarith [hr.1, hr.2, norm_nonneg a]
    have hF₂_int : (∫⁻ ξ, F₂ ξ ^ Q ∂(Complex.unitSphereMeasure n)) ^ (1 / Q) ≤
        ENNReal.ofReal (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s))) := by
      have h_eq : ∫⁻ ξ, F₂ ξ ^ Q ∂(Complex.unitSphereMeasure n) =
          ENNReal.ofReal (∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^
              (-((n : ℝ) + c)) ∂(Complex.unitSphereMeasure n)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_fr
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ξ ↦ ?_
        dsimp only [F₂]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hQ_pos.le,
          ← Real.rpow_mul (norm_nonneg _),
          show -(2 * s) * Q = -((n : ℝ) + c) by
            dsimp only [Q, c]; field_simp [hq_neg.ne']; ring]
      have hfr_bd := (hFR ((r : ℂ) • a) hra_mem).2
      rw [hnorm_ra] at hfr_bd
      rw [h_eq]
      calc (ENNReal.ofReal (∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^
              (-((n : ℝ) + c)) ∂(Complex.unitSphereMeasure n))) ^ (1 / Q)
          ≤ (ENNReal.ofReal (C₂ * u ^ (-c))) ^ (1 / Q) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfr_bd) (one_div_pos.mpr hQ_pos).le
        _ = ENNReal.ofReal ((C₂ * u ^ (-c)) ^ (1 / Q)) :=
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hu_pos.le _))
              (one_div_pos.mpr hQ_pos).le
        _ = ENNReal.ofReal (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s))) := by
            rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hu_pos.le _), ← Real.rpow_mul hu_pos.le,
              show 1 / Q = (-q) / (n : ℝ) by dsimp only [Q]; rw [one_div_div],
              show -c * ((-q) / (n : ℝ)) = -(q + 2 * s) by
                dsimp only [c]; field_simp [hq.ne, hq_neg.ne', hn_pos.ne']; ring]
    have hI_le :
        ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
          ∂(Complex.unitSphereMeasure n) ≤
          hardyNorm p' g ^ p * (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s))) := by
      have h_enn :
          ENNReal.ofReal (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n)) ≤
            ENNReal.ofReal
              (hardyNorm p' g ^ p * (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s)))) := by
        calc ENNReal.ofReal _ = ∫⁻ ξ, (F₁ * F₂) ξ ∂(Complex.unitSphereMeasure n) := hlhs_eq
          _ ≤ (∫⁻ ξ, F₁ ξ ^ P ∂(Complex.unitSphereMeasure n)) ^ (1 / P) *
                (∫⁻ ξ, F₂ ξ ^ Q ∂(Complex.unitSphereMeasure n)) ^ (1 / Q) := hhold
          _ ≤ ENNReal.ofReal (hardyNorm p' g ^ p) *
                ENNReal.ofReal (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s))) :=
              mul_le_mul' hF₁_int hF₂_int
          _ = ENNReal.ofReal
                (hardyNorm p' g ^ p * (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s)))) :=
              (ENNReal.ofReal_mul (Real.rpow_nonneg (hardyNorm_nonneg p' g) _)).symm
      have hgn := hardyNorm_nonneg p' g
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn
    have h1r_le_u : 1 - r ^ 2 ≤ u := by
      dsimp only [u]
      have ha1 : ‖a‖ ^ 2 ≤ 1 := by
        have := (mem_ball_zero_iff.mp ha).le
        nlinarith [norm_nonneg a]
      linarith [mul_le_of_le_one_right (sq_nonneg r) ha1]
    have h1a_le_u : 1 - ‖a‖ ^ 2 ≤ u := by
      dsimp only [u]
      have hr1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      linarith [mul_le_of_le_one_left (sq_nonneg ‖a‖) hr1]
    have hwt_le : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s ≤ u ^ (q + 2 * s) := by
      calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s
          ≤ u ^ (q + s) * u ^ s :=
            mul_le_mul (Real.rpow_le_rpow h1r.le h1r_le_u hqs)
              (Real.rpow_le_rpow h1a.le h1a_le_u hs0.le) (Real.rpow_nonneg h1a.le _)
              (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (q + 2 * s) := by rw [← Real.rpow_add hu_pos, show q + s + s = q + 2 * s by ring]
    have hu_cancel : u ^ (q + 2 * s) * u ^ (-(q + 2 * s)) = 1 := by
      rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
    have hexp_r : (1 - r ^ 2) ^ q * ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) =
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s := by
      rw [← mul_assoc, ← Real.rpow_add h1r]
    rw [hrew, ← mul_assoc, hexp_r]
    calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s *
          ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n)
        ≤ u ^ (q + 2 * s) *
            (hardyNorm p' g ^ p * (C₂ ^ ((-q) / (n : ℝ)) * u ^ (-(q + 2 * s)))) :=
          mul_le_mul hwt_le hI_le
            (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg hu_pos.le _)
      _ = C₂ ^ ((-q) / (n : ℝ)) * hardyNorm p' g ^ p *
            (u ^ (q + 2 * s) * u ^ (-(q + 2 * s))) := by
          ring
      _ = M ^ p := by rw [hu_cancel, mul_one, hMp]
  have hen : lpqsENorm p q s g ≤ ENNReal.ofReal M :=
    lpqsENorm_le_of_forall_slice_le hp hM_nn hg_diff.continuousOn hslice
  refine ⟨memHpqsSpace_iff.mpr ⟨hg_diff, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simpa only [lpqsNorm_def, ENNReal.toReal_ofReal hM_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hen

private lemma hpqsNorm_le_hardyNorm_nonneg {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hq : 0 ≤ q) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℂ (Fin n) → ℂ},
      MemHardySpace (p * (n : ℝ) / (q + (n : ℝ))) g →
      MemHpqsSpace p q s g ∧
        lpqsNorm p q s g ≤ C * hardyNorm (p * (n : ℝ) / (q + (n : ℝ))) g := by
  have _ : NeZero n := neZero_of_lt_natCast_t32 hs0 hsn
  have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have hqn_pos : 0 < q + (n : ℝ) := by linarith
  set p' : ℝ := p * (n : ℝ) / (q + (n : ℝ))
  have hp' : 0 < p' := by positivity
  set p₀ : ℝ := (n : ℝ) / (q + (n : ℝ))
  have hp₀0 : 0 < p₀ := div_pos hn_pos hqn_pos
  have hp₀1 : p₀ ≤ 1 := (div_le_one hqn_pos).mpr (by linarith)
  set C : ℝ := (2 : ℝ) ^ (q / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos two_pos _
  have hCp : C ^ p = (2 : ℝ) ^ q := by
    dsimp only [C]
    rw [← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hp.ne']
  refine ⟨C, hC_pos, fun {g} hg ↦ ?_⟩
  obtain ⟨hg_diff, hg_fin⟩ := memHardySpace_iff.mp hg
  set M : ℝ := C * hardyNorm p' g
  have hM_nn : 0 ≤ M := mul_nonneg hC_pos.le (hardyNorm_nonneg p' g)
  have hMp : M ^ p = (2 : ℝ) ^ q * hardyNorm p' g ^ p := by
    dsimp only [M]
    rw [Real.mul_rpow hC_pos.le (hardyNorm_nonneg p' g), hCp]
  have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ q *
          ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n) ≤ M ^ p := by
    intro r hr a ha
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
    have h1r2_le : (1 - r ^ 2) ^ q ≤ (2 : ℝ) ^ q * (1 - r) ^ q := by
      rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.mul_rpow (by linarith [hr.1]) h1r]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hq)
        (Real.rpow_nonneg h1r q)
    have hcont_gp : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) :=
      (hg_diff.continuousOn.comp_continuous
        ((continuous_const (y := r)).smul continuous_subtype_val)
        fun ξ ↦ by
          rw [mem_ball_zero_iff]
          change ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ < 1
          rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1]
          exact hr.2).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hint_gp : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p)
        (Complex.unitSphereMeasure n) :=
      hcont_gp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_sl := integrable_hpqs_slice hp s hr ha hg_diff.continuousOn
    have hpt_le : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s ≤
          ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p := fun ξ ↦ by
      have hmem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1]
        exact hr.2
      have hba := Complex.mapsTo_ballAutomorphism ha hmem
      have h1ba_pos :
          0 < 1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 :=
        one_sub_norm_sq_pos_t32 hba
      have h1ba_le1 :
          1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n))))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_le_one h1ba_pos.le h1ba_le1 hs0.le)
    have hint_drop := integral_mono hint_sl hint_gp hpt_le
    set ρ : ℝ := Real.sqrt r
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg r
    have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr.2)
    have hρ_sq : ρ ^ 2 = r := Real.sq_sqrt hr.1
    have hinterp := Complex.unitSphereMeasure_rpow_sq_mul_le_rpow hg_diff hp hp₀0 hp₀1 hρ0 hρ1
    have hexp_q : (1 - p₀) * (n : ℝ) / p₀ = q := by
      dsimp only [p₀]
      field_simp [hqn_pos.ne', hn_pos.ne']
      ring
    have hpp₀ : p * p₀ = p' := by dsimp only [p', p₀]; ring
    rw [hρ_sq, hexp_q, hpp₀] at hinterp
    have hslice_ρ := slice_integral_le_hardyNorm_rpow hp' hg_diff.continuousOn hg_fin ⟨hρ0, hρ1⟩
    have hrpow_ρ :
        (∫ ξ, ‖g (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p' ∂(Complex.unitSphereMeasure n)) ^
            (1 / p₀) ≤
          hardyNorm p' g ^ p := by
      calc (∫ ξ, ‖g (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p' ∂(Complex.unitSphereMeasure n)) ^
              (1 / p₀)
          ≤ (hardyNorm p' g ^ p') ^ (1 / p₀) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hslice_ρ (one_div_pos.mpr hp₀0).le
        _ = hardyNorm p' g ^ p := by
            rw [← Real.rpow_mul (hardyNorm_nonneg p' g),
              show p' * (1 / p₀) = p by
                dsimp only [p', p₀]; field_simp [hqn_pos.ne', hn_pos.ne']]
    have hint_drop_nn :
        0 ≤ ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (1 - r ^ 2) ^ q *
          ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n)
        ≤ (1 - r ^ 2) ^ q *
            ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) :=
          mul_le_mul_of_nonneg_left hint_drop (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) q)
      _ ≤ ((2 : ℝ) ^ q * (1 - r) ^ q) *
            ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) :=
          mul_le_mul_of_nonneg_right h1r2_le hint_drop_nn
      _ = (2 : ℝ) ^ q *
            ((1 - r) ^ q *
              ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
                ∂(Complex.unitSphereMeasure n)) := by
          ring
      _ ≤ (2 : ℝ) ^ q * hardyNorm p' g ^ p :=
          mul_le_mul_of_nonneg_left (hinterp.trans hrpow_ρ) (Real.rpow_nonneg two_pos.le q)
      _ = M ^ p := hMp.symm
  have hen : lpqsENorm p q s g ≤ ENNReal.ofReal M :=
    lpqsENorm_le_of_forall_slice_le hp hM_nn hg_diff.continuousOn hslice
  refine ⟨memHpqsSpace_iff.mpr ⟨hg_diff, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simpa only [lpqsNorm_def, ENNReal.toReal_ofReal hM_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hen

/-- Continuous inclusion `H^{pn/(q+n)}(B_n) ↪ H^{p,q,s}(B_n)` for `p > 0`, `0 < s < n`, and
`q + s ≥ 0`. -/
theorem hpqsNorm_le_hardyNorm_of_memHardySpace {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℂ (Fin n) → ℂ},
      MemHardySpace (p * (n : ℝ) / (q + (n : ℝ))) g →
      MemHpqsSpace p q s g ∧
        lpqsNorm p q s g ≤ C * hardyNorm (p * (n : ℝ) / (q + (n : ℝ))) g := by
  by_cases hq : q < 0
  · exact hpqsNorm_le_hardyNorm_neg hp hs0 hsn hqs hq
  · exact hpqsNorm_le_hardyNorm_nonneg hp hs0 hsn (not_lt.mp hq)

end HardyToHpqsEmbedding

/-! ### 2. Theorem 3.2: Compactness of `C_φ : H^{pn/(q+n)}(B_n) → H^{p,q,s}(B_n)` -/

section Theorem32Main

private lemma norm_cpow_ofReal_eq_t32 {z : ℂ} {a : ℝ} (hz : z ≠ 0) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma norm_cpow_ofReal_of_pos_t32 {z : ℂ} {a : ℝ} (ha : 0 < a) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne'), norm_zero, Real.zero_rpow ha.ne']
  · exact norm_cpow_ofReal_eq_t32 hz

private lemma testKernel_memHardySpace_uniform_bound {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s) :
    let p' : ℝ := p * (n : ℝ) / (q + (n : ℝ))
    let t : ℝ := |q| + p
    ∃ C > 0, ∀ b ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      MemHardySpace p' (testKernel p q t b) ∧ hardyNorm p' (testKernel p q t b) ≤ C := by
  intro p' t
  have _ : NeZero n := neZero_of_lt_natCast_t32 hs0 hsn
  have hn_pos : (0 : ℝ) < n := hs0.trans hsn
  have hqn_pos : 0 < q + (n : ℝ) := by linarith
  have hp' : 0 < p' := by dsimp only [p']; positivity
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set c : ℝ := p' * (|q| / p + 1)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have htc_eq : (t / p) * p' = c := by
    dsimp only [t, c]; field_simp [hp.ne']
  have hnc_eq : ((q + (n : ℝ) + t) / p) * p' = (n : ℝ) + c := by
    dsimp only [p', t, c]
    field_simp [hp.ne', hqn_pos.ne']
  obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_pos (n := n) hc_pos
  set C : ℝ := C₂ ^ (1 / p')
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₂ _
  have hCp' : C ^ p' = C₂ := by
    dsimp only [C]
    rw [← Real.rpow_mul hC₂.le, one_div_mul_cancel hp'.ne', Real.rpow_one]
  refine ⟨C, hC_pos, fun b hb ↦ ?_⟩
  have hb_diff := differentiableOn_testKernel (n := n) p q t hb
  have h1b : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos_t32 hb
  have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ (0 : ℝ) *
          ∫ ξ, ‖testKernel p q t b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p' *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^
                (0 : ℝ)
            ∂(Complex.unitSphereMeasure n) ≤ C ^ p' := by
    intro r hr a _
    simp only [Real.rpow_zero, one_mul, mul_one]
    have hnum_ne : ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1b.ne'
    have hqnt : 0 < q + (n : ℝ) + t := by linarith
    have hint_eq :
        ∫ ξ, ‖testKernel p q t b (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p'
            ∂(Complex.unitSphereMeasure n) =
          (1 - ‖b‖ ^ 2) ^ c *
            ∫ ξ, ‖1 - ⟪(r : ℂ) • b, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + c))
              ∂(Complex.unitSphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hinner : ‖1 - ⟪b, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ =
          ‖1 - ⟪(r : ℂ) • b, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm,
          norm_one_sub_inner_smul_sphere_t32 b r ξ]
      rw [testKernel_apply, norm_div, norm_cpow_ofReal_eq_t32 hnum_ne,
        norm_cpow_ofReal_of_pos_t32 (div_pos hqnt hp), Complex.norm_real,
        Real.norm_of_nonneg h1b.le,
        Real.div_rpow (Real.rpow_nonneg h1b.le _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul h1b.le, ← Real.rpow_mul (norm_nonneg _), htc_eq, hnc_eq,
        hinner, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
    have hrb_mem : (r : ℂ) • b ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      norm_ofReal_smul_mem_ball_t32 hr hb
    have hfr := (hFR ((r : ℂ) • b) hrb_mem).2
    have hnorm_rb : ‖(r : ℂ) • b‖ ^ 2 = r ^ 2 * ‖b‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
    rw [hnorm_rb] at hfr
    have h1rb_pos : 0 < 1 - r ^ 2 * ‖b‖ ^ 2 := by nlinarith [hr.1, hr.2, norm_nonneg b]
    have h1b_le : 1 - ‖b‖ ^ 2 ≤ 1 - r ^ 2 * ‖b‖ ^ 2 := by
      have hr1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      linarith [mul_le_of_le_one_left (sq_nonneg ‖b‖) hr1]
    have hpow_le : (1 - r ^ 2 * ‖b‖ ^ 2) ^ (-c) ≤ (1 - ‖b‖ ^ 2) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos h1b h1b_le (neg_nonpos.mpr hc_pos.le)
    rw [hint_eq, hCp']
    calc (1 - ‖b‖ ^ 2) ^ c *
          ∫ ξ, ‖1 - ⟪(r : ℂ) • b, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + c))
            ∂(Complex.unitSphereMeasure n)
        ≤ (1 - ‖b‖ ^ 2) ^ c * (C₂ * (1 - r ^ 2 * ‖b‖ ^ 2) ^ (-c)) :=
          mul_le_mul_of_nonneg_left hfr (Real.rpow_nonneg h1b.le _)
      _ ≤ (1 - ‖b‖ ^ 2) ^ c * (C₂ * (1 - ‖b‖ ^ 2) ^ (-c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC₂.le)
            (Real.rpow_nonneg h1b.le _)
      _ = C₂ * ((1 - ‖b‖ ^ 2) ^ c * (1 - ‖b‖ ^ 2) ^ (-c)) := by ring
      _ = C₂ := by rw [← Real.rpow_add h1b, add_neg_cancel, Real.rpow_zero, mul_one]
  have hen := lpqsENorm_le_of_forall_slice_le hp' hC_pos.le hb_diff.continuousOn hslice
  rw [lpqsENorm_zero_zero_eq_hardyENorm] at hen
  refine ⟨memHardySpace_iff.mpr ⟨hb_diff, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simpa only [hardyNorm_def, weightedHardyNorm_def, ← hardyENorm_def,
    ENNReal.toReal_ofReal hC_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hen

private lemma memHardySpace_sub {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : MemHardySpace p f) (hg : MemHardySpace p g) :
    MemHardySpace p (f - g) := by
  have hf' := memHpqsSpace_zero_zero_iff_memHardySpace.mpr hf
  have hg' := memHpqsSpace_zero_zero_iff_memHardySpace.mpr hg
  obtain ⟨hf_diff, hf_fin⟩ := memHpqsSpace_iff.mp hf'
  obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg'
  refine memHpqsSpace_zero_zero_iff_memHardySpace.mp
    (memHpqsSpace_iff.mpr ⟨hf_diff.sub hg_diff, ?_⟩)
  rw [sub_eq_add_neg]
  have hneg_fin : lpqsENorm p 0 0 (-g) < ⊤ := by rwa [lpqsENorm_neg]
  by_cases hp1 : 1 ≤ p
  · exact (lpqsENorm_add_le hp1 0 0 hf_diff.continuousOn hg_diff.continuousOn.neg).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf_fin, hneg_fin⟩)
  · have hp_le : p ≤ 1 := (not_le.mp hp1).le
    have hsum := lpqsENorm_add_rpow_le hp hp_le 0 0 (g := -g) hf_diff.continuousOn
    have hfin_pow : lpqsENorm p 0 0 f ^ p + lpqsENorm p 0 0 (-g) ^ p < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg hp.le hf_fin.ne,
          ENNReal.rpow_lt_top_of_nonneg hp.le hneg_fin.ne⟩
    have hrpow : ((lpqsENorm p 0 0 (f + -g)) ^ p) ^ (1 / p) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp).le (hsum.trans_lt hfin_pow).ne
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hrpow

/-- **Theorem 3.2 (Part 1)** (`arXiv:2505.08661`): if `C_φ` is compact from
`H^{pn/(q+n)}(B_n)` to `H^{p,q,s}(B_n)` for `p > 0`, `0 < s < n`, and `q + s ≥ 0`, then `φ`
satisfies the boundary condition `(3.1)`. -/
theorem theorem_3_2_part1 {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ)
    (hcomp : IsCompactCompOpHardyToHpqs (p * (n : ℝ) / (q + (n : ℝ))) p q s φ) :
    CompactBoundaryCondition φ := by
  have _ : NeZero n := neZero_of_lt_natCast_t32 hs0 hsn
  have hqn_pos : 0 < q + (n : ℝ) := by linarith
  rw [compactBoundaryCondition_iff]
  by_contra! hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot
  have hr_mem : ∀ j : ℕ, 1 - 1 / ((j : ℝ) + 2) ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hinv_pos : 0 < ((j : ℝ) + 2)⁻¹ := by positivity
    have hinv_le : ((j : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le two_pos hj2
    simp only [one_div]
    exact ⟨by linarith, by linarith⟩
  choose w hw_ball hw_norm hw_ratio using fun j : ℕ ↦ hcontra (1 - 1 / ((j : ℝ) + 2)) (hr_mem j)
  have hφ_tend : Tendsto (fun j ↦ ‖φ (w j)‖) atTop (𝓝 1) := by
    have h1_nonneg : ∀ j : ℕ, 0 ≤ 1 - ‖φ (w j)‖ := fun j ↦
      sub_nonneg.mpr (mem_ball_zero_iff.mp (hφ.mapsTo (hw_ball j))).le
    have h1_le : ∀ j : ℕ, 1 - ‖φ (w j)‖ ≤ (2 / ε) / ((j : ℝ) + 2) := fun j ↦ by
      have hw_lt : ‖w j‖ < 1 := mem_ball_zero_iff.mp (hw_ball j)
      have hφ_lt : ‖φ (w j)‖ < 1 := mem_ball_zero_iff.mp (hφ.mapsTo (hw_ball j))
      have h1φ : 0 < 1 - ‖φ (w j)‖ ^ 2 := by nlinarith [norm_nonneg (φ (w j))]
      have h1w_bd : 1 - ‖w j‖ ^ 2 ≤ 2 / ((j : ℝ) + 2) := by
        have hnw := hw_norm j
        simp only [div_eq_mul_inv] at hnw ⊢
        nlinarith [norm_nonneg (w j)]
      have hε_mul : ε * (1 - ‖φ (w j)‖ ^ 2) ≤ 1 - ‖w j‖ ^ 2 := (le_div_iff₀ h1φ).mp (hw_ratio j)
      have h1φ_sq : 1 - ‖φ (w j)‖ ^ 2 ≤ (2 / ε) / ((j : ℝ) + 2) := by
        calc 1 - ‖φ (w j)‖ ^ 2 ≤ (1 - ‖w j‖ ^ 2) / ε := (le_div_iff₀' hε).mpr hε_mul
          _ ≤ (2 / ((j : ℝ) + 2)) / ε := div_le_div_of_nonneg_right h1w_bd hε.le
          _ = (2 / ε) / ((j : ℝ) + 2) := by ring
      have h1φ_le : 1 - ‖φ (w j)‖ ≤ 1 - ‖φ (w j)‖ ^ 2 := by nlinarith [norm_nonneg (φ (w j))]
      exact h1φ_le.trans h1φ_sq
    have h_lim_rhs : Tendsto (fun j : ℕ ↦ (2 / ε) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h_sub_zero : Tendsto (fun j ↦ 1 - ‖φ (w j)‖) atTop (𝓝 0) :=
      squeeze_zero h1_nonneg h1_le h_lim_rhs
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sub_zero
  set p' : ℝ := p * (n : ℝ) / (q + (n : ℝ))
  set t : ℝ := |q| + p
  have ht : 0 < t := by positivity
  let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ↦ testKernel p q t (φ (w j))
  obtain ⟨Cg, _, hCg⟩ := testKernel_memHardySpace_uniform_bound (n := n) hp hs0 hsn hqs
  have hg_mem : ∀ j, MemHardySpace p' (g j) := fun j ↦
    (hCg (φ (w j)) (hφ.mapsTo (hw_ball j))).1
  have hg_norm : ∀ j, hardyNorm p' (g j) ≤ Cg := fun j ↦
    (hCg (φ (w j)) (hφ.mapsTo (hw_ball j))).2
  have hg_loc : TendstoLocallyUniformlyOn g 0 atTop (Metric.ball 0 1) :=
    tendstoLocallyUniformlyOn_testKernel_zero hp ht (fun j ↦ hφ.mapsTo (hw_ball j)) hφ_tend
  have hcomp_lim : Tendsto (fun j ↦ lpqsNorm p q s (compOp φ (g j))) atTop (𝓝 0) :=
    isCompactCompOpHardyToHpqs_tendsto_zero_of_isCompact hp hs0.le hφ.mapsTo hcomp hg_mem
      ⟨Cg, hg_norm⟩ hg_loc
  obtain ⟨Cpt, _, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs0.le
  obtain ⟨_, _, hbdd_op⟩ := isBoundedCompOpHardyToHpqs_iff.mp hcomp.isBounded
  set e : ℝ := (q + (n : ℝ)) / p
  have he_pos : 0 < e := div_pos hqn_pos hp
  have h_eps_le : ∀ j : ℕ, ε ^ e ≤ Cpt * lpqsNorm p q s (compOp φ (g j)) := fun j ↦ by
    have h1w : 0 < 1 - ‖w j‖ ^ 2 := one_sub_norm_sq_pos_t32 (hw_ball j)
    have h1φ : 0 < 1 - ‖φ (w j)‖ ^ 2 := one_sub_norm_sq_pos_t32 (hφ.mapsTo (hw_ball j))
    have heval := hpt (hbdd_op _ (hg_mem j)).1 (w j) (hw_ball j)
    have hdiag : ‖compOp φ (g j) (w j)‖ = (1 - ‖φ (w j)‖ ^ 2) ^ (-e) := by
      rw [compOp_apply]
      dsimp only [g]
      rw [testKernel_self hp (hφ.mapsTo (hw_ball j)), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg h1φ.le _)]
    rw [hdiag] at heval
    have h1w_pos : 0 < (1 - ‖w j‖ ^ 2) ^ e := Real.rpow_pos_of_pos h1w e
    have hmul := mul_le_mul_of_nonneg_right heval h1w_pos.le
    rw [div_mul_cancel₀ _ h1w_pos.ne'] at hmul
    have hlhs : ((1 - ‖w j‖ ^ 2) / (1 - ‖φ (w j)‖ ^ 2)) ^ e =
        (1 - ‖φ (w j)‖ ^ 2) ^ (-e) * (1 - ‖w j‖ ^ 2) ^ e := by
      rw [Real.div_rpow h1w.le h1φ.le, div_eq_mul_inv, ← Real.rpow_neg h1φ.le, mul_comm]
    have hε_pow : ε ^ e ≤ ((1 - ‖w j‖ ^ 2) / (1 - ‖φ (w j)‖ ^ 2)) ^ e :=
      Real.rpow_le_rpow hε.le (hw_ratio j) he_pos.le
    exact hε_pow.trans (hlhs ▸ hmul)
  have hrhs_lim : Tendsto (fun j ↦ Cpt * lpqsNorm p q s (compOp φ (g j))) atTop (𝓝 0) := by
    simpa using hcomp_lim.const_mul Cpt
  have hle_zero : ε ^ e ≤ 0 := ge_of_tendsto hrhs_lim (Eventually.of_forall h_eps_le)
  exact not_le.mpr (Real.rpow_pos_of_pos hε e) hle_zero

/-- **Theorem 3.2 (Part 2)** (`arXiv:2505.08661`): if `C_φ` is compact on `H^{pn/(q+n)}(B_n)`
for `p > 0`, `0 < s < n`, and `q + s ≥ 0`, then `C_φ` is compact from `H^{pn/(q+n)}(B_n)` to
`H^{p,q,s}(B_n)`. -/
theorem theorem_3_2_part2 {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hcomp : IsCompactCompOpOnHardy (p * (n : ℝ) / (q + (n : ℝ))) φ) :
    IsCompactCompOpHardyToHpqs (p * (n : ℝ) / (q + (n : ℝ))) p q s φ := by
  have _ : NeZero n := neZero_of_lt_natCast_t32 hs0 hsn
  have hn_pos : (0 : ℝ) < (n : ℝ) := hs0.trans hsn
  have hqn_pos : 0 < q + (n : ℝ) := by linarith
  set p' : ℝ := p * (n : ℝ) / (q + (n : ℝ))
  have hp' : 0 < p' := by dsimp only [p']; positivity
  obtain ⟨Cinc, hCinc, hinc⟩ := hpqsNorm_le_hardyNorm_of_memHardySpace (n := n) hp hs0 hsn hqs
  obtain ⟨Cop, hCop, hbdd_h⟩ := isBoundedCompOpOnHardy_iff.mp hcomp.isBounded
  refine (isCompactCompOpHardyToHpqs_iff).mpr ⟨?_, fun h hh hM ↦ ?_⟩
  · refine (isBoundedCompOpHardyToHpqs_iff).mpr ⟨Cinc * Cop, mul_pos hCinc hCop, fun g hg ↦ ?_⟩
    obtain ⟨hφg_hardy, hφg_norm⟩ := hbdd_h g hg
    obtain ⟨hφg_hpqs, hφg_le⟩ := hinc hφg_hardy
    refine ⟨hφg_hpqs, hφg_le.trans ?_⟩
    calc Cinc * hardyNorm p' (compOp φ g) ≤ Cinc * (Cop * hardyNorm p' g) :=
          mul_le_mul_of_nonneg_left hφg_norm hCinc.le
      _ = Cinc * Cop * hardyNorm p' g := by ring
  · obtain ⟨σ, g, hσ, hg_hardy, htend⟩ := (isCompactCompOpOnHardy_iff.mp hcomp).2 h hh hM
    refine ⟨σ, g, hσ, (hinc hg_hardy).1, ?_⟩
    have h_le : ∀ k : ℕ, lpqsNorm p q s (compOp φ (h (σ k)) - g) ≤
        Cinc * hardyNorm p' (compOp φ (h (σ k)) - g) := fun k ↦
      (hinc (memHardySpace_sub hp' (hbdd_h _ (hh (σ k))).1 hg_hardy)).2
    have h_rhs : Tendsto (fun k ↦ Cinc * hardyNorm p' (compOp φ (h (σ k)) - g)) atTop (𝓝 0) := by
      simpa using htend.const_mul Cinc
    exact squeeze_zero (fun _ ↦ lpqsNorm_nonneg _ _ _ _) h_le h_rhs

end Theorem32Main

/-! ### 3. Non-vacuity and negative boundary sanity checks on `B_2` -/

section NonVacuityChecks

private lemma halfContraction_isCompactCompOpOnHardy {p' : ℝ} (hp' : 0 < p') :
    IsCompactCompOpOnHardy p'
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ (1 / 2 : ℂ) • z) := by
  let φ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ (1 / 2 : ℂ) • z
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hφ₁ : IsHolomorphicSelfMap φ₁ := by
    refine (isHolomorphicSelfMap_iff).mpr
      ⟨(differentiable_id.const_smul (1 / 2 : ℂ)).differentiableOn, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [φ₁]
    rw [norm_smul, hnorm_half]
    linarith [norm_nonneg z]
  have hφ₁_smul : ∀ (r : ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      φ₁ (r • (ξ : EuclideanSpace ℂ (Fin 2))) = (r / 2) • (ξ : EuclideanSpace ℂ (Fin 2)) :=
    fun r ξ ↦ by
      dsimp only [φ₁]
      rw [← Complex.coe_smul r, smul_smul,
        show (1 / 2 : ℂ) * (r : ℂ) = ((r / 2 : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
  have hbdd : IsBoundedCompOpOnHpqs p' 0 0 φ₁ := by
    refine (isBoundedCompOpOnHpqs_iff).mpr ⟨1, one_pos, fun g hg ↦ ?_⟩
    obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg
    have hcomp_diff := hφ₁.compOp_differentiableOn hg_diff
    have hgn := lpqsNorm_nonneg p' 0 0 g
    have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (1 - r ^ 2) ^ (0 : ℝ) *
            ∫ ξ, ‖compOp φ₁ g (r • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ p' *
                (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ 2) ^
                  (0 : ℝ)
              ∂(Complex.unitSphereMeasure 2) ≤ lpqsNorm p' 0 0 g ^ p' := by
      intro r hr _ _
      simp only [Real.rpow_zero, one_mul, mul_one, compOp_apply]
      have hcongr :
          ∫ ξ, ‖g (φ₁ (r • (ξ : EuclideanSpace ℂ (Fin 2))))‖ ^ p' ∂(Complex.unitSphereMeasure 2) =
            ∫ ξ, ‖g ((r / 2) • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ p'
              ∂(Complex.unitSphereMeasure 2) :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [hφ₁_smul r ξ])
      have hmono := Complex.unitSphereMeasure_norm_rpow_mono hg_diff hp'
        (r₁ := r / 2) (r₂ := r) (by linarith [hr.1]) (by linarith [hr.1]) hr.2
      have hfin_h : hardyENorm p' g < ⊤ := by rwa [← lpqsENorm_zero_zero_eq_hardyENorm]
      have hbound := slice_integral_le_hardyNorm_rpow hp' hg_diff.continuousOn hfin_h hr
      rw [← lpqsNorm_zero_zero_eq_hardyNorm] at hbound
      exact hcongr.trans_le (hmono.trans hbound)
    have hen := lpqsENorm_le_of_forall_slice_le hp' hgn hcomp_diff.continuousOn hslice
    refine ⟨memHpqsSpace_iff.mpr ⟨hcomp_diff, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
    rw [ENNReal.toReal_ofReal hgn, ← lpqsNorm_def] at hto
    simpa only [one_mul] using hto
  have hcomp_hpqs : IsCompactCompOpOnHpqs p' 0 0 φ₁ := by
    refine isCompactCompOpOnHpqs_of_tendsto (n := 2) hp' le_rfl hbdd fun h hh _ hloc ↦ ?_
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc
      (Metric.closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num))
      (isCompact_closedBall 0 (1 / 2))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have h_ev := Metric.tendstoUniformlyOn_iff.mp hunif δ hδ
    filter_upwards [h_ev] with k hk
    have hk_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 2), ‖h k z‖ ≤ δ :=
      fun z hz ↦ by
        have hdist : dist (0 : ℂ) (h k z) < δ := hk z hz
        rw [dist_zero_left] at hdist
        exact hdist.le
    have hdiff_c := hφ₁.compOp_differentiableOn (memHpqsSpace_iff.mp (hh k)).1
    have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (1 - r ^ 2) ^ (0 : ℝ) *
            ∫ ξ, ‖compOp φ₁ (h k) (r • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ p' *
                (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ 2) ^
                  (0 : ℝ)
              ∂(Complex.unitSphereMeasure 2) ≤ δ ^ p' := by
      intro r hr a ha
      simp only [Real.rpow_zero, one_mul, mul_one]
      have hint_c := integrable_hpqs_slice hp' 0 hr ha hdiff_c.continuousOn
      simp only [Real.rpow_zero, mul_one] at hint_c
      have hpt : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          ‖compOp φ₁ (h k) (r • (ξ : EuclideanSpace ℂ (Fin 2)))‖ ^ p' ≤ δ ^ p' := fun ξ ↦ by
        have hmem_cb : φ₁ (r • (ξ : EuclideanSpace ℂ (Fin 2))) ∈
            Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) (1 / 2) := by
          rw [mem_closedBall_zero_iff]
          dsimp only [φ₁]
          rw [norm_smul, hnorm_half, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
            Real.norm_of_nonneg hr.1]
          linarith [hr.2]
        rw [compOp_apply]
        exact Real.rpow_le_rpow (norm_nonneg _) (hk_bd _ hmem_cb) hp'.le
      have hint_le := integral_mono hint_c (integrable_const (δ ^ p')) hpt
      simpa [Measure.real_def] using hint_le
    have hen := lpqsENorm_le_of_forall_slice_le hp' hδ.le hdiff_c.continuousOn hslice
    have hnorm_le : lpqsNorm p' 0 0 (compOp φ₁ (h k)) ≤ δ := by
      simpa only [lpqsNorm_def, ENNReal.toReal_ofReal hδ.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lpqsNorm_nonneg p' 0 0 _)]
    exact hnorm_le.trans_lt (half_lt_self hε)
  simpa only [isCompactCompOpOnHardy_iff, isBoundedCompOpOnHardy_iff,
    ← memHpqsSpace_zero_zero_iff_memHardySpace, ← lpqsNorm_zero_zero_eq_hardyNorm,
    ← isBoundedCompOpOnHpqs_iff, ← isCompactCompOpOnHpqs_iff] using hcomp_hpqs

/-- Non-vacuity check on `B_2`: `φ₁ z = (1 / 2 : ℂ) • z` is a holomorphic self-map with
`symbolSupNorm φ₁ ≤ 1 / 2` and satisfies `CompactBoundaryCondition φ₁`. -/
theorem halfContraction_isHolomorphicSelfMap_and_symbolSupNorm :
    let φ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ (1 / 2 : ℂ) • z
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
    have hne : ((fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖φ₁ z‖) '' Metric.ball 0 1).Nonempty :=
      ⟨_, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
    refine csSup_le hne fun _ ⟨z, hz, hzeq⟩ ↦ ?_
    rw [← hzeq]
    dsimp only [φ₁]
    rw [norm_smul, hnorm_half]
    linarith [mem_ball_zero_iff.mp hz]
  exact ⟨hφ₁, hsup, compactBoundaryCondition_of_symbolSupNorm_lt_one hφ₁.mapsTo (by linarith)⟩

/-- Joint non-vacuity check for Theorem 3.2 on `B_2` at `p = 2`, `q = 1`, `s = 1`, and
`φ₁ z = (1 / 2 : ℂ) • z`. -/
theorem theorem_3_2_nonvacuity_joint :
    let φ₁ : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ (1 / 2 : ℂ) • z
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ) ∧ (0 : ℝ) ≤ 1 + 1 ∧
      IsHolomorphicSelfMap φ₁ ∧
      IsCompactCompOpOnHardy ((2 : ℝ) * (2 : ℕ) / (1 + (2 : ℕ))) φ₁ ∧
      IsCompactCompOpHardyToHpqs ((2 : ℝ) * (2 : ℕ) / (1 + (2 : ℕ))) 2 1 1 φ₁ ∧
      CompactBoundaryCondition φ₁ := by
  intro φ₁
  have hp : (0 : ℝ) < 2 := by norm_num
  have hs0 : (0 : ℝ) < 1 := by norm_num
  have hsn : (1 : ℝ) < (2 : ℕ) := by norm_num
  have hqs : (0 : ℝ) ≤ 1 + 1 := by norm_num
  have hφ₁ : IsHolomorphicSelfMap φ₁ :=
    halfContraction_isHolomorphicSelfMap_and_symbolSupNorm.1
  have hcomp_hardy : IsCompactCompOpOnHardy ((2 : ℝ) * (2 : ℕ) / (1 + (2 : ℕ))) φ₁ :=
    halfContraction_isCompactCompOpOnHardy (by norm_num)
  have hcomp_to : IsCompactCompOpHardyToHpqs ((2 : ℝ) * (2 : ℕ) / (1 + (2 : ℕ))) 2 1 1 φ₁ :=
    theorem_3_2_part2 hp hs0 hsn hqs hcomp_hardy
  have hcb : CompactBoundaryCondition φ₁ :=
    theorem_3_2_part1 hp hs0 hsn hqs hφ₁ hcomp_to
  exact ⟨hp, hs0, hsn, hqs, hφ₁, hcomp_hardy, hcomp_to, hcb⟩

/-- Negative boundary check on `B_2`: the identity map violates `CompactBoundaryCondition`. -/
theorem id_not_compactBoundaryCondition :
    ¬ CompactBoundaryCondition (id : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) := by
  intro hcb
  obtain ⟨r, hr, hbd⟩ := (compactBoundaryCondition_iff.mp hcb) (1 / 2) (by norm_num)
  set t : ℝ := (r + 1) / 2
  have ht_gt : r < t := by dsimp only [t]; linarith [hr.2]
  have ht_pos : 0 < t := by dsimp only [t]; linarith [hr.1]
  have ht_lt : t < 1 := by dsimp only [t]; linarith [hr.2]
  set w : EuclideanSpace ℂ (Fin 2) := (t : ℂ) • EuclideanSpace.single 0 1
  have hw_norm : ‖w‖ = t := by
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hw_norm]
    exact ht_lt
  have hrw : r < ‖w‖ := hw_norm ▸ ht_gt
  have hratio := hbd w hw_ball hrw
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t32 hw_ball
  rw [id_eq, div_self h1w_pos.ne'] at hratio
  linarith

end NonVacuityChecks

end Papers.arxiv_2505_08661
