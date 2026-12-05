module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ChainContraction
public import Papers.arxiv_2512_24283.ComplexVolterraJet

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Picard-Lindelöf Theorem via Chain Contractions

Formalization of Sections 4.1 and 4.4–4.5 (Theorem `\label{PL_complex}`) of A. I. Bufetov and
I. I. Zavolokin, *On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping
Principle* (`arXiv:2512.24283`, `Picard-301225.tex`, lines 345–374
and 449–473), over any complex Banach space `E` and specialized to `Fin d → ℂ` equipped with the
supremum norm `‖v‖ = max_{j=1,...,d} |v_j|`:

1. **Nested images and step-contraction estimates** (Sections 4.4–4.5):
   `norm_complexPicardOp_sub_z₀_le_radius_mul`, `complexPicardOp_mapsTo_succ`,
   `complexJetBound_complexPicardOp_le`, `complexJetDist_complexPicardOp_le`,
   `complexPicardChain`, `complexPicardChain_space`, `complexPicardChain_scale`, and
   `complexPicard_isChainContraction`.
2. **Complex Picard-Lindelöf Theorem** (Section 4.1, Theorem `\label{PL_complex}`, and
   Section 4.5):
   - `complexPicard_existsUnique_fixedPt`, `complexPicardSolution`, `complexPicardSolution_spec`,
     and `eq_complexPicardSolution_of_isFixedPt`: existence and uniqueness of the fixed point
     `z^∞ ∈ ⋂ j, H_j`.
   - `complexPicardSolution_solves_cauchyProblem`: `z^∞` maps `U = Metric.ball t₀ α`
     holomorphically into `V = Metric.ball z₀ b`, solves `z(t₀) = z₀` and `z'(t) = F(t, z(t))`,
     and is unique among all holomorphic solutions `w : U → V` (and on `Metric.closedBall t₀ α`
     when `w` is continuous on the closed disc).
   - `complexPicardRawOp`, `complexPicardOpenOp`, `complexPicardOpenOp_apply`,
     `extendClosedBall_complexPicardOpenOp`, `hasDerivAt_complexPicardOpenOp`,
     `complexPicardRawOp_extendClosedBall`, and `iterate_complexPicardRawOp_eq`: Picard operator
     acting on arbitrary holomorphic maps `z : U → V`.
   - `complexPicard_tendsto_iterate`, `complexPicardOpen_tendsto_iterate`,
     `complexPicard_factorial_rate_le`, `complexPicardOpen_factorial_rate_le`,
     `complexPicard_const_factorial_rate_le`, `complexPicard_finSup`, and
     `complexPicard_nondegenerate_witness`: uniform convergence of Picard iterates and factorial
     convergence estimates both on `H_0` and for arbitrary holomorphic `z : U → V` (without even
     requiring `z(t₀) = z₀`, since `P` maps into `H_0` in one step).
   - `complexPicard_rate_M_counterexample`: counterexample showing that replacing `dist (P z) z` by
     `M` in the convergence rate bound fails for general initial curves `z ∈ H_0`.

## Main declarations

- `Papers.«arxiv-2512.24283».norm_complexPicardOp_sub_z₀_le_radius_mul`
- `Papers.«arxiv-2512.24283».complexPicardOp_mapsTo_succ`
- `Papers.«arxiv-2512.24283».complexJetBound_complexPicardOp_le`
- `Papers.«arxiv-2512.24283».complexJetDist_complexPicardOp_le`
- `Papers.«arxiv-2512.24283».complexPicardChain`
- `Papers.«arxiv-2512.24283».complexPicardChain_space`
- `Papers.«arxiv-2512.24283».complexPicardChain_scale`
- `Papers.«arxiv-2512.24283».complexPicard_isChainContraction`
- `Papers.«arxiv-2512.24283».complexPicard_existsUnique_fixedPt`
- `Papers.«arxiv-2512.24283».complexPicardSolution`
- `Papers.«arxiv-2512.24283».complexPicardSolution_spec`
- `Papers.«arxiv-2512.24283».eq_complexPicardSolution_of_isFixedPt`
- `Papers.«arxiv-2512.24283».complexPicardSolution_solves_cauchyProblem`
- `Papers.«arxiv-2512.24283».complexPicardRawOp`
- `Papers.«arxiv-2512.24283».complexPicardOpenOp`
- `Papers.«arxiv-2512.24283».complexPicardOpenOp_apply`
- `Papers.«arxiv-2512.24283».extendClosedBall_complexPicardOpenOp`
- `Papers.«arxiv-2512.24283».hasDerivAt_complexPicardOpenOp`
- `Papers.«arxiv-2512.24283».complexPicard_tendsto_iterate`
- `Papers.«arxiv-2512.24283».complexPicardOpen_tendsto_iterate`
- `Papers.«arxiv-2512.24283».complexPicard_factorial_rate_le`
- `Papers.«arxiv-2512.24283».complexPicardOpen_factorial_rate_le`
- `Papers.«arxiv-2512.24283».complexPicard_const_factorial_rate_le`
- `Papers.«arxiv-2512.24283».complexPicard_finSup`
- `Papers.«arxiv-2512.24283».complexPicard_nondegenerate_witness`
- `Papers.«arxiv-2512.24283».complexPicard_rate_M_counterexample`

## Source correspondence

- `Picard-301225.tex`, Section 4:
  - Section 4.1 (Theorem `\label{PL_complex}`, lines 362–369):
    `complexPicardSolution_solves_cauchyProblem`, `complexPicardRawOp`, `complexPicardOpenOp`,
    `complexPicardOpen_tendsto_iterate`, `complexPicardOpen_factorial_rate_le`,
    `complexPicard_finSup`, `complexPicard_nondegenerate_witness`,
    `complexPicard_rate_M_counterexample`.
  - Section 4.4 (lines 449–456): `norm_complexPicardOp_sub_z₀_le_radius_mul`,
    `complexPicardOp_mapsTo_succ`, `complexJetBound_complexPicardOp_le`.
  - Section 4.5 (lines 457–472): `complexJetDist_complexPicardOp_le`, `complexPicardChain`,
    `complexPicard_isChainContraction`, `complexPicard_existsUnique_fixedPt`,
    `complexPicard_tendsto_iterate`, `complexPicard_factorial_rate_le`,
    `complexPicard_const_factorial_rate_le`.

## Formalization notes

- In `Picard-301225.tex` (`arXiv:2512.24283v1`), Section 4.1 (line 368) and Section 4.5 (line 471),
  the convergence estimate for an arbitrary initial curve `z ∈ H_0` is stated with `M` in place
  of `d_0(P z, z)` (or `α M` when `z(t) ≡ z_0`, and `2 b` for `n ≥ 1` when `z : U → V` is only
  holomorphic on `U`). For `t_0 = 0`, `z_0 = 0`, `a = b = 1`, `L = 1/10`, `M = 1/100`,
  `F(t, z) = z/100`, and `z(t) = -t ∈ H_0`, one has `z^∞ = 0` and
  `d_0(z^1, z^∞) = 1/200 > e^{1/10} (1/10) (1/100)` (`complexPicard_rate_M_counterexample`),
  whereas `complexPicard_factorial_rate_le` holds with `d_0(P z, z)` and
  `complexPicardOpen_factorial_rate_le` holds with `2 b` on `U`.
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section ComplexNestedImagesAndChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}

/-- Uniform ball confinement bound `‖(complexPicardOp hF z) t - z₀‖ ≤ picardRadius a b M * M`
(Section 4.4, line 456). -/
theorem norm_complexPicardOp_sub_z₀_le_radius_mul (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖(complexPicardOp hF z) t - z₀‖ ≤ picardRadius a b M * M :=
  (norm_complexPicardOp_sub_z₀_le hF z t).trans
    ((mul_le_mul_of_nonneg_left (norm_sub_t₀_le_radius t) hF.M_pos.le).trans_eq (mul_comm _ _))

omit [CompleteSpace E] in
private lemma norm_segment_integral_lipschitz_le (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z w : ComplexPicardBase t₀ z₀ a b M) {C : ℝ} {j : ℕ}
    (hzw : ∀ s : Metric.closedBall t₀ (picardRadius a b M), ‖z s - w s‖ ≤ C * ‖s.1 - t₀‖ ^ j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖(t.1 - t₀) • ∫ u in (0 : ℝ)..1,
      (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
       complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
      (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ (j + 1) := by
  let proj := complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
  have hcont : Continuous (fun u : ℝ ↦ (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j) :=
    continuous_const.mul (continuous_id.pow j)
  have hnorm_int : ‖∫ u in (0 : ℝ)..1,
      (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
       complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
      ∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun u hu ↦ ?_) (hcont.intervalIntegrable 0 1)
    have hbz := complexProj_mem_box hF z (t₀ + (u : ℂ) • (t.1 - t₀))
    have hbw := complexProj_mem_box hF w (t₀ + (u : ℂ) • (t.1 - t₀))
    have hseg := complexSegment_mem_closedBall t ⟨hu.1.le, hu.2⟩
    have hproj_val := complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos hseg
    have hpt_norm : ‖(proj (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ = u * ‖t.1 - t₀‖ := by
      change ‖(complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
        (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ = u * ‖t.1 - t₀‖
      rw [hproj_val, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1.le]
    calc
      ‖complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
          complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀))‖
          ≤ L * ‖z (proj (t₀ + (u : ℂ) • (t.1 - t₀))) - w (proj (t₀ + (u : ℂ) • (t.1 - t₀)))‖ :=
        hF.lipschitzOn _ hbz.1 _ hbz.2 _ hbw.2
      _ ≤ L * (C * ‖(proj (t₀ + (u : ℂ) • (t.1 - t₀))).1 - t₀‖ ^ j) :=
        mul_le_mul_of_nonneg_left (hzw _) hF.L_nonneg
      _ = (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j := by rw [hpt_norm, mul_pow]; ring
  have hpow1 : (∫ u in (0 : ℝ)..1, u ^ j) = 1 / (j + 1 : ℝ) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (j + 1) / (j + 1 : ℝ)) (u ^ j) u := by
      intro u _
      have hne : (j : ℝ) + 1 ≠ 0 := by positivity
      have h1 := ((hasDerivAt_pow (j + 1) u).const_mul ((j + 1 : ℝ)⁻¹))
      convert h1 using 1
      · ext x; simp [div_eq_mul_inv, mul_comm]
      · rw [Nat.add_sub_cancel, Nat.cast_add_one]; field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.pow j).intervalIntegrable 0 1)
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_div, sub_zero] at hftc
    exact hftc
  have hpow_int : (∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j) =
      (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ j := by
    rw [intervalIntegral.integral_const_mul, hpow1]
    ring
  rw [norm_smul]
  calc
    ‖t.1 - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖
        ≤ ‖t.1 - t₀‖ * ∫ u in (0 : ℝ)..1, (L * C * ‖t.1 - t₀‖ ^ j) * u ^ j :=
      mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)
    _ = (L / (j + 1 : ℝ)) * C * ‖t.1 - t₀‖ ^ (j + 1) := by rw [hpow_int, pow_succ]; ring

private lemma norm_complexPicardOp_sub_le_div (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖complexPicardOp hF z t - complexPicardOp hF w t‖ ≤
      (L / (j + 1 : ℝ)) * complexJetDist t₀ z₀ a b M j z w * ‖t.1 - t₀‖ ^ (j + 1) := by
  have hseg_cont : Continuous (fun u : ℝ ↦ t₀ + (u : ℂ) • (t.1 - t₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hz_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF z).comp hseg_cont).intervalIntegrable 0 1
  have hw_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF w).comp hseg_cont).intervalIntegrable 0 1
  rw [complexPicardOp_apply_proj, complexPicardOp_apply_proj, add_sub_add_left_eq_sub, ← smul_sub,
    ← intervalIntegral.integral_sub hz_int hw_int]
  exact norm_segment_integral_lipschitz_le hF z w (norm_sub_le_complexJetDist hF hz hw) t

private lemma norm_complexPicardOp_iterate_sub_le (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z : ComplexPicardBase t₀ z₀ a b M} (hz : z ∈ complexJetSubspace hF j)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖complexPicardOp hF (complexPicardOp hF z) t - complexPicardOp hF z t‖ ≤
      (L / (j + 1 : ℝ)) * complexJetBound hF j z * ‖t.1 - t₀‖ ^ (j + 1) := by
  have hseg_cont : Continuous (fun u : ℝ ↦ t₀ + (u : ℂ) • (t.1 - t₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hx_int : IntervalIntegrable
      (fun u : ℝ ↦
        complexPicardIntegrand hF (complexPicardOp hF z) (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF (complexPicardOp hF z)).comp
      hseg_cont).intervalIntegrable 0 1
  have hy_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF z).comp hseg_cont).intervalIntegrable 0 1
  rw [complexPicardOp_apply_proj, complexPicardOp_apply_proj, add_sub_add_left_eq_sub, ← smul_sub,
    ← intervalIntegral.integral_sub hx_int hy_int]
  exact norm_segment_integral_lipschitz_le hF (complexPicardOp hF z) z
    (norm_complexPicardOp_sub_le_complexJetBound hF hz) t

/-- Level-advancing invariance: `complexPicardOp hF` maps `complexJetSubspace hF j` into
`complexJetSubspace hF (j + 1)` (Section 4.4, lines 450–454). -/
theorem complexPicardOp_mapsTo_succ (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ) :
    Set.MapsTo (complexPicardOp hF) (complexJetSubspace hF j) (complexJetSubspace hF (j + 1)) := by
  refine fun z hz ↦ ⟨(L / (j + 1 : ℝ)) * complexJetBound hF j z, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_complexPicardOp_iterate_sub_le hF hz t.1

/-- Jet-discrepancy contraction bound `C_{j+1}(F, P z) ≤ (L / (j + 1)) * C_j(F, z)` for
`z ∈ H_j`. -/
theorem complexJetBound_complexPicardOp_le (hF : ComplexPicardHyp F t₀ z₀ a b L M) {j : ℕ}
    {z : ComplexPicardBase t₀ z₀ a b M} (hz : z ∈ complexJetSubspace hF j) :
    complexJetBound hF (j + 1) (complexPicardOp hF z) ≤
      (L / (j + 1 : ℝ)) * complexJetBound hF j z := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_complexPicardOp_iterate_sub_le hF hz t.1

/-- Step-shifting Lipschitz bound `d_{j+1}(P z, P w) ≤ (L / (j + 1)) * d_j(z, w)` for
`z, w ∈ H_j` (Section 4.5, lines 459–463). -/
theorem complexJetDist_complexPicardOp_le (hF : ComplexPicardHyp F t₀ z₀ a b L M) (j : ℕ)
    {z w : ComplexPicardBase t₀ z₀ a b M}
    (hz : z ∈ complexJetSubspace hF j) (hw : w ∈ complexJetSubspace hF j) :
    complexJetDist t₀ z₀ a b M (j + 1) (complexPicardOp hF z) (complexPicardOp hF w) ≤
      (L / (j + 1 : ℝ)) * complexJetDist t₀ z₀ a b M j z w := by
  have : Nonempty (OffCenterComplex t₀ (picardRadius a b M)) :=
    nonempty_offCenterComplex hF.picardRadius_pos
  refine ciSup_le fun t ↦ ?_
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr t.2)) (j + 1))]
  exact norm_complexPicardOp_sub_le_div hF hz hw t.1

/-- Decreasing chain `(H_j, d_j)_{j ≥ 0}` of complex jet-vanishing subspaces on
`ComplexPicardBase t₀ z₀ a b M` with constant inclusion modulus `picardRadius a b M`. -/
noncomputable def complexPicardChain (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    Metric.DecreasingChain (ComplexPicardBase t₀ z₀ a b M) where
  space := complexJetSubspace hF
  space_zero := rfl
  antitone := complexJetSubspace_antitone hF
  scale := fun _ ↦ picardRadius a b M
  scale_pos := fun _ ↦ picardRadius_pos hF.a_pos hF.b_pos hF.M_pos
  instMetric := fun j ↦ complexJetMetricSpace hF j
  instComplete := fun j ↦ completeSpace_complexJetSubspace hF j
  dist_le_scale_mul_dist := fun j z w ↦ complexJetDist_le_mul_succ hF j z.2 w.2

@[simp]
theorem complexPicardChain_space (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    (complexPicardChain hF).space = complexJetSubspace hF :=
  rfl

@[simp]
theorem complexPicardChain_scale (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    (complexPicardChain hF).scale = fun _ ↦ picardRadius a b M :=
  rfl

/-- For `0 < L`, the complex Picard operator `complexPicardOp hF` is a
`Metric.IsChainContraction` along `complexPicardChain hF` with step rates
`fun j ↦ L / j` (`rate (j + 1) = L / (j + 1)`, Section 4.5, lines 458–465). -/
theorem complexPicard_isChainContraction (hF : ComplexPicardHyp F t₀ z₀ a b L M) (hL : 0 < L) :
    Metric.IsChainContraction (complexPicardChain hF) (complexPicardOp hF)
      (fun j : ℕ ↦ L / (j : ℝ)) := by
  refine Metric.IsChainContraction.of_limsup_lt_one (fun j ↦ by positivity)
    (complexPicardOp_mapsTo_succ hF)
    (fun j z w ↦ (complexJetDist_complexPicardOp_le hF j z.2 w.2).trans_eq
      (by
        change (L / (j + 1 : ℝ)) * complexJetDist t₀ z₀ a b M j z.1 w.1 =
          (L / ((j + 1 : ℕ) : ℝ)) * complexJetDist t₀ z₀ a b M j z.1 w.1
        rw [Nat.cast_add_one])) ?_
  have htend0 : Filter.Tendsto (fun j : ℕ ↦ picardRadius a b M * (L / ((j : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv, mul_assoc] using (h1.const_mul L).const_mul (picardRadius a b M)
  have htend_ereal : Filter.Tendsto
      (fun j : ℕ ↦ ((picardRadius a b M * (L / ((j : ℝ) + 1)) : ℝ) : EReal))
      Filter.atTop (nhds (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp htend0
  simp only [complexPicardChain_scale, Nat.cast_add_one]
  rw [htend_ereal.limsup_eq]
  exact EReal.coe_lt_coe_iff.mpr zero_lt_one

end ComplexNestedImagesAndChain

section ComplexPicardLindelofTheorem

section RawOperator

/-- Raw complex Picard segment-integral operator acting on arbitrary functions `z : ℂ → E`,
mapping `t ∈ Metric.closedBall t₀ α` to
`z₀ + (t - t₀) • ∫ u in (0 : ℝ)..1, if t₀ + u • (t - t₀) ∈ Metric.ball t₀ α then F(...) else 0`
and `0` outside `Metric.closedBall t₀ α`. -/
noncomputable def complexPicardRawOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E → E) (t₀ : ℂ) (z₀ : E) (α : ℝ) (z : ℂ → E) (t : ℂ) : E :=
  @ite _ (t ∈ Metric.closedBall t₀ α) (Classical.propDecidable _)
    (z₀ + (t - t₀) • ∫ u in (0 : ℝ)..1,
      @ite _ (t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ α) (Classical.propDecidable _)
        (F (t₀ + (u : ℂ) • (t - t₀)) (z (t₀ + (u : ℂ) • (t - t₀)))) 0)
    0

end RawOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}

/-- Existence and uniqueness of a fixed point `z^∞ ∈ ⋂ j, H_j` for the complex Picard operator
`complexPicardOp hF` for every `0 ≤ L` (Section 4.1 / Section 4.5, lines 362–369 and 466–470). -/
theorem complexPicard_existsUnique_fixedPt (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    ∃! z_inf : ComplexPicardBase t₀ z₀ a b M,
      Function.IsFixedPt (complexPicardOp hF) z_inf ∧ z_inf ∈ ⋂ j, complexJetSubspace hF j := by
  have : Nonempty (ComplexPicardBase t₀ z₀ a b M) := ⟨ComplexPicardBase.const hF.b_pos.le⟩
  rcases eq_or_lt_of_le hF.L_nonneg with hL0 | hLpos
  · let z_inf := complexPicardOp hF (ComplexPicardBase.const hF.b_pos.le)
    have hconst_op : ∀ z : ComplexPicardBase t₀ z₀ a b M, complexPicardOp hF z = z_inf := by
      intro z
      have hdist : dist (complexPicardOp hF z) z_inf ≤ 0 := by
        calc
          dist (complexPicardOp hF z) (complexPicardOp hF (ComplexPicardBase.const hF.b_pos.le))
              ≤ picardRadius a b M * L * dist z (ComplexPicardBase.const hF.b_pos.le) :=
            dist_complexPicardOp_le hF z _
          _ = 0 := by rw [show picardRadius a b M * L = 0 from by rw [← hL0, mul_zero], zero_mul]
      exact dist_le_zero.mp hdist
    have hfix : Function.IsFixedPt (complexPicardOp hF) z_inf := hconst_op z_inf
    have hmem : z_inf ∈ ⋂ j, complexJetSubspace hF j := by
      rw [Set.mem_iInter]
      intro j
      cases j with
      | zero => exact Set.mem_univ _
      | succ j =>
        refine ⟨0, ?_⟩
        rintro _ ⟨t, rfl⟩
        rw [hfix.eq]; simp
    refine ⟨z_inf, ⟨hfix, hmem⟩, ?_⟩
    rintro w ⟨hw, -⟩
    rw [← hw.eq, hconst_op w]
  · let hC := complexPicard_isChainContraction hF hLpos
    refine ⟨hC.fixedPt, ⟨hC.isFixedPt_fixedPt, hC.fixedPt_mem_iInter⟩, ?_⟩
    rintro w ⟨hw, -⟩
    exact hC.eq_fixedPt_of_isFixedPt hw

/-- The unique complex Picard fixed point `z^∞ ∈ ComplexPicardBase t₀ z₀ a b M`. -/
noncomputable def complexPicardSolution (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    ComplexPicardBase t₀ z₀ a b M :=
  (complexPicard_existsUnique_fixedPt hF).choose

/-- Fixed-point and jet-regularity specification of `complexPicardSolution hF`. -/
theorem complexPicardSolution_spec (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    Function.IsFixedPt (complexPicardOp hF) (complexPicardSolution hF) ∧
      complexPicardSolution hF ∈ ⋂ j, complexJetSubspace hF j :=
  (complexPicard_existsUnique_fixedPt hF).choose_spec.1

/-- Uniqueness of `complexPicardSolution hF` among all fixed points of `complexPicardOp hF`. -/
theorem eq_complexPicardSolution_of_isFixedPt (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    {z : ComplexPicardBase t₀ z₀ a b M} (hz : Function.IsFixedPt (complexPicardOp hF) z) :
    z = complexPicardSolution hF := by
  have : Nonempty (ComplexPicardBase t₀ z₀ a b M) := ⟨ComplexPicardBase.const hF.b_pos.le⟩
  rcases eq_or_lt_of_le hF.L_nonneg with hL0 | hLpos
  · have hdist : dist z (complexPicardSolution hF) ≤ 0 := by
      calc
        dist z (complexPicardSolution hF)
            = dist (complexPicardOp hF z) (complexPicardOp hF (complexPicardSolution hF)) := by
          rw [hz.eq, (complexPicardSolution_spec hF).1.eq]
        _ ≤ picardRadius a b M * L * dist z (complexPicardSolution hF) :=
          dist_complexPicardOp_le hF _ _
        _ = 0 := by rw [show picardRadius a b M * L = 0 from by rw [← hL0, mul_zero], zero_mul]
    exact dist_le_zero.mp hdist
  · let hC := complexPicard_isChainContraction hF hLpos
    have hfix_eq : hC.fixedPt = complexPicardSolution hF :=
      (complexPicard_existsUnique_fixedPt hF).unique
        ⟨hC.isFixedPt_fixedPt, hC.fixedPt_mem_iInter⟩ (complexPicardSolution_spec hF)
    exact (hC.eq_fixedPt_of_isFixedPt hz).trans hfix_eq

/-- **Complex Picard-Lindelöf Theorem — Holomorphic Cauchy Problem & Uniqueness**
(Section 4.1, Theorem `\label{PL_complex}`, lines 362–369): extending `complexPicardSolution hF`
to `ℂ` via `extendClosedBall` produces a map `z^∞ : ℂ → E` that is continuous on
`Metric.closedBall t₀ α`, holomorphic on `U = Metric.ball t₀ α`, maps `U` into
`V = Metric.ball z₀ b`, satisfies `z^∞(t₀) = z₀` and `(z^∞)'(t) = F(t, z^∞(t))` on `U`, is
unique among all holomorphic solutions `w : U → V`, and agrees on `Metric.closedBall t₀ α` with
any holomorphic solution `w : U → V` continuous on `Metric.closedBall t₀ α`. -/
theorem complexPicardSolution_solves_cauchyProblem (hF : ComplexPicardHyp F t₀ z₀ a b L M) :
    let α := picardRadius a b M
    let U := Metric.ball t₀ α
    let UBar := Metric.closedBall t₀ α
    let zExt : ℂ → E := extendClosedBall (complexPicardSolution hF).toFun
    zExt t₀ = z₀ ∧
      ContinuousOn zExt UBar ∧
      (∀ t ∈ UBar, ‖zExt t - z₀‖ ≤ b) ∧
      (∀ t ∈ U, zExt t ∈ Metric.ball z₀ b) ∧
      (∀ t ∈ U, HasDerivAt zExt (F t (zExt t)) t) ∧
      DifferentiableOn ℂ zExt U ∧
      (∀ w : ℂ → E, DifferentiableOn ℂ w U →
        w t₀ = z₀ → (∀ t ∈ U, w t ∈ Metric.ball z₀ b) →
        (∀ t ∈ U, HasDerivAt w (F t (w t)) t) → ∀ t ∈ U, w t = zExt t) ∧
      (∀ w : ℂ → E, ContinuousOn w UBar → DifferentiableOn ℂ w U →
        w t₀ = z₀ → (∀ t ∈ U, w t ∈ Metric.ball z₀ b) →
        (∀ t ∈ U, HasDerivAt w (F t (w t)) t) → ∀ t ∈ UBar, w t = zExt t) := by
  let α := picardRadius a b M
  let U := Metric.ball t₀ α
  let UBar := Metric.closedBall t₀ α
  let zSol := complexPicardSolution hF
  let zExt : ℂ → E := extendClosedBall zSol.toFun
  have ht₀_cl : t₀ ∈ UBar := Metric.mem_closedBall_self hF.picardRadius_pos.le
  have hfix := (complexPicardSolution_spec hF).1
  have hz₀ : zExt t₀ = z₀ := by
    change extendClosedBall zSol.toFun t₀ = z₀
    rw [extendClosedBall_coe zSol.toFun ⟨t₀, ht₀_cl⟩]
    exact zSol.at_t₀ ⟨t₀, ht₀_cl⟩ rfl
  have hcont_ubar : ContinuousOn zExt UBar := by
    refine ContinuousOn.congr (f := fun t : ℂ ↦
        zSol (complexBallProj t₀ α hF.picardRadius_pos t)) ?_ fun t ht ↦ ?_
    · exact (zSol.toFun.continuous.comp
        (continuous_complexBallProj t₀ α hF.picardRadius_pos)).continuousOn
    · have hproj : complexBallProj t₀ α hF.picardRadius_pos t = ⟨t, ht⟩ :=
        Subtype.ext (complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos ht)
      change extendClosedBall zSol.toFun t = zSol (complexBallProj t₀ α hF.picardRadius_pos t)
      rw [hproj, extendClosedBall_coe zSol.toFun ⟨t, ht⟩]
  have hclosed_ball : ∀ t ∈ UBar, ‖zExt t - z₀‖ ≤ b := by
    intro t ht
    change ‖extendClosedBall zSol.toFun t - z₀‖ ≤ b
    rw [extendClosedBall_coe zSol.toFun ⟨t, ht⟩]
    exact zSol.mem_closedBall ⟨t, ht⟩
  have hopen_ball : ∀ t ∈ U, zExt t ∈ Metric.ball z₀ b := by
    intro t ht
    have ht_cl : t ∈ UBar := Metric.ball_subset_closedBall ht
    have ht_lt : ‖t - t₀‖ < α := by simpa [dist_eq_norm] using Metric.mem_ball.mp ht
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖extendClosedBall zSol.toFun t - z₀‖ < b
    rw [extendClosedBall_coe zSol.toFun ⟨t, ht_cl⟩]
    have hfix_pt : (complexPicardOp hF zSol) ⟨t, ht_cl⟩ = zSol ⟨t, ht_cl⟩ :=
      congrFun (congrArg (fun c : ComplexPicardBase t₀ z₀ a b M ↦ (c : _ → E)) hfix.eq) ⟨t, ht_cl⟩
    rw [← hfix_pt]
    calc
      ‖(complexPicardOp hF zSol) ⟨t, ht_cl⟩ - z₀‖ ≤ M * ‖t - t₀‖ :=
        norm_complexPicardOp_sub_z₀_le hF zSol ⟨t, ht_cl⟩
      _ < M * α := mul_lt_mul_of_pos_left ht_lt hF.M_pos
      _ ≤ b := by linarith [picardRadius_mul_le (a := a) (b := b) hF.M_pos]
  have hderiv : ∀ t ∈ U, HasDerivAt zExt (F t (zExt t)) t := by
    intro t ht
    have ht_cl : t ∈ UBar := Metric.ball_subset_closedBall ht
    have hd := hasDerivAt_complexPicardOp hF zSol ht
    have hfn : extendClosedBall (complexPicardOp hF zSol).toFun = zExt := by
      change extendClosedBall (complexPicardOp hF zSol).toFun = extendClosedBall zSol.toFun
      rw [hfix.eq]
    rw [hfn] at hd
    have hval : zExt t = zSol ⟨t, ht_cl⟩ := extendClosedBall_coe zSol.toFun ⟨t, ht_cl⟩
    rwa [← hval] at hd
  have hdiff : DifferentiableOn ℂ zExt U :=
    fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have huniq_open : ∀ w : ℂ → E, DifferentiableOn ℂ w U →
      w t₀ = z₀ → (∀ t ∈ U, w t ∈ Metric.ball z₀ b) →
      (∀ t ∈ U, HasDerivAt w (F t (w t)) t) → ∀ t ∈ U, w t = zExt t := by
    intro w hw_diff hw₀ hw_ball hw_ode t ht
    by_cases ht0 : t = t₀
    · rw [ht0, hw₀, hz₀]
    · set r : ℝ := ‖t - t₀‖
      have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr ht0)
      have hr_lt : r < α := by simpa [r, dist_eq_norm] using Metric.mem_ball.mp ht
      let v : ℂ := ((1 / r : ℝ) : ℂ) • (t - t₀)
      have hv_norm : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr),
          one_div_mul_cancel hr.ne']
      let γ : ℝ → ℂ := fun τ ↦ t₀ + (τ : ℂ) • v
      have hγ_cont : Continuous γ :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
      have hγ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) r, γ τ ∈ U := by
        intro τ hτ
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp [γ]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hτ.1, hv_norm, mul_one]
        exact hτ.2.trans_lt hr_lt
      have hdiff_cont : ContinuousOn (fun s : ℂ ↦ w s - zExt s) U :=
        hw_diff.continuousOn.sub hdiff.continuousOn
      have hu_cont : Continuous
          (fun τ : Set.Icc (0 : ℝ) r ↦ ‖w (γ τ.1) - zExt (γ τ.1)‖) :=
        continuous_norm.comp
          (hdiff_cont.comp_continuous (hγ_cont.comp continuous_subtype_val)
            fun τ ↦ hγ_mem τ.1 τ.2)
      let u : C(Set.Icc (0 : ℝ) r, ℝ) :=
        ⟨fun τ ↦ ‖w (γ τ.1) - zExt (γ τ.1)‖, hu_cont⟩
      have hu0 : 0 ≤ u ⟨0, Set.left_mem_Icc.mpr hr.le⟩ :=
        norm_nonneg (w (γ 0) - zExt (γ 0))
      have hF_cont_U : ContinuousOn (fun s : ℂ ↦ F s (w s) - F s (zExt s)) U := by
        have hbox_w : ∀ s ∈ U, (s, w s) ∈ complexSpaceTimeBox t₀ z₀ a b := fun s hs ↦
          ⟨Metric.mem_closedBall.mpr
              ((Metric.mem_ball.mp hs).le.trans (picardRadius_le_left a b M)),
            Metric.ball_subset_closedBall (hw_ball s hs)⟩
        have hbox_z : ∀ s ∈ U, (s, zExt s) ∈ complexSpaceTimeBox t₀ z₀ a b := fun s hs ↦
          ⟨Metric.mem_closedBall.mpr
              ((Metric.mem_ball.mp hs).le.trans (picardRadius_le_left a b M)),
            Metric.ball_subset_closedBall (hopen_ball s hs)⟩
        have hFw : ContinuousOn (fun s : ℂ ↦ F s (w s)) U :=
          hF.continuousOn.comp (continuousOn_id.prodMk hw_diff.continuousOn) hbox_w
        have hFz : ContinuousOn (fun s : ℂ ↦ F s (zExt s)) U :=
          hF.continuousOn.comp (continuousOn_id.prodMk hdiff.continuousOn) hbox_z
        exact hFw.sub hFz
      have hu_ineq : ∀ τ : Set.Icc (0 : ℝ) r,
          u τ - L * ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) ≤ 0 * τ.1 ^ 0 := by
        intro τ
        have hIcc_sub : Set.Icc (0 : ℝ) τ.1 ⊆ Set.Icc (0 : ℝ) r :=
          Set.Icc_subset_Icc_right τ.2.2
        have hseg_cont : ContinuousOn (fun s : ℝ ↦ w (γ s) - zExt (γ s)) (Set.Icc 0 τ.1) :=
          hdiff_cont.comp hγ_cont.continuousOn fun s hs ↦ hγ_mem s (hIcc_sub hs)
        have hseg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) τ.1,
            HasDerivAt (fun s : ℝ ↦ w (γ s) - zExt (γ s))
              (v • (F (γ s) (w (γ s)) - F (γ s) (zExt (γ s)))) s := by
          intro s hs
          have hsU : γ s ∈ U := hγ_mem s (hIcc_sub (Set.Ioo_subset_Icc_self hs))
          have hlin : HasDerivAt γ v s := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) s :=
              Complex.ofRealCLM.hasDerivAt
            simpa [γ] using ((h1.smul_const v).const_add t₀)
          have hdw := (hw_ode (γ s) hsU).scomp_of_eq s hlin rfl
          have hdz := (hderiv (γ s) hsU).scomp_of_eq s hlin rfl
          exact (hdw.sub hdz).congr_deriv (by rw [smul_sub])
        have hint : IntervalIntegrable
            (fun s : ℝ ↦ v • (F (γ s) (w (γ s)) - F (γ s) (zExt (γ s))))
            MeasureTheory.volume 0 τ.1 := by
          have hcont_uIcc : ContinuousOn
              (fun s : ℝ ↦ v • (F (γ s) (w (γ s)) - F (γ s) (zExt (γ s))))
              (Set.uIcc 0 τ.1) := by
            rw [Set.uIcc_of_le τ.2.1]
            exact continuousOn_const.smul
              (hF_cont_U.comp hγ_cont.continuousOn fun s hs ↦ hγ_mem s (hIcc_sub hs))
          exact hcont_uIcc.intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le τ.2.1
          hseg_cont hseg_deriv hint
        have hγ0 : γ 0 = t₀ := by simp [γ]
        have hdiff_eq : w (γ τ.1) - zExt (γ τ.1) =
            ∫ s in (0 : ℝ)..τ.1, v • (F (γ s) (w (γ s)) - F (γ s) (zExt (γ s))) := by
          rw [hftc, hγ0, hw₀, hz₀, sub_self, sub_zero]
        have hu_cont_int : Continuous (fun s : ℝ ↦ L * u (Set.projIcc 0 r hr.le s)) :=
          continuous_const.mul (u.continuous.comp (continuous_projIcc (h := hr.le)))
        have hnorm_int : ‖∫ s in (0 : ℝ)..τ.1,
              v • (F (γ s) (w (γ s)) - F (γ s) (zExt (γ s)))‖ ≤
            ∫ s in (0 : ℝ)..τ.1, L * u (Set.projIcc 0 r hr.le s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le τ.2.1
            (Filter.Eventually.of_forall fun s hs ↦ ?_) (hu_cont_int.intervalIntegrable 0 τ.1)
          have hs_icc : s ∈ Set.Icc (0 : ℝ) r := hIcc_sub ⟨hs.1.le, hs.2⟩
          have hsU : γ s ∈ U := hγ_mem s hs_icc
          have hproj_s : Set.projIcc 0 r hr.le s = ⟨s, hs_icc⟩ :=
            Set.projIcc_of_mem hr.le hs_icc
          have hu_s : u (Set.projIcc 0 r hr.le s) = ‖w (γ s) - zExt (γ s)‖ := by
            rw [hproj_s]; rfl
          rw [norm_smul, hv_norm, one_mul, hu_s]
          exact hF.lipschitzOn (γ s)
            (Metric.mem_closedBall.mpr
              ((Metric.mem_ball.mp hsU).le.trans (picardRadius_le_left a b M)))
            (w (γ s)) (Metric.ball_subset_closedBall (hw_ball (γ s) hsU))
            (zExt (γ s)) (Metric.ball_subset_closedBall (hopen_ball (γ s) hsU))
        have hu_le : u τ ≤ L * ∫ s in (0 : ℝ)..τ.1, u (Set.projIcc 0 r hr.le s) := by
          change ‖w (γ τ.1) - zExt (γ τ.1)‖ ≤ _
          rw [hdiff_eq, ← intervalIntegral.integral_const_mul]
          exact hnorm_int
        linarith
      have hbound := volterra_ray_bound hr hF.L_nonneg le_rfl 0 u hu0 hu_ineq
      have hγr : γ r = t := by
        dsimp [γ, v]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hr.ne', Complex.ofReal_one,
          one_mul, add_sub_cancel]
      have hu_r : u ⟨r, Set.right_mem_Icc.mpr hr.le⟩ = ‖w t - zExt t‖ := by
        change ‖w (γ r) - zExt (γ r)‖ = ‖w t - zExt t‖
        rw [hγr]
      rw [hu_r, zero_mul, zero_mul] at hbound
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)
  refine ⟨hz₀, hcont_ubar, hclosed_ball, hopen_ball, hderiv, hdiff, huniq_open, ?_⟩
  intro w hw_cont hw_diff hw₀ hw_ball hw_ode
  have heq_open : Set.EqOn w zExt U := huniq_open w hw_diff hw₀ hw_ball hw_ode
  exact Set.EqOn.of_subset_closure heq_open hw_cont hcont_ubar Metric.ball_subset_closedBall
    (closure_ball t₀ hF.picardRadius_pos.ne').symm.subset

private lemma seg_mem_ball_of_mem_Ioo {t₀ : ℂ} {α : ℝ} (hα : 0 < α)
    {t : ℂ} (ht : t ∈ Metric.closedBall t₀ α) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ α := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hu.1]
  have ht_le : ‖t - t₀‖ ≤ α := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
  calc
    u * ‖t - t₀‖ ≤ u * α := mul_le_mul_of_nonneg_left ht_le hu.1.le
    _ < 1 * α := mul_lt_mul_of_pos_right hu.2 hα
    _ = α := one_mul α

omit [CompleteSpace E] in
private lemma complexPicardOpen_integrand_spec (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b) :
    let U := Metric.ball t₀ (picardRadius a b M)
    let g : ℂ → E := fun s ↦ @ite _ (s ∈ U) (Classical.propDecidable _) (F s (z s)) 0
    ContinuousOn g U ∧ DifferentiableOn ℂ g U ∧ ∀ s : ℂ, ‖g s‖ ≤ M := by
  classical
  let U := Metric.ball t₀ (picardRadius a b M)
  let g : ℂ → E := fun s ↦ @ite _ (s ∈ U) (Classical.propDecidable _) (F s (z s)) 0
  have hU_a : U ⊆ Metric.ball t₀ a := fun s hs ↦
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (picardRadius_le_left a b M))
  have hg_diff : DifferentiableOn ℂ g U := by
    have hFz : DifferentiableOn ℂ (fun s : ℂ ↦ F s (z s)) U :=
      hF.differentiableOn.comp (differentiableOn_id.prodMk hz_diff)
        fun s hs ↦ ⟨hU_a hs, hz_ball s hs⟩
    exact hFz.congr fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hg_cont : ContinuousOn g U := hg_diff.continuousOn
  have hg_norm : ∀ s : ℂ, ‖g s‖ ≤ M := by
    intro s
    by_cases hs : s ∈ U
    · rw [show g s = F s (z s) from ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      exact hF.norm_le s (Metric.ball_subset_closedBall (hU_a hs))
        (z s) (Metric.ball_subset_closedBall (hz_ball s hs))
    · rw [show g s = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hs, norm_zero]
      exact hF.M_pos.le
  exact ⟨hg_cont, hg_diff, hg_norm⟩

/-- The complex Picard integral operator acting on an arbitrary holomorphic map
`z : Metric.ball t₀ α → Metric.ball z₀ b` (extended to `ℂ → E`), producing an element of
`ComplexPicardBase t₀ z₀ a b M` (Section 4.1, lines 360–369). -/
noncomputable def complexPicardOpenOp (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b) :
    ComplexPicardBase t₀ z₀ a b M :=
  let α := picardRadius a b M
  let U := Metric.ball t₀ α
  let g : ℂ → E := fun s ↦ @ite _ (s ∈ U) (Classical.propDecidable _) (F s (z s)) 0
  { toFun :=
      { toFun := fun t ↦ complexPicardRawOp F t₀ z₀ α z t.1
        continuous_toFun := by
          classical
          have hspec := complexPicardOpen_integrand_spec hF z hz_diff hz_ball
          have hval : (fun t : Metric.closedBall t₀ α ↦ complexPicardRawOp F t₀ z₀ α z t.1) =
              fun t : Metric.closedBall t₀ α ↦
                z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t.1 - t₀)) := by
            ext t
            exact ite_eq_left_iff.mpr fun h ↦ absurd t.2 h
          rw [hval]
          have hint_cont : Continuous (fun t : Metric.closedBall t₀ α ↦
              ∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t.1 - t₀))) := by
            refine intervalIntegral.continuous_of_dominated_interval
              (F := fun (t : Metric.closedBall t₀ α) (u : ℝ) ↦ g (t₀ + (u : ℂ) • (t.1 - t₀)))
              (bound := fun _ ↦ M) (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
              ?_ ?_ intervalIntegrable_const ?_
            · intro t
              rw [Set.uIoc_of_le zero_le_one,
                ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
              have hcont_u : ContinuousOn
                  (fun u : ℝ ↦ g (t₀ + (u : ℂ) • (t.1 - t₀))) (Set.Ioo 0 1) :=
                hspec.1.comp
                  ((continuous_const.add
                    ((Complex.continuous_ofReal.comp continuous_id).smul
                      continuous_const)).continuousOn)
                  fun u hu ↦ seg_mem_ball_of_mem_Ioo hF.picardRadius_pos t.2 hu
              exact hcont_u.aestronglyMeasurable measurableSet_Ioo
            · exact fun _ ↦ Filter.Eventually.of_forall fun u _ ↦ hspec.2.2 _
            · have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 1 :=
                MeasureTheory.ae_iff.mpr (by simp)
              filter_upwards [hae] with u hu1 hu_ioc
              rw [Set.uIoc_of_le zero_le_one] at hu_ioc
              have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_ioc.1, lt_of_le_of_ne hu_ioc.2 hu1⟩
              exact hspec.1.comp_continuous
                (continuous_const.add
                  (continuous_const.mul (continuous_subtype_val.sub continuous_const)))
                fun t ↦ seg_mem_ball_of_mem_Ioo hF.picardRadius_pos t.2 hu_ioo
          exact continuous_const.add
            ((continuous_subtype_val.sub continuous_const).smul hint_cont) }
    at_t₀ := fun t ht ↦ by
      classical
      change complexPicardRawOp F t₀ z₀ α z t.1 = z₀
      unfold complexPicardRawOp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd t.2 h, ht, sub_self, zero_smul, add_zero]
    mem_closedBall := fun t ↦ by
      classical
      have hspec := complexPicardOpen_integrand_spec hF z hz_diff hz_ball
      change ‖complexPicardRawOp F t₀ z₀ α z t.1 - z₀‖ ≤ b
      unfold complexPicardRawOp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd t.2 h, add_sub_cancel_left, norm_smul]
      have hint : ‖∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t.1 - t₀))‖ ≤ M := by
        have h1' : ‖∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t.1 - t₀))‖ ≤ M * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (0 : ℝ)) (b := 1)
            fun u _ ↦ hspec.2.2 _
        simpa only [sub_zero, abs_one, mul_one] using h1'
      calc
        ‖t.1 - t₀‖ * ‖∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t.1 - t₀))‖
            ≤ ‖t.1 - t₀‖ * M := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
        _ ≤ α * M := mul_le_mul_of_nonneg_right (norm_sub_t₀_le_radius t) hF.M_pos.le
        _ ≤ b := picardRadius_mul_le hF.M_pos
    differentiableOn := by
      classical
      have hspec := complexPicardOpen_integrand_spec hF z hz_diff hz_ball
      intro t ht
      have hd := (hasDerivAt_segmentIntegral hspec.2.1 ht).const_add z₀
      refine hd.differentiableAt.differentiableWithinAt.congr (fun w hw ↦ ?_) ?_
      · have hw_cl : w ∈ Metric.closedBall t₀ α := Metric.ball_subset_closedBall hw
        rw [extendClosedBall_coe _ ⟨w, hw_cl⟩]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hw_cl h
      · have ht_cl : t ∈ Metric.closedBall t₀ α := Metric.ball_subset_closedBall ht
        rw [extendClosedBall_coe _ ⟨t, ht_cl⟩]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ht_cl h }

/-- Pointwise evaluation of `complexPicardOpenOp` on `Metric.closedBall t₀ (picardRadius a b M)`. -/
@[simp]
theorem complexPicardOpenOp_apply (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    (complexPicardOpenOp hF z hz_diff hz_ball) t =
      complexPicardRawOp F t₀ z₀ (picardRadius a b M) z t.1 :=
  rfl

/-- `extendClosedBall` of `complexPicardOpenOp hF z hz_diff hz_ball` agrees globally on `ℂ` with
`complexPicardRawOp F t₀ z₀ (picardRadius a b M) z`. -/
@[simp]
theorem extendClosedBall_complexPicardOpenOp (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b) :
    extendClosedBall (complexPicardOpenOp hF z hz_diff hz_ball).toFun =
      complexPicardRawOp F t₀ z₀ (picardRadius a b M) z := by
  classical
  ext t
  by_cases ht : t ∈ Metric.closedBall t₀ (picardRadius a b M)
  · rw [extendClosedBall_coe _ ⟨t, ht⟩]
    rfl
  · have hnot : ¬∃ x : Metric.closedBall t₀ (picardRadius a b M), x.1 = t := by
      rintro ⟨x, rfl⟩
      exact ht x.2
    change Function.extend Subtype.val
      (complexPicardOpenOp hF z hz_diff hz_ball).toFun 0 t =
      complexPicardRawOp F t₀ z₀ (picardRadius a b M) z t
    rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm

/-- Complex derivative of `complexPicardOpenOp hF z hz_diff hz_ball` on `Metric.ball t₀ α`. -/
theorem hasDerivAt_complexPicardOpenOp (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b)
    {t : ℂ} (ht : t ∈ Metric.ball t₀ (picardRadius a b M)) :
    HasDerivAt (extendClosedBall (complexPicardOpenOp hF z hz_diff hz_ball).toFun)
      (F t (z t)) t := by
  classical
  let α := picardRadius a b M
  let U := Metric.ball t₀ α
  let g : ℂ → E := fun s ↦ @ite _ (s ∈ U) (Classical.propDecidable _) (F s (z s)) 0
  have hspec := complexPicardOpen_integrand_spec hF z hz_diff hz_ball
  have hd := (hasDerivAt_segmentIntegral hspec.2.1 ht).const_add z₀
  have hgt : g t = F t (z t) := ite_eq_left_iff.mpr fun h ↦ absurd ht h
  rw [← hgt, extendClosedBall_complexPicardOpenOp]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw
  have hw_cl : w ∈ Metric.closedBall t₀ α := Metric.ball_subset_closedBall hw
  exact ite_eq_left_iff.mpr fun h ↦ absurd hw_cl h

/-- Compatibility of `complexPicardRawOp` with `extendClosedBall` for `w : ComplexPicardBase`. -/
theorem complexPicardRawOp_extendClosedBall (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (w : ComplexPicardBase t₀ z₀ a b M) :
    complexPicardRawOp F t₀ z₀ (picardRadius a b M) (extendClosedBall w.toFun) =
      extendClosedBall (complexPicardOp hF w).toFun := by
  classical
  let α := picardRadius a b M
  ext t
  by_cases ht : t ∈ Metric.closedBall t₀ α
  · rw [extendClosedBall_coe _ ⟨t, ht⟩]
    change complexPicardRawOp F t₀ z₀ α (extendClosedBall w.toFun) t =
      (complexPicardOp hF w) ⟨t, ht⟩
    rw [complexPicardOp_apply]
    unfold complexPicardRawOp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 1 := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hae] with u hu1 hu_ioc
    rw [Set.uIoc_of_le zero_le_one] at hu_ioc
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_ioc.1, lt_of_le_of_ne hu_ioc.2 hu1⟩
    have hs_ball : t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ α :=
      seg_mem_ball_of_mem_Ioo hF.picardRadius_pos ht hu_ioo
    have hs_cl : t₀ + (u : ℂ) • (t - t₀) ∈ Metric.closedBall t₀ α :=
      Metric.ball_subset_closedBall hs_ball
    have hproj : complexBallProj t₀ α hF.picardRadius_pos (t₀ + (u : ℂ) • (t - t₀)) =
        ⟨t₀ + (u : ℂ) • (t - t₀), hs_cl⟩ :=
      Subtype.ext (complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos hs_cl)
    have hite :
        (@ite E (t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ α) (Classical.propDecidable _)
          (F (t₀ + (u : ℂ) • (t - t₀)) (extendClosedBall w.toFun (t₀ + (u : ℂ) • (t - t₀)))) 0) =
        F (t₀ + (u : ℂ) • (t - t₀)) (extendClosedBall w.toFun (t₀ + (u : ℂ) • (t - t₀))) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hs_ball h
    rw [hite]
    congr 1
    calc
      extendClosedBall w.toFun (t₀ + (u : ℂ) • (t - t₀))
          = w ⟨t₀ + (u : ℂ) • (t - t₀), hs_cl⟩ :=
          extendClosedBall_coe w.toFun ⟨t₀ + (u : ℂ) • (t - t₀), hs_cl⟩
      _ = w (complexBallProj t₀ α hF.picardRadius_pos (t₀ + (u : ℂ) • (t - t₀))) := by rw [hproj]
  · have hnot : ¬∃ x : Metric.closedBall t₀ α, x.1 = t := by
      rintro ⟨x, rfl⟩
      exact ht x.2
    change complexPicardRawOp F t₀ z₀ α (extendClosedBall w.toFun) t =
      Function.extend Subtype.val (complexPicardOp hF w).toFun 0 t
    rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Iterates `(complexPicardRawOp ...)^[k + 1] z` coincide on `ℂ` with `extendClosedBall` of the
`H_0`-iterates `(complexPicardOp hF)^[k] (complexPicardOpenOp hF z hz_diff hz_ball)`. -/
theorem iterate_complexPicardRawOp_eq (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b)
    (k : ℕ) :
    (complexPicardRawOp F t₀ z₀ (picardRadius a b M))^[k + 1] z =
      extendClosedBall
        ((complexPicardOp hF)^[k] (complexPicardOpenOp hF z hz_diff hz_ball)).toFun := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact (extendClosedBall_complexPicardOpenOp hF z hz_diff hz_ball).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      complexPicardRawOp_extendClosedBall hF
        ((complexPicardOp hF)^[k] (complexPicardOpenOp hF z hz_diff hz_ball)),
      ← Function.iterate_succ_apply' (complexPicardOp hF) k
        (complexPicardOpenOp hF z hz_diff hz_ball)]

omit [CompleteSpace E] in
private lemma intervalIntegrable_complexPicardOpen (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (w : ℂ → E)
    (hw_diff : DifferentiableOn ℂ w (Metric.ball t₀ (picardRadius a b M)))
    (hw_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), w t ∈ Metric.ball z₀ b)
    {t : ℂ} (ht : t ∈ Metric.closedBall t₀ (picardRadius a b M)) :
    IntervalIntegrable
      (fun u : ℝ ↦
        @ite _ (t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ (picardRadius a b M))
          (Classical.propDecidable _)
          (F (t₀ + (u : ℂ) • (t - t₀)) (w (t₀ + (u : ℂ) • (t - t₀)))) 0)
      MeasureTheory.volume 0 1 := by
  classical
  have hspec := complexPicardOpen_integrand_spec hF w hw_diff hw_ball
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hcont : ContinuousOn
      (fun u : ℝ ↦
        @ite _ (t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ (picardRadius a b M))
          (Classical.propDecidable _)
          (F (t₀ + (u : ℂ) • (t - t₀)) (w (t₀ + (u : ℂ) • (t - t₀)))) 0)
      (Set.Ioo 0 1) :=
    hspec.1.comp ((continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)).continuousOn)
      fun u hu ↦ seg_mem_ball_of_mem_Ioo hF.picardRadius_pos ht hu
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ ↦
        @ite _ (t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ (picardRadius a b M))
          (Classical.propDecidable _)
          (F (t₀ + (u : ℂ) • (t - t₀)) (w (t₀ + (u : ℂ) • (t - t₀)))) 0)
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  exact (intervalIntegrable_const (c := M)).1.mono' hmeas
    (Filter.Eventually.of_forall fun u ↦ hspec.2.2 _)

/-- **Complex Picard-Lindelöf Theorem — Uniform Convergence of Iterates** (Section 4.1 / 4.5,
lines 366–368 and 466): for every initial curve `z : ComplexPicardBase t₀ z₀ a b M`, the Picard
iterates `(complexPicardOp hF)^[n] z` converge uniformly to `complexPicardSolution hF`. -/
theorem complexPicard_tendsto_iterate (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ComplexPicardBase t₀ z₀ a b M) :
    Filter.Tendsto (fun n ↦ (complexPicardOp hF)^[n] z)
      Filter.atTop (nhds (complexPicardSolution hF)) := by
  have : Nonempty (ComplexPicardBase t₀ z₀ a b M) := ⟨ComplexPicardBase.const hF.b_pos.le⟩
  rcases eq_or_lt_of_le hF.L_nonneg with hL0 | hLpos
  · have hconst_op : ∀ w : ComplexPicardBase t₀ z₀ a b M,
        complexPicardOp hF w = complexPicardSolution hF := by
      intro w
      have hdist : dist (complexPicardOp hF w) (complexPicardSolution hF) ≤ 0 := by
        calc
          dist (complexPicardOp hF w) (complexPicardSolution hF)
              = dist (complexPicardOp hF w) (complexPicardOp hF (complexPicardSolution hF)) := by
            rw [(complexPicardSolution_spec hF).1.eq]
          _ ≤ picardRadius a b M * L * dist w (complexPicardSolution hF) :=
            dist_complexPicardOp_le hF _ _
          _ = 0 := by rw [show picardRadius a b M * L = 0 from by rw [← hL0, mul_zero], zero_mul]
      exact dist_le_zero.mp hdist
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m = m + 1 by omega, Function.iterate_succ_apply', hconst_op, dist_self]
    exact hε
  · let hC := complexPicard_isChainContraction hF hLpos
    have hfix_eq : hC.fixedPt = complexPicardSolution hF :=
      (complexPicard_existsUnique_fixedPt hF).unique
        ⟨hC.isFixedPt_fixedPt, hC.fixedPt_mem_iInter⟩ (complexPicardSolution_spec hF)
    have ht0 := (@Metric.tendsto_atTop _ _
      (complexJetMetricSpace hF 0).toPseudoMetricSpace).mp
      (hC.tendsto_iteratePt z 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ht0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    change complexJetDist t₀ z₀ a b M 0 ((complexPicardOp hF)^[n + 0] z) hC.fixedPt < ε at h1
    rw [Nat.add_zero, complexJetDist_zero_eq_dist hF.picardRadius_pos, hfix_eq] at h1
    exact h1

/-- Uniform convergence on `Metric.closedBall t₀ α` of the Picard iterates
`(complexPicardRawOp F t₀ z₀ α)^[n] z` starting from any holomorphic function `z : U → V`
(Section 4.1, Theorem `\label{PL_complex}`, lines 365–367; the condition `z t₀ = z₀` is not
needed because the first iterate already lies in `H_0`). -/
theorem complexPicardOpen_tendsto_iterate (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b) :
    TendstoUniformlyOn
      (fun n ↦ (complexPicardRawOp F t₀ z₀ (picardRadius a b M))^[n] z)
      (extendClosedBall (complexPicardSolution hF).toFun)
      Filter.atTop (Metric.closedBall t₀ (picardRadius a b M)) := by
  let z₁ := complexPicardOpenOp hF z hz_diff hz_ball
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (complexPicard_tendsto_iterate hF z₁) ε hε)
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N + 1 + k = (N + k) + 1 by omega,
    iterate_complexPicardRawOp_eq hF z hz_diff hz_ball (N + k),
    extendClosedBall_coe _ ⟨t, ht⟩, extendClosedBall_coe _ ⟨t, ht⟩, dist_eq_norm]
  exact ((complexPicardSolution hF).norm_sub_le_dist ((complexPicardOp hF)^[N +
    k] z₁) ⟨t, ht⟩).trans_lt
    (by rw [dist_comm]; exact hN (N + k) (Nat.le_add_right N k))

/-- **Complex Picard-Lindelöf Theorem — Factorial Convergence Rate** (Section 4.1 / 4.5,
lines 368 and 471): for every initial curve `z : ComplexPicardBase t₀ z₀ a b M` and every
`n : ℕ`, `dist z^∞ (P^[n] z) ≤ exp(α L) * ((α L)^n / n!) * dist (P z) z`. -/
theorem complexPicard_factorial_rate_le (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ComplexPicardBase t₀ z₀ a b M) (n : ℕ) :
    dist (complexPicardSolution hF) ((complexPicardOp hF)^[n] z) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        dist (complexPicardOp hF z) z := by
  have : Nonempty (ComplexPicardBase t₀ z₀ a b M) := ⟨ComplexPicardBase.const hF.b_pos.le⟩
  rcases eq_or_lt_of_le hF.L_nonneg with hL0 | hLpos
  · have hconst_op : ∀ w : ComplexPicardBase t₀ z₀ a b M,
        complexPicardOp hF w = complexPicardSolution hF := by
      intro w
      have hdist : dist (complexPicardOp hF w) (complexPicardSolution hF) ≤ 0 := by
        calc
          dist (complexPicardOp hF w) (complexPicardSolution hF)
              = dist (complexPicardOp hF w) (complexPicardOp hF (complexPicardSolution hF)) := by
            rw [(complexPicardSolution_spec hF).1.eq]
          _ ≤ picardRadius a b M * L * dist w (complexPicardSolution hF) :=
            dist_complexPicardOp_le hF _ _
          _ = 0 := by rw [show picardRadius a b M * L = 0 from by rw [← hL0, mul_zero], zero_mul]
      exact dist_le_zero.mp hdist
    cases n with
    | zero =>
      have hexp : Real.exp (picardRadius a b M * L) *
          ((picardRadius a b M * L) ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1 := by
        rw [show picardRadius a b M * L = 0 from by rw [← hL0, mul_zero]]; simp
      rw [hexp, one_mul, Function.iterate_zero_apply, ← hconst_op z]
    | succ n =>
      rw [Function.iterate_succ_apply', hconst_op, dist_self]
      have hfac : 0 ≤ (picardRadius a b M * L) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg hF.picardRadius_pos.le hF.L_nonneg) _)
          (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hfac) dist_nonneg
  · let hC := complexPicard_isChainContraction hF hLpos
    have hfix_eq : hC.fixedPt = complexPicardSolution hF :=
      (complexPicard_existsUnique_fixedPt hF).unique
        ⟨hC.isFixedPt_fixedPt, hC.fixedPt_mem_iInter⟩ (complexPicardSolution_spec hF)
    have hrate := hC.dist_fixedPt_iterate_factorial_le (fun _ ↦ rfl)
      (fun _ ↦ by simp [Nat.cast_add_one]) hF.picardRadius_pos hF.L_nonneg z n
    change complexJetDist t₀ z₀ a b M 0 hC.fixedPt ((complexPicardOp hF)^[n] z) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        complexJetDist t₀ z₀ a b M 0 ((complexPicardOp hF)^[1] z)
          ((complexPicardOp hF)^[0] z) at hrate
    rw [complexJetDist_zero_eq_dist hF.picardRadius_pos,
      complexJetDist_zero_eq_dist hF.picardRadius_pos, hfix_eq] at hrate
    simpa only [Function.iterate_one, Function.iterate_zero_apply] using hrate

/-- Factorial convergence rates for Picard iterates starting from any holomorphic function
`z : U → V` (Section 4.1, Theorem `\label{PL_complex}`, lines 365–368; the condition
`z t₀ = z₀` is not needed because the first iterate already lies in `H_0`):
1. From step `1` onward (`z₁ := complexPicardOpenOp hF z hz_diff hz_ball ∈ H_0`),
   `dist z^∞ (P^[k] z₁) ≤ exp(α L) * ((α L)^k / k!) * dist (P z₁) z₁` for all `k : ℕ`.
2. For all `n ≥ 1` and all `t ∈ Metric.closedBall t₀ α`,
   `‖(complexPicardRawOp F t₀ z₀ α)^[n] z t - z^∞ t‖ ≤ exp(α L) * ((α L)^n / n!) * (2 * b)`. -/
theorem complexPicardOpen_factorial_rate_le (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ℂ → E)
    (hz_diff : DifferentiableOn ℂ z (Metric.ball t₀ (picardRadius a b M)))
    (hz_ball : ∀ t ∈ Metric.ball t₀ (picardRadius a b M), z t ∈ Metric.ball z₀ b) :
    let z₁ := complexPicardOpenOp hF z hz_diff hz_ball
    (∀ k : ℕ,
      dist (complexPicardSolution hF) ((complexPicardOp hF)^[k] z₁) ≤
        Real.exp (picardRadius a b M * L) *
          ((picardRadius a b M * L) ^ k / (k.factorial : ℝ)) *
          dist (complexPicardOp hF z₁) z₁) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ t ∈ Metric.closedBall t₀ (picardRadius a b M),
        ‖(complexPicardRawOp F t₀ z₀ (picardRadius a b M))^[n] z t -
            extendClosedBall (complexPicardSolution hF).toFun t‖ ≤
          Real.exp (picardRadius a b M * L) *
            ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) * (2 * b)) := by
  classical
  let α := picardRadius a b M
  let U := Metric.ball t₀ α
  let UBar := Metric.closedBall t₀ α
  let z₁ := complexPicardOpenOp hF z hz_diff hz_ball
  let zExt : ℂ → E := extendClosedBall (complexPicardSolution hF).toFun
  refine ⟨fun k ↦ complexPicard_factorial_rate_le hF z₁ k, ?_⟩
  have hsol_props := complexPicardSolution_solves_cauchyProblem hF
  have hzExt_cl : ∀ s ∈ UBar, ‖zExt s - z₀‖ ≤ b := hsol_props.2.2.1
  have hzExt_ball : ∀ s ∈ U, zExt s ∈ Metric.ball z₀ b := hsol_props.2.2.2.1
  have hzExt_fix : complexPicardRawOp F t₀ z₀ α zExt = zExt := by
    have hfix_op : extendClosedBall (complexPicardOp hF (complexPicardSolution hF)).toFun =
      zExt := by
      change extendClosedBall (complexPicardOp hF (complexPicardSolution hF)).toFun =
        extendClosedBall (complexPicardSolution hF).toFun
      rw [(complexPicardSolution_spec hF).1.eq]
    exact (complexPicardRawOp_extendClosedBall hF (complexPicardSolution hF)).trans hfix_op
  have hpt_bound : ∀ m : ℕ, ∀ t ∈ UBar,
      ‖(complexPicardRawOp F t₀ z₀ α)^[m + 1] z t - zExt t‖ ≤
        ((L * ‖t - t₀‖) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have ht_cl : t ∈ Metric.closedBall t₀ α := ht
      rw [Function.iterate_one, ← hzExt_fix]
      unfold complexPicardRawOp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_cl h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht_cl h, add_sub_add_left_eq_sub, ← smul_sub]
      simp only [smul_eq_mul]
      have hint1 := intervalIntegrable_complexPicardOpen hF z hz_diff hz_ball ht_cl
      have hint2 := intervalIntegrable_complexPicardOpen hF zExt
        hsol_props.2.2.2.2.2.1 hzExt_ball ht_cl
      have hint1' : IntervalIntegrable
          (fun u : ℝ ↦ @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
            (F (t₀ + (u : ℂ) * (t - t₀)) (z (t₀ + (u : ℂ) * (t - t₀)))) 0)
          MeasureTheory.volume 0 1 := by
        simpa only [smul_eq_mul] using hint1
      have hint2' : IntervalIntegrable
          (fun u : ℝ ↦ @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
            (F (t₀ + (u : ℂ) * (t - t₀)) (zExt (t₀ + (u : ℂ) * (t - t₀)))) 0)
          MeasureTheory.volume 0 1 := by
        simpa only [smul_eq_mul] using hint2
      rw [← intervalIntegral.integral_sub hint1' hint2', norm_smul]
      have hnorm_int : ‖∫ u in (0 : ℝ)..1,
            (@ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (z (t₀ + (u : ℂ) * (t - t₀)))) 0 -
            @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (zExt (t₀ + (u : ℂ) * (t - t₀)))) 0)‖ ≤
          L * (2 * b) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (f := fun u : ℝ ↦
            @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (z (t₀ + (u : ℂ) * (t - t₀)))) 0 -
            @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (zExt (t₀ + (u : ℂ) * (t - t₀)))) 0)
          (C := L * (2 * b)) fun u _ ↦ by
          by_cases hs : t₀ + (u : ℂ) * (t - t₀) ∈ U
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
            have hs_a : t₀ + (u : ℂ) * (t - t₀) ∈ Metric.closedBall t₀ a :=
              Metric.mem_closedBall.mpr
                ((Metric.mem_ball.mp hs).le.trans (picardRadius_le_left a b M))
            have hlip := hF.lipschitzOn _ hs_a _ (Metric.ball_subset_closedBall (hz_ball _ hs))
              _ (Metric.ball_subset_closedBall (hzExt_ball _ hs))
            have hdiff_le : ‖z (t₀ + (u : ℂ) * (t - t₀)) - zExt (t₀ + (u : ℂ) * (t - t₀))‖ ≤
                2 * b := by
              have htri : ‖z (t₀ + (u : ℂ) * (t - t₀)) - zExt (t₀ + (u : ℂ) * (t - t₀))‖ ≤
                  ‖z (t₀ + (u : ℂ) * (t - t₀)) - z₀‖ +
                    ‖zExt (t₀ + (u : ℂ) * (t - t₀)) - z₀‖ := by
                have heq : z (t₀ + (u : ℂ) * (t - t₀)) - zExt (t₀ + (u : ℂ) * (t - t₀)) =
                    (z (t₀ + (u : ℂ) * (t - t₀)) - z₀) -
                      (zExt (t₀ + (u : ℂ) * (t - t₀)) - z₀) := by abel
                rw [heq]
                exact norm_sub_le _ _
              have hz_b : ‖z (t₀ + (u : ℂ) * (t - t₀)) - z₀‖ ≤ b := by
                simpa [dist_eq_norm] using (Metric.mem_ball.mp (hz_ball _ hs)).le
              have hzExt_b : ‖zExt (t₀ + (u : ℂ) * (t - t₀)) - z₀‖ ≤ b :=
                hzExt_cl _ (Metric.ball_subset_closedBall hs)
              linarith
            exact hlip.trans (mul_le_mul_of_nonneg_left hdiff_le hF.L_nonneg)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs,
              ite_eq_right_iff.mpr fun h ↦ absurd h hs, sub_self, norm_zero]
            exact mul_nonneg hF.L_nonneg (by linarith [hF.b_pos])
        simpa only [sub_zero, abs_one, mul_one] using h1
      calc
        ‖t - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖ ≤ ‖t - t₀‖ * (L * (2 * b)) :=
          mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)
        _ = ((L * ‖t - t₀‖) ^ (0 + 1) / (((0 + 1 : ℕ).factorial : ℝ))) * (2 * b) := by
          simp; ring
    | succ m ih =>
      intro t ht
      have ht_cl : t ∈ Metric.closedBall t₀ α := ht
      let w : ℂ → E := (complexPicardRawOp F t₀ z₀ α)^[m + 1] z
      have hw_eq : w = extendClosedBall ((complexPicardOp hF)^[m] z₁).toFun :=
        iterate_complexPicardRawOp_eq hF z hz_diff hz_ball m
      have hw_cl : ∀ s ∈ UBar, ‖w s - z₀‖ ≤ b := by
        intro s hs
        rw [hw_eq, extendClosedBall_coe _ ⟨s, hs⟩]
        exact ((complexPicardOp hF)^[m] z₁).mem_closedBall ⟨s, hs⟩
      rw [Function.iterate_succ_apply', ← hzExt_fix]
      change ‖complexPicardRawOp F t₀ z₀ α w t - complexPicardRawOp F t₀ z₀ α zExt t‖ ≤ _
      unfold complexPicardRawOp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_cl h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht_cl h, add_sub_add_left_eq_sub, ← smul_sub]
      simp only [smul_eq_mul]
      have hint1 := intervalIntegrable_complexPicardOpen hF w
        (by rw [hw_eq]; exact ((complexPicardOp hF)^[m] z₁).differentiableOn)
        (fun s hs ↦ by
          rw [hw_eq, extendClosedBall_coe _ ⟨s, Metric.ball_subset_closedBall hs⟩]
          exact ComplexPicardBase.mem_ball_of_mem_ball hF.picardRadius_pos hF.b_pos
            ((complexPicardOp hF)^[m] z₁) hs)
        ht_cl
      have hint2 := intervalIntegrable_complexPicardOpen hF zExt
        hsol_props.2.2.2.2.2.1 hzExt_ball ht_cl
      have hint1' : IntervalIntegrable
          (fun u : ℝ ↦ @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
            (F (t₀ + (u : ℂ) * (t - t₀)) (w (t₀ + (u : ℂ) * (t - t₀)))) 0)
          MeasureTheory.volume 0 1 := by
        simpa only [smul_eq_mul] using hint1
      have hint2' : IntervalIntegrable
          (fun u : ℝ ↦ @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
            (F (t₀ + (u : ℂ) * (t - t₀)) (zExt (t₀ + (u : ℂ) * (t - t₀)))) 0)
          MeasureTheory.volume 0 1 := by
        simpa only [smul_eq_mul] using hint2
      rw [← intervalIntegral.integral_sub hint1' hint2', norm_smul]
      set C : ℝ := L * ((L * ‖t - t₀‖) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b)
      have hC_nonneg : 0 ≤ C := by positivity [hF.L_nonneg, hF.b_pos.le]
      have hcont_bound : Continuous (fun u : ℝ ↦ C * u ^ (m + 1)) :=
        continuous_const.mul (continuous_id.pow (m + 1))
      have hnorm_int : ‖∫ u in (0 : ℝ)..1,
            (@ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (w (t₀ + (u : ℂ) * (t - t₀)))) 0 -
            @ite E (t₀ + (u : ℂ) * (t - t₀) ∈ U) (Classical.propDecidable _)
              (F (t₀ + (u : ℂ) * (t - t₀)) (zExt (t₀ + (u : ℂ) * (t - t₀)))) 0)‖ ≤
          ∫ u in (0 : ℝ)..1, C * u ^ (m + 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun u hu ↦ ?_) (hcont_bound.intervalIntegrable 0 1)
        by_cases hs : t₀ + (u : ℂ) * (t - t₀) ∈ U
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
          have hs_cl : t₀ + (u : ℂ) * (t - t₀) ∈ UBar := Metric.ball_subset_closedBall hs
          have hs_a : t₀ + (u : ℂ) * (t - t₀) ∈ Metric.closedBall t₀ a :=
            Metric.mem_closedBall.mpr
              ((Metric.mem_ball.mp hs).le.trans (picardRadius_le_left a b M))
          have hw_mem : w (t₀ + (u : ℂ) * (t - t₀)) ∈ Metric.closedBall z₀ b := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact hw_cl _ hs_cl
          have hzExt_mem : zExt (t₀ + (u : ℂ) * (t - t₀)) ∈ Metric.closedBall z₀ b := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact hzExt_cl _ hs_cl
          have hlip := hF.lipschitzOn _ hs_a _ hw_mem _ hzExt_mem
          have hih := ih (t₀ + (u : ℂ) * (t - t₀)) hs_cl
          have hnorm_s : ‖(t₀ + (u : ℂ) * (t - t₀)) - t₀‖ = u * ‖t - t₀‖ := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hu.1.le]
          rw [hnorm_s] at hih
          refine (hlip.trans (mul_le_mul_of_nonneg_left hih hF.L_nonneg)).trans_eq ?_
          dsimp [C]
          rw [← mul_assoc L u ‖t - t₀‖, mul_comm L u, mul_assoc u L ‖t - t₀‖, mul_pow]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs, sub_self, norm_zero]
          exact mul_nonneg hC_nonneg (pow_nonneg hu.1.le (m + 1))
      have hpow1 : (∫ u in (0 : ℝ)..1, u ^ (m + 1)) = 1 / ((m + 2 : ℕ) : ℝ) := by
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ ↦ x ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) (u ^ (m + 1)) u := by
          intro u _
          have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 := (hasDerivAt_pow (m + 2) u).const_mul (((m + 2 : ℕ) : ℝ)⁻¹)
          convert h1 using 1
          · ext x; simp [div_eq_mul_inv, mul_comm]
          · rw [show m + 2 - 1 = m + 1 by omega]; field_simp
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_id.pow (m + 1)).intervalIntegrable 0 1)
        simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          not_false_eq_true, zero_pow, zero_div, sub_zero] at hftc
        exact hftc
      have hint_eq : (∫ u in (0 : ℝ)..1, C * u ^ (m + 1)) = C / ((m + 2 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const_mul, hpow1, mul_one_div]
      calc
        ‖t - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖ ≤ ‖t - t₀‖ * (C / ((m + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hnorm_int.trans_eq hint_eq) (norm_nonneg _)
        _ = ((L * ‖t - t₀‖) ^ (m + 2) / ((m + 2).factorial : ℝ)) * (2 * b) := by
          dsimp [C]
          have hfac_cast : (((m + 2).factorial : ℕ) : ℝ) =
              ((m + 2 : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
          rw [hfac_cast, pow_succ]
          ring
  intro n hn t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  have h1 := hpt_bound m t ht
  have ht_le : ‖t - t₀‖ ≤ α := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
  have hpow_le : (L * ‖t - t₀‖) ^ (m + 1) ≤ (α * L) ^ (m + 1) := by
    rw [mul_comm α L]
    exact pow_le_pow_left₀ (mul_nonneg hF.L_nonneg (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ht_le hF.L_nonneg) (m + 1)
  have hexp_ge : 1 ≤ Real.exp (α * L) :=
    Real.one_le_exp (mul_nonneg hF.picardRadius_pos.le hF.L_nonneg)
  have hfac_le : ((L * ‖t - t₀‖) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b) ≤
      ((α * L) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)) (by linarith [hF.b_pos])
  calc
    ‖(complexPicardRawOp F t₀ z₀ α)^[m + 1] z t - zExt t‖
        ≤ 1 * (((α * L) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b)) := by
          rw [one_mul]; exact h1.trans hfac_le
    _ ≤ Real.exp (α * L) * (((α * L) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b)) :=
          mul_le_mul_of_nonneg_right hexp_ge (by positivity [hF.picardRadius_pos.le, hF.L_nonneg,
            hF.b_pos.le])
    _ = Real.exp (α * L) * ((α * L) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (2 * b) := by ring

/-- Corollary starting from the constant curve `z^0(t) ≡ z₀`: since `dist (P z^0) z^0 ≤ α * M`,
the `n`-th complex Picard iterate satisfies
`dist z^∞ ((P^[n]) z^0) ≤ exp(α L) * ((α L)^n / n!) * (α * M)`. -/
theorem complexPicard_const_factorial_rate_le (hF : ComplexPicardHyp F t₀ z₀ a b L M) (n : ℕ) :
    dist (complexPicardSolution hF)
        ((complexPicardOp hF)^[n] (ComplexPicardBase.const hF.b_pos.le)) ≤
      Real.exp (picardRadius a b M * L) *
        ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
        (picardRadius a b M * M) := by
  have h1 := complexPicard_factorial_rate_le hF (ComplexPicardBase.const hF.b_pos.le) n
  have h0 : dist (complexPicardOp hF (ComplexPicardBase.const hF.b_pos.le))
      (ComplexPicardBase.const hF.b_pos.le) ≤ picardRadius a b M * M := by
    refine ComplexPicardBase.dist_le_of_forall
      (mul_nonneg hF.picardRadius_pos.le hF.M_pos.le) fun t ↦ ?_
    rw [ComplexPicardBase.const_apply]
    exact norm_complexPicardOp_sub_z₀_le_radius_mul hF _ t
  have hfac : 0 ≤ (picardRadius a b M * L) ^ n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg (mul_nonneg hF.picardRadius_pos.le hF.L_nonneg) _)
      (Nat.cast_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left h0
    (mul_nonneg (Real.exp_pos _).le hfac))

/-- Concrete specialization of the complex Picard-Lindelöf Theorem (`\label{PL_complex}`) on
`Fin d → ℂ` equipped with the supremum norm `‖v‖ = max_{j=1,...,d} |v_j|`
(Section 4.1, lines 347–369), bundling fixed-point existence, solvability and uniqueness for the
holomorphic Cauchy problem, uniform convergence and factorial rates for `z ∈ H_0`, and uniform
convergence and factorial rates for arbitrary holomorphic `w : U → V`. -/
theorem complexPicard_finSup {d : ℕ} {F : ℂ → (Fin d → ℂ) → (Fin d → ℂ)}
    {t₀ : ℂ} {z₀ : Fin d → ℂ} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M)
    (z : ComplexPicardBase t₀ z₀ a b M) (n : ℕ) :
    let α := picardRadius a b M
    let U := Metric.ball t₀ α
    let UBar := Metric.closedBall t₀ α
    let zExt : ℂ → (Fin d → ℂ) := extendClosedBall (complexPicardSolution hF).toFun
    Function.IsFixedPt (complexPicardOp hF) (complexPicardSolution hF) ∧
      (zExt t₀ = z₀ ∧
        ContinuousOn zExt UBar ∧
        (∀ t ∈ UBar, ‖zExt t - z₀‖ ≤ b) ∧
        (∀ t ∈ U, zExt t ∈ Metric.ball z₀ b) ∧
        (∀ t ∈ U, HasDerivAt zExt (F t (zExt t)) t) ∧
        DifferentiableOn ℂ zExt U ∧
        (∀ w : ℂ → (Fin d → ℂ), DifferentiableOn ℂ w U →
          w t₀ = z₀ → (∀ t ∈ U, w t ∈ Metric.ball z₀ b) →
          (∀ t ∈ U, HasDerivAt w (F t (w t)) t) → ∀ t ∈ U, w t = zExt t) ∧
        (∀ w : ℂ → (Fin d → ℂ), ContinuousOn w UBar → DifferentiableOn ℂ w U →
          w t₀ = z₀ → (∀ t ∈ U, w t ∈ Metric.ball z₀ b) →
          (∀ t ∈ U, HasDerivAt w (F t (w t)) t) → ∀ t ∈ UBar, w t = zExt t)) ∧
      Filter.Tendsto (fun m ↦ (complexPicardOp hF)^[m] z)
        Filter.atTop (nhds (complexPicardSolution hF)) ∧
      dist (complexPicardSolution hF) ((complexPicardOp hF)^[n] z) ≤
        Real.exp (picardRadius a b M * L) *
          ((picardRadius a b M * L) ^ n / (n.factorial : ℝ)) *
          dist (complexPicardOp hF z) z ∧
      (∀ (w : ℂ → (Fin d → ℂ))
        (hw_diff : DifferentiableOn ℂ w U)
        (hw_ball : ∀ t ∈ U, w t ∈ Metric.ball z₀ b),
        TendstoUniformlyOn
          (fun m ↦ (complexPicardRawOp F t₀ z₀ α)^[m] w)
          zExt Filter.atTop UBar ∧
        (let w₁ := complexPicardOpenOp hF w hw_diff hw_ball
        (∀ k : ℕ,
          dist (complexPicardSolution hF) ((complexPicardOp hF)^[k] w₁) ≤
            Real.exp (α * L) * ((α * L) ^ k / (k.factorial : ℝ)) *
              dist (complexPicardOp hF w₁) w₁) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ t ∈ UBar,
          ‖(complexPicardRawOp F t₀ z₀ α)^[m] w t - zExt t‖ ≤
            Real.exp (α * L) * ((α * L) ^ m / (m.factorial : ℝ)) * (2 * b)))) :=
  ⟨(complexPicardSolution_spec hF).1,
    complexPicardSolution_solves_cauchyProblem hF,
    complexPicard_tendsto_iterate hF z,
    complexPicard_factorial_rate_le hF z n,
    fun w hw_diff hw_ball ↦
      ⟨complexPicardOpen_tendsto_iterate hF w hw_diff hw_ball,
       complexPicardOpen_factorial_rate_le hF w hw_diff hw_ball⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the complex Picard-Lindelöf setup
on `Fin 2 → ℂ` with strictly positive Lipschitz constant `L = 1 / 2` and bound `M = 1`, non-zero
initial state `z₀ = ![1 / 2, 0]`, and non-trivial right-hand side `F(t, z) = (1 / 2) • z`. -/
theorem complexPicard_nondegenerate_witness :
    let z₀ : Fin 2 → ℂ := ![1 / 2, 0]
    let F : ℂ → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun _ z ↦ (1 / 2 : ℂ) • z
    Nonempty (ComplexPicardHyp F 0 z₀ 1 1 (1 / 2) 1) ∧
      Nonempty (ComplexPicardBase 0 z₀ 1 1 1) := by
  dsimp only
  let z₀ : Fin 2 → ℂ := ![1 / 2, 0]
  have hz₀_norm : ‖z₀‖ ≤ 1 / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp [z₀]
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  refine ⟨⟨{ a_pos := by norm_num
             b_pos := by norm_num
             L_nonneg := by norm_num
             M_pos := by norm_num
             continuousOn :=
               ((continuous_const (y := (1 / 2 : ℂ))).smul continuous_snd).continuousOn
             differentiableOn :=
               ((differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin 2 → ℂ)).const_smul
                 (1 / 2 : ℂ)).differentiableOn
             lipschitzOn := fun _ _ z₁ _ z₂ _ ↦ by
               rw [← smul_sub, norm_smul, hhalf_norm]
             norm_le := fun _ _ z hz ↦ by
               rw [Metric.mem_closedBall, dist_eq_norm] at hz
               have hz_norm : ‖z‖ ≤ 2 := by
                 calc
                   ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
                   _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
                   _ ≤ 1 + 1 / 2 := add_le_add hz hz₀_norm
                   _ ≤ 2 := by norm_num
               rw [norm_smul, hhalf_norm]
               linarith }⟩, ⟨ComplexPicardBase.const (by norm_num)⟩⟩

end ComplexPicardLindelofTheorem

section Section41Erratum

/-- Counterexample to replacing `dist (P z) z` by `M` in the convergence estimate for arbitrary
initial curves `z ∈ H_0` (Section 4.1, line 368, and Section 4.5, line 471): with `t₀ = 0`,
`z₀ = 0`, `a = 1`, `b = 1`, `L = 1 / 10`, `M = 1 / 100`, `F(t, z) = z / 100`, and
`z(t) = -t ∈ H_0`, the unique solution is `z^∞ = 0`, while at `n = 1` we have
`exp(α L) * ((α L)^1 / 1!) * M < dist z^∞ (P z)`. -/
theorem complexPicard_rate_M_counterexample :
    let F : ℂ → ℂ → ℂ := fun _ z ↦ z / 100
    ∃ (hF : ComplexPicardHyp F 0 (0 : ℂ) 1 1 (1 / 10) (1 / 100))
      (z : ComplexPicardBase 0 (0 : ℂ) 1 1 (1 / 100)),
      Real.exp (picardRadius 1 1 (1 / 100) * (1 / 10)) *
        ((picardRadius 1 1 (1 / 100) * (1 / 10)) ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        (1 / 100 : ℝ) <
        dist (complexPicardSolution hF) ((complexPicardOp hF)^[1] z) := by
  dsimp only
  have hrad : picardRadius 1 1 (1 / 100) = 1 := by simp [picardRadius_def]
  have hexp_upper : Real.exp (1 / 10 : ℝ) ≤ 112 / 100 := by
    have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 2) (by omega)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith [hb.2]
  have hdiff_F : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2 / 100)
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := by
    simpa only [div_eq_mul_inv] using
      (differentiableOn_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).mul_const ((100 : ℂ)⁻¹)
  have h100_norm : ‖(100 : ℂ)‖ = 100 := by norm_num
  have hF : ComplexPicardHyp (fun _ (z : ℂ) ↦ z / 100) 0 0 1 1 (1 / 10) (1 / 100) :=
    { a_pos := by norm_num
      b_pos := by norm_num
      L_nonneg := by norm_num
      M_pos := by norm_num
      continuousOn := (continuous_snd.div_const (100 : ℂ)).continuousOn
      differentiableOn := hdiff_F.mono (Set.prod_mono_right (Set.subset_univ _))
      lipschitzOn := fun _ _ z₁ _ z₂ _ ↦ by
        have hsub : z₁ / 100 - z₂ / 100 = ((1 / 100 : ℝ) : ℂ) * (z₁ - z₂) := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        nlinarith [norm_nonneg (z₁ - z₂)]
      norm_le := fun _ _ z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        calc
          ‖z / 100‖ = ‖z‖ / 100 := by rw [norm_div, h100_norm]
          _ ≤ 1 / 100 := by linarith }
  let z : ComplexPicardBase 0 (0 : ℂ) 1 1 (1 / 100) :=
    { toFun := ⟨fun t ↦ -t.1, continuous_subtype_val.neg⟩
      at_t₀ := fun t ht ↦ by
        change -t.1 = 0
        rw [ht, neg_zero]
      mem_closedBall := fun t ↦ by
        have ht : ‖t.1 - 0‖ ≤ 1 := (norm_sub_t₀_le_radius t).trans_eq hrad
        change ‖-t.1 - 0‖ ≤ 1
        rw [sub_zero, norm_neg]
        simpa using ht
      differentiableOn := by
        refine differentiable_id.neg.differentiableOn.congr fun t ht ↦ ?_
        exact extendClosedBall_coe _ ⟨t, Metric.ball_subset_closedBall ht⟩ }
  have hsol_eq : complexPicardSolution hF = ComplexPicardBase.const (by norm_num) := by
    symm
    refine eq_complexPicardSolution_of_isFixedPt hF ?_
    ext t
    rw [complexPicardOp_apply]
    have hcongr : (∫ u in (0 : ℝ)..1,
          ((ComplexPicardBase.const (t₀ := (0 : ℂ)) (z₀ := (0 : ℂ)) (a := 1) (b := 1)
            (M := 1 / 100) (by norm_num))
            (complexBallProj 0 (picardRadius 1 1 (1 / 100)) hF.picardRadius_pos
              (0 + (u : ℂ) • (t.1 - 0))) / 100)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [ComplexPicardBase.const_apply, zero_div]
    rw [hcongr, intervalIntegral.integral_zero, smul_zero, add_zero, ComplexPicardBase.const_apply]
  let t₁ : Metric.closedBall (0 : ℂ) (picardRadius 1 1 (1 / 100)) :=
    ⟨1, by rw [Metric.mem_closedBall, dist_zero_right, norm_one, hrad]⟩
  have hPz_one : ((complexPicardOp hF)^[1] z) t₁ = -(1 / 200 : ℂ) := by
    rw [Function.iterate_one, complexPicardOp_apply]
    have hcongr : (∫ u in (0 : ℝ)..1,
          z (complexBallProj 0 (picardRadius 1 1 (1 / 100)) hF.picardRadius_pos
            (0 + (u : ℂ) • (t₁.1 - 0))) / 100) =
        ∫ u in (0 : ℝ)..1, -((u : ℂ) / 100) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hproj := complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos
        (complexSegment_mem_closedBall t₁ hu)
      have hz_val : z (complexBallProj 0 (picardRadius 1 1 (1 / 100)) hF.picardRadius_pos
          (0 + (u : ℂ) • (t₁.1 - 0))) =
          -(complexBallProj 0 (picardRadius 1 1 (1 / 100)) hF.picardRadius_pos
            (0 + (u : ℂ) • (t₁.1 - 0))).1 := rfl
      rw [hz_val, hproj]
      dsimp [t₁]
      simp [neg_div]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(((r : ℂ) ^ 2) / 200)) (-((u : ℂ) / 100)) u := by
      intro u _
      have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const u (0 : ℂ)).sub ((h1.pow 2).const_mul ((200 : ℂ)⁻¹))
      convert h2 using 1
      · ext r; simp [div_eq_mul_inv, mul_comm]
      · norm_num; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((Complex.continuous_ofReal.div_const (100 : ℂ)).neg).intervalIntegrable 0 1)
    rw [hftc]
    dsimp [t₁]
    norm_num
  have hdist_ge : (1 / 200 : ℝ) ≤ dist (complexPicardSolution hF) ((complexPicardOp hF)^[1] z) := by
    have h1 := (complexPicardSolution hF).norm_sub_le_dist ((complexPicardOp hF)^[1] z) t₁
    rw [hsol_eq, ComplexPicardBase.const_apply, hPz_one] at h1
    norm_num at h1
    rw [hsol_eq, Function.iterate_one]
    exact h1
  refine ⟨hF, z, ?_⟩
  rw [hrad]
  simp only [Function.iterate_one] at hdist_ge
  norm_num [Nat.factorial] at hexp_upper ⊢
  linarith

end Section41Erratum

end Papers.arxiv_2512_24283
