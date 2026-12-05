module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18179.MultiplierEstimate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Case-1 Disproof of Literal Eq. (69) in Lemma 1 (`a2.tex:1035–1039`)

Explicit Case-1 counterexample refuting literal `eq:69` (`\label{l1}`, `a2.tex:1035–1039`) under
all standing and local hypotheses of Lemma 1 (including `0 < κ_b`, `0 < κ_r`, and `0 < t`),
together with a nontrivial joint non-vacuity witness for the hypotheses of Lemma 1 and Lemma 2
for `arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* Lemma 1 (`\label{l1}`, `eq:69`, lines 1028–1039): `lemma1_literal_eq69_disproof_pos`,
  `lemma1_literal_eq69_disproof`, and `lemma1_hypotheses_nonvacuous`.

## Formalization Notes

* Passing from `eq:90` (`a2.tex:1256–1264`) to `eq:69` (`a2.tex:1035–1039`) drops the boundary
  energy contribution `+(bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u(1, t)² + κ_r * u_x(1, t)²)`
  coming from `E(t)` (`eq:39`). Theorem `lemma1_literal_eq69_disproof` refutes literal `eq:69`
  even for `σ(x) = (1/20) x^{1/1000}`, `q ≡ 100`, `κ_b = 6 > 0`, `κ_r = 1 > 0`, and small
  `t > 0` (`lemma1_literal_eq69_disproof_pos`); the sharp repaired estimate is proved in
  `lyapunovG_hasDerivWithinAt_le` in `MultiplierEstimate`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoMD : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01MD :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Private `H¹` and Power-Function Helpers -/

private lemma exists_w1h1_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ F : W1H1,
      (∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one F t = f t.1) ∧
      TauCeti.W1p.value F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
  have hac : AbsolutelyContinuousOnInterval f 0 1 := hf.contDiffOn.absolutelyContinuousOnInterval
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmem : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont_d.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨F, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  let fCont : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one F = fCont := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one F fCont).2
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; rfl
  exact ⟨F, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, hgrad⟩

private lemma lp_eq_of_ae_eq {f g : ℝ → ℝ} {F : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h1 : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x)
    {G : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h3 : (G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) : F = G := by
  apply Lp.ext
  filter_upwards [h1, h3, ae_restrict_mem measurableSet_Ioo] with x hx1 hx3 hm
  rw [hx1, h2 x hm, hx3]

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ p) (p * max x 0 ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy ↦ by simp [max_eq_right hy.le, Real.zero_rpow hp0.ne']
    rw [max_eq_right hx.le, Real.zero_rpow hp1.ne', mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hp1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, Real.zero_rpow hp0.ne', sub_zero]
    have hcont : Continuous (fun y : ℝ ↦ max y 0 ^ (p - 1)) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp1.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hcont.continuousAt.continuousWithinAt.tendsto.trans_eq
          (congrArg 𝓝 (by simp [Real.zero_rpow hp1.ne'])))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [zero_add, max_eq_right hlt.le, Real.zero_rpow hp0.ne', smul_zero, norm_zero]
      exact Real.rpow_nonneg le_rfl (p - 1)
    · rw [zero_add, max_eq_left hgt.le, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos hgt, abs_of_nonneg (Real.rpow_nonneg hgt.le _), inv_mul_eq_div]
      have hsub : t ^ p / t = t ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hgt, Real.rpow_one]
        field_simp [hgt.ne']
      rw [hsub]
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p :=
      (eventually_gt_nhds hx).mono fun y (hy : 0 < y) ↦ by simp [max_eq_left hy.le]
    rw [max_eq_left hx.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev

private lemma contDiff_one_const_mul_max_zero_rpow (c : ℝ) {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun x : ℝ ↦ c * max x 0 ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_max_zero_rpow hp x).const_mul c).differentiableAt, ?_⟩
  have hd : deriv (fun x : ℝ ↦ c * max x 0 ^ p) =
      fun x : ℝ ↦ c * (p * max x 0 ^ (p - 1)) :=
    funext fun x ↦ ((hasDerivAt_max_zero_rpow hp x).const_mul c).deriv
  rw [hd]
  exact continuous_const.mul (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le))

/-! ### 2. Counterexample Profile, Moment Function, and Exact Polynomial Integrals -/

private def disproofProfile (x : ℝ) : ℝ :=
  15 * x ^ 4 - 24 * x ^ 5 + 10 * x ^ 6

private lemma disproofProfile_contDiff : ContDiff ℝ 2 disproofProfile :=
  ((contDiff_const.mul (contDiff_id.pow 4)).sub
    (contDiff_const.mul (contDiff_id.pow 5))).add
    (contDiff_const.mul (contDiff_id.pow 6))

private lemma disproofProfile_zero : disproofProfile 0 = 0 := by
  norm_num [disproofProfile]

private lemma disproofProfile_one : disproofProfile 1 = 1 := by
  norm_num [disproofProfile]

private lemma hasDerivAt_disproofProfile (x : ℝ) :
    HasDerivAt disproofProfile (60 * x ^ 3 - 120 * x ^ 4 + 60 * x ^ 5) x := by
  have h4 := (hasDerivAt_pow 4 x).const_mul (15 : ℝ)
  have h5 := (hasDerivAt_pow 5 x).const_mul (24 : ℝ)
  have h6 := (hasDerivAt_pow 6 x).const_mul (10 : ℝ)
  exact ((h4.sub h5).add h6).congr_deriv (by ring)

private lemma deriv_disproofProfile (x : ℝ) :
    deriv disproofProfile x = 60 * x ^ 3 - 120 * x ^ 4 + 60 * x ^ 5 :=
  (hasDerivAt_disproofProfile x).deriv

private lemma deriv_disproofProfile_zero : deriv disproofProfile 0 = 0 := by
  rw [deriv_disproofProfile]; norm_num

private lemma deriv_disproofProfile_one : deriv disproofProfile 1 = 0 := by
  rw [deriv_disproofProfile]; norm_num

private lemma hasDerivAt_deriv_disproofProfile (x : ℝ) :
    HasDerivAt (deriv disproofProfile) (180 * x ^ 2 - 480 * x ^ 3 + 300 * x ^ 4) x := by
  have heq : deriv disproofProfile = fun y : ℝ ↦ 60 * y ^ 3 - 120 * y ^ 4 + 60 * y ^ 5 :=
    funext deriv_disproofProfile
  rw [heq]
  have h3 := (hasDerivAt_pow 3 x).const_mul (60 : ℝ)
  have h4 := (hasDerivAt_pow 4 x).const_mul (120 : ℝ)
  have h5 := (hasDerivAt_pow 5 x).const_mul (60 : ℝ)
  exact ((h3.sub h4).add h5).congr_deriv (by ring)

private lemma deriv2_disproofProfile (x : ℝ) :
    deriv (deriv disproofProfile) x = 180 * x ^ 2 - 480 * x ^ 3 + 300 * x ^ 4 :=
  (hasDerivAt_deriv_disproofProfile x).deriv

private def disproofMomentFun (x : ℝ) : ℝ :=
  9 * max x 0 ^ ((2001 : ℝ) / 1000) - 24 * max x 0 ^ ((3001 : ℝ) / 1000) +
    15 * max x 0 ^ ((4001 : ℝ) / 1000)

private def disproofMomentDerivFun (x : ℝ) : ℝ :=
  (9 * ((2001 : ℝ) / 1000)) * max x 0 ^ ((1001 : ℝ) / 1000) -
    (24 * ((3001 : ℝ) / 1000)) * max x 0 ^ ((2001 : ℝ) / 1000) +
    (15 * ((4001 : ℝ) / 1000)) * max x 0 ^ ((3001 : ℝ) / 1000)

private lemma disproofMomentFun_contDiff : ContDiff ℝ 1 disproofMomentFun :=
  ((contDiff_one_const_mul_max_zero_rpow 9 (by norm_num)).sub
    (contDiff_one_const_mul_max_zero_rpow 24 (by norm_num))).add
    (contDiff_one_const_mul_max_zero_rpow 15 (by norm_num))

private lemma disproofMomentDerivFun_contDiff : ContDiff ℝ 1 disproofMomentDerivFun :=
  ((contDiff_one_const_mul_max_zero_rpow (9 * (2001 / 1000)) (by norm_num)).sub
    (contDiff_one_const_mul_max_zero_rpow (24 * (3001 / 1000)) (by norm_num))).add
    (contDiff_one_const_mul_max_zero_rpow (15 * (4001 / 1000)) (by norm_num))

private lemma deriv_disproofMomentFun : deriv disproofMomentFun = disproofMomentDerivFun := by
  ext x
  have h1 := (hasDerivAt_max_zero_rpow (p := (2001 : ℝ) / 1000) (by norm_num) x).const_mul 9
  have h2 := (hasDerivAt_max_zero_rpow (p := (3001 : ℝ) / 1000) (by norm_num) x).const_mul 24
  have h3 := (hasDerivAt_max_zero_rpow (p := (4001 : ℝ) / 1000) (by norm_num) x).const_mul 15
  have hd : HasDerivAt disproofMomentFun _ x := (h1.sub h2).add h3
  rw [hd.deriv]
  dsimp only [disproofMomentDerivFun]
  norm_num [show (2001 : ℝ) / 1000 - 1 = 1001 / 1000 by norm_num,
    show (3001 : ℝ) / 1000 - 1 = 2001 / 1000 by norm_num,
    show (4001 : ℝ) / 1000 - 1 = 3001 / 1000 by norm_num]
  ring

private lemma disproofMomentFun_one : disproofMomentFun 1 = 0 := by
  norm_num [disproofMomentFun]

private lemma disproofMomentDerivFun_one : disproofMomentDerivFun 1 = 6 := by
  norm_num [disproofMomentDerivFun]

private lemma integral_deriv_disproofProfile_sq :
    ∫ x in Ioo (0 : ℝ) 1, (deriv disproofProfile x) ^ 2 = 120 / 77 := by
  let F1 : ℝ → ℝ := fun x ↦
    (3600 / 7 : ℝ) * x ^ 7 - 1800 * x ^ 8 + 2400 * x ^ 9 - 1440 * x ^ 10 +
      (3600 / 11 : ℝ) * x ^ 11
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F1 ((deriv disproofProfile x) ^ 2) x := by
    intro x _
    have h7 := (hasDerivAt_pow 7 x).const_mul (3600 / 7 : ℝ)
    have h8 := (hasDerivAt_pow 8 x).const_mul (1800 : ℝ)
    have h9 := (hasDerivAt_pow 9 x).const_mul (2400 : ℝ)
    have h10 := (hasDerivAt_pow 10 x).const_mul (1440 : ℝ)
    have h11 := (hasDerivAt_pow 11 x).const_mul (3600 / 11 : ℝ)
    refine ((((h7.sub h8).add h9).sub h10).add h11).congr_deriv ?_
    rw [deriv_disproofProfile]
    ring
  have hcont : Continuous (fun x : ℝ ↦ (deriv disproofProfile x) ^ 2) :=
    ((disproofProfile_contDiff.of_le one_le_two).continuous_deriv le_rfl).pow 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num [F1]

private lemma integral_deriv2_disproofProfile_sq :
    ∫ x in Ioo (0 : ℝ) 1, (deriv (deriv disproofProfile) x) ^ 2 = 160 / 7 := by
  let F2 : ℝ → ℝ := fun x ↦
    6480 * x ^ 5 - 28800 * x ^ 6 + (338400 / 7 : ℝ) * x ^ 7 - 36000 * x ^ 8 + 10000 * x ^ 9
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F2 ((deriv (deriv disproofProfile) x) ^ 2) x := by
    intro x _
    have h5 := (hasDerivAt_pow 5 x).const_mul (6480 : ℝ)
    have h6 := (hasDerivAt_pow 6 x).const_mul (28800 : ℝ)
    have h7 := (hasDerivAt_pow 7 x).const_mul (338400 / 7 : ℝ)
    have h8 := (hasDerivAt_pow 8 x).const_mul (36000 : ℝ)
    have h9 := (hasDerivAt_pow 9 x).const_mul (10000 : ℝ)
    refine ((((h5.sub h6).add h7).sub h8).add h9).congr_deriv ?_
    rw [deriv2_disproofProfile]
    ring
  have hcont : Continuous (fun x : ℝ ↦ (deriv (deriv disproofProfile) x) ^ 2) := by
    have hd2 : ContDiff ℝ 1 (deriv disproofProfile) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) disproofProfile from
        disproofProfile_contDiff)).2.2
    exact (hd2.continuous_deriv le_rfl).pow 2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num [F2]

/-! ### 3. Witness Construction, `t = 0` Violation, and Positive-Time Continuity Upgrade -/

private lemma exists_disproof_state :
    let hwd : IsWeaklyDegenerate (degPowerWeight (1 / 20) (1 / 1000)) :=
      isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
    let hσ : IsDegenerateWeight (degPowerWeight (1 / 20) (1 / 1000)) := hwd.isDegenerateWeight
    let hq := isAdmissibleAxialForce_axialForceConst (by norm_num : (0 : ℝ) < 100)
    let hκb : (0 : ℝ) ≤ 6 := by norm_num
    let hκr : (0 : ℝ) ≤ 1 := by norm_num
    let hγ : (0 : ℝ) < 3 / 2 := by norm_num
    let hτ : (0 : ℝ) < 1 / 100 := by norm_num
    ∃ U₀ : BeamEnergySpace hσ (axialForceConst 100) hq 6 1 (3 / 2) (1 / 100) hκb hκr hγ hτ,
      U₀ ∈ (beamOperator hσ (axialForceConst 100) hq 1 2 6 1 1 (3 / 2) (1 / 100)
          hκb hκr hγ hτ).domain ∧
        U₀.u.evalOneL = 1 ∧
        U₀.u.derivOneL = 0 ∧
        U₀.v = 0 ∧
        U₀.w = 0 ∧
        ∫ x in Ioo (0 : ℝ) 1, U₀.u.derivL x ^ 2 = 120 / 77 ∧
        ∫ x in Ioo (0 : ℝ) 1, U₀.u.weightedSecondDerivL x ^ 2 ≤ 8 / 7 := by
  dsimp only
  let σ : ℝ → ℝ := degPowerWeight (1 / 20) (1 / 1000)
  let hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
  let hσ : IsDegenerateWeight σ := hwd.isDegenerateWeight
  let q : W1Inf := axialForceConst 100
  let hq := isAdmissibleAxialForce_axialForceConst (by norm_num : (0 : ℝ) < 100)
  let u₀ : BeamH2Zero hσ := DegenerateH2Clamped.ofContDiff hσ disproofProfile
    disproofProfile_contDiff disproofProfile_zero deriv_disproofProfile_zero
  obtain ⟨M, hM_rep, hM_val, hM_grad⟩ := exists_w1h1_of_contDiff disproofMomentFun_contDiff
  let fF : ℝ → ℝ := fun x ↦ disproofMomentDerivFun x - 100 * deriv disproofProfile x
  have hfF_cd : ContDiff ℝ 1 fF := by
    have hd1 : ContDiff ℝ 1 (deriv disproofProfile) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) disproofProfile from
        disproofProfile_contDiff)).2.2
    exact disproofMomentDerivFun_contDiff.sub (contDiff_const.mul hd1)
  obtain ⟨flux, hF_rep, hF_val, _⟩ := exists_w1h1_of_contDiff hfF_cd
  have hM_eq : TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL u₀ := by
    rw [DegenerateH2Clamped.weightedCurvatureL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
    refine lp_eq_of_ae_eq hM_val (fun x hx ↦ ?_)
      (DegenerateH2.weightedCurvatureL_ofContDiff_ae hσ disproofProfile disproofProfile_contDiff)
    have hpos : 0 < x := hx.1
    dsimp only [disproofMomentFun, σ]
    rw [degPowerWeight_of_nonneg (1 / 20) (1 / 1000) hpos.le, max_eq_left hpos.le,
      deriv2_disproofProfile]
    have hp2 : x ^ ((2001 : ℝ) / 1000) = x ^ (1 / 1000 : ℝ) * x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hpos]; norm_num
    have hp3 : x ^ ((3001 : ℝ) / 1000) = x ^ (1 / 1000 : ℝ) * x ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hpos]; norm_num
    have hp4 : x ^ ((4001 : ℝ) / 1000) = x ^ (1 / 1000 : ℝ) * x ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast x 4, ← Real.rpow_add hpos]; norm_num
    rw [hp2, hp3, hp4]
    ring
  have hF_eq : TauCeti.W1p.value flux = TauCeti.W1p.gradient M - mulAxialL q u₀.derivL := by
    apply Lp.ext
    have hder_ae : (u₀.derivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        deriv disproofProfile := by
      rw [DegenerateH2Clamped.derivL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
      exact DegenerateH2.derivL_ofContDiff_ae hσ disproofProfile disproofProfile_contDiff
    filter_upwards [hF_val,
      Lp.coeFn_sub (TauCeti.W1p.gradient M) (mulAxialL q u₀.derivL), hM_grad,
      coeFn_mulAxialL q u₀.derivL, hder_ae] with x hfx hsub hmg hmul hdu
    rw [hfx, hsub, Pi.sub_apply, hmg, deriv_disproofMomentFun, hmul, qRep_axialForceConst_apply,
      hdu]
  let hu₀ : InQSigmaQZero q u₀ := InQSigmaQZero.intro M flux hM_eq hF_eq
  let U₀ : BeamEnergySpace hσ q hq 6 1 (3 / 2) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) :=
    ⟨u₀, 0, 0⟩
  have hM1 : wRep1 hu₀.moment = 0 := by
    rw [hu₀.moment_eq hM_eq, wRep1_apply, hM_rep, disproofMomentFun_one]
  have hF1 : wRep1 hu₀.flux = 6 := by
    rw [hu₀.flux_eq (by rw [hu₀.moment_eq hM_eq]; exact hF_eq), wRep1_apply, hF_rep]
    dsimp only [fF]
    rw [disproofMomentDerivFun_one, deriv_disproofProfile_one]
    norm_num
  have hu1 : u₀.evalOneL = 1 := by
    rw [DegenerateH2Clamped.evalOneL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff,
      DegenerateH2.evalOneL_ofContDiff, disproofProfile_one]
  have hdu1 : u₀.derivOneL = 0 := by
    rw [DegenerateH2Clamped.derivOneL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff,
      DegenerateH2.derivOneL_ofContDiff, deriv_disproofProfile_one]
  have hdom : InBeamOperatorDomain hσ q hq 1 2 6 1 1 (3 / 2) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) U₀ :=
    InBeamOperatorDomain.intro hu₀ 0 0 (map_zero _) (by rw [← TauCeti.W1p.valueL_apply, map_zero])
      (by simp) (by rw [hM1, show U₀.u = u₀ from rfl, hdu1]; simp)
      (by rw [hF1, show U₀.u = u₀ from rfl, hu1]; simp)
  have hint_der : ∫ x in Ioo (0 : ℝ) 1, U₀.u.derivL x ^ 2 = 120 / 77 := by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, U₀.u.derivL x ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1, (deriv disproofProfile x) ^ 2 := by
      refine integral_congr_ae ?_
      have hae : (U₀.u.derivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          deriv disproofProfile := by
        rw [show U₀.u = u₀ from rfl, DegenerateH2Clamped.derivL_eq,
          DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
        exact DegenerateH2.derivL_ofContDiff_ae hσ disproofProfile disproofProfile_contDiff
      filter_upwards [hae] with x hx
      rw [hx]
    exact hcongr.trans integral_deriv_disproofProfile_sq
  have hint_curv : ∫ x in Ioo (0 : ℝ) 1, U₀.u.weightedSecondDerivL x ^ 2 ≤ 8 / 7 := by
    have hi_lhs : IntegrableOn (fun x ↦ U₀.u.weightedSecondDerivL x ^ 2)
        (Ioo (0 : ℝ) 1) volume :=
      show Integrable _ (volume.restrict (Ioo (0 : ℝ) 1)) from by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp U₀.u.weightedSecondDerivL).norm.integrable_sq
    have hcont_d2 : Continuous (fun x : ℝ ↦ (deriv (deriv disproofProfile) x) ^ 2) := by
      have hd2 : ContDiff ℝ 1 (deriv disproofProfile) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) disproofProfile from
          disproofProfile_contDiff)).2.2
      exact (hd2.continuous_deriv le_rfl).pow 2
    have hi_rhs : IntegrableOn (fun x ↦ (1 / 20 : ℝ) * (deriv (deriv disproofProfile) x) ^ 2)
        (Ioo (0 : ℝ) 1) volume :=
      (hcont_d2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (1 / 20)
    have hpt : (fun x ↦ U₀.u.weightedSecondDerivL x ^ 2) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (1 / 20 : ℝ) * (deriv (deriv disproofProfile) x) ^ 2 := by
      have hae : (U₀.u.weightedSecondDerivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ Real.sqrt (σ x) * deriv (deriv disproofProfile) x := by
        rw [show U₀.u = u₀ from rfl, DegenerateH2Clamped.weightedSecondDerivL_eq,
          DegenerateH2Clamped.toDegenerateH2L_ofContDiff]
        exact DegenerateH2.weightedSecondDerivL_ofContDiff_ae hσ disproofProfile
          disproofProfile_contDiff
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hm
      have hσ_le : σ x ≤ 1 / 20 := by
        dsimp only [σ]
        rw [degPowerWeight_of_nonneg (1 / 20) (1 / 1000) hm.1.le]
        have hrp : x ^ ((1 : ℝ) / 1000) ≤ 1 :=
          Real.rpow_le_one hm.1.le hm.2.le (by norm_num)
        linarith
      have hσ_nn : 0 ≤ σ x := hσ.nonneg_of_mem_Icc (Ioo_subset_Icc_self hm)
      rw [hx, mul_pow, Real.sq_sqrt hσ_nn]
      exact mul_le_mul_of_nonneg_right hσ_le (sq_nonneg _)
    have hle := integral_mono_ae hi_lhs hi_rhs hpt
    rw [MeasureTheory.integral_const_mul, integral_deriv2_disproofProfile_sq] at hle
    linarith
  exact ⟨U₀, (mem_beamOperator_domain_iff U₀).mpr hdom, hu1, hdu1, rfl, rfl, hint_der, hint_curv⟩

private lemma disproof_sigma_ratio_ae :
    let σ : ℝ → ℝ := degPowerWeight (1 / 20) (1 / 1000)
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x * deriv σ x / σ x = 1 / 1000 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hev : degPowerWeight (1 / 20) (1 / 1000) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 / 20 : ℝ) * y ^ ((1 : ℝ) / 1000) := by
    filter_upwards [eventually_gt_nhds hx0] with y hy
    exact degPowerWeight_of_nonneg (1 / 20) (1 / 1000) hy.le
  have hd : HasDerivAt (degPowerWeight (1 / 20) (1 / 1000))
      ((1 / 20 : ℝ) * ((1 / 1000 : ℝ) * x ^ ((1 : ℝ) / 1000 - 1))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul (1 / 20 : ℝ)).congr_of_eventuallyEq hev
  rw [hd.deriv, degPowerWeight_of_nonneg (1 / 20) (1 / 1000) hx0.le]
  have hxp : x * x ^ ((1 : ℝ) / 1000 - 1) = x ^ ((1 : ℝ) / 1000) := by
    conv_rhs => rw [show (1 : ℝ) / 1000 = 1 + (1 / 1000 - 1) by ring, Real.rpow_add hx0,
      Real.rpow_one]
  have hxpos : (0 : ℝ) < x ^ ((1 : ℝ) / 1000) := Real.rpow_pos_of_pos hx0 _
  calc
    x * ((1 : ℝ) / 20 * ((1 : ℝ) / 1000 * x ^ ((1 : ℝ) / 1000 - 1))) /
          ((1 : ℝ) / 20 * x ^ ((1 : ℝ) / 1000))
        = ((1 : ℝ) / 1000) * ((1 : ℝ) / 20 * (x * x ^ ((1 : ℝ) / 1000 - 1))) /
            ((1 : ℝ) / 20 * x ^ ((1 : ℝ) / 1000)) := by ring
    _ = 1 / 1000 := by rw [hxp]; field_simp [hxpos.ne']

private lemma integral_one_mul_lp (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    let oneLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := (memLp_const (1 : ℝ)).toLp _
    ∫ s in Ioo (0 : ℝ) 1, f s = ⟪oneLp, f⟫_ℝ := by
  dsimp only
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := (memLp_const (1 : ℝ)).toLp _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with s hs
  rw [RCLike.inner_apply, conj_trivial, hs, mul_one]

/-- **Strong Case-1 Disproof of literal Eq. (69) (`a2.tex:1035–1039`)**: even under strict
positivity `0 < κ_b`, `0 < κ_r` and at a strictly positive time `0 < t` with two-sided derivative
`HasDerivAt`, literal `eq:69` fails for the `(WD)` beam with `σ(x) = (1/20) x^{1/1000}`, `q ≡ 100`,
and `κ_b = 6, κ_r = 1`. -/
theorem lemma1_literal_eq69_disproof_pos :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂), q₂ / q₀ < 2 →
        ∀ {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
          (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ),
          0 < κ_b → 0 < κ_r → IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ →
          ∀ {U₀ : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ},
            U₀ ∈ (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain →
            ∀ {U : ℝ → BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ}
              (hsol : TauCeti.Semigroups.IsClassicalSolution
                (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U),
              ∀ {t : ℝ} (ht : 0 < t) (d : ℝ),
                HasDerivAt (fun r ↦ lyapunovG (U r)) d t →
                d ≤ -bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
                  lemma1CoeffDelayedSq q κ_d γ τ *
                    (wRep1 ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht.le)).delayH1) ^ 2 +
                  lemma1CoeffVelSq q κ_v γ *
                    ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht.le)).velocityH2.evalOneL ^ 2 +
                  lemma1CoeffUSq σ q q₀ q₂ κ_b * (U t).u.evalOneL ^ 2 +
                  lemma1CoeffUxSq σ q q₀ q₂ κ_r * (U t).u.derivOneL ^ 2 +
                  lemma1CoeffUxtSq σ q q₀ q₂ κ_a *
                    ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht.le)).velocityH2.derivOneL ^ 2) := by
  intro hall
  let σ : ℝ → ℝ := degPowerWeight (1 / 20) (1 / 1000)
  let hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
  let hσ : IsDegenerateWeight σ := hwd.isDegenerateWeight
  let q : W1Inf := axialForceConst 100
  let hq := isAdmissibleAxialForce_axialForceConst (by norm_num : (0 : ℝ) < 100)
  have hratio : (0 : ℝ) / 100 < 2 := by norm_num
  have hg : IsAdmissibleControlGains 1 2 6 1 1 (1 / 100) (3 / 2) := by
    rw [isAdmissibleControlGains_iff]; norm_num
  obtain ⟨U₀, hU₀_dom, hU₀_u1, hU₀_du1, hU₀_v, hU₀_w, hint_der, hint_curv⟩ :=
    exists_disproof_state
  let ℋ := BeamEnergySpace hσ q hq 6 1 (3 / 2) (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let A := beamOperator hσ q hq 1 2 6 1 1 (3 / 2) (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let hmd := isMDissipative_beamOperator (hσ := hσ) (q := q) (hq := hq) (κ_r := 1) (κ_v := 2)
    (κ_b := 6) (κ_a := 1) (κ_d := 1) (γ := 3 / 2) (τ := 1 / 100)
    (hκb := by norm_num) (hκr := by norm_num) (hγ := by norm_num) (hτ := by norm_num) hg
  let hden := dense_beamOperatorDomain (hσ := hσ) (q := q) (hq := hq) (κ_r := 1) (κ_v := 2)
    (κ_b := 6) (κ_a := 1) (κ_d := 1) (γ := 3 / 2) (τ := 1 / 100)
    (hκb := by norm_num) (hκr := by norm_num) (hγ := by norm_num) (hτ := by norm_num) hg
  let S := hmd.yosidaLimitSemigroup hden
  have hgen : S.toStronglyContinuousSemigroup.generator = A :=
    hmd.yosidaLimitSemigroup_generator hden
  have hU₀_S : U₀ ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain, hgen]
    exact hU₀_dom
  let U : ℝ → ℋ := fun t ↦ S.realOperator t U₀
  have hsol : TauCeti.Semigroups.IsClassicalSolution A U₀ U := by
    have hsolS := S.toStronglyContinuousSemigroup.isClassicalSolution_realOperator ⟨U₀, hU₀_S⟩
    rw [hgen] at hsolS
    exact hsolS
  obtain ⟨hU0, U', hU'_cont, hU'_spec⟩ := TauCeti.Semigroups.isClassicalSolution_iff.mp hsol
  let dG : ℝ → ℝ := fun t ↦
    ⟪(U' t).v, lyapunovMulL hσ 100 0 (U t).u⟫_ℝ + ⟪(U t).v, lyapunovMulL hσ 100 0 (U' t).u⟫_ℝ +
      2 * (3 / 2) * (1 / 100) *
        ⟪expHalfWeightL (1 / 100) (U' t).w, expHalfWeightL (1 / 100) (U t).w⟫_ℝ
  let oneLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := (memLp_const (1 : ℝ)).toLp _
  let rhsCont : ℝ → ℝ := fun t ↦
    -bulkDecayRate σ 100 0 (1 / 100) * beamEnergy (U t) +
      lemma1CoeffDelayedSq q 1 (3 / 2) (1 / 100) *
        ((U' t).u.evalOneL - (1 / 100 : ℝ) * ⟪oneLp, (U' t).w⟫_ℝ) ^ 2 +
      lemma1CoeffVelSq q 2 (3 / 2) * (U' t).u.evalOneL ^ 2 +
      lemma1CoeffUSq σ q 100 0 6 * (U t).u.evalOneL ^ 2 +
      lemma1CoeffUxSq σ q 100 0 1 * (U t).u.derivOneL ^ 2 +
      lemma1CoeffUxtSq σ q 100 0 1 * (U' t).u.derivOneL ^ 2
  have hrhs_eq : ∀ {t : ℝ} (ht : 0 ≤ t),
      rhsCont t =
        -bulkDecayRate σ 100 0 (1 / 100) * beamEnergy (U t) +
          lemma1CoeffDelayedSq q 1 (3 / 2) (1 / 100) *
            (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 +
          lemma1CoeffVelSq q 2 (3 / 2) *
            ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 +
          lemma1CoeffUSq σ q 100 0 6 * (U t).u.evalOneL ^ 2 +
          lemma1CoeffUxSq σ q 100 0 1 * (U t).u.derivOneL ^ 2 +
          lemma1CoeffUxtSq σ q 100 0 1 *
            ((mem_beamOperator_domain_iff (U t)).mp
              (hsol.mem_domain ht)).velocityH2.derivOneL ^ 2 := by
    intro t ht
    obtain ⟨hut, _, hU'_eq⟩ := hU'_spec t ht
    let hU := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
    have hU'u : (U' t).u = hU.velocityH2 := by
      have h := congrArg BeamEnergySpace.u hU'_eq
      rw [beamOperator_apply_u] at h
      exact h
    have hU'w : (U' t).w = -((1 / 100 : ℝ)⁻¹) • TauCeti.W1p.gradient hU.delayH1 := by
      have h := congrArg BeamEnergySpace.w hU'_eq
      rw [beamOperator_apply_w] at h
      exact h
    have hw_rep1 : (U' t).u.evalOneL - (1 / 100 : ℝ) * ⟪oneLp, (U' t).w⟫_ℝ = wRep1 hU.delayH1 := by
      have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
        hU.delayH1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← wRep0_apply, ← wRep1_apply, hU.delay_trace_zero] at hftc
      have hgrad_w : TauCeti.W1p.gradient hU.delayH1 = (-(1 / 100 : ℝ)) • (U' t).w := by
        rw [hU'w, smul_smul]
        norm_num
      have hint_w : ∫ s in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hU.delayH1 s =
          -(1 / 100 : ℝ) * ⟪oneLp, (U' t).w⟫_ℝ := by
        rw [← integral_one_mul_lp (U' t).w, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℝ 2 _ ↦ (g : ℝ → ℝ))
          hgrad_w), Lp.coeFn_smul (-(1 / 100 : ℝ)) (U' t).w] with s hs1 hs2
        rw [hs1, hs2, Pi.smul_apply, smul_eq_mul]
      rw [hU'u]
      linarith
    dsimp only [rhsCont]
    rw [hw_rep1, hU'u]
  have hdG_0 : 0 < dG 0 - rhsCont 0 := by
    have hd_clm := lyapunovG_hasDerivWithinAt_of_hasDerivWithinAt (hU'_spec 0 le_rfl).2.1
    have hd_eq := lyapunovG_hasDerivWithinAt_eq hsol le_rfl
    have hd_val : dG 0 = _ :=
      (hd_clm.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
        (hd_eq.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
    have hups : upsilonConst σ 100 0 = 1 / 1000 := by
      rw [upsilonConst_apply, degeneracyConst_degPowerWeight (by norm_num) (by norm_num)]
      norm_num
    have hexp_ge : (2 - upsilonConst σ 100 0) ≤ 4 * Real.exp (-2 * (1 / 100)) := by
      rw [hups]
      have h1 := Real.add_one_le_exp (-2 * (1 / 100 : ℝ))
      linarith
    have hrate : bulkDecayRate σ 100 0 (1 / 100) = 2 - 1 / 1000 := by
      rw [bulkDecayRate_apply, min_eq_left hexp_ge, hups]
    let hU0_dom := (mem_beamOperator_domain_iff (U 0)).mp (hsol.mem_domain le_rfl)
    have hU0_v0 : hU0_dom.velocityH2 = 0 := hU0_dom.velocityH2_eq (by rw [map_zero, hU0, hU₀_v])
    have hU0_w0 : hU0_dom.delayH1 = 0 :=
      hU0_dom.delayH1_eq (by rw [← TauCeti.W1p.valueL_apply, map_zero, hU0, hU₀_w])
    have hU_eq0 : U 0 = U₀ := hU0
    have hdG0_simp :
        dG 0 =
          (-1 - (1 / 1000 : ℝ) / 2) * (100 * (120 / 77 : ℝ)) +
            (∫ x in Ioo (0 : ℝ) 1,
              (-(3 + (1 / 1000 : ℝ) / 2) + x * deriv σ x / σ x) *
                U₀.u.weightedSecondDerivL x ^ 2) -
            (3 : ℝ) / 1000 := by
      rw [hd_val]
      have hv_int : ∫ x in Ioo (0 : ℝ) 1, (U 0).v x ^ 2 = 0 := by
        rw [hU_eq0, hU₀_v]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
        rw [hx, Pi.zero_apply]; norm_num
      have hw_int : ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * (1 / 100) * s) * (U 0).w s ^ 2 = 0 := by
        rw [hU_eq0, hU₀_w]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with s hs
        rw [hs, Pi.zero_apply]; norm_num
      have hq_int :
          ∫ x in Ioo (0 : ℝ) 1,
              (-(1 + upsilonConst σ 100 0 / 2) * qRep q (projIcc 0 1 zero_le_one x) +
                x * TauCeti.W1p.gradient q x) * (U 0).u.derivL x ^ 2 =
            (-1 - (1 / 1000 : ℝ) / 2) * (100 * (120 / 77 : ℝ)) := by
        have hcongr :
            ∫ x in Ioo (0 : ℝ) 1,
                (-(1 + upsilonConst σ 100 0 / 2) * qRep q (projIcc 0 1 zero_le_one x) +
                  x * TauCeti.W1p.gradient q x) * (U 0).u.derivL x ^ 2 =
              ∫ x in Ioo (0 : ℝ) 1,
                ((-1 - (1 / 1000 : ℝ) / 2) * 100) * U₀.u.derivL x ^ 2 := by
          refine integral_congr_ae ?_
          have hqg : (TauCeti.W1p.gradient q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
            rw [show q = axialForceConst 100 from rfl, gradient_axialForceConst]
            exact Lp.coeFn_zero ℝ ⊤ _
          filter_upwards [hqg] with x hxg
          rw [hxg, Pi.zero_apply, hups, qRep_axialForceConst_apply, hU_eq0]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul, hint_der]
        ring
      have hbd : multiplierBoundaryForm σ q 100 0 1 2 6 1 1 (U 0).u.evalOneL (U 0).u.derivOneL
          hU0_dom.velocityH2.evalOneL (wRep1 hU0_dom.delayH1) hU0_dom.velocityH2.derivOneL =
          -(3 : ℝ) / 1000 := by
        rw [multiplierBoundaryForm_apply, hU0_v0, hU0_w0, map_zero, map_zero, wRep1_zero,
          hU_eq0, hU₀_u1, hU₀_du1, hups]
        norm_num
      have hdel : (3 / 2 : ℝ) * (hU0_dom.velocityH2.evalOneL ^ 2 -
          Real.exp (-2 * (1 / 100)) * wRep1 hU0_dom.delayH1 ^ 2) = 0 := by
        rw [hU0_v0, hU0_w0, map_zero, wRep1_zero]
        norm_num
      rw [hv_int, hw_int, hq_int, hbd, hdel, hU_eq0, hups]
      ring
    have hcurv_ge :
        -(3 - (1 / 1000 : ℝ) / 2) * (8 / 7 : ℝ) ≤
          ∫ x in Ioo (0 : ℝ) 1,
            (-(3 + (1 / 1000 : ℝ) / 2) + x * deriv σ x / σ x) *
              U₀.u.weightedSecondDerivL x ^ 2 := by
      have hcongr :
          ∫ x in Ioo (0 : ℝ) 1,
              (-(3 + (1 / 1000 : ℝ) / 2) + x * deriv σ x / σ x) *
                U₀.u.weightedSecondDerivL x ^ 2 =
            -(3 - (1 / 1000 : ℝ) / 2) *
              ∫ x in Ioo (0 : ℝ) 1, U₀.u.weightedSecondDerivL x ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [disproof_sigma_ratio_ae] with x hx
        rw [hx]
        ring
      rw [hcongr]
      linarith [hint_curv]
    have hrhs0_eq :
        rhsCont 0 =
          -(2 - 1 / 1000 : ℝ) *
              (((∫ x in Ioo (0 : ℝ) 1, U₀.u.weightedSecondDerivL x ^ 2) +
                100 * (120 / 77 : ℝ) + 6) / 2) +
            lemma1CoeffUSq σ q 100 0 6 := by
      rw [hrhs_eq le_rfl, hrate, beamEnergy_eq, hU0_v0, hU0_w0, map_zero, map_zero, wRep1_zero,
        hU_eq0, hU₀_v, hU₀_w, hU₀_u1, hU₀_du1]
      have hv_int : ∫ x in Ioo (0 : ℝ) 1, (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) x ^ 2 =
          0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
        rw [hx, Pi.zero_apply]; norm_num
      have hq_int :
          ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U₀.u.derivL x ^ 2 =
            100 * (120 / 77 : ℝ) := by
        have hcongr :
            ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U₀.u.derivL x ^ 2 =
              100 * ∫ x in Ioo (0 : ℝ) 1, U₀.u.derivL x ^ 2 := by
          rw [← MeasureTheory.integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only
            rw [show q = axialForceConst 100 from rfl, qRep_axialForceConst_apply])
        rw [hcongr, hint_der]
      rw [hv_int, hq_int]
      ring
    have hcoeffU : lemma1CoeffUSq σ q 100 0 6 = (108 / 100 : ℝ) + 25 * (1 / 1000 : ℝ) ^ 2 := by
      rw [lemma1CoeffUSq_apply, qAt1_axialForceConst, hups]
      norm_num
    have hint_curv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, U₀.u.weightedSecondDerivL x ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hdG0_simp, hrhs0_eq, hcoeffU]
    linarith [hcurv_ge, hint_curv_nn]
  have hdG_cont : ContinuousOn dG (Ici 0) := by
    have hU_cont : ContinuousOn U (Ici 0) := hsol.continuousOn
    have hvU : ContinuousOn (fun t ↦ (U t).v) (Ici 0) := by
      simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
        BeamEnergySpace.vL.continuous.comp_continuousOn hU_cont
    have hvU' : ContinuousOn (fun t ↦ (U' t).v) (Ici 0) := by
      simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
        BeamEnergySpace.vL.continuous.comp_continuousOn hU'_cont
    have hmU : ContinuousOn (fun t ↦ lyapunovMulL hσ 100 0 (U t).u) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        ((lyapunovMulL hσ 100 0).comp BeamEnergySpace.uL).continuous.comp_continuousOn hU_cont
    have hmU' : ContinuousOn (fun t ↦ lyapunovMulL hσ 100 0 (U' t).u) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        ((lyapunovMulL hσ 100 0).comp BeamEnergySpace.uL).continuous.comp_continuousOn hU'_cont
    have hwU : ContinuousOn (fun t ↦ expHalfWeightL (1 / 100) (U t).w) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply] using
        ((expHalfWeightL (1 / 100)).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU_cont
    have hwU' : ContinuousOn (fun t ↦ expHalfWeightL (1 / 100) (U' t).w) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply] using
        ((expHalfWeightL (1 / 100)).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU'_cont
    exact ((hvU'.inner hmU).add (hvU.inner hmU')).add (continuousOn_const.mul (hwU'.inner hwU))
  have hrhs_cont : ContinuousOn rhsCont (Ici 0) := by
    have hU_cont : ContinuousOn U (Ici 0) := hsol.continuousOn
    have hE_cont : ContinuousOn (fun t ↦ beamEnergy (U t)) (Ici 0) :=
      continuous_beamEnergy.comp_continuousOn hU_cont
    have hu1_cont : ContinuousOn (fun t ↦ (U t).u.evalOneL) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        (DegenerateH2Clamped.evalOneL.comp BeamEnergySpace.uL).continuous.comp_continuousOn hU_cont
    have hdu1_cont : ContinuousOn (fun t ↦ (U t).u.derivOneL) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        (DegenerateH2Clamped.derivOneL.comp BeamEnergySpace.uL).continuous.comp_continuousOn hU_cont
    have hu1'_cont : ContinuousOn (fun t ↦ (U' t).u.evalOneL) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        (DegenerateH2Clamped.evalOneL.comp BeamEnergySpace.uL).continuous.comp_continuousOn hU'_cont
    have hdu1'_cont : ContinuousOn (fun t ↦ (U' t).u.derivOneL) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
        (DegenerateH2Clamped.derivOneL.comp BeamEnergySpace.uL).continuous.comp_continuousOn
          hU'_cont
    have hw'_cont : ContinuousOn (fun t ↦ ⟪oneLp, (U' t).w⟫_ℝ) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply,
        innerSL_apply_apply] using
        ((innerSL ℝ oneLp).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU'_cont
    have hdel_cont : ContinuousOn (fun t ↦ (U' t).u.evalOneL - (1 / 100 : ℝ) * ⟪oneLp, (U' t).w⟫_ℝ)
        (Ici 0) :=
      hu1'_cont.sub (continuousOn_const.mul hw'_cont)
    exact (((((continuousOn_const.mul hE_cont).add (continuousOn_const.mul (hdel_cont.pow 2))).add
      (continuousOn_const.mul (hu1'_cont.pow 2))).add (continuousOn_const.mul (hu1_cont.pow 2))).add
      (continuousOn_const.mul (hdu1_cont.pow 2))).add
      (continuousOn_const.mul (hdu1'_cont.pow 2))
  have hdiff_cont : ContinuousWithinAt (fun t ↦ dG t - rhsCont t) (Ici 0) 0 :=
    (hdG_cont.sub hrhs_cont) 0 le_rfl
  have hmem_nhds : (fun t ↦ dG t - rhsCont t) ⁻¹' Ioi 0 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
    hdiff_cont.tendsto (Ioi_mem_nhds hdG_0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ici 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith,
      ht_pos.le⟩
  have hpos_t : 0 < dG t - rhsCont t := hδ_sub ht_mem
  have hd_t : HasDerivAt (fun r ↦ lyapunovG (U r)) (dG t) t :=
    (lyapunovG_hasDerivWithinAt_of_hasDerivWithinAt
      (hU'_spec t ht_pos.le).2.1).hasDerivAt (Ici_mem_nhds ht_pos)
  have hbound := hall hσ hq hratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hg hU₀_dom hsol ht_pos (dG t) hd_t
  rw [← hrhs_eq ht_pos.le] at hbound
  linarith

/-- **Case-1 Disproof of literal Eq. (69) (`a2.tex:1035–1039`)**: literal `eq:69` fails under all
standing and local hypotheses of Lemma 1 because it omits the boundary energy term
`+(bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u(1, t)² + κ_r * u_x(1, t)²)` present in `eq:39`. -/
theorem lemma1_literal_eq69_disproof :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂), q₂ / q₀ < 2 →
        ∀ {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
          (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ),
          IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ →
          ∀ {U₀ : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ},
            U₀ ∈ (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain →
            ∀ {U : ℝ → BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ}
              (hsol : TauCeti.Semigroups.IsClassicalSolution
                (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U),
              ∀ {t : ℝ} (ht : 0 ≤ t) (d : ℝ),
                HasDerivWithinAt (fun r ↦ lyapunovG (U r)) d (Ici 0) t →
                d ≤ -bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
                  lemma1CoeffDelayedSq q κ_d γ τ *
                    (wRep1 ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht)).delayH1) ^ 2 +
                  lemma1CoeffVelSq q κ_v γ *
                    ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 +
                  lemma1CoeffUSq σ q q₀ q₂ κ_b * (U t).u.evalOneL ^ 2 +
                  lemma1CoeffUxSq σ q q₀ q₂ κ_r * (U t).u.derivOneL ^ 2 +
                  lemma1CoeffUxtSq σ q q₀ q₂ κ_a *
                    ((mem_beamOperator_domain_iff (U t)).mp
                      (hsol.mem_domain ht)).velocityH2.derivOneL ^ 2) := by
  intro hall
  refine lemma1_literal_eq69_disproof_pos
    fun {σ} hσ {q} {q₀ q₁ q₂} hq hratio {κ_r κ_v κ_b κ_a κ_d γ τ} hκb hκr hγ hτ _ _ hg
      {U₀} hU₀ {U} hsol {t} ht d hd ↦
    hall hσ hq hratio hκb hκr hγ hτ hg hU₀ hsol ht.le d hd.hasDerivWithinAt

/-- **Joint Non-Vacuity Witness for Lemma 1 and Lemma 2**: produces a concrete nonzero beam datum
`U₀ ∈ D(𝔸)` (`U₀ ≠ 0`) and classical solution `U` satisfying all standing and local hypotheses of
Lemma 1 and Lemma 2 simultaneously (`IsWeaklyDegenerate`,
`IsAdmissibleAxialForce`, `q₂ / q₀ < 2`, `IsAdmissibleControlGains`, `0 < κ_b`, `0 < κ_r`, and
`IsAdmissibleLyapunovEps`). -/
theorem lemma1_hypotheses_nonvacuous :
    ∃ (σ : ℝ → ℝ) (hwd : IsWeaklyDegenerate σ) (q : W1Inf) (q₀ q₁ q₂ : ℝ)
      (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_r κ_v κ_b κ_a κ_d γ τ ε : ℝ)
      (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ),
      q₂ / q₀ < 2 ∧ 0 < κ_b ∧ 0 < κ_r ∧
        IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ ∧
        IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε ∧
        ∃ (U₀ : BeamEnergySpace hwd.isDegenerateWeight q hq κ_b κ_r γ τ hκb hκr hγ hτ)
          (U : ℝ → BeamEnergySpace hwd.isDegenerateWeight q hq κ_b κ_r γ τ hκb hκr hγ hτ),
          U₀ ∈ (beamOperator hwd.isDegenerateWeight q hq κ_r κ_v κ_b κ_a κ_d γ τ
            hκb hκr hγ hτ).domain ∧
          U₀ ≠ 0 ∧
          TauCeti.Semigroups.IsClassicalSolution
            (beamOperator hwd.isDegenerateWeight q hq κ_r κ_v κ_b κ_a κ_d γ τ
              hκb hκr hγ hτ) U₀ U := by
  let σ : ℝ → ℝ := degPowerWeight (1 / 20) (1 / 1000)
  let hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight (by norm_num) (by norm_num) (by norm_num)
  let hσ := hwd.isDegenerateWeight
  let q : W1Inf := axialForceConst 100
  let hq := isAdmissibleAxialForce_axialForceConst (by norm_num : (0 : ℝ) < 100)
  have hg : IsAdmissibleControlGains 1 2 6 1 1 (1 / 100) (3 / 2) := by
    rw [isAdmissibleControlGains_iff]; norm_num
  let ε := canonicalLyapunovEps σ q 100 0 1 2 6 1 1 (3 / 2)
  have hε : IsAdmissibleLyapunovEps σ q 100 0 1 2 6 1 1 (3 / 2) ε :=
    isAdmissibleLyapunovEps_canonicalLyapunovEps hσ hq hg
  obtain ⟨U₀, hU₀_dom, hU₀_u1, _⟩ := exists_disproof_state
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    rw [h0, BeamEnergySpace.u_zero, map_zero] at hU₀_u1
    norm_num at hU₀_u1
  let hmd := isMDissipative_beamOperator (hσ := hσ) (q := q) (hq := hq) (κ_r := 1) (κ_v := 2)
    (κ_b := 6) (κ_a := 1) (κ_d := 1) (γ := 3 / 2) (τ := 1 / 100)
    (hκb := by norm_num) (hκr := by norm_num) (hγ := by norm_num) (hτ := by norm_num) hg
  let hden := dense_beamOperatorDomain (hσ := hσ) (q := q) (hq := hq) (κ_r := 1) (κ_v := 2)
    (κ_b := 6) (κ_a := 1) (κ_d := 1) (γ := 3 / 2) (τ := 1 / 100)
    (hκb := by norm_num) (hκr := by norm_num) (hγ := by norm_num) (hτ := by norm_num) hg
  let S := hmd.yosidaLimitSemigroup hden
  have hgen : S.toStronglyContinuousSemigroup.generator =
      beamOperator hσ q hq 1 2 6 1 1 (3 / 2) (1 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) :=
    hmd.yosidaLimitSemigroup_generator hden
  have hU₀_S : U₀ ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain, hgen]
    exact hU₀_dom
  have hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq 1 2 6 1 1 (3 / 2) (1 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      U₀ (fun t ↦ S.realOperator t U₀) := by
    have hsolS := S.toStronglyContinuousSemigroup.isClassicalSolution_realOperator ⟨U₀, hU₀_S⟩
    rwa [hgen] at hsolS
  exact ⟨σ, hwd, q, 100, 100, 0, hq, 1, 2, 6, 1, 1, 3 / 2, 1 / 100, ε,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hg, hε, U₀, fun t ↦ S.realOperator t U₀, hU₀_dom, hU₀_ne, hsol⟩

end Papers.arxiv_2512_18179
end
