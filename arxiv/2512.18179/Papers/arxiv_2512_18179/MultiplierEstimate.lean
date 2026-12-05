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

public import Papers.arxiv_2512_18179.EnergyLyapunov

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spatial Multiplier Identities and Perturbed Lyapunov Estimates

Spatial multiplier integration-by-parts identities (`eq:72`–`eq:81`), exact time derivative and
repaired boundary-aware estimate for `lyapunovG` (Lemma 1 `\label{l1}`, `eq:81`–`eq:90`), and
differential and time-integral decay inequalities for `lyapunovL` (Lemma 2 `\label{l2}`,
`eq:91`–`eq:97`) for `arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:75` (lines 1096–1099): `integral_id_mul_valueL_mul_derivL`,
  `two_mul_inner_valueL_mulIdDerivW1pL`, `integral_valueL_mul_lyapunovMulL_same`.
* `eq:72` (lines 1059–1061): `integral_mulAxialL_mul_gradient_mulIdDerivW1pL`.
* `eq:81` (lines 1143–1157): `integral_neg_gradient_flux_mul_lyapunovMulL`.
* Lemma 1 (`\label{l1}`, `eq:81`–`eq:90`, lines 1028–1266):
  `lyapunovG_hasDerivWithinAt_eq`, `lyapunovG_hasDerivWithinAt_le_eq90`,
  `lyapunovG_hasDerivWithinAt_le_boundaryForm`, and sharp repaired `lyapunovG_hasDerivWithinAt_le`.
* Lemma 2 (`\label{l2}`, `eq:91`–`eq:97`, lines 1270–1313):
  `lyapunovL_hasDerivWithinAt_le`, `integral_beamEnergy_le_lyapunovL`.

## Formalization Notes

* In Lemma 1, passing from `eq:90` to `eq:69` (`a2.tex:1035–1039`) drops
  `+(bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * u(1, t)² + κ_r * u_x(1, t)²)` from `E(t)` (`eq:39`)
  when `κ_b > 0` or `κ_r > 0`. Theorem `lyapunovG_hasDerivWithinAt_le` states the sharp repaired
  inequality, while `lemma1_literal_eq69_disproof` in `MultiplierDisproof` refutes literal `eq:69`.
  Lemma 2 (`\label{l2}`, `eq:91`–`eq:92`) holds verbatim with unmodified `C₀` because
  `lyapunov_deriv_boundary_le_C0` absorbs this omitted boundary term.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoME : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01ME :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Integration Helpers and Spatial Multiplier Identities (`eq:72`–`eq:81`) -/

private lemma integrable_lp_sq (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ f x ^ 2) (Ioo (0 : ℝ) 1) volume :=
  show Integrable (fun x ↦ f x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) from by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).norm.integrable_sq

private lemma tendsto_intervalIntegral_right_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε ↦ ∫ x in ε..1, g x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioo (0 : ℝ) 1, g x)) := by
  have hint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral'
    (c := (1 : ℝ)) (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hcont : ContinuousOn (fun ε ↦ ∫ x in ε..1, g x) (Icc (0 : ℝ) 1) :=
    ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hac.continuousOn).neg).congr
      fun x _ ↦ by simp [intervalIntegral.integral_symm 1 x]
  have h0 : ∫ x in (0 : ℝ)..1, g x = ∫ x in Ioo (0 : ℝ) 1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← h0]
  refine (hcont 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact Ioc_subset_Icc_self hx

private lemma integrableOn_sub_ratio_mul_weightedSecondDeriv_sq {σ : ℝ → ℝ}
    (hσ : IsDegenerateWeight σ) (u : DegenerateH2 hσ) (c : ℝ) :
    IntegrableOn (fun x ↦ (c - x * deriv σ x / σ x) * u.weightedSecondDerivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
  have hd_cont : ContinuousOn (deriv σ) (Ioo (0 : ℝ) 1) :=
    ((hσ.contDiffOn_Ioc.mono Ioo_subset_Ioc_self).continuousOn_derivWithin
      isOpen_Ioo.uniqueDiffOn le_rfl).congr fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm
  have hcont : ContinuousOn (fun x ↦ c - x * deriv σ x / σ x) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub ((continuousOn_id.mul hd_cont).div
      (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self) fun x hx ↦
        (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).ne')
  have hxi_sq : IntegrableOn (fun x ↦ u.weightedSecondDerivL x ^ 2) (Ioo (0 : ℝ) 1) volume :=
    integrable_lp_sq u.weightedSecondDerivL
  refine (hxi_sq.const_mul (|c| + degeneracyConst σ)).mono'
    ((hcont.aestronglyMeasurable measurableSet_Ioo).mul hxi_sq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hσx : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)
  have hrat : |x * deriv σ x / σ x| ≤ degeneracyConst σ := by
    rw [abs_div, abs_mul, abs_of_pos hx.1, abs_of_pos hσx, div_le_iff₀ hσx]
    exact hσ.mul_abs_deriv_le hx
  have htri : |c - x * deriv σ x / σ x| ≤ |c| + degeneracyConst σ :=
    (abs_sub _ _).trans (add_le_add_right hrat |c|)
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right htri (sq_nonneg _)

private lemma integrableOn_axialLin_mul_lp_sq (q : W1Inf) (a b : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn
      (fun x ↦ (a * qRep q (projIcc 0 1 zero_le_one x) + b * (x * TauCeti.W1p.gradient q x)) *
        f x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
  have hq_meas : AEStronglyMeasurable (fun x ↦ qRep q (projIcc 0 1 zero_le_one x))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((qRep q).continuous.comp continuous_projIcc).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun x ↦ x * TauCeti.W1p.gradient q x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    continuous_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient q))
  have hf_sq : IntegrableOn (fun x ↦ f x ^ 2) (Ioo (0 : ℝ) 1) volume := integrable_lp_sq f
  let C : ℝ := |a| * ‖qRep q‖ + |b| * ‖TauCeti.W1p.gradient q‖
  refine (hf_sq.const_mul C).mono'
    (((hq_meas.const_mul a).add (hg_meas.const_mul b)).mul hf_sq.aestronglyMeasurable) ?_
  filter_upwards [MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient q),
    ae_restrict_mem measurableSet_Ioo] with x hqgrad hx
  have h1 : |a * qRep q (projIcc 0 1 zero_le_one x)| ≤ |a| * ‖qRep q‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (qRep q) _) (abs_nonneg _)
  have h2 : |b * (x * TauCeti.W1p.gradient q x)| ≤ |b| * ‖TauCeti.W1p.gradient q‖ := by
    rw [abs_mul, abs_mul, abs_of_pos hx.1]
    have hx1 : x * |TauCeti.W1p.gradient q x| ≤ 1 * ‖TauCeti.W1p.gradient q‖ :=
      mul_le_mul hx.2.le (by simpa [Real.norm_eq_abs] using hqgrad) (abs_nonneg _) zero_le_one
    rw [one_mul] at hx1
    exact mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
  have htri : |a * qRep q (projIcc 0 1 zero_le_one x) + b * (x * TauCeti.W1p.gradient q x)| ≤ C :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right htri (sq_nonneg _)

/-- Spatial kinetic multiplier integration-by-parts identity (`eq:75`):
`∫_0^1 x v(x) v'(x) dx = v(1)^2 / 2 - (1 / 2) ∫_0^1 v(x)^2 dx` for `v ∈ H_{σ,0}^2(0, 1)`. -/
theorem integral_id_mul_valueL_mul_derivL {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (v₀ : BeamH2Zero hσ) :
    ∫ x in Ioo (0 : ℝ) 1, x * v₀.valueL x * v₀.derivL x =
      v₀.evalOneL ^ 2 / 2 - (1 / 2) * ∫ x in Ioo (0 : ℝ) 1, v₀.valueL x ^ 2 := by
  let V : ℝ → ℝ := fun x ↦ v₀.repL (projIcc 0 1 zero_le_one x)
  have hV_def : V = fun x ↦
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) v₀.toW1pL
        (projIcc 0 1 zero_le_one x) := by
    ext x
    dsimp only [V]
    rw [v₀.repL_eq, DegenerateH2.repL_def, v₀.toW1pL_eq]
  have hV_ac : AbsolutelyContinuousOnInterval V 0 1 := by
    rw [hV_def]
    exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v₀.toW1pL
  have hV_sq_ac : AbsolutelyContinuousOnInterval (fun x ↦ V x ^ 2) 0 1 :=
    hV_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ 2) fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
  have hid_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hgrad_eq : TauCeti.W1p.gradient v₀.toW1pL = v₀.derivL := by
    rw [v₀.toW1pL_eq, ← DegenerateH2.derivL_apply_eq_w1p_gradient, v₀.derivL_eq]
  have hV_sq_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (fun y ↦ V y ^ 2) (2 * V x * v₀.derivL x) x := by
    have hae := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL
      (zero_lt_one : (0 : ℝ) < 1) v₀.toW1pL
    filter_upwards [hae] with x hx hm
    have hx' : HasDerivAt V (v₀.derivL x) x := by
      rw [hV_def, ← hgrad_eq]
      exact hx hm
    exact (HasDerivAt.comp x (by simpa using hasDerivAt_pow 2 (V x) :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * V x) (V x)) hx').congr_deriv (by ring)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hid_ac hV_sq_ac (Filter.Eventually.of_forall fun x _ ↦ hasDerivAt_id x) hV_sq_deriv
  have hV1 : V 1 = v₀.evalOneL := by
    dsimp only [V]
    rw [v₀.evalOneL_eq, DegenerateH2.evalOneL_apply, v₀.repL_eq]
    simp
  have hV_ae : (v₀.valueL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] V := by
    rw [v₀.valueL_eq]
    refine (DegenerateH2.valueL_ae_eq_repL v₀.toDegenerateH2L).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ by dsimp only [V]; rw [v₀.repL_eq]
  have hLHS : ∫ x in (0 : ℝ)..1, x * (2 * V x * v₀.derivL x) =
      2 * ∫ x in Ioo (0 : ℝ) 1, x * v₀.valueL x * v₀.derivL x := by
    rw [show (∫ x in (0 : ℝ)..1, x * (2 * V x * v₀.derivL x)) =
        2 * ∫ x in (0 : ℝ)..1, x * V x * v₀.derivL x by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact congrArg (2 * ·) (integral_congr_ae (hV_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
  have hRHS : ∫ x in (0 : ℝ)..1, 1 * V x ^ 2 = ∫ x in Ioo (0 : ℝ) 1, v₀.valueL x ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hV_ae.mono fun x hx ↦ by dsimp only; rw [one_mul, hx])
  rw [hLHS, hRHS, hV1] at hibp
  linarith

/-- Hilbert-space version of `eq:75`:
`2 * ⟪v₀.valueL, value (mulIdDerivW1pL v₀)⟫ = v₀(1)^2 - ‖v₀‖^2`. -/
theorem two_mul_inner_valueL_mulIdDerivW1pL {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (v₀ : BeamH2Zero hσ) :
    2 * ⟪v₀.valueL, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL v₀.toDegenerateH2L)⟫_ℝ =
      v₀.evalOneL ^ 2 - ‖v₀.valueL‖ ^ 2 := by
  have hnorm_sq : ‖v₀.valueL‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, v₀.valueL x ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq v₀.valueL]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hinner :
      ⟪v₀.valueL, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL v₀.toDegenerateH2L)⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, x * v₀.valueL x * v₀.derivL x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [DegenerateH2.value_mulIdDerivW1pL_ae v₀.toDegenerateH2L] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, ← v₀.derivL_eq]
    ring
  rw [hinner, hnorm_sq, integral_id_mul_valueL_mul_derivL v₀]
  ring

/-- Exact self-pairing of `v₀.valueL` with `lyapunovMulL hσ q₀ q₂ v₀` on `(0, 1)`. -/
theorem integral_valueL_mul_lyapunovMulL_same {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (q₀ q₂ : ℝ) (v₀ : BeamH2Zero hσ) :
    ⟪v₀.valueL, lyapunovMulL hσ q₀ q₂ v₀⟫_ℝ =
      (-1 + upsilonConst σ q₀ q₂ / 2) * ‖v₀.valueL‖ ^ 2 + v₀.evalOneL ^ 2 := by
  rw [lyapunovMulL_apply, inner_add_right, inner_smul_right, inner_smul_right,
    two_mul_inner_valueL_mulIdDerivW1pL v₀, real_inner_self_eq_norm_sq]
  ring

/-- Axial multiplier integration-by-parts identity (`eq:72`) written via `mulIdDerivW1pL`. -/
theorem integral_mulAxialL_mul_gradient_mulIdDerivW1pL {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (q : W1Inf) (u : BeamH2Zero hσ) :
    ∫ x in Ioo (0 : ℝ) 1,
        mulAxialL q u.derivL x *
          TauCeti.W1p.gradient (DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L) x =
      (1 / 2) * qAt1 q * u.derivOneL ^ 2 +
        (1 / 2) * ∫ x in Ioo (0 : ℝ) 1,
          (qRep q (projIcc 0 1 zero_le_one x) - x * TauCeti.W1p.gradient q x) *
            u.derivL x ^ 2 := by
  let w := DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L
  have hsub_ibp : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∫ x in a..1, mulAxialL q u.derivL x * (TauCeti.W1p.gradient w x - u.derivL x) =
        (1 / 2) * qAt1 q * u.derivOneL ^ 2 -
          (1 / 2) * (qRep q (projIcc 0 1 zero_le_one a) * (a * u.derivRep a ^ 2)) -
          (1 / 2) * ∫ x in a..1,
            (qRep q (projIcc 0 1 zero_le_one x) + x * TauCeti.W1p.gradient q x) *
              u.derivL x ^ 2 := by
    intro a ha0 ha1
    let Q : ℝ → ℝ := fun x ↦ qRep q (projIcc 0 1 zero_le_one x)
    let xQ : ℝ → ℝ := fun x ↦ x * Q x
    let Dsq : ℝ → ℝ := fun x ↦ u.toDegenerateH2L.derivRep x ^ 2
    have hsub_uIcc : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0.le le_rfl
    have hxQ_ac : AbsolutelyContinuousOnInterval xQ a 1 :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk
        ((absolutelyContinuousOnInterval_qRep q).mono hsub_uIcc)).comp_of_contDiffAt
        (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) fun _ _ ↦ (contDiff_mul (n := 1)).contDiffAt
    have hD_ac : AbsolutelyContinuousOnInterval u.toDegenerateH2L.derivRep a 1 :=
      DegenerateH2.absolutelyContinuousOnInterval_derivRep u.toDegenerateH2L ha0 ha1
    have hDsq_ac : AbsolutelyContinuousOnInterval Dsq a 1 :=
      hD_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ 2) fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
    have hxQ_deriv : ∀ᵐ x, x ∈ uIoc a 1 →
        HasDerivAt xQ (Q x + x * TauCeti.W1p.gradient q x) x := by
      filter_upwards [ae_hasDerivAt_qRep q] with x hx hm
      have hx01 : x ∈ uIoc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one]; rw [uIoc_of_le ha1] at hm
        exact ⟨ha0.trans hm.1, hm.2⟩
      exact ((hasDerivAt_id x).mul (hx hx01)).congr_deriv
        (by simp only [id_eq]; dsimp only [Q]; ring)
    have hDsq_deriv : ∀ᵐ x, x ∈ uIoc a 1 →
        HasDerivAt Dsq
          (2 * u.toDegenerateH2L.derivRep x *
            (u.weightedSecondDerivL x / Real.sqrt (σ x))) x := by
      have hae := (ae_restrict_iff' measurableSet_Ioo).mp
        (DegenerateH2.ae_hasDerivAt_derivRep u.toDegenerateH2L)
      filter_upwards [hae, volume.ae_ne (1 : ℝ)] with x hx hne1 hm
      rw [uIoc_of_le ha1] at hm
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hm.1, lt_of_le_of_ne hm.2 hne1⟩
      have hd := hx hxIoo
      rw [← u.weightedSecondDerivL_eq] at hd
      exact (HasDerivAt.comp x (by simpa using hasDerivAt_pow 2 (u.toDegenerateH2L.derivRep x) :
        HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u.toDegenerateH2L.derivRep x)
          (u.toDegenerateH2L.derivRep x)) hd).congr_deriv (by ring)
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hxQ_ac hDsq_ac hxQ_deriv hDsq_deriv
    have hL_congr :
        ∫ x in a..1, xQ x * (2 * u.toDegenerateH2L.derivRep x *
          (u.weightedSecondDerivL x / Real.sqrt (σ x))) =
          2 * ∫ x in a..1, mulAxialL q u.derivL x * (TauCeti.W1p.gradient w x - u.derivL x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ha1]
      rcases eq_or_lt_of_le ha1 with rfl | _
      · simp
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (coeFn_mulAxialL q u.derivL),
          (ae_restrict_iff' measurableSet_Ioo).mp (DegenerateH2.gradient_mulIdDerivW1pL_ae
            u.toDegenerateH2L),
          (ae_restrict_iff' measurableSet_Ioo).mp (DegenerateH2.derivL_ae_eq_derivRep
            u.toDegenerateH2L),
          volume.ae_ne (1 : ℝ)] with x hax hgr hrep hne1 hm
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hm.1, lt_of_le_of_ne hm.2 hne1⟩
        rw [hax hxIoo, hgr hxIoo, ← u.derivL_eq, ← u.weightedSecondDerivL_eq,
          u.derivL_eq, hrep hxIoo]
        dsimp only [xQ, Q]
        ring
    have hR_congr : ∫ x in a..1, (Q x + x * TauCeti.W1p.gradient q x) * Dsq x =
        ∫ x in a..1, (Q x + x * TauCeti.W1p.gradient q x) * u.derivL x ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ha1]
      rcases eq_or_lt_of_le ha1 with rfl | _
      · simp
      · filter_upwards
          [(ae_restrict_iff' measurableSet_Ioo).mp
            (DegenerateH2.derivL_ae_eq_derivRep u.toDegenerateH2L),
          volume.ae_ne (1 : ℝ)] with x hrep hne1 hm
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hm.1, lt_of_le_of_ne hm.2 hne1⟩
        dsimp only [Dsq]
        rw [u.derivL_eq, hrep hxIoo]
    have hxQ1 : xQ 1 = qAt1 q := by simp [xQ, Q, qAt1_apply]
    have hDsq1 : Dsq 1 = u.derivOneL ^ 2 := by
      dsimp only [Dsq]
      rw [DegenerateH2.derivRep_one, ← u.derivOneL_eq]
    have hxQaDsqa : xQ a * Dsq a = Q a * (a * u.derivRep a ^ 2) := by
      dsimp only [xQ, Dsq]
      rw [DegenerateH2Clamped.derivRep_apply]
      ring
    rw [hL_congr, hR_congr, hxQ1, hDsq1, hxQaDsqa] at hibp
    linarith
  have hi_diff : IntegrableOn
      (fun x ↦ mulAxialL q u.derivL x * (TauCeti.W1p.gradient w x - u.derivL x))
      (Ioo (0 : ℝ) 1) volume := by
    refine ((Lp.memLp (mulAxialL q u.derivL)).integrable_mul
      ((Lp.memLp (TauCeti.W1p.gradient w)).sub (Lp.memLp u.derivL))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hi_plus : IntegrableOn
      (fun x ↦ (qRep q (projIcc 0 1 zero_le_one x) + x * TauCeti.W1p.gradient q x) *
        u.derivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
    simpa only [one_mul] using integrableOn_axialLin_mul_lp_sq q 1 1 u.derivL
  have hq0_lim : Tendsto (fun a : ℝ ↦ qRep q (projIcc 0 1 zero_le_one a)) (𝓝[>] (0 : ℝ))
      (𝓝 (qAt0 q)) := by
    have h0 : qAt0 q = qRep q (projIcc 0 1 zero_le_one 0) := by simp [qAt0_apply]
    rw [h0]
    exact ((qRep q).continuous.comp continuous_projIcc).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hbd_lim : Tendsto (fun a : ℝ ↦ (1 / 2) * (qRep q (projIcc 0 1 zero_le_one a) *
      (a * u.derivRep a ^ 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (hq0_lim.mul
      (DegenerateH2.tendsto_mul_derivRep_sq_zero u.toDegenerateH2L)).const_mul (1 / 2 : ℝ)
    simpa only [mul_zero, DegenerateH2Clamped.derivRep_apply] using h0
  have h_lim := tendsto_nhds_unique (tendsto_intervalIntegral_right_zero hi_diff)
    (((tendsto_const_nhds.sub hbd_lim).sub
      ((tendsto_intervalIntegral_right_zero hi_plus).const_mul (1 / 2))).congr' (by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
      simpa only [Pi.sub_apply] using (hsub_ibp ha.1 ha.2).symm))
  have hi_main : IntegrableOn (fun x ↦ mulAxialL q u.derivL x * TauCeti.W1p.gradient w x)
      (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (mulAxialL q u.derivL)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient w))
  have hi_q : IntegrableOn (fun x ↦ qRep q (projIcc 0 1 zero_le_one x) * u.derivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
    simpa only [one_mul, zero_mul, add_zero] using integrableOn_axialLin_mul_lp_sq q 1 0 u.derivL
  have h_split :
      ∫ x in Ioo (0 : ℝ) 1, mulAxialL q u.derivL x * (TauCeti.W1p.gradient w x - u.derivL x) =
        (∫ x in Ioo (0 : ℝ) 1, mulAxialL q u.derivL x * TauCeti.W1p.gradient w x) -
          ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * u.derivL x ^ 2 := by
    have hi2 : IntegrableOn (fun x ↦ mulAxialL q u.derivL x * u.derivL x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (mulAxialL q u.derivL)).integrable_mul (Lp.memLp u.derivL)
    have hmul_sub :
        (∫ x in Ioo (0 : ℝ) 1,
            mulAxialL q u.derivL x * (TauCeti.W1p.gradient w x - u.derivL x)) =
          ∫ x in Ioo (0 : ℝ) 1,
            (mulAxialL q u.derivL x * TauCeti.W1p.gradient w x -
              mulAxialL q u.derivL x * u.derivL x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_sub _ _ _)
    rw [hmul_sub, integral_sub hi_main hi2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulAxialL q u.derivL] with x hx
    rw [hx]; ring
  have hcomb :
      (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * u.derivL x ^ 2) -
          (1 / 2) * ∫ x in Ioo (0 : ℝ) 1,
            (qRep q (projIcc 0 1 zero_le_one x) + x * TauCeti.W1p.gradient q x) * u.derivL x ^ 2 =
        (1 / 2) * ∫ x in Ioo (0 : ℝ) 1,
          (qRep q (projIcc 0 1 zero_le_one x) - x * TauCeti.W1p.gradient q x) *
            u.derivL x ^ 2 := by
    have hi_minus : IntegrableOn
        (fun x ↦ (qRep q (projIcc 0 1 zero_le_one x) - x * TauCeti.W1p.gradient q x) *
          u.derivL x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      simpa only [one_mul, neg_mul, sub_eq_add_neg] using
        integrableOn_axialLin_mul_lp_sq q 1 (-1) u.derivL
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_sub hi_q (hi_plus.const_mul (1 / 2))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [h_split] at h_lim
  linarith

/-- Spatial multiplier identity (`eq:81`) on `beamOperatorDomain`: pairing the spatial beam
operator component against `lyapunovMulL`. -/
theorem integral_neg_gradient_flux_mul_lyapunovMulL {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    {q : W1Inf} {q₀ q₁ q₂ : ℝ} {hq : IsAdmissibleAxialForce q q₀ q₁ q₂}
    {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ} {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}
    {U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    ⟪-TauCeti.W1p.gradient hU.inQSigmaQZero.flux, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ +
        ⟪U.v, lyapunovMulL hσ q₀ q₂ hU.velocityH2⟫_ℝ =
      (-1 + upsilonConst σ q₀ q₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(3 + upsilonConst σ q₀ q₂ / 2) + x * deriv σ x / σ x) *
            U.u.weightedSecondDerivL x ^ 2) +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d U.u.evalOneL U.u.derivOneL
          hU.velocityH2.evalOneL (wRep1 hU.delayH1) hU.velocityH2.derivOneL := by
  let hu := hU.inQSigmaQZero
  let v₀ := hU.velocityH2
  let w₀ := hU.delayH1
  let w := DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L
  let Υ := upsilonConst σ q₀ q₂
  have hv_norm : ‖v₀.valueL‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2 := by
    rw [hU.value_velocityH2, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq U.v]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hkin : ⟪U.v, lyapunovMulL hσ q₀ q₂ v₀⟫_ℝ =
      (-1 + Υ / 2) * (∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) + v₀.evalOneL ^ 2 := by
    conv_lhs =>
      rw [← hU.value_velocityH2, integral_valueL_mul_lyapunovMulL_same q₀ q₂ v₀, hv_norm]
  have hsplit_inner :
      ⟪-TauCeti.W1p.gradient hu.flux, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ =
        -(2 * ⟪TauCeti.W1p.gradient hu.flux, TauCeti.W1p.value w⟫_ℝ) -
          (Υ / 2) * ⟪TauCeti.W1p.gradient hu.flux, U.u.valueL⟫_ℝ := by
    rw [lyapunovMulL_apply, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hibp_w1 :
      ⟪TauCeti.W1p.gradient hu.flux, TauCeti.W1p.value w⟫_ℝ =
        wRep1 hu.flux * U.u.derivOneL -
          ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value hu.flux x * TauCeti.W1p.gradient w x := by
    have h0 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
      (zero_lt_one : (0 : ℝ) < 1) w hu.flux
    simp only [TauCeti.W1p.intervalTraceL_apply] at h0
    rw [DegenerateH2.intervalRepresentativeL_mulIdDerivW1pL_zero,
      DegenerateH2.intervalRepresentativeL_mulIdDerivW1pL_one, ← U.u.derivOneL_eq,
      ← wRep1_apply hu.flux, zero_mul, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo] at h0
    have hL : ⟪TauCeti.W1p.gradient hu.flux, TauCeti.W1p.value w⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient hu.flux x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL
        (zero_lt_one : (0 : ℝ) < 1) w] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]
    have hR :
        ∫ x in Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient w x *
              TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) hu.flux
                (projIcc 0 1 zero_le_one x) =
          ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value hu.flux x * TauCeti.W1p.gradient w x := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL
        (zero_lt_one : (0 : ℝ) < 1) hu.flux] with x hx
      rw [hx, mul_comm]
    rw [hL, h0, hR, mul_comm U.u.derivOneL (wRep1 hu.flux)]
  have hF_split :
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value hu.flux x * TauCeti.W1p.gradient w x =
        (∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.moment x * TauCeti.W1p.gradient w x) -
          ∫ x in Ioo (0 : ℝ) 1, mulAxialL q U.u.derivL x * TauCeti.W1p.gradient w x := by
    have hi1 : IntegrableOn (fun x ↦ TauCeti.W1p.gradient hu.moment x * TauCeti.W1p.gradient w x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (TauCeti.W1p.gradient hu.moment)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient w))
    have hi2 : IntegrableOn (fun x ↦ mulAxialL q U.u.derivL x * TauCeti.W1p.gradient w x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (mulAxialL q U.u.derivL)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient w))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hu.value_flux ▸ Lp.coeFn_sub (TauCeti.W1p.gradient hu.moment)
      (mulAxialL q U.u.derivL)] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  have hm_w := DegenerateH2Clamped.integral_bendingMoment_gradient_mul_gradient_mulIdDeriv U.u
    hu.moment (hu.value_moment.trans (DegenerateH2Clamped.weightedCurvatureL_eq U.u))
  rw [← wRep1_apply hu.moment] at hm_w
  have hax_w := integral_mulAxialL_mul_gradient_mulIdDerivW1pL q U.u
  have hF_u : ⟪TauCeti.W1p.gradient hu.flux, U.u.valueL⟫_ℝ =
      wRep1 hu.flux * U.u.evalOneL - wRep1 hu.moment * U.u.derivOneL +
        (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2) +
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2 := by
    have hin : ⟪TauCeti.W1p.gradient hu.flux, U.u.valueL⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.flux x * U.u.valueL x := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hin, hu.integral_gradient_flux_mul_valueL U.u]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (integral_congr_ae ?_)) (integral_congr_ae ?_)
    · exact Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [sq]
    · exact Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring
  have h_ax_plus :
      (∫ x in Ioo (0 : ℝ) 1,
          (qRep q (projIcc 0 1 zero_le_one x) - x * TauCeti.W1p.gradient q x) *
            U.u.derivL x ^ 2) +
        (Υ / 2) * ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2 =
        -(∫ x in Ioo (0 : ℝ) 1,
          (-(1 + Υ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2) := by
    have hi1 : IntegrableOn
        (fun x ↦ (qRep q (projIcc 0 1 zero_le_one x) - x * TauCeti.W1p.gradient q x) *
          U.u.derivL x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      simpa only [one_mul, neg_mul, sub_eq_add_neg] using
        integrableOn_axialLin_mul_lp_sq q 1 (-1) U.u.derivL
    have hi2 : IntegrableOn (fun x ↦ qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      simpa using integrableOn_axialLin_mul_lp_sq q 1 0 U.u.derivL
    rw [← MeasureTheory.integral_const_mul, ← integral_add hi1 (hi2.const_mul (Υ / 2)),
      ← MeasureTheory.integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have h_curv_plus :
      (∫ x in Ioo (0 : ℝ) 1, (3 - x * deriv σ x / σ x) * U.u.weightedSecondDerivL x ^ 2) +
        (Υ / 2) * ∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2 =
        -(∫ x in Ioo (0 : ℝ) 1,
          (-(3 + Υ / 2) + x * deriv σ x / σ x) * U.u.weightedSecondDerivL x ^ 2) := by
    have hi1 : IntegrableOn
        (fun x ↦ (3 - x * deriv σ x / σ x) * U.u.weightedSecondDerivL x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      simpa only [DegenerateH2Clamped.weightedSecondDerivL_eq] using
        integrableOn_sub_ratio_mul_weightedSecondDeriv_sq hσ U.u.toDegenerateH2L 3
    have hi2 : IntegrableOn (fun x ↦ U.u.weightedSecondDerivL x ^ 2) (Ioo (0 : ℝ) 1) volume :=
      integrable_lp_sq U.u.weightedSecondDerivL
    rw [← MeasureTheory.integral_const_mul, ← integral_add hi1 (hi2.const_mul (Υ / 2)),
      ← MeasureTheory.integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hm1 : wRep1 hu.moment = -(κ_r * U.u.derivOneL + κ_a * v₀.derivOneL) := by
    linarith [hU.moment_trace_one]
  have hf1 : wRep1 hu.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL :=
    hU.flux_trace_one
  rw [hsplit_inner, hibp_w1, hF_split, hm_w, hax_w, hF_u, hkin, multiplierBoundaryForm_apply,
    eq_sub_of_add_eq h_ax_plus, eq_sub_of_add_eq h_curv_plus, hm1, hf1]
  ring

/-! ### 2. Lemma 1: Exact Derivative, Eq. (90), and Repaired Bound -/

section Lemma1

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ

private lemma lyapunovG_deriv_eval_eq (U : ℋ)
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    ⟪-TauCeti.W1p.gradient hU.inQSigmaQZero.flux, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ +
        ⟪U.v, lyapunovMulL hσ q₀ q₂ hU.velocityH2⟫_ℝ +
        2 * γ * τ * ⟪expHalfWeightL τ (-(τ⁻¹) • TauCeti.W1p.gradient hU.delayH1),
          expHalfWeightL τ U.w⟫_ℝ =
      (-1 + upsilonConst σ q₀ q₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(3 + upsilonConst σ q₀ q₂ / 2) + x * deriv σ x / σ x) *
            U.u.weightedSecondDerivL x ^ 2) -
        2 * γ * τ * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * U.w s ^ 2) +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d U.u.evalOneL U.u.derivOneL
          hU.velocityH2.evalOneL (wRep1 hU.delayH1) hU.velocityH2.derivOneL +
        γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2) := by
  have hspatial := integral_neg_gradient_flux_mul_lyapunovMulL hU
  have hdelay :
      2 * γ * τ * ⟪expHalfWeightL τ (-(τ⁻¹) • TauCeti.W1p.gradient hU.delayH1),
          expHalfWeightL τ U.w⟫_ℝ =
        γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2) -
          2 * γ * τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * U.w s ^ 2 := by
    rw [map_smul, inner_smul_left, conj_trivial, inner_expHalfWeightL, ← hU.value_delayH1]
    have hcomm :
        ∫ s in Ioo (0 : ℝ) 1,
            Real.exp (-2 * τ * s) *
              (TauCeti.W1p.gradient hU.delayH1 s * TauCeti.W1p.value hU.delayH1 s) =
          ∫ s in Ioo (0 : ℝ) 1,
            Real.exp (-2 * τ * s) * TauCeti.W1p.value hU.delayH1 s *
              TauCeti.W1p.gradient hU.delayH1 s :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hτne : τ ≠ 0 := hτ.ne'
    have hibp := integral_exp_mul_transport_mul_gradient τ hU.delayH1
    rw [hU.delay_trace_zero] at hibp
    calc
      2 * γ * τ * (-(τ⁻¹) * ∫ s in Ioo (0 : ℝ) 1,
          Real.exp (-2 * τ * s) *
            (TauCeti.W1p.gradient hU.delayH1 s * TauCeti.W1p.value hU.delayH1 s))
          = γ * (-2 * ∫ s in Ioo (0 : ℝ) 1,
              Real.exp (-2 * τ * s) * TauCeti.W1p.value hU.delayH1 s *
                TauCeti.W1p.gradient hU.delayH1 s) := by
            rw [hcomm]; field_simp
      _ = γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2 -
            2 * τ * ∫ s in Ioo (0 : ℝ) 1,
              Real.exp (-2 * τ * s) * TauCeti.W1p.value hU.delayH1 s ^ 2) := by
            rw [hibp]
      _ = γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2) -
            2 * γ * τ * ∫ s in Ioo (0 : ℝ) 1,
              Real.exp (-2 * τ * s) * TauCeti.W1p.value hU.delayH1 s ^ 2 := by ring
  rw [hspatial, hdelay]
  ring

/-- Exact derivative of `lyapunovG` along any classical solution `U` of `beamOperator` at `t ≥ 0`
(`eq:81` + `eq:89`). -/
theorem lyapunovG_hasDerivWithinAt_eq {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ lyapunovG (U r))
      ((-1 + upsilonConst σ q₀ q₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (U t).v x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * (U t).u.derivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(3 + upsilonConst σ q₀ q₂ / 2) + x * deriv σ x / σ x) *
            (U t).u.weightedSecondDerivL x ^ 2) -
        2 * γ * τ * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (U t).w s ^ 2) +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d (U t).u.evalOneL (U t).u.derivOneL
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.evalOneL
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1)
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL +
        γ * (((mem_beamOperator_domain_iff (U t)).mp
            (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 -
          Real.exp (-2 * τ) *
            (wRep1 ((mem_beamOperator_domain_iff (U t)).mp
              (hsol.mem_domain ht)).delayH1) ^ 2))
      (Ici 0) t := by
  have hd := lyapunovG_hasDerivWithinAt_of_hasDerivWithinAt (hsol.hasDerivWithinAt ht)
  rw [beamOperator_apply_u, beamOperator_apply_v, beamOperator_apply_w] at hd
  rwa [lyapunovG_deriv_eval_eq (U t)
    ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht))] at hd

private lemma lyapunovG_bulk_integrals_le (U : ℋ) :
    (∫ x in Ioo (0 : ℝ) 1,
        (-(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
          x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2) +
      (∫ x in Ioo (0 : ℝ) 1,
        (-(3 + upsilonConst σ q₀ q₂ / 2) + x * deriv σ x / σ x) *
          U.u.weightedSecondDerivL x ^ 2) ≤
      (-1 + upsilonConst σ q₀ q₂ / 2) *
          (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2) +
        (-1 + upsilonConst σ q₀ q₂ / 2) *
          (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2) := by
  let Υ := upsilonConst σ q₀ q₂
  have hi_ax_lhs : IntegrableOn
      (fun x ↦ (-(1 + Υ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
        x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
    simpa only [one_mul] using integrableOn_axialLin_mul_lp_sq q (-(1 + Υ / 2)) 1 U.u.derivL
  have hi_ax_rhs : IntegrableOn
      (fun x ↦ (-1 + Υ / 2) * (qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2))
      (Ioo (0 : ℝ) 1) volume :=
    show Integrable _ (volume.restrict (Ioo (0 : ℝ) 1)) from by
      simpa only [one_mul, zero_mul, add_zero, mul_assoc] using
        (integrableOn_axialLin_mul_lp_sq q 1 0 U.u.derivL).const_mul (-1 + Υ / 2)
  have hax_le :
      ∫ x in Ioo (0 : ℝ) 1,
          (-(1 + Υ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2 ≤
        (-1 + Υ / 2) *
          ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hi_ax_lhs hi_ax_rhs ?_
    filter_upwards [ae_axial_multiplier_le σ hq] with x hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hi_wt_lhs : IntegrableOn
      (fun x ↦ (-(3 + Υ / 2) + x * deriv σ x / σ x) * U.u.weightedSecondDerivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume := by
    have hneg := (integrableOn_sub_ratio_mul_weightedSecondDeriv_sq hσ U.u.toDegenerateH2L
      (3 + Υ / 2)).neg
    refine hneg.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.neg_apply, ← DegenerateH2Clamped.weightedSecondDerivL_eq]; ring
  have hi_wt_rhs : IntegrableOn (fun x ↦ (-1 + Υ / 2) * U.u.weightedSecondDerivL x ^ 2)
      (Ioo (0 : ℝ) 1) volume :=
    (integrable_lp_sq U.u.weightedSecondDerivL).const_mul _
  have hwt_le :
      ∫ x in Ioo (0 : ℝ) 1,
          (-(3 + Υ / 2) + x * deriv σ x / σ x) * U.u.weightedSecondDerivL x ^ 2 ≤
        (-1 + Υ / 2) * ∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hi_wt_lhs hi_wt_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hσpos : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)
    have hpt : -(3 + Υ / 2) + x * deriv σ x / σ x ≤ -1 + Υ / 2 := by
      have hwm := weight_multiplier_le hσ q₀ q₂ hx
      rw [← div_le_div_iff_of_pos_right hσpos] at hwm
      have hL : (-(3 + Υ / 2) * σ x + x * deriv σ x) / σ x =
          -(3 + Υ / 2) + x * deriv σ x / σ x := by
        field_simp [hσpos.ne']
      have hR : ((-1 + Υ / 2) * σ x) / σ x = -1 + Υ / 2 := by
        field_simp [hσpos.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hpt (sq_nonneg _)
  linarith

/-- Intermediate multiplier bound matching `eq:90` (`a2.tex:1256–1264`) along any classical
solution `U` of `beamOperator`. -/
theorem lyapunovG_hasDerivWithinAt_le_eq90 {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun r ↦ lyapunovG (U r)) d (Ici 0) t ∧
      d ≤ (-1 + upsilonConst σ q₀ q₂ / 2) *
          ((∫ x in Ioo (0 : ℝ) 1, (U t).v x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (U t).u.derivL x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, (U t).u.weightedSecondDerivL x ^ 2)) -
        2 * γ * τ * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (U t).w s ^ 2) +
        lemma1CoeffDelayedSq q κ_d γ τ *
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 +
        lemma1CoeffVelSq q κ_v γ *
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 +
        lemma1CoeffUSq σ q q₀ q₂ κ_b * (U t).u.evalOneL ^ 2 +
        lemma1CoeffUxSq σ q q₀ q₂ κ_r * (U t).u.derivOneL ^ 2 +
        lemma1CoeffUxtSq σ q q₀ q₂ κ_a *
          ((mem_beamOperator_domain_iff (U t)).mp
            (hsol.mem_domain ht)).velocityH2.derivOneL ^ 2 := by
  let hU := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
  refine ⟨_, lyapunovG_hasDerivWithinAt_eq hsol ht, ?_⟩
  have hbulk := lyapunovG_bulk_integrals_le (U t)
  have hbd := multiplierBoundaryForm_add_delay_le_lemma1 hσ.apply_one_pos hq.qAt1_pos
    (upsilonConst_pos hσ q₀ q₂).le κ_r κ_v κ_b κ_a κ_d γ τ
    (U t).u.evalOneL (U t).u.derivOneL hU.velocityH2.evalOneL (wRep1 hU.delayH1)
    hU.velocityH2.derivOneL
  linarith

private lemma lyapunovG_deriv_eval_le_boundaryForm (hratio : q₂ / q₀ < 2) (U : ℋ)
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    (-1 + upsilonConst σ q₀ q₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(1 + upsilonConst σ q₀ q₂ / 2) * qRep q (projIcc 0 1 zero_le_one x) +
            x * TauCeti.W1p.gradient q x) * U.u.derivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (-(3 + upsilonConst σ q₀ q₂ / 2) + x * deriv σ x / σ x) *
            U.u.weightedSecondDerivL x ^ 2) -
        2 * γ * τ * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * U.w s ^ 2) +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d U.u.evalOneL U.u.derivOneL
          hU.velocityH2.evalOneL (wRep1 hU.delayH1) hU.velocityH2.derivOneL +
        γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2) ≤
      -bulkDecayRate σ q₀ q₂ τ * beamEnergy U +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d U.u.evalOneL U.u.derivOneL
          hU.velocityH2.evalOneL (wRep1 hU.delayH1) hU.velocityH2.derivOneL +
        γ * (hU.velocityH2.evalOneL ^ 2 - Real.exp (-2 * τ) * wRep1 hU.delayH1 ^ 2) +
        (bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b * U.u.evalOneL ^ 2 + κ_r * U.u.derivOneL ^ 2) := by
  let α₀ := bulkDecayRate σ q₀ q₂ τ
  have hα_pos : 0 ≤ α₀ := (bulkDecayRate_pos hσ hratio τ).le
  have hα_ups : -1 + upsilonConst σ q₀ q₂ / 2 ≤ -(α₀ / 2) := by
    linarith [bulkDecayRate_le_two_sub_upsilonConst σ q₀ q₂ τ]
  have hα_exp : -(4 * Real.exp (-2 * τ) / 2) ≤ -(α₀ / 2) := by
    linarith [bulkDecayRate_le_four_mul_exp σ q₀ q₂ τ]
  have hbulk := lyapunovG_bulk_integrals_le U
  have hv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hax_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2 :=
    integral_nonneg fun _ ↦ mul_nonneg (hq.qRep_nonneg _) (sq_nonneg _)
  have hcurv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsp_le :
      (-1 + upsilonConst σ q₀ q₂ / 2) *
          ((∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2)) ≤
        -(α₀ / 2) *
          ((∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2)) :=
    mul_le_mul_of_nonneg_right hα_ups (by linarith)
  have hw_exp := exp_mul_integral_value_sq_le_integral_exp_mul_value_sq hτ hU.delayH1
  rw [hU.value_delayH1] at hw_exp
  have hw_nn : 0 ≤ γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2) :=
    mul_nonneg (mul_pos hγ hτ).le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hw_le1 : -2 * γ * τ * (∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * U.w s ^ 2) ≤
      -(4 * Real.exp (-2 * τ) / 2) * (γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hw_exp (mul_pos hγ hτ).le
    linarith
  have hw_le2 : -(4 * Real.exp (-2 * τ) / 2) * (γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2)) ≤
      -(α₀ / 2) * (γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2)) :=
    mul_le_mul_of_nonneg_right hα_exp hw_nn
  have hE : beamEnergy U =
      ((∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2) +
        γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2) +
        κ_b * U.u.evalOneL ^ 2 + κ_r * U.u.derivOneL ^ 2) / 2 :=
    beamEnergy_eq U
  rw [hE]
  linarith

/-- Sharp boundary-form version of Lemma 1 keeping `multiplierBoundaryForm` and the
omitted `+(bulkDecayRate / 2) * (κ_b u(1)² + κ_r u_x(1)²)` term explicit for Lemma 2. -/
theorem lyapunovG_hasDerivWithinAt_le_boundaryForm (hratio : q₂ / q₀ < 2) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun r ↦ lyapunovG (U r)) d (Ici 0) t ∧
      d ≤ -bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
        multiplierBoundaryForm σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d (U t).u.evalOneL (U t).u.derivOneL
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.evalOneL
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1)
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL +
        γ * (((mem_beamOperator_domain_iff (U t)).mp
            (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 -
          Real.exp (-2 * τ) *
            (wRep1 ((mem_beamOperator_domain_iff (U t)).mp
              (hsol.mem_domain ht)).delayH1) ^ 2) +
        (bulkDecayRate σ q₀ q₂ τ / 2) *
          (κ_b * (U t).u.evalOneL ^ 2 + κ_r * (U t).u.derivOneL ^ 2) :=
  ⟨_, lyapunovG_hasDerivWithinAt_eq hsol ht,
    lyapunovG_deriv_eval_le_boundaryForm hratio (U t)
      ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht))⟩

/-- **Sharp Repaired Lemma 1 (`\label{l1}`, `eq:69`–`eq:90`)**: multiplier derivative estimate for
`G(U(t))`, including the boundary energy term
`+(bulkDecayRate σ q₀ q₂ τ / 2) * (κ_b u(1, t)² + κ_r u_x(1, t)²)` omitted when passing from
`eq:90` to literal `eq:69` in `a2.tex:1035–1039`. -/
theorem lyapunovG_hasDerivWithinAt_le (hratio : q₂ / q₀ < 2) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun r ↦ lyapunovG (U r)) d (Ici 0) t ∧
      d ≤ -bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
        (bulkDecayRate σ q₀ q₂ τ / 2) *
          (κ_b * (U t).u.evalOneL ^ 2 + κ_r * (U t).u.derivOneL ^ 2) +
        lemma1CoeffDelayedSq q κ_d γ τ *
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 +
        lemma1CoeffVelSq q κ_v γ *
          ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.evalOneL ^ 2 +
        lemma1CoeffUSq σ q q₀ q₂ κ_b * (U t).u.evalOneL ^ 2 +
        lemma1CoeffUxSq σ q q₀ q₂ κ_r * (U t).u.derivOneL ^ 2 +
        lemma1CoeffUxtSq σ q q₀ q₂ κ_a *
          ((mem_beamOperator_domain_iff (U t)).mp
            (hsol.mem_domain ht)).velocityH2.derivOneL ^ 2 := by
  let hU := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
  obtain ⟨d, hd, hle⟩ := lyapunovG_hasDerivWithinAt_le_boundaryForm hratio hsol ht
  refine ⟨d, hd, hle.trans ?_⟩
  have hbd := multiplierBoundaryForm_add_delay_le_lemma1 hσ.apply_one_pos hq.qAt1_pos
    (upsilonConst_pos hσ q₀ q₂).le κ_r κ_v κ_b κ_a κ_d γ τ
    (U t).u.evalOneL (U t).u.derivOneL hU.velocityH2.evalOneL (wRep1 hU.delayH1)
    hU.velocityH2.derivOneL
  linarith

end Lemma1

/-! ### 3. Lemma 2: Perturbed Lyapunov Decay and Time-Integral Bound
(`eq:91`–`eq:97`) -/

section Lemma2

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ

private lemma lyapunovL_deriv_eval_le (hratio : q₂ / q₀ < 2)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) (U : ℋ)
    (hut : U ∈ (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain) :
    let U' := beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ ⟨U, hut⟩
    ⟪U', U⟫_ℝ + ε * (⟪U'.v, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ + ⟪U.v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ +
        2 * γ * τ * ⟪expHalfWeightL τ U'.w, expHalfWeightL τ U.w⟫_ℝ) ≤
      -ε * bulkDecayRate σ q₀ q₂ τ * beamEnergy U +
        ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
          (U.u.evalOneL ^ 2 + U.u.derivOneL ^ 2) := by
  dsimp only
  let hU := (mem_beamOperator_domain_iff U).mp hut
  rw [beamOperator_inner_self_eq ⟨U, hut⟩, beamOperator_apply_u, beamOperator_apply_v,
    beamOperator_apply_w, lyapunovG_deriv_eval_eq U hU, hU.delay_trace_zero]
  have hG_bd := lyapunovG_deriv_eval_le_boundaryForm hratio U hU
  have hG_mul := mul_le_mul_of_nonneg_left hG_bd hε.eps_pos.le
  have hC0 := lyapunov_deriv_boundary_le_C0 hσ hq hg hε U.u.evalOneL U.u.derivOneL
    hU.velocityH2.evalOneL (wRep1 hU.delayH1) hU.velocityH2.derivOneL
  linarith

/-- Pointwise Lyapunov dissipation bound along any classical solution `U` of `beamOperator` for
admissible `ε` (`eq:93`–`eq:97`, unmodified `C₀`). -/
theorem lyapunovL_hasDerivWithinAt_le (hratio : q₂ / q₀ < 2)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ lyapunovL ε (U s)) d (Ici 0) t ∧
      d ≤ -ε * bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
        ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
          ((U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2) :=
  ⟨_, lyapunovL_hasDerivWithinAt_of_hasDerivWithinAt ε (hsol.hasDerivWithinAt ht),
    lyapunovL_deriv_eval_le hratio hg hε (U t) (hsol.mem_domain ht)⟩

/-- **Lemma 2 (`\label{l2}`, `eq:91`)**: time-integral energy bound on `[r, T]` for `0 ≤ r ≤ T`
(hence all `0 < r < T`) along any classical solution `U` of `beamOperator`. -/
theorem integral_beamEnergy_le_lyapunovL (hratio : q₂ / q₀ < 2)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {ε : ℝ}
    (hε : IsAdmissibleLyapunovEps σ q q₀ q₂ κ_r κ_v κ_b κ_a κ_d γ ε) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ε * bulkDecayRate σ q₀ q₂ τ * ∫ t in r..T, beamEnergy (U t) ≤
      lyapunovL ε (U r) - lyapunovL ε (U T) +
        ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r *
          ((∫ t in r..T, (U t).u.evalOneL ^ 2) + ∫ t in r..T, (U t).u.derivOneL ^ 2) := by
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ := TauCeti.Semigroups.isClassicalSolution_iff.mp hsol
  let dL : ℝ → ℝ := fun t ↦ ⟪U' t, U t⟫_ℝ +
    ε * (⟪(U' t).v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ +
      ⟪(U t).v, lyapunovMulL hσ q₀ q₂ (U' t).u⟫_ℝ +
      2 * γ * τ * ⟪expHalfWeightL τ (U' t).w, expHalfWeightL τ (U t).w⟫_ℝ)
  have hsub : uIcc r T ⊆ Ici 0 := by
    rw [uIcc_of_le hrT]
    exact fun _ hx ↦ hr.trans hx.1
  have hdL_cont : ContinuousOn dL (uIcc r T) :=
    (continuousOn_lyapunovL_deriv ε hsol.continuousOn hU'_cont).mono hsub
  have hdL_int : IntervalIntegrable dL volume r T := hdL_cont.intervalIntegrable
  have hL_cont : ContinuousOn (fun t ↦ lyapunovL ε (U t)) (Icc r T) :=
    (continuous_lyapunovL ε).comp_continuousOn (hsol.continuousOn.mono (uIcc_of_le hrT ▸ hsub))
  have hL_deriv : ∀ t ∈ Ioo r T, HasDerivAt (fun s ↦ lyapunovL ε (U s)) (dL t) t := by
    intro t ht
    obtain ⟨_, hU_deriv, _⟩ := hU'_spec t (hr.trans ht.1.le)
    exact (lyapunovL_hasDerivWithinAt_of_hasDerivWithinAt ε hU_deriv).hasDerivAt
      (Ici_mem_nhds (hr.trans_lt ht.1))
  have hftc : ∫ t in r..T, dL t = lyapunovL ε (U T) - lyapunovL ε (U r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrT hL_cont hL_deriv hdL_int
  have hU_uIcc : ContinuousOn U (uIcc r T) := hsol.continuousOn.mono hsub
  have hE_int : IntervalIntegrable (fun t ↦ beamEnergy (U t)) volume r T :=
    (continuous_beamEnergy.comp_continuousOn hU_uIcc).intervalIntegrable
  have hu1_int : IntervalIntegrable (fun t ↦ (U t).u.evalOneL ^ 2) volume r T := by
    have hc : ContinuousOn (fun t ↦ (U t).u.evalOneL) (uIcc r T) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply]
        using (DegenerateH2Clamped.evalOneL.comp
          BeamEnergySpace.uL).continuous.comp_continuousOn hU_uIcc
    exact (hc.pow 2).intervalIntegrable
  have hux1_int : IntervalIntegrable (fun t ↦ (U t).u.derivOneL ^ 2) volume r T := by
    have hc : ContinuousOn (fun t ↦ (U t).u.derivOneL) (uIcc r T) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply]
        using (DegenerateH2Clamped.derivOneL.comp
          BeamEnergySpace.uL).continuous.comp_continuousOn hU_uIcc
    exact (hc.pow 2).intervalIntegrable
  let rhs : ℝ → ℝ := fun t ↦ -ε * bulkDecayRate σ q₀ q₂ τ * beamEnergy (U t) +
    ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r * ((U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2)
  have hrhs_int : IntervalIntegrable rhs volume r T :=
    (hE_int.const_mul (-ε * bulkDecayRate σ q₀ q₂ τ)).add
      ((hu1_int.add hux1_int).const_mul (ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r))
  have hmono : ∀ t ∈ Icc r T, dL t ≤ rhs t := by
    intro t ht
    obtain ⟨hut, _, hU'_eq⟩ := hU'_spec t (hr.trans ht.1)
    dsimp only [dL, rhs]
    rw [hU'_eq]
    exact lyapunovL_deriv_eval_le hratio hg hε (U t) hut
  have hint_le := intervalIntegral.integral_mono_on hrT hdL_int hrhs_int hmono
  have hrhs_eq : ∫ t in r..T, rhs t =
      (-ε * bulkDecayRate σ q₀ q₂ τ) * (∫ t in r..T, beamEnergy (U t)) +
        (ε * lyapunovBoundaryConstC0 σ q q₀ q₂ κ_b κ_r) *
          ((∫ t in r..T, (U t).u.evalOneL ^ 2) + ∫ t in r..T, (U t).u.derivOneL ^ 2) := by
    dsimp only [rhs]
    rw [intervalIntegral.integral_add (hE_int.const_mul _) ((hu1_int.add hux1_int).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1_int hux1_int]
  rw [hftc, hrhs_eq] at hint_le
  linarith

end Lemma2

end Papers.arxiv_2512_18179
end
