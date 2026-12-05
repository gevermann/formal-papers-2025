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

public import Papers.arxiv_2512_18179.SemigroupSetup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Beam Energy Dissipation and Perturbed Lyapunov Functional Equivalence

Energy functional `E(U) = ‖U‖² / 2` (`eq:39`), exact differentiation along classical solutions and
energy dissipation estimate (`eq:40`, `eq:46`, Proposition 2 `\label{p2}`), monotonicity along
classical and mild semigroup trajectories, and the perturbed Lyapunov functional
`L(U) = E(U) + ε G(U)` with its equivalence bounds (`eq:47`–`eq:55`, Proposition 3 `\label{p3}`)
for `arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:39` (lines 676–681): `beamEnergy`, `beamEnergy_eq`.
* Proposition 2 (`\label{p2}`, `eq:40`–`eq:46`, lines 683–794):
  `beamEnergy_hasDerivWithinAt_eq_of_isClassicalSolution`,
  `beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution`,
  `beamEnergy_antitoneOn_of_isClassicalSolution`,
  `beamEnergy_continuousOn_of_isMildSolution`,
  `beamEnergy_antitoneOn_of_isContractionSemigroup`,
  `beamEnergy_antitoneOn_of_isMildSolution`.
* `eq:47`–`eq:49` (lines 798–811): `expHalfWeightL`, `lyapunovMulL`, `lyapunovG`, `lyapunovG_eq`,
  `lyapunovL`.
* Proposition 3 (`\label{p3}`, `eq:50`–`eq:55`, lines 813–865): `abs_lyapunovG_le`,
  `lyapunovL_equiv`, `lyapunovL_nonneg`, `beamEnergy_le_lyapunovL_div`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local instance instFactOneLeTwoEL : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01EL :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

section Energy

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ

/-! ### 1. Beam Energy Functional and Differentiation (`eq:39`) -/

/-- Total mechanical and delay-transport energy `E(U) = ‖U‖² / 2` on `BeamEnergySpace` (`eq:39`).
-/
def beamEnergy (U : ℋ) : ℝ := ‖U‖ ^ 2 / 2

/-- Definitional formula for `beamEnergy`. -/
theorem beamEnergy_def :
    (beamEnergy : ℋ → ℝ) = fun U ↦ ‖U‖ ^ 2 / 2 := by rfl

/-- Evaluation formula for `beamEnergy`. -/
@[simp, grind =] theorem beamEnergy_apply (U : ℋ) : beamEnergy U = ‖U‖ ^ 2 / 2 := by rfl

/-- Nonnegativity of `beamEnergy`. -/
theorem beamEnergy_nonneg (U : ℋ) : 0 ≤ beamEnergy U := by
  rw [beamEnergy_apply]; positivity

/-- Zero state has zero energy. -/
@[grind =] theorem beamEnergy_zero : beamEnergy (0 : ℋ) = 0 := by
  simp [beamEnergy_apply]

/-- Continuity of `beamEnergy` on `BeamEnergySpace`. -/
theorem continuous_beamEnergy : Continuous (beamEnergy : ℋ → ℝ) :=
  (continuous_norm.pow 2).div_const 2

/-- Expanded norm-squared formula for `beamEnergy`. -/
theorem beamEnergy_eq_norms (U : ℋ) :
    beamEnergy U =
      (‖U.v‖ ^ 2 + ‖U.u.weightedSecondDerivL‖ ^ 2 + ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 +
          γ * τ * ‖U.w‖ ^ 2 + κ_b * U.u.evalOneL ^ 2 + κ_r * U.u.derivOneL ^ 2) / 2 := by
  rw [beamEnergy_apply, BeamEnergySpace.norm_sq_eq]

/-- Integral expansion of `beamEnergy` matching `eq:39` verbatim. -/
theorem beamEnergy_eq (U : ℋ) :
    beamEnergy U =
      ((∫ x in Ioo (0 : ℝ) 1, U.v x ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x ^ 2) +
          γ * τ * (∫ s in Ioo (0 : ℝ) 1, U.w s ^ 2) +
          κ_b * U.u.evalOneL ^ 2 + κ_r * U.u.derivOneL ^ 2) / 2 := by
  have hsq : ∀ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := fun f ↦ by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [beamEnergy_eq_norms, hsq U.v, hsq U.u.weightedSecondDerivL, norm_mulSqrtAxialL_sq, hsq U.w]

/-- Chain rule for `beamEnergy` along any differentiable trajectory `U : ℝ → ℋ`. -/
theorem beamEnergy_hasDerivWithinAt_of_hasDerivWithinAt {U : ℝ → ℋ} {U' : ℋ}
    {s : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r ↦ beamEnergy (U r)) ⟪U', U t⟫_ℝ s t := by
  have hinner : HasDerivWithinAt (fun r ↦ ⟪U r, U r⟫_ℝ) (⟪U t, U'⟫_ℝ + ⟪U', U t⟫_ℝ) s t :=
    hU.inner ℝ hU
  have hdiv : HasDerivWithinAt (fun r ↦ ⟪U r, U r⟫_ℝ / 2)
      ((⟪U t, U'⟫_ℝ + ⟪U', U t⟫_ℝ) / 2) s t :=
    hinner.div_const 2
  have hfun : (fun r ↦ beamEnergy (U r)) = fun r ↦ ⟪U r, U r⟫_ℝ / 2 := by
    ext r; rw [beamEnergy_apply, real_inner_self_eq_norm_sq]
  have hder : (⟪U t, U'⟫_ℝ + ⟪U', U t⟫_ℝ) / 2 = ⟪U', U t⟫_ℝ := by
    rw [real_inner_comm (U t) U']; ring
  rw [hfun, ← hder]
  exact hdiv

/-! ### 2. Proposition 2: Energy Dissipation and Monotonicity (`eq:40`–`eq:46`) -/

/-- Exact energy derivative identity along any classical solution of `beamOperator` (`eq:46`). -/
theorem beamEnergy_hasDerivWithinAt_eq_of_isClassicalSolution {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ beamEnergy (U r))
      (-(κ_v - γ / 2) *
          (wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 -
        (γ / 2) *
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 -
        κ_d * wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1 *
          wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1 -
        κ_a * (((mem_beamOperator_domain_iff (U t)).mp
          (hsol.mem_domain ht)).velocityH2.derivOneL) ^ 2)
      (Ici 0) t := by
  have hd := beamEnergy_hasDerivWithinAt_of_hasDerivWithinAt (hsol.hasDerivWithinAt ht)
  rw [beamOperator_inner_self_eq ⟨U t, hsol.mem_domain ht⟩] at hd
  exact hd

/-- **Proposition 2 (`\label{p2}`, `eq:40`)**: energy dissipation bound along any classical
solution of `beamOperator` under `IsAdmissibleControlGains`. -/
theorem beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun r ↦ beamEnergy (U r)) d (Ici 0) t ∧
      d ≤ -dissipationConst κ_v κ_d κ_a γ *
        ((wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 +
          (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1) ^ 2 +
          (((mem_beamOperator_domain_iff (U t)).mp
            (hsol.mem_domain ht)).velocityH2.derivOneL) ^ 2) ∧
      d ≤ 0 := by
  let hU := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
  refine ⟨-(κ_v - γ / 2) * (wRep0 hU.delayH1) ^ 2 - (γ / 2) * (wRep1 hU.delayH1) ^ 2 -
      κ_d * wRep0 hU.delayH1 * wRep1 hU.delayH1 - κ_a * (hU.velocityH2.derivOneL) ^ 2,
    beamEnergy_hasDerivWithinAt_eq_of_isClassicalSolution hsol ht,
    boundary_dissipation_quadratic_le κ_v κ_d κ_a γ _ _ _,
    hg.boundary_dissipation_quadratic_nonpos _ _ _⟩

/-- Energy is nonincreasing on `[0, ∞)` along any classical solution of `beamOperator`. -/
theorem beamEnergy_antitoneOn_of_isClassicalSolution
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U) :
    AntitoneOn (fun t ↦ beamEnergy (U t)) (Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ beamEnergy (U t)) (Ici 0) :=
    continuous_beamEnergy.comp_continuousOn hsol.continuousOn
  have hdiff : ∀ t ∈ interior (Ici (0 : ℝ)),
      ∃ d : ℝ, HasDerivAt (fun r ↦ beamEnergy (U r)) d t ∧ d ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    obtain ⟨d, hd, _, hnonpos⟩ :=
      beamEnergy_hasDerivWithinAt_le_of_isClassicalSolution hg hsol ht.le
    exact ⟨d, hd.hasDerivAt (Ici_mem_nhds ht), hnonpos⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    (fun t ht ↦ (hdiff t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      obtain ⟨d, hd, hnonpos⟩ := hdiff t ht
      rwa [hd.deriv])

/-- Continuity of `t ↦ beamEnergy (U t)` on `[0, ∞)` along any mild solution. -/
theorem beamEnergy_continuousOn_of_isMildSolution {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsMildSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U) :
    ContinuousOn (fun t ↦ beamEnergy (U t)) (Ici 0) :=
  continuous_beamEnergy.comp_continuousOn hsol.continuousOn

/-- Energy is nonincreasing on `[0, ∞)` along any orbit of a contraction semigroup on `ℋ`. -/
theorem beamEnergy_antitoneOn_of_isContractionSemigroup
    (S : TauCeti.Semigroups.ContractionSemigroup ℋ) (U₀ : ℋ) :
    AntitoneOn (fun t ↦ beamEnergy (S.realOperator t U₀)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 ≤ t₁ := ht₁
  have hdiff : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hstep : S.realOperator t₂ U₀ = S.realOperator (t₂ - t₁) (S.realOperator t₁ U₀) := by
    rw [← S.toStronglyContinuousSemigroup.realOperator_add_apply (t₂ - t₁) t₁ hdiff ht₁',
      sub_add_cancel]
  have hnorm : ‖S.realOperator t₂ U₀‖ ≤ ‖S.realOperator t₁ U₀‖ := by
    rw [hstep]
    calc
      ‖S.realOperator (t₂ - t₁) (S.realOperator t₁ U₀)‖ ≤
          ‖S.realOperator (t₂ - t₁)‖ * ‖S.realOperator t₁ U₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖S.realOperator t₁ U₀‖ :=
        mul_le_mul_of_nonneg_right (S.contracting_real (t₂ - t₁)) (norm_nonneg _)
      _ = ‖S.realOperator t₁ U₀‖ := one_mul _
  dsimp only
  rw [beamEnergy_apply, beamEnergy_apply]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) zero_le_two

/-- Energy is nonincreasing on `[0, ∞)` along any mild solution of `beamOperator`. -/
theorem beamEnergy_antitoneOn_of_isMildSolution
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsMildSolution
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) U₀ U) :
    AntitoneOn (fun t ↦ beamEnergy (U t)) (Ici 0) := by
  let hmd := isMDissipative_beamOperator (hσ := hσ) (q := q) (hq := hq) (κ_r := κ_r)
    (κ_v := κ_v) (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d) (γ := γ) (τ := τ)
    (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) hg
  let hden := dense_beamOperatorDomain (hσ := hσ) (q := q) (hq := hq) (κ_r := κ_r)
    (κ_v := κ_v) (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d) (γ := γ) (τ := τ)
    (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) hg
  let S := hmd.yosidaLimitSemigroup hden
  have hgen : S.toStronglyContinuousSemigroup.generator =
      beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ :=
    hmd.yosidaLimitSemigroup_generator hden
  have hsolS : TauCeti.Semigroups.IsMildSolution S.toStronglyContinuousSemigroup.generator U₀ U :=
    hgen.symm ▸ hsol
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [hsolS.eq_realOperator ht₁, hsolS.eq_realOperator ht₂]
  exact beamEnergy_antitoneOn_of_isContractionSemigroup S U₀ ht₁ ht₂ hle

end Energy

/-! ### 3. Exponential Weight, Spatial Multiplier, and Lyapunov Functional (`eq:47`–`eq:48`) -/

section Lyapunov

private lemma memLp_expHalfWeight (τ : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun s ↦ Real.exp (-τ * projIcc (0 : ℝ) 1 zero_le_one s) * w s) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-τ * projIcc (0 : ℝ) 1 zero_le_one s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))
  refine (Lp.memLp w).of_le_mul (c := max 1 (Real.exp (-τ)))
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)) ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hs0 : (0 : ℝ) ≤ projIcc (0 : ℝ) 1 zero_le_one s := (projIcc (0 : ℝ) 1 zero_le_one s).2.1
  have hs1 : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ≤ 1 := (projIcc (0 : ℝ) 1 zero_le_one s).2.2
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)

/-- Bounded multiplication operator `w ↦ (s ↦ e^{-τ s} w(s))` on `L²(0, 1)`. -/
def expHalfWeightL (τ : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_expHalfWeight τ w).toLp _
      map_add' := fun w₁ w₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_expHalfWeight τ (w₁ + w₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_expHalfWeight τ w₁).toLp _) ((memLp_expHalfWeight τ w₂).toLp _),
          (memLp_expHalfWeight τ w₁).coeFn_toLp, (memLp_expHalfWeight τ w₂).coeFn_toLp,
          Lp.coeFn_add w₁ w₂] with s h12 hadd h1 h2 hw
        rw [h12, hadd, Pi.add_apply, h1, h2, hw, Pi.add_apply, mul_add]
      map_smul' := fun c w ↦ by
        apply Lp.ext
        filter_upwards [(memLp_expHalfWeight τ (c • w)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_expHalfWeight τ w).toLp _),
          (memLp_expHalfWeight τ w).coeFn_toLp, Lp.coeFn_smul c w] with s hcw hsm hw hws
        rw [hcw, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hw, hws, Pi.smul_apply,
          smul_eq_mul]
        ring }
    (max 1 (Real.exp (-τ)))
    fun w ↦ Lp.norm_le_mul_norm_of_ae_le_mul <|
      (memLp_expHalfWeight τ w).coeFn_toLp.mono fun s hs ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hs, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hs0 : (0 : ℝ) ≤ projIcc (0 : ℝ) 1 zero_le_one s :=
          (projIcc (0 : ℝ) 1 zero_le_one s).2.1
        have hs1 : (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ≤ 1 :=
          (projIcc (0 : ℝ) 1 zero_le_one s).2.2
        rcases le_or_gt 0 τ with hτ0 | hτ0
        · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)

/-- Almost-everywhere evaluation formula for `expHalfWeightL τ` on `(0, 1)`. -/
theorem coeFn_expHalfWeightL (τ : ℝ) (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      expHalfWeightL τ w s = Real.exp (-τ * s) * w s := by
  filter_upwards [(memLp_expHalfWeight τ w).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with s hs hm
  change ((memLp_expHalfWeight τ w).toLp _) s = _
  rw [hs, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]

/-- Inner product of `expHalfWeightL τ w₁` and `expHalfWeightL τ w₂` on `L²(0, 1)`. -/
theorem inner_expHalfWeightL (τ : ℝ)
    (w₁ w₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪expHalfWeightL τ w₁, expHalfWeightL τ w₂⟫_ℝ =
      ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (w₁ s * w₂ s) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expHalfWeightL τ w₁, coeFn_expHalfWeightL τ w₂] with s h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]
  have hexp : Real.exp (-τ * s) * Real.exp (-τ * s) = Real.exp (-2 * τ * s) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  calc
    Real.exp (-τ * s) * w₂ s * (Real.exp (-τ * s) * w₁ s) =
        (Real.exp (-τ * s) * Real.exp (-τ * s)) * (w₁ s * w₂ s) := by ring
    _ = Real.exp (-2 * τ * s) * (w₁ s * w₂ s) := by rw [hexp]

/-- Squared `L²(0, 1)` norm of `expHalfWeightL τ w` equals `∫_0^1 e^{-2 τ s} w(s)² ds`. -/
theorem norm_expHalfWeightL_sq (τ : ℝ) (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖expHalfWeightL τ w‖ ^ 2 = ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (w s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_expHalfWeightL]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [sq])

/-- Contraction bound `‖expHalfWeightL τ w‖² ≤ ‖w‖²` for `τ > 0`. -/
theorem norm_expHalfWeightL_sq_le {τ : ℝ} (hτ : 0 < τ)
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖expHalfWeightL τ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hle : ‖expHalfWeightL τ w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul (c := (1 : ℝ)) <| by
      filter_upwards [coeFn_expHalfWeightL τ w, ae_restrict_mem measurableSet_Ioo] with s hs hm
      rw [hs, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by nlinarith [hm.1])) (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ

/-- Continuous linear spatial multiplier `u ↦ 2 x u' + (Υ_{σ, q} / 2) u` from `BeamH2Zero hσ`
into `L²(0, 1)` (`eq:48`). -/
def lyapunovMulL (hσ : IsDegenerateWeight σ) (q₀ q₂ : ℝ) :
    BeamH2Zero hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (2 : ℝ) •
      (TauCeti.W1p.valueL.comp
        (DegenerateH2.mulIdDerivW1pL.comp DegenerateH2Clamped.toDegenerateH2L)) +
    (upsilonConst σ q₀ q₂ / 2) • DegenerateH2Clamped.valueL

/-- Definitional formula for `lyapunovMulL`. -/
theorem lyapunovMulL_def (hσ : IsDegenerateWeight σ) (q₀ q₂ : ℝ) :
    lyapunovMulL hσ q₀ q₂ =
      (2 : ℝ) •
          (TauCeti.W1p.valueL.comp
            (DegenerateH2.mulIdDerivW1pL.comp DegenerateH2Clamped.toDegenerateH2L)) +
        (upsilonConst σ q₀ q₂ / 2) • DegenerateH2Clamped.valueL := by rfl

/-- Evaluation formula for `lyapunovMulL`. -/
@[simp] theorem lyapunovMulL_apply (hσ : IsDegenerateWeight σ) (q₀ q₂ : ℝ) (u : BeamH2Zero hσ) :
    lyapunovMulL hσ q₀ q₂ u =
      (2 : ℝ) • TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L) +
        (upsilonConst σ q₀ q₂ / 2) • u.valueL := by
  rw [lyapunovMulL_def, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]

/-- Almost-everywhere evaluation formula for `lyapunovMulL` on `(0, 1)`. -/
theorem coeFn_lyapunovMulL (hσ : IsDegenerateWeight σ) (q₀ q₂ : ℝ) (u : BeamH2Zero hσ) :
    (lyapunovMulL hσ q₀ q₂ u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * x * u.derivL x + (upsilonConst σ q₀ q₂ / 2) * u.valueL x := by
  rw [lyapunovMulL_apply]
  filter_upwards [Lp.coeFn_add
      ((2 : ℝ) • TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L))
      ((upsilonConst σ q₀ q₂ / 2) • u.valueL),
    Lp.coeFn_smul (2 : ℝ) (TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L)),
    Lp.coeFn_smul (upsilonConst σ q₀ q₂ / 2) u.valueL,
    DegenerateH2.value_mulIdDerivW1pL_ae u.toDegenerateH2L] with x hadd hsm1 hsm2 hmul
  rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul,
    hmul, ← DegenerateH2Clamped.derivL_eq u]
  ring

/-- Perturbation functional `G(U)` for the Lyapunov function (`eq:48`). -/
def lyapunovG (U : ℋ) : ℝ :=
  ⟪U.v, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ +
    γ * τ * ⟪expHalfWeightL τ U.w, expHalfWeightL τ U.w⟫_ℝ

/-- Definitional formula for `lyapunovG`. -/
theorem lyapunovG_def :
    (lyapunovG : ℋ → ℝ) = fun U ↦
      ⟪U.v, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ +
        γ * τ * ⟪expHalfWeightL τ U.w, expHalfWeightL τ U.w⟫_ℝ := by rfl

/-- Evaluation formula for `lyapunovG`. -/
@[simp, grind =] theorem lyapunovG_apply (U : ℋ) :
    lyapunovG U =
      ⟪U.v, lyapunovMulL hσ q₀ q₂ U.u⟫_ℝ +
        γ * τ * ⟪expHalfWeightL τ U.w, expHalfWeightL τ U.w⟫_ℝ := by rfl

/-- Integral representation of `lyapunovG` matching `eq:48` verbatim. -/
theorem lyapunovG_eq (U : ℋ) :
    lyapunovG U =
      (∫ x in Ioo (0 : ℝ) 1,
          U.v x * (2 * x * U.u.derivL x + (upsilonConst σ q₀ q₂ / 2) * U.u.valueL x)) +
        γ * τ * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * s) * (U.w s) ^ 2 := by
  rw [lyapunovG_apply, MeasureTheory.L2.inner_def, real_inner_self_eq_norm_sq,
    norm_expHalfWeightL_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lyapunovMulL hσ q₀ q₂ U.u] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Continuity of `lyapunovG` on `BeamEnergySpace`. -/
theorem continuous_lyapunovG : Continuous (lyapunovG : ℋ → ℝ) := by
  have h1 : Continuous (fun U : ℋ ↦ ⟪BeamEnergySpace.vL U,
      (lyapunovMulL hσ q₀ q₂).comp BeamEnergySpace.uL U⟫_ℝ) :=
    BeamEnergySpace.vL.continuous.inner ((lyapunovMulL hσ q₀ q₂).comp BeamEnergySpace.uL).continuous
  have h2 : Continuous (fun U : ℋ ↦
      γ * τ * ⟪(expHalfWeightL τ).comp BeamEnergySpace.wL U,
        (expHalfWeightL τ).comp BeamEnergySpace.wL U⟫_ℝ) :=
    continuous_const.mul (((expHalfWeightL τ).comp BeamEnergySpace.wL).continuous.inner
      ((expHalfWeightL τ).comp BeamEnergySpace.wL).continuous)
  simpa only [lyapunovG_def, Pi.add_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.vL_apply,
    BeamEnergySpace.uL_apply, BeamEnergySpace.wL_apply] using h1.add h2

/-- Perturbed Lyapunov functional `L(U) = E(U) + ε G(U)` (`eq:47`). -/
def lyapunovL (ε : ℝ) (U : ℋ) : ℝ := beamEnergy U + ε * lyapunovG U

/-- Definitional formula for `lyapunovL`. -/
theorem lyapunovL_def (ε : ℝ) :
    (lyapunovL ε : ℋ → ℝ) = fun U ↦ beamEnergy U + ε * lyapunovG U := by rfl

/-- Evaluation formula for `lyapunovL`. -/
@[simp, grind =] theorem lyapunovL_apply (ε : ℝ) (U : ℋ) :
    lyapunovL ε U = beamEnergy U + ε * lyapunovG U := by rfl

/-- Continuity of `lyapunovL ε` on `BeamEnergySpace`. -/
theorem continuous_lyapunovL (ε : ℝ) : Continuous (lyapunovL ε : ℋ → ℝ) :=
  continuous_beamEnergy.add (continuous_const.mul continuous_lyapunovG)

/-- Chain rule for `lyapunovG` along any differentiable trajectory `U : ℝ → ℋ`. -/
theorem lyapunovG_hasDerivWithinAt_of_hasDerivWithinAt {U : ℝ → ℋ} {U' : ℋ}
    {s : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r ↦ lyapunovG (U r))
      (⟪U'.v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ +
        ⟪(U t).v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ +
        2 * γ * τ * ⟪expHalfWeightL τ U'.w, expHalfWeightL τ (U t).w⟫_ℝ) s t := by
  have hv : HasDerivWithinAt (fun r ↦ (U r).v) U'.v s t := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      (BeamEnergySpace.vL.hasFDerivAt.comp_hasDerivWithinAt t hU)
  have hu : HasDerivWithinAt (fun r ↦ lyapunovMulL hσ q₀ q₂ (U r).u)
      (lyapunovMulL hσ q₀ q₂ U'.u) s t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      (((lyapunovMulL hσ q₀ q₂).comp BeamEnergySpace.uL).hasFDerivAt.comp_hasDerivWithinAt t hU)
  have hw : HasDerivWithinAt (fun r ↦ expHalfWeightL τ (U r).w)
      (expHalfWeightL τ U'.w) s t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply] using
      (((expHalfWeightL τ).comp BeamEnergySpace.wL).hasFDerivAt.comp_hasDerivWithinAt t hU)
  have h1 : HasDerivWithinAt (fun r ↦ ⟪(U r).v, lyapunovMulL hσ q₀ q₂ (U r).u⟫_ℝ)
      (⟪(U t).v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ + ⟪U'.v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ) s t :=
    hv.inner ℝ hu
  have h2 :
      HasDerivWithinAt
        (fun r ↦ γ * τ * ⟪expHalfWeightL τ (U r).w, expHalfWeightL τ (U r).w⟫_ℝ)
        (γ * τ * (⟪expHalfWeightL τ (U t).w, expHalfWeightL τ U'.w⟫_ℝ +
          ⟪expHalfWeightL τ U'.w, expHalfWeightL τ (U t).w⟫_ℝ)) s t :=
    (hw.inner ℝ hw).const_mul (γ * τ)
  have hsum := h1.add h2
  have hder :
      (⟪(U t).v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ + ⟪U'.v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ) +
        γ * τ * (⟪expHalfWeightL τ (U t).w, expHalfWeightL τ U'.w⟫_ℝ +
          ⟪expHalfWeightL τ U'.w, expHalfWeightL τ (U t).w⟫_ℝ) =
      ⟪U'.v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ +
        ⟪(U t).v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ +
        2 * γ * τ * ⟪expHalfWeightL τ U'.w, expHalfWeightL τ (U t).w⟫_ℝ := by
    rw [real_inner_comm (expHalfWeightL τ (U t).w) (expHalfWeightL τ U'.w)]
    ring
  rwa [hder] at hsum

/-- Chain rule for `lyapunovL ε` along any differentiable trajectory `U : ℝ → ℋ`. -/
theorem lyapunovL_hasDerivWithinAt_of_hasDerivWithinAt (ε : ℝ) {U : ℝ → ℋ} {U' : ℋ}
    {s : Set ℝ} {t : ℝ} (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r ↦ lyapunovL ε (U r))
      (⟪U', U t⟫_ℝ +
        ε * (⟪U'.v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ +
          ⟪(U t).v, lyapunovMulL hσ q₀ q₂ U'.u⟫_ℝ +
          2 * γ * τ * ⟪expHalfWeightL τ U'.w, expHalfWeightL τ (U t).w⟫_ℝ)) s t :=
  (beamEnergy_hasDerivWithinAt_of_hasDerivWithinAt hU).add
    ((lyapunovG_hasDerivWithinAt_of_hasDerivWithinAt hU).const_mul ε)

/-- Explicit time derivative of `lyapunovL ε` along a pair `(U, U')` is continuous wherever `U`
and `U'` are continuous. -/
theorem continuousOn_lyapunovL_deriv (ε : ℝ) {U U' : ℝ → ℋ} {s : Set ℝ}
    (hU : ContinuousOn U s) (hU' : ContinuousOn U' s) :
    ContinuousOn
      (fun t ↦ ⟪U' t, U t⟫_ℝ +
        ε * (⟪(U' t).v, lyapunovMulL hσ q₀ q₂ (U t).u⟫_ℝ +
          ⟪(U t).v, lyapunovMulL hσ q₀ q₂ (U' t).u⟫_ℝ +
          2 * γ * τ * ⟪expHalfWeightL τ (U' t).w, expHalfWeightL τ (U t).w⟫_ℝ)) s := by
  have hvU : ContinuousOn (fun t ↦ (U t).v) s := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      BeamEnergySpace.vL.continuous.comp_continuousOn hU
  have hvU' : ContinuousOn (fun t ↦ (U' t).v) s := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      BeamEnergySpace.vL.continuous.comp_continuousOn hU'
  have hmU : ContinuousOn (fun t ↦ lyapunovMulL hσ q₀ q₂ (U t).u) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((lyapunovMulL hσ q₀ q₂).comp BeamEnergySpace.uL).continuous.comp_continuousOn hU
  have hmU' : ContinuousOn (fun t ↦ lyapunovMulL hσ q₀ q₂ (U' t).u) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((lyapunovMulL hσ q₀ q₂).comp BeamEnergySpace.uL).continuous.comp_continuousOn hU'
  have hwU : ContinuousOn (fun t ↦ expHalfWeightL τ (U t).w) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply] using
      ((expHalfWeightL τ).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU
  have hwU' : ContinuousOn (fun t ↦ expHalfWeightL τ (U' t).w) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.wL_apply] using
      ((expHalfWeightL τ).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU'
  exact (hU'.inner hU).add (continuousOn_const.mul
    (((hvU'.inner hmU).add (hvU.inner hmU')).add (continuousOn_const.mul (hwU'.inner hwU))))

/-! ### 4. Proposition 3: Lyapunov–Energy Equivalence (`eq:50`–`eq:55`) -/

private lemma norm_mulIdDerivW1pL_le_norm_derivL (u : BeamH2Zero hσ) :
    ‖TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL u.toDegenerateH2L)‖ ≤ ‖u.derivL‖ := by
  simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul (c := (1 : ℝ)) <| by
    filter_upwards [DegenerateH2.value_mulIdDerivW1pL_ae u.toDegenerateH2L,
      ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, norm_mul, Real.norm_of_nonneg hm.1.le, ← DegenerateH2Clamped.derivL_eq u]
    exact mul_le_mul_of_nonneg_right hm.2.le (norm_nonneg _)

/-- Perturbation bound `|G(U)| ≤ C_Υ E(U)` (`eq:53`–`eq:55`). -/
theorem abs_lyapunovG_le (U : ℋ) :
    |lyapunovG U| ≤ lyapunovEquivConst σ q₀ q₂ * beamEnergy U := by
  set Υ := upsilonConst σ q₀ q₂
  have hΥ_pos : 0 < Υ := upsilonConst_pos hσ q₀ q₂
  have hq0_pos : 0 < q₀ := hq.q₀_pos
  have hsplit : lyapunovG U =
      2 * ⟪U.v, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)⟫_ℝ +
        (Υ / 2) * ⟪U.v, U.u.valueL⟫_ℝ + γ * τ * ‖expHalfWeightL τ U.w‖ ^ 2 := by
    rw [lyapunovG_apply, lyapunovMulL_apply, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hmul_sq :
      ‖TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)‖ ^ 2 ≤
        (1 / q₀) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_mulIdDerivW1pL_le_norm_derivL U.u) 2).trans
      (BeamH2Zero.norm_valueL_sq_le_div_q0 U.u hq).2
  have h1 :
      |2 * ⟪U.v, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)⟫_ℝ| ≤
        ‖U.v‖ ^ 2 + (1 / q₀) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos]
    have hcs := abs_real_inner_le_norm U.v
      (TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L))
    have hy : 2 * (‖U.v‖ *
        ‖TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)‖) ≤
        ‖U.v‖ ^ 2 + ‖TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖U.v‖ -
        ‖TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)‖)]
    linarith
  have h2 : |(Υ / 2) * ⟪U.v, U.u.valueL⟫_ℝ| ≤
      (Υ / 4) * ‖U.v‖ ^ 2 + (Υ / (8 * q₀)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (half_pos hΥ_pos)]
    have hcs := abs_real_inner_le_norm U.v U.u.valueL
    have hy : ‖U.v‖ * ‖U.u.valueL‖ ≤ (1 / 2) * ‖U.v‖ ^ 2 + (1 / 2) * ‖U.u.valueL‖ ^ 2 := by
      nlinarith [sq_nonneg (‖U.v‖ - ‖U.u.valueL‖)]
    have hp := BeamH2Zero.norm_valueL_sq_le_half_div_q0 U.u hq
    have hbound : |⟪U.v, U.u.valueL⟫_ℝ| ≤
        (1 / 2) * ‖U.v‖ ^ 2 +
          (1 / 2) * ((1 / (2 * q₀)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound (half_pos hΥ_pos).le
    have hrew : (Υ / 2) * ((1 / 2) * ‖U.v‖ ^ 2 +
        (1 / 2) * ((1 / (2 * q₀)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2)) =
        (Υ / 4) * ‖U.v‖ ^ 2 + (Υ / (8 * q₀)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 := by ring
    linarith
  have h3 : |γ * τ * ‖expHalfWeightL τ U.w‖ ^ 2| ≤ γ * τ * ‖U.w‖ ^ 2 := by
    have hgt : 0 ≤ γ * τ := (mul_pos hγ hτ).le
    rw [abs_of_nonneg (mul_nonneg hgt (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_expHalfWeightL_sq_le hτ U.w) hgt
  have htri : |lyapunovG U| ≤
      (1 + Υ / 4) * ‖U.v‖ ^ 2 +
        ((1 / q₀) * (1 + Υ / 8)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 +
        1 * (γ * τ * ‖U.w‖ ^ 2) := by
    rw [hsplit]
    have habs :
        |2 * ⟪U.v, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)⟫_ℝ +
            (Υ / 2) * ⟪U.v, U.u.valueL⟫_ℝ + γ * τ * ‖expHalfWeightL τ U.w‖ ^ 2| ≤
          |2 * ⟪U.v, TauCeti.W1p.value (DegenerateH2.mulIdDerivW1pL U.u.toDegenerateH2L)⟫_ℝ| +
            |(Υ / 2) * ⟪U.v, U.u.valueL⟫_ℝ| + |γ * τ * ‖expHalfWeightL τ U.w‖ ^ 2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hcoeff : (1 / q₀) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 +
        (Υ / (8 * q₀)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 =
        ((1 / q₀) * (1 + Υ / 8)) * ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 := by ring
    linarith
  set C := lyapunovEquivConst σ q₀ q₂
  have hc1 := mul_le_mul_of_nonneg_right (one_add_upsilonConst_div_four_le σ q₀ q₂)
    (sq_nonneg ‖U.v‖)
  have hc2 := mul_le_mul_of_nonneg_right (inv_mul_one_add_upsilonConst_div_eight_le σ q₀ q₂)
    (sq_nonneg ‖mulSqrtAxialL q hq U.u.derivL‖)
  have hc3 := mul_le_mul_of_nonneg_right (one_le_lyapunovEquivConst_div_two σ q₀ q₂)
    (mul_nonneg (mul_pos hγ hτ).le (sq_nonneg ‖U.w‖))
  have hpart : ‖U.v‖ ^ 2 + ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 + γ * τ * ‖U.w‖ ^ 2 ≤
      2 * beamEnergy U := by
    rw [beamEnergy_eq_norms]
    have hrem : 0 ≤ ‖U.u.weightedSecondDerivL‖ ^ 2 + κ_b * U.u.evalOneL ^ 2 +
        κ_r * U.u.derivOneL ^ 2 := by positivity
    linarith
  have hC_pos : 0 ≤ C / 2 := by linarith [lyapunovEquivConst_pos σ q₀ q₂]
  have hfinal := mul_le_mul_of_nonneg_left hpart hC_pos
  linarith

/-- **Proposition 3 (`\label{p3}`, `eq:50`)**: equivalence of the perturbed Lyapunov functional
`L(U) = E(U) + ε G(U)` with the energy functional `E(U)` for all `ε ≥ 0`. -/
theorem lyapunovL_equiv {ε : ℝ} (hε : 0 ≤ ε) (U : ℋ) :
    theta1Const σ q₀ q₂ ε * beamEnergy U ≤ lyapunovL ε U ∧
      lyapunovL ε U ≤ theta2Const σ q₀ q₂ ε * beamEnergy U := by
  have habs := abs_le.mp (abs_lyapunovG_le U)
  have hlo := mul_le_mul_of_nonneg_left habs.1 hε
  have hhi := mul_le_mul_of_nonneg_left habs.2 hε
  rw [lyapunovL_apply, theta1Const_apply, theta2Const_apply]
  constructor <;> linarith

/-- Nonnegativity of `lyapunovL ε U` whenever `0 ≤ ε` and `0 ≤ theta1Const σ q₀ q₂ ε`. -/
theorem lyapunovL_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ theta1Const σ q₀ q₂ ε) (U : ℋ) :
    0 ≤ lyapunovL ε U :=
  (mul_nonneg hθ (beamEnergy_nonneg U)).trans (lyapunovL_equiv hε U).1

/-- Upper energy bound `E(U) ≤ L(U) / Θ₁` whenever `0 ≤ ε` and `0 < theta1Const σ q₀ q₂ ε`. -/
theorem beamEnergy_le_lyapunovL_div {ε : ℝ} (hε : 0 ≤ ε)
    (hθ : 0 < theta1Const σ q₀ q₂ ε) (U : ℋ) :
    beamEnergy U ≤ lyapunovL ε U / theta1Const σ q₀ q₂ ε := by
  rw [le_div_iff₀ hθ, mul_comm]
  exact (lyapunovL_equiv hε U).1

end Lyapunov

end Papers.arxiv_2512_18179
end
