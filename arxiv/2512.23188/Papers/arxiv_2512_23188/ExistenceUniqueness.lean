module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.SIRStability

import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Short-Time Existence and Uniqueness for the Coupled SIR FBODE

Contraction of the coupled forward-backward sweep operator `sirSubintervalSweep`, local subinterval
existence and uniqueness (`existsUnique_subinterval_boundedSIRFBODESolution`), main short-time
existence and uniqueness theorem, Nash
equilibrium corollary, and calibrated witnesses from Liu, Yang, Larsen, Martinez, and Dayanıklı
(`arXiv:2512.23188`, SI Section 2, lines 594--669; subinterval patching across larger horizons in
`SIRPatching.lean`).

## Main declarations

* `existsUnique_subinterval_boundedSIRFBODESolution`: Step 2 local Banach fixed-point solver on
  short subintervals `[a, b]`.
* `existsUnique_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_shortTime`,
  `existsUnique_boundedSIRFBODESolution_of_boundedPolicy`,
  `exists_boundedMFGNashEquilibrium_shortTime_of_boundedPolicy`,
  `calibratedSIRParams_shortTime_equilibrium`: main short-time existence/uniqueness theorem, Nash
  equilibrium corollary, bounded-policy variants, and calibrated non-vacuity witness.

## Source correspondence

* SI Section 2 (`\label{the:mfg_nash_existence_uniqueness_SIR}`, lines 594--669) &
  `\label{assu:fbode}` (with `\bar{\lambda} ≤ 1`) of `arXiv:2512.23188`:
  `existsUnique_boundedSIRFBODESolution`, `exists_boundedMFGNashEquilibrium_shortTime`,
  `existsUnique_boundedSIRFBODESolution_of_boundedPolicy`,
  `exists_boundedMFGNashEquilibrium_shortTime_of_boundedPolicy`.
* SI Section 2 (`Remark` Numerical benefit, lines 599--601) of `arXiv:2512.23188`:
  `existsUnique_subinterval_boundedSIRFBODESolution` (patching theorems in `SIRPatching.lean`).

## Formalization Notes

None in this module (see `SIRStability.lean` and `ErrataCounterexamples.lean` for Step 1 Grönwall
sign corrections).
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

/-! ### 1. Forward KFP subinterval solver, sweep contraction, and main existence theorem -/

private lemma continuousOn_aggregateZ_Icc (P : EpidemicParams) {alphaI : PopulationGroup → ℝ → ℝ}
    {p : PopulationGroup → ℝ → StateVec} (k : PopulationGroup) {a b : ℝ}
    (hc_a : ∀ l, ContinuousOn (alphaI l) (Icc a b)) (hc_p : ∀ l, ContinuousOn (p l) (Icc a b)) :
    ContinuousOn (aggregateInfectedSocialization P alphaI p k) (Icc a b) := by
  rw [show aggregateInfectedSocialization P alphaI p k = fun t ↦ ∑ l : PopulationGroup,
      P.w k l * alphaI l t * p l t .I * P.m l from
    funext fun _ ↦ aggregateInfectedSocialization_def _ _ _ _ _]
  exact continuousOn_finsetSum _ fun l _ ↦ ((continuousOn_const.mul (hc_a l)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn (hc_p l))).mul
    continuousOn_const

private noncomputable def zClampedOf (P : EpidemicParams) (lam : Policy) {a b : ℝ} (hab : a ≤ b)
    (p : C(Icc a b, PopulationGroup → StateVec)) (k : PopulationGroup) (t : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (aggregateInfectedSocialization P
    (fun l s ↦ desiredSocialization P lam l .I s)
    (fun l s ↦ IccExtend hab (fun r ↦ p r l) s) k t) : ℝ)

private lemma zClampedOf_eq_of_mem {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b : ℝ} (hab : a ≤ b)
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    {p : C(Icc a b, PopulationGroup → StateVec)}
    (hpK : ∀ t : Icc a b, ∀ k, p t k ∈ ODE.massSimplex SIRState 1) (k : PopulationGroup)
    {t : ℝ} (ht : t ∈ Icc a b) :
    zClampedOf P lam hab p k t = aggregateInfectedSocialization P
      (fun l s ↦ desiredSocialization P lam l .I s)
      (fun l s ↦ IccExtend hab (fun r ↦ p r l) s) k t := by
  dsimp only [zClampedOf]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨
    aggregateInfectedSocialization_nonneg hP
      (fun l ↦ (desiredSocialization_mem_Icc_of hP hlam_m l .I ht).1)
      fun l ↦ by rw [IccExtend_of_mem hab _ ht]; exact (hpK ⟨t, ht⟩ l).1 .I,
    aggregateInfectedSocialization_le_one hP
      (fun l ↦ desiredSocialization_mem_Icc_of hP hlam_m l .I ht)
      fun l ↦ by rw [IccExtend_of_mem hab _ ht]; exact hpK ⟨t, ht⟩ l⟩)

private lemma continuousOn_zClampedOf {P : EpidemicParams} {lam : Policy} {a b : ℝ} (hab : a ≤ b)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (p : C(Icc a b, PopulationGroup → StateVec)) (k : PopulationGroup) :
    ContinuousOn (zClampedOf P lam hab p k) (Icc a b) :=
  (continuous_subtype_val.comp continuous_projIcc).comp_continuousOn
    (continuousOn_aggregateZ_Icc P k (fun l ↦ continuousOn_desiredSocialization_Icc hlam_c l .I)
      fun l ↦ (((continuous_apply l).comp p.continuous).Icc_extend').continuousOn)

private lemma hjb_existsUnique {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) :
    ∃ u : ℝ → StateVec, ContinuousOn u (Icc a b) ∧ u b = u_term k ∧
      (∀ t ∈ Ioo a b, HasDerivAt u
        (sirHJBDriftBounded P lam k hV t (zClampedOf P lam hab p k t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤
        (‖u_term k‖ + 2 * maxCostWeight P * (b - a)) * Real.exp (sirHJBDriftLip P V * (b - a))) ∧
      ∀ u', ContinuousOn u' (Icc a b) → u' b = u_term k → (∀ t ∈ Ioo a b,
        HasDerivAt u' (sirHJBDriftBounded P lam k hV t (zClampedOf P lam hab p k t) (u' t)) t) →
        EqOn u' u (Icc a b) :=
  existsUnique_backwardHJBSol_on_Icc hP k hab hV hlam_c hlam_m
    (continuousOn_zClampedOf hab hlam_c p k)
    (fun _ _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2) (u_term k)

private noncomputable def hjbSol {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) : ℝ → StateVec :=
  Classical.choose (hjb_existsUnique hP hab hV hlam_c hlam_m u_term p k)

private lemma hjbSol_spec {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) :
    let u := hjbSol hP hab hV hlam_c hlam_m u_term p k
    ContinuousOn u (Icc a b) ∧ u b = u_term k ∧
      (∀ t ∈ Ioo a b, HasDerivAt u
        (sirHJBDriftBounded P lam k hV t (zClampedOf P lam hab p k t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤
        (‖u_term k‖ + 2 * maxCostWeight P * (b - a)) * Real.exp (sirHJBDriftLip P V * (b - a))) ∧
      ∀ u', ContinuousOn u' (Icc a b) → u' b = u_term k → (∀ t ∈ Ioo a b,
        HasDerivAt u' (sirHJBDriftBounded P lam k hV t (zClampedOf P lam hab p k t) (u' t)) t) →
        EqOn u' u (Icc a b) :=
  Classical.choose_spec (hjb_existsUnique hP hab hV hlam_c hlam_m u_term p k)

private lemma kfp_existsUnique {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → StateVec) (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) :
    let u := hjbSol hP hab hV hlam_c hlam_m u_term p k
    let z := zClampedOf P lam hab p k
    ∃ q : ℝ → StateVec, ContinuousOn q (Icc a b) ∧ q a = p_init k ∧
      (∀ t ∈ Icc a b, q t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt q (controlledSIRDrift P k (z t)
        (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt q (controlledSIRDrift P k (z t)
        (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q t)) t) ∧
      ∀ q', ContinuousOn q' (Icc a b) → q' a = p_init k →
        (∀ t ∈ Ioo a b, q' t ∈ ODE.boxCube SIRState 0 1) →
        (∀ t ∈ Ioo a b, HasDerivAt q' (controlledSIRDrift P k (z t)
          (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q' t)) t) →
        EqOn q' q (Icc a b) := by
  let u := hjbSol hP hab hV hlam_c hlam_m u_term p k
  let z := zClampedOf P lam hab p k
  have hc_z : ContinuousOn z (Icc a b) := continuousOn_zClampedOf hab hlam_c p k
  have hc_u : ContinuousOn u (Icc a b) := (hjbSol_spec hP hab hV hlam_c hlam_m u_term p k).1
  exact ODE.existsUnique_simplex_sol_on_Icc
    (v := fun t x ↦ controlledSIRDrift P k (z t) (optAlphaS P lam k t (z t) (u t))
      (optNuBounded P k hV (u t)) x) hab zero_le_one (hp_init k)
    (fun x _ ↦ continuousOn_controlledSIRDrift_const k hc_z
      (continuousOn_optAlphaS_Icc (P := P) k hlam_c hc_z hc_u)
      (continuousOn_optNuBounded_Icc P k hV hc_u) x)
    (fun t _ ↦ lipschitzOnWith_controlledSIRDrift hP k hV
      (Set.projIcc (0 : ℝ) 1 zero_le_one _).2 (optAlphaS_mem_Icc P lam k t _ _)
      (optNuBounded_mem_Icc P k hV _))
    (fun _ _ x _ ↦ by
      rw [sum_SIRState, controlledSIRDrift_S, controlledSIRDrift_I, controlledSIRDrift_R]; ring)
    (fun t _ x hx e hxe ↦ by
      cases e
      · rw [controlledSIRDrift_S, hxe]; simp only [mul_zero, sub_zero, zero_add]
        exact mul_nonneg (hP.eta_nonneg k) (hx .R).1
      · rw [controlledSIRDrift_I, hxe]; simp only [mul_zero, sub_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hP.beta_nonneg k)
          (optAlphaS_mem_Icc P lam k t _ _).1)
          (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1) (hx .S).1
      · rw [controlledSIRDrift_R, hxe]; simp only [mul_zero, sub_zero]
        exact add_nonneg (mul_nonneg (hP.gamma_nonneg k) (hx .I).1)
          (mul_nonneg (mul_nonneg (hP.kappa_nonneg k)
            (optNuBounded_mem_Icc P k hV _).1) (hx .S).1))

private noncomputable def kfpSol {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → StateVec) (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) : ℝ → StateVec :=
  Classical.choose (kfp_existsUnique hP hab hV hlam_c hlam_m p_init hp_init u_term p k)

private lemma kfpSol_spec {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → StateVec) (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec))
    (k : PopulationGroup) :
    let q := kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k
    let u := hjbSol hP hab hV hlam_c hlam_m u_term p k
    let z := zClampedOf P lam hab p k
    ContinuousOn q (Icc a b) ∧ q a = p_init k ∧
      (∀ t ∈ Icc a b, q t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt q (controlledSIRDrift P k (z t)
        (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt q (controlledSIRDrift P k (z t)
        (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q t)) t) ∧
      ∀ q', ContinuousOn q' (Icc a b) → q' a = p_init k →
        (∀ t ∈ Ioo a b, q' t ∈ ODE.boxCube SIRState 0 1) →
        (∀ t ∈ Ioo a b, HasDerivAt q' (controlledSIRDrift P k (z t)
          (optAlphaS P lam k t (z t) (u t)) (optNuBounded P k hV (u t)) (q' t)) t) →
        EqOn q' q (Icc a b) :=
  Classical.choose_spec (kfp_existsUnique hP hab hV hlam_c hlam_m p_init hp_init u_term p k)

private noncomputable def sirSubintervalSweep {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → StateVec) (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1)
    (u_term : PopulationGroup → StateVec) (p : C(Icc a b, PopulationGroup → StateVec)) :
    C(Icc a b, PopulationGroup → StateVec) where
  toFun t k := kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k t.1
  continuous_toFun := continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp
    (kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p k).1

private lemma controlledSIRDrift_sub_norm_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {V s z₁ z₂ Bu Cu dz : ℝ} (hV : 0 ≤ V)
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) {u₁ u₂ q : StateVec}
    (hq : q .S ∈ Icc (0 : ℝ) 1) (hu₂ : ‖u₂‖ ≤ Bu) (hdz : |z₁ - z₂| ≤ dz)
    (hdu : ‖u₁ - u₂‖ ≤ Cu) (hBu0 : 0 ≤ Bu) (hCu0 : 0 ≤ Cu) (hdz0 : 0 ≤ dz) :
    ‖controlledSIRDrift P k z₁ (optAlphaS P lam k s z₁ u₁) (optNuBounded P k hV u₁) q -
      controlledSIRDrift P k z₂ (optAlphaS P lam k s z₂ u₂) (optNuBounded P k hV u₂) q‖ ≤
      2 * (maxBeta P * ((1 + maxBeta P * Bu / minCostWeight P) * dz +
        (maxBeta P / minCostWeight P) * Cu) +
        maxKappa P * (maxKappa P / minCostWeight P) * Cu) := by
  set a₁ := optAlphaS P lam k s z₁ u₁; set a₂ := optAlphaS P lam k s z₂ u₂
  set nu₁ := optNuBounded P k hV u₁; set nu₂ := optNuBounded P k hV u₂
  have ha₁ := optAlphaS_mem_Icc P lam k s z₁ u₁
  have hmc := minCostWeight_pos hP; have hmc_ne := hmc.ne'
  have hb := maxBeta_pos hP; have hk := maxKappa_nonneg hP
  have hc (e : SIRState) : |u₁ e - u₂ e| ≤ Cu :=
    ((show |u₁ e - u₂ e| = |(u₁ - u₂) e| from rfl) ▸ stateVec_abs_apply_le (u₁ - u₂) e).trans hdu
  have hda : |a₁ - a₂| ≤ (maxBeta P / minCostWeight P) * (Bu * dz + Cu) := by
    have hbr : P.beta k / (2 * P.cLam k) ≤ maxBeta P / (2 * minCostWeight P) :=
      div_le_div₀ hb.le (le_maxBeta P k) (by linarith) (by linarith [minCostWeight_le_cLam P k])
    have hzc : |z₁| ≤ 1 := by rw [abs_of_nonneg hz₁.1]; exact hz₁.2
    have := mul_le_mul hzc (hc .S) (abs_nonneg _) zero_le_one
    have := mul_le_mul hzc (hc .I) (abs_nonneg _) zero_le_one
    have hu₂_s : |u₂ .S| + |u₂ .I| ≤ 2 * Bu := by
      linarith [stateVec_abs_apply_le u₂ .S, stateVec_abs_apply_le u₂ .I]
    have := mul_le_mul hu₂_s hdz (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul hbr (by linarith : |z₁| * |u₁ .S - u₂ .S| + |z₁| * |u₁ .I - u₂ .I| +
        (|u₂ .S| + |u₂ .I|) * |z₁ - z₂| ≤ 2 * (Bu * dz + Cu))
      (by positivity) (div_nonneg hb.le (mul_nonneg zero_le_two hmc.le))
    refine (abs_optAlphaS_sub_le hP lam k s z₁ z₂ u₁ u₂).trans (hmul.trans_eq ?_)
    field_simp [hmc_ne]
  have hdnu : |nu₁ - nu₂| ≤ (maxKappa P / minCostWeight P) * Cu := by
    have hkr : P.kappa k / (2 * P.cNu k) ≤ maxKappa P / (2 * minCostWeight P) :=
      div_le_div₀ hk (le_maxKappa P k) (by linarith) (by linarith [minCostWeight_le_cNu P k])
    have hd1 := mul_le_mul hkr (add_le_add (hc .S) (hc .R)) (by positivity)
      (div_nonneg hk (mul_nonneg zero_le_two hmc.le))
    refine (abs_optNuBounded_sub_le hP k hV u₁ u₂).trans (hd1.trans_eq ?_)
    field_simp [hmc_ne]; ring
  have hdaz : |a₁ * z₁ - a₂ * z₂| ≤
      (1 + maxBeta P * Bu / minCostWeight P) * dz + (maxBeta P / minCostWeight P) * Cu := by
    rw [show a₁ * z₁ - a₂ * z₂ = a₁ * (z₁ - z₂) + (a₁ - a₂) * z₂ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha₁.1, abs_of_nonneg hz₂.1]
    have h1 := (mul_le_of_le_one_left (abs_nonneg _) ha₁.2).trans hdz
    have h2 := (mul_le_of_le_one_right (abs_nonneg _) hz₂.2).trans hda
    exact (add_le_add h1 h2).trans_eq (by ring)
  set C := maxBeta P * ((1 + maxBeta P * Bu / minCostWeight P) * dz +
    (maxBeta P / minCostWeight P) * Cu) + maxKappa P * (maxKappa P / minCostWeight P) * Cu
  have hC0 : 0 ≤ C := by positivity
  have hqS : |q .S| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
  have hcoord : maxBeta P * |a₁ * z₁ - a₂ * z₂| + maxKappa P * |nu₁ - nu₂| ≤ C := by
    have := mul_le_mul_of_nonneg_left hdaz hb.le; have := mul_le_mul_of_nonneg_left hdnu hk
    dsimp only [C]; linarith
  have hba_s : P.beta k * |a₁ * z₁ - a₂ * z₂| * |q .S| ≤ maxBeta P * |a₁ * z₁ - a₂ * z₂| :=
    calc _ ≤ maxBeta P * |a₁ * z₁ - a₂ * z₂| * 1 := by have := le_maxBeta P k; gcongr
      _ = _ := mul_one _
  have hkn_s : P.kappa k * |nu₁ - nu₂| * |q .S| ≤ maxKappa P * |nu₁ - nu₂| :=
    calc _ ≤ maxKappa P * |nu₁ - nu₂| * 1 := by have := le_maxKappa P k; gcongr
      _ = _ := mul_one _
  refine stateVec_norm_le_two_mul hC0 fun e ↦ ?_
  cases e
  · rw [PiLp.sub_apply, controlledSIRDrift_S, controlledSIRDrift_S,
      show -(P.beta k * a₁ * z₁) * q .S - P.kappa k * nu₁ * q .S + P.eta k * q .R -
        (-(P.beta k * a₂ * z₂) * q .S - P.kappa k * nu₂ * q .S + P.eta k * q .R) =
        -(P.beta k * (a₁ * z₁ - a₂ * z₂) * q .S) - P.kappa k * (nu₁ - nu₂) * q .S by ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (hP.beta_nonneg k),
      abs_of_nonneg (hP.kappa_nonneg k)]
    linarith
  · rw [PiLp.sub_apply, controlledSIRDrift_I, controlledSIRDrift_I,
      show P.beta k * a₁ * z₁ * q .S - P.gamma k * q .I -
        (P.beta k * a₂ * z₂ * q .S - P.gamma k * q .I) =
        P.beta k * (a₁ * z₁ - a₂ * z₂) * q .S by ring,
      abs_mul, abs_mul, abs_of_nonneg (hP.beta_nonneg k)]
    nlinarith [mul_nonneg hk (abs_nonneg (nu₁ - nu₂))]
  · rw [PiLp.sub_apply, controlledSIRDrift_R, controlledSIRDrift_R,
      show P.gamma k * q .I + P.kappa k * nu₁ * q .S - P.eta k * q .R -
        (P.gamma k * q .I + P.kappa k * nu₂ * q .S - P.eta k * q .R) =
        P.kappa k * (nu₁ - nu₂) * q .S by ring,
      abs_mul, abs_mul, abs_of_nonneg (hP.kappa_nonneg k)]
    nlinarith [mul_nonneg hb.le (abs_nonneg (a₁ * z₁ - a₂ * z₂))]

private lemma dist_sirSubintervalSweep_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {a b V M : ℝ} (hab : a ≤ b) (hlen1 : b - a ≤ 1) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → StateVec) (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1)
    (u_term : PopulationGroup → StateVec) (hu_term : ∀ k, ‖u_term k‖ ≤ M)
    {p₁ p₂ : C(Icc a b, PopulationGroup → StateVec)}
    (hp₁ : ∀ t : Icc a b, ∀ k, p₁ t k ∈ ODE.massSimplex SIRState 1)
    (hp₂ : ∀ t : Icc a b, ∀ k, p₂ t k ∈ ODE.massSimplex SIRState 1) :
    dist (sirSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term p₁)
      (sirSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term p₂) ≤
      ((b - a) * sirSweepCoeff P V M) * dist p₁ p₂ := by
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hC0 : 0 ≤ sirSweepCoeff P V M := sirSweepCoeff_nonneg hP hV M
  rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg hba0 hC0) dist_nonneg)]
  intro t; rw [dist_pi_le_iff (mul_nonneg (mul_nonneg hba0 hC0) dist_nonneg)]; intro k
  let L_u := sirHJBDriftLip P V
  let B_u := (max M 0 + 2 * maxCostWeight P) * Real.exp L_u
  let C_u := 24 * maxBeta P * B_u * maxWeightMass P * Real.exp L_u
  let L_p := 2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V)
  let zOf p := zClampedOf P lam hab p k
  let uOf p := hjbSol hP hab hV hlam_c hlam_m u_term p k
  let qOf p := kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k
  have hLu_pos := sirHJBDriftLip_pos hP hV
  have hb_pos := maxBeta_pos hP; have hwm_nn := maxWeightMass_nonneg hP
  have hLp_pos : 0 < L_p := by
    have := maxGamma_pos hP; have := maxEta_nonneg hP; have := mul_nonneg (maxKappa_nonneg hP) hV
    linarith
  have hBu0 : 0 ≤ B_u := mul_nonneg (add_nonneg (le_max_right M 0)
    (mul_nonneg zero_le_two (maxCostWeight_pos hP).le)) (Real.exp_pos _).le
  have hexp_Lu : Real.exp (L_u * (b - a)) ≤ Real.exp L_u :=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlen1 hLu_pos.le)
  have hz_diff {s : ℝ} (hs : s ∈ Icc a b) :
      |zOf p₁ s - zOf p₂ s| ≤ 6 * maxWeightMass P * dist p₁ p₂ := by
    dsimp only [zOf]
    rw [zClampedOf_eq_of_mem hP hab hlam_m hp₁ k hs, zClampedOf_eq_of_mem hP hab hlam_m hp₂ k hs]
    refine (abs_aggregateZ_sub_le_aux hP _ _ k s
      (fun j ↦ desiredSocialization_mem_Icc_of hP hlam_m j .I hs)).trans ?_
    have hsum : ∑ l : PopulationGroup,
        |IccExtend hab (fun r ↦ p₁ r l) s .I - IccExtend hab (fun r ↦ p₂ r l) s .I| ≤
        6 * dist p₁ p₂ := by
      rw [← show (∑ _ : PopulationGroup, dist p₁ p₂) = 6 * dist p₁ p₂ by
        rw [sum_populationGroup]; ring]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [IccExtend_of_mem hab _ hs, IccExtend_of_mem hab _ hs]
      have h1 : |p₁ ⟨s, hs⟩ j .I - p₂ ⟨s, hs⟩ j .I| ≤ dist (p₁ ⟨s, hs⟩ j) (p₂ ⟨s, hs⟩ j) := by
        rw [dist_eq_norm, ← PiLp.sub_apply]; exact stateVec_abs_apply_le _ .I
      exact h1.trans ((dist_le_pi_dist _ _ j).trans
        (ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc a b)))
    exact (mul_le_mul_of_nonneg_left hsum hwm_nn).trans_eq (by ring)
  have hu₂_bnd {s : ℝ} (hs : s ∈ Icc a b) : ‖uOf p₂ s‖ ≤ B_u := by
    refine ((hjbSol_spec hP hab hV hlam_c hlam_m u_term p₂ k).2.2.2.1 s hs).trans ?_
    have := (hu_term k).trans (le_max_left M 0)
    have := mul_le_mul_of_nonneg_left hlen1 (mul_nonneg zero_le_two (maxCostWeight_pos hP).le)
    exact mul_le_mul (by linarith) hexp_Lu (Real.exp_pos _).le
      (add_nonneg (le_max_right M 0) (mul_nonneg zero_le_two (maxCostWeight_pos hP).le))
  have hu_diff {s : ℝ} (hs : s ∈ Icc a b) : ‖uOf p₁ s - uOf p₂ s‖ ≤ C_u * dist p₁ p₂ := by
    have hs₁ := hjbSol_spec hP hab hV hlam_c hlam_m u_term p₁ k
    have hs₂ := hjbSol_spec hP hab hV hlam_c hlam_m u_term p₂ k
    have hc0 : 0 ≤ 24 * maxBeta P * B_u * maxWeightMass P * dist p₁ p₂ := by positivity
    calc ‖uOf p₁ s - uOf p₂ s‖
        ≤ (4 * maxBeta P * B_u * (6 * maxWeightMass P * dist p₁ p₂)) * (b - a) *
            Real.exp (L_u * (b - a)) :=
          norm_backwardHJBSol_sub_le hP lam k hV hBu0
            (mul_nonneg (mul_nonneg (by norm_num) hwm_nn) dist_nonneg)
            (fun r _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2)
            (fun r _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2) hs₁.1 (hs₁.2.1.trans hs₂.2.1.symm)
            hs₁.2.2.1 hs₂.1 hs₂.2.2.1 (fun r hr ↦ hu₂_bnd (Ioo_subset_Icc_self hr))
            (fun r hr ↦ hz_diff (Ioo_subset_Icc_self hr)) s hs
      _ = (24 * maxBeta P * B_u * maxWeightMass P * dist p₁ p₂) *
            ((b - a) * Real.exp (L_u * (b - a))) := by ring
      _ ≤ (24 * maxBeta P * B_u * maxWeightMass P * dist p₁ p₂) * (1 * Real.exp L_u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlen1 hexp_Lu (Real.exp_pos _).le zero_le_one) hc0
      _ = C_u * dist p₁ p₂ := by simp only [C_u]; ring
  have hq₁ := kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p₁ k
  have hq₂ := kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p₂ k
  let δ := 2 * (maxBeta P * ((1 + maxBeta P * B_u / minCostWeight P) * (6 * maxWeightMass P) +
    (maxBeta P / minCostWeight P) * C_u) + maxKappa P * (maxKappa P / minCostWeight P) * C_u) *
    dist p₁ p₂
  have hδ0 : 0 ≤ δ := by
    have := minCostWeight_pos hP; have := maxKappa_nonneg hP; positivity
  have hpert : ∀ s ∈ Ioo a b, ‖controlledSIRDrift P k (zOf p₁ s)
        (optAlphaS P lam k s (zOf p₁ s) (uOf p₁ s)) (optNuBounded P k hV (uOf p₁ s)) (qOf p₂ s) -
      controlledSIRDrift P k (zOf p₂ s) (optAlphaS P lam k s (zOf p₂ s) (uOf p₂ s))
        (optNuBounded P k hV (uOf p₂ s)) (qOf p₂ s)‖ ≤ δ := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    refine (controlledSIRDrift_sub_norm_le hP lam k hV (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
      (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
      (ODE.massSimplex_subset_boxCube SIRState 1 (hq₂.2.2.1 s hs_icc) .S)
      (hu₂_bnd hs_icc) (hz_diff hs_icc) (hu_diff hs_icc) hBu0 (by positivity)
      (by positivity)).trans_eq ?_
    dsimp only [δ]; ring
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun s x ↦ controlledSIRDrift P k (zOf p₁ s) (optAlphaS P lam k s (zOf p₁ s) (uOf p₁ s))
      (optNuBounded P k hV (uOf p₁ s)) x)
    (v₂ := fun s x ↦ controlledSIRDrift P k (zOf p₂ s) (optAlphaS P lam k s (zOf p₂ s) (uOf p₂ s))
      (optNuBounded P k hV (uOf p₂ s)) x)
    (s := fun _ ↦ ODE.boxCube SIRState 0 1) (L := L_p) (δ := δ)
    hq₁.1 hq₁.2.2.2.2.1
    (fun s hs ↦ ODE.massSimplex_subset_boxCube SIRState 1 (hq₁.2.2.1 s (Ioo_subset_Icc_self hs)))
    hq₂.1 hq₂.2.2.2.2.1
    (fun s hs ↦ ODE.massSimplex_subset_boxCube SIRState 1 (hq₂.2.2.1 s (Ioo_subset_Icc_self hs)))
    (fun s _ u hu w hw ↦ by
      have hd := (lipschitzOnWith_controlledSIRDrift hP k hV
        (Set.projIcc (0 : ℝ) 1 zero_le_one (aggregateInfectedSocialization P
          (fun l r ↦ desiredSocialization P lam l .I r)
          (fun l r ↦ IccExtend hab (fun x ↦ p₁ x l) r) k s)).2
        (optAlphaS_mem_Icc P lam k s (zOf p₁ s) (uOf p₁ s))
        (optNuBounded_mem_Icc P k hV (uOf p₁ s))).dist_le_mul u hu w hw
      rw [Real.coe_toNNReal _ hLp_pos.le, dist_eq_norm, dist_eq_norm] at hd; exact hd)
    hpert t.1 t.2
  rw [hq₁.2.1, hq₂.2.1, sub_self, norm_zero] at hgr
  have hgb := TauCeti.gronwallBound_zero_le_mul_exp hLp_pos.le hδ0 (x := t.1 - a)
  have hle1 : t.1 - a ≤ b - a := sub_le_sub_right t.2.2 a
  have hexp : Real.exp (L_p * (t.1 - a)) ≤ Real.exp L_p :=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hle1.trans hlen1) hLp_pos.le)
  have htot : δ * (t.1 - a) * Real.exp (L_p * (t.1 - a)) ≤
      ((b - a) * sirSweepCoeff P V M) * dist p₁ p₂ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hδ0) hexp (Real.exp_pos _).le
      (mul_nonneg hδ0 hba0)).trans_eq ?_
    rw [sirSweepCoeff_def]; dsimp only [δ, C_u, B_u, L_u, L_p]; ring
  simpa only [sirSubintervalSweep, ContinuousMap.coe_mk, dist_eq_norm] using
    hgr.trans (hgb.trans htot)

/-- Subinterval local solver: on any interval `Icc a b` with
`0 ≤ b - a < sirSubintervalShortTimeBound P V M`, initial distribution `p_init`, and terminal
value `u_term` with `‖u_term k‖ ≤ M`, there exists a unique coupled bounded SIR FBODE solution
`(p, u, z)` on `Icc a b`. -/
theorem existsUnique_subinterval_boundedSIRFBODESolution {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {a b V M : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlen : b - a < sirSubintervalShortTimeBound P V M)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    {p_init u_term : PopulationGroup → StateVec}
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRState 1) (hu_term : ∀ k, ‖u_term k‖ ≤ M) :
    ∃ p u : PopulationGroup → ℝ → StateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsSubintervalBoundedSIRFBODESolution P lam a b V hV p_init u_term p u z ∧
      ∀ p' u' z', IsSubintervalBoundedSIRFBODESolution P lam a b V hV p_init u_term p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc a b) ∧ EqOn (u' k) (u k) (Icc a b) ∧
          EqOn (z' k) (z k) (Icc a b) := by
  let K : Set C(Icc a b, PopulationGroup → StateVec) :=
    {p | ∀ t : Icc a b, ∀ k : PopulationGroup, p t k ∈ ODE.massSimplex SIRState 1}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ t : Icc a b, ⋂ k : PopulationGroup,
        (fun p : C(Icc a b, PopulationGroup → StateVec) ↦ p t k) ⁻¹' ODE.massSimplex SIRState 1 by
      ext p; simp [K]]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
      (ODE.isClosed_massSimplex SIRState 1).preimage
        (LipschitzWith.of_dist_le_mul (K := 1) fun p₁ p₂ ↦ by
          simpa only [NNReal.coe_one, one_mul] using
            (dist_le_pi_dist (p₁ t) (p₂ t) k).trans (ContinuousMap.dist_apply_le_dist t)).continuous
  let Φ := sirSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term
  rw [sirSubintervalShortTimeBound_def] at hlen
  have hlen1 : b - a ≤ 1 := (hlen.trans_le (min_le_left _ _)).le
  have hL0 : 0 ≤ (b - a) * sirSweepCoeff P V M :=
    mul_nonneg (sub_nonneg.mpr hab) (sirSweepCoeff_nonneg hP hV M)
  have hL1 : (b - a) * sirSweepCoeff P V M < 1 := by
    have hden : 0 < sirSweepCoeff P V M + 1 := by linarith [sirSweepCoeff_nonneg hP hV M]
    linarith [(lt_div_iff₀ hden).mp (hlen.trans_le (min_le_right _ _))]
  obtain ⟨p_star, ⟨hp_starK, hp_fix⟩, huniq_fp⟩ := Dynamics.existsUnique_fixedPoint_fbsm hK_closed
    ⟨ContinuousMap.const (Icc a b) p_init, fun _ k ↦ hp_init k⟩
    (fun p _ t k ↦ (kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p k).2.2.1 t.1 t.2)
    (fun _ hp₁ _ hp₂ ↦ dist_sirSubintervalSweep_le hP hab hlen1 hV hlam_c hlam_m p_init hp_init
      u_term hu_term hp₁ hp₂) hL0 hL1
  let p : PopulationGroup → ℝ → StateVec := fun k t ↦ IccExtend hab (fun r ↦ p_star r k) t
  let u := hjbSol hP hab hV hlam_c hlam_m u_term p_star
  let z : PopulationGroup → ℝ → ℝ := fun k t ↦
    aggregateInfectedSocialization P (fun l s ↦ desiredSocialization P lam l .I s) p k t
  have hz_eq (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      z k t = zClampedOf P lam hab p_star k t :=
    (zClampedOf_eq_of_mem hP hab hlam_m hp_starK k ht).symm
  have hp_eq_kfp (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      p k t = kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k t := by
    change IccExtend hab (fun r ↦ p_star r k) t = Φ p_star ⟨t, ht⟩ k
    dsimp only [Φ]
    rw [IccExtend_of_mem hab _ ht, hp_fix]
  have hsol : IsSubintervalBoundedSIRFBODESolution P lam a b V hV p_init u_term p u z := by
    rw [isSubintervalBoundedSIRFBODESolution_def]
    refine ⟨fun k ↦ (((continuous_apply k).comp p_star.continuous).Icc_extend').continuousOn,
      fun k ↦ (hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).1,
      fun k ↦ by rw [hp_eq_kfp k (left_mem_Icc.mpr hab)]
                 exact (kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k).2.1,
      fun k ↦ (hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).2.1,
      fun k t ht ↦ by dsimp only [p]; rw [IccExtend_of_mem hab _ ht]; exact hp_starK ⟨t, ht⟩ k,
      fun k t ht ↦ ?_, fun k t ht ↦ ?_, fun _ _ _ ↦ rfl⟩
    · have hkfp :=
        (kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k).2.2.2.2.1 t ht
      have hev : kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k =ᶠ[𝓝 t] p k :=
        Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ (hp_eq_kfp k hs).symm
      rw [← hp_eq_kfp k (Ioo_subset_Icc_self ht),
        ← hz_eq k (Ioo_subset_Icc_self ht), ← optAlpha_S] at hkfp
      exact hkfp.congr_of_eventuallyEq hev.symm
    · have hhjb := (hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).2.2.1 t ht
      rwa [← hz_eq k (Ioo_subset_Icc_self ht)] at hhjb
  refine ⟨p, u, z, hsol, fun p' u' z' hsol' ↦ ?_⟩
  rw [isSubintervalBoundedSIRFBODESolution_def] at hsol'
  rcases hsol' with ⟨hp'_c, hu'_c, hp'_a, hu'_b, hp'_m, hp'_d, hu'_d, hz'_eq⟩
  let p'_map : C(Icc a b, PopulationGroup → StateVec) :=
    ⟨fun t k ↦ p' k t.1, continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp (hp'_c k)⟩
  have hp'_K : p'_map ∈ K := fun t k ↦ hp'_m k t.1 t.2
  have hz'_cl (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      z' k t = zClampedOf P lam hab p'_map k t := by
    rw [hz'_eq k t ht, zClampedOf_eq_of_mem hP hab hlam_m hp'_K k ht,
      aggregateInfectedSocialization_def, aggregateInfectedSocialization_def]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [IccExtend_of_mem hab _ ht]; rfl
  have hu'_eq (k : PopulationGroup) :
      EqOn (u' k) (hjbSol hP hab hV hlam_c hlam_m u_term p'_map k) (Icc a b) :=
    (hjbSol_spec hP hab hV hlam_c hlam_m u_term p'_map k).2.2.2.2 (u' k) (hu'_c k) (hu'_b k)
      fun t ht ↦ by rw [← hz'_cl k (Ioo_subset_Icc_self ht)]; exact hu'_d k t ht
  have hp'_eq (k : PopulationGroup) :
      EqOn (p' k) (kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p'_map k) (Icc a b) :=
    (kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p'_map k).2.2.2.2.2 (p' k) (hp'_c k)
      (hp'_a k) (fun t ht ↦ ODE.massSimplex_subset_boxCube SIRState 1
        (hp'_m k t (Ioo_subset_Icc_self ht))) fun t ht ↦ by
      have ht0 := Ioo_subset_Icc_self ht
      rw [← hz'_cl k ht0, ← hu'_eq k ht0, ← optAlpha_S]; exact hp'_d k t ht
  have hp'_star : p'_map = p_star :=
    huniq_fp p'_map ⟨hp'_K, ContinuousMap.ext fun t ↦ funext fun k ↦ (hp'_eq k t.2).symm⟩
  have hp_fin (k : PopulationGroup) : EqOn (p' k) (p k) (Icc a b) := fun t ht ↦ by
    change p'_map ⟨t, ht⟩ k = IccExtend hab (fun r ↦ p_star r k) t
    rw [hp'_star, IccExtend_of_mem hab _ ht]
  refine fun k ↦ ⟨hp_fin k, fun t ht ↦ by dsimp only [u]; rw [hu'_eq k ht, hp'_star],
    fun t ht ↦ ?_⟩
  rw [hz'_eq k t ht]; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only; rw [hp_fin l ht]

private lemma locIntGen_z {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup)
    {T : ℝ} (hT0 : 0 ≤ T) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc 0 T))
    (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hctrl : IsAdmissibleSIRControl T a nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (a .S) nu) := by
  let zP := IccExtend hT0 (fun r : Icc 0 T ↦ z r.1)
  have hzP_c : Continuous zP := (continuousOn_iff_continuous_domRestrict.mp hzc).Icc_extend'
  have hgen_eq : controlledSIRGeneratorPath P k T z (a .S) nu =
      controlledSIRGeneratorPath P k T zP (a .S) nu := by
    ext s e₁ e₂; by_cases hs : s ∈ Icc 0 T
    · simp only [controlledSIRGeneratorPath_of_mem _ _ _ _ _ _ hs, zP, IccExtend_of_mem hT0 _ hs]
    · simp only [controlledSIRGeneratorPath_of_notMem _ _ _ _ _ _ hs]
  exact hgen_eq ▸ isLocallyIntegrableGenerator_controlledSIRGeneratorPath hP k
    hzP_c.measurable hzP_c.continuousOn.integrableOn_Icc
    (fun s hs ↦ by simpa only [zP, IccExtend_of_mem hT0 _ hs] using hznn s hs) hctrl

/-- Short-time well-posedness: under `0 ≤ T < sirShortTimeBound P V`, there exists a unique
bounded solution `(p, u, z)` to the coupled SIR FBODE system on `[0, T]`, with
`u k t e ∈ [0, sirValueBound P T V]`. -/
theorem existsUnique_boundedSIRFBODESolution {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T V : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T) (hT : T < sirShortTimeBound P V)
    (hlam : IsContinuousPolicy lam T) :
    ∃ p u : PopulationGroup → ℝ → StateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRFBODESolution P lam T V hV p u z ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, u k t e ∈ Icc (0 : ℝ) (sirValueBound P T V)) ∧
      ∀ p' u' z', IsBoundedSIRFBODESolution P lam T V hV p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧ EqOn (u' k) (u k) (Icc 0 T) ∧
          EqOn (z' k) (z k) (Icc 0 T) := by
  rw [sirShortTimeBound_def] at hT
  obtain ⟨p, u, z, hsol, huniq⟩ := existsUnique_subinterval_boundedSIRFBODESolution hP hT0 hV
    (by simpa only [sub_zero] using hT) (fun k e ↦ hlam.continuousOn k e)
    (fun k e _ ht ↦ hlam.mem_Icc k e ht) hP.p0_mem fun _ ↦ norm_zero.le
  have hsol' := (isSubintervalBoundedSIRFBODESolution_zero_iff P lam T V hV p u z).mp hsol
  refine ⟨p, u, z, hsol', fun k t ht e ↦ ?_, fun p' u' z' hsol'' ↦ huniq p' u' z'
    ((isSubintervalBoundedSIRFBODESolution_zero_iff P lam T V hV p' u' z').mpr hsol'')⟩
  have hzc := (continuousOn_aggregateZ_Icc P k
    (fun l ↦ continuousOn_desiredSocialization (P := P) hlam l .I) hsol'.1).congr
    (hsol'.2.2.2.2.2.2.2 k)
  have hznn : ∀ s ∈ Icc 0 T, 0 ≤ z k s := fun s hs ↦
    (hsol'.2.2.2.2.2.2.2 k s hs).symm ▸ aggregateInfectedSocialization_nonneg hP
      (fun l ↦ (desiredSocialization_mem_Icc hP hlam l .I hs).1)
      fun l ↦ (hsol'.2.2.2.2.1 l s hs).1 .I
  have hlow : 0 ≤ u k t e := by
    have hctrl := isBoundedSIRControl_optControlsBounded hP k hT0 hV hlam hzc (hsol'.2.1 k)
    have hgen := locIntGen_z hP k hT0 hzc hznn hctrl.toAdmissible
    exact (hjb_verification_bounded_eq hP k hT0 hlam hzc hznn (hsol'.2.1 k)
      (hsol'.2.2.2.1 k) hV (hsol'.2.2.2.2.2.2.1 k) ht e) ▸
      expectedCostFrom_nonneg hP lam hgen ht.1 ht.2 e
  have hup : u k t e ≤ sirValueBound P T V := by
    let a0 : SIRState → ℝ → ℝ := fun _ _ ↦ 0; let nu0 : ℝ → ℝ := fun _ ↦ 0
    have hbdd0 : IsBoundedSIRControl T V a0 nu0 :=
      ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, measurable_const,
        fun _ _ ↦ ⟨le_rfl, hV⟩⟩
    have hle := hjb_verification_bounded_le hP k hT0 hlam hzc hznn (hsol'.2.1 k)
      (hsol'.2.2.2.1 k) hV (hsol'.2.2.2.2.2.2.1 k) hbdd0 ht e
    have hgen0 := locIntGen_z hP k hT0 hzc hznn hbdd0.toAdmissible
    have hint0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrableOn_expectedCostFrom_integrand P k (hlam.continuousOn k) hgen0
        hbdd0.toAdmissible ht.1 ht.2 e)
    have hmono : expectedCostFrom P lam k T (z k) a0 nu0 t e ≤
        ∫ _ in t..T, (1 + maxCostWeight P) := by
      rw [expectedCostFrom_def]
      refine intervalIntegral.integral_mono_on ht.2 hint0 intervalIntegrable_const fun s hs ↦ ?_
      have hq := agentStateFlowFrom_mem_massSimplex hgen0 ht.1 hs.1 e
      have hrc (e' : SIRState) : runningCost P lam k s e' (a0 e' s) (nu0 s) ≤
          1 + maxCostWeight P := by
        have hd := desiredSocialization_mem_Icc hP hlam k e' ⟨ht.1.trans hs.1, hs.2⟩
        have hsq : (desiredSocialization P lam k e' s) ^ 2 ≤ 1 := by
          rw [← one_pow 2]; exact pow_le_pow_left₀ hd.1 hd.2 2
        cases e'
        · simp only [runningCost_S, a0, nu0, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, add_zero]
          linarith [mul_le_of_le_one_right (hP.cLam_pos k).le hsq, cLam_le_maxCostWeight P k]
        · simp only [runningCost_I, a0, sub_zero]; linarith [cI_le_maxCostWeight P k]
        · simp only [runningCost_R, a0, sub_zero]; linarith [maxCostWeight_pos hP]
      calc ∑ e' : SIRState, agentStateFlowFrom P k T (z k) (a0 .S) nu0 t e s e' *
            runningCost P lam k s e' (a0 e' s) (nu0 s)
          ≤ ∑ e' : SIRState,
              agentStateFlowFrom P k T (z k) (a0 .S) nu0 t e s e' * (1 + maxCostWeight P) :=
            Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_left (hrc e') (hq.1 e')
        _ = 1 + maxCostWeight P := by rw [← Finset.sum_mul, hq.2, one_mul]
    have hconst : (∫ _ in t..T, (1 + maxCostWeight P)) = (T - t) * (1 + maxCostWeight P) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hT_le : (T - t) * (1 + maxCostWeight P) ≤ T * (1 + maxCostWeight P) :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by linarith [maxCostWeight_pos hP])
    have hV_le : T * (1 + maxCostWeight P) ≤ sirValueBound P T V := by
      rw [sirValueBound_def]; refine mul_le_mul_of_nonneg_left ?_ hT0
      have hmx : max (maxCostWeight P) 1 * 2 ≤
          max (maxCostWeight P) 1 * (1 + max (1 : ℝ) (V ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left (1 : ℝ) (V ^ 2)])
          (zero_le_one.trans (le_max_right (maxCostWeight P) 1))
      linarith [le_max_left (maxCostWeight P) 1, le_max_right (maxCostWeight P) 1]
    exact hle.trans (hmono.trans (hconst ▸ hT_le.trans hV_le))
  exact ⟨hlow, hup⟩

/-- **Short-time Nash equilibrium corollary**: under `0 ≤ T < sirShortTimeBound P V`, there
exists a bounded multi-population mean-field Nash equilibrium `(z, hatAlpha, hatNu)`. -/
theorem exists_boundedMFGNashEquilibrium_shortTime {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T V : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T) (hT : T < sirShortTimeBound P V)
    (hlam : IsContinuousPolicy lam T) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu := by
  obtain ⟨p, u, z, hsol, -, -⟩ := existsUnique_boundedSIRFBODESolution hP hV hT0 hT hlam
  exact ⟨z, _, _, (sirFBODE_bounded_verification hP hT0 hV hlam hsol).1⟩

/-- Short-time SIR FBODE existence and uniqueness theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem existsUnique_boundedSIRFBODESolution_of_boundedPolicy {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T V barLam : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T)
    (hT : T < sirShortTimeBound P V) (hlam : IsBoundedContinuousPolicy lam T barLam)
    (hbar : barLam ≤ 1) :
    ∃ p u : PopulationGroup → ℝ → StateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRFBODESolution P lam T V hV p u z ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, u k t e ∈ Icc (0 : ℝ) (sirValueBound P T V)) ∧
      ∀ p' u' z', IsBoundedSIRFBODESolution P lam T V hV p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧ EqOn (u' k) (u k) (Icc 0 T) ∧
          EqOn (z' k) (z k) (Icc 0 T) :=
  existsUnique_boundedSIRFBODESolution hP hV hT0 hT (hlam.toContinuous hbar)

/-- Short-time SIR Nash equilibrium corollary under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem exists_boundedMFGNashEquilibrium_shortTime_of_boundedPolicy {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T V barLam : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T)
    (hT : T < sirShortTimeBound P V) (hlam : IsBoundedContinuousPolicy lam T barLam)
    (hbar : barLam ≤ 1) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu :=
  exists_boundedMFGNashEquilibrium_shortTime hP hV hT0 hT (hlam.toContinuous hbar)

/-- Intended-domain calibrated non-vacuity witness: on `calibratedSIRParams` (`p0 k .I = 0.01 > 0`),
`V = 1`, and `T = sirShortTimeBound calibratedSIRParams 1 / 2 > 0`, all three calibrated social
distancing policies (`permissivePolicy`, `adaptivePolicy`, `strictPolicy`) admit unique bounded
SIR FBODE solutions and bounded multi-population mean-field Nash equilibria. -/
theorem calibratedSIRParams_shortTime_equilibrium :
    let T := sirShortTimeBound calibratedSIRParams 1 / 2
    0 < T ∧ (∀ k, 0 < calibratedSIRParams.p0 k .I) ∧
      (∃ p u z, IsBoundedSIRFBODESolution calibratedSIRParams permissivePolicy T 1 zero_le_one
        p u z ∧
        (∀ k, ∀ t ∈ Icc 0 T, ∀ e,
          u k t e ∈ Icc (0 : ℝ) (sirValueBound calibratedSIRParams T 1)) ∧
        (∀ p' u' z', IsBoundedSIRFBODESolution calibratedSIRParams permissivePolicy T 1 zero_le_one
          p' u' z' → ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧ EqOn (u' k) (u k) (Icc 0 T) ∧
          EqOn (z' k) (z k) (Icc 0 T))) ∧
      (∃ z hatAlpha hatNu,
        IsBoundedMFGNashEquilibrium calibratedSIRParams permissivePolicy T 1 z hatAlpha hatNu) ∧
      (∃ z hatAlpha hatNu,
        IsBoundedMFGNashEquilibrium calibratedSIRParams adaptivePolicy T 1 z hatAlpha hatNu) ∧
      (∃ z hatAlpha hatNu,
        IsBoundedMFGNashEquilibrium calibratedSIRParams strictPolicy T 1 z hatAlpha hatNu) := by
  intro T
  have hP := isAdmissibleParams_calibratedSIRParams
  have hb := sirShortTimeBound_pos hP zero_le_one
  have hT0 : 0 ≤ T := (div_pos hb zero_lt_two).le
  have hTlt : T < sirShortTimeBound calibratedSIRParams 1 := half_lt_self hb
  exact ⟨div_pos hb zero_lt_two, fun k ↦ by simp; norm_num,
    existsUnique_boundedSIRFBODESolution hP zero_le_one hT0 hTlt
      (isContinuousPolicy_permissivePolicy T),
    exists_boundedMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_permissivePolicy T),
    exists_boundedMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_adaptivePolicy T),
    exists_boundedMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_strictPolicy T)⟩

end Papers.arxiv_2512_23188
