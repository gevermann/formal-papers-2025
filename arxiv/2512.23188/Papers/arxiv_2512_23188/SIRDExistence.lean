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

public import Papers.arxiv_2512_23188.SIRDStability

import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Short-Time Existence and Uniqueness for the Coupled SIRD FBODE

Contraction of the coupled forward-backward sweep operator `sirdSubintervalSweep`, local
subinterval existence and uniqueness (`existsUnique_subinterval_boundedSIRDFBODESolution`), main
short-time existence and uniqueness theorem (`existsUnique_boundedSIRDFBODESolution`), bounded
SIRD Nash equilibrium corollary, and calibrated positive-mortality witnesses from Liu, Yang,
Larsen, Martinez, and Dayanıklı (`arXiv:2512.23188`, SI Section 6, lines 955--958; parallel to
`ExistenceUniqueness.lean`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `existsUnique_subinterval_boundedSIRDFBODESolution`: local Banach fixed-point solver on short
  subintervals `[a, b]` for the coupled bounded SIRD FBODE system.
* `existsUnique_boundedSIRDFBODESolution`, `exists_boundedSIRDMFGNashEquilibrium_shortTime`,
  `existsUnique_boundedSIRDFBODESolution_of_boundedPolicy`,
  `exists_boundedSIRDMFGNashEquilibrium_shortTime_of_boundedPolicy`,
  `calibratedSIRDParams_shortTime_equilibrium`: main short-time SIRD existence/uniqueness theorem
  (`u k t e ∈ [0, sirdValueBound P T V]`), Nash equilibrium corollary, bounded-policy variants,
  and calibrated positive-mortality non-vacuity witness.

## Source correspondence

* SI Section 6 (line 955), SI Section 2 (`\label{the:mfg_nash_existence_uniqueness_SIR}`,
  lines 594--669), & `\label{assu:fbode}` (with `\bar{\lambda} ≤ 1`) of `arXiv:2512.23188`:
  `existsUnique_boundedSIRDFBODESolution`, `exists_boundedSIRDMFGNashEquilibrium_shortTime`,
  `existsUnique_boundedSIRDFBODESolution_of_boundedPolicy`,
  `exists_boundedSIRDMFGNashEquilibrium_shortTime_of_boundedPolicy`.
* SI Section 6 & SI Section 2 (`Remark` Numerical benefit, lines 599--601) of `arXiv:2512.23188`:
  `existsUnique_subinterval_boundedSIRDFBODESolution`.

## Formalization Notes

None in this module (see `SIRStability.lean` and `SIRDStability.lean` for Step 1 Grönwall sign
corrections).
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

/-! ### 1. Forward SIRD KFP subinterval solver, sweep contraction, and local fixed point -/

private noncomputable def sird_zClampedOf (P : SIRDParams) (lam : Policy) {a b : ℝ} (hab : a ≤ b)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) (t : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (sirdAggregateZ P
    (fun l s ↦ desiredSocialization P.base lam l .I s)
    (fun l s ↦ IccExtend hab (fun r ↦ p r l) s) k t) : ℝ)

private lemma sird_zClampedOf_eq_of_mem {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b : ℝ} (hab : a ≤ b)
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    {p : C(Icc a b, PopulationGroup → SIRDStateVec)}
    (hpK : ∀ t : Icc a b, ∀ k, p t k ∈ ODE.massSimplex SIRDState 1) (k : PopulationGroup)
    {t : ℝ} (ht : t ∈ Icc a b) :
    sird_zClampedOf P lam hab p k t = sirdAggregateZ P
      (fun l s ↦ desiredSocialization P.base lam l .I s)
      (fun l s ↦ IccExtend hab (fun r ↦ p r l) s) k t := by
  dsimp only [sird_zClampedOf]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨
    sirdAggregateZ_nonneg hP
      (fun l ↦ (desiredSocialization_mem_Icc_of hP.base_admissible hlam_m l .I ht).1)
      fun l ↦ by rw [IccExtend_of_mem hab _ ht]; exact (hpK ⟨t, ht⟩ l).1 .I,
    sirdAggregateZ_le_one hP
      (fun l ↦ desiredSocialization_mem_Icc_of hP.base_admissible hlam_m l .I ht)
      fun l ↦ by rw [IccExtend_of_mem hab _ ht]; exact hpK ⟨t, ht⟩ l⟩)

private lemma continuousOn_sird_zClampedOf {P : SIRDParams} {lam : Policy} {a b : ℝ}
    (hab : a ≤ b) (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    ContinuousOn (sird_zClampedOf P lam hab p k) (Icc a b) :=
  (continuous_subtype_val.comp continuous_projIcc).comp_continuousOn
    (continuousOn_sirdAggregateZ_Icc P k
      (fun l ↦ continuousOn_desiredSocialization_Icc hlam_c l .I)
      fun l ↦ (((continuous_apply l).comp p.continuous).Icc_extend').continuousOn)

private lemma sird_hjb_existsUnique {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    ∃ u : ℝ → SIRDStateVec, ContinuousOn u (Icc a b) ∧ u b = u_term k ∧
      (∀ t ∈ Ioo a b, HasDerivAt u
        (sirdHJBDriftBounded P lam k hV t (sird_zClampedOf P lam hab p k t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤ (‖u_term k‖ + 2 * maxCostWeight P.base * (b - a)) *
        Real.exp (sirdHJBDriftLip P V * (b - a))) ∧
      ∀ u', ContinuousOn u' (Icc a b) → u' b = u_term k → (∀ t ∈ Ioo a b, HasDerivAt u'
        (sirdHJBDriftBounded P lam k hV t (sird_zClampedOf P lam hab p k t) (u' t)) t) →
        EqOn u' u (Icc a b) :=
  existsUnique_sirdBackwardHJBSol_on_Icc hP k hab hV hlam_c hlam_m
    (continuousOn_sird_zClampedOf hab hlam_c p k)
    (fun _ _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2) (u_term k)

private noncomputable def sird_hjbSol {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    ℝ → SIRDStateVec :=
  Classical.choose (sird_hjb_existsUnique hP hab hV hlam_c hlam_m u_term p k)

private lemma sird_hjbSol_spec {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    let u := sird_hjbSol hP hab hV hlam_c hlam_m u_term p k
    ContinuousOn u (Icc a b) ∧ u b = u_term k ∧
      (∀ t ∈ Ioo a b, HasDerivAt u
        (sirdHJBDriftBounded P lam k hV t (sird_zClampedOf P lam hab p k t) (u t)) t) ∧
      (∀ t ∈ Icc a b, ‖u t‖ ≤ (‖u_term k‖ + 2 * maxCostWeight P.base * (b - a)) *
        Real.exp (sirdHJBDriftLip P V * (b - a))) ∧
      ∀ u', ContinuousOn u' (Icc a b) → u' b = u_term k → (∀ t ∈ Ioo a b, HasDerivAt u'
        (sirdHJBDriftBounded P lam k hV t (sird_zClampedOf P lam hab p k t) (u' t)) t) →
        EqOn u' u (Icc a b) :=
  Classical.choose_spec (sird_hjb_existsUnique hP hab hV hlam_c hlam_m u_term p k)

private lemma sird_kfp_existsUnique {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → SIRDStateVec)
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    let u := sird_hjbSol hP hab hV hlam_c hlam_m u_term p k
    let z := sird_zClampedOf P lam hab p k
    ∃ q : ℝ → SIRDStateVec, ContinuousOn q (Icc a b) ∧ q a = p_init k ∧
      (∀ t ∈ Icc a b, q t ∈ ODE.massSimplex SIRDState 1) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt q (controlledSIRDDrift P k (z t)
        (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q t))
        (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt q (controlledSIRDDrift P k (z t)
        (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q t)) t) ∧
      ∀ q', ContinuousOn q' (Icc a b) → q' a = p_init k →
        (∀ t ∈ Ioo a b, q' t ∈ ODE.boxCube SIRDState 0 1) →
        (∀ t ∈ Ioo a b, HasDerivAt q' (controlledSIRDDrift P k (z t)
          (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q' t)) t) →
        EqOn q' q (Icc a b) := by
  let u := sird_hjbSol hP hab hV hlam_c hlam_m u_term p k
  let z := sird_zClampedOf P lam hab p k
  have hc_z : ContinuousOn z (Icc a b) := continuousOn_sird_zClampedOf hab hlam_c p k
  have hc_u : ContinuousOn u (Icc a b) :=
    (sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p k).1
  exact ODE.existsUnique_simplex_sol_on_Icc
    (v := fun t x ↦ controlledSIRDDrift P k (z t) (sirdOptAlphaS P lam k t (z t) (u t))
      (sirdOptNuBounded P k hV (u t)) x) hab zero_le_one (hp_init k)
    (fun x _ ↦ continuousOn_controlledSIRDDrift_const k hc_z
      (continuousOn_sirdOptAlphaS_Icc (P := P) k hlam_c hc_z hc_u)
      (continuousOn_sirdOptNuBounded_Icc P k hV hc_u) x)
    (fun t _ ↦ lipschitzOnWith_controlledSIRDDrift hP k hV
      (Set.projIcc (0 : ℝ) 1 zero_le_one _).2 (sirdOptAlphaS_mem_Icc P lam k t _ _)
      (sirdOptNuBounded_mem_Icc P k hV _))
    (fun _ _ x _ ↦ by
      rw [sum_SIRDState]; simp only [controlledSIRDDrift_apply]; ring)
    (fun t _ x hx e hxe ↦ by
      cases e
      · rw [controlledSIRDDrift_apply]; dsimp only; rw [hxe]
        simp only [mul_zero, sub_zero, zero_add]
        exact mul_nonneg (hP.base_admissible.eta_nonneg k) (hx .R).1
      · rw [controlledSIRDDrift_apply]; dsimp only; rw [hxe]; simp only [mul_zero, sub_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hP.base_admissible.beta_nonneg k)
          (sirdOptAlphaS_mem_Icc P lam k t _ _).1)
          (Set.projIcc (0 : ℝ) 1 zero_le_one _).2.1) (hx .S).1
      · rw [controlledSIRDDrift_apply]; dsimp only; rw [hxe]; simp only [mul_zero, sub_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (hP.one_sub_rho_nonneg k)
          (hP.base_admissible.gamma_nonneg k)) (hx .I).1)
          (mul_nonneg (mul_nonneg (hP.base_admissible.kappa_nonneg k)
            (sirdOptNuBounded_mem_Icc P k hV _).1) (hx .S).1)
      · rw [controlledSIRDDrift_apply]; dsimp only
        exact mul_nonneg (mul_nonneg (hP.rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
          (hx .I).1)

private noncomputable def sird_kfpSol {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → SIRDStateVec)
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    ℝ → SIRDStateVec :=
  Classical.choose (sird_kfp_existsUnique hP hab hV hlam_c hlam_m p_init hp_init u_term p k)

private lemma sird_kfpSol_spec {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → SIRDStateVec)
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) (k : PopulationGroup) :
    let q := sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k
    let u := sird_hjbSol hP hab hV hlam_c hlam_m u_term p k
    let z := sird_zClampedOf P lam hab p k
    ContinuousOn q (Icc a b) ∧ q a = p_init k ∧
      (∀ t ∈ Icc a b, q t ∈ ODE.massSimplex SIRDState 1) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt q (controlledSIRDDrift P k (z t)
        (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q t))
        (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt q (controlledSIRDDrift P k (z t)
        (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q t)) t) ∧
      ∀ q', ContinuousOn q' (Icc a b) → q' a = p_init k →
        (∀ t ∈ Ioo a b, q' t ∈ ODE.boxCube SIRDState 0 1) →
        (∀ t ∈ Ioo a b, HasDerivAt q' (controlledSIRDDrift P k (z t)
          (sirdOptAlphaS P lam k t (z t) (u t)) (sirdOptNuBounded P k hV (u t)) (q' t)) t) →
        EqOn q' q (Icc a b) :=
  Classical.choose_spec
    (sird_kfp_existsUnique hP hab hV hlam_c hlam_m p_init hp_init u_term p k)

private noncomputable def sirdSubintervalSweep {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → SIRDStateVec)
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1)
    (u_term : PopulationGroup → SIRDStateVec)
    (p : C(Icc a b, PopulationGroup → SIRDStateVec)) :
    C(Icc a b, PopulationGroup → SIRDStateVec) where
  toFun t k := sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k t.1
  continuous_toFun := continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp
    (sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p k).1

private lemma controlledSIRDDrift_sub_norm_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) (k : PopulationGroup) {V s z₁ z₂ Bu Cu dz : ℝ} (hV : 0 ≤ V)
    (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) {u₁ u₂ q : SIRDStateVec}
    (hq : q .S ∈ Icc (0 : ℝ) 1) (hu₂ : ‖u₂‖ ≤ Bu) (hdz : |z₁ - z₂| ≤ dz)
    (hdu : ‖u₁ - u₂‖ ≤ Cu) (hBu0 : 0 ≤ Bu) (hCu0 : 0 ≤ Cu) (hdz0 : 0 ≤ dz) :
    ‖controlledSIRDDrift P k z₁ (sirdOptAlphaS P lam k s z₁ u₁)
        (sirdOptNuBounded P k hV u₁) q -
      controlledSIRDDrift P k z₂ (sirdOptAlphaS P lam k s z₂ u₂)
        (sirdOptNuBounded P k hV u₂) q‖ ≤
      2 * (maxBeta P.base * ((1 + maxBeta P.base * Bu / minCostWeight P.base) * dz +
        (maxBeta P.base / minCostWeight P.base) * Cu) +
        maxKappa P.base * (maxKappa P.base / minCostWeight P.base) * Cu) := by
  set a₁ := sirdOptAlphaS P lam k s z₁ u₁; set a₂ := sirdOptAlphaS P lam k s z₂ u₂
  set nu₁ := sirdOptNuBounded P k hV u₁; set nu₂ := sirdOptNuBounded P k hV u₂
  have ha₁ := sirdOptAlphaS_mem_Icc P lam k s z₁ u₁
  have hmc := minCostWeight_pos hP.base_admissible; have hmc_ne := hmc.ne'
  have hb := maxBeta_pos hP.base_admissible; have hk := maxKappa_nonneg hP.base_admissible
  have hc (e : SIRDState) : |u₁ e - u₂ e| ≤ Cu :=
    ((show |u₁ e - u₂ e| = |(u₁ - u₂) e| from rfl) ▸
      sirdStateVec_abs_apply_le (u₁ - u₂) e).trans hdu
  have hda : |a₁ - a₂| ≤ (maxBeta P.base / minCostWeight P.base) * (Bu * dz + Cu) := by
    have hbr : P.base.beta k / (2 * P.base.cLam k) ≤
        maxBeta P.base / (2 * minCostWeight P.base) :=
      div_le_div₀ hb.le (le_maxBeta P.base k) (by linarith)
        (by linarith [minCostWeight_le_cLam P.base k])
    have hzc : |z₁| ≤ 1 := by rw [abs_of_nonneg hz₁.1]; exact hz₁.2
    have := mul_le_mul hzc (hc .S) (abs_nonneg _) zero_le_one
    have := mul_le_mul hzc (hc .I) (abs_nonneg _) zero_le_one
    have hu₂_s : |u₂ .S| + |u₂ .I| ≤ 2 * Bu := by
      linarith [sirdStateVec_abs_apply_le u₂ .S, sirdStateVec_abs_apply_le u₂ .I]
    have := mul_le_mul hu₂_s hdz (abs_nonneg _) (by positivity)
    have hmul := mul_le_mul hbr
      (by linarith : |z₁| * |u₁ .S - u₂ .S| + |z₁| * |u₁ .I - u₂ .I| +
        (|u₂ .S| + |u₂ .I|) * |z₁ - z₂| ≤ 2 * (Bu * dz + Cu))
      (by positivity) (div_nonneg hb.le (mul_nonneg zero_le_two hmc.le))
    refine (abs_sirdOptAlphaS_sub_le hP lam k s z₁ z₂ u₁ u₂).trans (hmul.trans_eq ?_)
    field_simp [hmc_ne]
  have hdnu : |nu₁ - nu₂| ≤ (maxKappa P.base / minCostWeight P.base) * Cu := by
    have hkr : P.base.kappa k / (2 * P.base.cNu k) ≤
        maxKappa P.base / (2 * minCostWeight P.base) :=
      div_le_div₀ hk (le_maxKappa P.base k) (by linarith)
        (by linarith [minCostWeight_le_cNu P.base k])
    have hd1 := mul_le_mul hkr (add_le_add (hc .S) (hc .R)) (by positivity)
      (div_nonneg hk (mul_nonneg zero_le_two hmc.le))
    refine (abs_sirdOptNuBounded_sub_le hP k hV u₁ u₂).trans (hd1.trans_eq ?_)
    field_simp [hmc_ne]; ring
  have hdaz : |a₁ * z₁ - a₂ * z₂| ≤
      (1 + maxBeta P.base * Bu / minCostWeight P.base) * dz +
        (maxBeta P.base / minCostWeight P.base) * Cu := by
    rw [show a₁ * z₁ - a₂ * z₂ = a₁ * (z₁ - z₂) + (a₁ - a₂) * z₂ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha₁.1, abs_of_nonneg hz₂.1]
    have h1 := (mul_le_of_le_one_left (abs_nonneg _) ha₁.2).trans hdz
    have h2 := (mul_le_of_le_one_right (abs_nonneg _) hz₂.2).trans hda
    exact (add_le_add h1 h2).trans_eq (by ring)
  set C := maxBeta P.base * ((1 + maxBeta P.base * Bu / minCostWeight P.base) * dz +
    (maxBeta P.base / minCostWeight P.base) * Cu) +
    maxKappa P.base * (maxKappa P.base / minCostWeight P.base) * Cu
  have hC0 : 0 ≤ C := by positivity
  have hqS : |q .S| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
  have hcoord : maxBeta P.base * |a₁ * z₁ - a₂ * z₂| + maxKappa P.base * |nu₁ - nu₂| ≤ C := by
    have := mul_le_mul_of_nonneg_left hdaz hb.le
    have := mul_le_mul_of_nonneg_left hdnu hk
    dsimp only [C]; linarith
  have hba_s : P.base.beta k * |a₁ * z₁ - a₂ * z₂| * |q .S| ≤
      maxBeta P.base * |a₁ * z₁ - a₂ * z₂| :=
    calc _ ≤ maxBeta P.base * |a₁ * z₁ - a₂ * z₂| * 1 := by
          have := le_maxBeta P.base k; gcongr
      _ = _ := mul_one _
  have hkn_s : P.base.kappa k * |nu₁ - nu₂| * |q .S| ≤ maxKappa P.base * |nu₁ - nu₂| :=
    calc _ ≤ maxKappa P.base * |nu₁ - nu₂| * 1 := by have := le_maxKappa P.base k; gcongr
      _ = _ := mul_one _
  refine sirdStateVec_norm_le_two_mul hC0 fun e ↦ ?_
  cases e
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show -(P.base.beta k * a₁ * z₁) * q .S - P.base.kappa k * nu₁ * q .S +
          P.base.eta k * q .R -
        (-(P.base.beta k * a₂ * z₂) * q .S - P.base.kappa k * nu₂ * q .S +
          P.base.eta k * q .R) =
        -(P.base.beta k * (a₁ * z₁ - a₂ * z₂) * q .S) -
          P.base.kappa k * (nu₁ - nu₂) * q .S by ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k),
      abs_of_nonneg (hP.base_admissible.kappa_nonneg k)]
    linarith
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show P.base.beta k * a₁ * z₁ * q .S - P.base.gamma k * q .I -
        (P.base.beta k * a₂ * z₂ * q .S - P.base.gamma k * q .I) =
        P.base.beta k * (a₁ * z₁ - a₂ * z₂) * q .S by ring,
      abs_mul, abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k)]
    nlinarith [mul_nonneg hk (abs_nonneg (nu₁ - nu₂))]
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only
    rw [show (1 - P.rho k) * P.base.gamma k * q .I + P.base.kappa k * nu₁ * q .S -
          P.base.eta k * q .R -
        ((1 - P.rho k) * P.base.gamma k * q .I + P.base.kappa k * nu₂ * q .S -
          P.base.eta k * q .R) =
        P.base.kappa k * (nu₁ - nu₂) * q .S by ring,
      abs_mul, abs_mul, abs_of_nonneg (hP.base_admissible.kappa_nonneg k)]
    nlinarith [mul_nonneg hb.le (abs_nonneg (a₁ * z₁ - a₂ * z₂))]
  · rw [PiLp.sub_apply, controlledSIRDDrift_apply, controlledSIRDDrift_apply]
    dsimp only; rw [sub_self, abs_zero]; exact hC0

private lemma dist_sirdSubintervalSweep_le {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {a b V M : ℝ} (hab : a ≤ b) (hlen1 : b - a ≤ 1) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    (p_init : PopulationGroup → SIRDStateVec)
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1)
    (u_term : PopulationGroup → SIRDStateVec) (hu_term : ∀ k, ‖u_term k‖ ≤ M)
    {p₁ p₂ : C(Icc a b, PopulationGroup → SIRDStateVec)}
    (hp₁ : ∀ t : Icc a b, ∀ k, p₁ t k ∈ ODE.massSimplex SIRDState 1)
    (hp₂ : ∀ t : Icc a b, ∀ k, p₂ t k ∈ ODE.massSimplex SIRDState 1) :
    dist (sirdSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term p₁)
      (sirdSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term p₂) ≤
      ((b - a) * sirdSweepCoeff P V M) * dist p₁ p₂ := by
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hC0 : 0 ≤ sirdSweepCoeff P V M := sirdSweepCoeff_nonneg hP hV M
  rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg hba0 hC0) dist_nonneg)]
  intro t; rw [dist_pi_le_iff (mul_nonneg (mul_nonneg hba0 hC0) dist_nonneg)]; intro k
  let L_u := sirdHJBDriftLip P V
  let B_u := (max M 0 + 2 * maxCostWeight P.base) * Real.exp L_u
  let C_u := 24 * maxBeta P.base * B_u * maxWeightMass P.base * Real.exp L_u
  let L_p := 2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V)
  let zOf p := sird_zClampedOf P lam hab p k
  let uOf p := sird_hjbSol hP hab hV hlam_c hlam_m u_term p k
  let qOf p := sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p k
  have hLu_pos := sirdHJBDriftLip_pos hP hV
  have hb_pos := maxBeta_pos hP.base_admissible
  have hwm_nn := maxWeightMass_nonneg hP.base_admissible
  have hLp_pos : 0 < L_p := by
    have := maxGamma_pos hP.base_admissible; have := maxEta_nonneg hP.base_admissible
    have := mul_nonneg (maxKappa_nonneg hP.base_admissible) hV
    linarith
  have hBu0 : 0 ≤ B_u := mul_nonneg (add_nonneg (le_max_right M 0)
    (mul_nonneg zero_le_two (maxCostWeight_pos hP.base_admissible).le)) (Real.exp_pos _).le
  have hexp_Lu : Real.exp (L_u * (b - a)) ≤ Real.exp L_u :=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlen1 hLu_pos.le)
  have hz_diff {s : ℝ} (hs : s ∈ Icc a b) :
      |zOf p₁ s - zOf p₂ s| ≤ 6 * maxWeightMass P.base * dist p₁ p₂ := by
    dsimp only [zOf]
    rw [sird_zClampedOf_eq_of_mem hP hab hlam_m hp₁ k hs,
      sird_zClampedOf_eq_of_mem hP hab hlam_m hp₂ k hs]
    refine (abs_sirdAggregateZ_sub_le_aux hP _ _ k s
      (fun j ↦ desiredSocialization_mem_Icc_of hP.base_admissible hlam_m j .I hs)).trans ?_
    have hsum : ∑ l : PopulationGroup,
        |IccExtend hab (fun r ↦ p₁ r l) s .I - IccExtend hab (fun r ↦ p₂ r l) s .I| ≤
        6 * dist p₁ p₂ := by
      rw [← show (∑ _ : PopulationGroup, dist p₁ p₂) = 6 * dist p₁ p₂ by
        rw [sum_populationGroup]; ring]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [IccExtend_of_mem hab _ hs, IccExtend_of_mem hab _ hs]
      have h1 : |p₁ ⟨s, hs⟩ j .I - p₂ ⟨s, hs⟩ j .I| ≤
          dist (p₁ ⟨s, hs⟩ j) (p₂ ⟨s, hs⟩ j) := by
        rw [dist_eq_norm, ← PiLp.sub_apply]; exact sirdStateVec_abs_apply_le _ .I
      exact h1.trans ((dist_le_pi_dist _ _ j).trans
        (ContinuousMap.dist_apply_le_dist (⟨s, hs⟩ : Icc a b)))
    exact (mul_le_mul_of_nonneg_left hsum hwm_nn).trans_eq (by ring)
  have hu₂_bnd {s : ℝ} (hs : s ∈ Icc a b) : ‖uOf p₂ s‖ ≤ B_u := by
    refine ((sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p₂ k).2.2.2.1 s hs).trans ?_
    have := (hu_term k).trans (le_max_left M 0)
    have := mul_le_mul_of_nonneg_left hlen1
      (mul_nonneg zero_le_two (maxCostWeight_pos hP.base_admissible).le)
    exact mul_le_mul (by linarith) hexp_Lu (Real.exp_pos _).le
      (add_nonneg (le_max_right M 0)
        (mul_nonneg zero_le_two (maxCostWeight_pos hP.base_admissible).le))
  have hu_diff {s : ℝ} (hs : s ∈ Icc a b) : ‖uOf p₁ s - uOf p₂ s‖ ≤ C_u * dist p₁ p₂ := by
    have hs₁ := sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p₁ k
    have hs₂ := sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p₂ k
    have hc0 : 0 ≤ 24 * maxBeta P.base * B_u * maxWeightMass P.base * dist p₁ p₂ := by positivity
    calc ‖uOf p₁ s - uOf p₂ s‖
        ≤ (4 * maxBeta P.base * B_u * (6 * maxWeightMass P.base * dist p₁ p₂)) * (b - a) *
            Real.exp (L_u * (b - a)) :=
          norm_sirdBackwardHJBSol_sub_le hP lam k hV hBu0
            (mul_nonneg (mul_nonneg (by norm_num) hwm_nn) dist_nonneg)
            (fun r _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2)
            (fun r _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one _).2) hs₁.1
            (hs₁.2.1.trans hs₂.2.1.symm) hs₁.2.2.1 hs₂.1 hs₂.2.2.1
            (fun r hr ↦ hu₂_bnd (Ioo_subset_Icc_self hr))
            (fun r hr ↦ hz_diff (Ioo_subset_Icc_self hr)) s hs
      _ = (24 * maxBeta P.base * B_u * maxWeightMass P.base * dist p₁ p₂) *
            ((b - a) * Real.exp (L_u * (b - a))) := by ring
      _ ≤ (24 * maxBeta P.base * B_u * maxWeightMass P.base * dist p₁ p₂) *
            (1 * Real.exp L_u) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlen1 hexp_Lu (Real.exp_pos _).le zero_le_one) hc0
      _ = C_u * dist p₁ p₂ := by simp only [C_u]; ring
  have hq₁ := sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p₁ k
  have hq₂ := sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p₂ k
  let δ := 2 * (maxBeta P.base * ((1 + maxBeta P.base * B_u / minCostWeight P.base) *
    (6 * maxWeightMass P.base) + (maxBeta P.base / minCostWeight P.base) * C_u) +
    maxKappa P.base * (maxKappa P.base / minCostWeight P.base) * C_u) * dist p₁ p₂
  have hδ0 : 0 ≤ δ := by
    have := minCostWeight_pos hP.base_admissible; have := maxKappa_nonneg hP.base_admissible
    positivity
  have hpert : ∀ s ∈ Ioo a b, ‖controlledSIRDDrift P k (zOf p₁ s)
        (sirdOptAlphaS P lam k s (zOf p₁ s) (uOf p₁ s))
        (sirdOptNuBounded P k hV (uOf p₁ s)) (qOf p₂ s) -
      controlledSIRDDrift P k (zOf p₂ s) (sirdOptAlphaS P lam k s (zOf p₂ s) (uOf p₂ s))
        (sirdOptNuBounded P k hV (uOf p₂ s)) (qOf p₂ s)‖ ≤ δ := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    refine (controlledSIRDDrift_sub_norm_le hP lam k hV
      (Set.projIcc (0 : ℝ) 1 zero_le_one _).2 (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
      (ODE.massSimplex_subset_boxCube SIRDState 1 (hq₂.2.2.1 s hs_icc) .S)
      (hu₂_bnd hs_icc) (hz_diff hs_icc) (hu_diff hs_icc) hBu0 (by positivity)
      (by positivity)).trans_eq ?_
    dsimp only [δ]; ring
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun s x ↦ controlledSIRDDrift P k (zOf p₁ s)
      (sirdOptAlphaS P lam k s (zOf p₁ s) (uOf p₁ s)) (sirdOptNuBounded P k hV (uOf p₁ s)) x)
    (v₂ := fun s x ↦ controlledSIRDDrift P k (zOf p₂ s)
      (sirdOptAlphaS P lam k s (zOf p₂ s) (uOf p₂ s)) (sirdOptNuBounded P k hV (uOf p₂ s)) x)
    (s := fun _ ↦ ODE.boxCube SIRDState 0 1) (L := L_p) (δ := δ)
    hq₁.1 hq₁.2.2.2.2.1
    (fun s hs ↦ ODE.massSimplex_subset_boxCube SIRDState 1 (hq₁.2.2.1 s (Ioo_subset_Icc_self hs)))
    hq₂.1 hq₂.2.2.2.2.1
    (fun s hs ↦ ODE.massSimplex_subset_boxCube SIRDState 1 (hq₂.2.2.1 s (Ioo_subset_Icc_self hs)))
    (fun s _ u hu w hw ↦ by
      have hd := (lipschitzOnWith_controlledSIRDDrift hP k hV
        (Set.projIcc (0 : ℝ) 1 zero_le_one (sirdAggregateZ P
          (fun l r ↦ desiredSocialization P.base lam l .I r)
          (fun l r ↦ IccExtend hab (fun x ↦ p₁ x l) r) k s)).2
        (sirdOptAlphaS_mem_Icc P lam k s (zOf p₁ s) (uOf p₁ s))
        (sirdOptNuBounded_mem_Icc P k hV (uOf p₁ s))).dist_le_mul u hu w hw
      rw [Real.coe_toNNReal _ hLp_pos.le, dist_eq_norm, dist_eq_norm] at hd; exact hd)
    hpert t.1 t.2
  rw [hq₁.2.1, hq₂.2.1, sub_self, norm_zero] at hgr
  have hgb := TauCeti.gronwallBound_zero_le_mul_exp hLp_pos.le hδ0 (x := t.1 - a)
  have hle1 : t.1 - a ≤ b - a := sub_le_sub_right t.2.2 a
  have hexp : Real.exp (L_p * (t.1 - a)) ≤ Real.exp L_p :=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hle1.trans hlen1) hLp_pos.le)
  have htot : δ * (t.1 - a) * Real.exp (L_p * (t.1 - a)) ≤
      ((b - a) * sirdSweepCoeff P V M) * dist p₁ p₂ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hδ0) hexp (Real.exp_pos _).le
      (mul_nonneg hδ0 hba0)).trans_eq ?_
    rw [sirdSweepCoeff_def]; dsimp only [δ, C_u, B_u, L_u, L_p]; ring
  simpa only [sirdSubintervalSweep, ContinuousMap.coe_mk, dist_eq_norm] using
    hgr.trans (hgb.trans htot)

/-- Subinterval local SIRD solver: on any interval `Icc a b` with
`0 ≤ b - a < sirdSubintervalShortTimeBound P V M`, initial distribution `p_init`, and terminal
value `u_term` with `‖u_term k‖ ≤ M`, there exists a unique coupled bounded SIRD FBODE solution
`(p, u, z)` on `Icc a b`. -/
theorem existsUnique_subinterval_boundedSIRDFBODESolution {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {a b V M : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    (hlen : b - a < sirdSubintervalShortTimeBound P V M)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a b))
    (hlam_m : ∀ k e, ∀ t ∈ Icc a b, lam k e t ∈ Icc (0 : ℝ) 1)
    {p_init u_term : PopulationGroup → SIRDStateVec}
    (hp_init : ∀ k, p_init k ∈ ODE.massSimplex SIRDState 1) (hu_term : ∀ k, ‖u_term k‖ ≤ M) :
    ∃ p u : PopulationGroup → ℝ → SIRDStateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsSubintervalBoundedSIRDFBODESolution P lam a b V hV p_init u_term p u z ∧
      ∀ p' u' z', IsSubintervalBoundedSIRDFBODESolution P lam a b V hV p_init u_term p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc a b) ∧ EqOn (u' k) (u k) (Icc a b) ∧
          EqOn (z' k) (z k) (Icc a b) := by
  let K : Set C(Icc a b, PopulationGroup → SIRDStateVec) :=
    {p | ∀ t : Icc a b, ∀ k : PopulationGroup, p t k ∈ ODE.massSimplex SIRDState 1}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ t : Icc a b, ⋂ k : PopulationGroup,
        (fun p : C(Icc a b, PopulationGroup → SIRDStateVec) ↦ p t k) ⁻¹'
          ODE.massSimplex SIRDState 1 by
      ext p; simp [K]]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
      (ODE.isClosed_massSimplex SIRDState 1).preimage
        (LipschitzWith.of_dist_le_mul (K := 1) fun p₁ p₂ ↦ by
          simpa only [NNReal.coe_one, one_mul] using
            (dist_le_pi_dist (p₁ t) (p₂ t) k).trans
              (ContinuousMap.dist_apply_le_dist t)).continuous
  let Φ := sirdSubintervalSweep hP hab hV hlam_c hlam_m p_init hp_init u_term
  rw [sirdSubintervalShortTimeBound_def] at hlen
  have hlen1 : b - a ≤ 1 := (hlen.trans_le (min_le_left _ _)).le
  have hL0 : 0 ≤ (b - a) * sirdSweepCoeff P V M :=
    mul_nonneg (sub_nonneg.mpr hab) (sirdSweepCoeff_nonneg hP hV M)
  have hL1 : (b - a) * sirdSweepCoeff P V M < 1 := by
    have hden : 0 < sirdSweepCoeff P V M + 1 := by linarith [sirdSweepCoeff_nonneg hP hV M]
    linarith [(lt_div_iff₀ hden).mp (hlen.trans_le (min_le_right _ _))]
  obtain ⟨p_star, ⟨hp_starK, hp_fix⟩, huniq_fp⟩ := Dynamics.existsUnique_fixedPoint_fbsm hK_closed
    ⟨ContinuousMap.const (Icc a b) p_init, fun _ k ↦ hp_init k⟩
    (fun p _ t k ↦
      (sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p k).2.2.1 t.1 t.2)
    (fun _ hp₁ _ hp₂ ↦ dist_sirdSubintervalSweep_le hP hab hlen1 hV hlam_c hlam_m p_init hp_init
      u_term hu_term hp₁ hp₂) hL0 hL1
  let p : PopulationGroup → ℝ → SIRDStateVec := fun k t ↦ IccExtend hab (fun r ↦ p_star r k) t
  let u := sird_hjbSol hP hab hV hlam_c hlam_m u_term p_star
  let z : PopulationGroup → ℝ → ℝ := fun k t ↦
    sirdAggregateZ P (fun l s ↦ desiredSocialization P.base lam l .I s) p k t
  have hz_eq (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      z k t = sird_zClampedOf P lam hab p_star k t :=
    (sird_zClampedOf_eq_of_mem hP hab hlam_m hp_starK k ht).symm
  have hp_eq_kfp (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      p k t = sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k t := by
    change IccExtend hab (fun r ↦ p_star r k) t = Φ p_star ⟨t, ht⟩ k
    dsimp only [Φ]
    rw [IccExtend_of_mem hab _ ht, hp_fix]
  have hsol : IsSubintervalBoundedSIRDFBODESolution P lam a b V hV p_init u_term p u z := by
    rw [isSubintervalBoundedSIRDFBODESolution_def]
    refine ⟨fun k ↦ (((continuous_apply k).comp p_star.continuous).Icc_extend').continuousOn,
      fun k ↦ (sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).1,
      fun k ↦ by
        rw [hp_eq_kfp k (left_mem_Icc.mpr hab)]
        exact (sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k).2.1,
      fun k ↦ (sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).2.1,
      fun k t ht ↦ by dsimp only [p]; rw [IccExtend_of_mem hab _ ht]; exact hp_starK ⟨t, ht⟩ k,
      fun k t ht ↦ ?_, fun k t ht ↦ ?_, fun _ _ _ ↦ rfl⟩
    · have hkfp :=
        (sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k).2.2.2.2.1 t ht
      have hev : sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p_star k =ᶠ[𝓝 t]
          p k :=
        Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ (hp_eq_kfp k hs).symm
      rw [← hp_eq_kfp k (Ioo_subset_Icc_self ht),
        ← hz_eq k (Ioo_subset_Icc_self ht), ← sirdOptAlpha_S] at hkfp
      exact hkfp.congr_of_eventuallyEq hev.symm
    · have hhjb := (sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p_star k).2.2.1 t ht
      rwa [← hz_eq k (Ioo_subset_Icc_self ht)] at hhjb
  refine ⟨p, u, z, hsol, fun p' u' z' hsol' ↦ ?_⟩
  rw [isSubintervalBoundedSIRDFBODESolution_def] at hsol'
  rcases hsol' with ⟨hp'_c, hu'_c, hp'_a, hu'_b, hp'_m, hp'_d, hu'_d, hz'_eq⟩
  let p'_map : C(Icc a b, PopulationGroup → SIRDStateVec) :=
    ⟨fun t k ↦ p' k t.1,
      continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp (hp'_c k)⟩
  have hp'_K : p'_map ∈ K := fun t k ↦ hp'_m k t.1 t.2
  have hz'_cl (k : PopulationGroup) {t : ℝ} (ht : t ∈ Icc a b) :
      z' k t = sird_zClampedOf P lam hab p'_map k t := by
    rw [hz'_eq k t ht, sird_zClampedOf_eq_of_mem hP hab hlam_m hp'_K k ht,
      sirdAggregateZ_def, sirdAggregateZ_def]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [IccExtend_of_mem hab _ ht]; rfl
  have hu'_eq (k : PopulationGroup) :
      EqOn (u' k) (sird_hjbSol hP hab hV hlam_c hlam_m u_term p'_map k) (Icc a b) :=
    (sird_hjbSol_spec hP hab hV hlam_c hlam_m u_term p'_map k).2.2.2.2 (u' k) (hu'_c k)
      (hu'_b k) fun t ht ↦ by rw [← hz'_cl k (Ioo_subset_Icc_self ht)]; exact hu'_d k t ht
  have hp'_eq (k : PopulationGroup) :
      EqOn (p' k) (sird_kfpSol hP hab hV hlam_c hlam_m p_init hp_init u_term p'_map k)
        (Icc a b) :=
    (sird_kfpSol_spec hP hab hV hlam_c hlam_m p_init hp_init u_term p'_map k).2.2.2.2.2
      (p' k) (hp'_c k) (hp'_a k)
      (fun t ht ↦ ODE.massSimplex_subset_boxCube SIRDState 1
        (hp'_m k t (Ioo_subset_Icc_self ht)))
      fun t ht ↦ by
        have ht0 := Ioo_subset_Icc_self ht
        rw [← hz'_cl k ht0, ← hu'_eq k ht0, ← sirdOptAlpha_S]; exact hp'_d k t ht
  have hp'_star : p'_map = p_star :=
    huniq_fp p'_map ⟨hp'_K, ContinuousMap.ext fun t ↦ funext fun k ↦ (hp'_eq k t.2).symm⟩
  have hp_fin (k : PopulationGroup) : EqOn (p' k) (p k) (Icc a b) := fun t ht ↦ by
    change p'_map ⟨t, ht⟩ k = IccExtend hab (fun r ↦ p_star r k) t
    rw [hp'_star, IccExtend_of_mem hab _ ht]
  refine fun k ↦ ⟨hp_fin k, fun t ht ↦ by dsimp only [u]; rw [hu'_eq k ht, hp'_star],
    fun t ht ↦ ?_⟩
  dsimp only [z]; rw [hz'_eq k t ht, sirdAggregateZ_def, sirdAggregateZ_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hp_fin l ht]

/-! ### 2. Main short-time SIRD existence/uniqueness, Nash corollary, and witness -/

private lemma locIntGenSIRD_z {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {T : ℝ} (hT0 : 0 ≤ T) {z : ℝ → ℝ} (hzc : ContinuousOn z (Icc 0 T))
    (hznn : ∀ s ∈ Icc 0 T, 0 ≤ z s) {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hctrl : IsAdmissibleSIRControl T a nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRDGeneratorPath P k T z (a .S) nu) := by
  let zP := IccExtend hT0 (fun r : Icc 0 T ↦ z r.1)
  have hzP_c : Continuous zP := (continuousOn_iff_continuous_domRestrict.mp hzc).Icc_extend'
  have hgen_eq : controlledSIRDGeneratorPath P k T z (a .S) nu =
      controlledSIRDGeneratorPath P k T zP (a .S) nu := by
    ext s e₁ e₂; by_cases hs : s ∈ Icc 0 T
    · simp only [controlledSIRDGeneratorPath_of_mem _ _ _ _ _ _ hs, zP, IccExtend_of_mem hT0 _ hs]
    · simp only [controlledSIRDGeneratorPath_of_notMem _ _ _ _ _ _ hs]
  exact hgen_eq ▸ isLocallyIntegrableGenerator_controlledSIRDGeneratorPath hP k
    hzP_c.measurable hzP_c.continuousOn.integrableOn_Icc
    (fun s hs ↦ by simpa only [zP, IccExtend_of_mem hT0 _ hs] using hznn s hs) hctrl

/-- **Main SIRD Short-Time Existence and Uniqueness Theorem**: under
`0 ≤ T < sirdShortTimeBound P V`, there exists a unique bounded solution `(p, u, z)` to the
coupled SIRD FBODE system on `[0, T]`, with `u k t e ∈ [0, sirdValueBound P T V]`. -/
theorem existsUnique_boundedSIRDFBODESolution {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T V : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T) (hT : T < sirdShortTimeBound P V)
    (hlam : IsContinuousPolicy lam T) :
    ∃ p u : PopulationGroup → ℝ → SIRDStateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRDFBODESolution P lam T V hV p u z ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, u k t e ∈ Icc (0 : ℝ) (sirdValueBound P T V)) ∧
      ∀ p' u' z', IsBoundedSIRDFBODESolution P lam T V hV p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧ EqOn (u' k) (u k) (Icc 0 T) ∧
          EqOn (z' k) (z k) (Icc 0 T) := by
  rw [sirdShortTimeBound_def] at hT
  obtain ⟨p, u, z, hsol, huniq⟩ := existsUnique_subinterval_boundedSIRDFBODESolution hP hT0 hV
    (by simpa only [sub_zero] using hT) (fun k e ↦ hlam.continuousOn k e)
    (fun k e _ ht ↦ hlam.mem_Icc k e ht) hP.p0SIRD_mem (norm_sirdTerminalValue_le hP)
  have hsol' := (isSubintervalBoundedSIRDFBODESolution_zero_iff P lam T V hV p u z).mp hsol
  refine ⟨p, u, z, hsol', fun k t ht e ↦ ?_, fun p' u' z' hsol'' ↦ huniq p' u' z'
    ((isSubintervalBoundedSIRDFBODESolution_zero_iff P lam T V hV p' u' z').mpr hsol'')⟩
  have hsol_p := hsol'
  rw [isBoundedSIRDFBODESolution_iff, sirdFBODESolProp_iff] at hsol_p
  have hzc : ContinuousOn (z k) (Icc 0 T) :=
    (continuousOn_sirdAggregateZ_Icc P k
      (fun l ↦ continuousOn_desiredSocialization (P := P.base) hlam l .I) hsol_p.1).congr
      (hsol_p.2.2.2.2.2.2.2 k)
  have hznn : ∀ s ∈ Icc 0 T, 0 ≤ z k s := fun s hs ↦
    (hsol_p.2.2.2.2.2.2.2 k s hs).symm ▸ sirdAggregateZ_nonneg hP
      (fun l ↦ (desiredSocialization_mem_Icc hP.base_admissible hlam l .I hs).1)
      fun l ↦ (hsol_p.2.2.2.2.1 l s hs).1 .I
  have hverif := sirdFBODE_bounded_verification hP hT0 hV hlam hsol'
  have hu_eq :
      sInf (sirdCostImage P lam k T (z k) t e {c | IsBoundedSIRControl T V c.1 c.2}) =
        u k t e := by
    rw [← sirdBoundedValueFun_def]; exact hverif.2.1 k t ht e
  let a0 : SIRState → ℝ → ℝ := fun _ _ ↦ 0; let nu0 : ℝ → ℝ := fun _ ↦ 0
  have hbdd0 : IsBoundedSIRControl T V a0 nu0 :=
    ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, measurable_const,
      fun _ _ ↦ ⟨le_rfl, hV⟩⟩
  have hne :
      (sirdCostImage P lam k T (z k) t e {c | IsBoundedSIRControl T V c.1 c.2}).Nonempty :=
    ⟨sirdExpectedCostFrom P lam k T (z k) a0 nu0 t e, by
      rw [sirdCostImage_def]; exact ⟨(a0, nu0), hbdd0, rfl⟩⟩
  have hnonneg_mem : ∀ r ∈
      sirdCostImage P lam k T (z k) t e {c | IsBoundedSIRControl T V c.1 c.2}, 0 ≤ r := by
    intro r hr; rw [sirdCostImage_def] at hr
    rcases hr with ⟨c, hc, rfl⟩
    exact sirdExpectedCostFrom_nonneg hP lam (locIntGenSIRD_z hP k hT0 hzc hznn hc.toAdmissible)
      ht.1 ht.2 e
  have hlow : 0 ≤ u k t e := hu_eq ▸ le_csInf hne hnonneg_mem
  have hup : u k t e ≤ sirdValueBound P T V := by
    have hle : u k t e ≤ sirdExpectedCostFrom P lam k T (z k) a0 nu0 t e := by
      rw [← hu_eq]; refine csInf_le ⟨0, hnonneg_mem⟩ ?_
      rw [sirdCostImage_def]; exact ⟨(a0, nu0), hbdd0, rfl⟩
    have hgen0 := locIntGenSIRD_z hP k hT0 hzc hznn hbdd0.toAdmissible
    have hint0 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrableOn_sirdExpectedCostFrom_integrand P k (hlam.continuousOn k) hgen0
        hbdd0.toAdmissible ht.1 ht.2 e)
    have hmono : (∫ s in t..T, ∑ e', sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e s e' *
        sirdRunningCost P lam k s e' (sirdSocializationAt a0 e' s) (nu0 s)) ≤
        ∫ _ in t..T, (1 + maxCostWeight P.base) := by
      refine intervalIntegral.integral_mono_on ht.2 hint0 intervalIntegrable_const fun s hs ↦ ?_
      have hq := sirdStateFlowFrom_mem_massSimplex hgen0 ht.1 hs.1 e
      have hrc (e' : SIRDState) : sirdRunningCost P lam k s e'
          (sirdSocializationAt a0 e' s) (nu0 s) ≤ 1 + maxCostWeight P.base := by
        cases e'
        · have hd := desiredSocialization_mem_Icc hP.base_admissible hlam k .S
            ⟨ht.1.trans hs.1, hs.2⟩
          have hsq : (desiredSocialization P.base lam k .S s) ^ 2 ≤ 1 := by
            rw [← one_pow 2]; exact pow_le_pow_left₀ hd.1 hd.2 2
          simp only [sirdRunningCost_apply, sirdSocializationAt_apply, runningCost_S, a0, nu0,
            sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
          linarith [mul_le_of_le_one_right (hP.base_admissible.cLam_pos k).le hsq,
            cLam_le_maxCostWeight P.base k]
        · have hd := desiredSocialization_mem_Icc hP.base_admissible hlam k .I
            ⟨ht.1.trans hs.1, hs.2⟩
          have hsq : (desiredSocialization P.base lam k .I s) ^ 2 ≤ 1 := by
            rw [← one_pow 2]; exact pow_le_pow_left₀ hd.1 hd.2 2
          simp only [sirdRunningCost_apply, sirdSocializationAt_apply, runningCost_I, a0,
            sub_zero]
          linarith [cI_le_maxCostWeight P.base k]
        · have hd := desiredSocialization_mem_Icc hP.base_admissible hlam k .R
            ⟨ht.1.trans hs.1, hs.2⟩
          have hsq : (desiredSocialization P.base lam k .R s) ^ 2 ≤ 1 := by
            rw [← one_pow 2]; exact pow_le_pow_left₀ hd.1 hd.2 2
          simp only [sirdRunningCost_apply, sirdSocializationAt_apply, runningCost_R, a0,
            sub_zero]
          linarith [maxCostWeight_pos hP.base_admissible]
        · simp only [sirdRunningCost_apply]
          linarith [maxCostWeight_pos hP.base_admissible]
      calc ∑ e' : SIRDState, sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e s e' *
            sirdRunningCost P lam k s e' (sirdSocializationAt a0 e' s) (nu0 s)
          ≤ ∑ e' : SIRDState,
              sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e s e' *
                (1 + maxCostWeight P.base) :=
            Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_left (hrc e') (hq.1 e')
        _ = 1 + maxCostWeight P.base := by rw [← Finset.sum_mul, hq.2, one_mul]
    have hterm_le : sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e T .D * P.deathCost k ≤
        maxDeathCost P := by
      have hqT := sirdStateFlowFrom_mem_massSimplex hgen0 ht.1 ht.2 e
      have hD1 : sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e T .D ≤ 1 :=
        ODE.coord_le_of_mem_massSimplex hqT .D
      calc sirdStateFlowFrom P k T (z k) (a0 .S) nu0 t e T .D * P.deathCost k
          ≤ 1 * maxDeathCost P :=
            mul_le_mul hD1 (le_maxDeathCost P k) (hP.deathCost_nonneg k) zero_le_one
        _ = maxDeathCost P := one_mul _
    have hconst : (∫ _ in t..T, (1 + maxCostWeight P.base)) =
        (T - t) * (1 + maxCostWeight P.base) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hT_le : (T - t) * (1 + maxCostWeight P.base) ≤ T * (1 + maxCostWeight P.base) :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1])
        (by linarith [maxCostWeight_pos hP.base_admissible])
    have hV_le : T * (1 + maxCostWeight P.base) + maxDeathCost P ≤ sirdValueBound P T V := by
      rw [sirdValueBound_def]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hT0) le_rfl
      have hmx : max (maxCostWeight P.base) 1 * 2 ≤
          max (maxCostWeight P.base) 1 * (1 + max (1 : ℝ) (V ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left (1 : ℝ) (V ^ 2)])
          (zero_le_one.trans (le_max_right (maxCostWeight P.base) 1))
      linarith [le_max_left (maxCostWeight P.base) 1, le_max_right (maxCostWeight P.base) 1]
    rw [sirdExpectedCostFrom_def] at hle
    exact hle.trans ((add_le_add (hmono.trans (hconst ▸ hT_le)) hterm_le).trans hV_le)
  exact ⟨hlow, hup⟩

/-- **Short-time SIRD Nash equilibrium corollary**: under `0 ≤ T < sirdShortTimeBound P V`,
there exists a bounded multi-population SIRD mean-field Nash equilibrium
`(z, hatAlpha, hatNu)`. -/
theorem exists_boundedSIRDMFGNashEquilibrium_shortTime {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T V : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T)
    (hT : T < sirdShortTimeBound P V) (hlam : IsContinuousPolicy lam T) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRDMFGNashEquilibrium P lam T V z hatAlpha hatNu := by
  obtain ⟨p, u, z, hsol, -, -⟩ := existsUnique_boundedSIRDFBODESolution hP hV hT0 hT hlam
  exact ⟨z, _, _, (sirdFBODE_bounded_verification hP hT0 hV hlam hsol).1⟩

/-- Short-time SIRD FBODE existence and uniqueness theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem existsUnique_boundedSIRDFBODESolution_of_boundedPolicy {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T V barLam : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T)
    (hT : T < sirdShortTimeBound P V) (hlam : IsBoundedContinuousPolicy lam T barLam)
    (hbar : barLam ≤ 1) :
    ∃ p u : PopulationGroup → ℝ → SIRDStateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRDFBODESolution P lam T V hV p u z ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, u k t e ∈ Icc (0 : ℝ) (sirdValueBound P T V)) ∧
      ∀ p' u' z', IsBoundedSIRDFBODESolution P lam T V hV p' u' z' →
        ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧ EqOn (u' k) (u k) (Icc 0 T) ∧
          EqOn (z' k) (z k) (Icc 0 T) :=
  existsUnique_boundedSIRDFBODESolution hP hV hT0 hT (hlam.toContinuous hbar)

/-- Short-time SIRD Nash equilibrium corollary under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem exists_boundedSIRDMFGNashEquilibrium_shortTime_of_boundedPolicy {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T V barLam : ℝ} (hV : 0 ≤ V) (hT0 : 0 ≤ T)
    (hT : T < sirdShortTimeBound P V) (hlam : IsBoundedContinuousPolicy lam T barLam)
    (hbar : barLam ≤ 1) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedSIRDMFGNashEquilibrium P lam T V z hatAlpha hatNu :=
  exists_boundedSIRDMFGNashEquilibrium_shortTime hP hV hT0 hT (hlam.toContinuous hbar)

/-- Intended-domain calibrated positive-mortality SIRD non-vacuity witness: on
`calibratedSIRDParams` (`rho = 0.005 > 0`, `deathCost = 80 > 0`, `p0SIRD k .I = 0.01 > 0`),
`V = 1`, and `T = sirdShortTimeBound calibratedSIRDParams 1 / 2 > 0`, all three calibrated social
distancing policies (`permissivePolicy`, `adaptivePolicy`, `strictPolicy`) admit unique bounded
SIRD FBODE solutions and bounded multi-population SIRD mean-field Nash equilibria. -/
theorem calibratedSIRDParams_shortTime_equilibrium :
    let T := sirdShortTimeBound calibratedSIRDParams 1 / 2
    0 < T ∧
      (∀ k, 0 < calibratedSIRDParams.rho k ∧ 0 < calibratedSIRDParams.deathCost k ∧
        0 < calibratedSIRDParams.p0SIRD k .I) ∧
      (∃ p u z, IsBoundedSIRDFBODESolution calibratedSIRDParams permissivePolicy T 1 zero_le_one
        p u z ∧
        (∀ k, ∀ t ∈ Icc 0 T, ∀ e,
          u k t e ∈ Icc (0 : ℝ) (sirdValueBound calibratedSIRDParams T 1)) ∧
        (∀ p' u' z', IsBoundedSIRDFBODESolution calibratedSIRDParams permissivePolicy T 1
          zero_le_one p' u' z' → ∀ k, EqOn (p' k) (p k) (Icc 0 T) ∧
          EqOn (u' k) (u k) (Icc 0 T) ∧ EqOn (z' k) (z k) (Icc 0 T))) ∧
      (∃ z hatAlpha hatNu, IsBoundedSIRDMFGNashEquilibrium calibratedSIRDParams permissivePolicy
        T 1 z hatAlpha hatNu) ∧
      (∃ z hatAlpha hatNu, IsBoundedSIRDMFGNashEquilibrium calibratedSIRDParams adaptivePolicy
        T 1 z hatAlpha hatNu) ∧
      (∃ z hatAlpha hatNu, IsBoundedSIRDMFGNashEquilibrium calibratedSIRDParams strictPolicy
        T 1 z hatAlpha hatNu) := by
  intro T
  have hP := isAdmissibleSIRDParams_calibratedSIRDParams
  have hb := sirdShortTimeBound_pos hP zero_le_one
  have hT0 : 0 ≤ T := (div_pos hb zero_lt_two).le
  have hTlt : T < sirdShortTimeBound calibratedSIRDParams 1 := half_lt_self hb
  exact ⟨div_pos hb zero_lt_two, fun k ↦ by simp; norm_num,
    existsUnique_boundedSIRDFBODESolution hP zero_le_one hT0 hTlt
      (isContinuousPolicy_permissivePolicy T),
    exists_boundedSIRDMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_permissivePolicy T),
    exists_boundedSIRDMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_adaptivePolicy T),
    exists_boundedSIRDMFGNashEquilibrium_shortTime hP zero_le_one hT0 hTlt
      (isContinuousPolicy_strictPolicy T)⟩

end Papers.arxiv_2512_23188
