module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.DeliveryBranching
public import Papers.arxiv_2503_04448.ExhaustiveFPE
public import Papers.arxiv_2503_04448.Witnesses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleTransforms
import all Papers.arxiv_2503_04448.Witnesses

/-!
# Mean Time to Delivery Under Exhaustive Polling

Exact closed-form expression `meanEXDelivery_eq` for the expected batch time to delivery
$\mathbb{E}[D]$ under exhaustive polling (`arXiv:2503.04448`, Section 6 and Appendix B),
derived from the conditional delivery decomposition `expectedDeliveryOfSpread_eq_pgf_split` and
the analytical–Picard decomposition `fSolution = fAlpha + fBR + fKSolution`.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.meanEXDelivery`: expected batch time to delivery
  evaluated at `fSolution`.
* `Papers.«arxiv-2503.04448».PollingCircle.deliverySpreadTerm`: repaired spread term
  $\mathbb{E}[D_K]$ driven by `fKSolution`.
* `Papers.«arxiv-2503.04448».PollingCircle.meanEXDelivery_eq`: Theorem `\ref{thm:del}`
  (`\eqref{eq:del}`).
* `Papers.«arxiv-2503.04448».PollingCircle.printedDeliveryFormula`: printed expression from
  `\eqref{eq:del}` and `\eqref{eq:DKdef}` carrying $\int_{\omega=z}^1 \pi(z)\,\mathrm{d}\omega$.
* `Papers.«arxiv-2503.04448».PollingCircle.printedDeliveryFormula_sub_meanEXDelivery_eq`: exact
  integral discrepancy between `printedDeliveryFormula` and `meanEXDelivery`.
* `Papers.«arxiv-2503.04448».quadraticBatchCircle_meanEXDelivery_lt_printed`,
  `Papers.«arxiv-2503.04448».quadraticBatchCircle_meanEXDelivery_ne_printed`,
  `Papers.«arxiv-2503.04448».exists_pollingCircle_thm_del_printed_counterexample`: strict separation
  witness on `quadraticBatchCircle`.

## Source correspondence

* Section 6 (`main.tex`, lines 866–893): Theorem `\ref{thm:del}`
  (`\eqref{eq:del}`).
* Appendix B (`main.tex`, lines 1630–1884): evaluation of the $f_\alpha$ and $f_{B^R}$ integrals
  for $u \le x$ and $x < u$, circular identity `\eqref{eq:delproof_trick}`, $\mathbb{E}[D_K]$
  definition `\eqref{eq:DKdef}`, and deconditioning over $(K, X^B, S)$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1
private lemma zero_mem_I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
private lemma one_mem_I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm

private structure BddMeas1 (g : ℝ → ℝ) : Prop where
  meas : Measurable (I01.indicator g)
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I01, |g u| ≤ C

private lemma BddMeas1.congr_Icc {g h : ℝ → ℝ} (hg : BddMeas1 g) (heq : ∀ u ∈ I01, g u = h u) :
    BddMeas1 h := let ⟨C, h0, hC⟩ := hg.bdd
  ⟨(Set.indicator_congr (s := I01) (f := g) (g := h) heq).symm ▸ hg.meas,
    C, h0, fun u hu ↦ heq u hu ▸ hC u hu⟩
private lemma BddMeas1.const (c : ℝ) : BddMeas1 (fun _ ↦ c) :=
  ⟨measurable_const.indicator measurableSet_Icc, |c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
private lemma BddMeas1.add {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u + h u) := let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨(Set.indicator_add I01 g h).symm ▸ hg.meas.add hh.meas, Cg + Ch, add_nonneg h0g h0h,
    fun u hu ↦ (abs_add_le _ _).trans (add_le_add (hCg u hu) (hCh u hu))⟩
private lemma BddMeas1.mul {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u * h u) := let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨(Set.indicator_mul I01 g h).symm ▸ hg.meas.mul hh.meas, Cg * Ch, mul_nonneg h0g h0h,
    fun u hu ↦ abs_mul (g u) (h u) ▸ mul_le_mul (hCg u hu) (hCh u hu) (abs_nonneg _) h0g⟩
private lemma BddMeas1.smul (c : ℝ) {g : ℝ → ℝ} (hg : BddMeas1 g) :
    BddMeas1 (fun u ↦ c * g u) := (BddMeas1.const c).mul hg
private lemma BddMeas1.sub {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u - h u) := (hg.add (hh.smul (-1))).congr_Icc fun _ _ ↦ by ring
private lemma BddMeas1.intervalIntegrable {g : ℝ → ℝ} (hg : BddMeas1 g) :
    IntervalIntegrable g volume 0 1 := let ⟨C, _, hC⟩ := hg.bdd
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ⟨hg.meas.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦
        Set.indicator_of_mem hu g) |>.mono_set Ioc_subset_Icc_self,
      HasFiniteIntegral.of_bounded (C := C)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hC u (Ioc_subset_Icc_self hu))⟩
private lemma BddMeas1.integral_add {f g : ℝ → ℝ} (hf : BddMeas1 f) (hg : BddMeas1 g) :
    ∫ x in (0 : ℝ)..1, (f x + g x) = (∫ x in (0 : ℝ)..1, f x) + ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable
private lemma BddMeas1.ite {P : ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun x ↦ if P x then g x else h x) :=
  let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨(show (fun x ↦ if x ∈ {x | P x} then I01.indicator g x else I01.indicator h x) =
      I01.indicator (fun x ↦ if P x then g x else h x) from funext fun x ↦ by
      by_cases hx : x ∈ I01 <;> by_cases hp : P x <;> simp [hx, hp]) ▸ hg.meas.ite hP hh.meas,
    max Cg Ch, le_max_of_le_left h0g, fun x hx ↦ by
      split_ifs <;> [exact (hCg x hx).trans (le_max_left _ _);
        exact (hCh x hx).trans (le_max_right _ _)]⟩
private lemma bm1_id : BddMeas1 (fun z : ℝ ↦ z) := ⟨measurable_id.indicator measurableSet_Icc, 1,
  zero_le_one, fun z hz ↦ by rw [abs_of_nonneg hz.1]; exact hz.2⟩
private lemma bm1_comp_continuousOn {g F : ℝ → ℝ} (hg : BddMeas1 g)
    (hg01 : ∀ u ∈ I01, g u ∈ I01) (hF : ContinuousOn F I01) :
    BddMeas1 (fun u ↦ F (g u)) := by
  let Fc : ℝ → ℝ := fun t ↦ F (max 0 (min 1 t))
  have hFc : Continuous Fc := continuousOn_univ.mp (hF.comp
    (continuous_const.max (continuous_const.min continuous_id)).continuousOn
    fun _ _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hcl : ∀ u ∈ I01, Fc (I01.indicator g u) = F (g u) := fun u hu ↦ by
    rw [Set.indicator_of_mem hu]; dsimp only [Fc]
    rw [min_eq_right (hg01 u hu).2, max_eq_right (hg01 u hu).1]
  exact (⟨(hFc.measurable.comp hg.meas).indicator measurableSet_Icc, max 0 C, le_max_left _ _,
    fun u hu ↦ hcl u hu ▸ (Real.norm_eq_abs _ ▸ hC (g u) (hg01 u hu)).trans (le_max_right _ _)⟩ :
    BddMeas1 (fun u ↦ Fc (I01.indicator g u))).congr_Icc hcl

end Helpers

namespace PollingCircle

section DeliveryDefinitions

/-- Expected batch time to delivery $\mathbb{E}[D]$ under exhaustive polling, evaluated at the
canonical customer-spread solution `pc.fSolution`. -/
def meanEXDelivery (pc : PollingCircle) : ℝ :=
  pc.expectedDeliveryOfSpread pc.fSolution

/-- Definitional formula for `PollingCircle.meanEXDelivery`. -/
theorem meanEXDelivery_def (pc : PollingCircle) :
    pc.meanEXDelivery = pc.expectedDeliveryOfSpread pc.fSolution := (rfl)

/-- Contribution $\mathbb{E}[D_K]$ of the batch-excess spread function `fK` to the expected time
to delivery, using the repaired inner integral $\int_{\omega=z}^1 \pi(\omega)\,\mathrm{d}\omega$. -/
def deliverySpreadTerm (pc : PollingCircle) (fK : ℝ → ℝ → ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfK (∫ ν in u..1, pc.pi ν) *
    ∫ z in u..1, fK z u * pc.meanService * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)) +
  (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
    ∫ z in u..1, fK z u * pc.meanService * (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) + pc.rho) -
      pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))) +
  (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
    ∫ z in (0 : ℝ)..u, fK z u * pc.meanService * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))

/-- Definitional formula for `PollingCircle.deliverySpreadTerm`. -/
theorem deliverySpreadTerm_def (pc : PollingCircle) (fK : ℝ → ℝ → ℝ) :
    pc.deliverySpreadTerm fK =
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfK (∫ ν in u..1, pc.pi ν) *
        ∫ z in u..1, fK z u * pc.meanService * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
        ∫ z in u..1, fK z u * pc.meanService * (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) +
          pc.rho) - pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
        ∫ z in (0 : ℝ)..u, fK z u * pc.meanService * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)) :=
  (rfl)

/-- Printed expected time to delivery formula carrying the constant integrand `pc.pi z` in the
middle inner integral $\int_{\omega=z}^1 \pi(z)\,\mathrm{d}\omega$ of the spread term. -/
def printedDeliveryFormula (pc : PollingCircle) : ℝ :=
  (1 / (pc.lam * pc.meanBatch)) * (Real.exp pc.rho - 1) *
    (∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
  (1 / (pc.lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
    (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) *
    (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ) + pc.rho) -
      pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * ∫ ξ in u..1, pc.pi ξ) - 1)) +
  pc.α / (2 * (1 - pc.rho)) + (pc.α / (1 - pc.rho)) *
    (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν))) +
  pc.rho * pc.secondService / (2 * pc.meanService) +
  pc.rho ^ 2 * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) +
  (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)) * pc.batchRatioMean -
  (pc.rho * pc.secondService / pc.meanService) *
    (∫ ω in (0 : ℝ)..1, Real.exp (pc.rho * ω) * (1 - pc.pgfK ω)) +
  ((∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfK (∫ ν in u..1, pc.pi ν) *
    ∫ z in u..1, pc.fKSolution z u * pc.meanService * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)) +
  (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
    ∫ z in u..1, pc.fKSolution z u * pc.meanService * (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) +
      pc.rho) - pc.rho * (∫ _ω in z..1, pc.pi z) * Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))) +
  (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
    ∫ z in (0 : ℝ)..u, pc.fKSolution z u * pc.meanService *
      Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)))

/-- Definitional formula for `PollingCircle.printedDeliveryFormula`. -/
theorem printedDeliveryFormula_def (pc : PollingCircle) :
    pc.printedDeliveryFormula =
      (1 / (pc.lam * pc.meanBatch)) * (Real.exp pc.rho - 1) *
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
      (1 / (pc.lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
        (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) *
        (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ) + pc.rho) -
          pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * ∫ ξ in u..1, pc.pi ξ) - 1)) +
      pc.α / (2 * (1 - pc.rho)) + (pc.α / (1 - pc.rho)) *
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν))) +
      pc.rho * pc.secondService / (2 * pc.meanService) +
      pc.rho ^ 2 * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) +
      (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)) * pc.batchRatioMean -
      (pc.rho * pc.secondService / pc.meanService) *
        (∫ ω in (0 : ℝ)..1, Real.exp (pc.rho * ω) * (1 - pc.pgfK ω)) +
      ((∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfK (∫ ν in u..1, pc.pi ν) *
        ∫ z in u..1, pc.fKSolution z u * pc.meanService *
          Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ)) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
        ∫ z in u..1, pc.fKSolution z u * pc.meanService * (Real.exp (pc.rho *
          (∫ ξ in z..1, pc.pi ξ) + pc.rho) - pc.rho * (∫ _ω in z..1, pc.pi z) *
          Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))) +
      (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
        ∫ z in (0 : ℝ)..u, pc.fKSolution z u * pc.meanService *
          Real.exp (pc.rho * ∫ ξ in z..1, pc.pi ξ))) := (rfl)

end DeliveryDefinitions

section AppendixBIntegrals

private def nextCycleKer (ρ t : ℝ) : ℝ :=
  Real.exp (ρ * t + ρ) - ρ * t * Real.exp (ρ * t)
private lemma nextCycleKer_def (ρ t : ℝ) :
    nextCycleKer ρ t = Real.exp (ρ * t + ρ) - ρ * t * Real.exp (ρ * t) := (rfl)

private lemma bm1_pi (pc : PollingCircle) : BddMeas1 pc.pi :=
  let ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  ⟨pc.hpi_meas.indicator measurableSet_Icc, M, hM0, hM⟩

private lemma bm1_serverDensity (pc : PollingCircle) : BddMeas1 pc.serverDensity :=
  ((pc.bm1_pi.smul pc.rho).add (BddMeas1.const (1 - pc.rho))).congr_Icc
    fun u _ ↦ (pc.serverDensity_def u).symm

private lemma integral_pi_eq_tailPi_sub (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) : ∫ x in a..b, pc.pi x = pc.tailPi a - pc.tailPi b := by
  simp_rw [pc.tailPi_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc ha hb pc.pi_intervalIntegrable)
    (intervalIntegrable_of_mem_Icc hb one_mem_I01 pc.pi_intervalIntegrable)]

private lemma tailPi_eq_sub_arrivalCDF (pc : PollingCircle) {x : ℝ} (hx : x ∈ I01) :
    pc.tailPi x = 1 - pc.arrivalCDF x := by
  rw [pc.arrivalCDF_eq_integral hx, pc.integral_pi_eq_tailPi_sub zero_mem_I01 hx, pc.tailPi_zero]
  ring

private lemma circleIntegral_pi_eq_tailPi (pc : PollingCircle) {z u : ℝ}
    (hz : z ∈ I01) (hu : u ∈ I01) :
    circleIntegral z u pc.pi =
      if z ≤ u then pc.tailPi z - pc.tailPi u else 1 + pc.tailPi z - pc.tailPi u := by
  by_cases hzu : z ≤ u
  · simp only [hzu, ↓reduceIte, circleIntegral_of_le hzu, pc.integral_pi_eq_tailPi_sub hz hu]
  · simp only [hzu, ↓reduceIte, circleIntegral_of_lt (lt_of_not_ge hzu)]
    rw [pc.integral_pi_eq_tailPi_sub hz one_mem_I01, pc.integral_pi_eq_tailPi_sub zero_mem_I01 hu,
      pc.tailPi_one, pc.tailPi_zero]; ring

private lemma bm1_arrivalCDF (pc : PollingCircle) : BddMeas1 pc.arrivalCDF :=
  ⟨pc.monotone_arrivalCDF.measurable.indicator measurableSet_Icc, 1, zero_le_one, fun z _ ↦ by
    rw [abs_of_nonneg (pc.arrivalCDF_nonneg z)]; exact pc.arrivalCDF_le_one z⟩

private lemma bm1_tailPi (pc : PollingCircle) : BddMeas1 pc.tailPi :=
  ((BddMeas1.const 1).sub pc.bm1_arrivalCDF).congr_Icc fun _ hx ↦
    (pc.tailPi_eq_sub_arrivalCDF hx).symm

private lemma bm1_comp_tailPi (pc : PollingCircle) {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    BddMeas1 (fun u ↦ F (pc.tailPi u)) :=
  bm1_comp_continuousOn pc.bm1_tailPi
    (fun _ hu ↦ ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩) hF

private lemma bm1_expTail (pc : PollingCircle) :
    BddMeas1 (fun z ↦ Real.exp (pc.rho * pc.tailPi z)) :=
  pc.bm1_comp_tailPi (by fun_prop : Continuous fun ω ↦ Real.exp (pc.rho * ω)).continuousOn

private lemma bm1_nextCycle (pc : PollingCircle) :
    BddMeas1 (fun z ↦ nextCycleKer pc.rho (pc.tailPi z)) :=
  pc.bm1_comp_tailPi (Continuous.continuousOn (f := nextCycleKer pc.rho)
    (by unfold nextCycleKer; fun_prop))

private lemma bm1_circleDist_left (u : ℝ) : BddMeas1 (fun z ↦ circleDist z u) :=
  (((BddMeas1.const u).sub bm1_id).ite (P := fun z ↦ z ≤ u)
    (measurableSet_le measurable_id measurable_const)
    ((BddMeas1.const (1 + u)).sub bm1_id)).congr_Icc fun z _ ↦ by
      rw [circleDist_def]; split_ifs <;> ring

private lemma bm1_circleIntegral_pi_left (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun z ↦ circleIntegral z u pc.pi) :=
  ((pc.bm1_tailPi.sub (BddMeas1.const (pc.tailPi u))).ite (P := fun z ↦ z ≤ u)
    (measurableSet_le measurable_id measurable_const)
    (((BddMeas1.const 1).add pc.bm1_tailPi).sub (BddMeas1.const (pc.tailPi u)))).congr_Icc
    fun _ hz ↦ (pc.circleIntegral_pi_eq_tailPi hz hu).symm

private lemma integral_pi_mul_exp_rho_tail (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b) :
    ∫ z in a..b, pc.pi z * Real.exp (pc.rho * pc.tailPi z) =
      (Real.exp (pc.rho * pc.tailPi a) - Real.exp (pc.rho * pc.tailPi b)) / pc.rho := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail ha hb hab (F := fun ζ ↦ Real.exp (pc.rho * ζ))
      (by fun_prop),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ ↦ Real.exp (pc.rho * ζ) / pc.rho)
      (f' := fun ζ ↦ Real.exp (pc.rho * ζ))
      (fun ζ _ ↦ by simpa [hρ] using (((hasDerivAt_id ζ).const_mul pc.rho).exp.div_const pc.rho))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

private lemma integral_pi_mul_nextCycle_tail (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b) :
    ∫ z in a..b, pc.pi z * nextCycleKer pc.rho (pc.tailPi z) =
      ((nextCycleKer pc.rho (pc.tailPi a) + Real.exp (pc.rho * pc.tailPi a)) -
        (nextCycleKer pc.rho (pc.tailPi b) + Real.exp (pc.rho * pc.tailPi b))) / pc.rho := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  let G : ℝ → ℝ := fun ζ ↦
    (Real.exp (pc.rho * ζ + pc.rho) - (pc.rho * ζ - 1) * Real.exp (pc.rho * ζ)) / pc.rho
  have hderiv : ∀ ζ : ℝ, HasDerivAt G (nextCycleKer pc.rho ζ) ζ := fun ζ ↦ by
    refine ((((((hasDerivAt_id ζ).const_mul pc.rho).add_const pc.rho).exp).sub
      ((((hasDerivAt_id ζ).const_mul pc.rho).sub_const 1).mul
        (((hasDerivAt_id ζ).const_mul pc.rho).exp))).div_const pc.rho).congr_deriv ?_
    dsimp only [nextCycleKer]; simp only [id_eq]; field_simp [hρ]; ring
  have hcF : Continuous (nextCycleKer pc.rho) := by unfold nextCycleKer; fun_prop
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail ha hb hab hcF.continuousOn,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hderiv ζ)
      (hcF.intervalIntegrable _ _)]
  dsimp only [G, nextCycleKer]; field_simp [hρ]; ring

private lemma integral_u_one_pi_mul_circleIntegral_comp (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ z in u..1, pc.rho * pc.pi z * circleIntegral z u pc.pi * F (pc.tailPi z) =
      ∫ ζ in (0 : ℝ)..(pc.tailPi u), pc.rho * (ζ + (1 - pc.tailPi u)) * F ζ := by
  let a := pc.tailPi u
  have hF' : Continuous fun ζ ↦ pc.rho * (ζ + (1 - a)) * F ζ := by fun_prop
  trans ∫ z in u..1, pc.pi z * (pc.rho * (pc.tailPi z + (1 - a)) * F (pc.tailPi z))
  · rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
    refine setIntegral_congr_ae measurableSet_Ioc
      (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun z hne hz ↦ ?_)
    rw [pc.circleIntegral_pi_eq_tailPi ⟨hu.1.trans hz.1.le, hz.2⟩ hu]
    simp only [not_le.mpr (lt_of_le_of_ne hz.1.le (Ne.symm hne)), ↓reduceIte]; dsimp only [a]; ring
  change _ = ∫ ζ in (0 : ℝ)..a, pc.rho * (ζ + (1 - a)) * F ζ
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail hu one_mem_I01 hu.2 hF'.continuousOn,
    intervalIntegral.integral_same, ← pc.tailPi_def]

private lemma integral_zero_u_pi_mul_circleIntegral_comp (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * circleIntegral z u pc.pi * F (pc.tailPi z) =
      ∫ ζ in (pc.tailPi u)..1, pc.rho * (ζ - pc.tailPi u) * F ζ := by
  let a := pc.tailPi u
  have hF' : Continuous fun ζ ↦ pc.rho * (ζ - a) * F ζ := by fun_prop
  trans ∫ z in (0 : ℝ)..u, pc.pi z * (pc.rho * (pc.tailPi z - a) * F (pc.tailPi z))
  · refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hz; rw [pc.circleIntegral_pi_eq_tailPi ⟨hz.1, hz.2.trans hu.2⟩ hu]
    simp only [hz.2, ↓reduceIte]; dsimp only [a]; ring
  change _ = ∫ ζ in a..1, pc.rho * (ζ - a) * F ζ
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 hu hu.1 hF'.continuousOn,
    ← pc.tailPi_def, pc.hpi_int]

private lemma rho_pi_mul_circleIntegral_exp_tail_aux (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    ∫ z in u..1, pc.rho * pc.pi z * circleIntegral z u pc.pi *
        Real.exp (pc.rho * pc.tailPi z) =
      -((1 - pc.rho) / pc.rho) * Real.exp (pc.rho * pc.tailPi u) - pc.arrivalCDF u +
        1 / pc.rho := by
  have hρ := pc.rho_pos.ne'; let a := pc.tailPi u
  let F : ℝ → ℝ := fun ζ ↦ pc.rho * (ζ + (1 - a)) * Real.exp (pc.rho * ζ)
  let G : ℝ → ℝ := fun ζ ↦ (ζ + (1 - a) - 1 / pc.rho) * Real.exp (pc.rho * ζ)
  have hderiv : ∀ ζ : ℝ, HasDerivAt G (F ζ) ζ := fun ζ ↦
    (((((hasDerivAt_id ζ).add_const (1 - a)).sub_const (1 / pc.rho)).mul
      (((hasDerivAt_id ζ).const_mul pc.rho).exp))).congr_deriv (by
      dsimp only [F]; simp only [id_eq]; field_simp [hρ]; ring)
  rw [pc.integral_u_one_pi_mul_circleIntegral_comp hu (by fun_prop : Continuous fun ζ ↦
      Real.exp (pc.rho * ζ)), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hderiv ζ)
      ((by dsimp only [F]; fun_prop : Continuous F).intervalIntegrable _ _)]
  dsimp only [G, a]; rw [pc.tailPi_eq_sub_arrivalCDF hu]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add]; field_simp [hρ]; ring

private lemma integral_u_one_mul_circleDist {u : ℝ} (hu : u ∈ I01) {h H : ℝ → ℝ}
    (hh : BddMeas1 h) (hH : BddMeas1 H)
    (hinner : ∀ w ∈ I01, u ≤ w → ∫ z in u..w, h z = H u - H w) :
    ∫ z in u..1, h z * circleDist z u = H u - u * H 1 - ∫ w in u..1, H w := by
  have hh_int := intervalIntegrable_of_mem_Icc hu one_mem_I01 hh.intervalIntegrable
  have hH_int := intervalIntegrable_of_mem_Icc hu one_mem_I01 hH.intervalIntegrable
  have hsplit : ∫ z in u..1, h z * circleDist z u =
      (∫ z in u..1, u * h z) + ∫ z in u..1, h z * (∫ _w in z..1, (1 : ℝ)) := by
    rw [← intervalIntegral.integral_add (hh_int.const_mul u)
        (intervalIntegrable_mul_integral_right hu.2 intervalIntegrable_const hh_int),
      intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
    refine setIntegral_congr_ae measurableSet_Ioc
      (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun z hne hz ↦ ?_)
    rw [circleDist_of_lt (lt_of_le_of_ne hz.1.le (Ne.symm hne)), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]; ring
  have hfub := intervalIntegral_fubini_triangle hu.2
    (intervalIntegrable_const (c := (1 : ℝ)) (a := u) (b := 1)) hh_int
  have h1 : ∫ z in u..1, u * h z = u * (H u - H 1) := by
    rw [intervalIntegral.integral_const_mul, hinner 1 one_mem_I01 hu.2]
  have h2 : ∫ w in u..1, (1 : ℝ) * (∫ z in u..w, h z) = (1 - u) * H u - ∫ w in u..1, H w := by
    rw [intervalIntegral.integral_congr (fun w hw ↦ by
        rw [Set.uIcc_of_le hu.2] at hw; rw [one_mul, hinner w ⟨hu.1.trans hw.1, hw.2⟩ hw.1] :
        ∀ w ∈ Set.uIcc u 1, _ = H u - H w),
      intervalIntegral.integral_sub intervalIntegrable_const hH_int,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit, h1, ← hfub, h2]; ring

private lemma rho_pi_mul_circleDist_exp_tail_aux (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    ∫ z in u..1, pc.rho * pc.pi z * circleDist z u * Real.exp (pc.rho * pc.tailPi z) =
      Real.exp (pc.rho * pc.tailPi u) - u - ∫ z in u..1, Real.exp (pc.rho * pc.tailPi z) := by
  have heq := integral_u_one_mul_circleDist hu ((pc.bm1_pi.smul pc.rho).mul pc.bm1_expTail)
    pc.bm1_expTail fun w hw huw ↦ by
      rw [show (fun z ↦ pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)) =
          fun z ↦ pc.rho * (pc.pi z * Real.exp (pc.rho * pc.tailPi z)) by ext z; ring,
        intervalIntegral.integral_const_mul, pc.integral_pi_mul_exp_rho_tail hu hw huw]
      field_simp [pc.rho_pos.ne']
  rw [pc.tailPi_one, mul_zero, Real.exp_zero, mul_one] at heq
  simpa only [mul_right_comm _ (circleDist _ u)] using heq

private lemma ii_rho_pi (pc : PollingCircle) {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    {g k : ℝ → ℝ} (hg : BddMeas1 g) (hk : BddMeas1 k) :
    IntervalIntegrable (fun z ↦ pc.rho * pc.pi z * g z * k z) volume a b :=
  intervalIntegrable_of_mem_Icc ha hb (((pc.bm1_pi.smul pc.rho).mul hg).mul hk).intervalIntegrable

private lemma ci_serverDensity (pc : PollingCircle) {z u : ℝ} (hz : z ∈ I01) (hu : u ∈ I01) :
    circleIntegral z u pc.serverDensity =
      pc.rho * circleIntegral z u pc.pi + (1 - pc.rho) * circleDist z u := by
  rw [show pc.serverDensity = fun ν ↦ pc.rho * pc.pi ν + (1 - pc.rho) * (1 : ℝ) by
      ext ν; rw [pc.serverDensity_def]; ring,
    circleIntegral_add hz hu (pc.pi_intervalIntegrable.const_mul _)
      (intervalIntegrable_const.const_mul _),
    circleIntegral_smul, circleIntegral_smul, circleIntegral_const_one]

private lemma tailServerDensity_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    ∫ ν in u..1, pc.serverDensity ν = (1 - pc.rho) * (1 - u) + pc.rho * pc.tailPi u := by
  rw [show pc.serverDensity = fun ν ↦ pc.rho * pc.pi ν + (1 - pc.rho) by
      ext ν; rw [pc.serverDensity_def],
    intervalIntegral.integral_add
      ((intervalIntegrable_of_mem_Icc hu one_mem_I01 pc.pi_intervalIntegrable).const_mul _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, ← pc.tailPi_def, intervalIntegral.integral_const,
    smul_eq_mul]; ring

private lemma integral_fAlpha_ker (pc : PollingCircle) {a b u : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    (hab : a ≤ b) (hu : u ∈ I01) {K : ℝ → ℝ} (hK : BddMeas1 K) :
    ∫ z in a..b, pc.fAlpha z u * pc.meanService * K z =
      pc.α * (∫ z in a..b, pc.rho * pc.pi z * circleDist z u * K z) +
        (pc.α * pc.rho / (1 - pc.rho)) *
          (∫ z in a..b, pc.rho * pc.pi z * circleIntegral z u pc.pi * K z) := by
  have hi1 := pc.ii_rho_pi ha hb (bm1_circleDist_left u) hK
  have hi2 := pc.ii_rho_pi ha hb (pc.bm1_circleIntegral_pi_left hu) hK
  rw [intervalIntegral.integral_congr
      (g := fun z ↦ pc.α * (pc.rho * pc.pi z * circleDist z u * K z) +
        (pc.α * pc.rho / (1 - pc.rho)) *
          (pc.rho * pc.pi z * circleIntegral z u pc.pi * K z))
      fun z hz ↦ by
        rw [Set.uIcc_of_le hab] at hz
        rw [pc.fAlpha_def, pc.ci_serverDensity ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩ hu]
        have h1ρ := pc.one_sub_rho_pos.ne'; rw [pc.rho_def] at h1ρ ⊢; field_simp [h1ρ]; ring,
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integral_fBR_ker (pc : PollingCircle) {a b u : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    (hu : u ∈ I01) {K : ℝ → ℝ} (hK : BddMeas1 K) :
    ∫ z in a..b, pc.fBR z u * pc.meanService * K z =
      (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
          (∫ z in a..b, pc.rho * pc.pi z * K z) +
        (pc.rho * pc.pi u / pc.serverDensity u) *
          (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (∫ z in a..b, pc.rho * pc.pi z * circleIntegral z u pc.pi * K z) := by
  have hi1 := pc.ii_rho_pi ha hb (BddMeas1.const 1) hK
  have hi2 := pc.ii_rho_pi ha hb (pc.bm1_circleIntegral_pi_left hu) hK
  have hB := pc.meanService_pos.ne'; have h1ρ := pc.one_sub_rho_pos.ne'
  have hsd := (pc.serverDensity_pos hu).ne'
  rw [intervalIntegral.integral_congr (g := fun z ↦
        ((pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService))) *
          (pc.rho * pc.pi z * 1 * K z) + ((pc.rho * pc.pi u / pc.serverDensity u) *
          (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService))) *
          (pc.rho * pc.pi z * circleIntegral z u pc.pi * K z)) fun z _ ↦ by
      rw [pc.fBR_def, pc.rho_def]; field_simp [hB, h1ρ, hsd],
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [mul_one]

/-- Same-cycle integration of `fAlpha` against the tail exponential kernel on `[u, 1]`. -/
theorem integral_fAlpha_mul_exp_tail_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in u..1, pc.fAlpha z u * pc.meanService * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) =
      (pc.α / (1 - pc.rho)) * (∫ ν in u..1, pc.serverDensity ν) -
        pc.α * (∫ z in u..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) := by
  simp_rw [← pc.tailPi_def]
  rw [pc.integral_fAlpha_ker hu one_mem_I01 hu.2 hu pc.bm1_expTail,
    pc.rho_pi_mul_circleDist_exp_tail_aux hu, pc.rho_pi_mul_circleIntegral_exp_tail_aux hu,
    pc.tailServerDensity_eq hu, pc.tailPi_eq_sub_arrivalCDF hu]
  field_simp [pc.rho_pos.ne', pc.one_sub_rho_pos.ne']; ring

/-- Same-cycle integration of `fBR` against the tail exponential kernel on `[u, 1]`. -/
theorem integral_fBR_mul_exp_tail_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in u..1, pc.fBR z u * pc.meanService * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) =
      (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / pc.meanService) *
        (1 / 2 + (pc.rho / (1 - pc.rho)) * (∫ ν in u..1, pc.pi ν) -
          1 / 2 * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ))) := by
  have hI1 : ∫ z in u..1, pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z) =
      Real.exp (pc.rho * pc.tailPi u) - 1 := by
    rw [show (fun z ↦ pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)) =
        fun z ↦ pc.rho * (pc.pi z * Real.exp (pc.rho * pc.tailPi z)) by ext z; ring,
      intervalIntegral.integral_const_mul, pc.integral_pi_mul_exp_rho_tail hu one_mem_I01 hu.2,
      pc.tailPi_one, mul_zero, Real.exp_zero]
    field_simp [pc.rho_pos.ne']
  simp_rw [← pc.tailPi_def]
  rw [pc.integral_fBR_ker hu one_mem_I01 hu pc.bm1_expTail, hI1,
    pc.rho_pi_mul_circleIntegral_exp_tail_aux hu, pc.tailPi_eq_sub_arrivalCDF hu]
  field_simp [pc.rho_pos.ne', pc.one_sub_rho_pos.ne', pc.meanService_pos.ne',
    (pc.serverDensity_pos hu).ne']
  ring

/-- Circular tail-mass identity linking `circleIntegral z u pc.pi` and `∫ ξ in u..1, pc.pi ξ` on
`[0, 1]^2`. -/
theorem circleIntegral_pi_add_tailPi (pc : PollingCircle) {z u : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    circleIntegral z u pc.pi + (∫ ξ in u..1, pc.pi ξ) =
      if z ≤ u then ∫ ξ in z..1, pc.pi ξ else 1 + ∫ ξ in z..1, pc.pi ξ := by
  rw [pc.circleIntegral_pi_eq_tailPi hz hu, pc.tailPi_def, pc.tailPi_def]
  split_ifs <;> ring

private lemma nextCycle_rho_pi_aux (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    (∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)) +
        (∫ z in u..1, pc.rho * pc.pi z * nextCycleKer pc.rho (pc.tailPi z)) =
      nextCycleKer pc.rho (pc.tailPi u) - 1 := by
  have hρ : pc.rho ≠ 0 := pc.rho_pos.ne'
  have h1 : ∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z) =
      Real.exp pc.rho - Real.exp (pc.rho * pc.tailPi u) := by
    rw [show (fun z ↦ pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)) =
        fun z ↦ pc.rho * (pc.pi z * Real.exp (pc.rho * pc.tailPi z)) by ext z; ring,
      intervalIntegral.integral_const_mul, pc.integral_pi_mul_exp_rho_tail zero_mem_I01 hu hu.1,
      pc.tailPi_zero, mul_one]
    field_simp [hρ]
  have h2 : ∫ z in u..1, pc.rho * pc.pi z * nextCycleKer pc.rho (pc.tailPi z) =
      nextCycleKer pc.rho (pc.tailPi u) + Real.exp (pc.rho * pc.tailPi u) -
        Real.exp pc.rho - 1 := by
    rw [show (fun z ↦ pc.rho * pc.pi z * nextCycleKer pc.rho (pc.tailPi z)) =
        fun z ↦ pc.rho * (pc.pi z * nextCycleKer pc.rho (pc.tailPi z)) by ext z; ring,
      intervalIntegral.integral_const_mul,
      pc.integral_pi_mul_nextCycle_tail hu one_mem_I01 hu.2, pc.tailPi_one]
    dsimp only [nextCycleKer]; simp only [mul_zero, zero_add, Real.exp_zero]; field_simp [hρ]; ring
  rw [h1, h2]; ring

private lemma nextCycle_rho_pi_mul_circleDist_aux (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    (∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * circleDist z u * Real.exp (pc.rho * pc.tailPi z)) +
        (∫ z in u..1, pc.rho * pc.pi z * circleDist z u * nextCycleKer pc.rho (pc.tailPi z)) =
      nextCycleKer pc.rho (pc.tailPi u) + Real.exp (pc.rho * pc.tailPi u) - u -
        (∫ z in u..1, nextCycleKer pc.rho (pc.tailPi z)) -
        (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * pc.tailPi z)) := by
  have hρ := pc.rho_pos.ne'
  let h₁ : ℝ → ℝ := fun z ↦ pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)
  have hh₁ := intervalIntegrable_of_mem_Icc zero_mem_I01 hu
    ((pc.bm1_pi.smul pc.rho).mul pc.bm1_expTail).intervalIntegrable
  have hexp0 := intervalIntegrable_of_mem_Icc zero_mem_I01 hu pc.bm1_expTail.intervalIntegrable
  have hexp1 := intervalIntegrable_of_mem_Icc hu one_mem_I01 pc.bm1_expTail.intervalIntegrable
  have hnc1 := intervalIntegrable_of_mem_Icc hu one_mem_I01 pc.bm1_nextCycle.intervalIntegrable
  have hfub := intervalIntegral_fubini_triangle hu.1
    (intervalIntegrable_const (c := (1 : ℝ)) (a := 0) (b := u)) hh₁
  have hpart1 : ∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * circleDist z u *
        Real.exp (pc.rho * pc.tailPi z) =
      u * Real.exp pc.rho - ∫ w in (0 : ℝ)..u, Real.exp (pc.rho * pc.tailPi w) := by
    rw [intervalIntegral.integral_congr (g := fun z ↦ h₁ z * ∫ _w in z..u, (1 : ℝ)) fun z hz ↦ by
        rw [Set.uIcc_of_le hu.1] at hz; dsimp only [h₁]
        rw [circleDist_of_le hz.2, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring,
      ← hfub, intervalIntegral.integral_congr (g := fun w ↦
        Real.exp pc.rho - Real.exp (pc.rho * pc.tailPi w)) fun w hw ↦ by
        rw [Set.uIcc_of_le hu.1] at hw; dsimp only [h₁]
        rw [one_mul, show (fun z ↦ pc.rho * pc.pi z * Real.exp (pc.rho * pc.tailPi z)) =
            fun z ↦ pc.rho * (pc.pi z * Real.exp (pc.rho * pc.tailPi z)) by ext z; ring,
          intervalIntegral.integral_const_mul,
          pc.integral_pi_mul_exp_rho_tail zero_mem_I01 ⟨hw.1, hw.2.trans hu.2⟩ hw.1,
          pc.tailPi_zero, mul_one]; field_simp [hρ],
      intervalIntegral.integral_sub intervalIntegrable_const hexp0,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpart2 := integral_u_one_mul_circleDist hu ((pc.bm1_pi.smul pc.rho).mul pc.bm1_nextCycle)
    (pc.bm1_nextCycle.add pc.bm1_expTail) fun w hw huw ↦ by
      rw [show (fun z ↦ pc.rho * pc.pi z * nextCycleKer pc.rho (pc.tailPi z)) =
          fun z ↦ pc.rho * (pc.pi z * nextCycleKer pc.rho (pc.tailPi z)) by ext z; ring,
        intervalIntegral.integral_const_mul, pc.integral_pi_mul_nextCycle_tail hu hw huw]
      field_simp [hρ]
  simp_rw [mul_right_comm _ (nextCycleKer _ _) (circleDist _ u), pc.tailPi_one] at hpart2
  have hnc0 : nextCycleKer pc.rho 0 = Real.exp pc.rho := by dsimp only [nextCycleKer]; simp
  have := intervalIntegral.integral_add hnc1 hexp1
  have := intervalIntegral.integral_add_adjacent_intervals hexp0 hexp1
  rw [hpart1, hpart2, hnc0, mul_zero, Real.exp_zero]; linarith

private lemma nextCycle_rho_pi_mul_circleIntegral_aux (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    (∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * circleIntegral z u pc.pi *
          Real.exp (pc.rho * pc.tailPi z)) +
        (∫ z in u..1, pc.rho * pc.pi z * circleIntegral z u pc.pi *
          nextCycleKer pc.rho (pc.tailPi z)) =
      -((1 - pc.rho) / pc.rho) * Real.exp (pc.rho * pc.tailPi u) -
        ((1 - pc.rho) / pc.rho) * Real.exp (pc.rho * pc.tailPi u + pc.rho) +
        (1 - pc.rho) * pc.tailPi u * Real.exp (pc.rho * pc.tailPi u) +
        2 / pc.rho - pc.arrivalCDF u := by
  have hρ := pc.rho_pos.ne'; let a := pc.tailPi u
  let F₁ : ℝ → ℝ := fun ζ ↦ pc.rho * (ζ - a) * Real.exp (pc.rho * ζ)
  let G₁ : ℝ → ℝ := fun ζ ↦ (ζ - a - 1 / pc.rho) * Real.exp (pc.rho * ζ)
  have hd₁ : ∀ ζ : ℝ, HasDerivAt G₁ (F₁ ζ) ζ := fun ζ ↦
    ((((hasDerivAt_id ζ).sub_const a).sub_const (1 / pc.rho)).mul
      (((hasDerivAt_id ζ).const_mul pc.rho).exp)).congr_deriv (by
      dsimp only [F₁]; simp only [id_eq]; field_simp [hρ]; ring)
  have hp1 : ∫ z in (0 : ℝ)..u, pc.rho * pc.pi z * circleIntegral z u pc.pi *
        Real.exp (pc.rho * pc.tailPi z) = G₁ 1 - G₁ a := by
    rw [pc.integral_zero_u_pi_mul_circleIntegral_comp hu (by fun_prop : Continuous fun ζ ↦
        Real.exp (pc.rho * ζ)), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hd₁ ζ)
        ((by dsimp only [F₁]; fun_prop : Continuous F₁).intervalIntegrable _ _)]
  let F₂ : ℝ → ℝ := fun ζ ↦ pc.rho * (ζ + (1 - a)) * nextCycleKer pc.rho ζ
  let G₂ : ℝ → ℝ := fun ζ ↦
    Real.exp pc.rho * (ζ + (1 - a) - 1 / pc.rho) * Real.exp (pc.rho * ζ) -
      (pc.rho * ζ ^ 2 + (pc.rho * (1 - a) - 2) * ζ + (2 / pc.rho - (1 - a))) *
        Real.exp (pc.rho * ζ)
  have hd₂ : ∀ ζ : ℝ, HasDerivAt G₂ (F₂ ζ) ζ := fun ζ ↦ by
    have ha1 := ((hasDerivAt_id ζ).add_const (1 - a)).sub_const (1 / pc.rho)
    have hexp := ((hasDerivAt_id ζ).const_mul pc.rho).exp
    have hp : HasDerivAt (fun x ↦ pc.rho * x ^ 2 + (pc.rho * (1 - a) - 2) * x +
          (2 / pc.rho - (1 - a))) (pc.rho * (2 * ζ) + (pc.rho * (1 - a) - 2)) ζ := by
      simpa using (((hasDerivAt_pow 2 ζ).const_mul pc.rho).add
        ((hasDerivAt_id ζ).const_mul (pc.rho * (1 - a) - 2))).add_const (2 / pc.rho - (1 - a))
    refine ((((ha1.const_mul (Real.exp pc.rho)).mul hexp).sub (hp.mul hexp))).congr_deriv ?_
    dsimp only [F₂, nextCycleKer]; simp only [id_eq, Real.exp_add]; field_simp [hρ]; ring
  have hF₂_c : Continuous F₂ := by dsimp only [F₂, nextCycleKer]; fun_prop
  have hp2 : ∫ z in u..1, pc.rho * pc.pi z * circleIntegral z u pc.pi *
        nextCycleKer pc.rho (pc.tailPi z) = G₂ a - G₂ 0 := by
    rw [pc.integral_u_one_pi_mul_circleIntegral_comp hu (by unfold nextCycleKer; fun_prop),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hd₂ ζ)
        (hF₂_c.intervalIntegrable _ _)]
  rw [hp1, hp2]; dsimp only [G₁, G₂, a]
  rw [show Real.exp (pc.rho * pc.tailPi u + pc.rho) =
      Real.exp pc.rho * Real.exp (pc.rho * pc.tailPi u) by rw [Real.exp_add, mul_comm],
    pc.tailPi_eq_sub_arrivalCDF hu]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.exp_zero, mul_one]; field_simp [hρ]; ring

/-- Next-cycle integration of `fAlpha` against the tail and next-cycle kernels on `[0, u]` and
`[u, 1]`. -/
theorem integral_nextCycle_fAlpha_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..u, pc.fAlpha z u * pc.meanService *
          Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
        (∫ z in u..1, pc.fAlpha z u * pc.meanService *
          (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) + pc.rho) -
            pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) =
      pc.α / (1 - pc.rho) + (pc.α / (1 - pc.rho)) * (∫ ν in u..1, pc.serverDensity ν) -
        pc.α * (∫ z in u..1, (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) + pc.rho) -
          pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) -
        pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) := by
  simp_rw [← pc.tailPi_def, ← nextCycleKer_def]
  rw [pc.integral_fAlpha_ker zero_mem_I01 hu hu.1 hu pc.bm1_expTail,
    pc.integral_fAlpha_ker hu one_mem_I01 hu.2 hu pc.bm1_nextCycle,
    add_add_add_comm, ← mul_add, ← mul_add,
    pc.nextCycle_rho_pi_mul_circleDist_aux hu, pc.nextCycle_rho_pi_mul_circleIntegral_aux hu,
    pc.tailServerDensity_eq hu, pc.tailPi_eq_sub_arrivalCDF hu]
  dsimp only [nextCycleKer]
  field_simp [pc.rho_pos.ne', pc.one_sub_rho_pos.ne']; ring

/-- Next-cycle integration of `fBR` against the tail and next-cycle kernels on `[0, u]` and
`[u, 1]`. -/
theorem integral_nextCycle_fBR_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..u, pc.fBR z u * pc.meanService *
          Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ))) +
        (∫ z in u..1, pc.fBR z u * pc.meanService *
          (Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ) + pc.rho) -
            pc.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)))) =
      (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / pc.meanService) *
        (1 / 2 + 1 / (1 - pc.rho) + (pc.rho / (1 - pc.rho)) * (∫ ν in u..1, pc.pi ν) -
          Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) -
          1 / 2 * (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ) + pc.rho) -
            pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)))) := by
  simp_rw [← pc.tailPi_def, ← nextCycleKer_def]
  rw [pc.integral_fBR_ker zero_mem_I01 hu hu pc.bm1_expTail,
    pc.integral_fBR_ker hu one_mem_I01 hu pc.bm1_nextCycle,
    add_add_add_comm, ← mul_add, ← mul_add,
    pc.nextCycle_rho_pi_aux hu, pc.nextCycle_rho_pi_mul_circleIntegral_aux hu,
    pc.tailPi_eq_sub_arrivalCDF hu]
  dsimp only [nextCycleKer]
  field_simp [pc.rho_pos.ne', pc.one_sub_rho_pos.ne', pc.meanService_pos.ne',
    (pc.serverDensity_pos hu).ne']
  ring

end AppendixBIntegrals

section Deconditioning

private lemma circleIntegral_pi_mem_I01 (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ I01) (hx : x ∈ I01) : circleIntegral u x pc.pi ∈ I01 :=
  ⟨circleIntegral_nonneg hu hx pc.hpi_nonneg,
    (circleIntegral_le_integral_zero_one hu hx pc.pi_intervalIntegrable
      pc.hpi_nonneg).trans_eq pc.hpi_int⟩

private lemma bm1_circleIntegral_pi_right (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun x ↦ circleIntegral u x pc.pi) :=
  (((BddMeas1.const (pc.tailPi u)).sub pc.bm1_tailPi).ite (P := fun x ↦ u ≤ x)
    (measurableSet_le measurable_const measurable_id)
    ((BddMeas1.const (1 + pc.tailPi u)).sub pc.bm1_tailPi)).congr_Icc
    fun _ hx ↦ (pc.circleIntegral_pi_eq_tailPi hu hx).symm

private lemma continuousOn_pgfK (pc : PollingCircle) : ContinuousOn pc.pgfK I01 :=
  fun _ hx ↦ (pc.hasDerivWithinAt_pgfK hx).continuousWithinAt

private lemma bm1_pgfKDeriv_circ (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun x ↦ pc.pgfKDeriv (circleIntegral u x pc.pi)) :=
  bm1_comp_continuousOn (pc.bm1_circleIntegral_pi_right hu)
    (fun _ hx ↦ pc.circleIntegral_pi_mem_I01 hu hx) pc.continuousOn_pgfKDeriv

private lemma bm1_pgfKDeriv2_circ (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun x ↦ pc.pgfKDeriv2 (circleIntegral u x pc.pi)) :=
  bm1_comp_continuousOn (pc.bm1_circleIntegral_pi_right hu)
    (fun _ hx ↦ pc.circleIntegral_pi_mem_I01 hu hx) pc.continuousOn_pgfKDeriv2

private lemma bm1_prod_slice {K : ℝ → ℝ → ℝ}
    (hm : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)))
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |K z u| ≤ C) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun z ↦ K z u) :=
  let ⟨C, hC0, hC⟩ := hbd
  ⟨(show I01.indicator (fun z ↦ K z u) = fun z ↦
      (I01 ×ˢ I01).indicator (Function.uncurry K) (z, u) from funext fun z ↦ by
      by_cases hz : z ∈ I01
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mk_mem_prod hz hu)]; rfl
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h ↦ hz (Set.mem_prod.mp h).1]) ▸
    hm.comp (measurable_id.prodMk measurable_const), C, hC0, fun z hz ↦ hC z hz u hu⟩

private lemma bm1_slice_core {K : ℝ → ℝ → ℝ}
    (hm : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)))
    {P : ℝ → ℝ → Prop} [DecidableRel P] (hPm : MeasurableSet {p : ℝ × ℝ | P p.1 p.2})
    {C : ℝ} (hC0 : 0 ≤ C) {I : ℝ → ℝ}
    (hI : ∀ u ∈ I01, (∫ z, (if P u z then
        (I01 ×ˢ I01).indicator (Function.uncurry K) (z, u) else 0) ∂(volume.restrict I01)) = I u)
    (hbd : ∀ u ∈ I01, |I u| ≤ C) : BddMeas1 I := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    if P p.1 p.2 then (I01 ×ˢ I01).indicator (Function.uncurry K) (p.2, p.1) else 0
  have hGm : Measurable G :=
    (hm.comp (measurable_snd.prodMk measurable_fst)).ite hPm measurable_const
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp⟩
  exact (⟨(hGm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict I01)).measurable.indicator measurableSet_Icc,
    C, hC0, fun u hu ↦ hI u hu ▸ hbd u hu⟩ : BddMeas1 (fun u ↦
      ∫ z, G (u, z) ∂(volume.restrict I01))).congr_Icc hI

private lemma bm1_slice_sub {K : ℝ → ℝ → ℝ}
    (hm : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)))
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |K z u| ≤ C)
    {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha01 : ∀ u ∈ I01, a u ∈ I01) (hb01 : ∀ u ∈ I01, b u ∈ I01) (hab : ∀ u ∈ I01, a u ≤ b u) :
    BddMeas1 (fun u ↦ ∫ z in a u..b u, K z u) :=
  let ⟨C, hC0, hC⟩ := hbd
  bm1_slice_core (P := fun u z ↦ a u ≤ z ∧ z ≤ b u) hm
    ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))) hC0
    (fun u hu ↦ by
      rw [← integral_Icc_eq_interval (hab u hu), show (fun z ↦ if a u ≤ z ∧ z ≤ b u then
          (I01 ×ˢ I01).indicator (Function.uncurry K) (z, u) else 0) =
          (Set.Icc (a u) (b u)).indicator
          (fun z ↦ (I01 ×ˢ I01).indicator (Function.uncurry K) (z, u)) from
          funext fun z ↦ by by_cases h : a u ≤ z ∧ z ≤ b u <;> simp [h],
        setIntegral_indicator measurableSet_Icc, show I01 ∩ Set.Icc (a u) (b u) =
          Set.Icc (a u) (b u) from Set.inter_eq_right.mpr fun z hz ↦
          ⟨(ha01 u hu).1.trans hz.1, hz.2.trans (hb01 u hu).2⟩]
      exact setIntegral_congr_fun measurableSet_Icc fun z hz ↦ by
        rw [Set.indicator_of_mem (Set.mk_mem_prod
          (show z ∈ I01 from ⟨(ha01 u hu).1.trans hz.1, hz.2.trans (hb01 u hu).2⟩) hu)]; rfl)
    fun u hu ↦ (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_of_norm_le (hab u hu)
      (ae_of_all _ fun z hz ↦ (Real.norm_eq_abs _).trans_le
        (hC z ⟨(ha01 u hu).1.trans hz.1.le, hz.2.trans (hb01 u hu).2⟩ u hu))
      intervalIntegrable_const).trans (by rw [intervalIntegral.integral_const, smul_eq_mul]
                                          nlinarith [(ha01 u hu).1, (hb01 u hu).2])

private lemma bm1_slice_u_one {K : ℝ → ℝ → ℝ}
    (hm : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)))
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |K z u| ≤ C) :
    BddMeas1 (fun u ↦ ∫ z in u..1, K z u) :=
  bm1_slice_sub hm hbd measurable_id measurable_const
    (fun _ hu ↦ hu) (fun _ _ ↦ one_mem_I01) fun _ hu ↦ hu.2

private lemma bm1_slice_zero_u {K : ℝ → ℝ → ℝ}
    (hm : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)))
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |K z u| ≤ C) :
    BddMeas1 (fun u ↦ ∫ z in (0 : ℝ)..u, K z u) :=
  bm1_slice_sub hm hbd measurable_const measurable_id
    (fun _ _ ↦ zero_mem_I01) (fun _ hu ↦ hu) fun _ hu ↦ hu.1

private lemma bm1_integral_u_one {g : ℝ → ℝ} (hg : BddMeas1 g) :
    BddMeas1 (fun u ↦ ∫ z in u..1, g z) :=
  let ⟨C, h0, hC⟩ := hg.bdd
  bm1_slice_u_one ((show (I01 ×ˢ I01).indicator (Function.uncurry fun z (_ : ℝ) ↦ g z) =
      (I01 ×ˢ I01).indicator (fun p ↦ I01.indicator g p.1) from
    Set.indicator_congr fun _ hp ↦ (Set.indicator_of_mem hp.1 g).symm) ▸
    (hg.meas.comp measurable_fst).indicator (measurableSet_Icc.prod measurableSet_Icc))
    ⟨C, h0, fun z hz _ _ ↦ hC z hz⟩

private lemma integral_pi_mul_comp_circ_u_one (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    ∫ x in u..1, pc.pi x * F (circleIntegral u x pc.pi) = ∫ w in (0 : ℝ)..(pc.tailPi u), F w := by
  rw [← circleIntegral_of_le hu.2,
    pc.circleIntegral_pi_mul_comp_circleIntegral_left hu one_mem_I01 hF,
    circleIntegral_of_le hu.2, ← pc.tailPi_def]

private lemma integral_pi_mul_comp_circ_zero_u (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    ∫ x in (0 : ℝ)..u, pc.pi x * F (circleIntegral u x pc.pi) = ∫ w in (pc.tailPi u)..1, F w := by
  have hg := (pc.bm1_pi.mul (bm1_comp_continuousOn (pc.bm1_circleIntegral_pi_right hu)
    (fun _ hx ↦ pc.circleIntegral_pi_mem_I01 hu hx) hF)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hu hg)
    (intervalIntegrable_of_mem_Icc hu one_mem_I01 hg)
  have := integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
    pc.hpi_int hF
  have hF_int : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable_of_Icc zero_le_one
  have := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc zero_mem_I01 ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩ hF_int)
    (intervalIntegrable_of_mem_Icc ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩ one_mem_I01 hF_int)
  rw [pc.integral_pi_mul_comp_circ_u_one hu hF] at hsplit; linarith

private lemma integral_tailPi_to_one (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F F' : ℝ → ℝ} (hFc : ContinuousOn F I01) (hF'c : ContinuousOn F' I01)
    (hd : ∀ t ∈ Set.Ioo (pc.tailPi u) 1, HasDerivAt F (F' t) t) :
    ∫ x in (0 : ℝ)..u, pc.pi x * F' (circleIntegral u x pc.pi) = F 1 - F (pc.tailPi u) := by
  have ha : pc.tailPi u ∈ I01 := ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩
  rw [pc.integral_pi_mul_comp_circ_zero_u hu hF'c,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2
      (hFc.mono (Set.Icc_subset_Icc_left ha.1)) hd
      ((hF'c.mono (Set.Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2)]

private lemma integral_pi_mul_pgfKDeriv_circleIntegral_u_one (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ I01) :
    ∫ x in u..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) = pc.pgfK (pc.tailPi u) := by
  have ha : pc.tailPi u ∈ I01 := ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩
  rw [pc.integral_pi_mul_comp_circ_u_one hu pc.continuousOn_pgfKDeriv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1
      (pc.continuousOn_pgfK.mono (Set.Icc_subset_Icc_right ha.2))
      (fun _ ht ↦ pc.hasDerivAt_pgfK ⟨by linarith [ht.1], ht.2.trans_le ha.2⟩)
      ((pc.continuousOn_pgfKDeriv.mono (Set.Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc
        ha.1), pc.pgfK_zero, sub_zero]

private lemma integral_pi_mul_pgfKDeriv_circleIntegral_zero_u (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ I01) :
    ∫ x in (0 : ℝ)..u, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) =
      1 - pc.pgfK (pc.tailPi u) := by
  simpa only [pc.pgfK_one] using pc.integral_tailPi_to_one hu pc.continuousOn_pgfK
    pc.continuousOn_pgfKDeriv fun _ ht ↦
      pc.hasDerivAt_pgfK ⟨by linarith [pc.tailPi_nonneg hu, ht.1], ht.2⟩

private lemma integral_pi_mul_pgfKDeriv2_circleIntegral_zero_u (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ I01) :
    ∫ x in (0 : ℝ)..u, pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) =
      pc.meanBatch - pc.pgfKDeriv (pc.tailPi u) := by
  simpa only [pc.pgfKDeriv_one] using pc.integral_tailPi_to_one hu pc.continuousOn_pgfKDeriv
    pc.continuousOn_pgfKDeriv2 fun _ ht ↦
      pc.hasDerivAt_pgfKDeriv ⟨by linarith [pc.tailPi_nonneg hu, ht.1], ht.2⟩

private lemma hasDerivAt_pgfKDeriv_sub_exp (pc : PollingCircle) {a s ζ : ℝ}
    (hsζ : s - ζ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ -(1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (s - t) *
        (Real.exp (pc.rho * a) - Real.exp (pc.rho * t)))
      (pc.pgfKDeriv (s - ζ) * (pc.meanService * Real.exp (pc.rho * ζ)) +
        pc.pgfKDeriv2 (s - ζ) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * a) - Real.exp (pc.rho * ζ))) ζ := by
  have hd_k : HasDerivAt (fun t ↦ pc.pgfKDeriv (s - t)) (-pc.pgfKDeriv2 (s - ζ)) ζ :=
    ((pc.hasDerivAt_pgfKDeriv hsζ).comp ζ
      ((hasDerivAt_const ζ s).sub (hasDerivAt_id ζ))).congr_deriv (by ring)
  have hd_e : HasDerivAt (fun t ↦ Real.exp (pc.rho * a) - Real.exp (pc.rho * t))
      (-(pc.rho * Real.exp (pc.rho * ζ))) ζ :=
    ((hasDerivAt_const ζ (Real.exp (pc.rho * a))).sub
      (((hasDerivAt_id ζ).const_mul pc.rho).exp)).congr_deriv (by simp only [id_eq]; ring)
  refine ((hd_k.const_mul (-(1 / (pc.lam * pc.meanBatch)))).mul hd_e).congr_deriv ?_
  rw [pc.rho_def]; field_simp [pc.hlam.ne', pc.meanBatch_pos.ne']; ring

private noncomputable def pgfKDerivExpKer (pc : PollingCircle) (a s ζ : ℝ) : ℝ :=
  pc.pgfKDeriv (max 0 (min 1 (s - ζ))) * (pc.meanService * Real.exp (pc.rho * ζ)) +
    pc.pgfKDeriv2 (max 0 (min 1 (s - ζ))) * (1 / (pc.lam * pc.meanBatch)) *
      (Real.exp (pc.rho * a) - Real.exp (pc.rho * ζ))

private lemma continuousOn_pgfKDerivExpKer (pc : PollingCircle) (a s : ℝ) :
    ContinuousOn (pc.pgfKDerivExpKer a s) I01 := by
  have hcl : Continuous fun ζ : ℝ ↦ max (0 : ℝ) (min 1 (s - ζ)) := by fun_prop
  have hm : ∀ ζ ∈ I01, max (0 : ℝ) (min 1 (s - ζ)) ∈ I01 :=
    fun _ _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  unfold pgfKDerivExpKer
  exact ((pc.continuousOn_pgfKDeriv.comp hcl.continuousOn hm).mul
      (Continuous.continuousOn (by fun_prop))).add
    (((pc.continuousOn_pgfKDeriv2.comp hcl.continuousOn hm).mul continuousOn_const).mul
      (Continuous.continuousOn (by fun_prop)))

private lemma integral_pgfKDerivExpKer_eq (pc : PollingCircle) {a s lo hi : ℝ}
    (hle : lo ≤ hi) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hs : ∀ ζ ∈ Set.Icc lo hi, s - ζ ∈ I01) :
    ∫ ζ in lo..hi, pc.pgfKDerivExpKer a s ζ =
      -(1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (s - hi) *
          (Real.exp (pc.rho * a) - Real.exp (pc.rho * hi)) -
        (-(1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (s - lo) *
          (Real.exp (pc.rho * a) - Real.exp (pc.rho * lo))) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    ((continuousOn_const.mul (pc.continuousOn_pgfKDeriv.comp
        (Continuous.continuousOn (by fun_prop : Continuous fun ζ : ℝ ↦ s - ζ)) hs)).mul
      (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (pc.rho * a) - Real.exp (pc.rho * t))))
    (fun ζ hζ ↦ by
      have hs0 := hs ζ ⟨hζ.1.le, hζ.2.le⟩
      have hlo := hs lo ⟨le_rfl, hle⟩; have hhi := hs hi ⟨hle, le_rfl⟩
      refine (pc.hasDerivAt_pgfKDeriv_sub_exp (a := a)
        ⟨by linarith [hζ.2, hhi.1], by linarith [hζ.1, hlo.2]⟩).congr_deriv ?_
      dsimp only [pgfKDerivExpKer]; rw [min_eq_right hs0.2, max_eq_right hs0.1])
    (((pc.continuousOn_pgfKDerivExpKer a s).mono
      (Set.Icc_subset_Icc h0 h1)).intervalIntegrable_of_Icc hle)

private lemma integral_i_add_ii_u1 (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    ∫ x in u..1, pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
            (pc.meanService * Real.exp (pc.rho * pc.tailPi x)) +
          pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
            (Real.exp (pc.rho * pc.tailPi u) - Real.exp (pc.rho * pc.tailPi x))) =
      (1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (pc.tailPi u) *
        (Real.exp (pc.rho * pc.tailPi u) - 1) := by
  let a := pc.tailPi u; have ha : a ∈ I01 := ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩
  rw [intervalIntegral.integral_congr (g := fun x ↦ pc.pi x * pc.pgfKDerivExpKer a a (pc.tailPi x))
      fun x hx ↦ by
        rw [Set.uIcc_of_le hu.2] at hx; have hx01 : x ∈ I01 := ⟨hu.1.trans hx.1, hx.2⟩
        have hci : circleIntegral u x pc.pi = a - pc.tailPi x := by
          rw [pc.circleIntegral_pi_eq_tailPi hu hx01]; simp only [hx.1, ↓reduceIte]; rfl
        have hm := hci ▸ pc.circleIntegral_pi_mem_I01 hu hx01
        dsimp only [pgfKDerivExpKer]; rw [hci, min_eq_right hm.2, max_eq_right hm.1]]
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail hu one_mem_I01 hu.2
      (pc.continuousOn_pgfKDerivExpKer a a)]
  simp_rw [← pc.tailPi_def]
  rw [pc.tailPi_one, pc.integral_pgfKDerivExpKer_eq ha.1 le_rfl ha.2
      fun _ hζ ↦ ⟨by linarith [hζ.2], by linarith [hζ.1, ha.2]⟩]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; dsimp only [a]; ring

private lemma integral_i_add_ii_0u (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    ∫ x in (0 : ℝ)..u, pc.pi x *
        (pc.pgfKDeriv (circleIntegral u x pc.pi) *
            (pc.meanService * Real.exp (pc.rho * pc.tailPi x)) +
          pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
            (Real.exp (pc.rho * pc.tailPi u) - Real.exp (pc.rho * pc.tailPi x))) =
      (1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (pc.tailPi u) *
        (Real.exp pc.rho - Real.exp (pc.rho * pc.tailPi u)) := by
  let a := pc.tailPi u; have ha : a ∈ I01 := ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩
  trans ∫ x in (0 : ℝ)..u, pc.pi x * pc.pgfKDerivExpKer a (1 + a) (pc.tailPi x)
  · rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
    refine setIntegral_congr_ae measurableSet_Ioc
      (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton u)) fun x hne hx ↦ ?_)
    have hx01 : x ∈ I01 := ⟨hx.1.le, hx.2.trans hu.2⟩
    have hci : circleIntegral u x pc.pi = 1 + a - pc.tailPi x := by
      rw [pc.circleIntegral_pi_eq_tailPi hu hx01]
      simp only [not_le.mpr (lt_of_le_of_ne hx.2 hne), ↓reduceIte]; rfl
    have hm := hci ▸ pc.circleIntegral_pi_mem_I01 hu hx01
    dsimp only [pgfKDerivExpKer]; rw [hci, min_eq_right hm.2, max_eq_right hm.1]
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 hu hu.1
    (pc.continuousOn_pgfKDerivExpKer a (1 + a))]
  simp_rw [← pc.tailPi_def]; rw [pc.tailPi_zero, pc.integral_pgfKDerivExpKer_eq ha.2 ha.1 le_rfl
    fun _ hζ ↦ ⟨by linarith [hζ.2, ha.1], by linarith [hζ.1]⟩]
  simp only [add_sub_cancel_left, sub_self, mul_zero, mul_one]; dsimp only [a]; ring

private lemma integral_self_mul_tail_eq_half {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    ∫ u in (0 : ℝ)..1, g u * (∫ ν in u..1, g ν) = 1 / 2 := by
  have hfub := intervalIntegral_fubini_triangle zero_le_one hg hg
  have hlhs : ∫ u in (0 : ℝ)..1, g u * (∫ z in (0 : ℝ)..u, g z) =
      ∫ u in (0 : ℝ)..1, (g u - g u * (∫ z in u..1, g z)) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc zero_mem_I01 hu hg)
        (intervalIntegrable_of_mem_Icc hu one_mem_I01 hg)
      rw [show ∫ z in (0 : ℝ)..u, g z = 1 - ∫ z in u..1, g z by linarith]; ring
  rw [hlhs, intervalIntegral.integral_sub hg
      (intervalIntegrable_mul_integral_right zero_le_one hg hg),
    hg1] at hfub; linarith

private lemma integral_pi_mul_one_sub_pgfK_tailPi (pc : PollingCircle) :
    ∫ u in (0 : ℝ)..1, pc.pi u * (1 - pc.pgfK (pc.tailPi u)) = pc.batchRatioMean := by
  have hF : ContinuousOn (fun ω ↦ 1 - pc.pgfK ω) I01 :=
    continuousOn_const.sub pc.continuousOn_pgfK
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 one_mem_I01 zero_le_one hF]
  simp_rw [← pc.tailPi_def]
  rw [pc.tailPi_one, pc.tailPi_zero, pc.integral_one_sub_pgfK_eq_batchRatioMean]

private lemma integral_pi_mul_exp_tail_one_sub_pgfK (pc : PollingCircle) :
    ∫ u in (0 : ℝ)..1, pc.pi u * (Real.exp (pc.rho * pc.tailPi u) * (1 - pc.pgfK (pc.tailPi u))) =
      ∫ ω in (0 : ℝ)..1, Real.exp (pc.rho * ω) * (1 - pc.pgfK ω) := by
  have hF : ContinuousOn (fun ω ↦ Real.exp (pc.rho * ω) * (1 - pc.pgfK ω)) I01 :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.sub pc.continuousOn_pgfK)
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 one_mem_I01 zero_le_one hF]
  simp_rw [← pc.tailPi_def]
  rw [pc.tailPi_one, pc.tailPi_zero]

end Deconditioning

section MainTheorem

private lemma bm2_of_inCPi (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) :
    Measurable ((I01 ×ˢ I01).indicator (Function.uncurry f)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |f z u| ≤ C := by
  obtain ⟨hm, hnn, C, hC0, hbd⟩ := (inCPi_iff pc f).mp hf
  obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  refine ⟨hm, C * M, mul_nonneg hC0 hM0, fun z hz u hu ↦ ?_⟩
  rw [abs_of_nonneg (hnn z hz u hu)]
  exact (hbd z hz u hu).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM z hz)) hC0)

private lemma bm2_f_mul (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f)
    {g : ℝ → ℝ} (hg : BddMeas1 g) :
    Measurable ((I01 ×ˢ I01).indicator (Function.uncurry fun z u ↦ f z u * pc.meanService * g z)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ I01, ∀ u ∈ I01, |f z u * pc.meanService * g z| ≤ C := by
  obtain ⟨hmf, Cf, hCf0, hCf⟩ := pc.bm2_of_inCPi hf; obtain ⟨Cg, hCg0, hCg⟩ := hg.bdd
  refine ⟨(show (I01 ×ˢ I01).indicator (Function.uncurry fun z u ↦ f z u * pc.meanService * g z) =
      fun p ↦ (I01 ×ˢ I01).indicator (Function.uncurry f) p *
        (pc.meanService * I01.indicator g p.1) from funext fun p ↦ by
      by_cases hp : p ∈ I01 ×ˢ I01
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp.1]
        dsimp [Function.uncurry]; ring
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul]) ▸
      hmf.mul (measurable_const.mul (hg.meas.comp measurable_fst)),
    Cf * (pc.meanService * Cg), mul_nonneg hCf0 (mul_nonneg pc.meanService_pos.le hCg0),
    fun z hz u hu ↦ by
      rw [abs_mul, abs_mul, abs_of_pos pc.meanService_pos, mul_assoc]
      exact mul_le_mul (hCf z hz u hu) (mul_le_mul_of_nonneg_left (hCg z hz)
        pc.meanService_pos.le) (mul_nonneg pc.meanService_pos.le (abs_nonneg _)) hCf0⟩

private lemma bm1_pgf_main (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun x ↦ pc.pi x *
      (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService * Real.exp (pc.rho * pc.tailPi x)) +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
          (Real.exp (pc.rho * pc.tailPi u) - Real.exp (pc.rho * pc.tailPi x)))) :=
  (pc.bm1_pi.mul (((pc.bm1_pgfKDeriv_circ hu).mul (pc.bm1_expTail.smul pc.meanService)).add
    (((pc.bm1_pgfKDeriv2_circ hu).smul (1 / (pc.lam * pc.meanBatch))).mul
      ((BddMeas1.const (Real.exp (pc.rho * pc.tailPi u))).sub pc.bm1_expTail)))).congr_Icc
    fun _ _ ↦ by ring

private lemma integral_fSolution_mul (pc : PollingCircle) {a b u : ℝ} (ha : a ∈ I01)
    (hb : b ∈ I01) (hu : u ∈ I01) {g : ℝ → ℝ} (hg : BddMeas1 g) :
    ∫ z in a..b, pc.meanService * pc.fSolution z u * g z =
      (∫ z in a..b, pc.fAlpha z u * pc.meanService * g z) +
        (∫ z in a..b, pc.fBR z u * pc.meanService * g z) +
        (∫ z in a..b, pc.fKSolution z u * pc.meanService * g z) := by
  have ii : ∀ {f}, InCPi pc f → IntervalIntegrable (fun z ↦ f z u * pc.meanService * g z)
      volume a b := fun hf ↦ let h := pc.bm2_f_mul hf hg
    intervalIntegrable_of_mem_Icc ha hb (bm1_prod_slice h.1 h.2 hu).intervalIntegrable
  trans ∫ z in a..b, (pc.fAlpha z u * pc.meanService * g z +
      pc.fBR z u * pc.meanService * g z) + pc.fKSolution z u * pc.meanService * g z
  · exact intervalIntegral.integral_congr fun z _ ↦ by rw [pc.fSolution_def]; ring
  · rw [intervalIntegral.integral_add ((ii pc.inCPi_fAlpha).add (ii pc.inCPi_fBR))
      (ii pc.inCPi_fKSolution), intervalIntegral.integral_add (ii pc.inCPi_fAlpha)
      (ii pc.inCPi_fBR)]

private noncomputable def rhsU1 (pc : PollingCircle) (u : ℝ) : ℝ :=
  (1 / (pc.lam * pc.meanBatch)) * pc.serverDensity u * pc.pgfKDeriv (pc.tailPi u) *
      (Real.exp (pc.rho * pc.tailPi u) - 1) +
    (pc.α / (1 - pc.rho)) * (pc.serverDensity u * (∫ ν in u..1, pc.serverDensity ν)) *
      pc.pgfK (pc.tailPi u) +
    (pc.rho * pc.secondService / (2 * pc.meanService)) * pc.pi u * pc.pgfK (pc.tailPi u) +
    (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
      (pc.pi u * pc.tailPi u) * pc.pgfK (pc.tailPi u) +
    pc.serverDensity u * pc.pgfK (pc.tailPi u) *
      (∫ z in u..1, pc.fKSolution z u * pc.meanService * Real.exp (pc.rho * pc.tailPi z))

private noncomputable def rhs0u (pc : PollingCircle) (u : ℝ) : ℝ :=
  (1 / (pc.lam * pc.meanBatch)) * pc.serverDensity u * pc.pgfKDeriv (pc.tailPi u) *
      (Real.exp pc.rho - Real.exp (pc.rho * pc.tailPi u)) +
    (1 / (pc.lam * pc.meanBatch)) * pc.serverDensity u *
      (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) * (nextCycleKer pc.rho (pc.tailPi u) - 1) +
    (pc.α / (1 - pc.rho)) * pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) +
    (pc.α / (1 - pc.rho)) * (pc.serverDensity u * (∫ ν in u..1, pc.serverDensity ν)) *
      (1 - pc.pgfK (pc.tailPi u)) +
    (pc.rho * pc.secondService / (2 * pc.meanService)) * pc.pi u * (1 - pc.pgfK (pc.tailPi u)) +
    (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
      (pc.pi u * (1 - pc.pgfK (pc.tailPi u))) +
    (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
      (pc.pi u * pc.tailPi u) * (1 - pc.pgfK (pc.tailPi u)) -
    (pc.rho * pc.secondService / pc.meanService) *
      (pc.pi u * (Real.exp (pc.rho * pc.tailPi u) * (1 - pc.pgfK (pc.tailPi u)))) +
    pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) *
      (∫ z in u..1, pc.fKSolution z u * pc.meanService * nextCycleKer pc.rho (pc.tailPi z)) +
    pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) *
      (∫ z in (0 : ℝ)..u, pc.fKSolution z u * pc.meanService * Real.exp (pc.rho * pc.tailPi z))

private lemma inner_u1_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    pc.serverDensity u * (∫ x in u..1, pc.pi x *
      (pc.pgfKDeriv (circleIntegral u x pc.pi) *
        (pc.meanService * Real.exp (pc.rho * pc.tailPi x) +
          pc.α * (∫ z in u..1, Real.exp (pc.rho * pc.tailPi z)) +
          (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
            Real.exp (pc.rho * pc.tailPi u) +
          (∫ z in u..1, pc.meanService * pc.fSolution z u * Real.exp (pc.rho * pc.tailPi z))) +
      pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
        (Real.exp (pc.rho * pc.tailPi u) - Real.exp (pc.rho * pc.tailPi x)))) = pc.rhsU1 u := by
  let Cu1 := pc.α * (∫ z in u..1, Real.exp (pc.rho * pc.tailPi z)) +
    (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
      Real.exp (pc.rho * pc.tailPi u) +
    ∫ z in u..1, pc.meanService * pc.fSolution z u * Real.exp (pc.rho * pc.tailPi z)
  have hi_main := intervalIntegrable_of_mem_Icc hu one_mem_I01
    (pc.bm1_pgf_main hu).intervalIntegrable
  have hi_tail := (intervalIntegrable_of_mem_Icc hu one_mem_I01
    (pc.bm1_pi.mul (pc.bm1_pgfKDeriv_circ hu)).intervalIntegrable).const_mul Cu1
  have hc1 : Cu1 * pc.pgfK (pc.tailPi u) =
      ∫ x in u..1, Cu1 * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) := by
    rw [← pc.integral_pi_mul_pgfKDeriv_circleIntegral_u_one hu, intervalIntegral.integral_const_mul]
  trans pc.serverDensity u * ((1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (pc.tailPi u) *
      (Real.exp (pc.rho * pc.tailPi u) - 1) + Cu1 * pc.pgfK (pc.tailPi u))
  · congr 1; rw [← pc.integral_i_add_ii_u1 hu, hc1, ← intervalIntegral.integral_add hi_main hi_tail]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [Cu1]; ring
  have hfA := pc.integral_fAlpha_mul_exp_tail_eq hu; have hfB := pc.integral_fBR_mul_exp_tail_eq hu
  simp_rw [← pc.tailPi_def] at hfA hfB; dsimp only [Cu1, rhsU1]
  rw [pc.integral_fSolution_mul hu one_mem_I01 hu pc.bm1_expTail, hfA, hfB]
  field_simp [(pc.serverDensity_pos hu).ne', pc.one_sub_rho_pos.ne',
    pc.meanService_pos.ne', pc.hlam.ne', pc.meanBatch_pos.ne']; ring

private lemma inner_0u_eq (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    pc.serverDensity u * (∫ x in (0 : ℝ)..u, pc.pi x *
      (pc.pgfKDeriv (circleIntegral u x pc.pi) *
        (pc.meanService * Real.exp (pc.rho * pc.tailPi x) +
          pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * pc.tailPi z)) +
          pc.α * (∫ z in u..1, nextCycleKer pc.rho (pc.tailPi z)) +
          (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
            nextCycleKer pc.rho (pc.tailPi u) +
          (∫ z in (0 : ℝ)..u, pc.meanService * pc.fSolution z u * Real.exp (pc.rho * pc.tailPi z)) +
          (∫ z in u..1, pc.meanService * pc.fSolution z u * nextCycleKer pc.rho (pc.tailPi z))) +
      pc.pgfKDeriv2 (circleIntegral u x pc.pi) * (1 / (pc.lam * pc.meanBatch)) *
        ((Real.exp (pc.rho * pc.tailPi u) - Real.exp (pc.rho * pc.tailPi x)) +
          (nextCycleKer pc.rho (pc.tailPi u) - 1)))) = pc.rhs0u u := by
  let C0u := pc.α * (∫ z in (0 : ℝ)..1, Real.exp (pc.rho * pc.tailPi z)) +
    pc.α * (∫ z in u..1, nextCycleKer pc.rho (pc.tailPi z)) +
    (pc.rho * pc.pi u / pc.serverDensity u) * (pc.secondService / (2 * pc.meanService)) *
      nextCycleKer pc.rho (pc.tailPi u) +
    (∫ z in (0 : ℝ)..u, pc.meanService * pc.fSolution z u * Real.exp (pc.rho * pc.tailPi z)) +
    (∫ z in u..1, pc.meanService * pc.fSolution z u * nextCycleKer pc.rho (pc.tailPi z))
  let Cnc := (1 / (pc.lam * pc.meanBatch)) * (nextCycleKer pc.rho (pc.tailPi u) - 1)
  have hi_main := intervalIntegrable_of_mem_Icc zero_mem_I01 hu
    (pc.bm1_pgf_main hu).intervalIntegrable
  have hi_tail : IntervalIntegrable
      (fun x ↦ C0u * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi))) volume 0 u :=
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hu
      (pc.bm1_pi.mul (pc.bm1_pgfKDeriv_circ hu)).intervalIntegrable).const_mul C0u
  have hi_nc : IntervalIntegrable
      (fun x ↦ Cnc * (pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi))) volume 0 u :=
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hu
      (pc.bm1_pi.mul (pc.bm1_pgfKDeriv2_circ hu)).intervalIntegrable).const_mul Cnc
  have hc1 : C0u * (1 - pc.pgfK (pc.tailPi u)) =
      ∫ x in (0 : ℝ)..u, C0u * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) := by
    rw [← pc.integral_pi_mul_pgfKDeriv_circleIntegral_zero_u hu,
      intervalIntegral.integral_const_mul]
  have hc2 : Cnc * (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) =
      ∫ x in (0 : ℝ)..u, Cnc * (pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi)) := by
    rw [← pc.integral_pi_mul_pgfKDeriv2_circleIntegral_zero_u hu,
      intervalIntegral.integral_const_mul]
  trans pc.serverDensity u * ((1 / (pc.lam * pc.meanBatch)) * pc.pgfKDeriv (pc.tailPi u) *
      (Real.exp pc.rho - Real.exp (pc.rho * pc.tailPi u)) +
    C0u * (1 - pc.pgfK (pc.tailPi u)) + Cnc * (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)))
  · congr 1; rw [← pc.integral_i_add_ii_0u hu, hc1, hc2, ← intervalIntegral.integral_add hi_main
      hi_tail, ← intervalIntegral.integral_add (hi_main.add hi_tail) hi_nc]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [C0u, Cnc]; ring
  have hfA := pc.integral_nextCycle_fAlpha_eq hu; have hfB := pc.integral_nextCycle_fBR_eq hu
  simp_rw [← pc.tailPi_def, ← nextCycleKer_def] at hfA hfB
  have hsol := congrArg₂ (· + ·) (pc.integral_fSolution_mul zero_mem_I01 hu hu pc.bm1_expTail)
    (pc.integral_fSolution_mul hu one_mem_I01 hu pc.bm1_nextCycle)
  rw [add_add_add_comm, add_add_add_comm (∫ z in (0 : ℝ)..u, pc.fAlpha z u * _ * _), hfA, hfB]
    at hsol
  dsimp only [C0u, Cnc, rhs0u]; rw [add_assoc (pc.α * _ + _ + _) _ _, hsol]
  field_simp [(pc.serverDensity_pos hu).ne', pc.one_sub_rho_pos.ne',
    pc.meanService_pos.ne', pc.hlam.ne', pc.meanBatch_pos.ne']; ring

/-- Exact closed-form expression for the expected batch time to delivery under exhaustive polling
on `pc : PollingCircle`. -/
theorem meanEXDelivery_eq (pc : PollingCircle) :
    pc.meanEXDelivery =
      (1 / (pc.lam * pc.meanBatch)) * (Real.exp pc.rho - 1) *
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
      (1 / (pc.lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
        (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) *
        (Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ) + pc.rho) -
          pc.rho * (∫ ω in u..1, pc.pi ω) * Real.exp (pc.rho * (∫ ξ in u..1, pc.pi ξ)) - 1)) +
      pc.α / (2 * (1 - pc.rho)) + (pc.α / (1 - pc.rho)) *
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν))) +
      pc.rho * pc.secondService / (2 * pc.meanService) +
      pc.rho ^ 2 * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) +
      (pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)) * pc.batchRatioMean -
      (pc.rho * pc.secondService / pc.meanService) *
        (∫ ω in (0 : ℝ)..1, Real.exp (pc.rho * ω) * (1 - pc.pgfK ω)) +
      pc.deliverySpreadTerm pc.fKSolution := by
  have hexp_comm : ∀ t : ℝ, Real.exp (pc.rho + pc.rho * pc.tailPi t) =
      Real.exp (pc.rho * pc.tailPi t + pc.rho) := fun t ↦ by rw [add_comm]
  rw [pc.meanEXDelivery_def, pc.expectedDeliveryOfSpread_eq_pgf_split pc.inCPi_fSolution]
  simp_rw [← pc.tailPi_def, hexp_comm]
  let cL := 1 / (pc.lam * pc.meanBatch); let cA := pc.α / (1 - pc.rho)
  let cS1 := pc.rho * pc.secondService / (2 * pc.meanService)
  let cS2 := pc.rho * pc.secondService / ((1 - pc.rho) * pc.meanService)
  let cS3 := pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)
  let cS4 := pc.rho * pc.secondService / pc.meanService
  have b_k1 := pc.bm1_serverDensity.mul (pc.bm1_comp_tailPi pc.continuousOn_pgfKDeriv)
  have b_k2 := (pc.bm1_serverDensity.mul ((BddMeas1.const pc.meanBatch).sub
    (pc.bm1_comp_tailPi pc.continuousOn_pgfKDeriv))).mul (pc.bm1_nextCycle.sub (BddMeas1.const 1))
  have b_sd_tail := pc.bm1_serverDensity.mul (bm1_integral_u_one pc.bm1_serverDensity)
  have b_pgf := pc.bm1_comp_tailPi pc.continuousOn_pgfK
  have b_1sub := (BddMeas1.const 1).sub b_pgf; have b_sd_1sub := pc.bm1_serverDensity.mul b_1sub
  have b_pi_tail := pc.bm1_pi.mul pc.bm1_tailPi; have b_pi_1sub := pc.bm1_pi.mul b_1sub
  have b_pi_exp_1sub := pc.bm1_pi.mul (pc.bm1_expTail.mul b_1sub)
  have hK_exp := pc.bm2_f_mul pc.inCPi_fKSolution pc.bm1_expTail
  have hK_nc := pc.bm2_f_mul pc.inCPi_fKSolution pc.bm1_nextCycle
  let s1 := fun u ↦ pc.serverDensity u * pc.pgfK (pc.tailPi u) *
    ∫ z in u..1, pc.fKSolution z u * pc.meanService * Real.exp (pc.rho * pc.tailPi z)
  let s2 := fun u ↦ pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) *
    ∫ z in u..1, pc.fKSolution z u * pc.meanService * nextCycleKer pc.rho (pc.tailPi z)
  let s3 := fun u ↦ pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) *
    ∫ z in (0 : ℝ)..u, pc.fKSolution z u * pc.meanService * Real.exp (pc.rho * pc.tailPi z)
  have bs1 : BddMeas1 s1 := (pc.bm1_serverDensity.mul b_pgf).mul (bm1_slice_u_one hK_exp.1 hK_exp.2)
  have bs2 : BddMeas1 s2 := b_sd_1sub.mul (bm1_slice_u_one hK_nc.1 hK_nc.2)
  have bs3 : BddMeas1 s3 := b_sd_1sub.mul (bm1_slice_zero_u hK_exp.1 hK_exp.2)
  have b_u1 : BddMeas1 pc.rhsU1 := (by
    refine ((((((b_k1.smul cL).mul (pc.bm1_expTail.sub (BddMeas1.const 1))).add
      ((b_sd_tail.smul cA).mul b_pgf)).add ((pc.bm1_pi.smul cS1).mul b_pgf)).add
      ((b_pi_tail.smul cS3).mul b_pgf)).add bs1).congr_Icc fun _ _ ↦ by
        dsimp only [rhsU1, s1, cL, cA, cS1, cS3]; ring)
  have b_0u : BddMeas1 pc.rhs0u := (by
    refine (((((((((((b_k1.smul cL).mul ((BddMeas1.const (Real.exp pc.rho)).sub pc.bm1_expTail)).add
      (b_k2.smul cL)).add (b_sd_1sub.smul cA)).add ((b_sd_tail.smul cA).mul b_1sub)).add
      ((pc.bm1_pi.smul cS1).mul b_1sub)).add (b_pi_1sub.smul cS2)).add
      ((b_pi_tail.smul cS3).mul b_1sub)).sub (b_pi_exp_1sub.smul cS4)).add bs2).add
      bs3).congr_Icc fun _ _ ↦ by dsimp only [rhs0u, s2, s3, cL, cA, cS1, cS2, cS3, cS4]; ring)
  trans (∫ u in (0 : ℝ)..1, pc.rhsU1 u) + ∫ u in (0 : ℝ)..1, pc.rhs0u u
  · congr 1 <;> refine intervalIntegral.integral_congr fun u hu ↦ ?_
    · rw [Set.uIcc_of_le zero_le_one] at hu; exact pc.inner_u1_eq hu
    · rw [Set.uIcc_of_le zero_le_one] at hu; exact pc.inner_0u_eq hu
  let t1 := fun u ↦ (cL * (Real.exp pc.rho - 1)) * (pc.serverDensity u * pc.pgfKDeriv (pc.tailPi u))
  let t2 := fun u ↦ cL * (pc.serverDensity u * (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) *
    (nextCycleKer pc.rho (pc.tailPi u) - 1))
  let t3 := fun u ↦ cA * (pc.serverDensity u * ∫ ν in u..1, pc.serverDensity ν)
  let t4 := fun u ↦ cA * (pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)))
  let t5 := fun u ↦ cS1 * pc.pi u; let t6 := fun u ↦ cS3 * (pc.pi u * pc.tailPi u)
  let t7 := fun u ↦ cS2 * (pc.pi u * (1 - pc.pgfK (pc.tailPi u)))
  let t8 := fun u ↦ cS4 * (pc.pi u * (Real.exp (pc.rho * pc.tailPi u) *
    (1 - pc.pgfK (pc.tailPi u))))
  have bt1 := b_k1.smul (cL * (Real.exp pc.rho - 1)); have bt2 := b_k2.smul cL
  have bt3 := b_sd_tail.smul cA; have bt4 := b_sd_1sub.smul cA
  have bt5 := pc.bm1_pi.smul cS1; have bt6 := b_pi_tail.smul cS3
  have bt7 := b_pi_1sub.smul cS2; have bt8 := b_pi_exp_1sub.smul cS4
  have b14 := (bt1.add bt2).add (bt3.add bt4); have b58 := (bt5.add bt6).add (bt7.sub bt8)
  have b_sp := (bs1.add bs2).add bs3
  rw [← intervalIntegral.integral_add b_u1.intervalIntegrable b_0u.intervalIntegrable,
    intervalIntegral.integral_congr (g := fun u ↦ ((t1 u + t2 u) + (t3 u + t4 u)) +
      ((t5 u + t6 u) + (t7 u - t8 u)) + ((s1 u + s2 u) + s3 u)) fun u _ ↦ by
      dsimp only [rhsU1, rhs0u, t1, t2, t3, t4, t5, t6, t7, t8, s1, s2, s3,
        cL, cA, cS1, cS2, cS3, cS4]; ring]
  have hpi_half : ∫ u in (0 : ℝ)..1, pc.pi u * pc.tailPi u = 1 / 2 := by
    simp_rw [pc.tailPi_def]
    exact integral_self_mul_tail_eq_half pc.pi_intervalIntegrable pc.hpi_int
  rw [(b14.add b58).integral_add b_sp, b14.integral_add b58,
    (bt1.add bt2).integral_add (bt3.add bt4), bt1.integral_add bt2, bt3.integral_add bt4,
    (bt5.add bt6).integral_add (bt7.sub bt8), bt5.integral_add bt6,
    intervalIntegral.integral_sub bt7.intervalIntegrable bt8.intervalIntegrable,
    (bs1.add bs2).integral_add bs3, bs1.integral_add bs2]
  dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, s1, s2, s3, cL, cA, cS1, cS2, cS3, cS4]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_self_mul_tail_eq_half pc.serverDensity_intervalIntegrable pc.integral_serverDensity,
    pc.hpi_int, hpi_half, pc.integral_pi_mul_one_sub_pgfK_tailPi,
    pc.integral_pi_mul_exp_tail_one_sub_pgfK, pc.deliverySpreadTerm_def]
  simp_rw [← pc.tailPi_def]; dsimp only [nextCycleKer]
  field_simp [pc.one_sub_rho_pos.ne', pc.meanService_pos.ne', pc.hlam.ne', pc.meanBatch_pos.ne']
  ring

end MainTheorem

section ErrataCounterexample

/-- Exact integral discrepancy between `PollingCircle.printedDeliveryFormula` and the repaired
expected time to delivery `PollingCircle.meanEXDelivery` on `pc : PollingCircle`. -/
theorem printedDeliveryFormula_sub_meanEXDelivery_eq (pc : PollingCircle) :
    pc.printedDeliveryFormula - pc.meanEXDelivery =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u * (1 - pc.pgfK (∫ ν in u..1, pc.pi ν)) *
        ∫ z in u..1, pc.fKSolution z u * pc.meanService * pc.rho *
          ((∫ ω in z..1, pc.pi ω) - (∫ _ω in z..1, pc.pi z)) *
          Real.exp (pc.rho * (∫ ξ in z..1, pc.pi ξ)) := by
  let F : (ℝ → ℝ) → ℝ → ℝ := fun k u ↦ pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) *
    ∫ z in u..1, pc.fKSolution z u * pc.meanService * k z
  let kPr : ℝ → ℝ := fun z ↦ Real.exp (pc.rho * pc.tailPi z + pc.rho) -
    pc.rho * (∫ _ω in z..1, pc.pi z) * Real.exp (pc.rho * pc.tailPi z)
  have b_prKer : BddMeas1 kPr := ((pc.bm1_expTail.smul (Real.exp pc.rho)).sub
    (((((BddMeas1.const 1).sub bm1_id).mul pc.bm1_pi).smul pc.rho).mul pc.bm1_expTail)).congr_Icc
    fun z _ ↦ by dsimp only [kPr]; rw [Real.exp_add, mul_comm, intervalIntegral.integral_const,
      smul_eq_mul]
  have hK_pr := pc.bm2_f_mul pc.inCPi_fKSolution b_prKer
  have hK_nc := pc.bm2_f_mul pc.inCPi_fKSolution pc.bm1_nextCycle
  have b_1sub := pc.bm1_serverDensity.mul
    ((BddMeas1.const 1).sub (pc.bm1_comp_tailPi pc.continuousOn_pgfK))
  have b_pr : BddMeas1 (F kPr) := b_1sub.mul (bm1_slice_u_one hK_pr.1 hK_pr.2)
  have b_nc : BddMeas1 (F fun z ↦ nextCycleKer pc.rho (pc.tailPi z)) :=
    b_1sub.mul (bm1_slice_u_one hK_nc.1 hK_nc.2)
  have hdiff : pc.printedDeliveryFormula - pc.meanEXDelivery =
      (∫ u in (0 : ℝ)..1, F kPr u) -
      ∫ u in (0 : ℝ)..1, F (fun z ↦ nextCycleKer pc.rho (pc.tailPi z)) u := by
    rw [pc.printedDeliveryFormula_def, pc.meanEXDelivery_eq, pc.deliverySpreadTerm_def]
    simp_rw [← pc.tailPi_def, ← nextCycleKer_def]; dsimp only [F, kPr]; ring
  rw [hdiff, ← intervalIntegral.integral_sub b_pr.intervalIntegrable b_nc.intervalIntegrable]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hi_pr := intervalIntegrable_of_mem_Icc hu one_mem_I01
    (bm1_prod_slice hK_pr.1 hK_pr.2 hu).intervalIntegrable
  have hi_nc := intervalIntegrable_of_mem_Icc hu one_mem_I01
    (bm1_prod_slice hK_nc.1 hK_nc.2 hu).intervalIntegrable
  dsimp only [F]; simp_rw [← pc.tailPi_def]
  rw [← mul_sub, ← intervalIntegral.integral_sub hi_pr hi_nc]
  congr 1; exact intervalIntegral.integral_congr fun z _ ↦ by dsimp only [kPr, nextCycleKer]; ring

private noncomputable def errIn (pc : PollingCircle) (u z : ℝ) : ℝ :=
  pc.fKSolution z u * pc.meanService * pc.rho * (pc.tailPi z - ∫ _ω in z..1, pc.pi z) *
    Real.exp (pc.rho * pc.tailPi z)

private noncomputable def errOut (pc : PollingCircle) (u : ℝ) : ℝ :=
  pc.serverDensity u * (1 - pc.pgfK (pc.tailPi u)) * ∫ z in u..1, pc.errIn u z

private lemma pgfK_le_self (pc : PollingCircle) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    pc.pgfK z ≤ z := by
  rw [pc.pgfK_def, TauCeti.Probability.pgf_def]
  have hz_int := TauCeti.Probability.integrable_pow_of_abs_le_one
    (μ := pc.batchLaw) aemeasurable_id (abs_le.mpr ⟨by linarith, hz1⟩)
  have hae : ∀ᵐ k : ℕ ∂pc.batchLaw, z ^ k ≤ z := by
    rw [ae_iff]; exact measure_mono_null (fun k hk ↦ by
      rcases k with _ | k
      · simp
      · exfalso; apply hk; simpa using pow_le_pow_of_le_one hz0 hz1 (Nat.succ_pos k))
      pc.hbatch_pos
  exact (integral_mono_ae (by simpa using hz_int) (integrable_const z) hae).trans_eq (by simp)

private lemma integral_const_mul_le_of_nonneg {a b c d m : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x) (hm : ∀ x ∈ Set.Icc c d, m ≤ g x) :
    (d - c) * m ≤ ∫ x in a..b, g x := by
  have had := hac.trans hcd; have hcb := hcd.trans hdb; have hab := hac.trans hcb
  have hs : ∀ {p q}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → IntervalIntegrable g volume p q :=
    fun hp hq ↦ hg.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le hab]; exact hp) (by rw [Set.uIcc_of_le hab]; exact hq))
  have h1 := intervalIntegral.integral_mono_on hcd intervalIntegrable_const
    (hs ⟨hac, hcb⟩ ⟨had, hdb⟩) hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hs ⟨le_rfl, hab⟩ ⟨hac, hcb⟩) (hs ⟨hac, hcb⟩ ⟨hab, le_rfl⟩)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hs ⟨hac, hcb⟩ ⟨had, hdb⟩) (hs ⟨had, hdb⟩ ⟨hab, le_rfl⟩)
  have : 0 ≤ ∫ x in a..c, g x :=
    intervalIntegral.integral_nonneg hac fun x hx ↦ hnn x ⟨hx.1, hx.2.trans hcb⟩
  have : 0 ≤ ∫ x in d..b, g x :=
    intervalIntegral.integral_nonneg hdb fun x hx ↦ hnn x ⟨had.trans hx.1, hx.2⟩
  linarith

private lemma quadratic_printed_sub_mean_pos (pc : PollingCircle)
    (hpi : ∀ x, pc.pi x = 3 * x ^ 2) (hsf : 0 < pc.secondFactBatch) :
    0 < pc.printedDeliveryFormula - pc.meanEXDelivery := by
  have hρ := pc.rho_pos; have h1ρ := pc.one_sub_rho_pos
  have hmB := pc.meanBatch_pos; have hmS := pc.meanService_pos
  have htail : ∀ x, pc.tailPi x = 1 - x ^ 3 := fun x ↦ by
    rw [pc.tailPi_def]; simp_rw [hpi]; rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hdiff_ker : ∀ z, pc.tailPi z - (∫ _ω in z..1, pc.pi z) = (1 - z) ^ 2 * (2 * z + 1) :=
    fun z ↦ by rw [htail z, intervalIntegral.integral_const, smul_eq_mul, hpi]; ring
  have bm_poly : BddMeas1 (fun z ↦ (1 - z) ^ 2 * (2 * z + 1)) := bm1_comp_continuousOn bm1_id
    (fun _ hz ↦ hz) (Continuous.continuousOn (by fun_prop : Continuous fun z : ℝ ↦ _))
  have bm_ker : BddMeas1 (fun z ↦ pc.rho * (pc.tailPi z - ∫ _ω in z..1, pc.pi z) *
      Real.exp (pc.rho * pc.tailPi z)) :=
    ((bm_poly.smul pc.rho).mul pc.bm1_expTail).congr_Icc fun z _ ↦ by rw [hdiff_ker z]
  have hK_err := pc.bm2_f_mul pc.inCPi_fKSolution bm_ker
  have b_out : BddMeas1 pc.errOut := BddMeas1.congr_Icc (h := pc.errOut)
    ((pc.bm1_serverDensity.mul ((BddMeas1.const 1).sub
      (pc.bm1_comp_tailPi pc.continuousOn_pgfK))).mul (bm1_slice_u_one hK_err.1 hK_err.2))
    fun u _ ↦ by
      dsimp only [errOut, errIn]
      congr 1; exact intervalIntegral.integral_congr fun z _ ↦ by ring
  obtain ⟨_, hfK_nn, _⟩ := (inCPi_iff pc pc.fKSolution).mp pc.inCPi_fKSolution
  have hpgf_nn : ∀ u ∈ I01, 0 ≤ 1 - pc.pgfK (pc.tailPi u) := fun u hu ↦ sub_nonneg.mpr
    (pc.pgfK_le_one (abs_le.mpr ⟨by linarith [pc.tailPi_nonneg hu], pc.tailPi_le_one hu⟩))
  have h_in_nn : ∀ u ∈ I01, ∀ z ∈ Set.Icc u 1, 0 ≤ pc.errIn u z := fun u hu z hz ↦ by
    have hz01 : z ∈ I01 := ⟨hu.1.trans hz.1, hz.2⟩; dsimp only [errIn]; rw [hdiff_ker z]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hfK_nn z hz01 u hu) hmS.le) hρ.le)
      (mul_nonneg (sq_nonneg _) (by linarith [hz01.1]))) (Real.exp_pos _).le
  have h_out_nn : ∀ u ∈ I01, 0 ≤ pc.errOut u := fun u hu ↦ mul_nonneg (mul_nonneg
    (pc.serverDensity_nonneg hu) (hpgf_nn u hu))
    (intervalIntegral.integral_nonneg hu.2 fun z hz ↦ h_in_nn u hu z hz)
  let c_f : ℝ := (27 / 16) * (pc.rho * pc.secondFactBatch * (3 / 16) / pc.meanBatch *
    ((1 - pc.rho) * (1 / 8))) / (pc.rho * 3 + (1 - pc.rho))
  let c_in : ℝ := c_f * pc.meanService * pc.rho * (5 / 128)
  let c_out : ℝ := (1 - pc.rho) * (1 / 64) * ((7 / 8 - 3 / 4) * c_in)
  have hc_pos : 0 < c_out := by dsimp only [c_out, c_in, c_f]; positivity
  have hm_in : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), ∀ z ∈ Set.Icc (3 / 4 : ℝ) (7 / 8),
      c_in ≤ pc.errIn u z := fun u hu z hz ↦ by
    have hu01 : u ∈ I01 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hz01 : z ∈ I01 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hg_lb : pc.bK z u ≤ pc.gKSolution z u := by
      rw [(pc.isPicardSolution_iff _ _).mp pc.isPicardSolution_gKSolution z hz01 u hu01,
        pc.picardStep_def, pc.picardKernel_def]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hρ.le (pc.hpi_nonneg u hu01))
        (circleIntegral_nonneg hz01 hu01 fun w hw ↦
          add_nonneg (pc.gKSolution_nonneg hz01 hw) (pc.gKSolution_nonneg hu01 hw)))
    have hci_lb : (1 - pc.rho) * (1 / 8) ≤ circleIntegral z u pc.serverDensity := by
      rw [pc.ci_serverDensity hz01 hu01]; have h1 := circleIntegral_nonneg hz01 hu01 pc.hpi_nonneg
      have h2 : (1 / 8 : ℝ) ≤ circleDist z u := by
        rw [circleDist_of_lt (by linarith [hu.2, hz.1])]; linarith [hu.1, hz.2]
      nlinarith
    have hpi_u : (3 / 16 : ℝ) ≤ pc.pi u := by rw [hpi]; nlinarith [hu.1]
    have hpi_z : (27 / 16 : ℝ) ≤ pc.pi z := by rw [hpi]; nlinarith [hz.1]
    have hsd_ub : pc.serverDensity u ≤ pc.rho * 3 + (1 - pc.rho) := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      rw [pc.serverDensity_def, hpi]; nlinarith
    have hbK_lb : pc.rho * pc.secondFactBatch * (3 / 16) / pc.meanBatch *
        ((1 - pc.rho) * (1 / 8)) ≤ pc.bK z u := by
      rw [pc.bK_def]; exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_u
        (mul_nonneg hρ.le hsf.le)) hmB.le) hci_lb (by positivity) (by positivity)
    have hf_lb : c_f ≤ pc.fKSolution z u := by
      rw [pc.fKSolution_def, pc.fOfG_def]; dsimp only [c_f]
      exact div_le_div₀ (mul_nonneg (pc.hpi_nonneg z hz01) (pc.gKSolution_nonneg hz01 hu01))
        (mul_le_mul hpi_z (hbK_lb.trans hg_lb) (by positivity) (pc.hpi_nonneg z hz01))
        (pc.serverDensity_pos hu01) hsd_ub
    have hker_lb : (5 / 128 : ℝ) ≤ pc.tailPi z - ∫ _ω in z..1, pc.pi z := by
      rw [hdiff_ker z]; have ha : (1 / 64 : ℝ) ≤ (1 - z) ^ 2 := by nlinarith [hz.2]
      have hb : (5 / 2 : ℝ) ≤ 2 * z + 1 := by linarith [hz.1]
      exact (by norm_num : (5 / 128 : ℝ) = (1 / 64) * (5 / 2)) ▸
        mul_le_mul ha hb (by norm_num) (sq_nonneg _)
    have hexp_lb : 1 ≤ Real.exp (pc.rho * pc.tailPi z) :=
      Real.one_le_exp (mul_nonneg hρ.le (pc.tailPi_nonneg hz01))
    have h_nn : 0 ≤ pc.fKSolution z u * pc.meanService * pc.rho :=
      mul_nonneg (mul_nonneg (hfK_nn z hz01 u hu01) hmS.le) hρ.le
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf_lb hmS.le)
      hρ.le) hker_lb (by norm_num) h_nn
    dsimp only [errIn, c_in]
    simpa using mul_le_mul h1 hexp_lb zero_le_one (mul_nonneg h_nn (by linarith [hker_lb]))
  have hm_out : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), c_out ≤ pc.errOut u := fun u hu ↦ by
    have hu01 : u ∈ I01 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hi_u : IntervalIntegrable (pc.errIn u) volume u 1 := (intervalIntegrable_of_mem_Icc hu01
      one_mem_I01 (bm1_prod_slice hK_err.1 hK_err.2 hu01).intervalIntegrable).congr
      fun z _ ↦ by dsimp only [errIn]; ring
    have hI := integral_const_mul_le_of_nonneg hi_u (by linarith [hu.2]) (by norm_num) (by norm_num)
      (h_in_nn u hu01) (hm_in u hu)
    have hsd_lb : 1 - pc.rho ≤ pc.serverDensity u := by
      rw [pc.serverDensity_def]; linarith [mul_nonneg hρ.le (pc.hpi_nonneg u hu01)]
    have hpgf_lb : (1 / 64 : ℝ) ≤ 1 - pc.pgfK (pc.tailPi u) := by
      have h1 := pc.pgfK_le_self (pc.tailPi_nonneg hu01) (pc.tailPi_le_one hu01)
      rw [htail u] at h1 ⊢; nlinarith [sq_nonneg u, hu.1]
    dsimp only [errOut]
    exact mul_le_mul (mul_le_mul hsd_lb hpgf_lb (by norm_num) (pc.serverDensity_nonneg hu01))
      hI (by dsimp only [c_in, c_f]; positivity)
      (mul_nonneg (pc.serverDensity_nonneg hu01) (hpgf_nn u hu01))
  have := integral_const_mul_le_of_nonneg b_out.intervalIntegrable (by norm_num)
    (by norm_num) (by norm_num) h_out_nn hm_out
  have hsub := pc.printedDeliveryFormula_sub_meanEXDelivery_eq
  simp_rw [← pc.tailPi_def] at hsub
  change pc.printedDeliveryFormula - pc.meanEXDelivery = ∫ u in (0 : ℝ)..1, pc.errOut u at hsub
  linarith

end ErrataCounterexample

end PollingCircle

section ErrataWitness

/-- Strict separation on the non-Dirac quadratic model `quadraticBatchCircle`: the true expected
batch time to delivery `meanEXDelivery` is strictly smaller than `printedDeliveryFormula`. -/
theorem quadraticBatchCircle_meanEXDelivery_lt_printed :
    quadraticBatchCircle.meanEXDelivery < quadraticBatchCircle.printedDeliveryFormula :=
  sub_pos.mp (quadraticBatchCircle.quadratic_printed_sub_mean_pos
    (fun _ ↦ rfl)
    (by rw [quadraticBatchCircle_secondFactBatch]; exact zero_lt_one))

/-- Non-equality witness on `quadraticBatchCircle`: `meanEXDelivery ≠ printedDeliveryFormula`. -/
theorem quadraticBatchCircle_meanEXDelivery_ne_printed :
    quadraticBatchCircle.meanEXDelivery ≠ quadraticBatchCircle.printedDeliveryFormula :=
  quadraticBatchCircle_meanEXDelivery_lt_printed.ne

/-- Existence of a genuine `PollingCircle` separating the repaired formula `meanEXDelivery` from
the printed expression `printedDeliveryFormula`. -/
theorem exists_pollingCircle_thm_del_printed_counterexample :
    ∃ pc : PollingCircle, pc.meanEXDelivery ≠ pc.printedDeliveryFormula :=
  ⟨quadraticBatchCircle, quadraticBatchCircle_meanEXDelivery_ne_printed⟩

end ErrataWitness

end Papers.arxiv_2503_04448
