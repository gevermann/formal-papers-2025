module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.PolyApproximation
public import Papers.arxiv_2504_13977.WassersteinTransport

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moment-Matching Duality and Polynomial Lower Bounds

Formalization of the Bernstein witness upper bound (`\label{cor:approx_witness}`), the duality
between moment-matching distributions on `[-\delta, \delta]` and best polynomial approximation of
`|x|` (`\label{lemma:best_poly_approx}`), an elementary constructive lower bound on best
polynomial approximation of `|x|` on `[-1, 1]`, the `1`-Wasserstein separation of moment-matching
distributions on `[1/2 - \delta, 1/2 + \delta]` (`\label{lemma:w1_max_distance}`), and the
Kong–Valiant moment-matching construction on `[0, 1]`
(`\label{lemma:moment_matching_distributions}`) for Lucas Kania, Larry Wasserman, and Sivaraman
Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`).

## Main declarations

* Witness approximation corollary: `approx_witness`.
* Moment-matching and polynomial approximation duality: `absCont`, `polyRestrict`, `polySubmodule`,
  `mem_polySubmodule_iff`, `bestPolyApproxAbs`, `bestPolyApproxAbs_eq_sInf`,
  `bestPolyApproxAbs_eq_iInf`, `bestPolyApproxAbs_eq_mul`, `momentMatchingSupAbs`,
  `exists_momentMatching_abs_ge`, `best_poly_approx`.
* Elementary `A(1, L)` lower bound: `absApproxKernel`, `integral_abs_absApproxKernel_le`,
  `integral_cos_pi_div_two_add_pow_mul_absApproxKernel`, `integral_abs_sin_mul_cos_two_mul`,
  `integral_abs_sin_mul_absApproxKernel_le`, `bestPolyApproxAbs_one_ge`, `bestPolyApproxAbs_ge`.
* `1`-Wasserstein moment-matching constructions: `w1MaxDistance`, `w1_max_distance`,
  `w1MaxDistance_ge`, `moment_matching_distributions`, `moment_matching_distributions_of_pos`.

## Source correspondence

* Section 3.2 (`\label{sec:lower_bounds_gof}`, `\label{sec:general_testing_simulations}`):
  `bestPolyApproxAbs`, `momentMatchingSupAbs`, `best_poly_approx`,
  `exists_momentMatching_abs_ge`, `moment_matching_distributions`.
* Section 4.1 (`\label{cor:approx_witness}`): `approx_witness`.
* Appendix (`\label{sec:global_minimax_lowerbounds}`, `\label{lemma:w1_max_distance}`):
  `w1MaxDistance`, `w1_max_distance`, `w1MaxDistance_ge`.

## Formalization notes

* Equation `(378)` writes `E_{p \sim \pi_1}|p| - E_{p \sim \pi_0}|p|` for
  `\pi_1, \pi_0 \in D_\delta` (supported on `[1/2 - \delta, 1/2 + \delta]`, where `|p| = p` makes
  the difference vanish for `L \ge 1`); `\label{lemma:best_poly_approx}` applies to distributions
  on `[-\delta, \delta]` (equivalently `|p - 1/2|` on `[1/2 - \delta, 1/2 + \delta]`).
* Equation `(1220)` omits the absolute value in the second expectation `E_{X \sim \pi_0}[X]`
  (intended `E_{X \sim \pi_0}|X|`) and writes `l \le L` (intended `1 \le l \le L`).
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Witness Approximation Corollary (`cor:approx_witness`) -/

/-- Upper bound on `W_1(\pi, \pi_0)` in terms of the `\ell_1` distance between degree-`t`
expected fingerprints (`\label{cor:approx_witness}`, eq. `(917)`). -/
theorem approx_witness {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkt : k ≤ t)
    (π π₀ : MixingDist) :
    let L1 : ℝ := ∑ j : Fin (t + 1), |expectedFingerprint t π j - expectedFingerprint t π₀ j|
    w1Dist π π₀ ≤ 1 / Real.sqrt t + L1 ∧
    w1Dist π π₀ ≤ 4 / Real.sqrt t + L1 ∧
    w1Dist π π₀ ≤ Real.pi / (k : ℝ) + (Real.sqrt k * Real.exp k) * L1 ∧
    (k = t → w1Dist π π₀ ≤ Real.pi / (t : ℝ) + (Real.sqrt t * (2 : ℝ) ^ t) * L1) ∧
    (k < t → w1Dist π π₀ ≤
      Real.pi / (k : ℝ) + (Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) * L1) :=
  w1Dist_le_bernstein_witness ht hk hkt π π₀

/-! ### Moment-Matching Duality (`lemma:best_poly_approx`) -/

section Duality

/-- The absolute value function `x ↦ |x|` as a continuous function on `[-\delta, \delta]`. -/
def absCont (δ : ℝ) : C(Set.Icc (-δ) δ, ℝ) :=
  ⟨fun x ↦ |(x : ℝ)|, continuous_abs.comp continuous_subtype_val⟩

/-- Unfolding lemma for `absCont`. -/
theorem absCont_def (δ : ℝ) :
    absCont δ = ⟨fun x ↦ |(x : ℝ)|, continuous_abs.comp continuous_subtype_val⟩ := rfl

/-- Evaluation of `absCont`. -/
@[simp, grind =]
theorem absCont_apply (δ : ℝ) (x : Set.Icc (-δ) δ) : absCont δ x = |(x : ℝ)| := rfl

/-- Restriction of a real polynomial `P` to `[-\delta, \delta]` as a continuous function. -/
def polyRestrict (δ : ℝ) (P : Polynomial ℝ) : C(Set.Icc (-δ) δ, ℝ) :=
  ⟨fun x ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩

/-- Unfolding lemma for `polyRestrict`. -/
theorem polyRestrict_def (δ : ℝ) (P : Polynomial ℝ) :
    polyRestrict δ P = ⟨fun x ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩ := rfl

/-- Evaluation of `polyRestrict`. -/
@[simp, grind =]
theorem polyRestrict_apply (δ : ℝ) (P : Polynomial ℝ) (x : Set.Icc (-δ) δ) :
    polyRestrict δ P x = P.eval (x : ℝ) := rfl

@[simp]
theorem polyRestrict_zero (δ : ℝ) : polyRestrict δ 0 = 0 := by
  ext x; simp

@[simp]
theorem polyRestrict_add (δ : ℝ) (P Q : Polynomial ℝ) :
    polyRestrict δ (P + Q) = polyRestrict δ P + polyRestrict δ Q := by
  ext x; simp

@[simp]
theorem polyRestrict_smul (δ : ℝ) (c : ℝ) (P : Polynomial ℝ) :
    polyRestrict δ (c • P) = c • polyRestrict δ P := by
  ext x; simp

/-- Subspace of `C([-\delta, \delta], \mathbb{R})` spanned by monomials of degree at most `L`. -/
def polySubmodule (δ : ℝ) (L : ℕ) : Submodule ℝ C(Set.Icc (-δ) δ, ℝ) :=
  Submodule.span ℝ { f : C(Set.Icc (-δ) δ, ℝ) | ∃ l ≤ L, ∀ x : Set.Icc (-δ) δ, f x = (x : ℝ) ^ l }

/-- Unfolding lemma for `polySubmodule`. -/
theorem polySubmodule_def (δ : ℝ) (L : ℕ) :
    polySubmodule δ L =
      Submodule.span ℝ
        { f : C(Set.Icc (-δ) δ, ℝ) | ∃ l ≤ L, ∀ x : Set.Icc (-δ) δ, f x = (x : ℝ) ^ l } :=
  rfl

/-- Membership in `polySubmodule \delta L` coincides with restrictions of polynomials of degree
at most `L`. -/
theorem mem_polySubmodule_iff {δ : ℝ} {L : ℕ} {f : C(Set.Icc (-δ) δ, ℝ)} :
    f ∈ polySubmodule δ L ↔
      ∃ P : Polynomial ℝ, P.degree ≤ (L : WithBot ℕ) ∧ f = polyRestrict δ P := by
  constructor
  · intro hf
    rw [polySubmodule_def] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l, hlL, hgx⟩ := hg
      refine ⟨Polynomial.X ^ l, ?_, ?_⟩
      · exact (Polynomial.degree_X_pow_le l).trans (WithBot.coe_le_coe.mpr hlL)
      · ext x; simp [hgx]
    | zero =>
      exact ⟨0, bot_le, by simp⟩
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨P, hP, rfl⟩ := ih₁
      obtain ⟨Q, hQ, rfl⟩ := ih₂
      exact ⟨P + Q, (Polynomial.degree_add_le P Q).trans (max_le hP hQ), by simp⟩
    | smul c g _ ih =>
      obtain ⟨P, hP, rfl⟩ := ih
      exact ⟨c • P, (Polynomial.degree_smul_le c P).trans hP, by simp⟩
  · rintro ⟨P, hP, rfl⟩
    have hsum : polyRestrict δ P =
        ∑ l ∈ P.support, P.coeff l • polyRestrict δ (Polynomial.X ^ l) := by
      ext x
      conv_lhs => rw [polyRestrict_apply, Polynomial.as_sum_support_C_mul_X_pow P]
      simp [Polynomial.eval_finsetSum]
    rw [hsum]
    refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨l, ?_, fun x ↦ by simp⟩
    exact WithBot.coe_le_coe.mp ((Polynomial.le_degree_of_mem_supp l hl).trans hP)

/-- Best uniform polynomial approximation error `A(\delta, L)` to `|x|` on `[-\delta, \delta]`. -/
def bestPolyApproxAbs (δ : ℝ) (L : ℕ) : ℝ :=
  Metric.infDist (absCont δ) (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ))

/-- Unfolding lemma for `bestPolyApproxAbs`. -/
theorem bestPolyApproxAbs_def (δ : ℝ) (L : ℕ) :
    bestPolyApproxAbs δ L =
      Metric.infDist (absCont δ) (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ)) :=
  rfl

/-- Nonnegativity of `bestPolyApproxAbs`. -/
theorem bestPolyApproxAbs_nonneg (δ : ℝ) (L : ℕ) : 0 ≤ bestPolyApproxAbs δ L :=
  Metric.infDist_nonneg

private lemma bddAbove_range_norm_Icc {δ : ℝ} (g : C(Set.Icc (-δ) δ, ℝ)) :
    BddAbove (Set.range fun x : Set.Icc (-δ) δ ↦ ‖g x‖) :=
  (isCompact_univ.image g.continuous.norm).bddAbove.mono
    (by rintro _ ⟨x, rfl⟩; exact ⟨x, mem_univ x, rfl⟩)

private lemma norm_continuousMap_Icc_eq_iSup {δ : ℝ} (hδ : 0 ≤ δ)
    (g : C(Set.Icc (-δ) δ, ℝ)) :
    ‖g‖ = ⨆ x : Set.Icc (-δ) δ, ‖g x‖ := by
  have : Nonempty (Set.Icc (-δ) δ) := ⟨⟨0, neg_nonpos.mpr hδ, hδ⟩⟩
  have hbdd := bddAbove_range_norm_Icc g
  refine le_antisymm ?_ (ciSup_le fun x ↦ ContinuousMap.norm_coe_le_norm g x)
  rw [ContinuousMap.norm_le _ (le_ciSup_of_le hbdd (Classical.arbitrary _) (norm_nonneg _))]
  exact fun x ↦ le_ciSup hbdd x

/-- Set-infimum formula for `bestPolyApproxAbs \delta L` over polynomials of degree at most `L`. -/
theorem bestPolyApproxAbs_eq_sInf {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    bestPolyApproxAbs δ L =
      sInf { r : ℝ | ∃ P : Polynomial ℝ, P.degree ≤ (L : WithBot ℕ) ∧
        r = ⨆ x : Set.Icc (-δ) δ, |(|(x : ℝ)| - P.eval (x : ℝ))| } := by
  rw [bestPolyApproxAbs_def, Metric.infDist_eq_iInf]
  have hne : (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ)).Nonempty :=
    ⟨0, (polySubmodule δ L).zero_mem⟩
  have : Nonempty (polySubmodule δ L) := hne.to_subtype
  have hset :
      Set.range (fun v : polySubmodule δ L ↦ dist (absCont δ) (v : C(Set.Icc (-δ) δ, ℝ))) =
        { r : ℝ | ∃ P : Polynomial ℝ, P.degree ≤ (L : WithBot ℕ) ∧
          r = ⨆ x : Set.Icc (-δ) δ, |(|(x : ℝ)| - P.eval (x : ℝ))| } := by
    ext r
    simp only [Set.mem_range, Subtype.exists, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨P, hP, rfl⟩ := mem_polySubmodule_iff.mp hv
      refine ⟨P, hP, ?_⟩
      rw [dist_eq_norm, norm_continuousMap_Icc_eq_iSup hδ]
      refine iSup_congr fun x ↦ ?_
      simp [Real.norm_eq_abs]
    · rintro ⟨P, hP, rfl⟩
      refine ⟨polyRestrict δ P, mem_polySubmodule_iff.mpr ⟨P, hP, rfl⟩, ?_⟩
      rw [dist_eq_norm, norm_continuousMap_Icc_eq_iSup hδ]
      refine iSup_congr fun x ↦ ?_
      simp [Real.norm_eq_abs]
  change sInf (Set.range (fun v : polySubmodule δ L ↦
    dist (absCont δ) (v : C(Set.Icc (-δ) δ, ℝ)))) = _
  rw [hset]

/-- Indexed infimum formula for `bestPolyApproxAbs \delta L` over `Polynomial.degreeLE ℝ L`. -/
theorem bestPolyApproxAbs_eq_iInf {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    bestPolyApproxAbs δ L =
      ⨅ P : Polynomial.degreeLE ℝ L,
        ⨆ x : Set.Icc (-δ) δ, |(|(x : ℝ)| - P.1.eval (x : ℝ))| := by
  rw [bestPolyApproxAbs_eq_sInf hδ L]
  congr 1
  ext r
  simp only [Polynomial.mem_degreeLE, Set.mem_range, Subtype.exists, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨P, hP, hr⟩ <;> exact ⟨P, hP, hr.symm⟩

/-- Scaling law `A(\delta, L) = \delta \cdot A(1, L)` for `\delta \ge 0`. -/
theorem bestPolyApproxAbs_eq_mul {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    bestPolyApproxAbs δ L = δ * bestPolyApproxAbs 1 L := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · rw [zero_mul, bestPolyApproxAbs_def]
    refine Metric.infDist_zero_of_mem ?_
    refine mem_polySubmodule_iff.mpr ⟨0, bot_le, ?_⟩
    ext x
    have hx : (x : ℝ) = 0 := by linarith [x.2.1, x.2.2]
    simp [hx]
  · let scaleIn : Set.Icc (-1 : ℝ) 1 → Set.Icc (-δ) δ := fun y ↦
      ⟨δ * (y : ℝ), by nlinarith [y.2.1], by nlinarith [y.2.2]⟩
    let scaleOut : Set.Icc (-δ) δ → Set.Icc (-1 : ℝ) 1 := fun x ↦
      ⟨δ⁻¹ * (x : ℝ), by
        rw [neg_le_iff_add_nonneg]
        calc 0 ≤ δ⁻¹ * ((x : ℝ) + δ) := mul_nonneg (inv_nonneg.mpr hδ) (by linarith [x.2.1])
          _ = δ⁻¹ * (x : ℝ) + 1 := by field_simp [hδ_pos.ne'],
        by
        calc δ⁻¹ * (x : ℝ) ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left x.2.2 (inv_nonneg.mpr hδ)
          _ = 1 := inv_mul_cancel₀ hδ_pos.ne'⟩
    have hcontIn : Continuous scaleIn :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    have hcontOut : Continuous scaleOut :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    have hIO (x : Set.Icc (-δ) δ) : scaleIn (scaleOut x) = x := by
      ext; dsimp [scaleIn, scaleOut]; field_simp [hδ_pos.ne']
    have hOI (y : Set.Icc (-1 : ℝ) 1) : scaleOut (scaleIn y) = y := by
      ext; dsimp [scaleIn, scaleOut]; field_simp [hδ_pos.ne']
    let Φ_fun : C(Set.Icc (-δ) δ, ℝ) → C(Set.Icc (-1 : ℝ) 1, ℝ) := fun f ↦
      ⟨fun y ↦ δ⁻¹ * f (scaleIn y), continuous_const.mul (f.continuous.comp hcontIn)⟩
    let Φ_inv : C(Set.Icc (-1 : ℝ) 1, ℝ) → C(Set.Icc (-δ) δ, ℝ) := fun g ↦
      ⟨fun x ↦ δ * g (scaleOut x), continuous_const.mul (g.continuous.comp hcontOut)⟩
    let Φ : C(Set.Icc (-δ) δ, ℝ) ≃ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      { toFun := Φ_fun
        invFun := Φ_inv
        left_inv := fun f ↦ ContinuousMap.ext fun x ↦ by
          change δ * (δ⁻¹ * f (scaleIn (scaleOut x))) = f x
          rw [hIO x, ← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]
        right_inv := fun g ↦ ContinuousMap.ext fun y ↦ by
          change δ⁻¹ * (δ * g (scaleOut (scaleIn y))) = g y
          rw [hOI y, ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
        map_add' := fun f g ↦ ContinuousMap.ext fun y ↦ by
          change δ⁻¹ * (f (scaleIn y) + g (scaleIn y)) =
            δ⁻¹ * f (scaleIn y) + δ⁻¹ * g (scaleIn y)
          ring
        map_smul' := fun c f ↦ ContinuousMap.ext fun y ↦ by
          change δ⁻¹ * (c * f (scaleIn y)) = c * (δ⁻¹ * f (scaleIn y))
          ring }
    have hΦ_norm (f : C(Set.Icc (-δ) δ, ℝ)) : ‖Φ f‖ = δ⁻¹ * ‖f‖ := by
      have : Nonempty (Set.Icc (-δ) δ) := ⟨⟨0, neg_nonpos.mpr hδ, hδ⟩⟩
      have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
      rw [norm_continuousMap_Icc_eq_iSup hδ, norm_continuousMap_Icc_eq_iSup zero_le_one]
      refine le_antisymm (ciSup_le fun y ↦ ?_) ?_
      · change ‖δ⁻¹ * f (scaleIn y)‖ ≤ δ⁻¹ * ⨆ x : Set.Icc (-δ) δ, ‖f x‖
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδ)]
        exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_range_norm_Icc f) (scaleIn y))
          (inv_nonneg.mpr hδ)
      · rw [← le_div_iff₀' (inv_pos.mpr hδ_pos), div_eq_mul_inv, inv_inv]
        refine ciSup_le fun x ↦ ?_
        have hle := le_ciSup (bddAbove_range_norm_Icc (Φ f)) (scaleOut x)
        have hval : ‖f x‖ = δ * ‖Φ f (scaleOut x)‖ := by
          change ‖f x‖ = δ * ‖δ⁻¹ * f (scaleIn (scaleOut x))‖
          rw [hIO x, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hδ), ← mul_assoc,
            mul_inv_cancel₀ hδ_pos.ne', one_mul]
        rw [hval, mul_comm _ δ]
        exact mul_le_mul_of_nonneg_left hle hδ
    have hΦ_abs : Φ (absCont δ) = absCont 1 := by
      ext y
      change δ⁻¹ * |(δ * (y : ℝ))| = |(y : ℝ)|
      rw [abs_mul, abs_of_pos hδ_pos, ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
    have hback (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hw : w ∈ polySubmodule 1 L) :
        Φ.symm w ∈ polySubmodule δ L := by
      rw [polySubmodule_def] at hw
      induction hw using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨l, hlL, hgx⟩ := hg
        have hmono : Φ.symm g = (δ * (δ⁻¹) ^ l) • (⟨fun x : Set.Icc (-δ) δ ↦ (x : ℝ) ^ l,
            continuous_subtype_val.pow l⟩ : C(Set.Icc (-δ) δ, ℝ)) := by
          ext x
          change δ * g (scaleOut x) = (δ * (δ⁻¹) ^ l) * (x : ℝ) ^ l
          rw [hgx (scaleOut x)]
          dsimp [scaleOut]
          rw [mul_pow]; ring
        rw [hmono]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlL, fun _ ↦ rfl⟩)
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
    have hΦ_mem (v : C(Set.Icc (-δ) δ, ℝ)) : v ∈ polySubmodule δ L ↔ Φ v ∈ polySubmodule 1 L := by
      constructor
      · intro hv
        rw [polySubmodule_def] at hv
        induction hv using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨l, hlL, hgx⟩ := hg
          have hmono : Φ g = (δ⁻¹ * δ ^ l) • (⟨fun y : Set.Icc (-1 : ℝ) 1 ↦ (y : ℝ) ^ l,
              continuous_subtype_val.pow l⟩ : C(Set.Icc (-1 : ℝ) 1, ℝ)) := by
            ext y
            change δ⁻¹ * g (scaleIn y) = (δ⁻¹ * δ ^ l) * (y : ℝ) ^ l
            rw [hgx (scaleIn y)]
            dsimp [scaleIn]
            rw [mul_pow]; ring
          rw [hmono]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlL, fun _ ↦ rfl⟩)
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
      · intro hv
        rw [← Φ.symm_apply_apply v]
        exact hback (Φ v) hv
    have hneδ : (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ)).Nonempty :=
      ⟨0, (polySubmodule δ L).zero_mem⟩
    have hne1 : (polySubmodule 1 L : Set C(Set.Icc (-1 : ℝ) 1, ℝ)).Nonempty :=
      ⟨0, (polySubmodule 1 L).zero_mem⟩
    rw [bestPolyApproxAbs_def, bestPolyApproxAbs_def]
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hδ_pos]
      refine (Metric.le_infDist hne1).mpr fun w hw ↦ ?_
      have hv : Φ.symm w ∈ polySubmodule δ L := by
        rw [hΦ_mem, Φ.apply_symm_apply]; exact hw
      calc Metric.infDist (absCont δ) (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ)) / δ
          ≤ dist (absCont δ) (Φ.symm w) / δ := by
            gcongr; exact Metric.infDist_le_dist_of_mem hv
        _ = δ⁻¹ * ‖absCont δ - Φ.symm w‖ := by rw [dist_eq_norm, div_eq_inv_mul]
        _ = ‖Φ (absCont δ - Φ.symm w)‖ := (hΦ_norm _).symm
        _ = dist (absCont 1) w := by rw [map_sub, hΦ_abs, Φ.apply_symm_apply, dist_eq_norm]
    · refine (Metric.le_infDist hneδ).mpr fun v hv ↦ ?_
      have hw : Φ v ∈ polySubmodule 1 L := (hΦ_mem v).mp hv
      have h1 : Metric.infDist (absCont 1) (polySubmodule 1 L : Set C(Set.Icc (-1 : ℝ) 1, ℝ)) ≤
          δ⁻¹ * dist (absCont δ) v := by
        calc Metric.infDist (absCont 1) (polySubmodule 1 L : Set C(Set.Icc (-1 : ℝ) 1, ℝ))
            ≤ dist (absCont 1) (Φ v) := Metric.infDist_le_dist_of_mem hw
          _ = ‖Φ (absCont δ - v)‖ := by rw [dist_eq_norm, map_sub, hΦ_abs]
          _ = δ⁻¹ * dist (absCont δ) v := by rw [hΦ_norm, dist_eq_norm]
      calc δ * Metric.infDist (absCont 1) (polySubmodule 1 L : Set C(Set.Icc (-1 : ℝ) 1, ℝ))
          ≤ δ * (δ⁻¹ * dist (absCont δ) v) := mul_le_mul_of_nonneg_left h1 hδ
        _ = dist (absCont δ) v := by rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]

/-- Supremum separation `M(\delta, L)` of `E_{\pi_1}|x| - E_{\pi_0}|x|` over pairs of
probability measures on `[-\delta, \delta]` sharing moments `1 \dots L`. -/
def momentMatchingSupAbs (δ : ℝ) (L : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ),
    (∀ l : ℕ, 1 ≤ l → l ≤ L →
      ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
        ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _)) ∧
    r = ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
          ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) }

/-- Unfolding lemma for `momentMatchingSupAbs`. -/
theorem momentMatchingSupAbs_def (δ : ℝ) (L : ℕ) :
    momentMatchingSupAbs δ L =
      sSup { r : ℝ | ∃ π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ),
        (∀ l : ℕ, 1 ≤ l → l ≤ L →
          ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
            ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _)) ∧
        r = ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
              ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) } :=
  rfl

private lemma integrable_continuous_Icc {δ : ℝ} (ρ : Measure (Set.Icc (-δ) δ))
    [IsFiniteMeasure ρ] (f : C(Set.Icc (-δ) δ, ℝ)) :
    Integrable f ρ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma momentMatchingSupAbs_bddAbove (δ : ℝ) (L : ℕ) :
    BddAbove { r : ℝ | ∃ π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ),
      (∀ l : ℕ, 1 ≤ l → l ≤ L →
        ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
          ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _)) ∧
      r = ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
            ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) } := by
  refine ⟨2 * δ, ?_⟩
  rintro _ ⟨p₁, p₀, _, rfl⟩
  have hb (p : ProbabilityMeasure (Set.Icc (-δ) δ)) :
      |∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(p : Measure _)| ≤ δ := by
    calc |∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(p : Measure _)|
        ≤ ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(p : Measure _) := by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      _ ≤ ∫ _ : Set.Icc (-δ) δ, δ ∂(p : Measure _) := by
          have hint : Integrable (fun x : Set.Icc (-δ) δ ↦ |(x : ℝ)|) (p : Measure _) :=
            (continuous_abs.comp continuous_subtype_val).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact integral_mono hint (integrable_const δ) fun x ↦ abs_le.mpr ⟨x.2.1, x.2.2⟩
      _ = δ := by simp
  linarith [(abs_le.mp (hb p₁)).2, (abs_le.mp (hb p₀)).1]

private lemma integral_polySubmodule_eq {δ : ℝ} {L : ℕ}
    {π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ)}
    (hmom : ∀ l : ℕ, 1 ≤ l → l ≤ L →
      ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
        ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _))
    {v : C(Set.Icc (-δ) δ, ℝ)} (hv : v ∈ polySubmodule δ L) :
    ∫ x, v x ∂(π₁ : Measure _) = ∫ x, v x ∂(π₀ : Measure _) := by
  rw [polySubmodule_def] at hv
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, hlL, hgx⟩ := hg
    simp_rw [hgx]
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp
    · exact hmom l hl_pos hlL
  | zero => simp
  | add f g hf hg ihf ihg =>
    have hf1 := integrable_continuous_Icc (π₁ : Measure _) f
    have hg1 := integrable_continuous_Icc (π₁ : Measure _) g
    have hf0 := integrable_continuous_Icc (π₀ : Measure _) f
    have hg0 := integrable_continuous_Icc (π₀ : Measure _) g
    change ∫ x, f x + g x ∂(π₁ : Measure _) = ∫ x, f x + g x ∂(π₀ : Measure _)
    rw [integral_add hf1 hg1, integral_add hf0 hg0, ihf, ihg]
  | smul c f hf ihf =>
    change ∫ x, c * f x ∂(π₁ : Measure _) = ∫ x, c * f x ∂(π₀ : Measure _)
    rw [integral_const_mul, integral_const_mul, ihf]

/-- Weak duality upper bound `M(\delta, L) \le 2 A(\delta, L)` for `\delta \ge 0`. -/
theorem momentMatchingSupAbs_le_two_mul {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    momentMatchingSupAbs δ L ≤ 2 * bestPolyApproxAbs δ L := by
  rw [momentMatchingSupAbs_def]
  let x₀ : Set.Icc (-δ) δ := ⟨0, neg_nonpos.mpr hδ, hδ⟩
  let δ₀ : ProbabilityMeasure (Set.Icc (-δ) δ) := ⟨Measure.dirac x₀, inferInstance⟩
  have hne : { r : ℝ | ∃ π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ),
      (∀ l : ℕ, 1 ≤ l → l ≤ L →
        ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
          ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _)) ∧
      r = ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
            ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) }.Nonempty :=
    ⟨0, δ₀, δ₀, fun _ _ _ ↦ rfl, (sub_self _).symm⟩
  refine csSup_le hne ?_
  rintro r ⟨π₁, π₀, hmom, rfl⟩
  have hne_sub : (polySubmodule δ L : Set C(Set.Icc (-δ) δ, ℝ)).Nonempty :=
    ⟨0, (polySubmodule δ L).zero_mem⟩
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2), bestPolyApproxAbs_def]
  refine (Metric.le_infDist hne_sub).mpr fun v hv ↦ ?_
  have hv_eq := integral_polySubmodule_eq hmom hv
  have hdiff : ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
        ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) =
      ∫ x, (absCont δ - v) x ∂(π₁ : Measure _) -
        ∫ x, (absCont δ - v) x ∂(π₀ : Measure _) := by
    have h1 := integrable_continuous_Icc (π₁ : Measure _) (absCont δ)
    have h2 := integrable_continuous_Icc (π₁ : Measure _) v
    have h3 := integrable_continuous_Icc (π₀ : Measure _) (absCont δ)
    have h4 := integrable_continuous_Icc (π₀ : Measure _) v
    change ∫ x, absCont δ x ∂(π₁ : Measure _) - ∫ x, absCont δ x ∂(π₀ : Measure _) = _
    rw [show (fun x ↦ (absCont δ - v) x) = fun x ↦ absCont δ x - v x from rfl,
      integral_sub h1 h2, integral_sub h3 h4, hv_eq]
    ring
  have hbd (π : ProbabilityMeasure (Set.Icc (-δ) δ)) :
      |∫ x, (absCont δ - v) x ∂(π : Measure _)| ≤ dist (absCont δ) v := by
    calc |∫ x, (absCont δ - v) x ∂(π : Measure _)|
        ≤ ∫ x, |(absCont δ - v) x| ∂(π : Measure _) := abs_integral_le_integral_abs
      _ ≤ ∫ _, dist (absCont δ) v ∂(π : Measure _) := by
          refine integral_mono (integrable_continuous_Icc (π : Measure _) (absCont δ - v)).abs
            (integrable_const _) fun x ↦ ?_
          dsimp only
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact ContinuousMap.norm_coe_le_norm (absCont δ - v) x
      _ = dist (absCont δ) v := by simp
  have hle : ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
        ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) ≤ 2 * dist (absCont δ) v := by
    rw [hdiff]
    linarith [(abs_le.mp (hbd π₁)).2, (abs_le.mp (hbd π₀)).1]
  linarith

private lemma exists_strongDual_vanishing_polySubmodule {δ : ℝ} {L : ℕ}
    (hA_pos : 0 < bestPolyApproxAbs δ L) :
    ∃ φ : StrongDual ℝ C(Set.Icc (-δ) δ, ℝ),
      ‖φ‖ ≤ 1 ∧ (∀ v ∈ polySubmodule δ L, φ v = 0) ∧
        φ (absCont δ) = bestPolyApproxAbs δ L := by
  let A := bestPolyApproxAbs δ L
  let V : Submodule ℝ C(Set.Icc (-δ) δ, ℝ) := polySubmodule δ L
  let f₀ : C(Set.Icc (-δ) δ, ℝ) := absCont δ
  have hf₀_notMem : f₀ ∉ V := fun hmem ↦ by
    have h0 : A = 0 := Metric.infDist_zero_of_mem hmem
    linarith
  let W : Subspace ℝ C(Set.Icc (-δ) δ, ℝ) := V ⊔ Submodule.span ℝ {f₀}
  let ψ : (V × ℝ) →ₗ[ℝ] W :=
    { toFun := fun p ↦ ⟨(p.1 : C(Set.Icc (-δ) δ, ℝ)) + p.2 • f₀,
        Submodule.add_mem_sup p.1.2
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f₀)))⟩
      map_add' := fun p q ↦ by
        ext x
        change (p.1 : C(Set.Icc (-δ) δ, ℝ)) x + (q.1 : C(Set.Icc (-δ) δ, ℝ)) x +
          (p.2 + q.2) * f₀ x = _
        simp [add_mul]; ring
      map_smul' := fun c p ↦ by
        ext x
        change (c * (p.1 : C(Set.Icc (-δ) δ, ℝ)) x + (c * p.2) * f₀ x) =
          c * ((p.1 : C(Set.Icc (-δ) δ, ℝ)) x + p.2 * f₀ x)
        ring }
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have heq : (p.1 : C(Set.Icc (-δ) δ, ℝ)) + p.2 • f₀ =
        (q.1 : C(Set.Icc (-δ) δ, ℝ)) + q.2 • f₀ := congrArg Subtype.val hpq
    have hdiff : (p.2 - q.2) • f₀ = (q.1 - p.1 : V) := by
      rw [sub_smul, sub_eq_iff_eq_add]
      calc p.2 • f₀ = (q.1 : C(Set.Icc (-δ) δ, ℝ)) + q.2 • f₀ - (p.1 : C(Set.Icc (-δ) δ, ℝ)) :=
            eq_sub_of_add_eq' heq
        _ = ((q.1 - p.1 : V) : C(Set.Icc (-δ) δ, ℝ)) + q.2 • f₀ := by
            simp; abel
    have hc : p.2 = q.2 := by
      by_contra hne
      have hc0 : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hne
      have hf0_in : f₀ ∈ V := by
        have h1 : (p.2 - q.2)⁻¹ • ((p.2 - q.2) • f₀) = f₀ := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [← h1, hdiff]
        exact V.smul_mem _ (q.1 - p.1).2
      exact hf₀_notMem hf0_in
    have hv : p.1 = q.1 := by
      ext x
      have h1 := congrArg (fun g : C(Set.Icc (-δ) δ, ℝ) ↦ g x) heq
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hc] at h1
      linarith
    exact Prod.ext hv hc
  have hψ_surj : Function.Surjective ψ := by
    intro w
    obtain ⟨v, hv, u, hu, hvu⟩ := Submodule.mem_sup.mp w.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨(⟨v, hv⟩, c), Subtype.ext hvu⟩
  let e : (V × ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let L₀ : W →ₗ[ℝ] ℝ := (A • LinearMap.snd ℝ V ℝ).comp e.symm.toLinearMap
  have hL₀_bd : ∀ w : W, ‖L₀ w‖ ≤ 1 * ‖w‖ := by
    intro w
    obtain ⟨⟨v, c⟩, rfl⟩ := e.surjective w
    have hval : L₀ (e (v, c)) = A * c := by
      dsimp [L₀]
      rw [e.symm_apply_apply]
    rw [hval, one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hA_pos]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hw_norm : ‖e (v, c)‖ = |c| * dist f₀ (-c⁻¹ • (v : C(Set.Icc (-δ) δ, ℝ))) := by
        have he_val : (e (v, c) : C(Set.Icc (-δ) δ, ℝ)) =
            (v : C(Set.Icc (-δ) δ, ℝ)) + c • f₀ := rfl
        have hsub : (e (v, c) : C(Set.Icc (-δ) δ, ℝ)) =
            c • (f₀ - (-c⁻¹ • (v : C(Set.Icc (-δ) δ, ℝ)))) := by
          rw [he_val]
          ext x
          simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply,
            ContinuousMap.smul_apply, smul_eq_mul]
          field_simp [hc0]; ring
        change ‖(e (v, c) : C(Set.Icc (-δ) δ, ℝ))‖ = _
        rw [hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
      have hinf : A ≤ dist f₀ (-c⁻¹ • (v : C(Set.Icc (-δ) δ, ℝ))) :=
        Metric.infDist_le_dist_of_mem (V.smul_mem (-c⁻¹) v.2)
      rw [hw_norm, mul_comm A |c|]
      exact mul_le_mul_of_nonneg_left hinf (abs_nonneg c)
  let φ₀ : StrongDual ℝ W := L₀.mkContinuous 1 hL₀_bd
  have hφ₀_norm : ‖φ₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le L₀ zero_le_one hL₀_bd
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq W φ₀
  have hφ_V : ∀ v ∈ V, φ v = 0 := fun v hv ↦ by
    have hw : (⟨v, Submodule.mem_sup_left hv⟩ : W) = e (⟨v, hv⟩, 0) := by
      ext x; change v x = v x + (0 : ℝ) * f₀ x; ring
    calc φ v = φ₀ ⟨v, Submodule.mem_sup_left hv⟩ := hφ_ext ⟨v, Submodule.mem_sup_left hv⟩
      _ = L₀ (e (⟨v, hv⟩, 0)) := by rw [← hw]; rfl
      _ = A * 0 := by dsimp [L₀]; rw [e.symm_apply_apply]
      _ = 0 := mul_zero A
  have hφ_f₀ : φ f₀ = A := by
    have hf₀W : f₀ ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton f₀))
    have hw : (⟨f₀, hf₀W⟩ : W) = e (0, 1) := by
      ext x; change f₀ x = (0 : C(Set.Icc (-δ) δ, ℝ)) x + (1 : ℝ) * f₀ x; simp
    calc φ f₀ = φ₀ ⟨f₀, hf₀W⟩ := hφ_ext ⟨f₀, hf₀W⟩
      _ = L₀ (e (0, 1)) := by rw [← hw]; rfl
      _ = A * 1 := by dsimp [L₀]; rw [e.symm_apply_apply]
      _ = A := mul_one A
  exact ⟨φ, hφ_norm.trans_le hφ₀_norm, hφ_V, hφ_f₀⟩

/-- Attainment of the moment-matching duality bound via Hahn–Banach extension and the signed
Riesz–Markov–Kakutani representation (`\label{lemma:best_poly_approx}`). -/
theorem exists_momentMatching_abs_ge {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    ∃ π₁ π₀ : ProbabilityMeasure (Set.Icc (-δ) δ),
      (∀ l : ℕ, 1 ≤ l → l ≤ L →
        ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₁ : Measure _) =
          ∫ x : Set.Icc (-δ) δ, (x : ℝ) ^ l ∂(π₀ : Measure _)) ∧
      2 * bestPolyApproxAbs δ L ≤
        ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₁ : Measure _) -
          ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂(π₀ : Measure _) := by
  let A := bestPolyApproxAbs δ L
  have hA_nonneg : 0 ≤ A := bestPolyApproxAbs_nonneg δ L
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · let x₀ : Set.Icc (-δ) δ := ⟨0, neg_nonpos.mpr hδ, hδ⟩
    let δ₀ : ProbabilityMeasure (Set.Icc (-δ) δ) := ⟨Measure.dirac x₀, inferInstance⟩
    refine ⟨δ₀, δ₀, fun _ _ _ ↦ rfl, ?_⟩
    rw [show bestPolyApproxAbs δ L = 0 from hA0.symm]; norm_num
  · obtain ⟨φ, hφ_norm, hφ_V, hφ_f₀⟩ := exists_strongDual_vanishing_polySubmodule hA_pos
    let μ : RadonSignedMeasure (Set.Icc (-δ) δ) := signedRieszMarkovEquiv φ
    let ρ₁ : Measure (Set.Icc (-δ) δ) := μ.toSignedMeasure.toJordanDecomposition.posPart
    let ρ₀ : Measure (Set.Icc (-δ) δ) := μ.toSignedMeasure.toJordanDecomposition.negPart
    have hnorm_μ : ‖μ‖ = ρ₁.real Set.univ + ρ₀.real Set.univ := by
      rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
        measureReal_add_apply]
    have hnorm_le : ρ₁.real Set.univ + ρ₀.real Set.univ ≤ 1 := by
      rw [← hnorm_μ, signedRieszMarkovEquiv.norm_map φ]
      exact hφ_norm
    have hrep (f : C(Set.Icc (-δ) δ, ℝ)) :
        φ f = ∫ x, f x ∂ρ₁ - ∫ x, f x ∂ρ₀ :=
      signedRieszMarkovEquiv_apply_integral φ f
    have h1_mem : (1 : C(Set.Icc (-δ) δ, ℝ)) ∈ polySubmodule δ L := by
      refine mem_polySubmodule_iff.mpr ⟨1, ?_, ?_⟩
      · exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le L))
      · ext x; simp
    have hmass_eq : ρ₁.real Set.univ = ρ₀.real Set.univ := by
      have h0 := hφ_V 1 h1_mem
      rw [hrep 1] at h0
      simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h0
      linarith
    let m : ℝ := ρ₁.real Set.univ
    have hm2 : 2 * m ≤ 1 := by linarith
    have hm_pos : 0 < m := by
      have hm0 : 0 ≤ m := measureReal_nonneg
      have hbdA : A ≤ ‖φ‖ * ‖absCont δ‖ := by
        calc A = φ (absCont δ) := hφ_f₀.symm
          _ ≤ ‖φ (absCont δ)‖ := Real.le_norm_self _
          _ ≤ ‖φ‖ * ‖absCont δ‖ := φ.le_opNorm (absCont δ)
      have hnormφ : ‖φ‖ = 2 * m := by
        rw [← signedRieszMarkovEquiv.norm_map φ]
        change ‖μ‖ = 2 * m
        rw [hnorm_μ, ← hmass_eq]
        ring
      rw [hnormφ] at hbdA
      by_contra hle
      have hm_eq0 : m = 0 := le_antisymm (not_lt.mp hle) hm0
      rw [hm_eq0, mul_zero, zero_mul] at hbdA
      linarith
    have hprob (ρ : Measure (Set.Icc (-δ) δ)) [IsFiniteMeasure ρ] (hρ : ρ.real Set.univ = m) :
        IsProbabilityMeasure ((ENNReal.ofReal m⁻¹) • ρ) := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ),
        ← measureReal_def, hρ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
        inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
    have hp1 : IsProbabilityMeasure ((ENNReal.ofReal m⁻¹) • ρ₁) := hprob ρ₁ rfl
    have hp0 : IsProbabilityMeasure ((ENNReal.ofReal m⁻¹) • ρ₀) := hprob ρ₀ hmass_eq.symm
    let π₁ : ProbabilityMeasure (Set.Icc (-δ) δ) := ⟨(ENNReal.ofReal m⁻¹) • ρ₁, hp1⟩
    let π₀ : ProbabilityMeasure (Set.Icc (-δ) δ) := ⟨(ENNReal.ofReal m⁻¹) • ρ₀, hp0⟩
    have hsmul (ρ : Measure (Set.Icc (-δ) δ)) (g : Set.Icc (-δ) δ → ℝ) :
        ∫ x : Set.Icc (-δ) δ, g x ∂((ENNReal.ofReal m⁻¹) • ρ) =
          m⁻¹ * ∫ x : Set.Icc (-δ) δ, g x ∂ρ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le), smul_eq_mul]
    have hπ1 : (π₁ : Measure (Set.Icc (-δ) δ)) = (ENNReal.ofReal m⁻¹) • ρ₁ := rfl
    have hπ0 : (π₀ : Measure (Set.Icc (-δ) δ)) = (ENNReal.ofReal m⁻¹) • ρ₀ := rfl
    refine ⟨π₁, π₀, ?_, ?_⟩
    · intro l _ hlL
      have hfl : polyRestrict δ (Polynomial.X ^ l) ∈ polySubmodule δ L :=
        mem_polySubmodule_iff.mpr
          ⟨Polynomial.X ^ l, (Polynomial.degree_X_pow_le l).trans (WithBot.coe_le_coe.mpr hlL),
            rfl⟩
      have h0 := hφ_V _ hfl
      rw [hrep] at h0
      simp only [polyRestrict_apply, Polynomial.eval_pow, Polynomial.eval_X] at h0
      rw [hπ1, hπ0, hsmul ρ₁, hsmul ρ₀, sub_eq_zero.mp h0]
    · have hf_diff : ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂ρ₁ -
          ∫ x : Set.Icc (-δ) δ, |(x : ℝ)| ∂ρ₀ = A := by
        simpa [absCont_apply] using (hrep (absCont δ)).symm.trans hφ_f₀
      rw [hπ1, hπ0, hsmul ρ₁, hsmul ρ₀, ← mul_sub, hf_diff]
      have hminv : 2 ≤ m⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hm_pos]; linarith
      calc 2 * A ≤ m⁻¹ * A := mul_le_mul_of_nonneg_right hminv hA_nonneg

/-- Duality theorem `M(\delta, L) = 2 A(\delta, L)` between moment-matching on `[-\delta, \delta]`
and best polynomial approximation of `|x|` (`\label{lemma:best_poly_approx}`). -/
theorem best_poly_approx {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    momentMatchingSupAbs δ L = 2 * bestPolyApproxAbs δ L := by
  refine le_antisymm (momentMatchingSupAbs_le_two_mul hδ L) ?_
  obtain ⟨π₁, π₀, hmom, hge⟩ := exists_momentMatching_abs_ge hδ L
  rw [momentMatchingSupAbs_def]
  exact hge.trans (le_csSup (momentMatchingSupAbs_bddAbove δ L) ⟨π₁, π₀, hmom, rfl⟩)

end Duality

/-! ### Elementary Lower Bound on `A(1, L)` -/

section AbsLowerBound

/-- Shifted Fejér cosine kernel used to lower-bound the best degree-`L` polynomial approximation of
`|x|` on `[-1, 1]`. -/
def absApproxKernel (L : ℕ) (u : ℝ) : ℝ :=
  Real.cos ((4 * ((L : ℝ) + 1)) * u) *
    ((((L : ℝ) + 1))⁻¹ *
      ((∑ r ∈ Finset.range (L + 1), Real.cos (2 * (r : ℝ) * u)) ^ 2 +
       (∑ r ∈ Finset.range (L + 1), Real.sin (2 * (r : ℝ) * u)) ^ 2))

/-- Unfolding lemma for `absApproxKernel`. -/
theorem absApproxKernel_def (L : ℕ) (u : ℝ) :
    absApproxKernel L u =
      Real.cos ((4 * ((L : ℝ) + 1)) * u) *
        ((((L : ℝ) + 1))⁻¹ *
          ((∑ r ∈ Finset.range (L + 1), Real.cos (2 * (r : ℝ) * u)) ^ 2 +
           (∑ r ∈ Finset.range (L + 1), Real.sin (2 * (r : ℝ) * u)) ^ 2)) :=
  rfl

/-- Continuity of `absApproxKernel L`. -/
theorem continuous_absApproxKernel (L : ℕ) : Continuous (absApproxKernel L) := by
  unfold absApproxKernel; fun_prop

private lemma fejer_double_sum_eq (L : ℕ) (u : ℝ) :
    (∑ r ∈ Finset.range (L + 1), Real.cos (2 * (r : ℝ) * u)) ^ 2 +
      (∑ r ∈ Finset.range (L + 1), Real.sin (2 * (r : ℝ) * u)) ^ 2 =
      ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
        Real.cos (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u) := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  push_cast
  rw [show 2 * ((r : ℝ) - s) * u = 2 * (r : ℝ) * u - 2 * (s : ℝ) * u by ring, Real.cos_sub]

/-- Double-sum cosine expansion of `absApproxKernel L u` over positive even frequencies
`2 * k` with `L + 2 ≤ k ≤ 3 * (L + 1) - 1`. -/
theorem absApproxKernel_eq_sum_cos (L : ℕ) (u : ℝ) :
    absApproxKernel L u =
      (2 * ((L : ℝ) + 1))⁻¹ *
        ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
          (Real.cos ((2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u) +
           Real.cos ((2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u)) := by
  rw [absApproxKernel_def, fejer_double_sum_eq]
  rw [show Real.cos (4 * ((L : ℝ) + 1) * u) *
      (((L : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
        Real.cos (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u)) =
      (2 * ((L : ℝ) + 1))⁻¹ * ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
        (2 * Real.cos (4 * ((L : ℝ) + 1) * u) *
          Real.cos (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u)) by
    have hL : (L : ℝ) + 1 ≠ 0 := by positivity
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    field_simp [hL]]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr_le : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hs_le : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hprod := Real.two_mul_cos_mul_cos (4 * ((L : ℝ) + 1) * u)
    (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u)
  have heq1 : 4 * ((L : ℝ) + 1) * u + ((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u =
      (2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have heq2 : 4 * ((L : ℝ) + 1) * u - ((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u =
      (2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [heq1, heq2] at hprod
  linarith

private lemma integral_neg_pi_pi_cos_int_mul (p : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((p : ℝ) * u) = if p = 0 then 2 * Real.pi else 0 := by
  split_ifs with hp
  · simp [hp]; ring
  · simp [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hp : (p : ℝ) ≠ 0),
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi]

private lemma integral_neg_pi_pi_sin_int_mul (p : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.sin ((p : ℝ) * u) = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hp : (p : ℝ) ≠ 0),
      mul_neg, Real.cos_neg]

/-- `L¹([-π, π])` bound `∫_{-π}^π |absApproxKernel L u| du ≤ 2 * π`. -/
theorem integral_abs_absApproxKernel_le (L : ℕ) :
    ∫ u in (-Real.pi)..Real.pi, |absApproxKernel L u| ≤ 2 * Real.pi := by
  let F : ℝ → ℝ := fun u ↦ ((L : ℝ) + 1)⁻¹ *
    ((∑ r ∈ Finset.range (L + 1), Real.cos (2 * (r : ℝ) * u)) ^ 2 +
     (∑ r ∈ Finset.range (L + 1), Real.sin (2 * (r : ℝ) * u)) ^ 2)
  have hF_nonneg (u : ℝ) : 0 ≤ F u :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hle_pt (u : ℝ) : |absApproxKernel L u| ≤ F u := by
    rw [absApproxKernel_def, abs_mul, abs_of_nonneg (hF_nonneg u)]
    exact mul_le_of_le_one_left (hF_nonneg u) (Real.abs_cos_le_one _)
  have hF_cont : Continuous F := by unfold F; fun_prop
  have hK_cont : Continuous (fun u ↦ |absApproxKernel L u|) :=
    (continuous_absApproxKernel L).abs
  have hmono : ∫ u in (-Real.pi)..Real.pi, |absApproxKernel L u| ≤
      ∫ u in (-Real.pi)..Real.pi, F u :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hK_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _) fun u _ ↦ hle_pt u
  have hF_int : ∫ u in (-Real.pi)..Real.pi, F u = 2 * Real.pi := by
    have hrew (u : ℝ) : F u = ((L : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (L + 1),
        ∑ s ∈ Finset.range (L + 1), Real.cos (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u) := by
      dsimp [F]; rw [fejer_double_sum_eq]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hinner (r : ℕ) : (∫ u in (-Real.pi)..Real.pi,
          ∑ s ∈ Finset.range (L + 1), Real.cos (((2 * ((r : ℤ) - s) : ℤ) : ℝ) * u)) =
        ∑ s ∈ Finset.range (L + 1),
          if (2 * ((r : ℤ) - s) : ℤ) = 0 then 2 * Real.pi else 0 := by
      rw [intervalIntegral.integral_finsetSum
        (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact Finset.sum_congr rfl fun s _ ↦ integral_neg_pi_pi_cos_int_mul _
    simp_rw [hinner]
    have hsum : (∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
        if (2 * ((r : ℤ) - s) : ℤ) = 0 then 2 * Real.pi else 0) =
        ((L : ℝ) + 1) * (2 * Real.pi) := by
      have hdiag (r : ℕ) (hr : r ∈ Finset.range (L + 1)) :
          (∑ s ∈ Finset.range (L + 1),
            if (2 * ((r : ℤ) - s) : ℤ) = 0 then 2 * Real.pi else 0) = 2 * Real.pi := by
        rw [Finset.sum_eq_single r
          (fun s _ hsr ↦ by simp [show (2 * ((r : ℤ) - s) : ℤ) ≠ 0 by omega])
          (fun hr' ↦ absurd hr hr')]
        simp
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact hmono.trans_eq hF_int

private lemma integral_sin_pow_mul_trig_eq_zero :
    ∀ m : ℕ, ∀ p : ℤ, (m : ℤ) < |p| →
      (∫ u in (-Real.pi)..Real.pi, (Real.sin u) ^ m * Real.cos ((p : ℝ) * u) = 0) ∧
      (∫ u in (-Real.pi)..Real.pi, (Real.sin u) ^ m * Real.sin ((p : ℝ) * u) = 0)
  | 0, p, hp => by
    have hp0 : p ≠ 0 := by
      intro h; subst h; simp at hp
    simp only [pow_zero, one_mul, integral_neg_pi_pi_cos_int_mul, hp0, ↓reduceIte,
      integral_neg_pi_pi_sin_int_mul, and_self]
  | m + 1, p, hp => by
    have hcases : (m : ℤ) + 1 < p ∨ (m : ℤ) + 1 < -p := lt_abs.mp (by push_cast at hp ⊢; exact hp)
    have hp1 : (m : ℤ) < |p + 1| := by
      rw [lt_abs]
      rcases hcases with h | h
      · left; omega
      · right; omega
    have hp2 : (m : ℤ) < |p - 1| := by
      rw [lt_abs]
      rcases hcases with h | h
      · left; omega
      · right; omega
    obtain ⟨_, ihs1⟩ := integral_sin_pow_mul_trig_eq_zero m (p + 1) hp1
    obtain ⟨_, ihs2⟩ := integral_sin_pow_mul_trig_eq_zero m (p - 1) hp2
    obtain ⟨ihc1, _⟩ := integral_sin_pow_mul_trig_eq_zero m (p + 1) hp1
    obtain ⟨ihc2, _⟩ := integral_sin_pow_mul_trig_eq_zero m (p - 1) hp2
    constructor
    · have hpt (u : ℝ) : (Real.sin u) ^ (m + 1) * Real.cos ((p : ℝ) * u) =
          ((Real.sin u) ^ m * Real.sin (((p + 1 : ℤ) : ℝ) * u) -
           (Real.sin u) ^ m * Real.sin (((p - 1 : ℤ) : ℝ) * u)) / 2 := by
        push_cast
        rw [pow_succ, add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), ihs1, ihs2]
      norm_num
    · have hpt (u : ℝ) : (Real.sin u) ^ (m + 1) * Real.sin ((p : ℝ) * u) =
          ((Real.sin u) ^ m * Real.cos (((p - 1 : ℤ) : ℝ) * u) -
           (Real.sin u) ^ m * Real.cos (((p + 1 : ℤ) : ℝ) * u)) / 2 := by
        push_cast
        rw [pow_succ, sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add]
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), ihc2, ihc1]
      norm_num

private lemma cos_pi_div_two_add_eq (u : ℝ) : Real.cos (Real.pi / 2 + u) = -Real.sin u := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

/-- Orthogonality of `absApproxKernel L` to all monomials `(\cos(\pi/2 + u))^m` for `m ≤ L`. -/
theorem integral_cos_pi_div_two_add_pow_mul_absApproxKernel (L : ℕ) {m : ℕ} (hm : m ≤ L) :
    ∫ u in (-Real.pi)..Real.pi, (Real.cos (Real.pi / 2 + u)) ^ m * absApproxKernel L u = 0 := by
  have hrew (u : ℝ) : (Real.cos (Real.pi / 2 + u)) ^ m * absApproxKernel L u =
      ((2 * ((L : ℝ) + 1))⁻¹ * (-1 : ℝ) ^ m) *
        ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
          ((Real.sin u) ^ m * Real.cos (((2 * (2 * (L + 1) + r - s : ℕ) : ℤ) : ℝ) * u) +
           (Real.sin u) ^ m * Real.cos (((2 * (2 * (L + 1) + s - r : ℕ) : ℤ) : ℝ) * u)) := by
    rw [cos_pi_div_two_add_eq, neg_pow, absApproxKernel_eq_sum_cos]
    rw [show ((-1 : ℝ) ^ m * Real.sin u ^ m) *
        ((2 * ((L : ℝ) + 1))⁻¹ * ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
          (Real.cos (2 * ↑(2 * (L + 1) + r - s) * u) +
           Real.cos (2 * ↑(2 * (L + 1) + s - r) * u))) =
        ((2 * ((L : ℝ) + 1))⁻¹ * (-1 : ℝ) ^ m) *
        ((Real.sin u) ^ m * ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
          (Real.cos (2 * ↑(2 * (L + 1) + r - s) * u) +
           Real.cos (2 * ↑(2 * (L + 1) + s - r) * u))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    push_cast; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hzero : (∑ r ∈ Finset.range (L + 1),
      ∫ u in (-Real.pi)..Real.pi, ∑ s ∈ Finset.range (L + 1),
        ((Real.sin u) ^ m * Real.cos (((2 * (2 * (L + 1) + r - s : ℕ) : ℤ) : ℝ) * u) +
         (Real.sin u) ^ m * Real.cos (((2 * (2 * (L + 1) + s - r : ℕ) : ℤ) : ℝ) * u))) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hr_le : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hs_le : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hlt1 : (m : ℤ) < |((2 * (2 * (L + 1) + r - s : ℕ) : ℤ))| := by
      rw [abs_of_nonneg (by positivity)]; omega
    have hlt2 : (m : ℤ) < |((2 * (2 * (L + 1) + s - r : ℕ) : ℤ))| := by
      rw [abs_of_nonneg (by positivity)]; omega
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      (integral_sin_pow_mul_trig_eq_zero m _ hlt1).1,
      (integral_sin_pow_mul_trig_eq_zero m _ hlt2).1, add_zero]
  rw [hzero, mul_zero]

private lemma integral_zero_pi_sin_odd_mul {m : ℕ} (hm : Odd m) :
    ∫ u in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * u) = 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.pos
  rw [intervalIntegral.integral_comp_mul_left Real.sin hm_pos.ne']
  simp only [mul_zero, integral_sin, Real.cos_zero]
  have hcos : Real.cos ((m : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_nat_mul_pi, hm.neg_one_pow]
  rw [hcos, smul_eq_mul]
  field_simp [hm_pos.ne']
  ring

/-- Exact Fourier cosine integral `∫_{-π}^π |sin u| * cos (2 k u) du = -4 / (4 k^2 - 1)` for
`k ≥ 1`. -/
theorem integral_abs_sin_mul_cos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (-Real.pi)..Real.pi, |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u) =
      -4 / (4 * (k : ℝ) ^ 2 - 1) := by
  have hcont : Continuous (fun u : ℝ ↦ |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hneg : ∫ u in (-Real.pi)..0, |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u) =
      ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u) := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0)
      (f := fun u ↦ |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u))
    simp only [neg_zero, neg_neg, Real.sin_neg, abs_neg, mul_neg, Real.cos_neg] at h
    exact h
  have hpos : ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| * Real.cos ((2 * (k : ℝ)) * u) =
      ∫ u in (0 : ℝ)..Real.pi, Real.sin u * Real.cos ((2 * (k : ℝ)) * u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
  rw [hneg, hpos, ← two_mul, ← intervalIntegral.integral_const_mul]
  have htrig (u : ℝ) : 2 * (Real.sin u * Real.cos ((2 * (k : ℝ)) * u)) =
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * u) - Real.sin (((2 * k - 1 : ℕ) : ℝ) * u) := by
    have hk1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hk2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hk1, hk2, add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htrig]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_zero_pi_sin_odd_mul ⟨k, rfl⟩,
    integral_zero_pi_sin_odd_mul ⟨k - 1, by omega⟩]
  have hk1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hk2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hk1, hk2]
  have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (k : ℝ) - 1 ≠ 0 := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h3 : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by
    have : 4 * (k : ℝ) ^ 2 - 1 = (2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  ring

/-- Kernel pairing bound `∫_{-π}^π |sin u| * absApproxKernel L u du ≤ -(1 / (9 * (L + 1)))`. -/
theorem integral_abs_sin_mul_absApproxKernel_le (L : ℕ) :
    ∫ u in (-Real.pi)..Real.pi, |Real.sin u| * absApproxKernel L u ≤
      -(1 / (9 * ((L : ℝ) + 1))) := by
  have hrew (u : ℝ) : |Real.sin u| * absApproxKernel L u =
      (2 * ((L : ℝ) + 1))⁻¹ *
        ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.range (L + 1),
          (|Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u) +
           |Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u)) := by
    rw [absApproxKernel_eq_sum_cos, ← mul_assoc, mul_comm |Real.sin u|, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hpair (r s : ℕ) (hr : r ∈ Finset.range (L + 1)) (hs : s ∈ Finset.range (L + 1)) :
      (∫ u in (-Real.pi)..Real.pi,
        (|Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u) +
         |Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u))) ≤
        -(2 / (9 * ((L : ℝ) + 1) ^ 2)) := by
    have hr_le : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hs_le : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hterm {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3 * (L + 1)) :
        -4 / (4 * (k : ℝ) ^ 2 - 1) ≤ -(1 / (9 * ((L : ℝ) + 1) ^ 2)) := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hden_pos : 0 < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
      have hden_le : 4 * (k : ℝ) ^ 2 - 1 ≤ 36 * ((L : ℝ) + 1) ^ 2 := by
        have hk2R : (k : ℝ) ≤ 3 * ((L : ℝ) + 1) := by exact_mod_cast hk2
        have hsq : (k : ℝ) ^ 2 ≤ (3 * ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hk2R 2
        linarith
      rw [neg_div, neg_le_neg_iff]
      calc 1 / (9 * ((L : ℝ) + 1) ^ 2)
          = 4 / (36 * ((L : ℝ) + 1) ^ 2) := by
            have hL0 : ((L : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hL0]; ring
        _ ≤ 4 / (4 * (k : ℝ) ^ 2 - 1) := div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_abs_sin_mul_cos_two_mul (by omega),
      integral_abs_sin_mul_cos_two_mul (by omega)]
    have hb1 := hterm (k := 2 * (L + 1) + r - s) (by omega) (by omega)
    have hb2 := hterm (k := 2 * (L + 1) + s - r) (by omega) (by omega)
    have htwo : -(2 / (9 * ((L : ℝ) + 1) ^ 2)) =
        -(1 / (9 * ((L : ℝ) + 1) ^ 2)) + -(1 / (9 * ((L : ℝ) + 1) ^ 2)) := by ring
    linarith
  have hsum : (∑ r ∈ Finset.range (L + 1),
      ∫ u in (-Real.pi)..Real.pi, ∑ s ∈ Finset.range (L + 1),
        (|Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u) +
         |Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u))) ≤
      ((L : ℝ) + 1) ^ 2 * -(2 / (9 * ((L : ℝ) + 1) ^ 2)) := by
    have h1 : (∑ r ∈ Finset.range (L + 1),
        ∫ u in (-Real.pi)..Real.pi, ∑ s ∈ Finset.range (L + 1),
          (|Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + r - s : ℕ) : ℝ)) * u) +
           |Real.sin u| * Real.cos ((2 * ((2 * (L + 1) + s - r : ℕ) : ℝ)) * u))) ≤
        ∑ _r ∈ Finset.range (L + 1), ∑ _s ∈ Finset.range (L + 1),
          -(2 / (9 * ((L : ℝ) + 1) ^ 2)) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact Finset.sum_le_sum fun s hs ↦ hpair r s hr hs
    refine h1.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  calc (2 * ((L : ℝ) + 1))⁻¹ * _ ≤ (2 * ((L : ℝ) + 1))⁻¹ *
        (((L : ℝ) + 1) ^ 2 * -(2 / (9 * ((L : ℝ) + 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = -(1 / (9 * ((L : ℝ) + 1))) := by
        have hL : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hL]

/-- Lower bound `1 / (18 * π * (L + 1)) ≤ ‖absCont 1 - polyRestrict 1 P‖` for every polynomial
`P` of degree at most `L`. -/
theorem one_div_le_norm_absCont_sub_polyRestrict (L : ℕ) {P : Polynomial ℝ}
    (hP : P.degree ≤ (L : WithBot ℕ)) :
    1 / (18 * Real.pi * ((L : ℝ) + 1)) ≤ ‖absCont 1 - polyRestrict 1 P‖ := by
  let E := ‖absCont 1 - polyRestrict 1 P‖
  have hE : 0 ≤ E := norm_nonneg _
  have hpoly_zero : ∫ u in (-Real.pi)..Real.pi,
      P.eval (Real.cos (Real.pi / 2 + u)) * absApproxKernel L u = 0 := by
    have hsum_P : (fun u : ℝ ↦ P.eval (Real.cos (Real.pi / 2 + u)) * absApproxKernel L u) =
        fun u ↦ ∑ m ∈ P.support, P.coeff m *
          ((Real.cos (Real.pi / 2 + u)) ^ m * absApproxKernel L u) := by
      ext u
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
      simp [Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]
    have hint_m (m : ℕ) : IntervalIntegrable (fun u : ℝ ↦
        P.coeff m * (Real.cos (Real.pi / 2 + u) ^ m * absApproxKernel L u))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (((Real.continuous_cos.comp
        (continuous_const.add continuous_id)).pow m).mul
        (continuous_absApproxKernel L))).intervalIntegrable _ _
    rw [hsum_P, intervalIntegral.integral_finsetSum fun m _ ↦ hint_m m]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_cos_pi_div_two_add_pow_mul_absApproxKernel L (m := m)
        (WithBot.coe_le_coe.mp ((Polynomial.le_degree_of_mem_supp m hm).trans hP)),
      mul_zero]
  have hpt_bd (u : ℝ) : |(|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) *
      absApproxKernel L u| ≤ E * |absApproxKernel L u| := by
    let x : Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.cos (Real.pi / 2 + u), Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hx_abs : |(x : ℝ)| = |Real.sin u| := by
      change |Real.cos (Real.pi / 2 + u)| = |Real.sin u|
      rw [cos_pi_div_two_add_eq, abs_neg]
    have hdiff : |(|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u)))| ≤ E := by
      rw [← hx_abs]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (absCont 1 - polyRestrict 1 P) x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  have hcont1 : Continuous (fun u : ℝ ↦
      (|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) * absApproxKernel L u) := by
    have : Continuous (fun u : ℝ ↦ P.eval (Real.cos (Real.pi / 2 + u))) :=
      P.continuous.comp (Real.continuous_cos.comp (continuous_const.add continuous_id))
    exact ((Real.continuous_sin.abs.sub this).mul (continuous_absApproxKernel L))
  have hcont2 : Continuous (fun u : ℝ ↦ E * |absApproxKernel L u|) :=
    continuous_const.mul (continuous_absApproxKernel L).abs
  have habs_int :
      |∫ u in (-Real.pi)..Real.pi,
          (|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) * absApproxKernel L u| ≤
        E * (2 * Real.pi) := by
    calc |∫ u in (-Real.pi)..Real.pi,
            (|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) * absApproxKernel L u|
        ≤ ∫ u in (-Real.pi)..Real.pi,
            |(|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) * absApproxKernel L u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ u in (-Real.pi)..Real.pi, E * |absApproxKernel L u| :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (hcont1.abs.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
            fun u _ ↦ hpt_bd u
      _ = E * ∫ u in (-Real.pi)..Real.pi, |absApproxKernel L u| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ E * (2 * Real.pi) := mul_le_mul_of_nonneg_left (integral_abs_absApproxKernel_le L) hE
  have hsplit : ∫ u in (-Real.pi)..Real.pi,
        (|Real.sin u| - P.eval (Real.cos (Real.pi / 2 + u))) * absApproxKernel L u =
      ∫ u in (-Real.pi)..Real.pi, |Real.sin u| * absApproxKernel L u := by
    simp_rw [sub_mul]
    have ha : Continuous (fun u : ℝ ↦ |Real.sin u| * absApproxKernel L u) :=
      Real.continuous_sin.abs.mul (continuous_absApproxKernel L)
    have hb : Continuous (fun u : ℝ ↦
        P.eval (Real.cos (Real.pi / 2 + u)) * absApproxKernel L u) :=
      (P.continuous.comp (Real.continuous_cos.comp (continuous_const.add continuous_id))).mul
        (continuous_absApproxKernel L)
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      hpoly_zero, sub_zero]
  rw [hsplit] at habs_int
  have hneg_lb : 1 / (9 * ((L : ℝ) + 1)) ≤
      -(∫ u in (-Real.pi)..Real.pi, |Real.sin u| * absApproxKernel L u) := by
    linarith [integral_abs_sin_mul_absApproxKernel_le L]
  have hmain : 1 / (9 * ((L : ℝ) + 1)) ≤ E * (2 * Real.pi) :=
    hneg_lb.trans ((neg_le_abs _).trans habs_int)
  change 1 / (18 * Real.pi * ((L : ℝ) + 1)) ≤ E
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = (1 / (9 * ((L : ℝ) + 1))) * (9 * ((L : ℝ) + 1)) := by
        have hL : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hL]
    _ ≤ (E * (2 * Real.pi)) * (9 * ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = E * (18 * Real.pi * ((L : ℝ) + 1)) := by ring

/-- Constructive lower bound `1 / (18 * π * (L + 1)) ≤ A(1, L)` on best polynomial approximation
of `|x|` on `[-1, 1]`. -/
theorem bestPolyApproxAbs_one_ge (L : ℕ) :
    1 / (18 * Real.pi * ((L : ℝ) + 1)) ≤ bestPolyApproxAbs 1 L := by
  have hne : (polySubmodule 1 L : Set C(Set.Icc (-1 : ℝ) 1, ℝ)).Nonempty :=
    ⟨0, (polySubmodule 1 L).zero_mem⟩
  rw [bestPolyApproxAbs_def]
  refine (Metric.le_infDist hne).mpr fun v hv ↦ ?_
  obtain ⟨P, hP, rfl⟩ := mem_polySubmodule_iff.mp hv
  rw [dist_eq_norm]
  exact one_div_le_norm_absCont_sub_polyRestrict L hP

/-- Constructive lower bound `δ / (18 * π * (L + 1)) ≤ A(δ, L)` for `δ ≥ 0`. -/
theorem bestPolyApproxAbs_ge {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    δ / (18 * Real.pi * ((L : ℝ) + 1)) ≤ bestPolyApproxAbs δ L := by
  rw [bestPolyApproxAbs_eq_mul hδ L, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (bestPolyApproxAbs_one_ge L) hδ

end AbsLowerBound

/-! ### Moment-Matching Wasserstein Constructions (`lemma:w1_max_distance`) -/

section MomentMatching

/-- Maximal `W_1(\pi_1, \pi_0)` distance between mixing distributions supported on
`[1/2 - \delta, 1/2 + \delta]` sharing moments `1 \dots L` (eq. `(1212)`). -/
def w1MaxDistance (δ : ℝ) (L : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ π₁ π₀ : MixingDist,
    (∀ᵐ (p : unitInterval) ∂(π₁ : Measure unitInterval),
      (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
    (∀ᵐ (p : unitInterval) ∂(π₀ : Measure unitInterval),
      (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l) ∧
    r = w1Dist π₁ π₀ }

/-- Unfolding lemma for `w1MaxDistance`. -/
theorem w1MaxDistance_def (δ : ℝ) (L : ℕ) :
    w1MaxDistance δ L =
      sSup { r : ℝ | ∃ π₁ π₀ : MixingDist,
        (∀ᵐ (p : unitInterval) ∂(π₁ : Measure unitInterval),
          (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
        (∀ᵐ (p : unitInterval) ∂(π₀ : Measure unitInterval),
          (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
        (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l) ∧
        r = w1Dist π₁ π₀ } :=
  rfl

/-- Explicit moment-matching pairs supported on `[1/2 - \delta, 1/2 + \delta]` achieving
`W_1(\pi_1, \pi_0) \ge \delta / (9 \pi (L + 1))` (`\label{lemma:w1_max_distance}`). -/
theorem w1_max_distance {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (L : ℕ) :
    ∃ π₁ π₀ : MixingDist,
      (∀ᵐ (p : unitInterval) ∂(π₁ : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
      (∀ᵐ (p : unitInterval) ∂(π₀ : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l) ∧
      δ / (9 * Real.pi * ((L : ℝ) + 1)) ≤ w1Dist π₁ π₀ := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · let pmid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hae : ∀ᵐ (p : unitInterval) ∂(diracMixing pmid : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - (0 : ℝ)) (1 / 2 + 0) := by
      rw [diracMixing_coe, ae_dirac_iff (continuous_subtype_val.measurable measurableSet_Icc)]
      simp [pmid]
    exact ⟨diracMixing pmid, diracMixing pmid, hae, hae, fun _ _ _ ↦ rfl, by simp⟩
  · let a : ℝ := 1 / 2 - δ
    let b : ℝ := 1 / 2 + δ
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hb : b ≤ 1 := by dsimp [b]; linarith
    obtain ⟨ν₁, ν₀, hmom_ν, habs_ν⟩ := exists_momentMatching_abs_ge (δ := 1) zero_le_one L
    let π₁ : MixingDist := rescaleMixing a b ha hab.le hb ν₁
    let π₀ : MixingDist := rescaleMixing a b ha hab.le hb ν₀
    have hae (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
        ∀ᵐ (p : unitInterval) ∂(rescaleMixing a b ha hab.le hb ν : Measure unitInterval),
          (p : ℝ) ∈ Set.Icc a b := by
      rw [rescaleMixing_def]
      refine (ae_map_iff (measurable_rescaleUnitMap a b ha hab.le hb).aemeasurable
        (continuous_subtype_val.measurable measurableSet_Icc)).mpr (ae_of_all _ fun u ↦ ?_)
      rw [rescaleUnitMap_coe]
      exact rescaleMap_mem_I_ab hab.le u.2
    have hrescale (u : ℝ) : rescaleMap a b u = 1 / 2 + δ * u := by
      rw [rescaleMap_apply]; dsimp [a, b]; ring
    have hmom_π : ∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l := by
      intro l _ hlL
      have hmap (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
          unitMoment (rescaleMixing a b ha hab.le hb ν) l =
            ∑ j ∈ Finset.range (l + 1),
              ((l.choose j : ℝ) * δ ^ j * (1 / 2) ^ (l - j)) *
                ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ^ j ∂(ν : Measure _) := by
        have hcont_pow : Continuous (fun p : unitInterval ↦ (p : ℝ) ^ l) := by fun_prop
        rw [unitMoment_def, rescaleMixing_def,
          integral_map (measurable_rescaleUnitMap a b ha hab.le hb).aemeasurable
            hcont_pow.aestronglyMeasurable]
        have hpt (x : Set.Icc (-1 : ℝ) 1) :
            (rescaleUnitMap a b ha hab.le hb x : ℝ) ^ l =
              ∑ j ∈ Finset.range (l + 1),
                ((l.choose j : ℝ) * δ ^ j * (1 / 2) ^ (l - j)) * (x : ℝ) ^ j := by
          rw [rescaleUnitMap_coe, hrescale, add_comm, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow]; ring
        simp_rw [hpt]
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        · intro j _
          exact ((continuous_subtype_val.pow j).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _
      rw [hmap ν₁, hmap ν₀]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hlL
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp
      · rw [hmom_ν j hj_pos hjL]
    have hw1_lb : δ / (9 * Real.pi * ((L : ℝ) + 1)) ≤ w1Dist π₁ π₀ := by
      let f : unitInterval → ℝ := fun p ↦ |(p : ℝ) - 1 / 2|
      have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun p q ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
        simpa [f, sub_sub_sub_cancel_right] using
          abs_abs_sub_abs_le_abs_sub ((p : ℝ) - 1 / 2) ((q : ℝ) - 1 / 2)
      have hf_int (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
          ∫ p : unitInterval, f p ∂(rescaleMixing a b ha hab.le hb ν : Measure unitInterval) =
            δ * ∫ x : Set.Icc (-1 : ℝ) 1, |(x : ℝ)| ∂(ν : Measure _) := by
        rw [rescaleMixing_def,
          integral_map (measurable_rescaleUnitMap a b ha hab.le hb).aemeasurable
            hf.continuous.aestronglyMeasurable]
        have hpt (x : Set.Icc (-1 : ℝ) 1) :
            f (rescaleUnitMap a b ha hab.le hb x) = δ * |(x : ℝ)| := by
          dsimp [f]
          rw [rescaleUnitMap_coe, hrescale, add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        simp_rw [hpt, integral_const_mul]
      have hkr :=
        (le_abs_self _).trans (abs_integral_sub_integral_le_w1Dist hf (π₁ := π₁) (π₀ := π₀))
      rw [hf_int ν₁, hf_int ν₀, ← mul_sub] at hkr
      have hbest : 1 / (9 * Real.pi * ((L : ℝ) + 1)) ≤ 2 * bestPolyApproxAbs 1 L := by
        have h1 := bestPolyApproxAbs_one_ge L
        have h2 : 2 * (1 / (18 * Real.pi * ((L : ℝ) + 1))) = 1 / (9 * Real.pi * ((L : ℝ) + 1)) := by
          field_simp [Real.pi_pos.ne']; ring
        linarith
      calc δ / (9 * Real.pi * ((L : ℝ) + 1))
          = δ * (1 / (9 * Real.pi * ((L : ℝ) + 1))) := by ring
        _ ≤ δ * (2 * bestPolyApproxAbs 1 L) := mul_le_mul_of_nonneg_left hbest hδ_pos.le
        _ ≤ δ * (∫ x : Set.Icc (-1 : ℝ) 1, |(x : ℝ)| ∂(ν₁ : Measure _) -
              ∫ x : Set.Icc (-1 : ℝ) 1, |(x : ℝ)| ∂(ν₀ : Measure _)) :=
            mul_le_mul_of_nonneg_left habs_ν hδ_pos.le
        _ ≤ w1Dist π₁ π₀ := hkr
    exact ⟨π₁, π₀, hae ν₁, hae ν₀, hmom_π, hw1_lb⟩

/-- Supremum lower bound `δ / (9 * π * (L + 1)) ≤ w1MaxDistance δ L` for `δ ∈ [0, 1 / 2]`
(`\label{lemma:w1_max_distance}`, eqs. `(1212)`–`(1214)`). -/
theorem w1MaxDistance_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (L : ℕ) :
    δ / (9 * Real.pi * ((L : ℝ) + 1)) ≤ w1MaxDistance δ L := by
  obtain ⟨π₁, π₀, h1, h0, hmom, hw⟩ := w1_max_distance hδ0 hδhalf L
  have hbdd : BddAbove { r : ℝ | ∃ q₁ q₀ : MixingDist,
      (∀ᵐ (p : unitInterval) ∂(q₁ : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
      (∀ᵐ (p : unitInterval) ∂(q₀ : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment q₁ l = unitMoment q₀ l) ∧
      r = w1Dist q₁ q₀ } :=
    ⟨1, by rintro _ ⟨q₁, q₀, _, _, _, rfl⟩; exact w1Dist_le_one q₁ q₀⟩
  rw [w1MaxDistance_def]
  exact hw.trans (le_csSup hbdd ⟨π₁, π₀, h1, h0, hmom, rfl⟩)

/-- Moment-matching distributions on `[0, 1]` matching moments `1 \dots L` with
`W_1(\pi_1, \pi_0) \ge (1 / (18 \pi)) / (L + 1)`
(`\label{lemma:moment_matching_distributions}`, Proposition 2 of Kong–Valiant 2017). -/
theorem moment_matching_distributions (L : ℕ) :
    ∃ π₁ π₀ : MixingDist,
      (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l) ∧
      (1 / (18 * Real.pi)) / ((L : ℝ) + 1) ≤ w1Dist π₁ π₀ := by
  obtain ⟨π₁, π₀, _, _, hmom, hw⟩ :=
    w1_max_distance (δ := 1 / 2) (by norm_num) le_rfl L
  refine ⟨π₁, π₀, hmom, ?_⟩
  have heq : (1 / (18 * Real.pi)) / ((L : ℝ) + 1) =
      (1 / 2 : ℝ) / (9 * Real.pi * ((L : ℝ) + 1)) := by
    field_simp [Real.pi_pos.ne']; ring
  rw [heq]
  exact hw

/-- Positive-degree moment-matching distributions on `[0, 1]` with `1 \le L` achieving
`W_1(\pi_1, \pi_0) \ge (1 / (36 \pi)) / L` (`\label{lemma:moment_matching_distributions}`). -/
theorem moment_matching_distributions_of_pos {L : ℕ} (hL : 1 ≤ L) :
    ∃ π₁ π₀ : MixingDist,
      (∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l) ∧
      (1 / (36 * Real.pi)) / (L : ℝ) ≤ w1Dist π₁ π₀ := by
  obtain ⟨π₁, π₀, hmom, hw⟩ := moment_matching_distributions L
  refine ⟨π₁, π₀, hmom, ?_⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL_one : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hle : (1 / (36 * Real.pi)) / (L : ℝ) ≤ (1 / (18 * Real.pi)) / ((L : ℝ) + 1) := by
    calc (1 / (36 * Real.pi)) / (L : ℝ)
        = (1 / (18 * Real.pi)) / (2 * (L : ℝ)) := by
          field_simp [Real.pi_pos.ne', hL_pos.ne']; ring
      _ ≤ (1 / (18 * Real.pi)) / ((L : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL_one
  exact hle.trans hw

end MomentMatching

end
end Papers.arxiv_2504_13977
