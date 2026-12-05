module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization
public import Papers.arxiv_2511_18025.KSensitivity
public import Papers.arxiv_2511_18025.CorrelationDegree
public import Papers.arxiv_2511_18025.TightBound

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Repaired Tight Privacy-Leakage Bound for CSDP (Theorem 2 and Appendix C)

This module formalizes the repaired tight privacy-leakage bound (Theorem 2, `thm:tight`, and
Appendix C) of Luo, Zhang, Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy*
(`arXiv:2511.18025v1`), under standard Lean axioms, building on the exact Bayes-chain
factorization `condAged_factorization_r1_r2_r3` from `Papers.arxiv_2511_18025.TightBound`:

1. **Full Bayes-chain ratio and envelopes (`fullRatioG`, `fullGBar`, `fullGUnder`)**:
   Includes the third Bayes-chain factor $R_3$ in $G = R_1 R_2 R_3$ over the positive-product
   support $\Pr[z_{-i} \mid x_{-i}]\Pr[z_i \mid x_i] > 0$, proving $0 \le \underline{G} \le 1 \le
   \bar{G}$ and pointwise upper/lower density bounds for `condAgedPMF`.
2. **Single-user aged total-variation distance (`userAgedCorrDist`) and Repaired Theorem 2**:
   Proves `franMechanism_tight_csdpAt` and `franMechanism_tight_csdpAt_sup` with privacy budget
   $$\varepsilon_S^{\mathrm{tight}} = \sup_{\pi, i, x_{-i}, x_i, x'_i} \left(
     \ln\!\left(\frac{\bar{G}(\pi, x_{-i}, x_i)}{\underline{G}(\pi, x_{-i}, x'_i)}\right) +
     \ln\bigl(1 + \Delta_i(\pi, A_t)(e^{\varepsilon_C} - 1)\bigr)\right).$$
3. **Independence tightening and coupled witness**:
   Proves that under `HasIndependentSources`, $G = 1$ identically ($\bar{G} = \underline{G} = 1$,
   $\ln(\bar{G}/\underline{G}) = 0$), and exhibits an explicit non-degenerate coupled two-user
   system witnessing all hypotheses of `franMechanism_tight_csdpAt` with strict coupling
   ($0 < \underline{G} < 1 < \bar{G}$).
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

section FullBayesEnvelope

variable {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}

/-- Full Appendix C Bayes-chain likelihood-ratio product $G = R_1 R_2 R_3$. -/
noncomputable def fullRatioG (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) : ℝ :=
  ratioR1 π t A hA i x_t z * ratioR2 π t A hA i x_t z * ratioR3 π t A hA i x_t z

/-- Unfolding formula for `fullRatioG`. -/
lemma fullRatioG_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    fullRatioG π t A hA i =
      fun x_t z ↦ ratioR1 π t A hA i x_t z * ratioR2 π t A hA i x_t z *
        ratioR3 π t A hA i x_t z := by
  rfl

/-- Evaluation formula for `fullRatioG`. -/
@[simp, grind =]
lemma fullRatioG_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    fullRatioG π t A hA i x_t z =
      ratioR1 π t A hA i x_t z * ratioR2 π t A hA i x_t z * ratioR3 π t A hA i x_t z := by
  rfl

/-- Nonnegativity of `fullRatioG`. -/
lemma fullRatioG_nonneg (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    0 ≤ fullRatioG π t A hA i x_t z :=
  mul_nonneg (mul_nonneg (ratioR1_nonneg _ _ _ _ _ _ _) (ratioR2_nonneg _ _ _ _ _ _ _))
    (ratioR3_nonneg _ _ _ _ _ _ _)

/-- Conditional aged probability factorization in terms of `fullRatioG`. -/
theorem condAged_factorization_fullRatioG (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) (z : Fin s → 𝒳) :
    (((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)) z).toReal =
      condZ_complGivenX_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 *
        condZ_iGivenX_i π t A hA i (x_t i) (z i) * fullRatioG π t A hA i x_t z := by
  rw [condAged_factorization_r1_r2_r3, fullRatioG_apply]
  ring

private def fullRatioSet (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : Set ℝ :=
  {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
    0 < condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ∧
      r = fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i, z_c))}

private lemma bddAbove_fullRatioSet (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    BddAbove (fullRatioSet π t A hA i x_c x_i) := by
  refine (Set.finite_range fun p : (OtherUsers s i → 𝒳) × 𝒳 ↦
    fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
      ((splitUserEquiv i).symm (p.2, p.1))).bddAbove.mono ?_
  rintro r ⟨z_c, z_i, _, rfl⟩
  exact ⟨(z_c, z_i), rfl⟩

private lemma bddBelow_fullRatioSet (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    BddBelow (fullRatioSet π t A hA i x_c x_i) :=
  ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact fullRatioG_nonneg _ _ _ _ _ _ _⟩

private lemma sliceMarginalReal_symm_le_probX_compl (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ≤ probX_compl π t i x_c := by
  rw [probX_compl_apply]
  exact Finset.single_le_sum
    (f := fun x_i' : 𝒳 ↦ sliceMarginalReal π t ((splitUserEquiv i).symm (x_i', x_c)))
    (fun _ _ ↦ sliceMarginalReal_nonneg _ _ _) (Finset.mem_univ x_i)

private lemma sliceMarginalReal_symm_le_probX_i (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ≤ probX_i π t i x_i := by
  rw [probX_i_apply]
  exact Finset.single_le_sum
    (f := fun x_c' : OtherUsers s i → 𝒳 ↦
      sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c')))
    (fun _ _ ↦ sliceMarginalReal_nonneg _ _ _) (Finset.mem_univ x_c)

private lemma sum_condZ_prod_eq_one (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hxc : 0 < probX_compl π t i x_c) (hxi : 0 < probX_i π t i x_i) :
    (∑ z_c : OtherUsers s i → 𝒳, ∑ z_i : 𝒳,
      condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i) = 1 := by
  have hc := isProbDist_condZ_complGivenX_compl π t A hA i hxc
  have hi := isProbDist_condZ_iGivenX_i π t A hA i hxi
  simp_rw [← Finset.mul_sum, hi.sum_eq_one, mul_one, hc.sum_eq_one]

private lemma nonempty_fullRatioSet (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))) :
    (fullRatioSet π t A hA i x_c x_i).Nonempty := by
  have hxc : 0 < probX_compl π t i x_c :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_compl π t i x_c x_i)
  have hxi : 0 < probX_i π t i x_i :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_i π t i x_c x_i)
  have hsum := sum_condZ_prod_eq_one π t A hA i x_c x_i hxc hxi
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hle : ∀ z_c z_i,
      condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ≤ 0 := by
    intro z_c z_i
    by_contra! hpos
    have hmem : fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i, z_c)) ∈ fullRatioSet π t A hA i x_c x_i :=
      ⟨z_c, z_i, hpos, rfl⟩
    rw [hEmpty] at hmem
    exact hmem
  have hsum_le : (∑ z_c : OtherUsers s i → 𝒳, ∑ z_i : 𝒳,
      condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i) ≤ 0 :=
    Finset.sum_nonpos fun z_c _ ↦ Finset.sum_nonpos fun z_i _ ↦ hle z_c z_i
  linarith

/-- Repaired upper ratio envelope $\bar{G}(\boldsymbol{x}_{-i}, x_i) =
\sup_{\boldsymbol{z}_{-i}, z_i} R_1 R_2 R_3$ over positive-product pairs. -/
noncomputable def fullGBar (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : ℝ :=
  sSup (fullRatioSet π t A hA i x_c x_i)

/-- Unfolding formula for `fullGBar`. -/
lemma fullGBar_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    fullGBar π t A hA i =
      fun x_c x_i ↦ sSup {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ∧
          r = fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c))} := by
  rfl

/-- Evaluation formula for `fullGBar`. -/
@[grind =]
lemma fullGBar_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    fullGBar π t A hA i x_c x_i =
      sSup {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ∧
          r = fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c))} := by
  rfl

/-- Repaired lower ratio envelope $\underline{G}(\boldsymbol{x}_{-i}, x_i) =
\inf_{\boldsymbol{z}_{-i}, z_i} R_1 R_2 R_3$ over positive-product pairs. -/
noncomputable def fullGUnder (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : ℝ :=
  sInf (fullRatioSet π t A hA i x_c x_i)

/-- Unfolding formula for `fullGUnder`. -/
lemma fullGUnder_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    fullGUnder π t A hA i =
      fun x_c x_i ↦ sInf {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ∧
          r = fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c))} := by
  rfl

/-- Evaluation formula for `fullGUnder`. -/
@[grind =]
lemma fullGUnder_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    fullGUnder π t A hA i x_c x_i =
      sInf {r : ℝ | ∃ (z_c : OtherUsers s i → 𝒳) (z_i : 𝒳),
        0 < condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i ∧
          r = fullRatioG π t A hA i ((splitUserEquiv i).symm (x_i, x_c))
            ((splitUserEquiv i).symm (z_i, z_c))} := by
  rfl

/-- Nonnegativity of `fullGBar`. -/
lemma fullGBar_nonneg (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    0 ≤ fullGBar π t A hA i x_c x_i := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, rfl⟩
  exact fullRatioG_nonneg _ _ _ _ _ _ _

/-- Nonnegativity of `fullGUnder`. -/
lemma fullGUnder_nonneg (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    0 ≤ fullGUnder π t A hA i x_c x_i := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, _, rfl⟩
  exact fullRatioG_nonneg _ _ _ _ _ _ _

/-- Pointwise upper bound on the conditional aged snapshot probability via `fullGBar`. -/
lemma condAgedMap_toReal_le_fullGBar_mul (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hx : sliceMarginal π t ((splitUserEquiv i).symm (x_i, x_c)) ≠ 0) (z : Fin s → 𝒳) :
    (((condDatabasePMF π t ((splitUserEquiv i).symm (x_i, x_c)) hx).map
        (franAgedSnapshot t A hA)) z).toReal ≤
      fullGBar π t A hA i x_c x_i *
        (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
          condZ_iGivenX_i π t A hA i x_i (z i)) := by
  let x_t := (splitUserEquiv i).symm (x_i, x_c)
  have hxc : (splitUserEquiv i x_t).2 = x_c := by simp [x_t]
  have hxi : x_t i = x_i := by simp [x_t]
  rw [condAged_factorization_fullRatioG π t A hA i x_t hx z, hxc, hxi]
  have hprod_nn := condZ_prod_nonneg π t A hA i x_t z
  rw [hxc, hxi] at hprod_nn
  rcases eq_or_lt_of_le hprod_nn with h0 | hpos
  · rw [← h0, zero_mul, mul_zero]
  · have hz_symm : (splitUserEquiv i).symm (z i, (splitUserEquiv i z).2) = z :=
      splitUserEquiv_symm_fst_snd i z
    have hmem : fullRatioG π t A hA i x_t z ∈ fullRatioSet π t A hA i x_c x_i := by
      refine ⟨(splitUserEquiv i z).2, z i, hpos, ?_⟩
      simp only [x_t, hz_symm]
    have hle : fullRatioG π t A hA i x_t z ≤ fullGBar π t A hA i x_c x_i :=
      le_csSup (bddAbove_fullRatioSet π t A hA i x_c x_i) hmem
    calc
      (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
            condZ_iGivenX_i π t A hA i x_i (z i)) *
          fullRatioG π t A hA i x_t z
          ≤ (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
              condZ_iGivenX_i π t A hA i x_i (z i)) *
            fullGBar π t A hA i x_c x_i :=
              mul_le_mul_of_nonneg_left hle hpos.le
      _ = fullGBar π t A hA i x_c x_i *
            (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
              condZ_iGivenX_i π t A hA i x_i (z i)) := mul_comm _ _

/-- Pointwise lower bound on the conditional aged snapshot probability via `fullGUnder`. -/
lemma fullGUnder_mul_le_condAgedMap_toReal (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hx : sliceMarginal π t ((splitUserEquiv i).symm (x_i, x_c)) ≠ 0) (z : Fin s → 𝒳) :
    fullGUnder π t A hA i x_c x_i *
        (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
          condZ_iGivenX_i π t A hA i x_i (z i)) ≤
      (((condDatabasePMF π t ((splitUserEquiv i).symm (x_i, x_c)) hx).map
        (franAgedSnapshot t A hA)) z).toReal := by
  let x_t := (splitUserEquiv i).symm (x_i, x_c)
  have hxc : (splitUserEquiv i x_t).2 = x_c := by simp [x_t]
  have hxi : x_t i = x_i := by simp [x_t]
  rw [condAged_factorization_fullRatioG π t A hA i x_t hx z, hxc, hxi]
  have hprod_nn := condZ_prod_nonneg π t A hA i x_t z
  rw [hxc, hxi] at hprod_nn
  rcases eq_or_lt_of_le hprod_nn with h0 | hpos
  · rw [← h0, zero_mul, mul_zero]
  · have hz_symm : (splitUserEquiv i).symm (z i, (splitUserEquiv i z).2) = z :=
      splitUserEquiv_symm_fst_snd i z
    have hmem : fullRatioG π t A hA i x_t z ∈ fullRatioSet π t A hA i x_c x_i := by
      refine ⟨(splitUserEquiv i z).2, z i, hpos, ?_⟩
      simp only [x_t, hz_symm]
    have hle : fullGUnder π t A hA i x_c x_i ≤ fullRatioG π t A hA i x_t z :=
      csInf_le (bddBelow_fullRatioSet π t A hA i x_c x_i) hmem
    calc
      fullGUnder π t A hA i x_c x_i *
          (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
            condZ_iGivenX_i π t A hA i x_i (z i))
          ≤ fullRatioG π t A hA i x_t z *
              (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
                condZ_iGivenX_i π t A hA i x_i (z i)) :=
              mul_le_mul_of_nonneg_right hle hpos.le
      _ = (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
              condZ_iGivenX_i π t A hA i x_i (z i)) *
            fullRatioG π t A hA i x_t z := mul_comm _ _

private lemma sum_condAgedMap_toReal_eq_one (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    ∑ z : Fin s → 𝒳,
      (((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)) z).toReal = 1 := by
  have hsum := ENNReal.tsum_toReal_eq
    (fun z : Fin s → 𝒳 ↦
      ((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)).apply_ne_top z)
  rw [((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)).tsum_coe,
    ENNReal.toReal_one, tsum_fintype] at hsum
  exact hsum.symm

/-- Whenever `0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))`, the upper envelope
satisfies `1 ≤ fullGBar π t A hA i x_c x_i`. -/
lemma one_le_fullGBar (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))) :
    1 ≤ fullGBar π t A hA i x_c x_i := by
  have hx : sliceMarginal π t ((splitUserEquiv i).symm (x_i, x_c)) ≠ 0 := by
    intro h0; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at hm; exact lt_irrefl 0 hm
  have hxc : 0 < probX_compl π t i x_c :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_compl π t i x_c x_i)
  have hxi : 0 < probX_i π t i x_i :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_i π t i x_c x_i)
  have hsum1 := sum_condAgedMap_toReal_eq_one π t A hA ((splitUserEquiv i).symm (x_i, x_c)) hx
  have hsum_prod : (∑ z : Fin s → 𝒳,
      condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
        condZ_iGivenX_i π t A hA i x_i (z i)) = 1 := by
    rw [← Equiv.sum_comp (splitUserEquiv i).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hsimp : (∑ x : OtherUsers s i → 𝒳, ∑ x_1 : 𝒳,
        condZ_complGivenX_compl π t A hA i x_c
          ((splitUserEquiv i) ((splitUserEquiv i).symm (x_1, x))).2 *
          condZ_iGivenX_i π t A hA i x_i ((splitUserEquiv i).symm (x_1, x) i)) =
        ∑ z_c : OtherUsers s i → 𝒳, ∑ z_i : 𝒳,
          condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
      rw [(splitUserEquiv i).apply_symm_apply, splitUserEquiv_symm_apply_self]
    rw [hsimp]
    exact sum_condZ_prod_eq_one π t A hA i x_c x_i hxc hxi
  calc
    (1 : ℝ) = ∑ z : Fin s → 𝒳,
        (((condDatabasePMF π t ((splitUserEquiv i).symm (x_i, x_c)) hx).map
          (franAgedSnapshot t A hA)) z).toReal := hsum1.symm
    _ ≤ ∑ z : Fin s → 𝒳,
        fullGBar π t A hA i x_c x_i *
          (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
            condZ_iGivenX_i π t A hA i x_i (z i)) :=
      Finset.sum_le_sum fun z _ ↦
        condAgedMap_toReal_le_fullGBar_mul π t A hA i x_c x_i hx z
    _ = fullGBar π t A hA i x_c x_i *
        ∑ z : Fin s → 𝒳,
          condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
            condZ_iGivenX_i π t A hA i x_i (z i) :=
      (Finset.mul_sum _ _ _).symm
    _ = fullGBar π t A hA i x_c x_i := by rw [hsum_prod, mul_one]

/-- Whenever `0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))`, the lower envelope
satisfies `fullGUnder π t A hA i x_c x_i ≤ 1`. -/
lemma fullGUnder_le_one (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳)
    (hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))) :
    fullGUnder π t A hA i x_c x_i ≤ 1 := by
  have hx : sliceMarginal π t ((splitUserEquiv i).symm (x_i, x_c)) ≠ 0 := by
    intro h0; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at hm; exact lt_irrefl 0 hm
  have hxc : 0 < probX_compl π t i x_c :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_compl π t i x_c x_i)
  have hxi : 0 < probX_i π t i x_i :=
    hm.trans_le (sliceMarginalReal_symm_le_probX_i π t i x_c x_i)
  have hsum1 := sum_condAgedMap_toReal_eq_one π t A hA ((splitUserEquiv i).symm (x_i, x_c)) hx
  have hsum_prod : (∑ z : Fin s → 𝒳,
      condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
        condZ_iGivenX_i π t A hA i x_i (z i)) = 1 := by
    rw [← Equiv.sum_comp (splitUserEquiv i).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hsimp : (∑ x : OtherUsers s i → 𝒳, ∑ x_1 : 𝒳,
        condZ_complGivenX_compl π t A hA i x_c
          ((splitUserEquiv i) ((splitUserEquiv i).symm (x_1, x))).2 *
          condZ_iGivenX_i π t A hA i x_i ((splitUserEquiv i).symm (x_1, x) i)) =
        ∑ z_c : OtherUsers s i → 𝒳, ∑ z_i : 𝒳,
          condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i x_i z_i := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
      rw [(splitUserEquiv i).apply_symm_apply, splitUserEquiv_symm_apply_self]
    rw [hsimp]
    exact sum_condZ_prod_eq_one π t A hA i x_c x_i hxc hxi
  calc
    fullGUnder π t A hA i x_c x_i =
        fullGUnder π t A hA i x_c x_i *
          ∑ z : Fin s → 𝒳,
            condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
              condZ_iGivenX_i π t A hA i x_i (z i) := by
      rw [hsum_prod, mul_one]
    _ = ∑ z : Fin s → 𝒳,
        fullGUnder π t A hA i x_c x_i *
          (condZ_complGivenX_compl π t A hA i x_c (splitUserEquiv i z).2 *
            condZ_iGivenX_i π t A hA i x_i (z i)) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ z : Fin s → 𝒳,
        (((condDatabasePMF π t ((splitUserEquiv i).symm (x_i, x_c)) hx).map
          (franAgedSnapshot t A hA)) z).toReal :=
      Finset.sum_le_sum fun z _ ↦
        fullGUnder_mul_le_condAgedMap_toReal π t A hA i x_c x_i hx z
    _ = 1 := hsum1

end FullBayesEnvelope

section RepairedTightBound

variable {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}

/-- Maximal single-user conditional aged total-variation distance
$\Delta_i(\pi, A_t) = \max_{x_i, x'_i} \delta(\Pr[z_i \mid x_i], \Pr[z_i \mid x'_i])$. -/
noncomputable def userAgedCorrDist (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) : ℝ :=
  sSup {r : ℝ | ∃ (x_i x'_i : 𝒳)
    (_ : 0 < probX_i π t i x_i) (_ : 0 < probX_i π t i x'_i),
    r = finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i)}

/-- Unfolding formula for `userAgedCorrDist`. -/
lemma userAgedCorrDist_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    userAgedCorrDist π t A hA i =
      sSup {r : ℝ | ∃ (x_i x'_i : 𝒳)
        (_ : 0 < probX_i π t i x_i) (_ : 0 < probX_i π t i x'_i),
        r = finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i)} := by
  rfl

/-- Evaluation formula for `userAgedCorrDist`. -/
@[grind =]
lemma userAgedCorrDist_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    userAgedCorrDist π t A hA i =
      sSup {r : ℝ | ∃ (x_i x'_i : 𝒳)
        (_ : 0 < probX_i π t i x_i) (_ : 0 < probX_i π t i x'_i),
        r = finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i)} := by
  rfl

private lemma finTvDist_condZ_iGivenX_i_le_one (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) {x_i x'_i : 𝒳}
    (hx : 0 < probX_i π t i x_i) (hx' : 0 < probX_i π t i x'_i) :
    finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i) ≤ 1 := by
  have hp := isProbDist_condZ_iGivenX_i π t A hA i hx
  have hq := isProbDist_condZ_iGivenX_i π t A hA i hx'
  rw [finTvDist_apply]
  have hsum : ∑ ω : 𝒳,
      |condZ_iGivenX_i π t A hA i x_i ω - condZ_iGivenX_i π t A hA i x'_i ω| ≤
        ∑ ω : 𝒳, (condZ_iGivenX_i π t A hA i x_i ω + condZ_iGivenX_i π t A hA i x'_i ω) := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    calc
      |condZ_iGivenX_i π t A hA i x_i ω - condZ_iGivenX_i π t A hA i x'_i ω|
          ≤ |condZ_iGivenX_i π t A hA i x_i ω| + |condZ_iGivenX_i π t A hA i x'_i ω| :=
            abs_sub _ _
      _ = condZ_iGivenX_i π t A hA i x_i ω + condZ_iGivenX_i π t A hA i x'_i ω := by
            rw [abs_of_nonneg (hp.nonneg ω), abs_of_nonneg (hq.nonneg ω)]
  rw [Finset.sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one] at hsum
  linarith

private lemma bddAbove_userAgedCorrDist (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    BddAbove {r : ℝ | ∃ (x_i x'_i : 𝒳)
      (_ : 0 < probX_i π t i x_i) (_ : 0 < probX_i π t i x'_i),
      r = finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨x_i, x'_i, hx, hx', hEq⟩
  exact hEq ▸ finTvDist_condZ_iGivenX_i_le_one π t A hA i hx hx'

/-- Nonnegativity of `userAgedCorrDist`. -/
lemma userAgedCorrDist_nonneg (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    0 ≤ userAgedCorrDist π t A hA i := by
  rw [userAgedCorrDist_apply]
  exact Real.sSup_nonneg (by rintro r ⟨_, _, _, _, rfl⟩; exact finTvDist_nonneg _ _)

/-- Unit upper bound `userAgedCorrDist π t A hA i ≤ 1`. -/
lemma userAgedCorrDist_le_one (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    userAgedCorrDist π t A hA i ≤ 1 := by
  rw [userAgedCorrDist_apply]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨x_i, x'_i, hx, hx', hEq⟩
  exact hEq ▸ finTvDist_condZ_iGivenX_i_le_one π t A hA i hx hx'

/-- Every pairwise single-user conditional aged TV distance is bounded by `userAgedCorrDist`. -/
lemma finTvDist_condZ_iGivenX_i_le (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) {x_i x'_i : 𝒳}
    (hx : 0 < probX_i π t i x_i) (hx' : 0 < probX_i π t i x'_i) :
    finTvDist (condZ_iGivenX_i π t A hA i x_i) (condZ_iGivenX_i π t A hA i x'_i) ≤
      userAgedCorrDist π t A hA i := by
  rw [userAgedCorrDist_apply]
  exact le_csSup (bddAbove_userAgedCorrDist π t A hA i) ⟨x_i, x'_i, hx, hx', rfl⟩

/-- Pairwise repaired tight privacy leakage bound for `(π, i, x_c, x_i, x'_i)`:
$$\ln\!\left(\frac{\bar{G}(\pi, x_{-i}, x_i)}{\underline{G}(\pi, x_{-i}, x'_i)}\right) +
  \ln\bigl(1 + \Delta_i(\pi, A_t)(e^{\varepsilon_C} - 1)\bigr).$$ -/
noncomputable def repairedTightPairBound (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳)
    (x_i x'_i : 𝒳) (ε_C : ℝ) : ℝ :=
  Real.log (fullGBar π t A hA i x_c x_i / fullGUnder π t A hA i x_c x'_i) +
    Real.log (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1))

/-- Unfolding formula for `repairedTightPairBound`. -/
lemma repairedTightPairBound_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳)
    (x_i x'_i : 𝒳) (ε_C : ℝ) :
    repairedTightPairBound π t A hA i x_c x_i x'_i ε_C =
      Real.log (fullGBar π t A hA i x_c x_i / fullGUnder π t A hA i x_c x'_i) +
        Real.log (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) := by
  rfl

/-- Evaluation formula for `repairedTightPairBound`. -/
@[simp, grind =]
lemma repairedTightPairBound_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳)
    (x_i x'_i : 𝒳) (ε_C : ℝ) :
    repairedTightPairBound π t A hA i x_c x_i x'_i ε_C =
      Real.log (fullGBar π t A hA i x_c x_i / fullGUnder π t A hA i x_c x'_i) +
        Real.log (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) := by
  rfl

/-- Nonnegativity of `repairedTightPairBound` on positive-support pairs with `0 < fullGUnder`
and `0 ≤ ε_C`. -/
lemma repairedTightPairBound_nonneg (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_c : OtherUsers s i → 𝒳)
    (x_i x'_i : 𝒳) {ε_C : ℝ} (hε : 0 ≤ ε_C)
    (hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)))
    (hm' : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)))
    (hg : 0 < fullGUnder π t A hA i x_c x'_i) :
    0 ≤ repairedTightPairBound π t A hA i x_c x_i x'_i ε_C := by
  have hbar := one_le_fullGBar π t A hA i x_c x_i hm
  have hunder := fullGUnder_le_one π t A hA i x_c x'_i hm'
  have hratio : 1 ≤ fullGBar π t A hA i x_c x_i / fullGUnder π t A hA i x_c x'_i :=
    (one_le_div hg).mpr (hunder.trans hbar)
  rw [repairedTightPairBound_apply]
  exact add_nonneg (Real.log_nonneg hratio)
    (PaperLib.InformationTheory.log_one_add_mul_exp_sub_one_nonneg
      (userAgedCorrDist_nonneg π t A hA i) hε)

/-- Family-wide repaired tight privacy leakage bound $\varepsilon_S^{\mathrm{tight}}(\Lambda,
\boldsymbol{A}_t, \varepsilon_C)$ taking the supremum of `repairedTightPairBound` over
all $\pi \in \Lambda$ and neighbouring pairs. -/
noncomputable def repairedTightLeakage (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (ε_C : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
    0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
    0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
    r = repairedTightPairBound π t A hA i x_c x_i x'_i ε_C}

/-- Unfolding formula for `repairedTightLeakage`. -/
lemma repairedTightLeakage_def (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (ε_C : ℝ) :
    repairedTightLeakage Λ t A hA ε_C =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
        r = repairedTightPairBound π t A hA i x_c x_i x'_i ε_C} := by
  rfl

/-- Evaluation formula for `repairedTightLeakage`. -/
@[grind =]
lemma repairedTightLeakage_apply (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (ε_C : ℝ) :
    repairedTightLeakage Λ t A hA ε_C =
      sSup {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
        0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
        r = repairedTightPairBound π t A hA i x_c x_i x'_i ε_C} := by
  rfl

/-- Nonnegativity of `repairedTightLeakage` when `0 ≤ ε_C` and `0 < fullGUnder` on positive
slices. -/
lemma repairedTightLeakage_nonneg (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) {ε_C : ℝ} (hε : 0 ≤ ε_C)
    (hPos : ∀ π ∈ Λ, ∀ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) →
      0 < fullGUnder π t A hA i x_c x_i) :
    0 ≤ repairedTightLeakage Λ t A hA ε_C := by
  rw [repairedTightLeakage_apply]
  refine Real.sSup_nonneg ?_
  rintro r ⟨π, hπ, i, x_c, x_i, x'_i, hm, hm', rfl⟩
  exact repairedTightPairBound_nonneg π t A hA i x_c x_i x'_i hε hm hm'
    (hPos π hπ i x_c x'_i hm')

private lemma condMechanismOutput_fran_real_eq [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ j, A j ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0)
    (i : Fin s) {E : Set (Fin d → ℝ)} (hEm : MeasurableSet E) :
    (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx).real E =
      ∑ z_c : OtherUsers s i → 𝒳, ∑ z_i : 𝒳,
        (condAgedPMF π t A hA x_t hx ((splitUserEquiv i).symm (z_i, z_c))).toReal *
          (laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))).real E := by
  rw [franMechanism_condOutput_eq_condAgedPMF, measureReal_def,
    Measure.bind_apply hEm (measurable_of_countable _).aemeasurable, lintegral_fintype]
  have hterm : ∀ z : Fin s → 𝒳,
      laplaceMechanism f Δ ε_C z E * (condAgedPMF π t A hA x_t hx).toMeasure {z} =
        ENNReal.ofReal ((condAgedPMF π t A hA x_t hx z).toReal *
          (laplaceMechanism f Δ ε_C z).real E) := fun z ↦ by
    have _ := isProbabilityMeasure_laplaceMechanism f hΔ hε z
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), measureReal_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg),
    ← Equiv.sum_comp (splitUserEquiv i).symm, Fintype.sum_prod_type, Finset.sum_comm]

private lemma isProbDist_bind_laplace_real_eq [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (i : Fin s) (z_c : OtherUsers s i → 𝒳) {p : 𝒳 → ℝ} (hp : IsProbDist p)
    {E : Set (Fin d → ℝ)} (hEm : MeasurableSet E) :
    (hp.toPMF.toMeasure.bind
        (fun z_i : 𝒳 ↦ laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c)))).real E =
      ∑ z_i : 𝒳,
        p z_i * (laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))).real E := by
  let K : 𝒳 → Measure (Fin d → ℝ) :=
    fun z_i ↦ laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))
  rw [measureReal_def, Measure.bind_apply hEm (measurable_of_countable K).aemeasurable,
    lintegral_fintype]
  have hterm : ∀ z_i : 𝒳,
      K z_i E * hp.toPMF.toMeasure {z_i} = ENNReal.ofReal (p z_i * (K z_i).real E) := fun z_i ↦ by
    have _ := isProbabilityMeasure_laplaceMechanism f hΔ hε ((splitUserEquiv i).symm (z_i, z_c))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp.toPMF_apply,
      measureReal_def, ENNReal.ofReal_mul (hp.nonneg z_i),
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun z_i _ ↦
    mul_nonneg (hp.nonneg z_i) measureReal_nonneg)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun z_i _ ↦
    mul_nonneg (hp.nonneg z_i) measureReal_nonneg)

private lemma inner_sum_le_of_finTvDist [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) {Δ ε_C : ℝ}
    (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ) (hε : 0 < ε_C)
    (i : Fin s) (z_c : OtherUsers s i → 𝒳) {p q : 𝒳 → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {δ : ℝ} (hTV : finTvDist p q ≤ δ)
    {E : Set (Fin d → ℝ)} (hEm : MeasurableSet E) :
    (∑ z_i : 𝒳, p z_i * (laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))).real E) ≤
      (1 + δ * (Real.exp ε_C - 1)) *
        ∑ z_i : 𝒳,
          q z_i * (laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))).real E := by
  have hΔ_pos : 0 < Δ := hs1.trans_le hΔ
  let K : 𝒳 → Measure (Fin d → ℝ) :=
    fun z_i ↦ laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))
  have hKprob : ∀ z_i, IsProbabilityMeasure (K z_i) := fun z_i ↦
    isProbabilityMeasure_laplaceMechanism f hΔ_pos hε ((splitUserEquiv i).symm (z_i, z_c))
  have hKdp : ∀ z_i z'_i, IsApproxIndistinguishable ε_C 0 (K z_i) (K z'_i) := by
    intro z_i z'_i
    by_cases hz : z_i = z'_i
    · subst hz
      exact isApproxIndistinguishable_refl (K z_i) hε.le le_rfl
    · have hHam : HammingDistOne
          ((splitUserEquiv i).symm (z_i, z_c)) ((splitUserEquiv i).symm (z'_i, z_c)) := by
        rw [hammingDistOne_iff]
        refine ⟨i, by simp [hz], fun j hj ↦ ?_⟩
        simp [splitUserEquiv_symm_apply_ne i _ z_c hj]
      have hL1 : HasL1Sensitivity HammingDistOne f Δ := by
        classical
        exact (hasL1Sensitivity_iff _ _ _).mpr ⟨hΔ_pos.le, fun _ _ hx ↦
          (l1DistVec_le_exactSliceSensitivity f
            (hammingDistOne_iff_hammingDist_eq_one.mp hx)).trans hΔ⟩
      exact (isPureDPAdj_iff _ _ _).mp (isPureDPAdj_laplaceMechanism f hΔ_pos hε hL1) hHam
  have hAmp :=
    PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_isProbDist_finTvDist_le
      hp hq hKprob hε.le hTV hKdp
  have hReal := ((hAmp.approxIndistinguishableReal hEm).1)
  have hδ_nn : 0 ≤ δ := (finTvDist_nonneg p q).trans hTV
  have hexp_nn : 0 ≤ Real.exp ε_C - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
  have hpos : 0 < 1 + δ * (Real.exp ε_C - 1) := by linarith [mul_nonneg hδ_nn hexp_nn]
  rw [add_zero, Real.exp_log hpos,
    isProbDist_bind_laplace_real_eq f hΔ_pos hε i z_c hp hEm,
    isProbDist_bind_laplace_real_eq f hΔ_pos hε i z_c hq hEm] at hReal
  exact hReal

/-- **Repaired Theorem 2 (Tight privacy-leakage bound)**: if `0 < exactSliceSensitivity 1 f ≤ Δ`,
`0 < ε_C`, `0 < fullGUnder` on every positive-probability slice, and `repairedTightPairBound ≤ ε_S`
across all $\pi \in \Lambda$ and single-user variations $(x_{-i}, x_i) \leftrightarrow
(x_{-i}, x'_i)$, then FRAN satisfies $(\varepsilon_S, \Lambda)$-CSDP at time slot `t`. -/
theorem franMechanism_tight_csdpAt [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) (ε_S : ℝ)
    (hPos : ∀ π ∈ Λ, ∀ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) →
      0 < fullGUnder π t A hA i x_c x_i)
    (hBound : ∀ π ∈ Λ, ∀ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) →
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) →
      repairedTightPairBound π t A hA i x_c x_i x'_i ε_C ≤ ε_S) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA) ε_S Λ := by
  have hΔ_pos : 0 < Δ := hs1.trans_le hΔ
  have hOneSide : ∀ π ∈ Λ, ∀ (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
      ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0)
        {E : Set (Fin d → ℝ)}, MeasurableSet E →
        (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx).real E ≤
          Real.exp ε_S *
            (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E := by
    intro π hπ x_t x'_t hHam hx hx' E hEm
    obtain ⟨i, _, hOutside⟩ := (hammingDistOne_iff x_t x'_t).mp hHam
    let x_c : OtherUsers s i → 𝒳 := (splitUserEquiv i x_t).2
    have hxc' : (splitUserEquiv i x'_t).2 = x_c := by
      ext j
      exact (hOutside j.val j.ne).symm
    have hxt_eq : (splitUserEquiv i).symm (x_t i, x_c) = x_t :=
      splitUserEquiv_symm_fst_snd i x_t
    have hxt'_eq : (splitUserEquiv i).symm (x'_t i, x_c) = x'_t := by
      rw [← hxc']
      exact splitUserEquiv_symm_fst_snd i x'_t
    have hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_t i, x_c)) := by
      rw [hxt_eq]
      exact sliceMarginalReal_pos_of_ne_zero π t hx
    have hm' : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_t i, x_c)) := by
      rw [hxt'_eq]
      exact sliceMarginalReal_pos_of_ne_zero π t hx'
    have hx_symm : sliceMarginal π t ((splitUserEquiv i).symm (x_t i, x_c)) ≠ 0 := by
      rwa [hxt_eq]
    have hx'_symm : sliceMarginal π t ((splitUserEquiv i).symm (x'_t i, x_c)) ≠ 0 := by
      rwa [hxt'_eq]
    have hxc_pos : 0 < probX_compl π t i x_c :=
      hm.trans_le (sliceMarginalReal_symm_le_probX_compl π t i x_c (x_t i))
    have hxi_pos : 0 < probX_i π t i (x_t i) :=
      hm.trans_le (sliceMarginalReal_symm_le_probX_i π t i x_c (x_t i))
    have hxi'_pos : 0 < probX_i π t i (x'_t i) :=
      hm'.trans_le (sliceMarginalReal_symm_le_probX_i π t i x_c (x'_t i))
    have hProbCompl := isProbDist_condZ_complGivenX_compl π t A hA i hxc_pos
    have hProbI := isProbDist_condZ_iGivenX_i π t A hA i hxi_pos
    have hProbI' := isProbDist_condZ_iGivenX_i π t A hA i hxi'_pos
    let L : (OtherUsers s i → 𝒳) → 𝒳 → ℝ := fun z_c z_i ↦
      (laplaceMechanism f Δ ε_C ((splitUserEquiv i).symm (z_i, z_c))).real E
    have hL_nn : ∀ z_c z_i, 0 ≤ L z_c z_i := fun _ _ ↦ measureReal_nonneg
    have hUpper : (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx).real E ≤
        fullGBar π t A hA i x_c (x_t i) *
          ∑ z_c : OtherUsers s i → 𝒳,
            condZ_complGivenX_compl π t A hA i x_c z_c *
              ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x_t i) z_i * L z_c z_i := by
      rw [condMechanismOutput_fran_real_eq π f hΔ_pos hε t A hA x_t hx i hEm, Finset.mul_sum]
      refine Finset.sum_le_sum fun z_c _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun z_i _ ↦ ?_
      have hpoint : (condAgedPMF π t A hA x_t hx ((splitUserEquiv i).symm (z_i, z_c))).toReal ≤
          fullGBar π t A hA i x_c (x_t i) *
            (condZ_complGivenX_compl π t A hA i x_c z_c *
              condZ_iGivenX_i π t A hA i (x_t i) z_i) := by
        have hle := condAgedMap_toReal_le_fullGBar_mul π t A hA i x_c (x_t i) hx_symm
          ((splitUserEquiv i).symm (z_i, z_c))
        simp only [splitUserEquiv_symm_apply_self] at hle
        rw [condAgedPMF_def]
        simpa [hxt_eq] using hle
      calc
        (condAgedPMF π t A hA x_t hx ((splitUserEquiv i).symm (z_i, z_c))).toReal * L z_c z_i
            ≤ (fullGBar π t A hA i x_c (x_t i) *
                (condZ_complGivenX_compl π t A hA i x_c z_c *
                  condZ_iGivenX_i π t A hA i (x_t i) z_i)) * L z_c z_i :=
              mul_le_mul_of_nonneg_right hpoint (hL_nn z_c z_i)
        _ = fullGBar π t A hA i x_c (x_t i) *
              (condZ_complGivenX_compl π t A hA i x_c z_c *
                (condZ_iGivenX_i π t A hA i (x_t i) z_i * L z_c z_i)) := by ring
    have hLower : fullGUnder π t A hA i x_c (x'_t i) *
          ∑ z_c : OtherUsers s i → 𝒳,
            condZ_complGivenX_compl π t A hA i x_c z_c *
              ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i ≤
        (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E := by
      rw [condMechanismOutput_fran_real_eq π f hΔ_pos hε t A hA x'_t hx' i hEm, Finset.mul_sum]
      refine Finset.sum_le_sum fun z_c _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun z_i _ ↦ ?_
      have hpoint : fullGUnder π t A hA i x_c (x'_t i) *
            (condZ_complGivenX_compl π t A hA i x_c z_c *
              condZ_iGivenX_i π t A hA i (x'_t i) z_i) ≤
          (condAgedPMF π t A hA x'_t hx' ((splitUserEquiv i).symm (z_i, z_c))).toReal := by
        have hle := fullGUnder_mul_le_condAgedMap_toReal π t A hA i x_c (x'_t i) hx'_symm
          ((splitUserEquiv i).symm (z_i, z_c))
        simp only [splitUserEquiv_symm_apply_self] at hle
        rw [condAgedPMF_def]
        simpa [hxt'_eq] using hle
      calc
        fullGUnder π t A hA i x_c (x'_t i) *
            (condZ_complGivenX_compl π t A hA i x_c z_c *
              (condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i))
            = (fullGUnder π t A hA i x_c (x'_t i) *
                (condZ_complGivenX_compl π t A hA i x_c z_c *
                  condZ_iGivenX_i π t A hA i (x'_t i) z_i)) * L z_c z_i := by ring
        _ ≤ (condAgedPMF π t A hA x'_t hx' ((splitUserEquiv i).symm (z_i, z_c))).toReal *
              L z_c z_i :=
            mul_le_mul_of_nonneg_right hpoint (hL_nn z_c z_i)
    have hTV := finTvDist_condZ_iGivenX_i_le π t A hA i hxi_pos hxi'_pos
    have hMid :
        (∑ z_c : OtherUsers s i → 𝒳,
          condZ_complGivenX_compl π t A hA i x_c z_c *
            ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x_t i) z_i * L z_c z_i) ≤
        (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) *
          ∑ z_c : OtherUsers s i → 𝒳,
            condZ_complGivenX_compl π t A hA i x_c z_c *
              ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z_c _ ↦ ?_
      have hInner := inner_sum_le_of_finTvDist f hs1 hΔ hε i z_c hProbI hProbI' hTV hEm
      have hzc_nn := hProbCompl.nonneg z_c
      calc
        condZ_complGivenX_compl π t A hA i x_c z_c *
            ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x_t i) z_i * L z_c z_i
            ≤ condZ_complGivenX_compl π t A hA i x_c z_c *
                ((1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) *
                  ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i) :=
              mul_le_mul_of_nonneg_left hInner hzc_nn
        _ = (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) *
              (condZ_complGivenX_compl π t A hA i x_c z_c *
                ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i) := by ring
    have hg_under_pos : 0 < fullGUnder π t A hA i x_c (x'_t i) := hPos π hπ i x_c (x'_t i) hm'
    have hg_bar_pos : 0 < fullGBar π t A hA i x_c (x_t i) :=
      zero_lt_one.trans_le (one_le_fullGBar π t A hA i x_c (x_t i) hm)
    have hΔi_nn : 0 ≤ userAgedCorrDist π t A hA i := userAgedCorrDist_nonneg π t A hA i
    have hexp_nn : 0 ≤ Real.exp ε_C - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
    have hamp_pos : 0 < 1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1) := by nlinarith
    have hdiv_pos : 0 < fullGBar π t A hA i x_c (x_t i) / fullGUnder π t A hA i x_c (x'_t i) :=
      div_pos hg_bar_pos hg_under_pos
    have hLower_div :
        (∑ z_c : OtherUsers s i → 𝒳,
          condZ_complGivenX_compl π t A hA i x_c z_c *
            ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i) ≤
        (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E /
          fullGUnder π t A hA i x_c (x'_t i) :=
      (le_div_iff₀' hg_under_pos).mpr hLower
    have hExpEq :
        Real.exp (repairedTightPairBound π t A hA i x_c (x_t i) (x'_t i) ε_C) =
          (fullGBar π t A hA i x_c (x_t i) / fullGUnder π t A hA i x_c (x'_t i)) *
            (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) := by
      rw [repairedTightPairBound_apply, Real.exp_add, Real.exp_log hdiv_pos, Real.exp_log hamp_pos]
    have hExpLe :
        Real.exp (repairedTightPairBound π t A hA i x_c (x_t i) (x'_t i) ε_C) ≤ Real.exp ε_S :=
      Real.exp_le_exp.mpr (hBound π hπ i x_c (x_t i) (x'_t i) hm hm')
    calc
      (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx).real E
          ≤ fullGBar π t A hA i x_c (x_t i) *
              ∑ z_c : OtherUsers s i → 𝒳,
                condZ_complGivenX_compl π t A hA i x_c z_c *
                  ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x_t i) z_i * L z_c z_i := hUpper
      _ ≤ fullGBar π t A hA i x_c (x_t i) *
            ((1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) *
              ∑ z_c : OtherUsers s i → 𝒳,
                condZ_complGivenX_compl π t A hA i x_c z_c *
                  ∑ z_i : 𝒳, condZ_iGivenX_i π t A hA i (x'_t i) z_i * L z_c z_i) :=
            mul_le_mul_of_nonneg_left hMid hg_bar_pos.le
      _ ≤ fullGBar π t A hA i x_c (x_t i) *
            ((1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) *
              ((condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E /
                fullGUnder π t A hA i x_c (x'_t i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hLower_div hamp_pos.le) hg_bar_pos.le
      _ = Real.exp (repairedTightPairBound π t A hA i x_c (x_t i) (x'_t i) ε_C) *
            (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E := by
          rw [hExpEq]; ring
      _ ≤ Real.exp ε_S *
            (condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x'_t hx').real E :=
          mul_le_mul_of_nonneg_right hExpLe measureReal_nonneg
  rw [isCSDPAt_iff]
  intro π hπ x_t x'_t hHam hx hx'
  have _ := isProbabilityMeasure_condMechanismOutput π (franMechanism f Δ ε_C t A hA)
    (measurable_of_countable _)
    (fun X ↦ isProbabilityMeasure_franMechanism f hΔ_pos hε t A hA X) t x_t hx
  have _ := isProbabilityMeasure_condMechanismOutput π (franMechanism f Δ ε_C t A hA)
    (measurable_of_countable _)
    (fun X ↦ isProbabilityMeasure_franMechanism f hΔ_pos hε t A hA X) t x'_t hx'
  rw [isApproxIndistinguishable_iff_forall]
  intro E hEm
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hOneSide π hπ x_t x'_t hHam hx hx' hEm,
    hOneSide π hπ x'_t x_t hHam.symm hx' hx hEm⟩

/-- Supremum form of Repaired Theorem 2: under `0 < fullGUnder` and bounded `repairedTightPairBound`
over `Λ`, FRAN satisfies `(repairedTightLeakage Λ t A hA ε_C, Λ)`-CSDP at time slot `t`. -/
theorem franMechanism_tight_csdpAt_sup [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hPos : ∀ π ∈ Λ, ∀ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) →
      0 < fullGUnder π t A hA i x_c x_i)
    (hBdd : BddAbove {r : ℝ | ∃ π ∈ Λ, ∃ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) ∧
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)) ∧
      r = repairedTightPairBound π t A hA i x_c x_i x'_i ε_C}) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA) (repairedTightLeakage Λ t A hA ε_C) Λ := by
  refine franMechanism_tight_csdpAt f hs1 hΔ hε t A hA Λ
    (repairedTightLeakage Λ t A hA ε_C) hPos ?_
  intro π hπ i x_c x_i x'_i hm hm'
  rw [repairedTightLeakage_apply]
  exact le_csSup hBdd ⟨π, hπ, i, x_c, x_i, x'_i, hm, hm', rfl⟩

/-- Singleton specialization of Repaired Theorem 2 (`Λ = {π}`): `BddAbove` holds automatically
since `(i, x_c, x_i, x'_i)` ranges over a finite type. -/
theorem franMechanism_tight_csdpAt_singleton [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    (hε : 0 < ε_C) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (π : PMF (Fin T → Fin s → 𝒳))
    (hPos : ∀ (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳),
      0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) →
      0 < fullGUnder π t A hA i x_c x_i) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA) (repairedTightLeakage {π} t A hA ε_C) {π} := by
  refine franMechanism_tight_csdpAt_sup f hs1 hΔ hε t A hA {π}
    (fun π' hπ' ↦ by rw [Set.mem_singleton_iff] at hπ'; subst hπ'; exact hPos) ?_
  let F : (Σ i : Fin s, (OtherUsers s i → 𝒳) × 𝒳 × 𝒳) → ℝ :=
    fun ⟨i, x_c, x_i, x'_i⟩ ↦ repairedTightPairBound π t A hA i x_c x_i x'_i ε_C
  refine (Set.finite_range F).bddAbove.mono ?_
  rintro r ⟨π', hπ', i, x_c, x_i, x'_i, _, _, rfl⟩
  rw [Set.mem_singleton_iff] at hπ'
  subst hπ'
  exact ⟨⟨i, x_c, x_i, x'_i⟩, rfl⟩

end RepairedTightBound

section IndependenceTightening

variable {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}

private noncomputable def srcJointProb (σ : PMF (Fin T → 𝒳)) (t t_old : Fin T) (a b : 𝒳) : ℝ :=
  let _ := Classical.decEq 𝒳
  (∑ seq : Fin T → 𝒳, if seq t = a ∧ seq t_old = b then σ seq else 0).toReal

private lemma srcJointProb_nonneg (σ : PMF (Fin T → 𝒳)) (t t_old : Fin T) (a b : 𝒳) :
    0 ≤ srcJointProb σ t t_old a b :=
  ENNReal.toReal_nonneg

private noncomputable def srcMargProb (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) : ℝ :=
  (sourceSliceMarginal σ t a).toReal

omit [Fintype 𝒳] in
private lemma srcMargProb_nonneg (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) :
    0 ≤ srcMargProb σ t a :=
  ENNReal.toReal_nonneg

private lemma sum_srcJointProb_eq_srcMargProb (σ : PMF (Fin T → 𝒳)) (t t_old : Fin T) (a : 𝒳) :
    ∑ b : 𝒳, srcJointProb σ t t_old a b = srcMargProb σ t a := by
  classical
  simp only [srcJointProb, srcMargProb, sourceSliceMarginal_apply, tsum_fintype]
  have hne : ∀ b : 𝒳,
      (∑ seq : Fin T → 𝒳, if seq t = a ∧ seq t_old = b then σ seq else 0) ≠ ⊤ := fun b ↦
    (ENNReal.sum_lt_top.mpr fun seq _ ↦ by
      split_ifs
      · exact σ.apply_lt_top seq
      · exact ENNReal.zero_lt_top).ne
  rw [← ENNReal.toReal_sum (fun b _ ↦ hne b)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  by_cases hseq : seq t = a
  · rw [Set.indicator_of_mem hseq]
    refine (Finset.sum_eq_single (seq t_old) (fun b _ hb ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hb
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hseq, rfl⟩ h
  · rw [Set.indicator_of_notMem hseq]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hseq

private lemma jointAgedProb_eq_prod_srcJointProb {π : PMF (Fin T → Fin s → 𝒳)}
    {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ j : Fin s, π_src j (fun u ↦ X u j))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (x_t z : Fin s → 𝒳) :
    jointAgedProb π t A hA x_t z =
      ∏ j : Fin s, srcJointProb (π_src j) t (franAgedIndex t A hA j) (x_t j) (z j) := by
  rw [jointAgedProb_apply, PMF.map_apply, tsum_fintype]
  simp only [srcJointProb, ← ENNReal.toReal_prod]
  congr 1
  let e : (Fin T → Fin s → 𝒳) ≃ (Fin s → Fin T → 𝒳) :=
    ⟨fun X j u ↦ X u j, fun Y u j ↦ Y j u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun X ↦ ?_
  split_ifs with hX
  · have h1 : X t = x_t := (Prod.ext_iff.mp hX).1.symm
    have h2 : franAgedSnapshot t A hA X = z := (Prod.ext_iff.mp hX).2.symm
    rw [hIndep]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : e X j t = x_t j := congrFun h1 j
    have hj2 : e X j (franAgedIndex t A hA j) = z j :=
      (franAgedSnapshot_apply t A hA X j).symm.trans (congrFun h2 j)
    split_ifs with hj
    · rfl
    · exact absurd ⟨hj1, hj2⟩ hj
  · have hne : ∃ j : Fin s, ¬ (X t j = x_t j ∧ X (franAgedIndex t A hA j) j = z j) := by
      classical
      by_contra! hAll
      apply hX
      refine Prod.ext (funext fun j ↦ (hAll j).1.symm) (funext fun j ↦ ?_)
      change z j = franAgedSnapshot t A hA X j
      rw [franAgedSnapshot_apply]
      exact (hAll j).2.symm
    rcases hne with ⟨j₀, hj₀⟩
    refine (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_).symm
    split_ifs with hj
    · exact absurd hj hj₀
    · rfl

omit [Fintype 𝒳] in
private lemma sliceMarginalReal_eq_prod_srcMargProb [Finite 𝒳] {π : PMF (Fin T → Fin s → 𝒳)}
    {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ j : Fin s, π_src j (fun u ↦ X u j))
    (t : Fin T) (x_t : Fin s → 𝒳) :
    sliceMarginalReal π t x_t = ∏ j : Fin s, srcMargProb (π_src j) t (x_t j) := by
  rw [sliceMarginalReal_apply, sliceMarginal_of_hasIndependentSources hIndep t x_t,
    ENNReal.toReal_prod]
  rfl

private lemma prod_splitUserEquiv {α : Type*} [CommMonoid α] (i : Fin s) (g : Fin s → α) :
    (∏ j : Fin s, g j) = g i * ∏ j : OtherUsers s i, g j.val := by
  rw [← Fintype.prod_equiv (Equiv.sumCompl (· = i))
    (fun s' ↦ match s' with
      | Sum.inl j => g j.1
      | Sum.inr j => g j.1)
    g
    (fun s' ↦ by rcases s' with j | j <;> rfl),
    Fintype.prod_sum_type]
  have h1 : (∏ j : {j : Fin s // j = i}, g j.1) = g i := by
    rw [Fintype.prod_unique]
    rfl
  have h2 : (∏ j : {j : Fin s // j ≠ i}, g j.1) = ∏ j : OtherUsers s i, g j.val := rfl
  rw [h1, h2]

private lemma condAgedMap_toReal_eq_prod_of_hasIndependentSources
    {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ j : Fin s, π_src j (fun u ↦ X u j))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) (z : Fin s → 𝒳) :
    (((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)) z).toReal =
      condZ_complGivenX_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 *
        condZ_iGivenX_i π t A hA i (x_t i) (z i) := by
  have hprobX_compl_eq :
      probX_compl π t i (splitUserEquiv i x_t).2 =
        ∏ j : OtherUsers s i, srcMargProb (π_src j.val) t (x_t j.val) := by
    rw [probX_compl_apply]
    have hterm : ∀ x_i : 𝒳,
        sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, (splitUserEquiv i x_t).2)) =
          srcMargProb (π_src i) t x_i *
            ∏ j : OtherUsers s i, srcMargProb (π_src j.val) t (x_t j.val) := fun x_i ↦ by
      rw [sliceMarginalReal_eq_prod_srcMargProb hIndep, prod_splitUserEquiv i,
        splitUserEquiv_symm_apply_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum1 : (∑ x_i : 𝒳, srcMargProb (π_src i) t x_i) = 1 := by
      have hsum_pmf : (∑ x_i : 𝒳, sourceSliceMarginal (π_src i) t x_i) = 1 := by
        have h := (sourceSliceMarginal (π_src i) t).tsum_coe
        rwa [tsum_fintype] at h
      simp only [srcMargProb]
      rw [← ENNReal.toReal_sum (fun a _ ↦ (sourceSliceMarginal (π_src i) t).apply_ne_top a),
        hsum_pmf, ENNReal.toReal_one]
    rw [hsum1, one_mul]
  have hprobX_i_eq :
      probX_i π t i (x_t i) = srcMargProb (π_src i) t (x_t i) := by
    rw [probX_i_apply]
    have hterm : ∀ x_c : OtherUsers s i → 𝒳,
        sliceMarginalReal π t ((splitUserEquiv i).symm (x_t i, x_c)) =
          srcMargProb (π_src i) t (x_t i) *
            ∏ j : OtherUsers s i, srcMargProb (π_src j.val) t (x_c j) := fun x_c ↦ by
      rw [sliceMarginalReal_eq_prod_srcMargProb hIndep, prod_splitUserEquiv i,
        splitUserEquiv_symm_apply_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum
      (fun (j : OtherUsers s i) (a : 𝒳) ↦ srcMargProb (π_src j.val) t a)]
    have hprod1 : (∏ j : OtherUsers s i, ∑ a : 𝒳, srcMargProb (π_src j.val) t a) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hsum_pmf : (∑ a : 𝒳, sourceSliceMarginal (π_src j.val) t a) = 1 := by
        have h := (sourceSliceMarginal (π_src j.val) t).tsum_coe
        rwa [tsum_fintype] at h
      simp only [srcMargProb]
      rw [← ENNReal.toReal_sum (fun a _ ↦ (sourceSliceMarginal (π_src j.val) t).apply_ne_top a),
        hsum_pmf, ENNReal.toReal_one]
    rw [hprod1, mul_one]
  have hprobX_tZ_i_eq : ∀ x'_t z'_i,
      probX_tZ_i π t A hA i x'_t z'_i =
        srcJointProb (π_src i) t (franAgedIndex t A hA i) (x'_t i) z'_i *
          ∏ j : OtherUsers s i, srcMargProb (π_src j.val) t (x'_t j.val) := fun x'_t z'_i ↦ by
    rw [probX_tZ_i_apply]
    have hterm : ∀ z_c : OtherUsers s i → 𝒳,
        jointAgedProb π t A hA x'_t ((splitUserEquiv i).symm (z'_i, z_c)) =
          srcJointProb (π_src i) t (franAgedIndex t A hA i) (x'_t i) z'_i *
            ∏ j : OtherUsers s i,
              srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val) (x'_t j.val) (z_c j) :=
        fun z_c ↦ by
      rw [jointAgedProb_eq_prod_srcJointProb hIndep, prod_splitUserEquiv i,
        splitUserEquiv_symm_apply_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum
      (fun (j : OtherUsers s i) (b : 𝒳) ↦
        srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val) (x'_t j.val) b),
      sum_srcJointProb_eq_srcMargProb]
  have hprobX_tZ_compl_eq : ∀ x'_t z'_c,
      probX_tZ_compl π t A hA i x'_t z'_c =
        srcMargProb (π_src i) t (x'_t i) *
          ∏ j : OtherUsers s i,
            srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val) (x'_t j.val) (z'_c j) :=
      fun x'_t z'_c ↦ by
    rw [probX_tZ_compl_apply]
    have hterm : ∀ z_i : 𝒳,
        jointAgedProb π t A hA x'_t ((splitUserEquiv i).symm (z_i, z'_c)) =
          srcJointProb (π_src i) t (franAgedIndex t A hA i) (x'_t i) z_i *
            ∏ j : OtherUsers s i,
              srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val)
                (x'_t j.val) (z'_c j) := fun z_i ↦ by
      rw [jointAgedProb_eq_prod_srcJointProb hIndep, prod_splitUserEquiv i,
        splitUserEquiv_symm_apply_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.sum_mul, sum_srcJointProb_eq_srcMargProb]
  have hprobX_iZ_i_eq :
      probX_iZ_i π t A hA i (x_t i) (z i) =
        srcJointProb (π_src i) t (franAgedIndex t A hA i) (x_t i) (z i) := by
    rw [probX_iZ_i_apply]
    simp_rw [hprobX_tZ_i_eq, splitUserEquiv_symm_apply_self]
    have hterm : ∀ x_c : OtherUsers s i → 𝒳,
        srcJointProb (π_src i) t (franAgedIndex t A hA i) (x_t i) (z i) *
            (∏ j : OtherUsers s i,
              srcMargProb (π_src j.val) t (((splitUserEquiv i).symm (x_t i, x_c)) j.val)) =
          srcJointProb (π_src i) t (franAgedIndex t A hA i) (x_t i) (z i) *
            ∏ j : OtherUsers s i, srcMargProb (π_src j.val) t (x_c j) := fun x_c ↦ by
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum
      (fun (j : OtherUsers s i) (a : 𝒳) ↦ srcMargProb (π_src j.val) t a)]
    have hprod1 : (∏ j : OtherUsers s i, ∑ a : 𝒳, srcMargProb (π_src j.val) t a) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hsum_pmf : (∑ a : 𝒳, sourceSliceMarginal (π_src j.val) t a) = 1 := by
        have h := (sourceSliceMarginal (π_src j.val) t).tsum_coe
        rwa [tsum_fintype] at h
      simp only [srcMargProb]
      rw [← ENNReal.toReal_sum (fun a _ ↦ (sourceSliceMarginal (π_src j.val) t).apply_ne_top a),
        hsum_pmf, ENNReal.toReal_one]
    rw [hprod1, mul_one]
  have hprobX_complZ_compl_eq :
      probX_complZ_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 =
        ∏ j : OtherUsers s i,
          srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val) (x_t j.val) (z j.val) := by
    rw [probX_complZ_compl_apply]
    simp_rw [hprobX_tZ_compl_eq, splitUserEquiv_symm_apply_self]
    have hterm : ∀ x_i : 𝒳,
        srcMargProb (π_src i) t x_i *
            (∏ j : OtherUsers s i,
              srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val)
                (((splitUserEquiv i).symm (x_i, (splitUserEquiv i x_t).2)) j.val)
                ((splitUserEquiv i z).2 j)) =
          srcMargProb (π_src i) t x_i *
            ∏ j : OtherUsers s i,
              srcJointProb (π_src j.val) t (franAgedIndex t A hA j.val)
                (x_t j.val) (z j.val) := fun x_i ↦ by
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [splitUserEquiv_symm_apply_ne i _ _ j.ne]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum1 : (∑ x_i : 𝒳, srcMargProb (π_src i) t x_i) = 1 := by
      have hsum_pmf : (∑ x_i : 𝒳, sourceSliceMarginal (π_src i) t x_i) = 1 := by
        have h := (sourceSliceMarginal (π_src i) t).tsum_coe
        rwa [tsum_fintype] at h
      simp only [srcMargProb]
      rw [← ENNReal.toReal_sum (fun a _ ↦ (sourceSliceMarginal (π_src i) t).apply_ne_top a),
        hsum_pmf, ENNReal.toReal_one]
    rw [hsum1, one_mul]
  rw [condAgedMap_toReal_eq, jointAgedProb_eq_prod_srcJointProb hIndep,
    sliceMarginalReal_eq_prod_srcMargProb hIndep, prod_splitUserEquiv i,
    prod_splitUserEquiv i (g := fun j ↦ srcMargProb (π_src j) t (x_t j)),
    condZ_complGivenX_compl_apply, condZ_iGivenX_i_apply,
    hprobX_complZ_compl_eq, hprobX_compl_eq, hprobX_iZ_i_eq, hprobX_i_eq]
  rw [mul_div_mul_comm, mul_comm (srcJointProb _ _ _ _ _ / srcMargProb _ _ _)]

/-- **Independence tightening (Section V.B)**: when $\pi$ has independent sources
(`HasIndependentSources π`), the Bayes-chain envelopes collapse to $\bar{G} = \underline{G} = 1$
on every positive-probability slice, so $\ln(\bar{G}/\underline{G}) = 0$ and
`repairedTightPairBound` reduces to $\ln(1 + \Delta_i(\pi, A_t)(e^{\varepsilon_C} - 1))$. -/
theorem repairedTight_eq_of_hasIndependentSources (π : PMF (Fin T → Fin s → 𝒳))
    (hIndep : HasIndependentSources π) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i x'_i : 𝒳)
    (hm : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)))
    (hm' : 0 < sliceMarginalReal π t ((splitUserEquiv i).symm (x'_i, x_c)))
    (ε_C : ℝ) :
    fullGBar π t A hA i x_c x_i = 1 ∧
      fullGUnder π t A hA i x_c x'_i = 1 ∧
      repairedTightPairBound π t A hA i x_c x_i x'_i ε_C =
        Real.log (1 + userAgedCorrDist π t A hA i * (Real.exp ε_C - 1)) := by
  obtain ⟨π_src, hfac⟩ := (hasIndependentSources_iff π).mp hIndep
  have hConst : ∀ (u_i : 𝒳) (hu : sliceMarginal π t ((splitUserEquiv i).symm (u_i, x_c)) ≠ 0),
      ∀ r ∈ fullRatioSet π t A hA i x_c u_i, r = 1 := by
    rintro u_i hu r ⟨z_c, z_i, hpos, rfl⟩
    let x_t := (splitUserEquiv i).symm (u_i, x_c)
    let z := (splitUserEquiv i).symm (z_i, z_c)
    have hxc : (splitUserEquiv i x_t).2 = x_c := by simp [x_t]
    have hxi : x_t i = u_i := by simp [x_t]
    have hzc : (splitUserEquiv i z).2 = z_c := by simp [z]
    have hzi : z i = z_i := by simp [z]
    have h1 := condAged_factorization_fullRatioG π t A hA i x_t hu z
    have h2 := condAgedMap_toReal_eq_prod_of_hasIndependentSources hfac t A hA i x_t hu z
    rw [hxc, hxi, hzc, hzi] at h1 h2
    have heq :
        (condZ_complGivenX_compl π t A hA i x_c z_c * condZ_iGivenX_i π t A hA i u_i z_i) *
            fullRatioG π t A hA i x_t z =
          (condZ_complGivenX_compl π t A hA i x_c z_c *
            condZ_iGivenX_i π t A hA i u_i z_i) * 1 := by
      rw [← h1, h2, mul_one]
    exact mul_left_cancel₀ hpos.ne' heq
  have hx : sliceMarginal π t ((splitUserEquiv i).symm (x_i, x_c)) ≠ 0 := by
    intro h0; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at hm; exact lt_irrefl 0 hm
  have hx' : sliceMarginal π t ((splitUserEquiv i).symm (x'_i, x_c)) ≠ 0 := by
    intro h0; rw [sliceMarginalReal_apply, h0, ENNReal.toReal_zero] at hm'; exact lt_irrefl 0 hm'
  have hbar : fullGBar π t A hA i x_c x_i = 1 := by
    refine le_antisymm (Real.sSup_le (fun r hr ↦ (hConst x_i hx r hr).le) zero_le_one)
      (one_le_fullGBar π t A hA i x_c x_i hm)
  have hunder : fullGUnder π t A hA i x_c x'_i = 1 := by
    refine le_antisymm (fullGUnder_le_one π t A hA i x_c x'_i hm')
      (le_csInf (nonempty_fullRatioSet π t A hA i x_c x'_i hm')
        (fun r hr ↦ (hConst x'_i hx' r hr).symm.le))
  refine ⟨hbar, hunder, ?_⟩
  simp [repairedTightPairBound_apply, hbar, hunder]

end IndependenceTightening

section NonVacuityWitness

private def witnessDBEquiv : (Fin 2 → Fin 2 → Bool) ≃ (Bool × Bool) × (Bool × Bool) where
  toFun X := ((X 1 0, X 1 1), (X 0 0, X 0 1))
  invFun p u i :=
    if u = 0 then (if i = 0 then p.2.1 else p.2.2)
    else (if i = 0 then p.1.1 else p.1.2)
  left_inv X := by ext u i; fin_cases u <;> fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private noncomputable def witnessWeight (X : Fin 2 → Fin 2 → Bool) : ℝ≥0∞ :=
  if X 1 0 = true ∧ X 0 0 = true then 3 * 32⁻¹
  else if X 1 0 = true ∧ X 0 0 = false then 32⁻¹
  else 2 * 32⁻¹

private lemma witnessWeight_sum : ∑ X : Fin 2 → Fin 2 → Bool, witnessWeight X = 1 := by
  rw [Fintype.sum_equiv witnessDBEquiv _ (fun p ↦ witnessWeight (witnessDBEquiv.symm p))
    (fun X ↦ congrArg witnessWeight (witnessDBEquiv.left_inv X).symm),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessWeight, witnessDBEquiv,
    Equiv.coe_fn_symm_mk]
  have hsum :
      (3 * (32 : ℝ≥0∞)⁻¹ + 3 * 32⁻¹ + (32⁻¹ + 32⁻¹) +
        (3 * 32⁻¹ + 3 * 32⁻¹ + (32⁻¹ + 32⁻¹)) +
        (2 * 32⁻¹ + 2 * 32⁻¹ + (2 * 32⁻¹ + 2 * 32⁻¹) +
          (2 * 32⁻¹ + 2 * 32⁻¹ + (2 * 32⁻¹ + 2 * 32⁻¹)))) =
        (32 : ℝ≥0∞) * 32⁻¹ := by
    ring
  norm_num at hsum ⊢
  rw [hsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Explicit coupled $s = 2, T = 2$ binary prior with full slice support and non-trivial
conditional ratio bounds ($0 < \underline{G} \le 1 \le \bar{G}$). -/
noncomputable def witnessTightPMF : PMF (Fin 2 → Fin 2 → Bool) :=
  PMF.ofFintype witnessWeight witnessWeight_sum

/-- Unfolding formula for `witnessTightPMF`. -/
lemma witnessTightPMF_def :
    (⇑witnessTightPMF : (Fin 2 → Fin 2 → Bool) → ℝ≥0∞) =
      fun X ↦ if X 1 0 = true ∧ X 0 0 = true then 3 * 32⁻¹
        else if X 1 0 = true ∧ X 0 0 = false then 32⁻¹
        else 2 * 32⁻¹ := by
  rfl

/-- Evaluation formula for `witnessTightPMF`. -/
@[simp, grind =]
lemma witnessTightPMF_apply (X : Fin 2 → Fin 2 → Bool) :
    witnessTightPMF X =
      if X 1 0 = true ∧ X 0 0 = true then 3 * 32⁻¹
      else if X 1 0 = true ∧ X 0 0 = false then 32⁻¹
      else 2 * 32⁻¹ := by
  rfl

private lemma witness_jointAgedProb (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (x_t z : Fin 2 → Bool) :
    jointAgedProb witnessTightPMF 1 A hA x_t z =
      if x_t 0 = true ∧ z 0 = true then (3 / 32 : ℝ)
      else if x_t 0 = true ∧ z 0 = false then (1 / 32 : ℝ)
      else (1 / 16 : ℝ) := by
  rw [jointAgedProb_eq_sum]
  let X₀ : Fin 2 → Fin 2 → Bool := witnessDBEquiv.symm ((x_t 0, x_t 1), (z 0, z 1))
  have hi0 : franAgedIndex 1 A hA 0 = 0 := by ext; simp [franAgedIndex_val, hA0]
  have hi1 : franAgedIndex 1 A hA 1 = 0 := by ext; simp [franAgedIndex_val, hA1]
  have h1 : X₀ 1 = x_t := by ext i; fin_cases i <;> rfl
  have h2 : franAgedSnapshot 1 A hA X₀ = z := by
    ext i; fin_cases i <;> simp [franAgedSnapshot_apply, hi0, hi1, X₀, witnessDBEquiv]
  have hEq0 : (x_t, z) = (X₀ 1, franAgedSnapshot 1 A hA X₀) := Prod.ext h1.symm h2.symm
  have hsingle : (∑ X : Fin 2 → Fin 2 → Bool,
      if (x_t, z) = (X 1, franAgedSnapshot 1 A hA X) then (witnessTightPMF X).toReal else 0) =
      (witnessTightPMF X₀).toReal := by
    refine (Finset.sum_eq_single
      (f := fun X : Fin 2 → Fin 2 → Bool ↦
        if (x_t, z) = (X 1, franAgedSnapshot 1 A hA X) then (witnessTightPMF X).toReal else 0)
      X₀ (fun Y _ hY ↦ ?_) (fun h ↦ absurd (Finset.mem_univ X₀) h)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hEq0 h)
    split_ifs with hEq
    · exfalso; apply hY
      have h1' := (Prod.ext_iff.mp hEq).1
      have h2' := (Prod.ext_iff.mp hEq).2
      ext u i; fin_cases u <;> fin_cases i
      · have := congrFun h2' 0
        simpa [franAgedSnapshot_apply, hi0, X₀, witnessDBEquiv] using this.symm
      · have := congrFun h2' 1
        simpa [franAgedSnapshot_apply, hi1, X₀, witnessDBEquiv] using this.symm
      · exact (congrFun h1' 0).symm
      · exact (congrFun h1' 1).symm
    · rfl
  rw [hsingle]
  simp only [witnessTightPMF_apply, X₀, witnessDBEquiv, Equiv.coe_fn_symm_mk]
  cases x_t 0 <;> cases z 0 <;> norm_num

private lemma witness_sliceMarginalReal (x_t : Fin 2 → Bool) :
    sliceMarginalReal witnessTightPMF 1 x_t = 1 / 4 := by
  let A : Fin 2 → ℕ := fun _ ↦ 1
  have hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
  rw [← sum_jointAgedProb_eq_sliceMarginalReal witnessTightPMF 1 A hA x_t,
    ← Equiv.sum_comp (splitUserEquiv (0 : Fin 2)).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, witness_jointAgedProb A hA rfl rfl,
    splitUserEquiv_symm_apply_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (OtherUsers 2 0 → Bool) = 2 := by decide
  rw [hcard]
  cases x_t 0 <;> norm_num

private lemma witness_fullGUnder_pos (A : Fin 2 → ℕ) (hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1) (i : Fin 2) (x_c : OtherUsers 2 i → Bool) (x_i : Bool) :
    0 < fullGUnder witnessTightPMF 1 A hA i x_c x_i := by
  have hm : 0 < sliceMarginalReal witnessTightPMF 1 ((splitUserEquiv i).symm (x_i, x_c)) := by
    rw [witness_sliceMarginalReal]; norm_num
  have hne := nonempty_fullRatioSet witnessTightPMF 1 A hA i x_c x_i hm
  rw [fullGUnder_def]
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_csInf hne ?_)
  rintro r ⟨z_c, z_i, _, rfl⟩
  let x_t := (splitUserEquiv i).symm (x_i, x_c)
  let z := (splitUserEquiv i).symm (z_i, z_c)
  have hj_ge : (1 / 32 : ℝ) ≤ jointAgedProb witnessTightPMF 1 A hA x_t z := by
    rw [witness_jointAgedProb A hA hA0 hA1]
    split_ifs <;> norm_num
  have h1 := condAged_factorization_fullRatioG witnessTightPMF 1 A hA i x_t
    (fun h0 ↦ by have h := witness_sliceMarginalReal x_t; rw [sliceMarginalReal_apply, h0] at h
                 norm_num at h) z
  have hxc : (splitUserEquiv i x_t).2 = x_c := by simp [x_t]
  have hxi : x_t i = x_i := by simp [x_t]
  have hzc : (splitUserEquiv i z).2 = z_c := by simp [z]
  have hzi : z i = z_i := by simp [z]
  rw [hxc, hxi, hzc, hzi, condAgedMap_toReal_eq] at h1
  have hlhs_ge : (1 / 8 : ℝ) ≤
      jointAgedProb witnessTightPMF 1 A hA x_t z / sliceMarginalReal witnessTightPMF 1 x_t := by
    rw [witness_sliceMarginalReal]
    linarith
  have hxc_pos : 0 < probX_compl witnessTightPMF 1 i x_c := by
    rw [probX_compl_apply]
    simp_rw [witness_sliceMarginalReal, Fintype.sum_bool]
    norm_num
  have hxi_pos : 0 < probX_i witnessTightPMF 1 i x_i := by
    rw [probX_i_apply]
    simp_rw [witness_sliceMarginalReal]
    have hcard : Fintype.card (OtherUsers 2 i → Bool) = 2 := by fin_cases i <;> decide
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hc_le : condZ_complGivenX_compl witnessTightPMF 1 A hA i x_c z_c ≤ 1 :=
    (isProbDist_condZ_complGivenX_compl witnessTightPMF 1 A hA i hxc_pos).le_one z_c
  have hi_le : condZ_iGivenX_i witnessTightPMF 1 A hA i x_i z_i ≤ 1 :=
    (isProbDist_condZ_iGivenX_i witnessTightPMF 1 A hA i hxi_pos).le_one z_i
  have hc_nn : 0 ≤ condZ_complGivenX_compl witnessTightPMF 1 A hA i x_c z_c :=
    (isProbDist_condZ_complGivenX_compl witnessTightPMF 1 A hA i hxc_pos).nonneg z_c
  have hi_nn : 0 ≤ condZ_iGivenX_i witnessTightPMF 1 A hA i x_i z_i :=
    (isProbDist_condZ_iGivenX_i witnessTightPMF 1 A hA i hxi_pos).nonneg z_i
  have hprod_le : condZ_complGivenX_compl witnessTightPMF 1 A hA i x_c z_c *
      condZ_iGivenX_i witnessTightPMF 1 A hA i x_i z_i ≤ 1 := by
    calc
      condZ_complGivenX_compl witnessTightPMF 1 A hA i x_c z_c *
          condZ_iGivenX_i witnessTightPMF 1 A hA i x_i z_i
          ≤ 1 * 1 := mul_le_mul hc_le hi_le hi_nn zero_le_one
      _ = 1 := one_mul 1
  have hg_nonneg := fullRatioG_nonneg witnessTightPMF 1 A hA i x_t z
  calc
    (1 / 8 : ℝ) ≤
        jointAgedProb witnessTightPMF 1 A hA x_t z / sliceMarginalReal witnessTightPMF 1 x_t :=
      hlhs_ge
    _ = (condZ_complGivenX_compl witnessTightPMF 1 A hA i x_c z_c *
          condZ_iGivenX_i witnessTightPMF 1 A hA i x_i z_i) *
        fullRatioG witnessTightPMF 1 A hA i x_t z := h1
    _ ≤ 1 * fullRatioG witnessTightPMF 1 A hA i x_t z :=
        mul_le_mul_of_nonneg_right hprod_le hg_nonneg
    _ = fullRatioG witnessTightPMF 1 A hA i x_t z := one_mul _

/-- **Unconditional non-degenerate joint-hypothesis witness for Repaired Theorem 2**:
for every $\varepsilon_C > 0$, on the nontrivial $s = 2, T = 2$ binary system with query
`sumQuery 2` and positive-support prior `witnessTightPMF`, all hypotheses of
`franMechanism_tight_csdpAt` / `franMechanism_tight_csdpAt_singleton` hold unconditionally,
giving a non-negative finite tight budget `repairedTightLeakage` satisfying `IsCSDPAt`. -/
theorem franMechanism_tight_csdpAt_witness {ε_C : ℝ} (hε : 0 < ε_C) :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ j : Fin 2, A j ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    exactSliceSensitivity 1 (sumQuery 2) = 1 ∧
      (∀ (i : Fin 2) (x_c : OtherUsers 2 i → Bool) (x_i : Bool),
        0 < sliceMarginalReal witnessTightPMF 1 ((splitUserEquiv i).symm (x_i, x_c)) ∧
          0 < fullGUnder witnessTightPMF 1 A hA i x_c x_i) ∧
      0 ≤ repairedTightLeakage {witnessTightPMF} 1 A hA ε_C ∧
      IsCSDPAt 1 (franMechanism (sumQuery 2) 1 ε_C 1 A hA)
        (repairedTightLeakage {witnessTightPMF} 1 A hA ε_C) {witnessTightPMF} := by
  intro A hA
  have hs1 : exactSliceSensitivity 1 (sumQuery 2) = 1 := by
    simpa using sumQuery_exactSliceSensitivity (s := 2) (k := 1) (by decide)
  have hPos : ∀ (i : Fin 2) (x_c : OtherUsers 2 i → Bool) (x_i : Bool),
      0 < sliceMarginalReal witnessTightPMF 1 ((splitUserEquiv i).symm (x_i, x_c)) ∧
        0 < fullGUnder witnessTightPMF 1 A hA i x_c x_i := fun i x_c x_i ↦
    ⟨by rw [witness_sliceMarginalReal]; norm_num, witness_fullGUnder_pos A hA rfl rfl i x_c x_i⟩
  have hNonneg : 0 ≤ repairedTightLeakage {witnessTightPMF} 1 A hA ε_C :=
    repairedTightLeakage_nonneg {witnessTightPMF} 1 A hA hε.le
      (fun π hπ i x_c x_i _ ↦ by
        rw [Set.mem_singleton_iff] at hπ; subst hπ
        exact (hPos i x_c x_i).2)
  have hCSDP : IsCSDPAt 1 (franMechanism (sumQuery 2) 1 ε_C 1 A hA)
      (repairedTightLeakage {witnessTightPMF} 1 A hA ε_C) {witnessTightPMF} :=
    franMechanism_tight_csdpAt_singleton (sumQuery 2) (hs1 := by rw [hs1]; exact zero_lt_one)
      hs1.le hε 1 A hA witnessTightPMF (fun i x_c x_i _ ↦ (hPos i x_c x_i).2)
  exact ⟨hs1, hPos, hNonneg, hCSDP⟩

end NonVacuityWitness

end Papers.arxiv_2511_18025
