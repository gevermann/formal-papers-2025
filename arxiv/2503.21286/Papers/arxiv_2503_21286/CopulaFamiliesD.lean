module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.Foundations
public import PaperLib.Probability.Copula.Archimedean.Families

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Copula Families D: Multivariate Clayton and Negative-Parameter Clayton Copulas

This module formalizes the Table 1 Clayton (`C_4`) entry of `arXiv:2503.21286` (compiled
`main.tex` lines 603–604, Table 1):

- **Multivariate positive-parameter Clayton (`α > 0`, `d ≥ 1`)**: genuine `d`-variate copula
  `claytonMultivariate` constructed via a Gamma-frailty representation (`gammaMeasure (1 / α) 1`
  and `expMeasure 1`), matching `Copula.clayton` for `d = 2` (`claytonMultivariate_equivBivariate`).
- **Ratio and stochastic ordering directions for `α > 0`**: for every `d ≥ 2` and `α > 0`,
  `M.parallelCopulaRatio` is antitone (`T_P^D ≤_rhr T_P^I`, `T_P^D ≤_st T_P^I`) and
  `M.seriesSurvivalCopulaRatio` is monotone (`T_S^D ≥_hr T_S^I`, `T_S^D ≥_mrl T_S^I`,
  `T_S^D ≥_st T_S^I`), opposite to the Table 1 arrows written for `C_4`.
- **Negative-parameter bivariate Clayton (`α ∈ [-1, 0)`)**: genuine bivariate copula
  `claytonNegCopula` via strict-positive/zero-clipped generator inverse
  `(u₁^{-α} + u₂^{-α} - 1)_+^{-1/α}` using `PaperLib`'s
  `isCopula_archimedeanOp_iff_isFiniteArchimedeanGenerator`, recovering Table 1's
  `T_P^D ≥_rhr T_P^I` and `T_S^D ≤_hr T_S^I` directions on `[-1, 0)`.
- **Table 1 `- 1` formula erratum for `d ≥ 3`**: `claytonTableOneFormula`
  (`(∑ u_i^{-α} - 1)^{-1/α}`) fails the uniform-marginal copula property at `d = 3`
  (`clayton_table1_three_not_copula`).

## Main declarations

- `Papers.«arxiv-2503.21286».claytonMultivariateFun`,
  `Papers.«arxiv-2503.21286».claytonMultivariate`,
  `Papers.«arxiv-2503.21286».claytonMultivariate_equivBivariate`.
- `Papers.«arxiv-2503.21286».clayton_parallelCopulaRatio_antitoneOn`,
  `Papers.«arxiv-2503.21286».clayton_seriesSurvivalCopulaRatio_monotoneOn`.
- `Papers.«arxiv-2503.21286».claytonNegGen`,
  `Papers.«arxiv-2503.21286».claytonNegCopula`,
  `Papers.«arxiv-2503.21286».claytonNeg_parallelCopulaRatio_monotoneOn`,
  `Papers.«arxiv-2503.21286».claytonNeg_seriesSurvivalCopulaRatio_antitoneOn`.
- `Papers.«arxiv-2503.21286».claytonTableOneFormula`,
  `Papers.«arxiv-2503.21286».clayton_table1_three_not_copula`.

## Source correspondence

- Table 1 (`C_4` Clayton, `main.tex` lines 603–604): `claytonMultivariate`–
  `clayton_table1_three_not_copula`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 1. Multivariate Clayton Copula (`α > 0`) via Gamma Frailty -/

section ClaytonPositive

private lemma prod_pos_iff_mem {d : ℕ} {f : Fin d → ℝ} (hnn : ∀ i, 0 ≤ f i) :
    0 < ∏ i : Fin d, f i ↔ ∀ i, 0 < f i := by
  refine ⟨fun hp i ↦ ?_, fun h ↦ Finset.prod_pos fun i _ ↦ h i⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at hp
  exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun j _ ↦ hnn j)

private lemma finset_prod_rpow_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

/-- Underlying formula for the `d`-variate **Clayton copula** (`α > 0`): `0` when any coordinate
vanishes, and `(∑_{i=1}^d u_i^{-α} - (d - 1))^{-1/α}` otherwise. -/
@[expose]
def claytonMultivariateFun (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i : Fin d, u i = 0 then 0
  else ((∑ i : Fin d, (u i : ℝ) ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α)

/-- Definitional unfolding of `claytonMultivariateFun`. -/
theorem claytonMultivariateFun_def (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) :
    claytonMultivariateFun d α u =
      if ∃ i : Fin d, u i = 0 then 0
      else ((∑ i : Fin d, (u i : ℝ) ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) := rfl

private lemma clayton_denom_eq {d : ℕ} (α : ℝ) (u : Fin d → unitInterval) :
    (∑ i : Fin d, (u i : ℝ) ^ (-α)) - ((d : ℝ) - 1) =
      1 + ∑ i : Fin d, ((u i : ℝ) ^ (-α) - 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; ring

private lemma clayton_exp_Ici {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Set.Ici t) = ENNReal.ofReal (Real.exp (-t)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hll : expMeasure 1 ≪ volume := withDensity_absolutelyContinuous _ _
  have hat : expMeasure 1 {t} = 0 := hll Real.volume_singleton
  have huni : Set.Ici t = {t} ∪ Set.Ioi t := by ext x; simp [le_iff_eq_or_lt]
  rw [huni, measure_union (by simp) measurableSet_Ioi, hat, zero_add]
  have hIoi : (expMeasure 1).real (Set.Ioi t) = Real.exp (-t) := by
    rw [← survivalFun_eq_measureReal_Ioi]
    simpa [one_mul] using survivalFun_expMeasure_of_nonneg one_pos ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hIoi]

/-- Multivariate Gamma-frailty construction of the **`d`-dimensional Clayton copula** for any
`d : ℕ` and `α > 0`. -/
def claytonMultivariate (d : ℕ) (α : ℝ) (hα : 0 < α) : MultivariateCopula d where
  toFun := claytonMultivariateFun d α
  grounded' := fun u ⟨i, hi⟩ ↦ by simp [claytonMultivariateFun_def, show ∃ j, u j = 0 from ⟨i, hi⟩]
  uniform_margin' i t := by
    rw [claytonMultivariateFun_def]
    rcases (unitInterval.nonneg t).eq_or_lt with ht0 | ht_pos
    · have ht_eq : t = 0 := Subtype.ext ht0.symm
      subst ht_eq
      rw [Set.Icc.coe_zero]
      split_ifs with h
      · rfl
      · exact absurd ⟨i, by simp⟩ h
    · have hne : ¬ ∃ j, Function.update (1 : Fin d → unitInterval) i t j = 0 := by
        rintro ⟨j, hj⟩
        rcases eq_or_ne j i with rfl | hji
        · simp only [Function.update_self] at hj; exact ht_pos.ne' (congrArg Subtype.val hj)
        · simp [hji] at hj
      simp only [hne, ↓reduceIte]
      rw [clayton_denom_eq, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi' ↦ (hi' (Finset.mem_univ i)).elim), Function.update_self, add_sub_cancel,
        ← Real.rpow_mul (unitInterval.nonneg t), show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one]
  hyperrectVol_nonneg' a b hab := by
    let μW : Measure ℝ := gammaMeasure (1 / α) 1
    let μE : Measure (Fin d → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
    let P : Measure (ℝ × (Fin d → ℝ)) := μW.prod μE
    have hPW : IsProbabilityMeasure μW :=
      isProbabilityMeasure_gammaMeasure (one_div_pos.mpr hα) one_pos
    have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hPE : IsProbabilityMeasure μE := by dsimp only [μE]; infer_instance
    let Y : Fin d → (ℝ × (Fin d → ℝ)) → ℝ := fun i p ↦
      if 0 < p.1 ∧ 0 ≤ p.2 i then (1 + p.2 i / p.1) ^ (-1 / α) else 0
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_Ici.preimage ((measurable_pi_apply i).comp measurable_snd))
      · exact (Measurable.add (measurable_const (a := (1 : ℝ)))
          (Measurable.div ((measurable_pi_apply i).comp measurable_snd)
            measurable_fst)).pow_const (-1 / α)
    have hae_good : ∀ᵐ p ∂P, 0 < p.1 ∧ ∀ i : Fin d, 0 < p.2 i := by
      have h1 : ∀ᵐ p ∂P, 0 < p.1 := by
        rw [ae_iff]
        have hpre : {p : ℝ × (Fin d → ℝ) | ¬ 0 < p.1} = Prod.fst ⁻¹' (Set.Ioi (0 : ℝ))ᶜ := rfl
        rw [hpre, ← Measure.map_apply measurable_fst measurableSet_Ioi.compl,
          Measure.map_fst_prod, measure_univ, one_smul]
        exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure (1 / α) 1)
      have h2 : ∀ᵐ p ∂P, ∀ i : Fin d, 0 < p.2 i := by
        rw [ae_all_iff]; intro i
        rw [ae_iff]
        have hpre : {p : ℝ × (Fin d → ℝ) | ¬ 0 < p.2 i} =
            Prod.snd ⁻¹' ((fun e : Fin d → ℝ ↦ e i) ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) := rfl
        rw [hpre, ← Measure.map_apply measurable_snd
            (measurableSet_Ioi.compl.preimage (measurable_pi_apply i)),
          Measure.map_snd_prod, measure_univ, one_smul,
          ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioi.compl,
          (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ expMeasure 1) i).map_eq]
        exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
      exact h1.and h2
    have heval : ∀ u : Fin d → unitInterval,
        P.real {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, Y i p ≤ (u i : ℝ)} =
          claytonMultivariateFun d α u := fun u ↦ by
      by_cases hu0 : ∃ i : Fin d, u i = 0
      · obtain ⟨i, hi⟩ := hu0
        have hnull : P {p : ℝ × (Fin d → ℝ) | ∀ j, Y j p ≤ (u j : ℝ)} = 0 := by
          refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae_good)
          intro ⟨hp1, hp2⟩
          have hYi : Y i p ≤ (u i : ℝ) := hp i
          have hpos : 0 < Y i p := by
            simp only [Y, hp1, (hp2 i).le, and_self, ↓reduceIte]
            exact Real.rpow_pos_of_pos (add_pos one_pos (div_pos (hp2 i) hp1)) _
          rw [hi, Set.Icc.coe_zero] at hYi; linarith
        rw [measureReal_def, hnull, ENNReal.toReal_zero, claytonMultivariateFun_def]
        simp only [show ∃ j, u j = 0 from ⟨i, hi⟩, ↓reduceIte]
      · push Not at hu0
        have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦
          lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm fun h ↦ hu0 i (Subtype.ext h))
        let c : Fin d → ℝ := fun i ↦ (u i : ℝ) ^ (-α) - 1
        have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
          dsimp only [c]; rw [sub_nonneg]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hu_pos i) (unitInterval.le_one _)
            (neg_nonpos.mpr hα.le)
        let B : Set (ℝ × (Fin d → ℝ)) := {p | 0 < p.1 ∧ ∀ i, p.1 * c i ≤ p.2 i}
        have hB_meas : MeasurableSet B := by
          have hBeq : B = Prod.fst ⁻¹' Set.Ioi 0 ∩
              ⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | p.1 * c i ≤ p.2 i} := by
            ext p; simp [B]
          rw [hBeq]
          exact (measurableSet_Ioi.preimage measurable_fst).inter
            (MeasurableSet.iInter fun i ↦ measurableSet_le
              (measurable_fst.mul measurable_const) ((measurable_pi_apply i).comp measurable_snd))
        have hset_ae :
            ({p : ℝ × (Fin d → ℝ) | ∀ i, Y i p ≤ (u i : ℝ)} : Set (ℝ × (Fin d → ℝ))) =ᵐ[P] B := by
          filter_upwards [hae_good] with p ⟨hp1, hp2⟩
          constructor
          · intro h
            refine ⟨hp1, fun i ↦ ?_⟩
            have hYi : (1 + p.2 i / p.1) ^ (-1 / α) ≤ (u i : ℝ) := by
              simpa [Y, hp1, (hp2 i).le] using h i
            have hbase : 0 < 1 + p.2 i / p.1 := add_pos one_pos (div_pos (hp2 i) hp1)
            have hrp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase _) hYi
              (neg_nonpos.mpr hα.le)
            rw [← Real.rpow_mul hbase.le, show (-1 / α) * (-α) = 1 by field_simp [hα.ne'],
              Real.rpow_one] at hrp
            have hdiv : c i ≤ p.2 i / p.1 := by dsimp only [c]; linarith
            rw [mul_comm p.1 (c i)]
            exact (le_div_iff₀ hp1).mp hdiv
          · rintro ⟨_, h⟩ i
            simp only [Y, hp1, (hp2 i).le, and_self, ↓reduceIte]
            have h1 : (u i : ℝ) ^ (-α) ≤ 1 + p.2 i / p.1 := by
              have hdiv : c i ≤ p.2 i / p.1 := (le_div_iff₀ hp1).mpr (by rw [mul_comm]; exact h i)
              dsimp only [c] at hdiv; linarith
            have hrp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hu_pos i) _) h1
              (show (-1 / α) ≤ 0 by rw [neg_div, neg_nonpos]; positivity)
            rwa [← Real.rpow_mul (hu_pos i).le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
              Real.rpow_one] at hrp
        have hPB : P B = ∫⁻ w, ENNReal.ofReal (Real.exp (-(∑ i : Fin d, c i) * w)) ∂μW := by
          rw [Measure.prod_apply hB_meas]
          refine lintegral_congr_ae ?_
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (1 / α) 1] with w hw
          have hpre : Prod.mk w ⁻¹' B = Set.pi Set.univ (fun i : Fin d ↦ Set.Ici (w * c i)) := by
            ext e; simp [B, hw]; rfl
          rw [hpre, Measure.pi_pi]
          have hfac : ∀ i : Fin d, expMeasure 1 (Set.Ici (w * c i)) =
              ENNReal.ofReal (Real.exp (-(w * c i))) := fun i ↦
            clayton_exp_Ici (mul_nonneg hw.le (hc_nn i))
          simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
          congr 1
          rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
          congr 1; ring
        have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (one_div_pos.mpr hα) one_pos
          (t := -(∑ i : Fin d, c i))
          (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hc_nn i])
        have hint : Integrable (fun w : ℝ ↦ Real.exp (-(∑ i : Fin d, c i) * w)) μW :=
          TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (one_div_pos.mpr hα) one_pos
            (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hc_nn i])
        have hl : (∫⁻ w, ENNReal.ofReal (Real.exp (-(∑ i : Fin d, c i) * w)) ∂μW).toReal =
            mgf id μW (-(∑ i : Fin d, c i)) := by
          have hint_eq : (∫ w : ℝ, Real.exp (-(∑ i : Fin d, c i) * w) ∂μW) =
              (∫⁻ w, ENNReal.ofReal (Real.exp (-(∑ i : Fin d, c i) * w)) ∂μW).toReal :=
            integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              hint.aestronglyMeasurable
          simpa [mgf] using hint_eq.symm
        rw [measureReal_congr hset_ae, measureReal_def, hPB, hl, hmgf]
        simp only [div_one, sub_neg_eq_add, neg_div, claytonMultivariateFun_def,
          show ¬ ∃ i, u i = 0 from fun ⟨i, hi⟩ ↦ hu0 i hi, ↓reduceIte, clayton_denom_eq]
        rfl
    have hvol := hyperrectVol_measureReal_sublevel P Y hY_meas hab
    have hfun : (fun u : Fin d → unitInterval ↦
        P.real {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, Y i p ≤ (u i : ℝ)}) =
        claytonMultivariateFun d α := funext heval
    rw [← hfun, hvol]
    exact measureReal_nonneg

/-- Definitional evaluation of `claytonMultivariate`. -/
@[simp, grind =]
theorem claytonMultivariate_apply {d : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin d → unitInterval) :
    claytonMultivariate d α hα u = claytonMultivariateFun d α u := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- For `d = 2` and `α > 0`, `claytonMultivariate 2 α hα` agrees with `Copula.clayton α hα`. -/
theorem claytonMultivariate_equivBivariate (α : ℝ) (hα : 0 < α) :
    MultivariateCopula.equivBivariate (claytonMultivariate 2 α hα) = Copula.clayton α hα := by
  ext u v
  rw [MultivariateCopula.equivBivariate_apply, claytonMultivariate_apply,
    claytonMultivariateFun_def]
  rcases (unitInterval.nonneg u).eq_or_lt with hu0 | hu_pos
  · have hu : u = 0 := Subtype.ext hu0.symm
    subst hu
    simp only [Copula.zero_left]
    split_ifs with h
    · rfl
    · exact absurd ⟨0, rfl⟩ h
  · rcases (unitInterval.nonneg v).eq_or_lt with hv0 | hv_pos
    · have hv : v = 0 := Subtype.ext hv0.symm
      subst hv
      simp only [Copula.zero_right]
      split_ifs with h
      · rfl
      · exact absurd ⟨1, rfl⟩ h
    · have hne : ¬ ∃ i : Fin 2, (![u, v] i) = 0 := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hu_pos.ne' (congrArg Subtype.val hi)
        · exact hv_pos.ne' (congrArg Subtype.val hi)
      simp only [hne, ↓reduceIte, Copula.clayton_apply_of_pos hα hu_pos hv_pos]
      simp [Fin.sum_univ_two]; ring_nf

private lemma clayton_ratio_prod_mono {d : ℕ} [d.AtLeastTwo] :
    ∀ x y : Fin d → ℝ, (∀ i, 1 ≤ y i) → (∀ i, y i ≤ x i) →
      ((∑ i : Fin d, x i) - ((d : ℝ) - 1)) / ∏ i : Fin d, x i ≤
        ((∑ i : Fin d, y i) - ((d : ℝ) - 1)) / ∏ i : Fin d, y i := by
  have step : ∀ (x : Fin d → ℝ) (k : Fin d) (xk' : ℝ), (∀ i, 1 ≤ x i) → 1 ≤ xk' → xk' ≤ x k →
      ((∑ i : Fin d, x i) - ((d : ℝ) - 1)) / ∏ i : Fin d, x i ≤
        ((∑ i : Fin d, Function.update x k xk' i) - ((d : ℝ) - 1)) /
          ∏ i : Fin d, Function.update x k xk' i := fun x k xk' hx hx1 hxk ↦ by
    let P := ∏ i ∈ Finset.univ.erase k, x i
    let S := ∑ i ∈ Finset.univ.erase k, (x i - 1)
    have hP : 0 < P := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (hx i)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hx i)
    have hprod1 : ∏ i : Fin d, x i = x k * P :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ k)).symm
    have hprod2 : ∏ i : Fin d, Function.update x k xk' i = xk' * P := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    have hS' : S = (∑ i ∈ Finset.univ.erase k, x i) - ((d : ℝ) - 1) := by
      dsimp only [S]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.AtLeastTwo.prop.trans' (by decide))]
      norm_num
    have hsum1 : (∑ i : Fin d, x i) - ((d : ℝ) - 1) = x k + S := by
      have : ∑ i : Fin d, x i = x k + ∑ i ∈ Finset.univ.erase k, x i :=
        (Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)).symm
      linarith
    have hsum2 : (∑ i : Fin d, Function.update x k xk' i) - ((d : ℝ) - 1) = xk' + S := by
      have : ∑ i : Fin d, Function.update x k xk' i = xk' + ∑ i ∈ Finset.univ.erase k, x i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      linarith
    rw [hprod1, hprod2, hsum1, hsum2, div_le_div_iff₀ (mul_pos (by linarith [hx k]) hP)
      (mul_pos (by linarith) hP)]
    have hmul : (x k + S) * (xk' * P) - (xk' + S) * (x k * P) = -(S * P * (x k - xk')) := by ring
    have hnonneg : 0 ≤ S * P * (x k - xk') :=
      mul_nonneg (mul_nonneg hS hP.le) (sub_nonneg.mpr hxk)
    linarith
  intro x y hy hyx
  have hchain : ∀ n : ℕ, n ≤ d →
      let z : Fin d → ℝ := fun i ↦ if (i : ℕ) < n then y i else x i
      ((∑ i : Fin d, x i) - ((d : ℝ) - 1)) / ∏ i : Fin d, x i ≤
        ((∑ i : Fin d, z i) - ((d : ℝ) - 1)) / ∏ i : Fin d, z i := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      have hm := ih (Nat.le_of_succ_le hn)
      let zm : Fin d → ℝ := fun i ↦ if (i : ℕ) < m then y i else x i
      let k : Fin d := ⟨m, hn⟩
      have hzm : ∀ i, 1 ≤ zm i := fun i ↦ by
        dsimp only [zm]; split_ifs
        · exact hy i
        · exact (hy i).trans (hyx i)
      have hupd : (fun i : Fin d ↦ if (i : ℕ) < m + 1 then y i else x i) =
          Function.update zm k (y k) := by
        ext i; dsimp only [zm, k]; by_cases hi : i = k
        · subst hi; rw [Function.update_self]; split_ifs with hlt
          · rfl
          · exact absurd (Nat.lt_add_one m) hlt
        · have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl
      rw [hupd]
      have hzm_k : zm k = x k := by
        dsimp only [zm, k]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · rfl
      exact hm.trans (step zm k (y k) hzm (hy k) (hzm_k ▸ hyx k))
  simpa using hchain d le_rfl

private lemma clayton_ratio_antitone_core {d : ℕ} [d.AtLeastTwo] {α : ℝ} (hα : 0 < α)
    {u : Fin d → ℝ → ℝ} (hu_nn : ∀ i t, 0 ≤ u i t) (hu_le : ∀ i t, u i t ≤ 1)
    (hu_mono : ∀ i, Monotone (u i)) :
    AntitoneOn
      (fun t ↦
        ((∑ i : Fin d, u i t ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) / ∏ i : Fin d, u i t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, u i t} := by
  have hden_pos : ∀ {r : ℝ}, (∀ i, 0 < u i r) →
      0 < (∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1) := fun {r} hr ↦ by
    have hsum : (∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1) =
        1 + ∑ i : Fin d, (u i r ^ (-α) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; ring
    rw [hsum]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦
      sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hr i) (hu_le i r)
        (neg_nonpos.mpr hα.le)))
  have hpow_eq : ∀ {r : ℝ}, (∀ i, 0 < u i r) →
      ((((∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α)) / ∏ i : Fin d, u i r) ^ (-α) =
        ((∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1)) / ∏ i : Fin d, u i r ^ (-α) :=
    fun {r} hr ↦ by
      have hprod_rpow : ∏ i : Fin d, u i r = (∏ i : Fin d, u i r ^ (-α)) ^ (-1 / α) := by
        rw [finset_prod_rpow_pos _ _ (fun i _ ↦ (Real.rpow_pos_of_pos (hr i) _).le)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (hr i).le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
          Real.rpow_one]
      rw [hprod_rpow, ← Real.div_rpow (hden_pos hr).le
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr i) _).le),
        ← Real.rpow_mul (div_nonneg (hden_pos hr).le
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hr i) _).le)),
        show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  have hs_pos := (prod_pos_iff_mem fun i ↦ hu_nn i s).mp hs.2
  have ht_pos := (prod_pos_iff_mem fun i ↦ hu_nn i t).mp ht.2
  have hpow_le :
      ((((∑ i : Fin d, u i s ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α)) / ∏ i : Fin d, u i s) ^ (-α) ≤
        ((((∑ i : Fin d, u i t ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α)) /
          ∏ i : Fin d, u i t) ^ (-α) := by
    rw [hpow_eq hs_pos, hpow_eq ht_pos]
    refine clayton_ratio_prod_mono _ _
      (fun i ↦ Real.one_le_rpow_of_pos_of_le_one_of_nonpos (ht_pos i) (hu_le i t)
        (neg_nonpos.mpr hα.le))
      fun i ↦ Real.rpow_le_rpow_of_nonpos (hs_pos i) (hu_mono i hst) (neg_nonpos.mpr hα.le)
  have hval_pos (r : ℝ) (hr_prod : 0 < ∏ i : Fin d, u i r) (hr : ∀ i, 0 < u i r) :
      0 < (((∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α)) / ∏ i : Fin d, u i r :=
    div_pos (Real.rpow_pos_of_pos (hden_pos hr) _) hr_prod
  have hback := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos (hval_pos s hs.2 hs_pos) _) hpow_le
    (show (-1 / α) ≤ 0 by rw [neg_div, neg_nonpos]; positivity)
  have hsimp (r : ℝ) (hr_prod : 0 < ∏ i : Fin d, u i r) (hr : ∀ i, 0 < u i r) :
      ((((∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) /
        ∏ i : Fin d, u i r) ^ (-α)) ^ (-1 / α) =
        ((∑ i : Fin d, u i r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) / ∏ i : Fin d, u i r := by
    rw [← Real.rpow_mul (hval_pos r hr_prod hr).le,
      show (-α) * (-1 / α) = 1 by field_simp [hα.ne'], Real.rpow_one]
  change ((∑ i : Fin d, u i t ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) / ∏ i : Fin d, u i t ≤
    ((∑ i : Fin d, u i s ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) / ∏ i : Fin d, u i s
  rw [← hsimp s hs.2 hs_pos, ← hsimp t ht.2 ht_pos]
  exact hback

/-- **Table 1 (`C_4`), positive-parameter parallel ratio direction**: for EVERY `d ≥ 2` and `α > 0`,
`M.parallelCopulaRatio` is antitone on `{t ≥ 0 | 0 < ∏ u_i(t)}`, yielding `T_P^D ≤_rhr T_P^I` and
`T_P^D ≤_st T_P^I` (reversing Table 1's `T_P^D ≥_rhr T_P^I` claim). -/
theorem clayton_parallelCopulaRatio_antitoneOn {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : 0 < α)
    (hc : M.copula = claytonMultivariate d α hα) :
    AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hanti_core := clayton_ratio_antitone_core hα
    (fun i t ↦ cdf_nonneg (M.marginal i) t) (fun i t ↦ cdf_le_one (M.marginal i) t)
    fun i ↦ monotone_cdf (M.marginal i)
  have hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := fun s hs t ht hst ↦ by
    have hs_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) s).mp hs.2
    have ht_pos := (prod_pos_iff_mem fun i ↦ cdf_nonneg (M.marginal i) t).mp ht.2
    have heq : ∀ r : ℝ, (∀ i, 0 < cdf (M.marginal i) r) →
        M.parallelCopulaRatio r =
          ((∑ i : Fin d, cdf (M.marginal i) r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) /
            ∏ i : Fin d, cdf (M.marginal i) r := fun r hr ↦ by
      rw [DependentComponentModel.parallelCopulaRatio_apply, hc, claytonMultivariate_apply,
        claytonMultivariateFun_def]
      have hne : ¬ ∃ i : Fin d, cdfUnit (M.marginal i) r = 0 :=
        fun ⟨i, hi⟩ ↦ (hr i).ne' (by simpa [coe_cdfUnit] using congrArg Subtype.val hi)
      simp only [hne, ↓reduceIte, coe_cdfUnit]
    rw [heq s hs_pos, heq t ht_pos]
    exact hanti_core hs ht hst
  exact ⟨hanti, theorem_2_2_parallel_rhr_decr M hanti⟩

private lemma clayton_ratio_antitone_on_Icc {d : ℕ} [d.AtLeastTwo] {α : ℝ} (hα : 0 < α)
    {u : Fin d → ℝ → ℝ} (hu_nn : ∀ i t, 0 ≤ u i t) (hu_le : ∀ i t, u i t ≤ 1)
    (hu_anti : ∀ i, Antitone (u i)) :
    MonotoneOn
      (fun t ↦
        ((∑ i : Fin d, u i t ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) / ∏ i : Fin d, u i t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, u i t} := by
  intro s hs t ht hst
  have hshift := clayton_ratio_antitone_core hα
    (u := fun i x ↦ u i (t - x)) (fun i x ↦ hu_nn i (t - x)) (fun i x ↦ hu_le i (t - x))
    (fun i _ _ h ↦ hu_anti i (sub_le_sub_left h t))
  have h0 := hshift (⟨le_rfl, by simpa using ht.2⟩ :
      (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin d, u i (t - x)})
    ⟨sub_nonneg.mpr hst, by simpa using hs.2⟩ (sub_nonneg.mpr hst)
  simpa using h0

/-- **Table 1 (`C_4`), positive-parameter series survival ratio direction**: for EVERY `d ≥ 2` and
`α > 0`, when `M.copula = (claytonMultivariate d α hα).survival` (so the survival copula `Ĉ` is
Clayton `C_4`, matching Table 1's `Ĉ_4 / Ĉ_1` column), `M.seriesSurvivalCopulaRatio` is monotone on
`{t ≥ 0 | 0 < ∏ û_i(t)}`, yielding `T_S^I ≤_hr T_S^D` (and under unit/positive initial survival
and finite first moments, `T_S^I ≤_st T_S^D` and `T_S^I ≤_mrl T_S^D`), opposite to Table 1's
`T_S^D ≤_hr T_S^I` direction. -/
theorem clayton_seriesSurvivalCopulaRatio_monotoneOn {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : 0 < α)
    (hc : M.copula = (claytonMultivariate d α hα).survival) :
    MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  have hmono_core := clayton_ratio_antitone_on_Icc hα
    (fun i t ↦ survivalFun_nonneg (M.marginal i) t)
    (fun i t ↦ survivalFun_le_one (M.marginal i) t)
    (fun i ↦ antitone_survivalFun (M.marginal i))
  have hmono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := fun s hs t ht hst ↦ by
    have hs_pos := (prod_pos_iff_mem fun i ↦ survivalFun_nonneg (M.marginal i) s).mp hs.2
    have ht_pos := (prod_pos_iff_mem fun i ↦ survivalFun_nonneg (M.marginal i) t).mp ht.2
    have heq : ∀ r : ℝ, (∀ i, 0 < survivalFun (M.marginal i) r) →
        M.seriesSurvivalCopulaRatio r =
          ((∑ i : Fin d, survivalFun (M.marginal i) r ^ (-α)) - ((d : ℝ) - 1)) ^ (-1 / α) /
            ∏ i : Fin d, survivalFun (M.marginal i) r := fun r hr ↦ by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hc,
        MultivariateCopula.survival_survival, claytonMultivariate_apply, claytonMultivariateFun_def]
      have hne : ¬ ∃ i : Fin d, unitInterval.symm (cdfUnit (M.marginal i) r) = 0 := by
        rintro ⟨i, hi⟩
        have hsub : (unitInterval.symm (cdfUnit (M.marginal i) r) : ℝ) = 0 :=
          congrArg Subtype.val hi
        rw [M.coe_symm_cdfUnit] at hsub
        exact (hr i).ne' hsub
      simp only [hne, ↓reduceIte, M.coe_symm_cdfUnit]
    rw [heq s hs_pos, heq t ht_pos]
    exact hmono_core hs ht hst
  exact ⟨hmono, theorem_2_3_series_hr_incr M hmono⟩

end ClaytonPositive

/-! ### 2. Bivariate Negative-Parameter Clayton Copula (`α ∈ [-1, 0)`) -/

section ClaytonNegative

/-- Generator `φ_α(u) = (1 - u^{-α}) / (-α)` for bivariate negative-parameter Clayton
(`α ∈ [-1, 0)`), which is positive at `0`, vanishes at `1`, and is convex and strictly
decreasing on `[0, 1]` because `-α ∈ (0, 1]`. -/
@[expose]
def claytonNegGen (α u : ℝ) : ℝ := (1 - u ^ (-α)) / (-α)

/-- Pointwise evaluation of `claytonNegGen`. -/
@[simp, grind =]
theorem claytonNegGen_apply (α u : ℝ) : claytonNegGen α u = (1 - u ^ (-α)) / (-α) := rfl

/-- For `α ∈ [-1, 0)`, `claytonNegGen α` is a finite Archimedean generator on `[0, 1]`. -/
theorem isFiniteArchimedeanGenerator_claytonNegGen {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 0) :
    IsFiniteArchimedeanGenerator (claytonNegGen α) := by
  have hp_pos : 0 < -α := neg_pos.mpr hα.2
  have hp_le : -α ≤ 1 := by linarith [hα.1]
  rw [isFiniteArchimedeanGenerator_iff, isFiniteArchimedeanPreGenerator_iff]
  refine ⟨⟨by simp [claytonNegGen_apply, Real.one_rpow], ?_, ?_⟩, ?_⟩
  · refine (ContinuousOn.sub continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp_pos.le)).div_const (-α)
  · intro x hx y hy hxy
    simp only [claytonNegGen_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_left (Real.rpow_lt_rpow hx.1 hxy hp_pos) 1) hp_pos
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [claytonNegGen_apply, smul_eq_mul]
    have hconc := (Real.concaveOn_rpow hp_pos.le hp_le).2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hconc
    have hnum : 1 - (a * x + b * y) ^ (-α) ≤
        a * (1 - x ^ (-α)) + b * (1 - y ^ (-α)) := by
      have h1 : a + b = 1 := hab
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hp_pos.le
    calc (1 - (a * x + b * y) ^ (-α)) / (-α)
        ≤ (a * (1 - x ^ (-α)) + b * (1 - y ^ (-α))) / (-α) := hdiv
      _ = a * ((1 - x ^ (-α)) / (-α)) + b * ((1 - y ^ (-α)) / (-α)) := by ring

/-- Bundled bivariate **negative-parameter Clayton copula** `C_{Cl,α}` for `α ∈ [-1, 0)`. -/
def claytonNegCopula (α : ℝ) (hα : α ∈ Set.Ico (-1 : ℝ) 0) : Copula :=
  Copula.ofFiniteArchimedean (claytonNegGen α) (isFiniteArchimedeanGenerator_claytonNegGen hα)

/-- Closed-form evaluation of `claytonNegCopula α hα`:
`max (u₁^{-α} + u₂^{-α} - 1) 0^{-1/α}` (note `-1/α = 1 / (-α) > 0`). -/
@[simp, grind =]
theorem claytonNegCopula_apply {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 0) (u₁ u₂ : unitInterval) :
    claytonNegCopula α hα u₁ u₂ =
      (max ((u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α) - 1) 0) ^ (-1 / α) := by
  have hp_pos : 0 < -α := neg_pos.mpr hα.2
  have hexp_pos : 0 < -1 / α := by
    rw [show (-1 : ℝ) / α = 1 / (-α) by ring]
    exact div_pos one_pos hp_pos
  have hgen := isFiniteArchimedeanGenerator_claytonNegGen hα
  have hpre := hgen.isFiniteArchimedeanPreGenerator
  rw [claytonNegCopula, Copula.ofFiniteArchimedean_apply, archimedeanOp_def]
  have hs_eq : claytonNegGen α u₁ + claytonNegGen α u₂ =
      (2 - ((u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α))) / (-α) := by
    simp only [claytonNegGen_apply]; ring
  have h0_val : claytonNegGen α 0 = 1 / (-α) := by
    simp [claytonNegGen_apply, Real.zero_rpow hp_pos.ne']
  rcases le_or_gt 1 ((u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α)) with hge | hlt
  · set w : ℝ := ((u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α) - 1) ^ (-1 / α)
    have hsum_nn : 0 ≤ (u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α) - 1 := sub_nonneg.mpr hge
    have hsum_le1 : (u₁ : ℝ) ^ (-α) + (u₂ : ℝ) ^ (-α) - 1 ≤ 1 := by
      have hu1 : (u₁ : ℝ) ^ (-α) ≤ 1 :=
        Real.rpow_le_one (unitInterval.nonneg u₁) (unitInterval.le_one u₁) hp_pos.le
      have hu2 : (u₂ : ℝ) ^ (-α) ≤ 1 :=
        Real.rpow_le_one (unitInterval.nonneg u₂) (unitInterval.le_one u₂) hp_pos.le
      linarith
    have hw_mem : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hsum_nn _, Real.rpow_le_one hsum_nn hsum_le1 hexp_pos.le⟩
    have hinv_eq : claytonNegGen α w = claytonNegGen α u₁ + claytonNegGen α u₂ := by
      rw [claytonNegGen_apply, hs_eq]
      dsimp only [w]
      rw [← Real.rpow_mul hsum_nn, show (-1 / α) * (-α) = 1 by field_simp [hα.2.ne],
        Real.rpow_one]
      congr 1; ring
    rw [← hinv_eq, archimedeanPseudoInv_apply_self hpre hw_mem, max_eq_left hsum_nn]
  · have hge0 : claytonNegGen α 0 ≤ claytonNegGen α u₁ + claytonNegGen α u₂ := by
      rw [h0_val, hs_eq]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
    rw [archimedeanPseudoInv_eq_zero_of_ge hpre hge0, max_eq_right (by linarith),
      Real.zero_rpow hexp_pos.ne']

/-- Helper: for `α ∈ [-1, 0)` and `u₁, u₂ ∈ (0, 1]` with `u₁^{-α} + u₂^{-α} ≥ 1`, the ratio
`(u₁^{-α} + u₂^{-α} - 1)^{1/(-α)} / (u₁ u₂)` is nondecreasing as `u₁, u₂` increase. -/
private lemma claytonNeg_ratio_monotoneOn_core {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 0)
    {u₁ u₂ : ℝ → ℝ} (hu₁_pos : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ 0 < u₁ t * u₂ t}, 0 < u₁ t)
    (hu₂_pos : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ 0 < u₁ t * u₂ t}, 0 < u₂ t)
    (hu₁_le : ∀ t, u₁ t ≤ 1) (hu₂_le : ∀ t, u₂ t ≤ 1)
    (hu₁_mono : Monotone u₁) (hu₂_mono : Monotone u₂) :
    MonotoneOn
      (fun t ↦ (max (u₁ t ^ (-α) + u₂ t ^ (-α) - 1) 0) ^ (-1 / α) / (u₁ t * u₂ t))
      {t : ℝ | 0 ≤ t ∧ 0 < u₁ t * u₂ t} := by
  have hp_pos : 0 < -α := neg_pos.mpr hα.2
  have hexp_pos : 0 < -1 / α := by
    rw [show (-1 : ℝ) / α = 1 / (-α) by ring]
    exact div_pos one_pos hp_pos
  intro s hs t ht hst
  dsimp only
  rcases le_or_gt (u₁ s ^ (-α) + u₂ s ^ (-α)) 1 with hs_le | hs_gt
  · have hs0 : (max (u₁ s ^ (-α) + u₂ s ^ (-α) - 1) 0) ^ (-1 / α) / (u₁ s * u₂ s) = 0 := by
      rw [max_eq_right (by linarith), Real.zero_rpow hexp_pos.ne', zero_div]
    rw [hs0]
    exact div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (ht.2.le)
  · have ht_gt : 1 < u₁ t ^ (-α) + u₂ t ^ (-α) := by
      have h1 := Real.rpow_le_rpow (hu₁_pos s hs).le (hu₁_mono hst) hp_pos.le
      have h2 := Real.rpow_le_rpow (hu₂_pos s hs).le (hu₂_mono hst) hp_pos.le
      linarith
    have hs_nn : 0 < u₁ s ^ (-α) + u₂ s ^ (-α) - 1 := sub_pos.mpr hs_gt
    have ht_nn : 0 < u₁ t ^ (-α) + u₂ t ^ (-α) - 1 := sub_pos.mpr ht_gt
    rw [max_eq_left hs_nn.le, max_eq_left ht_nn.le]
    have hpow_le :
        ((u₁ s ^ (-α) + u₂ s ^ (-α) - 1) ^ (-1 / α) / (u₁ s * u₂ s)) ^ (-α) ≤
          ((u₁ t ^ (-α) + u₂ t ^ (-α) - 1) ^ (-1 / α) / (u₁ t * u₂ t)) ^ (-α) := by
      have hsimp (r : ℝ) (hr1 : 0 < u₁ r) (hr2 : 0 < u₂ r)
          (hrd : 0 < u₁ r ^ (-α) + u₂ r ^ (-α) - 1) :
          ((u₁ r ^ (-α) + u₂ r ^ (-α) - 1) ^ (-1 / α) / (u₁ r * u₂ r)) ^ (-α) =
            (u₁ r ^ (-α) + u₂ r ^ (-α) - 1) / (u₁ r ^ (-α) * u₂ r ^ (-α)) := by
        have hpr : u₁ r * u₂ r = (u₁ r ^ (-α) * u₂ r ^ (-α)) ^ (-1 / α) := by
          rw [Real.mul_rpow (Real.rpow_pos_of_pos hr1 _).le (Real.rpow_pos_of_pos hr2 _).le,
            ← Real.rpow_mul hr1.le, ← Real.rpow_mul hr2.le,
            show (-α) * (-1 / α) = 1 by field_simp [hα.2.ne], Real.rpow_one, Real.rpow_one]
        rw [hpr, ← Real.div_rpow hrd.le (mul_pos (Real.rpow_pos_of_pos hr1 _)
            (Real.rpow_pos_of_pos hr2 _)).le,
          ← Real.rpow_mul (div_nonneg hrd.le (mul_pos (Real.rpow_pos_of_pos hr1 _)
            (Real.rpow_pos_of_pos hr2 _)).le),
          show (-1 / α) * (-α) = 1 by field_simp [hα.2.ne], Real.rpow_one]
      rw [hsimp s (hu₁_pos s hs) (hu₂_pos s hs) hs_nn,
        hsimp t (hu₁_pos t ht) (hu₂_pos t ht) ht_nn]
      set a₁ := u₁ s ^ (-α); set b₁ := u₂ s ^ (-α)
      set a₂ := u₁ t ^ (-α); set b₂ := u₂ t ^ (-α)
      have ha₁ : 0 < a₁ := Real.rpow_pos_of_pos (hu₁_pos s hs) _
      have hb₁ : 0 < b₁ := Real.rpow_pos_of_pos (hu₂_pos s hs) _
      have ha₂ : a₂ ≤ 1 := Real.rpow_le_one (hu₁_pos t ht).le (hu₁_le t) hp_pos.le
      have hb₂ : b₂ ≤ 1 := Real.rpow_le_one (hu₂_pos t ht).le (hu₂_le t) hp_pos.le
      have ha₁₂ : a₁ ≤ a₂ := Real.rpow_le_rpow (hu₁_pos s hs).le (hu₁_mono hst) hp_pos.le
      have hb₁₂ : b₁ ≤ b₂ := Real.rpow_le_rpow (hu₂_pos s hs).le (hu₂_mono hst) hp_pos.le
      have ha₂_pos : 0 < a₂ := ha₁.trans_le ha₁₂
      have hb₂_pos : 0 < b₂ := hb₁.trans_le hb₁₂
      have h1 : (a₁ + b₁ - 1) / (a₁ * b₁) ≤ (a₂ + b₁ - 1) / (a₂ * b₁) := by
        rw [div_le_div_iff₀ (mul_pos ha₁ hb₁) (mul_pos ha₂_pos hb₁)]
        have hdiff : (a₂ + b₁ - 1) * (a₁ * b₁) - (a₁ + b₁ - 1) * (a₂ * b₁) =
            b₁ * (1 - b₁) * (a₂ - a₁) := by ring
        have hnn : 0 ≤ b₁ * (1 - b₁) * (a₂ - a₁) :=
          mul_nonneg (mul_nonneg hb₁.le (sub_nonneg.mpr (hb₁₂.trans hb₂))) (sub_nonneg.mpr ha₁₂)
        linarith
      have h2 : (a₂ + b₁ - 1) / (a₂ * b₁) ≤ (a₂ + b₂ - 1) / (a₂ * b₂) := by
        rw [div_le_div_iff₀ (mul_pos ha₂_pos hb₁) (mul_pos ha₂_pos hb₂_pos)]
        have hdiff : (a₂ + b₂ - 1) * (a₂ * b₁) - (a₂ + b₁ - 1) * (a₂ * b₂) =
            a₂ * (1 - a₂) * (b₂ - b₁) := by ring
        have hnn : 0 ≤ a₂ * (1 - a₂) * (b₂ - b₁) :=
          mul_nonneg (mul_nonneg ha₂_pos.le (sub_nonneg.mpr ha₂)) (sub_nonneg.mpr hb₁₂)
        linarith
      exact h1.trans h2
    have hback := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (Real.rpow_pos_of_pos hs_nn _).le hs.2.le) _)
      hpow_le hexp_pos.le
    simpa only [← Real.rpow_mul (div_nonneg (Real.rpow_pos_of_pos hs_nn _).le hs.2.le),
      ← Real.rpow_mul (div_nonneg (Real.rpow_pos_of_pos ht_nn _).le ht.2.le),
      show (-α) * (-1 / α) = 1 by field_simp [hα.2.ne], Real.rpow_one] using hback

/-- **Table 1 (`C_4`), negative-parameter parallel ratio direction (`α ∈ [-1, 0)`)**:
`M.parallelCopulaRatio` is monotone on `{t ≥ 0 | 0 < u₁(t) u₂(t)}`, recovering Table 1's
`T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D` directions. -/
theorem claytonNeg_parallelCopulaRatio_monotoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 0)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (claytonNegCopula α hα)) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono_core := claytonNeg_ratio_monotoneOn_core hα
    (u₁ := fun t ↦ cdf (M.marginal 0) t) (u₂ := fun t ↦ cdf (M.marginal 1) t)
    (fun t ht ↦ ((prod_pos_iff_mem (fun i ↦ cdf_nonneg (M.marginal i) t)).mp
      (by simpa [Fin.prod_univ_two] using ht.2)) 0)
    (fun t ht ↦ ((prod_pos_iff_mem (fun i ↦ cdf_nonneg (M.marginal i) t)).mp
      (by simpa [Fin.prod_univ_two] using ht.2)) 1)
    (fun t ↦ cdf_le_one _ t) (fun t ↦ cdf_le_one _ t)
    (monotone_cdf _) (monotone_cdf _)
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := fun s hs t ht hst ↦ by
    have heq : ∀ r : ℝ,
        M.parallelCopulaRatio r =
          (max (cdf (M.marginal 0) r ^ (-α) + cdf (M.marginal 1) r ^ (-α) - 1) 0) ^ (-1 / α) /
            (cdf (M.marginal 0) r * cdf (M.marginal 1) r) := fun r ↦ by
      rw [DependentComponentModel.parallelCopulaRatio_apply, hc,
        MultivariateCopula.equivBivariate_symm_apply, claytonNegCopula_apply,
        coe_cdfUnit, coe_cdfUnit, Fin.prod_univ_two]
    rw [heq s, heq t]
    exact hmono_core ⟨hs.1, by simpa [Fin.prod_univ_two] using hs.2⟩
      ⟨ht.1, by simpa [Fin.prod_univ_two] using ht.2⟩ hst
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

/-- **Table 1 (`C_4`), negative-parameter series survival ratio direction (`α ∈ [-1, 0)`)**:
when `M.copula = (MultivariateCopula.equivBivariate.symm (claytonNegCopula α hα)).survival`,
`M.seriesSurvivalCopulaRatio` is antitone on `{t ≥ 0 | 0 < û₁(t) û₂(t)}`, recovering Table 1's
`T_S^D ≤_hr T_S^I` direction (and `T_S^D ≤_st T_S^I`, `T_S^D ≤_mrl T_S^I`). -/
theorem claytonNeg_seriesSurvivalCopulaRatio_antitoneOn (M : DependentComponentModel 2)
    {α : ℝ} (hα : α ∈ Set.Ico (-1 : ℝ) 0)
    (hc : M.copula = (MultivariateCopula.equivBivariate.symm (claytonNegCopula α hα)).survival) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := fun s hs t ht hst ↦ by
    have heq : ∀ r : ℝ,
        M.seriesSurvivalCopulaRatio r =
          (max (survivalFun (M.marginal 0) r ^ (-α) + survivalFun (M.marginal 1) r ^ (-α) - 1)
            0) ^ (-1 / α) / (survivalFun (M.marginal 0) r * survivalFun (M.marginal 1) r) :=
      fun r ↦ by
        rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hc,
          MultivariateCopula.survival_survival, MultivariateCopula.equivBivariate_symm_apply,
          claytonNegCopula_apply, M.coe_symm_cdfUnit, M.coe_symm_cdfUnit, Fin.prod_univ_two]
    have hshift := claytonNeg_ratio_monotoneOn_core hα
      (u₁ := fun x ↦ survivalFun (M.marginal 0) (t - x))
      (u₂ := fun x ↦ survivalFun (M.marginal 1) (t - x))
      (fun x hx ↦ ((prod_pos_iff_mem (fun i ↦ survivalFun_nonneg (M.marginal i) (t - x))).mp
        (by simpa [Fin.prod_univ_two] using hx.2)) 0)
      (fun x hx ↦ ((prod_pos_iff_mem (fun i ↦ survivalFun_nonneg (M.marginal i) (t - x))).mp
        (by simpa [Fin.prod_univ_two] using hx.2)) 1)
      (fun x ↦ survivalFun_le_one _ _) (fun x ↦ survivalFun_le_one _ _)
      (fun _ _ h ↦ antitone_survivalFun _ (sub_le_sub_left h t))
      (fun _ _ h ↦ antitone_survivalFun _ (sub_le_sub_left h t))
    have h0 := hshift (⟨le_rfl, by simpa [Fin.prod_univ_two] using ht.2⟩ :
        (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧
          0 < survivalFun (M.marginal 0) (t - x) * survivalFun (M.marginal 1) (t - x)})
      ⟨sub_nonneg.mpr hst, by simpa [Fin.prod_univ_two] using hs.2⟩ (sub_nonneg.mpr hst)
    rw [heq s, heq t]
    simpa using h0
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

end ClaytonNegative

/-! ### 3. Table 1 (`C_4`) `- 1` Formula Erratum for `d ≥ 3` -/

section Table1Erratum

/-- Literal Table 1 Clayton formula (`main.tex` line 603): `(∑_{i=1}^d u_i^{-α} - 1)^{-1/α}`. -/
def claytonTableOneFormula (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  ((∑ i : Fin d, (u i : ℝ) ^ (-α)) - 1) ^ (-1 / α)

/-- **Counterexample to Table 1's `n`-variate `- 1` Clayton formula (`main.tex` line 603)**:
for `d = 3` and `α = 1`, setting `u = Function.update 1 0 (1/2) = (1/2, 1, 1)` gives
`(2 + 1 + 1 - 1)^{-1} = 1/3 ≠ 1/2`, violating the uniform-marginal copula axiom. -/
theorem clayton_table1_three_not_copula :
    ¬ IsMultivariateCopula 3 (claytonTableOneFormula 3 1) := by
  intro h
  have hunif := (isMultivariateCopula_iff.mp h).2.1
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 := hunif 0 half
  have hval : claytonTableOneFormula 3 1 (Function.update 1 0 half) = 1 / 3 := by
    simp only [claytonTableOneFormula, Fin.sum_univ_three]
    norm_num [half]
  rw [hval] at h0
  change (1 / 3 : ℝ) = 1 / 2 at h0
  norm_num at h0

/-- **Counterexample to Table 1's unguarded `C_4 / C_1 ↑` and `Ĉ_4 / Ĉ_1 ↓` directions for
`α > 0` (`main.tex` lines 603–604)**: on i.i.d. unit exponential marginals (`expMeasure 1`) with
bivariate positive-parameter Clayton copula `claytonMultivariate 2 1 one_pos` (and its survival
copula), both `T_P^I ≤_rhr T_P^D` and `T_S^D ≤_hr T_S^I` fail. -/
theorem not_clayton_pos_table1_directions :
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 :=
      measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
        (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
    let M_par : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ inferInstance, fun _ ↦ hsupp,
        claytonMultivariate 2 1 one_pos⟩
    let M_ser : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ inferInstance, fun _ ↦ hsupp,
        (claytonMultivariate 2 1 one_pos).survival⟩
    ¬ RevHazardRateLe M_par.parallelIndepLaw M_par.parallelLaw ∧
      ¬ HazardRateLe M_ser.seriesLaw M_ser.seriesIndepLaw := by
  intro hprob hsupp M_par M_ser
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := hprob
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hle23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hs2 : survivalFun (expMeasure 1) (Real.log 2) = 1 / 2 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos hlog2, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hs3 : survivalFun (expMeasure 1) (Real.log 3) = 1 / 3 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos hlog3, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hc2 : cdf (expMeasure 1) (Real.log 2) = 1 / 2 := by
    have := hs2; rw [survivalFun_def] at this; linarith
  have hc3 : cdf (expMeasure 1) (Real.log 3) = 2 / 3 := by
    have := hs3; rw [survivalFun_def] at this; linarith
  refine ⟨fun hrhr ↦ ?_, fun hhr ↦ ?_⟩
  · have h := revHazardRateLe_iff.mp hrhr hle23
    rw [M_par.cdf_parallelIndepLaw, M_par.cdf_parallelIndepLaw,
      M_par.cdf_parallelLaw, M_par.cdf_parallelLaw] at h
    simp only [M_par, claytonMultivariate_apply, claytonMultivariateFun_def,
      Fin.prod_univ_two, Fin.sum_univ_two, coe_cdfUnit, hc2, hc3] at h
    have hne2 : ¬ ∃ i : Fin 2, cdfUnit (expMeasure 1) (Real.log 2) = 0 := by
      rintro ⟨i, hi⟩; have := congrArg Subtype.val hi; simp [coe_cdfUnit, hc2] at this
    have hne3 : ¬ ∃ i : Fin 2, cdfUnit (expMeasure 1) (Real.log 3) = 0 := by
      rintro ⟨i, hi⟩; have := congrArg Subtype.val hi; simp [coe_cdfUnit, hc3] at this
    simp only [hne2, hne3, ↓reduceIte] at h
    norm_num at h
  · have h := hazardRateLe_iff.mp hhr hlog2 hle23
    rw [M_ser.survivalFun_seriesLaw, M_ser.survivalFun_seriesLaw,
      M_ser.survivalFun_seriesIndepLaw, M_ser.survivalFun_seriesIndepLaw] at h
    simp only [M_ser, MultivariateCopula.survival_survival, claytonMultivariate_apply,
      claytonMultivariateFun_def, Fin.prod_univ_two, Fin.sum_univ_two,
      unitInterval.coe_symm_eq, coe_cdfUnit, hc2, hc3, hs2, hs3] at h
    have hne2 : ¬ ∃ i : Fin 2, unitInterval.symm (cdfUnit (expMeasure 1) (Real.log 2)) = 0 := by
      rintro ⟨i, hi⟩; have := congrArg Subtype.val hi
      simp [unitInterval.coe_symm_eq, coe_cdfUnit, hc2] at this; norm_num at this
    have hne3 : ¬ ∃ i : Fin 2, unitInterval.symm (cdfUnit (expMeasure 1) (Real.log 3)) = 0 := by
      rintro ⟨i, hi⟩; have := congrArg Subtype.val hi
      simp [unitInterval.coe_symm_eq, coe_cdfUnit, hc3] at this; norm_num at this
    simp only [hne2, hne3, ↓reduceIte] at h
    norm_num at h

end Table1Erratum

end Papers.arxiv_2503_21286
