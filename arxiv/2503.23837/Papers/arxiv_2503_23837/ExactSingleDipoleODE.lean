module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.DipoleArrayGluing

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exact $L^1$-Carathéodory ODE Solution and Single-Dipole Transfer Matrix

Exact Carathéodory fundamental pair `(exactFund1, exactFund2)` for
$-y'' + (V(t) - \varepsilon^2 k^2) y = 0$ on $[-1, 1]$ with $V \in L^1([-1, 1])$, Wronskian
conservation, $O(\varepsilon^2 k^2)$ perturbation bounds, and `exactSingleDipoleTransferMatrix`
(`arXiv:2503.23837`, Section 5, eqs. `(5.4)`–`(5.11)`). All results use standard Lean axioms.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:example}`, Theorem 5
  `\label{thm:TransMatrixV}`, lines 834–970, eqs. `(5.4)`–`(5.12)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology

/-! ### Carathéodory linear ODE and global $C^1$ fundamental pair (`[-1, 1]`) -/

private noncomputable def exactField (V : ℝ → ℝ) (eps k t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (V t - eps ^ 2 * k ^ 2) * p.1)

private lemma integrableOn_mul_continuousOn_of_compact {s : Set ℝ} (hs : IsCompact s)
    {f g : ℝ → ℝ} (hf : IntegrableOn f s volume) (hg : ContinuousOn g s) :
    IntegrableOn (fun t => f t * g t) s volume := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hg
  refine (hf.norm.mul_const (max M 0)).mono'
    (hf.aestronglyMeasurable.mul (hg.aestronglyMeasurable hs.measurableSet)) ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegral_prod_eq {f : ℝ → ℝ × ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s) = (∫ s in a..b, (f s).1, ∫ s in a..b, (f s).2) :=
  Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hf).symm
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hf).symm

private lemma exactField_isCaratheodoryLipschitz (V : ℝ → ℝ) (eps k : ℝ)
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) :
    ODE.IsCaratheodoryLipschitzOn (exactField V eps k) (-1) 1
      (fun t => 1 + |V t| + eps ^ 2 * k ^ 2) := by
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1) 1) volume :=
    continuousOn_const.integrableOn_Icc
  have hc2 : IntegrableOn (fun _ : ℝ => eps ^ 2 * k ^ 2) (Set.Icc (-1) 1) volume :=
    continuousOn_const.integrableOn_Icc
  refine ⟨by norm_num, (hc.add hV.norm).add hc2, Eventually.of_forall fun _ => by positivity,
    fun p => aestronglyMeasurable_const.prodMk
      ((hV.aestronglyMeasurable.sub aestronglyMeasurable_const).mul aestronglyMeasurable_const),
    by simp [exactField], Eventually.of_forall fun t p q => ?_⟩
  simp only [exactField, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
  have htri := abs_sub (V t) (eps ^ 2 * k ^ 2)
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg eps) (sq_nonneg k))] at htri
  refine ⟨(le_max_right |p.1 - q.1| |p.2 - q.2|).trans (le_mul_of_one_le_left
    (le_max_iff.mpr (Or.inl (abs_nonneg _)))
    (by linarith [abs_nonneg (V t), mul_nonneg (sq_nonneg eps) (sq_nonneg k)])), ?_⟩
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (by linarith) (le_max_left _ _) (abs_nonneg _) (by positivity)

private noncomputable def exactSolVec (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := by
  classical
  exact if hV : IntegrableOn V (Set.Icc (-1) 1) volume then
    (exactField_isCaratheodoryLipschitz V eps k hV).forwardSol p₀ t
  else p₀

private noncomputable def exactSolDeriv (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t < -1 then p₀.2
  else if t ≤ 1 then (exactSolVec V eps k p₀ t).2 else (exactSolVec V eps k p₀ 1).2

private noncomputable def exactSol (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ :=
  p₀.1 + ∫ s in (-1 : ℝ)..t, exactSolDeriv V eps k p₀ s

private lemma exactSolVec_neg_one (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) :
    exactSolVec V eps k p₀ (-1) = p₀ := by
  by_cases hV : IntegrableOn V (Set.Icc (-1) 1) volume <;> simp [exactSolVec, hV]

private lemma exactSolDeriv_continuous (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) :
    Continuous (exactSolDeriv V eps k p₀) := by
  let proj : ℝ → ℝ := fun t => max (-1) (min 1 t)
  let g : ℝ → ℝ := fun t => (exactSolVec V eps k p₀ (proj t)).2
  have hg_cont : Continuous g := by
    by_cases hV : IntegrableOn V (Set.Icc (-1) 1) volume
    · have hv : ContinuousOn (exactSolVec V eps k p₀) (Set.Icc (-1) 1) :=
        ((exactField_isCaratheodoryLipschitz V eps k hV).continuousOn_forwardSol p₀).congr
          fun _ _ => by simp [exactSolVec, dite_eq_left hV]
      exact (continuous_snd.comp_continuousOn hv).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun t => ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 t)⟩
    · simp only [g, exactSolVec, dite_eq_right hV]; exact continuous_const
  rw [show exactSolDeriv V eps k p₀ =
      fun t : ℝ => if -1 ≤ t then (if t ≤ 1 then g t else g 1) else p₀.2 by
    ext t; by_cases hlt : t < -1
    · simp [exactSolDeriv, hlt, not_le.mpr hlt]
    · by_cases hle1 : t ≤ 1 <;> simp [exactSolDeriv, hlt, not_lt.mp hlt, hle1, g, proj]]
  exact Continuous.if_le (Continuous.if_le hg_cont continuous_const continuous_id continuous_const
    fun _ ht => by rw [ht]) continuous_const continuous_const continuous_id fun _ ht => by
    rw [← ht]; simp [g, show proj (-1) = -1 by simp [proj], exactSolVec_neg_one,
      (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma exactSol_hasDerivAt (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (exactSol V eps k p₀) (exactSolDeriv V eps k p₀ t) t :=
  let hc := exactSolDeriv_continuous V eps k p₀
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-1) t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add p₀.1

private lemma exactSol_continuous (V : ℝ → ℝ) (eps k : ℝ) (p₀ : ℝ × ℝ) :
    Continuous (exactSol V eps k p₀) :=
  continuous_iff_continuousAt.mpr fun t => (exactSol_hasDerivAt V eps k p₀ t).continuousAt

private lemma exactSol_and_deriv_eq_on_Icc {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) (eps k : ℝ) (p₀ : ℝ × ℝ) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, (exactSolVec V eps k p₀ t).1 = exactSol V eps k p₀ t ∧
      exactSolDeriv V eps k p₀ t =
        p₀.2 + ∫ s in (-1 : ℝ)..t, (V s - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ s := by
  have hf := exactField_isCaratheodoryLipschitz V eps k hV
  have hd : ∀ t, exactSolVec V eps k p₀ t = hf.forwardSol p₀ t := fun t => dite_eq_left hV
  have hi : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → IntervalIntegrable
      (fun s => exactField V eps k s (hf.forwardSol p₀ s)) volume (-1) t := fun ht =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf.integrableOn_comp (hf.continuousOn_forwardSol p₀)).mono_set
        (Set.Icc_subset_Icc_right ht.2))
  have h1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (exactSolVec V eps k p₀ t).1 = exactSol V eps k p₀ t := by
    intro t ht; have heq := hf.forwardSol_eq_add_intervalIntegral p₀ t ht
    rw [intervalIntegral_prod_eq (hi ht)] at heq
    have hc : (∫ s in (-1 : ℝ)..t, (exactField V eps k s (hf.forwardSol p₀ s)).1) =
        ∫ s in (-1 : ℝ)..t, exactSolDeriv V eps k p₀ s := intervalIntegral.integral_congr
      fun s hs => by rw [Set.uIcc_of_le ht.1] at hs; simp [exactField, exactSolDeriv, hd,
        not_lt.mpr hs.1, hs.2.trans ht.2]
    rw [hd, congrArg Prod.fst heq, Prod.fst_add, hc, exactSol]
  intro t ht; refine ⟨h1 t ht, ?_⟩
  have heq := hf.forwardSol_eq_add_intervalIntegral p₀ t ht
  rw [intervalIntegral_prod_eq (hi ht)] at heq
  have hc : (∫ s in (-1 : ℝ)..t, (exactField V eps k s (hf.forwardSol p₀ s)).2) =
      ∫ s in (-1 : ℝ)..t, (V s - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le ht.1] at hs
      have hfs := h1 s ⟨hs.1, hs.2.trans ht.2⟩; rw [hd] at hfs; simp [exactField, hfs]
  simp only [exactSolDeriv, hd, not_lt.mpr ht.1, ht.2, ite_false, ite_true]
  rw [congrArg Prod.snd heq, Prod.snd_add, hc]

private lemma exactSol_at_one {V : ℝ → ℝ} (hV : IntegrableOn V (Set.Icc (-1) 1) volume)
    (eps k : ℝ) (p₀ : ℝ × ℝ) :
    let hf := exactField_isCaratheodoryLipschitz V eps k hV
    exactSol V eps k p₀ 1 = (hf.forwardSol p₀ 1).1 ∧
    exactSolDeriv V eps k p₀ 1 = (hf.forwardSol p₀ 1).2 := by
  refine ⟨?_, ?_⟩
  · have h := (exactSol_and_deriv_eq_on_Icc hV eps k p₀ 1 ⟨by norm_num, le_rfl⟩).1
    rw [show exactSolVec V eps k p₀ 1 = _ from dite_eq_left hV] at h; exact h.symm
  · simp only [exactSolDeriv, show ¬((1 : ℝ) < -1) by norm_num, ite_false,
      show (1 : ℝ) ≤ 1 from le_rfl, ite_true, exactSolVec, dite_eq_left hV]

private lemma exactSolDeriv_hasDerivAt_on_Ioo {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    (eps k : ℝ) (p₀ : ℝ × ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (exactSolDeriv V eps k p₀)
      ((V t - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ t) t := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, hV_int, huC1, _, _, _, _, _, hode⟩
  have hV : IntegrableOn V (Set.Icc (-1) 1) volume := hV_int.integrableOn
  let q : ℝ → ℝ := fun s => deriv u s / u s
  let g : ℝ → ℝ := fun s => q s * exactSol V eps k p₀ s
  let F : ℝ → ℝ := fun s => q s ^ 2 * exactSol V eps k p₀ s - q s * exactSolDeriv V eps k p₀ s
  have hqc : Continuous q := (huC1.continuous_deriv le_rfl).div huC1.continuous h.ne_zero
  have hFc : Continuous F := ((hqc.pow 2).mul (exactSol_continuous V eps k p₀)).sub
    (hqc.mul (exactSolDeriv_continuous V eps k p₀))
  have hgd : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (V s * exactSol V eps k p₀ s - F s) s :=
    fun s hs => by
      have hus : u s ≠ 0 := h.ne_zero s
      have hqd : HasDerivAt q (V s - q s ^ 2) s := by
        refine ((hode s (ne_of_gt hs.1) (ne_of_lt hs.2)).div
          (huC1.differentiable one_ne_zero s).hasDerivAt hus).congr_deriv ?_
        dsimp [q]; field_simp [hus]
      exact (hqd.mul (exactSol_hasDerivAt V eps k p₀ s)).congr_deriv (by dsimp [F]; ring)
  have hVs : ∀ a b : ℝ, IntervalIntegrable (fun s => V s * exactSol V eps k p₀ s) volume a b :=
    fun a b => intervalIntegrable_iff.mpr ((integrableOn_mul_continuousOn_of_compact isCompact_uIcc
      hV_int.integrableOn (exactSol_continuous V eps k p₀).continuousOn).mono_set
      Set.uIoc_subset_uIcc)
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun s => (V s - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ s) volume a b := fun a b => by
    rw [show (fun s => (V s - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ s) =
        fun s => V s * exactSol V eps k p₀ s - eps ^ 2 * k ^ 2 * exactSol V eps k p₀ s from
      funext fun _ => by ring]
    exact (hVs a b).sub
      (((exactSol_continuous V eps k p₀).const_mul (eps ^ 2 * k ^ 2)).intervalIntegrable a b)
  have heq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      exactSolDeriv V eps k p₀ y = (exactSolDeriv V eps k p₀ 0 - g 0) + g y +
        ∫ s in (0 : ℝ)..y, (F s - eps ^ 2 * k ^ 2 * exactSol V eps k p₀ s) := fun y hy => by
    have hmy := (exactSol_and_deriv_eq_on_Icc hV eps k p₀ y ⟨hy.1.le, hy.2.le⟩).2
    have hm0 := (exactSol_and_deriv_eq_on_Icc hV eps k p₀ 0 ⟨by norm_num, by norm_num⟩).2
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 y)
    have hgs : (∫ s in (0 : ℝ)..y, (V s * exactSol V eps k p₀ s - F s)) = g y - g 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_)
        ((hVs 0 y).sub (hFc.intervalIntegrable 0 y))
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact hgd s ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hec : IntervalIntegrable (fun s => eps ^ 2 * k ^ 2 * exactSol V eps k p₀ s) volume 0 y :=
      ((exactSol_continuous V eps k p₀).const_mul (eps ^ 2 * k ^ 2)).intervalIntegrable 0 y
    rw [intervalIntegral.integral_sub (hVs 0 y) (hFc.intervalIntegrable 0 y)] at hgs
    have hsub : (∫ s in (0 : ℝ)..y, (V s - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ s) =
        (∫ s in (0 : ℝ)..y, V s * exactSol V eps k p₀ s) -
          ∫ s in (0 : ℝ)..y, eps ^ 2 * k ^ 2 * exactSol V eps k p₀ s := by
      rw [← intervalIntegral.integral_sub (hVs 0 y) hec]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have hFe := (intervalIntegral.integral_sub (hFc.intervalIntegrable 0 y) hec).symm
    linarith
  have hRc : Continuous (fun s : ℝ => F s - eps ^ 2 * k ^ 2 * exactSol V eps k p₀ s) :=
    hFc.sub (continuous_const.mul (exactSol_continuous V eps k p₀))
  refine ((((hgd t ht).const_add (exactSolDeriv V eps k p₀ 0 - g 0)).add
    (intervalIntegral.integral_hasDerivAt_right (hRc.intervalIntegrable 0 t)
      (hRc.stronglyMeasurableAtFilter volume (𝓝 t)) hRc.continuousAt)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq)).congr_deriv (by ring)

/-- First canonical Carathéodory fundamental solution solving
$-y'' + (V(t) - \varepsilon^2 k^2) y = 0$ on $[-1, 1]$ with $y(-1) = 1$, $y'(-1) = 0$. -/
noncomputable def exactFund1 (V : ℝ → ℝ) (eps k : ℝ) : ℝ → ℝ := exactSol V eps k (1, 0)

/-- Derivative of `exactFund1`. -/
noncomputable def exactFund1Deriv (V : ℝ → ℝ) (eps k : ℝ) : ℝ → ℝ := exactSolDeriv V eps k (1, 0)

/-- Second canonical Carathéodory fundamental solution solving
$-y'' + (V(t) - \varepsilon^2 k^2) y = 0$ on $[-1, 1]$ with $y(-1) = 0$, $y'(-1) = 1$. -/
noncomputable def exactFund2 (V : ℝ → ℝ) (eps k : ℝ) : ℝ → ℝ := exactSol V eps k (0, 1)

/-- Derivative of `exactFund2`. -/
noncomputable def exactFund2Deriv (V : ℝ → ℝ) (eps k : ℝ) : ℝ → ℝ := exactSolDeriv V eps k (0, 1)

@[simp] theorem exactFund1_neg_one (V : ℝ → ℝ) (eps k : ℝ) : exactFund1 V eps k (-1) = 1 := by
  simp [exactFund1, exactSol]

@[simp] theorem exactFund1Deriv_neg_one (V : ℝ → ℝ) (eps k : ℝ) :
    exactFund1Deriv V eps k (-1) = 0 := by
  simp [exactFund1Deriv, exactSolDeriv, exactSolVec_neg_one]

@[simp] theorem exactFund2_neg_one (V : ℝ → ℝ) (eps k : ℝ) : exactFund2 V eps k (-1) = 0 := by
  simp [exactFund2, exactSol]

@[simp] theorem exactFund2Deriv_neg_one (V : ℝ → ℝ) (eps k : ℝ) :
    exactFund2Deriv V eps k (-1) = 1 := by
  simp [exactFund2Deriv, exactSolDeriv, exactSolVec_neg_one]

theorem exactFund1_hasDerivAt (V : ℝ → ℝ) (eps k t : ℝ) :
    HasDerivAt (exactFund1 V eps k) (exactFund1Deriv V eps k t) t := exactSol_hasDerivAt V eps k _ t

theorem exactFund2_hasDerivAt (V : ℝ → ℝ) (eps k t : ℝ) :
    HasDerivAt (exactFund2 V eps k) (exactFund2Deriv V eps k t) t := exactSol_hasDerivAt V eps k _ t

theorem exactFund1Deriv_continuous (V : ℝ → ℝ) (eps k : ℝ) :
    Continuous (exactFund1Deriv V eps k) := exactSolDeriv_continuous V eps k (1, 0)

theorem exactFund2Deriv_continuous (V : ℝ → ℝ) (eps k : ℝ) :
    Continuous (exactFund2Deriv V eps k) := exactSolDeriv_continuous V eps k (0, 1)

theorem exactFund1Deriv_hasDerivAt_on_Ioo {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    (eps k : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (exactFund1Deriv V eps k) ((V t - eps ^ 2 * k ^ 2) * exactFund1 V eps k t) t :=
  exactSolDeriv_hasDerivAt_on_Ioo h eps k (1, 0) ht

theorem exactFund2Deriv_hasDerivAt_on_Ioo {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    (eps k : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (exactFund2Deriv V eps k) ((V t - eps ^ 2 * k ^ 2) * exactFund2 V eps k t) t :=
  exactSolDeriv_hasDerivAt_on_Ioo h eps k (0, 1) ht

private lemma exactSol_ac_and_ae_deriv {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) (eps k : ℝ) (p₀ : ℝ × ℝ) :
    AbsolutelyContinuousOnInterval (exactSol V eps k p₀) (-1) 1 ∧
      AbsolutelyContinuousOnInterval (exactSolDeriv V eps k p₀) (-1) 1 ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (-1) 1), HasDerivAt (exactSolDeriv V eps k p₀)
        ((V t - eps ^ 2 * k ^ 2) * exactSol V eps k p₀ t) t := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have h1 := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := exactSol V eps k p₀) hab
    (exactSolDeriv_continuous V eps k p₀).continuousOn.integrableOn_Icc).mpr
    fun t _ => by simp [exactSol]
  have hd := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := exactSolDeriv V eps k p₀) hab (integrableOn_mul_continuousOn_of_compact isCompact_Icc
      (hV.sub continuousOn_const.integrableOn_Icc)
      (exactSol_continuous V eps k p₀).continuousOn)).mpr
    fun t ht => by
      rw [show exactSolDeriv V eps k p₀ (-1) = p₀.2 by simp [exactSolDeriv, exactSolVec_neg_one]]
      exact (exactSol_and_deriv_eq_on_Icc hV eps k p₀ t ht).2
  exact ⟨h1.1, hd.1, hd.2⟩

/-- Conservation of the Wronskian of `(exactFund1, exactFund2)` on $[-1, 1]$ for any
$V \in L^1([-1, 1])$. -/
theorem exactFund_wronskian_eq_one {V : ℝ → ℝ} (hV : IntegrableOn V (Set.Icc (-1) 1) volume)
    (eps k : ℝ) :
    exactFund1 V eps k 1 * exactFund2Deriv V eps k 1 -
      exactFund1Deriv V eps k 1 * exactFund2 V eps k 1 = 1 := by
  obtain ⟨h1_ac, h1d_ac, h1d_ae⟩ := exactSol_ac_and_ae_deriv hV eps k (1, 0)
  obtain ⟨h2_ac, h2d_ac, h2d_ae⟩ := exactSol_ac_and_ae_deriv hV eps k (0, 1)
  let W : ℝ → ℝ := TauCeti.scalarWronskian
    (exactFund1 V eps k) (exactFund1Deriv V eps k) (exactFund2 V eps k) (exactFund2Deriv V eps k)
  have hW_eq : W = fun t => exactSol V eps k (1, 0) t * exactSolDeriv V eps k (0, 1) t -
      exactSolDeriv V eps k (1, 0) t * exactSol V eps k (0, 1) t :=
    TauCeti.scalarWronskian_def _ _ _ _
  have hW_ac : AbsolutelyContinuousOnInterval W (-1) 1 := by
    rw [hW_eq]; exact (h1_ac.mul h2d_ac).sub (h1d_ac.mul h2_ac)
  have hW_ae : ∀ᵐ t, t ∈ Set.uIcc (-1 : ℝ) 1 → HasDerivAt W 0 t := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h1d_ae,
      (ae_restrict_iff' measurableSet_Icc).mp h2d_ae] with t hd1 hd2 ht
    rw [hW_eq]
    exact (((exactSol_hasDerivAt V eps k (1, 0) t).mul (hd2 ht)).sub
      ((hd1 ht).mul (exactSol_hasDerivAt V eps k (0, 1) t))).congr_deriv (by ring)
  obtain ⟨C, hC⟩ := hW_ac.const_of_ae_hasDerivAt_zero hW_ae
  have hW_m1 : W (-1) = 1 := by simp [W, TauCeti.scalarWronskian_apply]
  have hW_1 : W 1 = exactFund1 V eps k 1 * exactFund2Deriv V eps k 1 -
      exactFund1Deriv V eps k 1 * exactFund2 V eps k 1 := TauCeti.scalarWronskian_apply _ _ _ _ 1
  linarith [hC 1 Set.right_mem_uIcc, hC (-1) Set.left_mem_uIcc]

/-! ### Quantitative Carathéodory perturbation bounds ($\varepsilon \to 0^+$) -/

private lemma deriv_u_at_ends' {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) :
    deriv u (-1 : ℝ) = 0 ∧ deriv u (1 : ℝ) = 0 := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, hleft, hright, _, _, _, _⟩
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique ((huC1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin (s := Set.Iio (-1 : ℝ)))
        fun x hx => by
          rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds (Set.mem_Iio.mp hx)) hleft).deriv_eq]
          simp))
  · exact tendsto_nhds_unique ((huC1.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))
        fun x hx => by
          rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds (Set.mem_Ioi.mp hx)) hright).deriv_eq]
          simp))

private lemma dipoleSecondSolution_deriv_continuous' {V u : ℝ → ℝ}
    (h : IsZeroEnergyResonant V u) : Continuous (deriv (dipoleSecondSolution u)) := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, _, _, _, _, _, _⟩
  rw [show deriv (dipoleSecondSolution u) =
      fun s : ℝ => deriv u s * (∫ r in (-1 : ℝ)..s, (u r)⁻¹ ^ 2) + (u s)⁻¹ from
    funext fun s => (dipoleSecondSolution_hasDerivAt h s).deriv]
  have hinv : Continuous (fun r : ℝ => (u r)⁻¹ ^ 2) := (huC1.continuous.inv₀ h.ne_zero).pow 2
  exact ((huC1.continuous_deriv le_rfl).mul
    (intervalIntegral.continuous_primitive (fun a b => hinv.intervalIntegrable a b) (-1))).add
    (huC1.continuous.inv₀ h.ne_zero)

private lemma dipoleSecondSolution_hasSecondDeriv' {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {t : ℝ} (hm1 : t ≠ -1) (hp1 : t ≠ 1) :
    HasDerivAt (deriv (dipoleSecondSolution u)) (V t * dipoleSecondSolution u t) t := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, _, _, _, _, _, hode⟩
  rw [show deriv (dipoleSecondSolution u) =
      fun s : ℝ => deriv u s * (∫ r in (-1 : ℝ)..s, (u r)⁻¹ ^ 2) + (u s)⁻¹ from
    funext fun s => (dipoleSecondSolution_hasDerivAt h s).deriv]
  have hinv : Continuous (fun s : ℝ => (u s)⁻¹ ^ 2) := (huC1.continuous.inv₀ h.ne_zero).pow 2
  convert ((hode t hm1 hp1).mul (intervalIntegral.integral_hasDerivAt_right
      (hinv.intervalIntegrable _ _) (hinv.stronglyMeasurableAtFilter volume (𝓝 t))
      hinv.continuousAt)).add ((huC1.differentiable one_ne_zero t).hasDerivAt.inv (h.ne_zero t))
    using 1
  have hut : u t ≠ 0 := h.ne_zero t
  rw [dipoleSecondSolution_apply]; field_simp [hut]; ring

private lemma zeroEnergy_ode_integral_eq {V : ℝ → ℝ} (hV : IntegrableOn V (Set.Icc (-1) 1) volume)
    {y y' : ℝ → ℝ} (hyc : Continuous y) (hy'c : Continuous y') (hy : ∀ s : ℝ, HasDerivAt y (y' s) s)
    (hy' : ∀ s : ℝ, s ≠ -1 → s ≠ 1 → HasDerivAt y' (V s * y s) s) :
    IntegrableOn (fun s => exactField V 0 0 s (y s, y' s)) (Set.Icc (-1) 1) volume ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, (y t, y' t) = (y (-1), y' (-1)) +
        ∫ s in (-1 : ℝ)..t, exactField V 0 0 s (y s, y' s) := by
  have hf2 : IntegrableOn (fun s => (V s - 0 ^ 2 * 0 ^ 2) * y s) (Set.Icc (-1) 1) volume :=
    (integrableOn_mul_continuousOn_of_compact isCompact_Icc hV hyc.continuousOn).congr_fun
      (fun s _ => by ring) measurableSet_Icc
  have hint_prod : IntegrableOn (fun s => exactField V 0 0 s (y s, y' s))
      (Set.Icc (-1) 1) volume := hy'c.continuousOn.integrableOn_Icc.prodMk hf2
  refine ⟨hint_prod, fun t ht => ?_⟩
  rw [intervalIntegral_prod_eq ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hint_prod.mono_set (Set.Icc_subset_Icc_right ht.2)))]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hy s)
    (hy'c.intervalIntegrable (-1) t)
  have hi2 : IntervalIntegrable (fun s => (V s - 0 ^ 2 * 0 ^ 2) * y s) volume (-1) t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf2.mono_set (Set.Icc_subset_Icc_right ht.2))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hy'c.continuousOn
    (fun s hs => by
      convert hy' s (ne_of_gt hs.1) (ne_of_lt (lt_of_lt_of_le hs.2 ht.2)) using 1; ring) hi2
  ext <;> simp only [Prod.fst_add, Prod.snd_add, exactField] <;> linarith

/-- Quantitative $O(k^2 \varepsilon^2)$ Carathéodory perturbation bounds for the fundamental
matrix at $t = 1$ as $\varepsilon \to 0^+$. -/
theorem exactFund_perturbation_bounds {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps : ℝ}, 0 ≤ eps → eps ≤ 1 →
      |exactFund1 V eps k 1 - resonanceContrast u| ≤ C * k ^ 2 * eps ^ 2 ∧
      |exactFund1Deriv V eps k 1| ≤ C * k ^ 2 * eps ^ 2 ∧
      |exactFund2 V eps k 1 - dipoleEta u / resonanceContrast u| ≤ C * k ^ 2 * eps ^ 2 ∧
      |exactFund2Deriv V eps k 1 - (resonanceContrast u)⁻¹| ≤ C * k ^ 2 * eps ^ 2 := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, hV_int, huC1, _, _, hum1, hu1, _, hode⟩
  have hV : IntegrableOn V (Set.Icc (-1) 1) volume := hV_int.integrableOn
  let w₁ : ℝ → ℝ × ℝ := fun t => (u t / u (-1), deriv u t / u (-1))
  let w₂ : ℝ → ℝ × ℝ :=
    fun t => (u (-1) * dipoleSecondSolution u t, u (-1) * deriv (dipoleSecondSolution u) t)
  have hw₁c1 : Continuous (fun t => (w₁ t).1) := huC1.continuous.div_const _
  have hw₁c2 : Continuous (fun t => (w₁ t).2) := (huC1.continuous_deriv le_rfl).div_const _
  have hw₂c1 : Continuous (fun t => (w₂ t).1) := continuous_const.mul (huC1.continuous.mul
    (intervalIntegral.continuous_primitive (fun a b =>
      ((huC1.continuous.inv₀ h.ne_zero).pow 2).intervalIntegrable a b) (-1)))
  have hw₂c2 : Continuous (fun t => (w₂ t).2) :=
    continuous_const.mul (dipoleSecondSolution_deriv_continuous' h)
  obtain ⟨hw₁_int, hw₁_sol⟩ := zeroEnergy_ode_integral_eq hV hw₁c1 hw₁c2
    (fun s => (huC1.differentiable one_ne_zero s).hasDerivAt.div_const _)
    (fun s hm1 hp1 => by convert (hode s hm1 hp1).div_const (u (-1)) using 1; dsimp [w₁]; ring)
  obtain ⟨hw₂_int, hw₂_sol⟩ := zeroEnergy_ode_integral_eq hV hw₂c1 hw₂c2
    (fun s => ((dipoleSecondSolution_hasDerivAt h s).differentiableAt.hasDerivAt).const_mul _)
    (fun s hm1 hp1 => by
      convert (dipoleSecondSolution_hasSecondDeriv' h hm1 hp1).const_mul (u (-1)) using 1
      dsimp [w₂]; ring)
  obtain ⟨hdu_m1, hdu_1⟩ := deriv_u_at_ends' h
  obtain ⟨_, hdv_m1, _, hdv_1⟩ := dipoleSecondSolution_endpoints h
  have hw₁m1 : w₁ (-1) = (1, 0) := by ext <;> simp [w₁, div_self hum1, hdu_m1]
  have hw₂m1 : w₂ (-1) = (0, 1) := by ext <;> simp [w₂, hdv_m1, mul_inv_cancel₀ hum1]
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw₁c1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw₂c1.continuousOn
  let M : ℝ := max (max M₁ M₂) 0
  let E₀ : ℝ := Real.exp (∫ s in (-1 : ℝ)..1, (1 + |V s| + k ^ 2))
  refine ⟨2 * M * E₀, by positivity, fun {eps} heps0 heps1 => ?_⟩
  have hf := exactField_isCaratheodoryLipschitz V eps k hV
  have hExp_le : Real.exp (∫ s in (-1 : ℝ)..1, (1 + |V s| + eps ^ 2 * k ^ 2)) ≤ E₀ :=
    Real.exp_le_exp.mpr (intervalIntegral.integral_mono_on (by norm_num)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf.integrableOn_bound)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        ((continuousOn_const.integrableOn_Icc.add hV.norm).add
          continuousOn_const.integrableOn_Icc)) fun s _ => by
      have he2 : eps ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg k])
  have hbound : ∀ (p₀ : ℝ × ℝ) (w : ℝ → ℝ × ℝ), Continuous (fun t => (w t).1) →
      ContinuousOn w (Set.Icc (-1) 1) →
      IntegrableOn (fun s => exactField V 0 0 s (w s)) (Set.Icc (-1) 1) volume → w (-1) = p₀ →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, w t = w (-1) + ∫ s in (-1 : ℝ)..t, exactField V 0 0 s (w s)) →
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, |(w s).1| ≤ M) →
      ‖hf.forwardSol p₀ 1 - w 1‖ ≤ (2 * M * E₀) * k ^ 2 * eps ^ 2 := by
    intro p₀ w hw1c hwc hwint hwm1 hwsol hMle
    have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral hf (hf.continuousOn_forwardSol p₀)
      hwc hwint (fun t ht => by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral p₀ t ht)
      hwsol 1 ⟨by norm_num, le_rfl⟩
    rw [hf.forwardSol_initial, hwm1, sub_self, norm_zero, zero_add] at hb
    have hdiff : ∀ s, ‖exactField V eps k s (w s) - exactField V 0 0 s (w s)‖ =
        eps ^ 2 * k ^ 2 * |(w s).1| := fun s => by
      rw [show exactField V eps k s (w s) - exactField V 0 0 s (w s) =
          (0, -(eps ^ 2 * k ^ 2) * (w s).1) by ext <;> simp [exactField]; ring,
        Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg eps) (sq_nonneg k))]
    have hint_le : (∫ s in (-1 : ℝ)..1,
        ‖exactField V eps k s (w s) - exactField V 0 0 s (w s)‖) ≤ 2 * M * k ^ 2 * eps ^ 2 := by
      simp_rw [hdiff]
      exact (intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        ((continuous_const.mul hw1c.abs).intervalIntegrable (-1) 1)
        (intervalIntegrable_const (μ := volume)) fun s hs => mul_le_mul_of_nonneg_left
          (hMle s hs) (mul_nonneg (sq_nonneg eps) (sq_nonneg k))).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    exact hb.trans ((mul_le_mul hint_le hExp_le (Real.exp_pos _).le (by positivity)).trans
      (le_of_eq (by ring)))
  have ht1 := hbound (1, 0) w₁ hw₁c1 (hw₁c1.prodMk hw₁c2).continuousOn hw₁_int hw₁m1 hw₁_sol
    (fun s hs => (hM₁ s hs).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)))
  have ht2 := hbound (0, 1) w₂ hw₂c1 (hw₂c1.prodMk hw₂c2).continuousOn hw₂_int hw₂m1 hw₂_sol
    (fun s hs => (hM₂ s hs).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0)))
  obtain ⟨hfst1, hsnd1⟩ := exactSol_at_one hV eps k (1, 0)
  obtain ⟨hfst2, hsnd2⟩ := exactSol_at_one hV eps k (0, 1)
  have hw2_1 : (w₂ 1).1 = dipoleEta u / resonanceContrast u := by
    simp only [w₂, dipoleSecondSolution_apply, dipoleEta_apply, resonanceContrast_apply]
    field_simp [hum1, hu1]
  have hw2_2 : (w₂ 1).2 = (resonanceContrast u)⁻¹ := by
    simp only [w₂, hdv_1, resonanceContrast_apply]; field_simp [hum1, hu1]
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff] at ht1 ht2
  exact ⟨by simpa [exactFund1, hfst1, w₁, resonanceContrast_apply] using ht1.1,
    by simpa [exactFund1Deriv, hsnd1, w₁, hdu_1] using ht1.2,
    by simpa [exactFund2, hfst2, hw2_1] using ht2.1,
    by simpa [exactFund2Deriv, hsnd2, hw2_2] using ht2.2⟩

/-! ### Exact single-dipole transfer matrix & $C^1$ matching equivalence -/

/-- Exact single-dipole transfer matrix $M_\varepsilon^{\mathrm{ex}}(V; x_0, k)$ defined from
the exact fundamental solution values $(a, b, c, d)$ at $t = 1$. -/
@[expose] noncomputable def exactSingleDipoleTransferMatrix
    (V : ℝ → ℝ) (eps x₀ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a := exactFund1 V eps k 1; let b := exactFund2 V eps k 1
  let c := exactFund1Deriv V eps k 1; let d := exactFund2Deriv V eps k 1
  Matrix.of fun i j => match i, j with
    | 0, 0 => (1 / 2 : ℂ) * ((a + d : ℂ) + Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ))
        * Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))
    | 0, 1 => (1 / 2 : ℂ) * ((a - d : ℂ) - Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ))
        * Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
    | 1, 0 => (1 / 2 : ℂ) * ((a - d : ℂ) + Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ))
        * Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
    | 1, 1 => (1 / 2 : ℂ) * ((a + d : ℂ) - Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ))
        * Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))

theorem exactSingleDipoleTransferMatrix_def (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k = Matrix.of fun i j =>
      let a := exactFund1 V eps k 1; let b := exactFund2 V eps k 1
      let c := exactFund1Deriv V eps k 1; let d := exactFund2Deriv V eps k 1
      match i, j with
      | 0, 0 => (1 / 2 : ℂ) *
          ((a + d : ℂ) + Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))
      | 0, 1 => (1 / 2 : ℂ) *
          ((a - d : ℂ) - Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
      | 1, 0 => (1 / 2 : ℂ) *
          ((a - d : ℂ) + Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
      | 1, 1 => (1 / 2 : ℂ) *
          ((a + d : ℂ) - Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) := rfl

@[simp] theorem exactSingleDipoleTransferMatrix_apply_00 (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k 0 0 =
      (1 / 2 : ℂ) * (((exactFund1 V eps k 1 : ℂ) + (exactFund2Deriv V eps k 1 : ℂ)) +
          Complex.I * ((k * eps * exactFund2 V eps k 1 -
            exactFund1Deriv V eps k 1 / (k * eps) : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) := rfl

@[simp] theorem exactSingleDipoleTransferMatrix_apply_01 (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k 0 1 =
      (1 / 2 : ℂ) * (((exactFund1 V eps k 1 : ℂ) - (exactFund2Deriv V eps k 1 : ℂ)) -
          Complex.I * ((k * eps * exactFund2 V eps k 1 +
            exactFund1Deriv V eps k 1 / (k * eps) : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) := rfl

@[simp] theorem exactSingleDipoleTransferMatrix_apply_10 (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k 1 0 =
      (1 / 2 : ℂ) * (((exactFund1 V eps k 1 : ℂ) - (exactFund2Deriv V eps k 1 : ℂ)) +
          Complex.I * ((k * eps * exactFund2 V eps k 1 +
            exactFund1Deriv V eps k 1 / (k * eps) : ℝ) : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) := rfl

@[simp] theorem exactSingleDipoleTransferMatrix_apply_11 (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k 1 1 =
      (1 / 2 : ℂ) * (((exactFund1 V eps k 1 : ℂ) + (exactFund2Deriv V eps k 1 : ℂ)) -
          Complex.I * ((k * eps * exactFund2 V eps k 1 -
            exactFund1Deriv V eps k 1 / (k * eps) : ℝ) : ℂ)) *
        Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) := rfl

private lemma exactSingleDipoleTransferMatrix_conj_syms (V : ℝ → ℝ) (eps x₀ k : ℝ) :
    exactSingleDipoleTransferMatrix V eps x₀ k 1 1 =
      star (exactSingleDipoleTransferMatrix V eps x₀ k 0 0) ∧
    exactSingleDipoleTransferMatrix V eps x₀ k 0 1 =
      star (exactSingleDipoleTransferMatrix V eps x₀ k 1 0) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [exactSingleDipoleTransferMatrix_apply_00, exactSingleDipoleTransferMatrix_apply_01,
      exactSingleDipoleTransferMatrix_apply_10, exactSingleDipoleTransferMatrix_apply_11,
      Complex.star_def, map_mul, map_div₀, map_add, map_sub, map_neg, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
    ring_nf

theorem exactSingleDipoleTransferMatrix_inSU11 {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) {eps : ℝ} (heps : eps ≠ 0) (x₀ : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    InSU11 (exactSingleDipoleTransferMatrix V eps x₀ k) := by
  have hW := exactFund_wronskian_eq_one hV eps k
  have hke : k * eps ≠ 0 := mul_ne_zero hk heps
  obtain ⟨h11, h01⟩ := exactSingleDipoleTransferMatrix_conj_syms V eps x₀ k
  refine Iff.mpr inSU11_iff ⟨h11, h01, ?_⟩
  set a := exactFund1 V eps k 1; set b := exactFund2 V eps k 1
  set c := exactFund1Deriv V eps k 1; set d := exactFund2Deriv V eps k 1
  set S := k * eps * b - c / (k * eps); set P := k * eps * b + c / (k * eps)
  simp only [exactSingleDipoleTransferMatrix_apply_00, exactSingleDipoleTransferMatrix_apply_10,
    Complex.normSq_mul]
  have he1 : Complex.normSq (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))) = 1 := by
    rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((-2 * eps * k : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have he2 : Complex.normSq (Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))) = 1 := by
    rw [show 2 * Complex.I * (k : ℂ) * (x₀ : ℂ) = (((2 * k * x₀ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hns_half : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [Complex.normSq_apply]
  have hns1 : Complex.normSq (((a : ℂ) + (d : ℂ)) + Complex.I * (S : ℂ)) = (a + d) ^ 2 + S ^ 2 := by
    rw [show ((a : ℂ) + (d : ℂ)) + Complex.I * (S : ℂ) = ⟨a + d, S⟩ from
      Complex.ext (by simp) (by simp), Complex.normSq_apply]; ring
  have hns2 : Complex.normSq (((a : ℂ) - (d : ℂ)) + Complex.I * (P : ℂ)) = (a - d) ^ 2 + P ^ 2 := by
    rw [show ((a : ℂ) - (d : ℂ)) + Complex.I * (P : ℂ) = ⟨a - d, P⟩ from
      Complex.ext (by simp) (by simp), Complex.normSq_apply]; ring
  rw [he1, he2, hns_half, hns1, hns2, mul_one, mul_one]
  have hSP : S ^ 2 - P ^ 2 = -4 * b * c := by dsimp [S, P]; field_simp [hke]; ring
  linarith [show (a + d) ^ 2 - (a - d) ^ 2 = 4 * (a * d) by ring]

private lemma norm_exp_I_mul_real_sub_one_le' (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  let f : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * Complex.I)
  have hf : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt f (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
    simpa [f, mul_comm] using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖Complex.I * Complex.exp ((s : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun s _ => by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt) hbound convex_univ (Set.mem_univ (0 : ℝ))
    (Set.mem_univ t)

theorem exactSingleDipoleTransferMatrix_sub_singleTransferMatrix_norm_le
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → ∀ x₀ : ℝ, ∀ i j : Fin 2,
      ‖exactSingleDipoleTransferMatrix V eps x₀ k i j -
          singleTransferMatrix (resonanceContrast u) (k * x₀) i j‖ ≤ C * eps := by
  obtain ⟨Cp, hCp, hpert⟩ := exactFund_perturbation_bounds h k
  let θ := resonanceContrast u; let η := dipoleEta u
  have hθ : θ ≠ 0 := h.resonanceContrast_ne_zero
  let C : ℝ := Cp * k ^ 2 + Cp * |k| + |k| * (|η / θ| + Cp * k ^ 2) + |θ + θ⁻¹| * |k|
  refine ⟨C, by positivity, fun {eps} heps0 heps1 x₀ i j => ?_⟩
  obtain ⟨ha, hc, hb, hd⟩ := hpert heps0.le heps1
  set a := exactFund1 V eps k 1; set b := exactFund2 V eps k 1
  set c := exactFund1Deriv V eps k 1; set d := exactFund2Deriv V eps k 1
  have he2 : eps ^ 2 ≤ eps := by nlinarith
  have ha' : |a - θ| ≤ Cp * k ^ 2 * eps := ha.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
  have hd' : |d - θ⁻¹| ≤ Cp * k ^ 2 * eps :=
    hd.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
  have hc_div : |c / (k * eps)| ≤ Cp * |k| * eps := by
    rw [abs_div, abs_mul, abs_of_pos heps0, div_le_iff₀ (mul_pos (abs_pos.mpr hk) heps0)]
    calc |c| ≤ Cp * k ^ 2 * eps ^ 2 := hc
      _ = (Cp * |k| * eps) * (|k| * eps) := by rw [← sq_abs k]; ring
  have hb_mul : |k * eps * b| ≤ |k| * (|η / θ| + Cp * k ^ 2) * eps := by
    have hb_abs : |b| ≤ |η / θ| + Cp * k ^ 2 := by
      have : |b| ≤ |b - η / θ| + |η / θ| := by simpa using abs_add_le (b - η / θ) (η / θ)
      have he2_1 : eps ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left he2_1 (mul_nonneg hCp (sq_nonneg k))]
    rw [abs_mul, abs_mul, abs_of_pos heps0]
    exact (mul_le_mul_of_nonneg_left hb_abs (by positivity)).trans (le_of_eq (by ring))
  have hre_im : ∀ x y : ℝ,
      ‖(1 / 2 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤ (|x| + |y|) / 2 := fun x y => by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri := norm_add_le (x : ℂ) (Complex.I * (y : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have h1_sum : (1 / 2 : ℂ) * ((θ : ℂ) + (θ : ℂ)⁻¹) =
      ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ) := by push_cast; field_simp [hθC]
  have h1_diff : (1 / 2 : ℂ) * ((θ : ℂ) - (θ : ℂ)⁻¹) =
      ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; field_simp [hθC]
  have hexp_m : ‖Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ = 1 := by
    rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((-2 * eps * k : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hexp_xp : ‖Complex.exp (2 * Complex.I * ((k : ℂ) * (x₀ : ℂ)))‖ = 1 := by
    rw [show 2 * Complex.I * ((k : ℂ) * (x₀ : ℂ)) = (((2 * k * x₀ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hexp_mb : ‖Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1‖ ≤ 2 * |k| * eps := by
    rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((-2 * eps * k : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    refine (norm_exp_I_mul_real_sub_one_le' (-2 * eps * k)).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos heps0]
    linarith
  have hC_eq : C * eps = Cp * k ^ 2 * eps + Cp * |k| * eps +
      |k| * (|η / θ| + Cp * k ^ 2) * eps + |θ + θ⁻¹| * |k| * eps := by dsimp [C]; ring
  have hnn1 : 0 ≤ Cp * |k| * eps := by positivity
  have hnn2 : 0 ≤ |k| * (|η / θ| + Cp * k ^ 2) * eps := by positivity
  have hnn3 : 0 ≤ |θ + θ⁻¹| * |k| * eps := by positivity
  have h00 : ‖exactSingleDipoleTransferMatrix V eps x₀ k 0 0 -
      singleTransferMatrix θ (k * x₀) 0 0‖ ≤ C * eps := by
    simp only [exactSingleDipoleTransferMatrix_apply_00, singleTransferMatrix_apply_00]
    rw [← h1_sum, show (1 / 2 : ℂ) * (((a : ℂ) + (d : ℂ)) +
          Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) -
        (1 / 2 : ℂ) * ((θ : ℂ) + (θ : ℂ)⁻¹) =
        (1 / 2 : ℂ) * (((a - θ + (d - θ⁻¹) : ℝ) : ℂ) +
          Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) +
        (1 / 2 : ℂ) * (((θ + θ⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(1 / 2 : ℂ) * (((a - θ + (d - θ⁻¹) : ℝ) : ℂ) +
          Complex.I * ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ ≤
        (|a - θ + (d - θ⁻¹)| + |k * eps * b - c / (k * eps)|) / 2 := by
      rw [norm_mul, hexp_m, mul_one]; exact hre_im _ _
    have ht2 : ‖(1 / 2 : ℂ) * ((θ + θ⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1)‖ ≤ |θ + θ⁻¹| * |k| * eps := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hexp_mb (by positivity)).trans (le_of_eq (by ring))
    have htri1 := abs_add_le (a - θ) (d - θ⁻¹)
    have htri2 := abs_sub (k * eps * b) (c / (k * eps))
    rw [hC_eq]; linarith
  have h10 : ‖exactSingleDipoleTransferMatrix V eps x₀ k 1 0 -
      singleTransferMatrix θ (k * x₀) 1 0‖ ≤ C * eps := by
    simp only [exactSingleDipoleTransferMatrix_apply_10, singleTransferMatrix_apply_10,
      Complex.ofReal_mul]
    rw [mul_assoc (2 * Complex.I) (k : ℂ) (x₀ : ℂ), ← h1_diff,
      show (1 / 2 : ℂ) * (((a : ℂ) - (d : ℂ)) +
          Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (2 * Complex.I * ((k : ℂ) * (x₀ : ℂ))) -
        (1 / 2 : ℂ) * ((θ : ℂ) - (θ : ℂ)⁻¹) *
          Complex.exp (2 * Complex.I * ((k : ℂ) * (x₀ : ℂ))) =
        (1 / 2 : ℂ) * (((a - θ - (d - θ⁻¹) : ℝ) : ℂ) +
          Complex.I * ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) *
          Complex.exp (2 * Complex.I * ((k : ℂ) * (x₀ : ℂ))) by push_cast; ring,
      norm_mul, hexp_xp, mul_one]
    have h1 := hre_im (a - θ - (d - θ⁻¹)) (k * eps * b + c / (k * eps))
    have htri1 := abs_sub (a - θ) (d - θ⁻¹)
    have htri2 := abs_add_le (k * eps * b) (c / (k * eps))
    rw [hC_eq]; linarith
  obtain ⟨hex11, hex01⟩ := exactSingleDipoleTransferMatrix_conj_syms V eps x₀ k
  obtain ⟨hst11, hst01, _⟩ := inSU11_iff.mp (singleTransferMatrix_inSU11 hθ (k * x₀))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact h00
  · rw [hex01, hst01, ← star_sub, Complex.star_def, Complex.norm_conj]; exact h10
  · exact h10
  · rw [hex11, hst11, ← star_sub, Complex.star_def, Complex.norm_conj]; exact h00

private lemma matching_core (a b c d : ℝ) {eps k : ℝ} (heps : eps ≠ 0) (hk : k ≠ 0)
    (α₁ α₂ c₁ c₂ β₁ β₂ EmP EmM EpP EpM e00 e01 e10 e11 : ℂ)
    (hEpP : EpP ≠ 0) (hEpM : EpM ≠ 0) (h1 : e00 * EpP = EmP) (h2 : e01 * EpP = EmM)
    (h3 : e10 * EpM = EmP) (h4 : e11 * EpM = EmM) :
    (α₁ * EmP + α₂ * EmM = c₁ ∧
     Complex.I * k * (α₁ * EmP - α₂ * EmM) = ((eps⁻¹ : ℝ) : ℂ) * c₂ ∧
     c₁ * (a : ℂ) + c₂ * (b : ℂ) = β₁ * EpP + β₂ * EpM ∧
     ((eps⁻¹ : ℝ) : ℂ) * (c : ℂ) * c₁ + ((eps⁻¹ : ℝ) : ℂ) * (d : ℂ) * c₂ =
       Complex.I * k * (β₁ * EpP - β₂ * EpM)) ↔
    ((β₁ = (1 / 2 : ℂ) * (((a : ℂ) + (d : ℂ)) + Complex.I *
          ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) * e00 * α₁ +
        (1 / 2 : ℂ) * (((a : ℂ) - (d : ℂ)) - Complex.I *
          ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) * e01 * α₂ ∧
      β₂ = (1 / 2 : ℂ) * (((a : ℂ) - (d : ℂ)) + Complex.I *
          ((k * eps * b + c / (k * eps) : ℝ) : ℂ)) * e10 * α₁ +
        (1 / 2 : ℂ) * (((a : ℂ) + (d : ℂ)) - Complex.I *
          ((k * eps * b - c / (k * eps) : ℝ) : ℂ)) * e11 * α₂) ∧
     c₁ = α₁ * EmP + α₂ * EmM ∧
     c₂ = Complex.I * (eps : ℂ) * (k : ℂ) * (α₁ * EmP - α₂ * EmM)) := by
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hik : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hkC
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_mul]
  constructor
  · rintro ⟨hm1, hm2, hp1, hp2⟩
    have hc1 : c₁ = α₁ * EmP + α₂ * EmM := hm1.symm
    have hc2 : c₂ = Complex.I * (eps : ℂ) * (k : ℂ) * (α₁ * EmP - α₂ * EmM) := by
      apply mul_left_cancel₀ (inv_ne_zero hepsC)
      calc (eps : ℂ)⁻¹ * c₂ = Complex.I * (k : ℂ) * (α₁ * EmP - α₂ * EmM) := hm2.symm
        _ = (eps : ℂ)⁻¹ * (Complex.I * (eps : ℂ) * (k : ℂ) * (α₁ * EmP - α₂ * EmM)) := by
            field_simp [hepsC]
    rw [hc1, hc2] at hp1 hp2
    have hp1' : β₁ * EpP + β₂ * EpM = (a : ℂ) * (α₁ * EmP + α₂ * EmM) +
        Complex.I * (k : ℂ) * (eps : ℂ) * (b : ℂ) * (α₁ * EmP - α₂ * EmM) := by rw [← hp1]; ring
    have hp2' : β₁ * EpP - β₂ * EpM = -Complex.I * ((c : ℂ) / ((k : ℂ) * (eps : ℂ))) *
        (α₁ * EmP + α₂ * EmM) + (d : ℂ) * (α₁ * EmP - α₂ * EmM) := by
      apply mul_left_cancel₀ hik; rw [← hp2]
      field_simp [hepsC, hkC]; ring_nf; simp only [Complex.I_sq]; ring
    refine ⟨⟨?_, ?_⟩, hc1, hc2⟩
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hEpP)
      have hsum : 2 * (β₁ * EpP) =
          (((a : ℂ) + (d : ℂ)) + Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) -
            (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * (α₁ * EmP) +
          (((a : ℂ) - (d : ℂ)) - Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) +
            (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * (α₂ * EmM) := by linear_combination hp1' + hp2'
      rw [show β₁ * (2 * EpP) = 2 * (β₁ * EpP) by ring, hsum, ← h1, ← h2]; field_simp [hkC, hepsC]
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hEpM)
      have hdiff : 2 * (β₂ * EpM) =
          (((a : ℂ) - (d : ℂ)) + Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) +
            (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * (α₁ * EmP) +
          (((a : ℂ) + (d : ℂ)) - Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) -
            (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * (α₂ * EmM) := by linear_combination hp1' - hp2'
      rw [show β₂ * (2 * EpM) = 2 * (β₂ * EpM) by ring, hdiff, ← h3, ← h4]; field_simp [hkC, hepsC]
  · rintro ⟨⟨hβ1, hβ2⟩, hc1, hc2⟩
    have hβ1P : β₁ * EpP = (1 / 2 : ℂ) * (((a : ℂ) + (d : ℂ)) + Complex.I * ((k : ℂ) *
          (eps : ℂ) * (b : ℂ) - (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * α₁ * EmP +
        (1 / 2 : ℂ) * (((a : ℂ) - (d : ℂ)) - Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) +
          (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * α₂ * EmM := by rw [hβ1, ← h1, ← h2]; ring
    have hβ2M : β₂ * EpM = (1 / 2 : ℂ) * (((a : ℂ) - (d : ℂ)) + Complex.I * ((k : ℂ) *
          (eps : ℂ) * (b : ℂ) + (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * α₁ * EmP +
        (1 / 2 : ℂ) * (((a : ℂ) + (d : ℂ)) - Complex.I * ((k : ℂ) * (eps : ℂ) * (b : ℂ) -
          (c : ℂ) / ((k : ℂ) * (eps : ℂ)))) * α₂ * EmM := by rw [hβ2, ← h3, ← h4]; ring
    refine ⟨hc1.symm, ?_, ?_, ?_⟩
    · rw [hc2]; field_simp [hepsC]
    · rw [hc1, hc2, hβ1P, hβ2M]; field_simp [hkC, hepsC]; ring
    · rw [hc1, hc2, hβ1P, hβ2M]; field_simp [hkC, hepsC]; ring_nf; simp only [Complex.I_sq]; ring

theorem exactSingleDipole_matching_iff {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) {eps x₀ k : ℝ} (heps : 0 < eps)
    (hk : k ≠ 0) (α₁ α₂ c₁ c₂ β₁ β₂ : ℂ) :
    let a := exactFund1 V eps k 1; let b := exactFund2 V eps k 1
    let c := exactFund1Deriv V eps k 1; let d := exactFund2Deriv V eps k 1
    (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) +
        α₂ * Complex.exp (-Complex.I * k * (x₀ - eps)) = c₁ ∧
     Complex.I * k * (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) -
        α₂ * Complex.exp (-Complex.I * k * (x₀ - eps))) = ((eps⁻¹ : ℝ) : ℂ) * c₂ ∧
     c₁ * (a : ℂ) + c₂ * (b : ℂ) =
        β₁ * Complex.exp (Complex.I * k * (x₀ + eps)) +
        β₂ * Complex.exp (-Complex.I * k * (x₀ + eps)) ∧
     ((eps⁻¹ : ℝ) : ℂ) * (c : ℂ) * c₁ + ((eps⁻¹ : ℝ) : ℂ) * (d : ℂ) * c₂ =
        Complex.I * k * (β₁ * Complex.exp (Complex.I * k * (x₀ + eps)) -
          β₂ * Complex.exp (-Complex.I * k * (x₀ + eps)))) ↔
    ((β₁ = exactSingleDipoleTransferMatrix V eps x₀ k 0 0 * α₁ +
        exactSingleDipoleTransferMatrix V eps x₀ k 0 1 * α₂ ∧
      β₂ = exactSingleDipoleTransferMatrix V eps x₀ k 1 0 * α₁ +
        exactSingleDipoleTransferMatrix V eps x₀ k 1 1 * α₂) ∧
     c₁ = α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) +
        α₂ * Complex.exp (-Complex.I * k * (x₀ - eps)) ∧
     c₂ = Complex.I * (eps : ℂ) * (k : ℂ) *
        (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) -
          α₂ * Complex.exp (-Complex.I * k * (x₀ - eps)))) := by
  intro a b c d
  obtain ⟨ha_sol, hc_sol⟩ := exactSol_at_one hV eps k (1, 0)
  obtain ⟨hb_sol, hd_sol⟩ := exactSol_at_one hV eps k (0, 1)
  simp only [exactSingleDipoleTransferMatrix_apply_00, exactSingleDipoleTransferMatrix_apply_01,
    exactSingleDipoleTransferMatrix_apply_10, exactSingleDipoleTransferMatrix_apply_11]
  dsimp only [a, b, c, d]
  rw [exactFund1, exactFund2, exactFund1Deriv, exactFund2Deriv, ha_sol, hb_sol, hc_sol, hd_sol]
  refine matching_core _ _ _ _ heps.ne' hk α₁ α₂ c₁ c₂ β₁ β₂ _ _ _ _ _ _ _ _
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) ?_ ?_ ?_ ?_ <;>
    · rw [← Complex.exp_add]; congr 1; ring

theorem exactSingleDipoleTransferMatrix_zero_potential {eps : ℝ} (heps : eps ≠ 0) (x₀ : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    exactSingleDipoleTransferMatrix (fun _ => 0) eps x₀ k = 1 := by
  have hV : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc (-1) 1) volume := integrableOn_zero
  have hf := exactField_isCaratheodoryLipschitz (fun _ => 0) eps k hV
  have hke : eps * k ≠ 0 := mul_ne_zero heps hk
  let w₁ : ℝ → ℝ × ℝ := fun t =>
    (Real.cos (eps * k * (t + 1)), -eps * k * Real.sin (eps * k * (t + 1)))
  let w₂ : ℝ → ℝ × ℝ := fun t =>
    (Real.sin (eps * k * (t + 1)) / (eps * k), Real.cos (eps * k * (t + 1)))
  have harg : ∀ s : ℝ, HasDerivAt (fun r : ℝ => eps * k * (r + 1)) (eps * k) s := fun s => by
    simpa using ((hasDerivAt_id s).add_const 1).const_mul (eps * k)
  have hsol : ∀ (w : ℝ → ℝ × ℝ), ContinuousOn w (Set.Icc (-1) 1) →
      (∀ s, HasDerivAt (fun r => (w r).1) (w s).2 s) →
      (∀ s, HasDerivAt (fun r => (w r).2) (-(eps ^ 2 * k ^ 2) * (w s).1) s) →
      w 1 = hf.forwardSol (w (-1)) 1 := by
    intro w hwc hd1 hd2
    refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := w (-1)) hwc (fun t _ => ?_)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1) 1)
    have hc1 := continuous_iff_continuousAt.mpr fun s => (hd1 s).continuousAt
    have hc2 := continuous_iff_continuousAt.mpr fun s => (hd2 s).continuousAt
    have hi : IntervalIntegrable (fun s => exactField (fun _ => 0) eps k s (w s)) volume (-1) t :=
      (hc2.prodMk (continuous_const.mul hc1)).intervalIntegrable (-1) t
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd1 s)
      (hc2.intervalIntegrable (-1) t)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd2 s)
      ((continuous_const.mul hc1).intervalIntegrable (-1) t)
    rw [intervalIntegral_prod_eq hi]; ext <;> simp [exactField] at h1 h2 ⊢ <;> linarith
  have hw1 := hsol w₁ (by dsimp [w₁]; fun_prop) (fun s => (harg s).cos.congr_deriv (by ring))
    (fun s => ((harg s).sin.const_mul (-eps * k)).congr_deriv (by ring))
  have hw2 := hsol w₂ (by dsimp [w₂]; fun_prop)
    (fun s => ((harg s).sin.div_const (eps * k)).congr_deriv (by dsimp [w₂]; field_simp [hke]))
    (fun s => (harg s).cos.congr_deriv (by dsimp [w₂]; field_simp [hke]))
  obtain ⟨hfst1, hsnd1⟩ := exactSol_at_one hV eps k (1, 0)
  obtain ⟨hfst2, hsnd2⟩ := exactSol_at_one hV eps k (0, 1)
  have hw1_m1 : w₁ (-1) = (1, 0) := by simp [w₁]
  have hw2_m1 : w₂ (-1) = (0, 1) := by simp [w₂]
  have ha : exactFund1 (fun _ => 0) eps k 1 = Real.cos (2 * eps * k) := by
    rw [exactFund1, hfst1, ← hw1_m1, ← hw1]; dsimp [w₁]; ring_nf
  have hc : exactFund1Deriv (fun _ => 0) eps k 1 = -eps * k * Real.sin (2 * eps * k) := by
    rw [exactFund1Deriv, hsnd1, ← hw1_m1, ← hw1]; dsimp [w₁]; ring_nf
  have hb : exactFund2 (fun _ => 0) eps k 1 = Real.sin (2 * eps * k) / (eps * k) := by
    rw [exactFund2, hfst2, ← hw2_m1, ← hw2]; dsimp [w₂]; ring_nf
  have hd : exactFund2Deriv (fun _ => 0) eps k 1 = Real.cos (2 * eps * k) := by
    rw [exactFund2Deriv, hsnd2, ← hw2_m1, ← hw2]; dsimp [w₂]; ring_nf
  have hexp_p : (Real.cos (2 * eps * k) : ℂ) + Complex.I * (Real.sin (2 * eps * k) : ℂ) =
      Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) := by
    rw [show 2 * Complex.I * (eps : ℂ) * (k : ℂ) = ((2 * eps * k : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hexp_m : (Real.cos (2 * eps * k) : ℂ) - Complex.I * (Real.sin (2 * eps * k) : ℂ) =
      Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) := by
    rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = ((-(2 * eps * k) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring
  have hsub : k * eps * (Real.sin (2 * eps * k) / (eps * k)) +
      (-eps * k * Real.sin (2 * eps * k)) / (k * eps) = 0 := by field_simp [heps, hk]; ring
  have hadd : k * eps * (Real.sin (2 * eps * k) / (eps * k)) -
      (-eps * k * Real.sin (2 * eps * k)) / (k * eps) = 2 * Real.sin (2 * eps * k) := by
    field_simp [heps, hk]; ring
  have hcexp_one : ∀ z : ℂ, (1 / 2 : ℂ) * (2 * Complex.exp z) * Complex.exp (-z) = 1 := fun z => by
    rw [show (1 / 2 : ℂ) * (2 * Complex.exp z) * Complex.exp (-z) =
      Complex.exp z * Complex.exp (-z) by ring, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, exactSingleDipoleTransferMatrix_apply_00,
      exactSingleDipoleTransferMatrix_apply_01, exactSingleDipoleTransferMatrix_apply_10,
      exactSingleDipoleTransferMatrix_apply_11, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, ha, hb, hc, hd]
  · rw [hadd, show ((Real.cos (2 * eps * k) : ℂ) + (Real.cos (2 * eps * k) : ℂ)) +
      Complex.I * ((2 * Real.sin (2 * eps * k) : ℝ) : ℂ) =
      2 * ((Real.cos (2 * eps * k) : ℂ) + Complex.I * (Real.sin (2 * eps * k) : ℂ)) by
        push_cast; ring, hexp_p, show -2 * Complex.I * (eps : ℂ) * (k : ℂ) =
      -(2 * Complex.I * (eps : ℂ) * (k : ℂ)) by ring]
    exact hcexp_one _
  · rw [hsub]; simp
  · rw [hsub]; simp
  · rw [hadd, show ((Real.cos (2 * eps * k) : ℂ) + (Real.cos (2 * eps * k) : ℂ)) -
      Complex.I * ((2 * Real.sin (2 * eps * k) : ℝ) : ℂ) =
      2 * ((Real.cos (2 * eps * k) : ℂ) - Complex.I * (Real.sin (2 * eps * k) : ℂ)) by
        push_cast; ring, hexp_m]
    simpa [neg_neg] using hcexp_one (-2 * Complex.I * (eps : ℂ) * (k : ℂ))

end Papers.arxiv_2503_23837
