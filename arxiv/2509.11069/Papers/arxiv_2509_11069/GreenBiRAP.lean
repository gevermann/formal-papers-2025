module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_11069.ExponentialDichotomy
public import Papers.arxiv_2509_11069.RemotelyAlmostPeriodic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Integrable Bi-Remotely Almost Periodic Green Kernels and Banach Contractions

This module formalizes under standard Lean axioms integrable bi-remotely almost periodic operator
kernels, whole-line variation-of-constants characterization of remotely almost periodic solutions of
linear nonautonomous differential equations, uniform remotely almost periodic evaluation of linear
operator families on bounded sets, and the general Banach Green-integral contraction principle on
closed balls in `rapSubmodule ℝ E` for Diego Jaure and Christopher Maulén, *Existence and uniqueness
of Remotely Almost Periodic solutions of differential equations and applications*
(`arXiv:2509.11069v1`).

## Main declarations

- `Papers.arxiv_2509_11069.IsIntegrableBiRAP`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.isIntegrableBiRAP_greenKernel_of_rap`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.isRAPSol_iff_eq_greenIntegral`: integrable bi-RAP
  kernels and whole-line Green-integral characterization of remotely almost periodic solutions.
- `Papers.arxiv_2509_11069.IsODESolution`, `Papers.arxiv_2509_11069.IsRAPSolution`: global ODE
  and remotely almost periodic solution predicates on real normed spaces.
- `Papers.arxiv_2509_11069.IsRemotelyAlmostPeriodic.isUniformlyRAPOn_apply`,
  `Papers.arxiv_2509_11069.existsUnique_rapSol_green_contraction`: uniform RAP evaluation of
  operator families on bounded sets and Banach contraction on `RAP` closed balls.

## Source correspondence

- Section 1 (`arXiv:2509.11069v1`, lines 189–196) and Section 2 (lines 258–459): integrable bi-RAP
  Green kernels, linear RAP variation of constants, and the Green-integral contraction scheme used
  in Theorem 2.1.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction Topology

namespace Papers.arxiv_2509_11069

/-! ### 1. Integrable bi-RAP Green kernels and linear RAP solutions -/

section IntegrableBiRAP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator kernel `G : ℝ → ℝ → E →L[ℝ] E` is integrable bi-remotely almost periodic if
`s ↦ ‖G t s‖` is uniformly integrable in `t` and every `ε > 0` admits a relatively dense set of
`ε`-remote-translation vectors in the integrated operator-norm difference. -/
def IsIntegrableBiRAP (G : ℝ → ℝ → E →L[ℝ] E) : Prop :=
  (∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖G t s‖)) ∧
    (∃ C : ℝ, ∀ t : ℝ, ∫ s : ℝ, ‖G t s‖ ≤ C) ∧
    ∀ ε > 0, IsRelativelyDense {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| →
      ∫ s : ℝ, ‖G (t + τ) (s + τ) - G t s‖ ≤ ε'}

/-- Definitional unfolding of `IsIntegrableBiRAP`. -/
lemma isIntegrableBiRAP_def (G : ℝ → ℝ → E →L[ℝ] E) :
    IsIntegrableBiRAP G =
      ((∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖G t s‖)) ∧
        (∃ C : ℝ, ∀ t : ℝ, ∫ s : ℝ, ‖G t s‖ ≤ C) ∧
        ∀ ε > 0, IsRelativelyDense {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| →
          ∫ s : ℝ, ‖G (t + τ) (s + τ) - G t s‖ ≤ ε'}) := rfl

/-- Characterization of `IsIntegrableBiRAP`. -/
@[simp, grind =]
lemma isIntegrableBiRAP_iff {G : ℝ → ℝ → E →L[ℝ] E} :
    IsIntegrableBiRAP G ↔
      (∀ t : ℝ, Integrable (fun s : ℝ ↦ ‖G t s‖)) ∧
        (∃ C : ℝ, ∀ t : ℝ, ∫ s : ℝ, ‖G t s‖ ≤ C) ∧
        ∀ ε > 0, IsRelativelyDense {τ : ℝ | ∃ ε' < ε, ∃ R > 0, ∀ t : ℝ, R ≤ |t| →
          ∫ s : ℝ, ‖G (t + τ) (s + τ) - G t s‖ ≤ ε'} := Iff.rfl

end IntegrableBiRAP

section BiRAPProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma linearODEEvol_shift {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (τ t s : ℝ) :
    Dynamics.linearODEEvol (fun u ↦ A (u + τ)) t s = Dynamics.linearODEEvol A (t + τ) (s + τ) := by
  have hAτ : Continuous fun u : ℝ ↦ A (u + τ) := hA.comp (continuous_id.add continuous_const)
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA
  have hshift : Dynamics.IsLinearODEEvol (fun u ↦ A (u + τ))
      (fun u v ↦ Dynamics.linearODEEvol A (u + τ) (v + τ)) := by
    refine ⟨fun u ↦ hT.diag (u + τ), fun u v ↦ ?_⟩
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hT.hasDerivAt_fst (u + τ) (v + τ)).scomp u ((hasDerivAt_id u).add_const τ)
  have heq := (hshift.eq_linearODEEvol hAτ).symm
  exact congrFun (congrFun heq t) s

private lemma fundamentalOp_shift {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (τ t : ℝ) :
    fundamentalOp (fun u ↦ A (u + τ)) t = Dynamics.linearODEEvol A (t + τ) τ := by
  simpa only [fundamentalOp_def, zero_add] using linearODEEvol_shift hA τ t 0

private lemma fundamentalOpInv_shift {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (τ s : ℝ) :
    fundamentalOpInv (fun u ↦ A (u + τ)) s = Dynamics.linearODEEvol A τ (s + τ) := by
  simpa only [fundamentalOpInv_def, zero_add] using linearODEEvol_shift hA τ 0 s

private lemma shifted_sandwich_eq {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (P : E →L[ℝ] E) (τ t s : ℝ) :
    let Aτ : ℝ → E →L[ℝ] E := fun u ↦ A (u + τ)
    let Pτ : E →L[ℝ] E := (fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))
    (fundamentalOp Aτ t).comp (Pτ.comp (fundamentalOpInv Aτ s)) =
      (fundamentalOp A (t + τ)).comp (P.comp (fundamentalOpInv A (s + τ))) := by
  intro Aτ Pτ
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA
  have h1 : (fundamentalOp Aτ t).comp (fundamentalOp A τ) = fundamentalOp A (t + τ) := by
    rw [fundamentalOp_shift hA τ t, fundamentalOp_def]
    exact hT.comp hA (t + τ) τ 0
  have h2 : (fundamentalOpInv A τ).comp (fundamentalOpInv Aτ s) =
      fundamentalOpInv A (s + τ) := by
    rw [fundamentalOpInv_shift hA τ s, fundamentalOpInv_def]
    exact hT.comp hA 0 τ (s + τ)
  dsimp only [Pτ]
  calc (fundamentalOp Aτ t).comp
        (((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))).comp (fundamentalOpInv Aτ s))
      = ((fundamentalOp Aτ t).comp (fundamentalOp A τ)).comp
          (P.comp ((fundamentalOpInv A τ).comp (fundamentalOpInv Aτ s))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (fundamentalOp A (t + τ)).comp (P.comp (fundamentalOpInv A (s + τ))) := by
        rw [h1, h2]

private lemma shifted_expDichotomy {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (hd : HasExpDichotomy A α K P) (τ : ℝ) :
    let Aτ : ℝ → E →L[ℝ] E := fun u ↦ A (u + τ)
    let Pτ : E →L[ℝ] E := (fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))
    HasExpDichotomy Aτ α K Pτ ∧
      ∀ t s : ℝ, greenKernel Aτ Pτ t s = greenKernel A P (t + τ) (s + τ) := by
  intro Aτ Pτ
  have hA := hd.continuous_gen
  have hAτ : Continuous Aτ := hA.comp (continuous_id.add continuous_const)
  have hPτ_idem : IsIdempotentElem Pτ := by
    rw [IsIdempotentElem]
    change Pτ.comp Pτ = Pτ
    dsimp only [Pτ]
    have hcomp : ((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))).comp
        ((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))) =
        (fundamentalOp A τ).comp (P.comp (((fundamentalOpInv A τ).comp (fundamentalOp A τ)).comp
          (P.comp (fundamentalOpInv A τ)))) := by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [hcomp, fundamentalOpInv_comp_fundamentalOp_self hA τ, ContinuousLinearMap.id_comp,
      ← ContinuousLinearMap.comp_assoc P P, hd.proj_comp_self]
  have hid_sub : ContinuousLinearMap.id ℝ E - Pτ =
      (fundamentalOp A τ).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A τ)) := by
    ext x
    simp only [Pτ, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      map_sub, fundamentalOp_fundamentalOpInv_self hA τ]
  have h_unst_eq : ∀ t s : ℝ,
      (fundamentalOp Aτ t).comp ((ContinuousLinearMap.id ℝ E - Pτ).comp (fundamentalOpInv Aτ s)) =
        (fundamentalOp A (t + τ)).comp
          ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A (s + τ))) := fun t s ↦ by
    rw [hid_sub]
    exact shifted_sandwich_eq hA (ContinuousLinearMap.id ℝ E - P) τ t s
  have hdτ : HasExpDichotomy Aτ α K Pτ := by
    refine ⟨hd.rate_pos, hd.const_pos, hPτ_idem, hAτ, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
    · rw [shifted_sandwich_eq hA P τ t s]
      simpa only [add_sub_add_right_eq_sub] using hd.norm_stable_le (by linarith : s + τ ≤ t + τ)
    · rw [h_unst_eq t s]
      simpa only [add_sub_add_right_eq_sub] using
        hd.norm_unstable_lt_le (by linarith : t + τ < s + τ)
  refine ⟨hdτ, fun t s ↦ ?_⟩
  by_cases hst : s ≤ t
  · rw [greenKernel_of_le Aτ Pτ hst, greenKernel_of_le A P (by linarith),
      shifted_sandwich_eq hA P τ t s]
  · have hts : t < s := lt_of_not_ge hst
    rw [greenKernel_of_lt Aτ Pτ hts, greenKernel_of_lt A P (by linarith), h_unst_eq t s]

private lemma integral_exp_mul_exp_le {α : ℝ} (hα : 0 < α) (t u : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (-α * |t - u|) * Real.exp (-α * |u - s|)) ∧
      (∫ s : ℝ, Real.exp (-α * |t - u|) * Real.exp (-α * |u - s|)) =
        (2 / α) * Real.exp (-α * |t - u|) := by
  obtain ⟨hi, hv⟩ := integrable_and_integral_exp_neg_mul_abs hα u
  refine ⟨hi.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, hv, mul_comm]

private lemma greenKernel_translation_norm_integral_le {A : ℝ → E →L[ℝ] E} {α K : ℝ}
    {P : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hA : IsRemotelyAlmostPeriodic A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ remoteTranslationSet A δ, ∃ R > 0, ∀ t : ℝ, R ≤ |t| →
      ∫ s : ℝ, ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ ≤ ε / 2 := by
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  rcases hA.1.exists_nonneg_bound with ⟨MA, _, hMA⟩
  set C_tail : ℝ := 16 * K ^ 2 * MA / α ^ 2 + 1
  have hC_tail : 0 < C_tail := by positivity
  set M : ℝ := max 1 (-((Real.log (ε / (4 * C_tail))) / (α / 2)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_bound : (16 * K ^ 2 * MA / α ^ 2) * Real.exp (-(α / 2) * M) ≤ ε / 4 := by
    have hlog_le : -((Real.log (ε / (4 * C_tail))) / (α / 2)) ≤ M := le_max_right _ _
    have hα2 : 0 < α / 2 := half_pos hα
    have hneg_le : -(α / 2) * M ≤ Real.log (ε / (4 * C_tail)) := by
      have := mul_le_mul_of_nonneg_left hlog_le hα2.le
      rw [mul_neg, mul_div_cancel₀ _ hα2.ne'] at this
      linarith
    have hexp_le : Real.exp (-(α / 2) * M) ≤ ε / (4 * C_tail) :=
      (Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log (by positivity))
    calc (16 * K ^ 2 * MA / α ^ 2) * Real.exp (-(α / 2) * M)
        ≤ (16 * K ^ 2 * MA / α ^ 2) * (ε / (4 * C_tail)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ C_tail * (ε / (4 * C_tail)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_tail]; linarith) (by positivity)
      _ = ε / 4 := by field_simp [hC_tail.ne']
  set δ : ℝ := ε * α ^ 2 / (16 * K ^ 2 + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  rcases hA.1.mem_remoteTranslationSet_iff.mp hτ with ⟨δ', hδ', R₀, hR₀, hA_bound⟩
  obtain ⟨hdτ, hGτ_eq⟩ := shifted_expDichotomy hd τ
  refine ⟨R₀ + M + 1, by positivity, fun t ht ↦ ?_⟩
  have hdiff_bdd : ∃ B : ℝ, ∀ u : ℝ, ‖A (u + τ) - A u‖ ≤ B :=
    ⟨2 * MA, fun u ↦ (norm_sub_le _ _).trans (by linarith [hMA (u + τ), hMA u])⟩
  have hG_diff_eq : ∀ s : ℝ, greenKernel A P (t + τ) (s + τ) - greenKernel A P t s =
      ∫ u : ℝ, (greenKernel (fun r ↦ A (r + τ))
        ((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))) t u).comp
        ((A (u + τ) - A u).comp (greenKernel A P u s)) := fun s ↦ by
    rw [← hGτ_eq t s]
    exact greenKernel_perturbation_eq hd hdτ hdiff_bdd t s
  let maj : ℝ × ℝ → ℝ := fun p ↦
    K * Real.exp (-α * |t - p.2|) * (‖A (p.2 + τ) - A p.2‖ * (K * Real.exp (-α * |p.2 - p.1|)))
  have hmaj_cont : Continuous maj := by
    have hAc : Continuous fun u : ℝ ↦ ‖A (u + τ) - A u‖ :=
      ((hd.continuous_gen.comp (continuous_id.add continuous_const)).sub hd.continuous_gen).norm
    exact ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_snd).abs))).mul
      ((hAc.comp continuous_snd).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_snd.sub continuous_fst).abs)))))
  have hint_prod : Integrable maj (volume.prod volume) := by
    have h_upper_int : Integrable (fun p : ℝ × ℝ ↦
        K * Real.exp (-α * |t - p.2|) * (2 * MA * (K * Real.exp (-α * |p.2 - p.1|))))
        (volume.prod volume) := by
      have hc_up : Continuous fun p : ℝ × ℝ ↦
          K * Real.exp (-α * |t - p.2|) * (2 * MA * (K * Real.exp (-α * |p.2 - p.1|))) := by
        fun_prop
      have hint_u : ∀ u : ℝ, Integrable fun s : ℝ ↦
          K * Real.exp (-α * |t - u|) * (2 * MA * (K * Real.exp (-α * |u - s|))) := fun u ↦ by
        refine ((integrable_and_integral_exp_neg_mul_abs hα u).1.const_mul
          (K * Real.exp (-α * |t - u|) * (2 * MA * K))).congr ?_
        exact Eventually.of_forall fun s ↦ by ring
      have hint_fub : Integrable (fun u : ℝ ↦
          ∫ s : ℝ, ‖K * Real.exp (-α * |t - u|) * (2 * MA * (K * Real.exp (-α * |u - s|)))‖) := by
        have heq_f : (fun u : ℝ ↦
            ∫ s : ℝ, ‖K * Real.exp (-α * |t - u|) * (2 * MA * (K * Real.exp (-α * |u - s|)))‖) =
            fun u : ℝ ↦ (4 * K ^ 2 * MA / α) * Real.exp (-α * |t - u|) := by
          ext u
          have h1 : (fun s : ℝ ↦ ‖K * Real.exp (-α * |t - u|) *
              (2 * MA * (K * Real.exp (-α * |u - s|)))‖) =
              fun s : ℝ ↦ (2 * K ^ 2 * MA) *
                (Real.exp (-α * |t - u|) * Real.exp (-α * |u - s|)) := by
            ext s
            rw [Real.norm_of_nonneg (by positivity)]
            ring
          rw [h1, MeasureTheory.integral_const_mul, (integral_exp_mul_exp_le hα t u).2]
          ring
        rw [heq_f]
        exact (integrable_and_integral_exp_neg_mul_abs hα t).1.const_mul _
      exact (integrable_prod_iff' hc_up.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall hint_u, hint_fub⟩
    refine h_upper_int.mono' hmaj_cont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbd : ‖A (p.2 + τ) - A p.2‖ ≤ 2 * MA :=
      (norm_sub_le _ _).trans (by linarith [hMA (p.2 + τ), hMA p.2])
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbd (by positivity)) (by positivity)
  have hpt_u_int : ∀ s : ℝ, Integrable fun u : ℝ ↦ maj (s, u) := fun s ↦ by
    have hc_s : Continuous fun u : ℝ ↦ maj (s, u) :=
      hmaj_cont.comp (continuous_const.prodMk continuous_id)
    have hup : Integrable fun u : ℝ ↦ (K * Real.exp (-α * |t - u|)) * (2 * MA * K) :=
      ((integrable_and_integral_exp_neg_mul_abs hα t).1.const_mul K).mul_const (2 * MA * K)
    refine hup.mono' hc_s.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbd : ‖A (u + τ) - A u‖ ≤ 2 * MA :=
      (norm_sub_le _ _).trans (by linarith [hMA (u + τ), hMA u])
    have hexp : Real.exp (-α * |u - s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (abs_nonneg _))
    calc K * Real.exp (-α * |t - u|) * (‖A (u + τ) - A u‖ * (K * Real.exp (-α * |u - s|)))
        ≤ K * Real.exp (-α * |t - u|) * (2 * MA * (K * 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hbd (mul_le_mul_of_nonneg_left hexp hK.le) (by positivity) (by positivity))
            (by positivity)
      _ = K * Real.exp (-α * |t - u|) * (2 * MA * K) := by ring
  have hG_maj_s : ∀ s : ℝ, ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ ≤
      ∫ u : ℝ, maj (s, u) := fun s ↦ by
    rw [hG_diff_eq s]
    refine norm_integral_le_of_norm_le (hpt_u_int s) (Eventually.of_forall fun u ↦ ?_)
    calc ‖(greenKernel (fun r ↦ A (r + τ))
            ((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))) t u).comp
            ((A (u + τ) - A u).comp (greenKernel A P u s))‖
        ≤ ‖greenKernel (fun r ↦ A (r + τ))
            ((fundamentalOp A τ).comp (P.comp (fundamentalOpInv A τ))) t u‖ *
            (‖A (u + τ) - A u‖ * ‖greenKernel A P u s‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (K * Real.exp (-α * |t - u|)) *
            (‖A (u + τ) - A u‖ * (K * Real.exp (-α * |u - s|))) :=
          mul_le_mul (hdτ.norm_greenKernel_le t u)
            (mul_le_mul_of_nonneg_left (hd.norm_greenKernel_le u s) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hint_norm_diff : Integrable fun s : ℝ ↦
      ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ := by
    have hsm : StronglyMeasurable fun s : ℝ ↦
        ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ :=
      (((stronglyMeasurable_greenKernel_snd hd.continuous_gen P (t + τ)).comp_measurable
        (measurable_id.add_const τ)).sub
          (stronglyMeasurable_greenKernel_snd hd.continuous_gen P t)).norm
    refine hint_prod.integral_prod_left.mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hG_maj_s s
  have hswap : (∫ s : ℝ, ∫ u : ℝ, maj (s, u)) = ∫ u : ℝ, ∫ s : ℝ, maj (s, u) :=
    integral_integral_swap hint_prod
  have hinner_s : ∀ u : ℝ, (∫ s : ℝ, maj (s, u)) =
      (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) := fun u ↦ by
    have heq : (fun s : ℝ ↦ maj (s, u)) =
        fun s : ℝ ↦ (K ^ 2 * ‖A (u + τ) - A u‖) *
          (Real.exp (-α * |t - u|) * Real.exp (-α * |u - s|)) := by
      ext s; dsimp [maj]; ring
    rw [heq, MeasureTheory.integral_const_mul, (integral_exp_mul_exp_le hα t u).2]
    ring
  have hint_u_split : Integrable fun u : ℝ ↦
      (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) := by
    simpa only [funext hinner_s] using hint_prod.integral_prod_right
  have hint_mid : Integrable fun u : ℝ ↦
      (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|) :=
    (integrable_and_integral_exp_neg_mul_abs hα t).1.const_mul _
  have hint_tail : Integrable fun u : ℝ ↦
      (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) * Real.exp (-(α / 2) * |t - u|) :=
    (integrable_and_integral_exp_neg_mul_abs (half_pos hα) t).1.const_mul _
  have h_outer : (∫ u : ℝ, (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|))) ≤
      ε / 2 := by
    have hδ'_nonneg : 0 ≤ δ' := by
      have := hA_bound (R₀ + M + 1) (by rw [abs_of_nonneg (by positivity)]; linarith)
      exact (norm_nonneg _).trans this
    have hpt_le : ∀ u : ℝ,
        (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) ≤
          (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|) +
            (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
              Real.exp (-(α / 2) * |t - u|) := fun u ↦ by
      by_cases hu : |t - u| ≤ M
      · have hRu : R₀ ≤ |u| := by
          have h1 := abs_add_le u (t - u)
          rw [add_sub_cancel] at h1
          linarith
        have hAu : ‖A (u + τ) - A u‖ ≤ δ' := hA_bound u hRu
        have h1 : (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) ≤
            (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|) := by
          have hmul : ‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|) ≤
              δ' * Real.exp (-α * |t - u|) :=
            mul_le_mul_of_nonneg_right hAu (Real.exp_nonneg (-α * |t - u|))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * K ^ 2 / α)
          linarith
        have h2 : 0 ≤ (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
            Real.exp (-(α / 2) * |t - u|) := by positivity
        linarith
      · have hu_gt : M < |t - u| := lt_of_not_ge hu
        have hAu : ‖A (u + τ) - A u‖ ≤ 2 * MA :=
          (norm_sub_le _ _).trans (by linarith [hMA (u + τ), hMA u])
        have hexp_split : Real.exp (-α * |t - u|) ≤
            Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - u|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have h1 : (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) ≤
            (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
              Real.exp (-(α / 2) * |t - u|) := by
          have hmul : ‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|) ≤
              (2 * MA) * (Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - u|)) :=
            mul_le_mul hAu hexp_split (Real.exp_nonneg (-α * |t - u|)) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * K ^ 2 / α)
          linarith
        have h2 : 0 ≤ (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|) := by positivity
        linarith
    have hint1_val : (∫ u : ℝ, (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|)) ≤ ε / 4 := by
      rw [MeasureTheory.integral_const_mul, (integrable_and_integral_exp_neg_mul_abs hα t).2]
      have hmul : (2 * K ^ 2 / α * δ') * (2 / α) ≤ (2 * K ^ 2 / α * δ) * (2 / α) := by
        gcongr
      refine hmul.trans ?_
      dsimp only [δ]
      have h_eq : (2 * K ^ 2 / α * (ε * α ^ 2 / (16 * K ^ 2 + 1))) * (2 / α) =
          ε * (4 * K ^ 2) / (16 * K ^ 2 + 1) := by
        field_simp [hα.ne']
        ring
      rw [h_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hint2_val : (∫ u : ℝ, (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
        Real.exp (-(α / 2) * |t - u|)) ≤ ε / 4 := by
      rw [MeasureTheory.integral_const_mul,
        (integrable_and_integral_exp_neg_mul_abs (half_pos hα) t).2]
      have h_eq : (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) * (2 / (α / 2)) =
          (16 * K ^ 2 * MA / α ^ 2) * Real.exp (-(α / 2) * M) := by
        field_simp [hα.ne']
        ring
      rw [h_eq]
      exact htail_bound
    calc ∫ u : ℝ, (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|))
        ≤ ∫ u : ℝ, ((2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|) +
            (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
              Real.exp (-(α / 2) * |t - u|)) :=
          integral_mono hint_u_split (hint_mid.add hint_tail) hpt_le
      _ = (∫ u : ℝ, (2 * K ^ 2 / α * δ') * Real.exp (-α * |t - u|)) +
          (∫ u : ℝ, (2 * K ^ 2 / α * (2 * MA) * Real.exp (-(α / 2) * M)) *
            Real.exp (-(α / 2) * |t - u|)) :=
          integral_add hint_mid hint_tail
      _ ≤ ε / 4 + ε / 4 := add_le_add hint1_val hint2_val
      _ = ε / 2 := by ring
  calc ∫ s : ℝ, ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖
      ≤ ∫ s : ℝ, ∫ u : ℝ, maj (s, u) :=
        integral_mono hint_norm_diff hint_prod.integral_prod_left hG_maj_s
    _ = ∫ u : ℝ, (2 * K ^ 2 / α) * (‖A (u + τ) - A u‖ * Real.exp (-α * |t - u|)) := by
        rw [hswap]; exact integral_congr_ae (Eventually.of_forall hinner_s)
    _ ≤ ε / 2 := h_outer

/-- If `A` has an exponential dichotomy and is remotely almost periodic, then `greenKernel A P`
is integrable bi-remotely almost periodic. -/
theorem HasExpDichotomy.isIntegrableBiRAP_greenKernel_of_rap {A : ℝ → E →L[ℝ] E} {α K : ℝ}
    {P : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hA : IsRemotelyAlmostPeriodic A) :
    IsIntegrableBiRAP (greenKernel A P) := by
  refine ⟨hd.integrable_norm_greenKernel, ⟨2 * K / α, hd.integral_norm_greenKernel_le⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hG⟩ := greenKernel_translation_norm_integral_le hd hA hε
  refine (hA.2 δ hδ).mono fun τ hτ ↦ ?_
  obtain ⟨R, hR, hbound⟩ := hG τ hτ
  exact ⟨ε / 2, half_lt_self hε, R, hR, hbound⟩

/-- Whole-line variation-of-constants characterization of remotely almost periodic solutions for
`u'(t) = A(t) u(t) + g(t)` when `A` has an exponential dichotomy and is remotely almost periodic
and `g` is remotely almost periodic. -/
theorem HasExpDichotomy.isRAPSol_iff_eq_greenIntegral {A : ℝ → E →L[ℝ] E} {α K : ℝ}
    {P : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hA : IsRemotelyAlmostPeriodic A)
    {g : ℝ → E} (hg : IsRemotelyAlmostPeriodic g) {u : ℝ → E} :
    ((∀ t : ℝ, HasDerivAt u (A t (u t) + g t) t) ∧ IsRemotelyAlmostPeriodic u) ↔
      u = fun t ↦ ∫ s : ℝ, greenKernel A P t s (g s) := by
  set uG : ℝ → E := fun t ↦ ∫ s : ℝ, greenKernel A P t s (g s)
  have huG_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖uG t‖ ≤ C := by
    rcases hg.1.exists_nonneg_bound with ⟨Mg, hMg0, hMg⟩
    exact ⟨(2 * K / α) * Mg, fun t ↦ hd.norm_integral_greenKernel_apply_le hMg0 hMg t⟩
  have huG_deriv : ∀ t : ℝ, HasDerivAt uG (A t (uG t) + g t) t :=
    hd.hasDerivAt_greenIntegral hg.1.1.continuous hg.1.2
  have huG_rap : IsRemotelyAlmostPeriodic uG := by
    rcases hg.1.exists_nonneg_bound with ⟨Mg, hMg0, hMg⟩
    rcases hA.1.exists_nonneg_bound with ⟨MA, hMA0, hMA⟩
    have hK : 0 < K := hd.const_pos
    have hα : 0 < α := hd.rate_pos
    have huG_deriv_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖A t (uG t) + g t‖ ≤ B := by
      rcases huG_bdd with ⟨Cu, hCu⟩
      refine ⟨MA * max 0 Cu + Mg, fun t ↦ ?_⟩
      calc ‖A t (uG t) + g t‖ ≤ ‖A t (uG t)‖ + ‖g t‖ := norm_add_le _ _
        _ ≤ ‖A t‖ * ‖uG t‖ + Mg := add_le_add ((A t).le_opNorm _) (hMg t)
        _ ≤ MA * max 0 Cu + Mg := by
            gcongr
            · exact hMA t
            · exact (hCu t).trans (le_max_right 0 Cu)
    have huG_uc : UniformContinuous uG := by
      rcases huG_deriv_bdd with ⟨B, hB⟩
      have hlip : LipschitzWith ⟨max B 0, le_max_right B 0⟩ uG := by
        refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
        rw [dist_eq_norm, dist_eq_norm]
        refine convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun t _ ↦ (huG_deriv t).differentiableAt) (fun t _ ↦ ?_) trivial trivial
        rw [(huG_deriv t).deriv]
        exact (hB t).trans (le_max_left B 0)
      exact hlip.uniformContinuous
    have huG_buc : IsBoundedUniformlyContinuous uG := ⟨huG_uc, huG_bdd⟩
    refine ⟨huG_buc, fun ε hε ↦ ?_⟩
    set ε₁ : ℝ := ε / (2 * (Mg + 1))
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ₁, hδ₁, hG⟩ :=
      greenKernel_translation_norm_integral_le hd hA (by linarith : 0 < 2 * ε₁)
    set δ₂ : ℝ := ε * α / (16 * K + 1)
    have hδ₂ : 0 < δ₂ := by positivity
    set C_tail : ℝ := 8 * K * Mg / α + 1
    have hC_tail : 0 < C_tail := by positivity
    set M : ℝ := max 1 (-((Real.log (ε / (8 * C_tail))) / (α / 2)))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htail_bound : (8 * K * Mg / α) * Real.exp (-(α / 2) * M) ≤ ε / 8 := by
      have hlog_le : -((Real.log (ε / (8 * C_tail))) / (α / 2)) ≤ M := le_max_right _ _
      have hα2 : 0 < α / 2 := half_pos hα
      have hneg_le : -(α / 2) * M ≤ Real.log (ε / (8 * C_tail)) := by
        have := mul_le_mul_of_nonneg_left hlog_le hα2.le
        rw [mul_neg, mul_div_cancel₀ _ hα2.ne'] at this
        linarith
      have hexp_le : Real.exp (-(α / 2) * M) ≤ ε / (8 * C_tail) :=
        (Real.exp_le_exp.mpr hneg_le).trans_eq (Real.exp_log (by positivity))
      have hle_C : 8 * K * Mg / α ≤ C_tail := by dsimp [C_tail]; linarith
      calc (8 * K * Mg / α) * Real.exp (-(α / 2) * M)
          ≤ (8 * K * Mg / α) * (ε / (8 * C_tail)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ C_tail * (ε / (8 * C_tail)) :=
            mul_le_mul_of_nonneg_right hle_C (by positivity)
        _ = ε / 8 := by field_simp [hC_tail.ne']
    have hrel := hA.isRelativelyDense_inter_remoteTranslationSet hg
      (lt_min hδ₁ hδ₂)
    refine hrel.mono fun τ ⟨hτA, hτg⟩ ↦ ?_
    have hτA' : τ ∈ remoteTranslationSet A δ₁ :=
      remoteTranslationSet_mono (min_le_left δ₁ δ₂) hτA
    have hτg' : τ ∈ remoteTranslationSet g δ₂ :=
      remoteTranslationSet_mono (min_le_right δ₁ δ₂) hτg
    obtain ⟨RG, hRG, hG_bound⟩ := hG τ hτA'
    rcases hg.1.mem_remoteTranslationSet_iff.mp hτg' with ⟨δ₂', hδ₂', Rg, hRg, hg_bound⟩
    refine huG_buc.mem_remoteTranslationSet_iff.mpr
      ⟨3 * ε / 4, by linarith, max RG (Rg + M + 1), by positivity, fun t ht ↦ ?_⟩
    have hRG_le : RG ≤ |t| := (le_max_left _ _).trans ht
    have hRg_le : Rg + M + 1 ≤ |t| := (le_max_right _ _).trans ht
    have hmp := measurePreserving_add_right volume τ
    have hshift_eq : uG (t + τ) = ∫ s : ℝ, greenKernel A P (t + τ) (s + τ) (g (s + τ)) := by
      dsimp [uG]
      exact (hmp.integral_comp (MeasurableEquiv.addRight τ).measurableEmbedding
        (fun s : ℝ ↦ greenKernel A P (t + τ) s (g s))).symm
    have hint1 : Integrable fun s : ℝ ↦ greenKernel A P (t + τ) (s + τ) (g (s + τ)) :=
      hmp.integrable_comp_of_integrable
        (hd.integrable_greenKernel_apply hg.1.1.continuous hg.1.2 (t + τ))
    have hint2 : Integrable fun s : ℝ ↦ greenKernel A P t s (g s) :=
      hd.integrable_greenKernel_apply hg.1.1.continuous hg.1.2 t
    have hsplit_eq : uG (t + τ) - uG t =
        (∫ s : ℝ, (greenKernel A P (t + τ) (s + τ) - greenKernel A P t s) (g (s + τ))) +
        (∫ s : ℝ, greenKernel A P t s (g (s + τ) - g s)) := by
      have hint_a : Integrable fun s : ℝ ↦
          (greenKernel A P (t + τ) (s + τ) - greenKernel A P t s) (g (s + τ)) := by
        have h1 : Integrable fun s : ℝ ↦ greenKernel A P t s (g (s + τ)) :=
          hd.integrable_greenKernel_apply
            (hg.1.1.continuous.comp (continuous_id.add continuous_const))
            ⟨Mg, fun s ↦ hMg (s + τ)⟩ t
        exact (hint1.sub h1).congr (Eventually.of_forall fun s ↦ by simp [sub_apply])
      have hint_b : Integrable fun s : ℝ ↦ greenKernel A P t s (g (s + τ) - g s) := by
        have hg_sub_cont : Continuous fun s : ℝ ↦ g (s + τ) - g s :=
          (hg.1.1.continuous.comp (continuous_id.add continuous_const)).sub hg.1.1.continuous
        exact hd.integrable_greenKernel_apply hg_sub_cont
          ⟨2 * Mg, fun s ↦ (norm_sub_le (g (s + τ)) (g s)).trans
            (by linarith [hMg (s + τ), hMg s])⟩ t
      rw [hshift_eq, ← integral_sub hint1 hint2, ← integral_add hint_a hint_b]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp only [sub_apply, map_sub]
      abel
    have h_term1 : ‖∫ s : ℝ, (greenKernel A P (t + τ) (s + τ) - greenKernel A P t s) (g (s + τ))‖ ≤
        ε / 2 := by
      have hint_G_norm : Integrable fun s : ℝ ↦
          ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ := by
        have h1 : Integrable fun s : ℝ ↦ ‖greenKernel A P (t + τ) (s + τ)‖ :=
          hmp.integrable_comp_of_integrable (hd.integrable_norm_greenKernel (t + τ))
        have h2 : Integrable fun s : ℝ ↦ ‖greenKernel A P t s‖ :=
          hd.integrable_norm_greenKernel t
        have hsm : StronglyMeasurable fun s : ℝ ↦
            ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ :=
          (((stronglyMeasurable_greenKernel_snd hd.continuous_gen P (t + τ)).comp_measurable
            (measurable_id.add_const τ)).sub
              (stronglyMeasurable_greenKernel_snd hd.continuous_gen P t)).norm
        refine (h1.add h2).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _
      calc ‖∫ s : ℝ, (greenKernel A P (t + τ) (s + τ) - greenKernel A P t s) (g (s + τ))‖
          ≤ ∫ s : ℝ, ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖ * Mg :=
            norm_integral_le_of_norm_le (hint_G_norm.mul_const Mg) (Eventually.of_forall fun s ↦
              ((greenKernel A P (t + τ) (s + τ) - greenKernel A P t s).le_opNorm (g (s + τ))).trans
                (mul_le_mul_of_nonneg_left (hMg (s + τ)) (norm_nonneg _)))
        _ = (∫ s : ℝ, ‖greenKernel A P (t + τ) (s + τ) - greenKernel A P t s‖) * Mg :=
            integral_mul_const _ _
        _ ≤ (2 * ε₁ / 2) * Mg :=
            mul_le_mul_of_nonneg_right (hG_bound t hRG_le) hMg0
        _ = ε₁ * Mg := by ring
        _ ≤ ε / 2 := by
            dsimp [ε₁]
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
    have h_term2 : ‖∫ s : ℝ, greenKernel A P t s (g (s + τ) - g s)‖ ≤ ε / 4 := by
      have hδ₂'_nonneg : 0 ≤ δ₂' := by
        have := hg_bound (Rg + M + 1) (by rw [abs_of_nonneg (by positivity)]; linarith)
        exact (norm_nonneg _).trans this
      have hint_a : Integrable fun s : ℝ ↦ K * δ₂' * Real.exp (-α * |t - s|) :=
        (integrable_and_integral_exp_neg_mul_abs hα t).1.const_mul _
      have hint_b : Integrable fun s : ℝ ↦
          K * (2 * Mg) * Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|) :=
        (integrable_and_integral_exp_neg_mul_abs (half_pos hα) t).1.const_mul _
      have hpt_s : ∀ s : ℝ, ‖greenKernel A P t s (g (s + τ) - g s)‖ ≤
          K * δ₂' * Real.exp (-α * |t - s|) +
            K * (2 * Mg) * Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|) := fun s ↦ by
        have hbase : ‖greenKernel A P t s (g (s + τ) - g s)‖ ≤
            K * Real.exp (-α * |t - s|) * ‖g (s + τ) - g s‖ :=
          ((greenKernel A P t s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hd.norm_greenKernel_le t s) (norm_nonneg _))
        by_cases hs : |t - s| ≤ M
        · have hRs : Rg ≤ |s| := by
            have h1 := abs_add_le s (t - s)
            rw [add_sub_cancel] at h1
            linarith
          have hg_s : ‖g (s + τ) - g s‖ ≤ δ₂' := hg_bound s hRs
          have h1 : K * Real.exp (-α * |t - s|) * ‖g (s + τ) - g s‖ ≤
              K * δ₂' * Real.exp (-α * |t - s|) := by
            have hmul := mul_le_mul_of_nonneg_left hg_s
              (mul_nonneg hK.le (Real.exp_nonneg (-α * |t - s|)))
            linarith
          have h2 : 0 ≤ K * (2 * Mg) * Real.exp (-(α / 2) * M) *
              Real.exp (-(α / 2) * |t - s|) := by positivity
          linarith
        · have hs_gt : M < |t - s| := lt_of_not_ge hs
          have hg_s : ‖g (s + τ) - g s‖ ≤ 2 * Mg :=
            (norm_sub_le _ _).trans (by linarith [hMg (s + τ), hMg s])
          have hexp_split : Real.exp (-α * |t - s|) ≤
              Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have h1 : K * Real.exp (-α * |t - s|) * ‖g (s + τ) - g s‖ ≤
              K * (2 * Mg) * Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|) := by
            have hmul : K * Real.exp (-α * |t - s|) * ‖g (s + τ) - g s‖ ≤
                K * (Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|)) * (2 * Mg) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_split hK.le) hg_s (norm_nonneg _)
                (by positivity)
            linarith
          have h2 : 0 ≤ K * δ₂' * Real.exp (-α * |t - s|) := by positivity
          linarith
      have h_int1 : (∫ s : ℝ, K * δ₂' * Real.exp (-α * |t - s|)) ≤ ε / 8 := by
        rw [MeasureTheory.integral_const_mul, (integrable_and_integral_exp_neg_mul_abs hα t).2]
        have hmul : K * δ₂' * (2 / α) ≤ K * δ₂ * (2 / α) := by gcongr
        refine hmul.trans ?_
        dsimp only [δ₂]
        have h_eq : K * (ε * α / (16 * K + 1)) * (2 / α) =
            ε * (2 * K) / (16 * K + 1) := by
          field_simp [hα.ne']
        rw [h_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h_int2 : (∫ s : ℝ, K * (2 * Mg) * Real.exp (-(α / 2) * M) *
          Real.exp (-(α / 2) * |t - s|)) ≤ ε / 8 := by
        rw [MeasureTheory.integral_const_mul,
          (integrable_and_integral_exp_neg_mul_abs (half_pos hα) t).2]
        have h_eq : K * (2 * Mg) * Real.exp (-(α / 2) * M) * (2 / (α / 2)) =
            (8 * K * Mg / α) * Real.exp (-(α / 2) * M) := by
          field_simp [hα.ne']
          ring
        rw [h_eq]
        exact htail_bound
      calc ‖∫ s : ℝ, greenKernel A P t s (g (s + τ) - g s)‖
          ≤ ∫ s : ℝ, (K * δ₂' * Real.exp (-α * |t - s|) +
              K * (2 * Mg) * Real.exp (-(α / 2) * M) * Real.exp (-(α / 2) * |t - s|)) :=
            norm_integral_le_of_norm_le (hint_a.add hint_b) (Eventually.of_forall hpt_s)
        _ = (∫ s : ℝ, K * δ₂' * Real.exp (-α * |t - s|)) +
            (∫ s : ℝ, K * (2 * Mg) * Real.exp (-(α / 2) * M) *
              Real.exp (-(α / 2) * |t - s|)) :=
            integral_add hint_a hint_b
        _ ≤ ε / 8 + ε / 8 := add_le_add h_int1 h_int2
        _ = ε / 4 := by ring
    calc ‖uG (t + τ) - uG t‖
        ≤ ‖∫ s : ℝ, (greenKernel A P (t + τ) (s + τ) - greenKernel A P t s) (g (s + τ))‖ +
            ‖∫ s : ℝ, greenKernel A P t s (g (s + τ) - g s)‖ := by
          rw [hsplit_eq]; exact norm_add_le _ _
      _ ≤ ε / 2 + ε / 4 := add_le_add h_term1 h_term2
      _ = 3 * ε / 4 := by ring
  constructor
  · rintro ⟨hu_deriv, hu_rap⟩
    exact (hd.isBoundedSol_iff_eq_greenIntegral hg.1.1.continuous hg.1.2).mp ⟨hu_deriv, hu_rap.1.2⟩
  · rintro rfl
    exact ⟨huG_deriv, huG_rap⟩

end BiRAPProofs


/-! ### 2. ODE solution predicates and Banach Green contraction -/

section ODESolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsODESolution F u` holds when `u : ℝ → E` satisfies `u'(t) = F t (u t)` everywhere on `ℝ`. -/
def IsODESolution (F : ℝ → E → E) (u : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt u (F t (u t)) t

lemma isODESolution_def (F : ℝ → E → E) (u : ℝ → E) :
    IsODESolution F u = (∀ t : ℝ, HasDerivAt u (F t (u t)) t) := rfl

@[simp, grind =]
lemma isODESolution_iff {F : ℝ → E → E} {u : ℝ → E} :
    IsODESolution F u ↔ ∀ t : ℝ, HasDerivAt u (F t (u t)) t := Iff.rfl

/-- `IsRAPSolution F u` holds when `u` is a remotely almost periodic solution of
`u'(t) = F t (u t)`. -/
def IsRAPSolution (F : ℝ → E → E) (u : ℝ → E) : Prop :=
  IsODESolution F u ∧ IsRemotelyAlmostPeriodic u

lemma isRAPSolution_def (F : ℝ → E → E) (u : ℝ → E) :
    IsRAPSolution F u = (IsODESolution F u ∧ IsRemotelyAlmostPeriodic u) := rfl

@[simp, grind =]
lemma isRAPSolution_iff {F : ℝ → E → E} {u : ℝ → E} :
    IsRAPSolution F u ↔ IsODESolution F u ∧ IsRemotelyAlmostPeriodic u := Iff.rfl

end ODESolutions

section GreenContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Evaluating a remotely almost periodic operator family `L : ℝ → E →L[ℝ] E` on any bounded set
`K₀ ⊆ E` yields a family uniformly remotely almost periodic on `K₀`. -/
theorem IsRemotelyAlmostPeriodic.isUniformlyRAPOn_apply {L : ℝ → E →L[ℝ] E}
    (hL : IsRemotelyAlmostPeriodic L) {K₀ : Set E} (hK₀ : Bornology.IsBounded K₀) :
    IsUniformlyRAPOn K₀ (fun t x ↦ L t x) := by
  rcases hK₀.subset_closedBall 0 with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hxR : ∀ x ∈ K₀, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
  rcases hL.1.exists_nonneg_bound with ⟨ML, hML0, hML⟩
  refine ⟨⟨ML * R, fun t x hx ↦ ((L t).le_opNorm x).trans
    (mul_le_mul (hML t) (hxR x hx) (norm_nonneg _) hML0)⟩,
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases Metric.uniformContinuous_iff.mp hL.1.1 (ε / (2 * (R + 1))) (by positivity) with
      ⟨δ₁, hδ₁, hL_uc⟩
    set δ₂ : ℝ := ε / (2 * (ML + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun p q hpq ↦ ?_⟩
    have ht : dist p.1 q.1 < δ₁ := (le_max_left _ _).trans_lt (hpq.trans_le (min_le_left _ _))
    have hx : ‖p.2.1 - q.2.1‖ < δ₂ := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _))
    have hLt : ‖L p.1 - L q.1‖ < ε / (2 * (R + 1)) := by simpa only [dist_eq_norm] using hL_uc ht
    rw [dist_eq_norm]
    have hsplit : L p.1 p.2.1 - L q.1 q.2.1 =
        (L p.1 - L q.1) p.2.1 + L q.1 (p.2.1 - q.2.1) := by simp [sub_apply, map_sub]
    have h1 : ‖(L p.1 - L q.1) p.2.1‖ < ε / 2 := by
      calc ‖(L p.1 - L q.1) p.2.1‖ ≤ ‖L p.1 - L q.1‖ * ‖p.2.1‖ := (L p.1 - L q.1).le_opNorm _
        _ ≤ ‖L p.1 - L q.1‖ * R := mul_le_mul_of_nonneg_left (hxR p.2.1 p.2.2) (norm_nonneg _)
        _ < (ε / (2 * (R + 1))) * (R + 1) := by
            have hle : ‖L p.1 - L q.1‖ * R ≤ ‖L p.1 - L q.1‖ * (R + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            exact hle.trans_lt (mul_lt_mul_of_pos_right hLt (by positivity))
        _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < R + 1).ne']
    have h2 : ‖L q.1 (p.2.1 - q.2.1)‖ < ε / 2 := by
      calc ‖L q.1 (p.2.1 - q.2.1)‖ ≤ ‖L q.1‖ * ‖p.2.1 - q.2.1‖ := (L q.1).le_opNorm _
        _ ≤ ML * ‖p.2.1 - q.2.1‖ := mul_le_mul_of_nonneg_right (hML q.1) (norm_nonneg _)
        _ < (ML + 1) * δ₂ := by
            have hle : ML * ‖p.2.1 - q.2.1‖ ≤ (ML + 1) * ‖p.2.1 - q.2.1‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact hle.trans_lt (mul_lt_mul_of_pos_left hx (by positivity))
        _ = ε / 2 := by dsimp [δ₂]; field_simp [(by positivity : (0 : ℝ) < ML + 1).ne']
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · refine (hL.2 (ε / (R + 1)) (by positivity)).mono fun τ hτ ↦ ?_
    rcases hL.1.mem_remoteTranslationSet_iff.mp hτ with ⟨ε', hε', R_t, hR_t, hb⟩
    refine ⟨max ε' 0 * R, ?_, R_t, hR_t, fun t ht x hx ↦ ?_⟩
    · have hmax : max ε' 0 < ε / (R + 1) := max_lt hε' (by positivity)
      calc max ε' 0 * R ≤ max ε' 0 * (R + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ < (ε / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_right hmax (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity : (0 : ℝ) < R + 1).ne'
    · calc ‖L (t + τ) x - L t x‖ = ‖(L (t + τ) - L t) x‖ := by rw [sub_apply]
        _ ≤ ‖L (t + τ) - L t‖ * ‖x‖ := (L (t + τ) - L t).le_opNorm x
        _ ≤ max ε' 0 * R := mul_le_mul ((hb t ht).trans (le_max_left _ _)) (hxR x hx)
            (norm_nonneg _) (le_max_right _ _)

/-- General Banach contraction theorem for remotely almost periodic solutions in `closedBall 0 r`:
if `L` is remotely almost periodic with an `(α, K, P)`-exponential dichotomy and `F` maps `RAP`
curves in `closedBall 0 r` to `RAP` curves with `‖F t x‖ ≤ (α / (2 K)) r` and spatial Lipschitz
constant `M < α / (2 K)` on `closedBall 0 r`, then `u' = L(t) u + F(t, u)` has a unique `RAP`
solution in `closedBall 0 r`. -/
theorem existsUnique_rapSol_green_contraction
    {L : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} {F : ℝ → E → E} {r : ℝ}
    (hd : HasExpDichotomy L α K P) (hL_rap : IsRemotelyAlmostPeriodic L) (hr : 0 < r)
    (hF_rap : ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) →
      IsRemotelyAlmostPeriodic (fun t ↦ F t (u t)))
    (hF_bdd : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖F t x‖ ≤ (α / (2 * K)) * r)
    (hF_lip : ∃ M : ℝ, 0 ≤ M ∧ M < α / (2 * K) ∧
      ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖F t x - F t y‖ ≤ M * ‖x - y‖) :
    ∃! u : ℝ → E, IsRAPSolution (fun t x ↦ L t x + F t x) u ∧
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) := by
  rcases hF_lip with ⟨M, hM0, hM_lt, hflip⟩
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  let B₀ : Set (rapSubmodule ℝ E) := {φ | ∀ t : ℝ, ‖(φ : ℝ →ᵇ E) t‖ ≤ r}
  have hB₀_eq : B₀ = closedBall (0 : rapSubmodule ℝ E) r := by
    ext φ
    simp only [B₀, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact (BoundedContinuousFunction.norm_le hr.le).symm
  have hB₀_closed : IsClosed B₀ := hB₀_eq ▸ isClosed_closedBall
  have hmap_in : ∀ φ ∈ B₀,
      IsRemotelyAlmostPeriodic (fun t ↦ ∫ s : ℝ, greenKernel L P t s (F s ((φ : ℝ →ᵇ E) s))) ∧
      (∀ t : ℝ, ‖∫ s : ℝ, greenKernel L P t s (F s ((φ : ℝ →ᵇ E) s))‖ ≤ r) := fun φ hφ ↦ by
    have hcomp := hF_rap (φ : ℝ →ᵇ E) φ.2 fun t ↦ mem_closedBall_zero_iff.mpr (hφ t)
    refine ⟨((hd.isRAPSol_iff_eq_greenIntegral hL_rap hcomp).mpr rfl).2, fun t ↦ ?_⟩
    calc ‖∫ s : ℝ, greenKernel L P t s (F s ((φ : ℝ →ᵇ E) s))‖
        ≤ (2 * K / α) * ((α / (2 * K)) * r) :=
          hd.norm_integral_greenKernel_apply_le (by positivity)
            (fun s ↦ hF_bdd s _ (mem_closedBall_zero_iff.mpr (hφ s))) t
      _ = r := by field_simp [hα.ne', hK.ne']
  let T : B₀ → B₀ := fun φ ↦ ⟨(hmap_in φ.1 φ.2).1.toRapSubmodule ℝ, (hmap_in φ.1 φ.2).2⟩
  set q : ℝ := 2 * K * M / α
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one hα]
    have hmul := mul_lt_mul_of_pos_left hM_lt (by positivity : 0 < 2 * K)
    have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [hK.ne']
    linarith
  have hT_contr : ContractingWith ⟨q, hq_nonneg⟩ T := by
    refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    change dist ((hmap_in φ₁.1 φ₁.2).1.toRapSubmodule ℝ : ℝ →ᵇ E)
        ((hmap_in φ₂.1 φ₂.2).1.toRapSubmodule ℝ : ℝ →ᵇ E) ≤
        q * dist (φ₁.1 : ℝ →ᵇ E) (φ₂.1 : ℝ →ᵇ E)
    rw [dist_eq_norm, dist_eq_norm,
      BoundedContinuousFunction.norm_le (mul_nonneg hq_nonneg (norm_nonneg _))]
    intro t
    have hc₁ := hF_rap (φ₁.1 : ℝ →ᵇ E) φ₁.1.2 fun s ↦ mem_closedBall_zero_iff.mpr (φ₁.2 s)
    have hc₂ := hF_rap (φ₂.1 : ℝ →ᵇ E) φ₂.1.2 fun s ↦ mem_closedBall_zero_iff.mpr (φ₂.2 s)
    have hi₁ := hd.integrable_greenKernel_apply hc₁.1.1.continuous hc₁.1.2 t
    have hi₂ := hd.integrable_greenKernel_apply hc₂.1.1.continuous hc₂.1.2 t
    have hsub_eq : (((hmap_in φ₁.1 φ₁.2).1.toRapSubmodule ℝ : ℝ →ᵇ E) -
        ((hmap_in φ₂.1 φ₂.2).1.toRapSubmodule ℝ : ℝ →ᵇ E)) t =
        ∫ s : ℝ, greenKernel L P t s (F s ((φ₁.1 : ℝ →ᵇ E) s) - F s ((φ₂.1 : ℝ →ᵇ E) s)) := by
      simp only [FunLike.coe_sub, Pi.sub_apply,
        IsRemotelyAlmostPeriodic.coe_toRapSubmodule_apply]
      rw [← integral_sub hi₁ hi₂]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [map_sub])
    rw [hsub_eq]
    have hlip_s : ∀ s : ℝ, ‖F s ((φ₁.1 : ℝ →ᵇ E) s) - F s ((φ₂.1 : ℝ →ᵇ E) s)‖ ≤
        M * ‖(φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)‖ := fun s ↦
      (hflip s _ (mem_closedBall_zero_iff.mpr (φ₁.2 s)) _
        (mem_closedBall_zero_iff.mpr (φ₂.2 s))).trans
        (mul_le_mul_of_nonneg_left
          (BoundedContinuousFunction.norm_coe_le_norm ((φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)) s) hM0)
    calc ‖∫ s : ℝ, greenKernel L P t s (F s ((φ₁.1 : ℝ →ᵇ E) s) - F s ((φ₂.1 : ℝ →ᵇ E) s))‖
        ≤ (2 * K / α) * (M * ‖(φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)‖) :=
          hd.norm_integral_greenKernel_apply_le (mul_nonneg hM0 (norm_nonneg _)) hlip_s t
      _ = q * ‖(φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)‖ := by dsimp [q]; ring
  have : Nonempty B₀ := ⟨⟨0, fun _ ↦ by simp [hr.le]⟩⟩
  have : CompleteSpace B₀ := hB₀_closed.isComplete.completeSpace_coe
  let uB : B₀ := hT_contr.fixedPoint T
  have hu_eq : (uB.1 : ℝ →ᵇ E) = fun t ↦
      ∫ s : ℝ, greenKernel L P t s (F s ((uB.1 : ℝ →ᵇ E) s)) := by
    ext t
    simpa only [T, IsRemotelyAlmostPeriodic.coe_toRapSubmodule_apply] using
      congrArg (fun x : B₀ ↦ (x.1 : ℝ →ᵇ E) t) hT_contr.fixedPoint_isFixedPt.symm
  have hcomp_u := hF_rap (uB.1 : ℝ →ᵇ E) uB.1.2 fun t ↦ mem_closedBall_zero_iff.mpr (uB.2 t)
  have hu_sol := (hd.isRAPSol_iff_eq_greenIntegral hL_rap hcomp_u).mpr hu_eq
  refine ⟨(uB.1 : ℝ →ᵇ E), ⟨⟨hu_sol.1, hu_sol.2⟩, fun t ↦ mem_closedBall_zero_iff.mpr (uB.2 t)⟩, ?_⟩
  rintro v ⟨⟨hv_ode, hv_rap⟩, hv_ball⟩
  have hcomp_v := hF_rap v hv_rap hv_ball
  have hv_eq := (hd.isRAPSol_iff_eq_greenIntegral hL_rap hcomp_v).mp ⟨hv_ode, hv_rap⟩
  set S : ℝ := ⨆ t : ℝ, ‖v t - (uB.1 : ℝ →ᵇ E) t‖
  have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖v t - (uB.1 : ℝ →ᵇ E) t‖) :=
    ⟨2 * r, by
      rintro _ ⟨t, rfl⟩
      exact (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp (hv_ball t), uB.2 t])⟩
  have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd 0 (norm_nonneg _)
  have hS_ge : ∀ t : ℝ, ‖v t - (uB.1 : ℝ →ᵇ E) t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
  have hS_le : S ≤ q * S := ciSup_le fun t ↦ by
    have hi_v := hd.integrable_greenKernel_apply hcomp_v.1.1.continuous hcomp_v.1.2 t
    have hi_u := hd.integrable_greenKernel_apply hcomp_u.1.1.continuous hcomp_u.1.2 t
    have hdiff : v t - (uB.1 : ℝ →ᵇ E) t =
        ∫ s : ℝ, greenKernel L P t s (F s (v s) - F s ((uB.1 : ℝ →ᵇ E) s)) := by
      have h1 : v t - (uB.1 : ℝ →ᵇ E) t =
          (∫ s : ℝ, greenKernel L P t s (F s (v s))) -
            (∫ s : ℝ, greenKernel L P t s (F s ((uB.1 : ℝ →ᵇ E) s))) := by
        rw [congrFun hv_eq t, congrFun hu_eq t]
      rw [h1, ← integral_sub hi_v hi_u]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [map_sub])
    rw [hdiff]
    have hlip_s : ∀ s : ℝ, ‖F s (v s) - F s ((uB.1 : ℝ →ᵇ E) s)‖ ≤ M * S := fun s ↦
      (hflip s _ (hv_ball s) _ (mem_closedBall_zero_iff.mpr (uB.2 s))).trans
        (mul_le_mul_of_nonneg_left (hS_ge s) hM0)
    calc ‖∫ s : ℝ, greenKernel L P t s (F s (v s) - F s ((uB.1 : ℝ →ᵇ E) s))‖
        ≤ (2 * K / α) * (M * S) :=
          hd.norm_integral_greenKernel_apply_le (mul_nonneg hM0 hS_nonneg) hlip_s t
      _ = q * S := by dsimp [q]; ring
  have hS0 : S = 0 := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_right hq_lt (lt_of_le_of_ne hS_nonneg (Ne.symm hne))]
  ext t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hS_ge t).trans_eq hS0))

end GreenContraction

end Papers.arxiv_2509_11069
