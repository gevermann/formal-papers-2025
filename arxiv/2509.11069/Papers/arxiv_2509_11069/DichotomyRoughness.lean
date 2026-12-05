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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Coppel's Roughness Theorem and Planar Null-Space Counterexample

This module formalizes Coppel's roughness theorem for whole-line exponential dichotomies on
complete real normed spaces `E` together with a planar `2 × 2` counterexample showing that the
whole-line perturbed projection `Q` need not share the same kernel as `P`.

## Main declarations

- `Papers.arxiv_2509_11069.roughness_expDichotomy`: Coppel's roughness theorem showing that if
  `A` has an `(α, K, P)`-exponential dichotomy and `δ = sup_t ‖B(t)‖ < α / (4 K^2)`, there exists
  a unique projection `Q` such that `A + B` has an `(α - 2 K δ, 5 K^2 / 2, Q)`-exponential
  dichotomy, and `Q` is conjugate to `P` via a continuous linear equivalence.
- `Papers.arxiv_2509_11069.counterexample_roughness_same_ker`: planar `2 × 2` system on
  `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of the roughness lemma for which every
  dichotomy projection `Q` of `A + B` satisfies `ker Q ≠ ker P`.

## Source correspondence

Corresponds to Lemma 1.1 (`\label{perturbacion_mantiene_dicotomia}` and `\label{A+B}`) in
Section 1 of `main.tex` (`arXiv:2509.11069v1`).

## Formalization Notes

In `arXiv:2509.11069v1`, the closing clause of the roughness statement
(`\label{perturbacion_mantiene_dicotomia}`, lines 253–254) states that on the whole line `ℝ` the
perturbed dichotomy projection `Q` has the same null space as `P` (`ker Q = ker P`). On `[0, ∞)`
one can choose `Q` with `ker Q = ker P`, whereas on `ℝ` both `ran Q` and `ker Q` are uniquely
determined by boundedness on `[0, ∞)` and `(-∞, 0]`, so `Q` is unique and conjugate to `P`
(`ker Q ≃L[ℝ] ker P`) rather than satisfying `ker Q = ker P` in general. This is witnessed by
`Papers.arxiv_2509_11069.counterexample_roughness_same_ker` on `EuclideanSpace ℝ (Fin 2)` and
repaired in `Papers.arxiv_2509_11069.roughness_expDichotomy`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_11069

/-! ### 3. Coppel's roughness theorem -/

section Roughness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma kato_intertwiner [CompleteSpace E] {P Q : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (hQ : IsIdempotentElem Q) (hnorm : ‖Q - P‖ < 1) :
    ∃ J : E ≃L[ℝ] E, Q = (J : E →L[ℝ] E).comp (P.comp (J.symm : E →L[ℝ] E)) := by
  set U : E →L[ℝ] E := Q.comp P + (ContinuousLinearMap.id ℝ E - Q).comp
    (ContinuousLinearMap.id ℝ E - P)
  set V : E →L[ℝ] E := P.comp Q + (ContinuousLinearMap.id ℝ E - P).comp
    (ContinuousLinearMap.id ℝ E - Q)
  set D : E →L[ℝ] E := Q - P
  have hD2_norm : ‖D.comp D‖ < 1 := by
    calc ‖D.comp D‖ ≤ ‖D‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le D D
      _ < 1 * 1 := mul_lt_mul' hnorm.le hnorm (norm_nonneg D) zero_lt_one
      _ = 1 := one_mul 1
  have hP2 : ∀ x : E, P (P x) = P x := DFunLike.congr_fun hP.eq
  have hQ2 : ∀ x : E, Q (Q x) = Q x := DFunLike.congr_fun hQ.eq
  have hUV : U.comp V = ContinuousLinearMap.id ℝ E - D.comp D := by
    ext x
    simp only [U, V, D, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, hP2, hQ2]
    abel
  have hVU : V.comp U = ContinuousLinearMap.id ℝ E - D.comp D := by
    ext x
    simp only [U, V, D, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, hP2, hQ2]
    abel
  have hD2_comm_V : (D.comp D).comp V = V.comp (D.comp D) := by
    ext x
    simp only [V, D, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, hP2, hQ2]
    abel
  have h1D2_unit : IsUnit (1 - D.comp D : E →L[ℝ] E) :=
    isUnit_one_sub_of_norm_lt_one hD2_norm
  set W : E →L[ℝ] E := Ring.inverse (1 - D.comp D)
  have hW_left : W.comp (1 - D.comp D) = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel _ h1D2_unit
  have hW_right : (1 - D.comp D).comp W = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.mul_def]
    exact Ring.mul_inverse_cancel _ h1D2_unit
  have hW_comm_V : V.comp W = W.comp V := by
    have hV1D2 : (1 - D.comp D).comp V = V.comp (1 - D.comp D) := by
      ext x
      have hcomm := DFunLike.congr_fun hD2_comm_V x
      change (1 - D.comp D) (V x) = V ((1 - D.comp D) x)
      rw [sub_apply, sub_apply, map_sub,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply]
      have h1 : (D.comp D) (V x) = V ((D.comp D) x) := hcomm
      rw [h1]
    calc V.comp W = (W.comp (1 - D.comp D)).comp (V.comp W) := by
          rw [hW_left, ContinuousLinearMap.id_comp]
      _ = W.comp (((1 - D.comp D).comp V).comp W) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = W.comp ((V.comp (1 - D.comp D)).comp W) := by rw [hV1D2]
      _ = (W.comp V).comp ((1 - D.comp D).comp W) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = W.comp V := by rw [hW_right, ContinuousLinearMap.comp_id]
  have hU_VW : U.comp (V.comp W) = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.comp_assoc, hUV, ContinuousLinearMap.one_def] at *
    exact hW_right
  have hVW_U : (V.comp W).comp U = ContinuousLinearMap.id ℝ E := by
    rw [hW_comm_V, ContinuousLinearMap.comp_assoc, hVU, ← ContinuousLinearMap.one_def]
    exact hW_left
  let J : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse U (V.comp W)
    (fun x ↦ DFunLike.congr_fun hVW_U x) (fun x ↦ DFunLike.congr_fun hU_VW x)
  have hQP_eq : U.comp P = Q.comp U := by
    ext x
    simp only [U, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, hP2, hQ2]
    abel
  refine ⟨J, ?_⟩
  ext x
  have h1 : U (P (J.symm x)) = Q (U (J.symm x)) := DFunLike.congr_fun hQP_eq (J.symm x)
  change Q x = J (P (J.symm x))
  have hJ_app : ∀ y : E, J y = U y := fun _ ↦ rfl
  rw [hJ_app, h1, ← hJ_app (J.symm x), J.apply_symm_apply]

private noncomputable def neumannIter (A B : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E) :
    ℕ → ℝ → ℝ → E →L[ℝ] E
  | 0, t, s => greenKernel A P t s
  | m + 1, t, s => ∫ τ : ℝ, (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))

private lemma roughness_of_nontrivial [CompleteSpace E] [Nontrivial E]
    {A B : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} (hd : HasExpDichotomy A α K P)
    (hB_cont : Continuous B) (hB_bdd : BddAbove (Set.range fun t ↦ ‖B t‖))
    (hδ : (⨆ t : ℝ, ‖B t‖) < α / (4 * K ^ 2)) :
    ∃ (Q : E →L[ℝ] E),
      HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * (⨆ t : ℝ, ‖B t‖)) (5 * K ^ 2 / 2) Q ∧
      (∀ Q' : E →L[ℝ] E,
        HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * (⨆ t : ℝ, ‖B t‖))
          (5 * K ^ 2 / 2) Q' → Q' = Q) ∧
      ∃ J : E ≃L[ℝ] E, Q = (J : E →L[ℝ] E).comp (P.comp (J.symm : E →L[ℝ] E)) := by
  set δ : ℝ := ⨆ t : ℝ, ‖B t‖
  have hK1 : 1 ≤ K := hd.one_le_const
  have hα : 0 < α := hd.rate_pos
  have hδ_nonneg : 0 ≤ δ := Real.iSup_nonneg fun t ↦ norm_nonneg (B t)
  have hB_le : ∀ t : ℝ, ‖B t‖ ≤ δ := fun t ↦ le_ciSup hB_bdd t
  have h2Kδ_lt_half : 2 * K * δ < α / (2 * K) := by
    have hmul : (2 * K) * δ < (2 * K) * (α / (4 * K ^ 2)) :=
      mul_lt_mul_of_pos_left hδ (by positivity)
    refine hmul.trans_eq ?_
    have hKne : K ≠ 0 := hd.const_pos.ne'
    field_simp [hKne]
    norm_num
  have h2Kδ_lt_α : 2 * K * δ < α := by
    have : α / (2 * K) ≤ α / 2 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
    linarith
  set β : ℝ := α - 2 * K * δ
  have hβ_pos : 0 < β := sub_pos.mpr h2Kδ_lt_α
  set γ : ℝ := Real.sqrt (α ^ 2 - 2 * K * α * δ)
  have hγ_sq : γ ^ 2 = α ^ 2 - 2 * K * α * δ := Real.sq_sqrt (by
    have h1 : 2 * K * δ < α / 2 := by
      have : α / (2 * K) ≤ α / 2 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_pos_of_pos hα])
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by
    have h1 : α * (2 * K * δ) < α * (α / 2) := by
      have : α / (2 * K) ≤ α / 2 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
      exact mul_lt_mul_of_pos_left (h2Kδ_lt_half.trans_le this) hα
    nlinarith [sq_pos_of_pos hα])
  have hβ_le_γ : β ≤ γ := by
    have hsq : β ^ 2 ≤ γ ^ 2 := by
      rw [hγ_sq]
      have hsq_b : β ^ 2 = α ^ 2 - 4 * K * α * δ + 4 * K ^ 2 * δ ^ 2 := by ring
      have h_le : 4 * K ^ 2 * δ ^ 2 ≤ 2 * K * α * δ := by
        rcases eq_or_lt_of_le hδ_nonneg with h0 | hδp
        · rw [← h0]; simp
        · have : 2 * K * δ < α := h2Kδ_lt_α
          have : 2 * K * (2 * K * δ) * δ ≤ 2 * K * α * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this.le (by positivity))
              hδp.le
          linarith
      linarith
    exact Real.le_sqrt_of_sq_le (by rw [← hγ_sq]; exact hsq)
  have hγ_le_α : γ ≤ α := Real.sqrt_le_iff.mpr ⟨hα.le, by
    have : 0 ≤ 2 * K * α * δ := by positivity
    linarith⟩
  set C₀ : ℝ := K * α / γ
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₀_le_target : C₀ ≤ 5 * K ^ 2 / 2 := by
    have hC₀_sq : C₀ ^ 2 < 2 * K ^ 2 := by
      have hlt1 : α * (2 * K * δ) < α * (α / 2) := by
        have : α / (2 * K) ≤ α / 2 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
        exact mul_lt_mul_of_pos_left (h2Kδ_lt_half.trans_le this) hα
      have h_ineq : α ^ 2 < 2 * (α ^ 2 - 2 * K * α * δ) := by nlinarith
      rw [div_pow, mul_pow, hγ_sq, div_lt_iff₀ (by nlinarith)]
      nlinarith [sq_pos_of_pos hd.const_pos]
    have h2K_le : 2 * K ^ 2 ≤ (5 * K ^ 2 / 2) ^ 2 := by
      have hK_sq : 1 ≤ K ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg (5 * K ^ 2 / 2 - C₀)]
  by_cases hδ0 : δ = 0
  · have hB0 : ∀ t : ℝ, B t = 0 := fun t ↦ norm_le_zero_iff.mp (hδ0 ▸ hB_le t)
    have hAB_eq : (fun t ↦ A t + B t) = A := by ext t x; simp [hB0 t]
    have hK_le : K ≤ 5 * K ^ 2 / 2 := by nlinarith
    have hβ_eq : α - 2 * K * δ = α := by rw [hδ0, mul_zero, sub_zero]
    have hdAB : HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * δ) (5 * K ^ 2 / 2) P := by
      rw [hAB_eq, hβ_eq]
      refine ⟨hα, by linarith, hd.idempotent, hd.continuous_gen, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
      · exact (hd.norm_stable_le hst).trans
          (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
      · exact (hd.norm_unstable_lt_le hts).trans
          (mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _))
    refine ⟨P, hdAB, fun Q' hQ' ↦ (hdAB.proj_unique hQ').symm,
      ContinuousLinearEquiv.refl ℝ E, by ext; simp⟩
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    have hγα : γ < α := by
      refine (Real.sqrt_lt' hα).mpr ?_
      have : 0 < 2 * K * α * δ := by positivity
      linarith
    have hconv_id : ∀ t s : ℝ,
        (K * δ * C₀) * (∫ τ : ℝ, Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) =
          C₀ * Real.exp (-γ * |t - s|) - K * Real.exp (-α * |t - s|) := fun t s ↦ by
      rw [(exp_convolution_eq hγ_pos hγα t s).2]
      have hα2γ2 : α ^ 2 - γ ^ 2 = 2 * K * α * δ := by rw [hγ_sq]; ring
      rw [hα2γ2]
      dsimp only [C₀]
      field_simp [hγ_pos.ne', hα.ne', hδ_pos.ne', hd.const_pos.ne']
    have hr_lt : 2 * K * δ / α < 1 / 2 := by
      have : 2 * K * δ < α / 2 := by
        have h1 : α / (2 * K) ≤ α / 2 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
        linarith
      rw [div_lt_iff₀ hα]; linarith
    have hr_nonneg : 0 ≤ 2 * K * δ / α := by positivity
    have hr_lt_one : 2 * K * δ / α < 1 := lt_trans hr_lt (by norm_num)
    have hIter_basic : ∀ m : ℕ,
        (∀ s : ℝ, StronglyMeasurable (fun t ↦ neumannIter A B P m t s) ∧
          (m = 0 ∨ Continuous (fun t ↦ neumannIter A B P m t s))) ∧
        (∀ t s : ℝ, ‖neumannIter A B P m t s‖ ≤ K * (2 * K * δ / α) ^ m) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun s ↦ ⟨stronglyMeasurable_greenKernel_fst hd.continuous_gen P s, Or.inl rfl⟩,
          fun t s ↦ ?_⟩
        have hexp : Real.exp (-α * |t - s|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
            (abs_nonneg _))
        simpa [neumannIter] using (hd.norm_greenKernel_le t s).trans
          (mul_le_mul_of_nonneg_left hexp hd.const_pos.le)
      | succ m ih =>
        rcases ih with ⟨ih_meas, ih_unif⟩
        have hstep_meas : ∀ t s : ℝ,
            StronglyMeasurable fun τ : ℝ ↦
              (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s)) := fun t s ↦
          (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
            ((stronglyMeasurable_greenKernel_snd hd.continuous_gen P t).prodMk
              ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
                (hB_cont.stronglyMeasurable.prodMk (ih_meas s).1)))
        have hcont : ∀ s : ℝ, Continuous fun t ↦ neumannIter A B P (m + 1) t s := fun s ↦ by
          rw [continuous_iff_continuousAt]
          intro t₀
          have h_bd_int : Integrable fun τ : ℝ ↦
              (K * Real.exp α * Real.exp (-α * |t₀ - τ|)) *
                (δ * (K * (2 * K * δ / α) ^ m)) :=
            ((integrable_and_integral_exp_neg_mul_abs hα t₀).1.const_mul _).mul_const _
          refine continuousAt_of_dominated
            (F := fun t τ ↦ (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s)))
            (bound := fun τ ↦
              (K * Real.exp α * Real.exp (-α * |t₀ - τ|)) * (δ * (K * (2 * K * δ / α) ^ m)))
            (Eventually.of_forall fun t ↦ (hstep_meas t s).aestronglyMeasurable) ?_ h_bd_int ?_
          · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
            refine Eventually.of_forall fun τ ↦ ?_
            have hdist : |t₀ - τ| - 1 ≤ |t - τ| := by
              have h1 : |t₀ - t| < 1 := by simpa [Real.dist_eq, abs_sub_comm] using ht
              have h2 : |t₀ - τ| ≤ |t₀ - t| + |t - τ| := by
                have := abs_add_le (t₀ - t) (t - τ)
                simpa [sub_add_sub_cancel] using this
              linarith
            have hexp_tri : Real.exp (-α * |t - τ|) ≤ Real.exp α * Real.exp (-α * |t₀ - τ|) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
            have hg1 : ‖greenKernel A P t τ‖ ≤ K * Real.exp α * Real.exp (-α * |t₀ - τ|) :=
              (hd.norm_greenKernel_le t τ).trans <|
                (mul_le_mul_of_nonneg_left hexp_tri hd.const_pos.le).trans_eq (by ring)
            calc ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖
                ≤ ‖greenKernel A P t τ‖ * (‖B τ‖ * ‖neumannIter A B P m τ s‖) :=
                  (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                      (norm_nonneg _))
              _ ≤ (K * Real.exp α * Real.exp (-α * |t₀ - τ|)) *
                    (δ * (K * (2 * K * δ / α) ^ m)) :=
                  mul_le_mul hg1
                    (mul_le_mul (hB_le τ) (ih_unif τ s) (norm_nonneg _) hδ_nonneg)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (by positivity)
          · have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t₀ := by
              rw [ae_iff]
              simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton,
                MeasureTheory.measure_singleton]
            filter_upwards [hne] with τ hτ
            have hcontG : ContinuousAt (fun t ↦ greenKernel A P t τ) t₀ := by
              rcases lt_or_gt_of_ne hτ with hlt | hgt
              · have h_ev : (fun t ↦ greenKernel A P t τ) =ᶠ[𝓝 t₀]
                    fun t ↦ (fundamentalOp A t).comp (P.comp (fundamentalOpInv A τ)) := by
                  filter_upwards [Ioi_mem_nhds hlt] with t ht
                  exact greenKernel_of_le A P (le_of_lt ht)
                exact (((ContinuousLinearMap.compL ℝ E E E).flip
                  (P.comp (fundamentalOpInv A τ))).continuous.comp
                  (continuous_fundamentalOp hd.continuous_gen)).continuousAt.congr h_ev.symm
              · have h_ev : (fun t ↦ greenKernel A P t τ) =ᶠ[𝓝 t₀]
                    fun t ↦ -(fundamentalOp A t).comp
                      ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A τ)) := by
                  filter_upwards [Iio_mem_nhds hgt] with t ht
                  exact greenKernel_of_lt A P ht
                exact ((((ContinuousLinearMap.compL ℝ E E E).flip
                  ((ContinuousLinearMap.id ℝ E - P).comp
                    (fundamentalOpInv A τ))).continuous.comp
                  (continuous_fundamentalOp hd.continuous_gen)).neg.continuousAt).congr h_ev.symm
            exact (((ContinuousLinearMap.compL ℝ E E E).flip
              ((B τ).comp (neumannIter A B P m τ s))).continuous.continuousAt).comp hcontG
        refine ⟨fun s ↦ ⟨(hcont s).stronglyMeasurable, Or.inr (hcont s)⟩, fun t s ↦ ?_⟩
        have hdom : ∀ τ : ℝ,
            ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖ ≤
              ‖greenKernel A P t τ‖ * (δ * (K * (2 * K * δ / α) ^ m)) := fun τ ↦
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (hB_le τ) (ih_unif τ s) (norm_nonneg _) hδ_nonneg))
              (norm_nonneg _))
        calc ‖neumannIter A B P (m + 1) t s‖
            ≤ ∫ τ : ℝ, ‖greenKernel A P t τ‖ * (δ * (K * (2 * K * δ / α) ^ m)) :=
              norm_integral_le_of_norm_le
                ((hd.integrable_norm_greenKernel t).mul_const _) (Eventually.of_forall hdom)
          _ = (∫ τ : ℝ, ‖greenKernel A P t τ‖) * (δ * (K * (2 * K * δ / α) ^ m)) :=
              integral_mul_const _ _
          _ ≤ (2 * K / α) * (δ * (K * (2 * K * δ / α) ^ m)) :=
              mul_le_mul_of_nonneg_right (hd.integral_norm_greenKernel_le t) (by positivity)
          _ = K * (2 * K * δ / α) ^ (m + 1) := by rw [pow_succ]; ring
    have hIter_int : ∀ (m : ℕ) (t s : ℝ),
        Integrable fun τ : ℝ ↦
          (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s)) := fun m t s ↦ by
      have hsm : StronglyMeasurable fun τ : ℝ ↦
          (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s)) :=
        (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
          ((stronglyMeasurable_greenKernel_snd hd.continuous_gen P t).prodMk
            ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
              (hB_cont.stronglyMeasurable.prodMk ((hIter_basic m).1 s).1)))
      refine ((hd.integrable_norm_greenKernel t).mul_const
        (δ * (K * (2 * K * δ / α) ^ m))).mono' hsm.aestronglyMeasurable ?_
      refine Eventually.of_forall fun τ ↦ ?_
      calc ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖
          ≤ ‖greenKernel A P t τ‖ * ‖(B τ).comp (neumannIter A B P m τ s)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖greenKernel A P t τ‖ * (‖B τ‖ * ‖neumannIter A B P m τ s‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖greenKernel A P t τ‖ * (δ * (K * (2 * K * δ / α) ^ m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hB_le τ) ((hIter_basic m).2 τ s) (norm_nonneg _) hδ_nonneg)
              (norm_nonneg _)
    have hIter_sum : ∀ m : ℕ, ∀ t s : ℝ,
        (∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j t s‖) ≤
          C₀ * Real.exp (-γ * |t - s|) := by
      intro m
      induction m with
      | zero =>
        intro t s
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        change ‖greenKernel A P t s‖ ≤ C₀ * Real.exp (-γ * |t - s|)
        have hK_le : K ≤ C₀ := by
          dsimp only [C₀]
          exact (le_div_iff₀ hγ_pos).mpr (mul_le_mul_of_nonneg_left hγ_le_α hd.const_pos.le)
        have hexp_le : Real.exp (-α * |t - s|) ≤ Real.exp (-γ * |t - s|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ_le_α) (abs_nonneg _))
        exact (hd.norm_greenKernel_le t s).trans
          (mul_le_mul hK_le hexp_le (Real.exp_nonneg _) hC₀_pos.le)
      | succ m ih_sum =>
        intro t s
        rw [Finset.sum_range_succ' (fun j ↦ ‖neumannIter A B P j t s‖) (m + 1)]
        have h_term_int : ∀ j ∈ Finset.range (m + 1),
            Integrable fun τ : ℝ ↦
              (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖) := fun j _ ↦ by
          have hsm : StronglyMeasurable fun τ : ℝ ↦
              (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖) := by
            have hc1 : StronglyMeasurable fun τ : ℝ ↦ K * Real.exp (-α * |t - τ|) := by fun_prop
            have hc2 : StronglyMeasurable fun τ : ℝ ↦ δ * ‖neumannIter A B P j τ s‖ :=
              (((hIter_basic j).1 s).1.norm).const_mul δ
            exact hc1.mul hc2
          refine ((integrable_and_integral_exp_neg_mul_abs hα t).1.const_mul
            (K * (δ * (K * (2 * K * δ / α) ^ j)))).mono' hsm.aestronglyMeasurable ?_
          refine Eventually.of_forall fun τ ↦ ?_
          rw [Real.norm_of_nonneg (by positivity)]
          calc (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖)
              ≤ (K * Real.exp (-α * |t - τ|)) * (δ * (K * (2 * K * δ / α) ^ j)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ((hIter_basic j).2 τ s) hδ_nonneg) (by positivity)
            _ = K * (δ * (K * (2 * K * δ / α) ^ j)) * Real.exp (-α * |t - τ|) := by ring
        have h_term : ∀ j ∈ Finset.range (m + 1),
            ‖neumannIter A B P (j + 1) t s‖ ≤
              ∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖) := by
          intro j hj
          refine norm_integral_le_of_norm_le (h_term_int j hj) (Eventually.of_forall fun τ ↦ ?_)
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hd.norm_greenKernel_le t τ)
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (hB_le τ) (norm_nonneg _)))
              (norm_nonneg _) (by positivity))
        have h_sum_int : Integrable fun τ : ℝ ↦
            (K * δ * C₀) * (Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) :=
          (exp_convolution_eq hγ_pos hγα t s).1.const_mul _
        have h_eq_fn :
            (fun τ : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
                (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖)) =
              fun τ : ℝ ↦ (K * Real.exp (-α * |t - τ|)) *
                (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖) := by
          ext τ
          rw [Finset.mul_sum, Finset.mul_sum]
        have h_fin_int :
            (∑ j ∈ Finset.range (m + 1),
              ∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖)) =
              ∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) *
                (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖) := by
          rw [← integral_finsetSum (Finset.range (m + 1)) h_term_int, h_eq_fn]
        have h_lhs_int : Integrable fun τ : ℝ ↦ (K * Real.exp (-α * |t - τ|)) *
            (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖) := by
          rw [← h_eq_fn]
          exact integrable_finsetSum (Finset.range (m + 1)) h_term_int
        have h_mono :
            (∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) *
                (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖)) ≤
              ∫ τ : ℝ, (K * δ * C₀) *
                (Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) := by
          refine integral_mono h_lhs_int h_sum_int fun τ ↦ ?_
          calc (K * Real.exp (-α * |t - τ|)) *
                  (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖)
                ≤ (K * Real.exp (-α * |t - τ|)) * (δ * (C₀ * Real.exp (-γ * |τ - s|))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (ih_sum τ s) hδ_nonneg) (by positivity)
              _ = (K * δ * C₀) * (Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) := by ring
        calc (∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P (j + 1) t s‖) +
              ‖neumannIter A B P 0 t s‖
            ≤ (∑ j ∈ Finset.range (m + 1),
                ∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) * (δ * ‖neumannIter A B P j τ s‖)) +
                K * Real.exp (-α * |t - s|) :=
              add_le_add (Finset.sum_le_sum h_term) (hd.norm_greenKernel_le t s)
          _ = (∫ τ : ℝ, (K * Real.exp (-α * |t - τ|)) *
                (δ * ∑ j ∈ Finset.range (m + 1), ‖neumannIter A B P j τ s‖)) +
                K * Real.exp (-α * |t - s|) := by
              rw [h_fin_int]
          _ ≤ (∫ τ : ℝ, (K * δ * C₀) *
                (Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|))) +
                K * Real.exp (-α * |t - s|) :=
              add_le_add h_mono le_rfl
          _ = (K * δ * C₀) * (∫ τ : ℝ, Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) +
                K * Real.exp (-α * |t - s|) := by
              rw [MeasureTheory.integral_const_mul]
          _ = C₀ * Real.exp (-γ * |t - s|) := by rw [hconv_id t s]; ring
    have hM_summable : Summable (fun m : ℕ ↦ K * (2 * K * δ / α) ^ m) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left K
    have hIter_summable : ∀ t s : ℝ, Summable (fun m : ℕ ↦ neumannIter A B P m t s) :=
      fun t s ↦ hM_summable.of_norm_bounded fun m ↦ (hIter_basic m).2 t s
    let Gtilde (t s : ℝ) : E →L[ℝ] E := ∑' m : ℕ, neumannIter A B P m t s
    let tail (t s : ℝ) : E →L[ℝ] E := ∑' m : ℕ, neumannIter A B P (m + 1) t s
    have hGtilde_eq : ∀ t s : ℝ, Gtilde t s = greenKernel A P t s + tail t s := fun t s ↦
      (hIter_summable t s).tsum_eq_zero_add
    have hGtilde_sm : ∀ s : ℝ, StronglyMeasurable fun t : ℝ ↦ Gtilde t s := fun s ↦ by
      have h_tend : Tendsto (fun N : ℕ ↦ fun t : ℝ ↦ ∑ m ∈ Finset.range N, neumannIter A B P m t s)
          atTop (𝓝 (fun t ↦ Gtilde t s)) :=
        tendsto_pi_nhds.mpr fun t ↦ (hIter_summable t s).hasSum.tendsto_sum_nat
      refine stronglyMeasurable_of_tendsto atTop (fun N ↦ ?_) h_tend
      have h_eq : (fun t : ℝ ↦ ∑ m ∈ Finset.range N, neumannIter A B P m t s) =
          ∑ m ∈ Finset.range N, fun t : ℝ ↦ neumannIter A B P m t s := by
        ext t; simp [Finset.sum_apply]
      rw [h_eq]
      exact Finset.stronglyMeasurable_sum _ fun m _ ↦ ((hIter_basic m).1 s).1
    have hGtilde_norm : ∀ t s : ℝ, ‖Gtilde t s‖ ≤ C₀ * Real.exp (-γ * |t - s|) := fun t s ↦ by
      have h_sn : Summable (fun m : ℕ ↦ ‖neumannIter A B P m t s‖) :=
        hM_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ (hIter_basic m).2 t s)
      have hts_le : (∑' m : ℕ, ‖neumannIter A B P m t s‖) ≤ C₀ * Real.exp (-γ * |t - s|) := by
        refine h_sn.tsum_le_of_sum_range_le fun n ↦ ?_
        cases n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
        | succ n => exact hIter_sum n t s
      exact (norm_tsum_le_tsum_norm h_sn).trans hts_le
    have htail_cont : ∀ s : ℝ, Continuous (fun t ↦ tail t s) := fun s ↦ by
      refine continuous_tsum (fun m ↦ ((hIter_basic (m + 1)).1 s).2.resolve_left (by simp))
        (hM_summable.comp_injective Nat.succ_injective) fun m t ↦ (hIter_basic (m + 1)).2 t s
    have htail_unif_bound : ∀ t s : ℝ, ‖tail t s‖ ≤ K * (2 * K * δ / α) / (1 - 2 * K * δ / α) := by
      intro t s
      have h_sn : Summable (fun m : ℕ ↦ ‖neumannIter A B P (m + 1) t s‖) :=
        (hM_summable.comp_injective Nat.succ_injective).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ (hIter_basic (m + 1)).2 t s)
      have h_geom : Summable (fun m : ℕ ↦ K * (2 * K * δ / α) ^ (m + 1)) :=
        hM_summable.comp_injective Nat.succ_injective
      have h_tsum : (∑' m : ℕ, K * (2 * K * δ / α) ^ (m + 1)) =
          K * (2 * K * δ / α) / (1 - 2 * K * δ / α) := by
        simp_rw [pow_succ', ← mul_assoc, tsum_mul_left,
          tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
        ring
      calc ‖tail t s‖ ≤ ∑' m : ℕ, ‖neumannIter A B P (m + 1) t s‖ := norm_tsum_le_tsum_norm h_sn
        _ ≤ ∑' m : ℕ, K * (2 * K * δ / α) ^ (m + 1) :=
            h_sn.tsum_le_tsum (fun m ↦ (hIter_basic (m + 1)).2 t s) h_geom
        _ = K * (2 * K * δ / α) / (1 - 2 * K * δ / α) := h_tsum
    have hGtilde_int : ∀ t s : ℝ,
        Integrable fun τ : ℝ ↦ (greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s)) := fun t s ↦ by
      have hsm : StronglyMeasurable fun τ : ℝ ↦
          (greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s)) :=
        (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
          ((stronglyMeasurable_greenKernel_snd hd.continuous_gen P t).prodMk
            ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
              (hB_cont.stronglyMeasurable.prodMk (hGtilde_sm s))))
      refine ((hd.integrable_norm_greenKernel t).mul_const (δ * C₀)).mono'
        hsm.aestronglyMeasurable ?_
      refine Eventually.of_forall fun τ ↦ ?_
      have hexp : Real.exp (-γ * |τ - s|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le)
          (abs_nonneg _))
      have hG_bd : ‖Gtilde τ s‖ ≤ C₀ :=
        (hGtilde_norm τ s).trans ((mul_le_mul_of_nonneg_left hexp hC₀_pos.le).trans_eq (mul_one C₀))
      calc ‖(greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s))‖
          ≤ ‖greenKernel A P t τ‖ * ‖(B τ).comp (Gtilde τ s)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖greenKernel A P t τ‖ * (‖B τ‖ * ‖Gtilde τ s‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖greenKernel A P t τ‖ * (δ * C₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hB_le τ) hG_bd (norm_nonneg _) hδ_nonneg)
              (norm_nonneg _)
    have hGtilde_eq_int : ∀ t s : ℝ,
        Gtilde t s = greenKernel A P t s +
          ∫ τ : ℝ, (greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s)) := by
      intro t s
      have h_int_sum : Summable fun m : ℕ ↦
          ∫ τ : ℝ, ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖ := by
        refine (hM_summable.mul_left (2 * K / α * δ)).of_nonneg_of_le (fun _ ↦ integral_nonneg
          (fun _ ↦ norm_nonneg _)) fun m ↦ ?_
        have hdom : ∀ τ : ℝ,
            ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖ ≤
              ‖greenKernel A P t τ‖ * (δ * (K * (2 * K * δ / α) ^ m)) := fun τ ↦
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hB_le τ) ((hIter_basic m).2 τ s) (norm_nonneg _) hδ_nonneg))
              (norm_nonneg _))
        calc ∫ τ : ℝ, ‖(greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))‖
            ≤ ∫ τ : ℝ, ‖greenKernel A P t τ‖ * (δ * (K * (2 * K * δ / α) ^ m)) :=
              integral_mono (hIter_int m t s).norm ((hd.integrable_norm_greenKernel t).mul_const _)
                hdom
          _ = (∫ τ : ℝ, ‖greenKernel A P t τ‖) * (δ * (K * (2 * K * δ / α) ^ m)) :=
              integral_mul_const _ _
          _ ≤ (2 * K / α) * (δ * (K * (2 * K * δ / α) ^ m)) :=
              mul_le_mul_of_nonneg_right (hd.integral_norm_greenKernel_le t) (by positivity)
          _ = 2 * K / α * δ * (K * (2 * K * δ / α) ^ m) := by ring
      have h_comm := integral_tsum_of_summable_integral_norm (fun m ↦ hIter_int m t s) h_int_sum
      have h_pt : (fun τ : ℝ ↦ ∑' m : ℕ,
          (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))) =
          fun τ : ℝ ↦ (greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s)) := by
        ext τ v
        have hcomp_tsum := ((ContinuousLinearMap.compL ℝ E E E
          ((greenKernel A P t τ).comp (B τ))).map_tsum (hIter_summable τ s))
        have h_eq : ((greenKernel A P t τ).comp (B τ)).comp (∑' m : ℕ, neumannIter A B P m τ s) =
            ∑' m : ℕ, (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s)) := by
          simpa [ContinuousLinearMap.comp_assoc] using hcomp_tsum
        change (∑' m : ℕ, (greenKernel A P t τ).comp ((B τ).comp (neumannIter A B P m τ s))) v =
          ((greenKernel A P t τ).comp ((B τ).comp (Gtilde τ s))) v
        rw [← h_eq]
        rfl
      rw [hGtilde_eq t s, ← h_pt, ← h_comm, add_right_inj]
      exact tsum_congr fun m ↦ rfl
    have hGtilde_deriv_ne : ∀ t s : ℝ, t ≠ s → ∀ v : E,
        HasDerivAt (fun τ ↦ Gtilde τ s v) ((A t + B t) (Gtilde t s v)) t := by
      intro t s hne v
      set g : ℝ → E := fun τ ↦ B τ (Gtilde τ s v)
      have hg_sm : StronglyMeasurable g :=
        isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          (hB_cont.stronglyMeasurable.prodMk
            ((ContinuousLinearMap.apply ℝ E v).continuous.comp_stronglyMeasurable (hGtilde_sm s)))
      have hg_bdd : ∀ τ : ℝ, ‖g τ‖ ≤ δ * C₀ * ‖v‖ := fun τ ↦ by
        have hG_bd : ‖Gtilde τ s‖ ≤ C₀ :=
          (hGtilde_norm τ s).trans <|
            (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
              hC₀_pos.le).trans_eq (mul_one C₀)
        calc ‖B τ (Gtilde τ s v)‖ ≤ ‖B τ‖ * ‖Gtilde τ s v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ δ * (‖Gtilde τ s‖ * ‖v‖) :=
              mul_le_mul (hB_le τ) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hδ_nonneg
          _ ≤ δ * (C₀ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG_bd (norm_nonneg _))
                hδ_nonneg
          _ = δ * C₀ * ‖v‖ := by ring
      have hg_contAt : ContinuousAt g t := by
        have hG_contAt : ContinuousAt (fun τ ↦ Gtilde τ s) t := by
          have h_eq : (fun τ ↦ Gtilde τ s) = fun τ ↦ greenKernel A P τ s + tail τ s :=
            funext fun τ ↦ hGtilde_eq τ s
          rw [h_eq]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h_ev : (fun τ ↦ greenKernel A P τ s) =ᶠ[𝓝 t]
                fun τ ↦ -(fundamentalOp A τ).comp
                  ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) := by
              filter_upwards [Iio_mem_nhds hlt] with τ hτ
              exact greenKernel_of_lt A P hτ
            have hc1 : ContinuousAt (fun τ ↦ greenKernel A P τ s) t :=
              ((((ContinuousLinearMap.compL ℝ E E E).flip
                ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))).continuous.comp
                (continuous_fundamentalOp hd.continuous_gen)).neg.continuousAt).congr h_ev.symm
            exact hc1.add (htail_cont s).continuousAt
          · have h_ev : (fun τ ↦ greenKernel A P τ s) =ᶠ[𝓝 t]
                fun τ ↦ (fundamentalOp A τ).comp (P.comp (fundamentalOpInv A s)) := by
              filter_upwards [Ioi_mem_nhds hgt] with τ hτ
              exact greenKernel_of_le A P (le_of_lt hτ)
            have hc1 : ContinuousAt (fun τ ↦ greenKernel A P τ s) t :=
              (((ContinuousLinearMap.compL ℝ E E E).flip
                (P.comp (fundamentalOpInv A s))).continuous.comp
                (continuous_fundamentalOp hd.continuous_gen)).continuousAt.congr h_ev.symm
            exact hc1.add (htail_cont s).continuousAt
        exact (ContinuousAt.clm_apply hB_cont.continuousAt (ContinuousAt.clm_apply hG_contAt
          continuousAt_const))
      set f₁ : ℝ → E := fun u ↦ P (fundamentalOpInv A u (g u))
      set f₂ : ℝ → E := fun u ↦ (ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A u (g u))
      have hf_inv_sm : StronglyMeasurable fun u ↦ fundamentalOpInv A u (g u) :=
        isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((continuous_fundamentalOpInv hd.continuous_gen).stronglyMeasurable.prodMk hg_sm)
      have hf₁_sm : StronglyMeasurable f₁ := P.continuous.comp_stronglyMeasurable hf_inv_sm
      have hf₂_sm : StronglyMeasurable f₂ :=
        (ContinuousLinearMap.id ℝ E - P).continuous.comp_stronglyMeasurable hf_inv_sm
      have hf_inv_cont : ContinuousAt (fun u ↦ fundamentalOpInv A u (g u)) t :=
        ContinuousAt.clm_apply (continuous_fundamentalOpInv hd.continuous_gen).continuousAt
          hg_contAt
      have hf₁_cont : ContinuousAt f₁ t := P.continuous.continuousAt.comp hf_inv_cont
      have hf₂_cont : ContinuousAt f₂ t :=
        (ContinuousLinearMap.id ℝ E - P).continuous.continuousAt.comp hf_inv_cont
      have hg_intG : ∀ τ : ℝ, Integrable fun u ↦ greenKernel A P τ u (g u) := fun τ ↦ by
        have hsm_u : StronglyMeasurable fun u ↦ greenKernel A P τ u (g u) :=
          isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((stronglyMeasurable_greenKernel_snd hd.continuous_gen P τ).prodMk hg_sm)
        refine ((hd.integrable_norm_greenKernel τ).mul_const (δ * C₀ * ‖v‖)).mono'
          hsm_u.aestronglyMeasurable ?_
        exact Eventually.of_forall fun u ↦
          ((greenKernel A P τ u).le_opNorm (g u)).trans
            (mul_le_mul_of_nonneg_left (hg_bdd u) (norm_nonneg _))
      have hf₁_int : ∀ τ : ℝ, IntegrableOn f₁ (Iic τ) := fun τ ↦ by
        refine IntegrableOn.congr_fun
          ((fundamentalOpInv A τ).integrable_comp ((hg_intG τ).integrableOn (s := Iic τ)))
          (fun u hu ↦ ?_) measurableSet_Iic
        dsimp only [Function.comp_def, f₁]
        rw [greenKernel_of_le A P hu, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, fundamentalOpInv_fundamentalOp_self hd.continuous_gen]
      have hf₂_int : ∀ τ : ℝ, IntegrableOn f₂ (Ioi τ) := fun τ ↦ by
        refine IntegrableOn.congr_fun
          ((fundamentalOpInv A τ).integrable_comp ((hg_intG τ).neg.integrableOn (s := Ioi τ)))
          (fun u hu ↦ ?_) measurableSet_Ioi
        dsimp only [Function.comp_def, Pi.neg_apply, f₂]
        rw [greenKernel_of_lt A P hu, neg_apply, neg_neg,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          fundamentalOpInv_fundamentalOp_self hd.continuous_gen]
      have hsplit : ∀ τ : ℝ, (∫ u : ℝ, greenKernel A P τ u (g u)) =
          fundamentalOp A τ ((∫ u in Iic τ, f₁ u) - (∫ u in Ioi τ, f₂ u)) := fun τ ↦ by
        have hadd := (integral_add_compl (s := Iic τ) measurableSet_Iic (hg_intG τ)).symm
        rw [compl_Iic] at hadd
        have hIic : (∫ u in Iic τ, greenKernel A P τ u (g u)) =
            fundamentalOp A τ (∫ u in Iic τ, f₁ u) := by
          rw [← (fundamentalOp A τ).integral_comp_comm (hf₁_int τ)]
          exact setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
            simp [f₁, greenKernel_of_le A P hu]
        have hIoi : (∫ u in Ioi τ, greenKernel A P τ u (g u)) =
            -fundamentalOp A τ (∫ u in Ioi τ, f₂ u) := by
          rw [← (fundamentalOp A τ).integral_comp_comm (hf₂_int τ), ← integral_neg]
          exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
            simp [f₂, greenKernel_of_lt A P hu]
        rw [hadd, hIic, hIoi, map_sub, sub_eq_add_neg]
      have hf₁_iv : IntervalIntegrable f₁ volume 0 t := by
        rw [intervalIntegrable_iff]
        rcases le_total 0 t with h0t | ht0
        · exact (hf₁_int t).mono_set (by
            intro u hu
            rw [uIoc_of_le h0t] at hu
            exact mem_Iic.mpr hu.2)
        · exact (hf₁_int 0).mono_set (by
            intro u hu
            rw [uIoc_of_ge ht0] at hu
            exact mem_Iic.mpr hu.2)
      have hf₂_iv : IntervalIntegrable f₂ volume 0 t := by
        rw [intervalIntegrable_iff]
        rcases le_total 0 t with h0t | ht0
        · exact (hf₂_int 0).mono_set (by
            intro u hu
            rw [uIoc_of_le h0t] at hu
            exact mem_Ioi.mpr hu.1)
        · exact (hf₂_int t).mono_set (by
            intro u hu
            rw [uIoc_of_ge ht0] at hu
            exact mem_Ioi.mpr hu.1)
      have hd₁ : HasDerivAt (fun τ ↦ ∫ u in Iic τ, f₁ u) (f₁ t) t := by
        have heq : (fun τ ↦ ∫ u in Iic τ, f₁ u) =
            fun τ ↦ (∫ u in Iic 0, f₁ u) + ∫ u in (0 : ℝ)..τ, f₁ u :=
          funext fun τ ↦ eq_add_of_sub_eq'
            (intervalIntegral.integral_Iic_sub_Iic (hf₁_int 0) (hf₁_int τ))
        rw [heq]
        exact ((hasDerivAt_const t _).add
          (intervalIntegral.integral_hasDerivAt_right hf₁_iv
            hf₁_sm.aestronglyMeasurable.stronglyMeasurableAtFilter hf₁_cont)).congr_deriv
          (zero_add _)
      have hd₂ : HasDerivAt (fun τ ↦ ∫ u in Ioi τ, f₂ u) (-f₂ t) t := by
        have heq : (fun τ ↦ ∫ u in Ioi τ, f₂ u) =
            fun τ ↦ (∫ u in Ioi 0, f₂ u) - ∫ u in (0 : ℝ)..τ, f₂ u :=
          funext fun τ ↦ eq_sub_of_add_eq'
            (intervalIntegral.integral_interval_add_Ioi (hf₂_int 0) (hf₂_int τ))
        rw [heq]
        exact ((hasDerivAt_const t _).sub
          (intervalIntegral.integral_hasDerivAt_right hf₂_iv
            hf₂_sm.aestronglyMeasurable.stronglyMeasurableAtFilter hf₂_cont)).congr_deriv
          (zero_sub _)
      have hd_w : HasDerivAt (fun τ ↦ ∫ u : ℝ, greenKernel A P τ u (g u))
          (A t (∫ u : ℝ, greenKernel A P t u (g u)) + g t) t := by
        have hd_inner : HasDerivAt (fun τ ↦ (∫ u in Iic τ, f₁ u) - (∫ u in Ioi τ, f₂ u))
            (fundamentalOpInv A t (g t)) t := by
          refine (hd₁.sub hd₂).congr_deriv ?_
          simp [f₁, f₂]
        have hd_prod := (hasDerivAt_fundamentalOp hd.continuous_gen t).clm_apply hd_inner
        rw [funext hsplit]
        refine hd_prod.congr_deriv ?_
        rw [ContinuousLinearMap.comp_apply, ← hsplit t,
          fundamentalOp_fundamentalOpInv_self hd.continuous_gen]
      have hd_hom : HasDerivAt (fun τ ↦ greenKernel A P τ s v)
          (A t (greenKernel A P t s v)) t := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h_ev : (fun τ ↦ greenKernel A P τ s v) =ᶠ[𝓝 t]
              fun τ ↦ -(fundamentalOp A τ
                ((ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A s v))) := by
            filter_upwards [Iio_mem_nhds hlt] with τ hτ
            rw [greenKernel_of_lt A P hτ]
            simp
          have hd0 : HasDerivAt (fun τ ↦ -(fundamentalOp A τ
              ((ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A s v))))
              (-(A t (fundamentalOp A t
                ((ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A s v))))) t := by
            have hraw := ((hasDerivAt_fundamentalOp hd.continuous_gen t).clm_apply
              (hasDerivAt_const t ((ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A s v)))).neg
            exact hraw.congr_deriv (by simp)
          refine (hd0.congr_of_eventuallyEq h_ev).congr_deriv ?_
          rw [greenKernel_of_lt A P hlt]
          simp
        · have h_ev : (fun τ ↦ greenKernel A P τ s v) =ᶠ[𝓝 t]
              fun τ ↦ fundamentalOp A τ (P (fundamentalOpInv A s v)) := by
            filter_upwards [Ioi_mem_nhds hgt] with τ hτ
            rw [greenKernel_of_le A P (le_of_lt hτ)]
            simp only [ContinuousLinearMap.comp_apply]
          have hd0 : HasDerivAt (fun τ ↦ fundamentalOp A τ (P (fundamentalOpInv A s v)))
              (A t (fundamentalOp A t (P (fundamentalOpInv A s v)))) t := by
            simpa using (hasDerivAt_fundamentalOp hd.continuous_gen t).clm_apply
              (hasDerivAt_const t _)
          refine (hd0.congr_of_eventuallyEq h_ev).congr_deriv ?_
          rw [greenKernel_of_le A P (le_of_lt hgt)]
          simp
      have hG_eq_sum : (fun τ ↦ Gtilde τ s v) =
          fun τ ↦ greenKernel A P τ s v + ∫ u : ℝ, greenKernel A P τ u (g u) := by
        ext τ
        rw [hGtilde_eq_int τ s, add_apply]
        have heval := ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm (hGtilde_int τ s)).symm
        simpa [ContinuousLinearMap.apply_apply, g] using heval
      rw [hG_eq_sum]
      refine (hd_hom.add hd_w).congr_deriv ?_
      rw [add_apply]
      have ht_sum : Gtilde t s v = greenKernel A P t s v + ∫ u : ℝ, greenKernel A P t u (g u) :=
        congrFun hG_eq_sum t
      rw [ht_sum, map_add]
      dsimp only [g]
      rw [← ht_sum, add_assoc]
    have hAB_cont : Continuous (fun t ↦ A t + B t) := hd.continuous_gen.add hB_cont
    have hAB_hom_bdd_zero : ∀ {u : ℝ → E}, (∀ t : ℝ, HasDerivAt u ((A t + B t) (u t)) t) →
        (∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) → u = 0 := by
      intro u hu_deriv ⟨C₁, hC₁⟩
      set M : ℝ := ⨆ t : ℝ, ‖u t‖
      have hu_bdd_above : BddAbove (Set.range fun t ↦ ‖u t‖) :=
        ⟨C₁, by rintro _ ⟨t, rfl⟩; exact hC₁ t⟩
      have hM_nonneg : 0 ≤ M := Real.iSup_nonneg fun t ↦ norm_nonneg (u t)
      have hM_ge : ∀ t : ℝ, ‖u t‖ ≤ M := fun t ↦ le_ciSup hu_bdd_above t
      have hu_cont : Continuous u :=
        continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
      have hg_cont : Continuous (fun t ↦ B t (u t)) := hB_cont.clm_apply hu_cont
      have hg_bdd : ∀ t : ℝ, ‖B t (u t)‖ ≤ δ * M := fun t ↦
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB_le t) (hM_ge t) (norm_nonneg _)
          hδ_nonneg)
      have hu_eq : u = fun t ↦ ∫ s : ℝ, greenKernel A P t s (B s (u s)) :=
        (hd.isBoundedSol_iff_eq_greenIntegral hg_cont ⟨δ * M, hg_bdd⟩).mp
          ⟨fun t ↦ by simpa only [add_apply] using hu_deriv t, ⟨M, hM_ge⟩⟩
      have hM_le_half : M ≤ (2 * K * δ / α) * M := by
        refine ciSup_le fun t ↦ ?_
        calc ‖u t‖ = ‖∫ s : ℝ, greenKernel A P t s (B s (u s))‖ := by rw [congrFun hu_eq t]
          _ ≤ (2 * K / α) * (δ * M) :=
              hd.norm_integral_greenKernel_apply_le (mul_nonneg hδ_nonneg hM_nonneg) hg_bdd t
          _ = (2 * K * δ / α) * M := by ring
      have hM0 : M = 0 := by
        by_contra hM_pos_ne
        have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_pos_ne)
        have : (2 * K * δ / α) * M < 1 * M := mul_lt_mul_of_pos_right hr_lt_one hM_pos
        linarith
      ext t
      have ht0 : ‖u t‖ ≤ 0 := (hM_ge t).trans_eq hM0
      exact norm_le_zero_iff.mp ht0
    have h_const_inv : ∀ s : ℝ,
        (∀ t : ℝ, s ≤ t →
          Gtilde t s = (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp (Gtilde s s))) ∧
        (∀ t : ℝ, t < s →
          Gtilde t s = (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
              (Gtilde s s - ContinuousLinearMap.id ℝ E))) := by
      intro s
      have h_deriv_inv : ∀ t : ℝ, t ≠ s → ∀ v : E,
          HasDerivAt (fun τ ↦ fundamentalOpInv (fun τ ↦ A τ + B τ) τ (Gtilde τ s v)) 0 t := by
        intro t hne v
        have h_clm := (hasDerivAt_fundamentalOpInv hAB_cont t).clm_apply
          (hGtilde_deriv_ne t s hne v)
        refine h_clm.congr_deriv ?_
        simp only [neg_apply, ContinuousLinearMap.comp_apply, neg_add_cancel]
      have h_ge : ∀ t : ℝ, s ≤ t →
          Gtilde t s = (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp (Gtilde s s)) := by
        intro t hst
        ext v
        rcases hst.eq_or_lt with rfl | hgt
        · simp [fundamentalOp_fundamentalOpInv_self hAB_cont]
        · let φ (τ : ℝ) : E := fundamentalOpInv (fun τ ↦ A τ + B τ) τ (Gtilde τ s v)
          have h_diff_Ioi : DifferentiableOn ℝ φ (Ioi s) := fun τ hτ ↦
            (h_deriv_inv τ (ne_of_gt hτ) v).differentiableAt.differentiableWithinAt
          have h_deriv_zero : EqOn (deriv φ) 0 (Ioi s) := fun τ hτ ↦
            (h_deriv_inv τ (ne_of_gt hτ) v).deriv
          have h_contWithin : ContinuousWithinAt φ (Ici s) s := by
            have hG_cwa : ContinuousWithinAt (fun τ ↦ Gtilde τ s) (Ici s) s := by
              have h_ev : (fun τ ↦ Gtilde τ s) =ᶠ[𝓝[Ici s] s]
                  fun τ ↦ (fundamentalOp A τ).comp (P.comp (fundamentalOpInv A s)) + tail τ s := by
                filter_upwards [self_mem_nhdsWithin] with τ hτ
                rw [hGtilde_eq τ s, greenKernel_of_le A P hτ]
              have hc : Continuous fun τ ↦
                  (fundamentalOp A τ).comp (P.comp (fundamentalOpInv A s)) + tail τ s :=
                (((ContinuousLinearMap.compL ℝ E E E).flip
                  (P.comp (fundamentalOpInv A s))).continuous.comp
                  (continuous_fundamentalOp hd.continuous_gen)).add (htail_cont s)
              exact hc.continuousWithinAt.congr_of_eventuallyEq h_ev (by
                rw [hGtilde_eq s s, greenKernel_of_le A P le_rfl])
            exact (continuous_fundamentalOpInv hAB_cont).continuousWithinAt.clm_apply
              (hG_cwa.clm_apply continuousWithinAt_const)
          have h_seq : Tendsto (fun n : ℕ ↦ s + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Ici s] s) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
            · simpa only [add_zero, one_div] using
                tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            · refine mem_Ici.mpr ?_
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith
          have h_const_val : φ t = φ s := by
            have h_eq_seq : ∀ n : ℕ, φ t = φ (s + 1 / ((n : ℝ) + 1)) := fun n ↦
              isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi h_diff_Ioi h_deriv_zero hgt
                (mem_Ioi.mpr (by
                  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                  linarith))
            have hlim := h_contWithin.tendsto.comp h_seq
            have hconst : Tendsto (fun n : ℕ ↦ φ (s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (φ t)) :=
              (tendsto_const_nhds (x := φ t)).congr h_eq_seq
            exact tendsto_nhds_unique hconst hlim
          have happ := congrArg (fundamentalOp (fun τ ↦ A τ + B τ) t) h_const_val
          simpa [φ, fundamentalOp_fundamentalOpInv_self hAB_cont] using happ
      have h_lt : ∀ t : ℝ, t < s →
          Gtilde t s = (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
              (Gtilde s s - ContinuousLinearMap.id ℝ E)) := by
        intro t hts
        ext v
        let φ (τ : ℝ) : E := fundamentalOpInv (fun τ ↦ A τ + B τ) τ (Gtilde τ s v)
        have h_diff_Iio : DifferentiableOn ℝ φ (Iio s) := fun τ hτ ↦
          (h_deriv_inv τ (ne_of_lt hτ) v).differentiableAt.differentiableWithinAt
        have h_deriv_zero : EqOn (deriv φ) 0 (Iio s) := fun τ hτ ↦
          (h_deriv_inv τ (ne_of_lt hτ) v).deriv
        have h_lim_left : Tendsto φ (𝓝[Iio s] s)
            (𝓝 (fundamentalOpInv (fun τ ↦ A τ + B τ) s ((Gtilde s s -
              ContinuousLinearMap.id ℝ E) v))) := by
          have hG_lim : Tendsto (fun τ ↦ Gtilde τ s) (𝓝[Iio s] s)
              (𝓝 (Gtilde s s - ContinuousLinearMap.id ℝ E)) := by
            have h_ev : (fun τ ↦ Gtilde τ s) =ᶠ[𝓝[Iio s] s]
                fun τ ↦ -(fundamentalOp A τ).comp
                  ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) + tail τ s := by
              filter_upwards [self_mem_nhdsWithin] with τ hτ
              rw [hGtilde_eq τ s, greenKernel_of_lt A P hτ]
            have hc : Continuous fun τ ↦ -(fundamentalOp A τ).comp
                ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) + tail τ s :=
              ((((ContinuousLinearMap.compL ℝ E E E).flip
                ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))).continuous.comp
                (continuous_fundamentalOp hd.continuous_gen)).neg).add (htail_cont s)
            have h_val : -(fundamentalOp A s).comp
                ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) + tail s s =
                Gtilde s s - ContinuousLinearMap.id ℝ E := by
              rw [hGtilde_eq s s, greenKernel_of_le A P le_rfl]
              ext x
              simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
                sub_apply, ContinuousLinearMap.id_apply, map_sub,
                fundamentalOp_fundamentalOpInv_self hd.continuous_gen]
              abel
            exact (h_val ▸ hc.continuousWithinAt.tendsto).congr' h_ev.symm
          have h_inv_t : Tendsto (fundamentalOpInv (fun τ ↦ A τ + B τ)) (𝓝[Iio s] s)
              (𝓝 (fundamentalOpInv (fun τ ↦ A τ + B τ) s)) :=
            (continuous_fundamentalOpInv hAB_cont).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
            (h_inv_t.prodMk_nhds (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
              (hG_lim.prodMk_nhds tendsto_const_nhds)))
        have h_seq : Tendsto (fun n : ℕ ↦ s - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Iio s] s) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
          · simpa only [sub_zero, one_div] using
              tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          · refine mem_Iio.mpr ?_
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have h_const_val :
            φ t = fundamentalOpInv (fun τ ↦ A τ + B τ) s
              ((Gtilde s s - ContinuousLinearMap.id ℝ E) v) := by
          have h_eq_seq : ∀ n : ℕ, φ t = φ (s - 1 / ((n : ℝ) + 1)) := fun n ↦
            isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio h_diff_Iio h_deriv_zero hts
              (mem_Iio.mpr (by
                have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                linarith))
          have hconst : Tendsto (fun n : ℕ ↦ φ (s - 1 / ((n : ℝ) + 1))) atTop (𝓝 (φ t)) :=
            (tendsto_const_nhds (x := φ t)).congr h_eq_seq
          exact tendsto_nhds_unique hconst (h_lim_left.comp h_seq)
        have happ := congrArg (fundamentalOp (fun τ ↦ A τ + B τ) t) h_const_val
        simpa [φ, fundamentalOp_fundamentalOpInv_self hAB_cont] using happ
      exact ⟨h_ge, h_lt⟩
    let Q : E →L[ℝ] E := Gtilde 0 0
    have hQ_conj_const : ∀ s : ℝ,
        (fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
          ((Gtilde s s).comp (fundamentalOp (fun τ ↦ A τ + B τ) s)) = Q := by
      intro s
      ext x
      set y : E := fundamentalOp (fun τ ↦ A τ + B τ) s x
      set v₀ : E := (fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp (Gtilde s s) y - Q x
      set u : ℝ → E := fun t ↦ fundamentalOp (fun τ ↦ A τ + B τ) t v₀
      have hu_deriv : ∀ t : ℝ, HasDerivAt u ((A t + B t) (u t)) t := fun t ↦ by
        simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
          (hasDerivAt_fundamentalOp hAB_cont t).clm_apply (hasDerivAt_const t v₀)
      have hu_pos : ∀ t : ℝ, max s 0 ≤ t → ‖u t‖ ≤ C₀ * (‖y‖ + ‖x‖) := fun t ht ↦ by
        have hst : s ≤ t := (le_max_left s 0).trans ht
        have h0t : 0 ≤ t := (le_max_right s 0).trans ht
        have heq_t : u t = Gtilde t s y - Gtilde t 0 x := by
          have hs_eq := DFunLike.congr_fun ((h_const_inv s).1 t hst) y
          have h0_eq := DFunLike.congr_fun ((h_const_inv 0).1 t h0t) x
          simp only [u, v₀, ContinuousLinearMap.comp_apply, map_sub, Q,
            fundamentalOpInv_zero hAB_cont, ContinuousLinearMap.id_apply] at hs_eq h0_eq ⊢
          rw [hs_eq, h0_eq]
        have hG1 : ‖Gtilde t s‖ ≤ C₀ := (hGtilde_norm t s).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
            hC₀_pos.le).trans_eq (mul_one C₀)
        have hG2 : ‖Gtilde t 0‖ ≤ C₀ := (hGtilde_norm t 0).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
            hC₀_pos.le).trans_eq (mul_one C₀)
        rw [heq_t]
        calc ‖Gtilde t s y - Gtilde t 0 x‖
            ≤ ‖Gtilde t s y‖ + ‖Gtilde t 0 x‖ := norm_sub_le _ _
          _ ≤ ‖Gtilde t s‖ * ‖y‖ + ‖Gtilde t 0‖ * ‖x‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ C₀ * ‖y‖ + C₀ * ‖x‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hG1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hG2 (norm_nonneg _))
          _ = C₀ * (‖y‖ + ‖x‖) := by ring
      have hu_neg : ∀ t : ℝ, t < min s 0 → ‖u t‖ ≤ C₀ * (‖y‖ + ‖x‖) := fun t ht ↦ by
        have hts : t < s := ht.trans_le (min_le_left s 0)
        have ht0 : t < 0 := ht.trans_le (min_le_right s 0)
        have heq_t : u t = Gtilde t s y - Gtilde t 0 x := by
          have hs_eq := DFunLike.congr_fun ((h_const_inv s).2 t hts) y
          have h0_eq := DFunLike.congr_fun ((h_const_inv 0).2 t ht0) x
          have h_sub : (fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp (Gtilde s s) y - Q x =
              ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
                (Gtilde s s - ContinuousLinearMap.id ℝ E)) y -
                (Q - ContinuousLinearMap.id ℝ E) x := by
            simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
              map_sub, y, fundamentalOpInv_fundamentalOp_self hAB_cont]
            abel
          simp only [u, v₀]
          rw [h_sub, map_sub]
          have h1 : (fundamentalOp (fun τ ↦ A τ + B τ) t)
              ((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
                (Gtilde s s - ContinuousLinearMap.id ℝ E) y) = Gtilde t s y := by
            simpa only [ContinuousLinearMap.comp_apply] using hs_eq.symm
          have h2 : (fundamentalOp (fun τ ↦ A τ + B τ) t)
              ((Q - ContinuousLinearMap.id ℝ E) x) = Gtilde t 0 x := by
            simpa only [Q, ContinuousLinearMap.comp_apply, fundamentalOpInv_zero hAB_cont,
              ContinuousLinearMap.id_apply] using h0_eq.symm
          rw [h1, h2]
        have hG1 : ‖Gtilde t s‖ ≤ C₀ := (hGtilde_norm t s).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
            hC₀_pos.le).trans_eq (mul_one C₀)
        have hG2 : ‖Gtilde t 0‖ ≤ C₀ := (hGtilde_norm t 0).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
            hC₀_pos.le).trans_eq (mul_one C₀)
        rw [heq_t]
        calc ‖Gtilde t s y - Gtilde t 0 x‖
            ≤ ‖Gtilde t s‖ * ‖y‖ + ‖Gtilde t 0‖ * ‖x‖ :=
              (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
                (ContinuousLinearMap.le_opNorm _ _))
          _ ≤ C₀ * (‖y‖ + ‖x‖) := by
              linarith [mul_le_mul_of_nonneg_right hG1 (norm_nonneg y),
                mul_le_mul_of_nonneg_right hG2 (norm_nonneg x)]
      have hu_mid : ∃ C₁ : ℝ, ∀ t ∈ Icc (min s 0) (max s 0), ‖u t‖ ≤ C₁ :=
        isCompact_Icc.bddAbove_image ((continuous_fundamentalOp hAB_cont).clm_apply
          continuous_const).norm.continuousOn |> fun ⟨C₁, hC₁⟩ ↦
          ⟨C₁, fun t ht ↦ hC₁ ⟨t, ht, rfl⟩⟩
      obtain ⟨C₁, hC₁⟩ := hu_mid
      have hu_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C := by
        refine ⟨max C₁ (C₀ * (‖y‖ + ‖x‖)), fun t ↦ ?_⟩
        by_cases h_hi : max s 0 ≤ t
        · exact (hu_pos t h_hi).trans (le_max_right _ _)
        · by_cases h_lo : t < min s 0
          · exact (hu_neg t h_lo).trans (le_max_right _ _)
          · exact (hC₁ t ⟨not_lt.mp h_lo, (not_le.mp h_hi).le⟩).trans (le_max_left _ _)
      have hu0 := congrFun (hAB_hom_bdd_zero hu_deriv hu_bdd) 0
      simpa [u, v₀, y, fundamentalOp_zero hAB_cont, sub_eq_zero] using hu0
    have hQ_idem : IsIdempotentElem Q := by
      rw [IsIdempotentElem]
      ext x
      set v₀ : E := Q (Q x) - Q x
      set u : ℝ → E := fun t ↦ fundamentalOp (fun τ ↦ A τ + B τ) t v₀
      have hu_deriv : ∀ t : ℝ, HasDerivAt u ((A t + B t) (u t)) t := fun t ↦ by
        simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
          (hasDerivAt_fundamentalOp hAB_cont t).clm_apply (hasDerivAt_const t v₀)
      have hu_pos : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ C₀ * (‖Q x‖ + ‖x‖) := fun t ht ↦ by
        have heq_t : u t = Gtilde t 0 (Q x) - Gtilde t 0 x := by
          have h1 := DFunLike.congr_fun ((h_const_inv 0).1 t ht) (Q x)
          have h2 := DFunLike.congr_fun ((h_const_inv 0).1 t ht) x
          simp only [u, v₀, ContinuousLinearMap.comp_apply, map_sub, Q,
            fundamentalOpInv_zero hAB_cont, ContinuousLinearMap.id_apply] at h1 h2 ⊢
          rw [h1, h2]
        have hG : ‖Gtilde t 0‖ ≤ C₀ := (hGtilde_norm t 0).trans <|
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
            hC₀_pos.le).trans_eq (mul_one C₀)
        rw [heq_t]
        calc ‖Gtilde t 0 (Q x) - Gtilde t 0 x‖
            ≤ ‖Gtilde t 0‖ * ‖Q x‖ + ‖Gtilde t 0‖ * ‖x‖ :=
              (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
                (ContinuousLinearMap.le_opNorm _ _))
          _ ≤ C₀ * (‖Q x‖ + ‖x‖) := by
              linarith [mul_le_mul_of_nonneg_right hG (norm_nonneg (Q x)),
                mul_le_mul_of_nonneg_right hG (norm_nonneg x)]
      have hu_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C := by
        refine ⟨C₀ * (‖Q x‖ + ‖x‖), fun t ↦ ?_⟩
        by_cases ht : 0 ≤ t
        · exact hu_pos t ht
        · have ht_lt : t < 0 := lt_of_not_ge ht
          have h1 := DFunLike.congr_fun ((h_const_inv 0).2 t ht_lt) (Q x)
          have heq_t : u t = Gtilde t 0 (Q x) := by
            have hsub : (Q - ContinuousLinearMap.id ℝ E) (Q x) = v₀ := by simp [v₀]
            have h0_eq : (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
                ((fundamentalOpInv (fun τ ↦ A τ + B τ) 0).comp
                  (Gtilde 0 0 - ContinuousLinearMap.id ℝ E)) (Q x) = u t := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                fundamentalOpInv_zero hAB_cont, ContinuousLinearMap.id_apply]
              exact congrArg (fundamentalOp (fun τ ↦ A τ + B τ) t) hsub
            exact (h1.trans h0_eq).symm
          have hG : ‖Gtilde t 0‖ ≤ C₀ := (hGtilde_norm t 0).trans <|
            (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_pos.le) (abs_nonneg _)))
              hC₀_pos.le).trans_eq (mul_one C₀)
          rw [heq_t]
          calc ‖Gtilde t 0 (Q x)‖ ≤ ‖Gtilde t 0‖ * ‖Q x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ C₀ * ‖Q x‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
            _ ≤ C₀ * (‖Q x‖ + ‖x‖) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg x)) hC₀_pos.le
      have hu0 := congrFun (hAB_hom_bdd_zero hu_deriv hu_bdd) 0
      simpa [u, v₀, fundamentalOp_zero hAB_cont, sub_eq_zero] using hu0
    have h_Gss_conj : ∀ s : ℝ,
        (fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp (Gtilde s s) =
          Q.comp (fundamentalOpInv (fun τ ↦ A τ + B τ) s) := fun s ↦ by
      have h := congrArg (fun L : E →L[ℝ] E ↦ L.comp (fundamentalOpInv (fun τ ↦ A τ + B τ) s))
        (hQ_conj_const s)
      change (((fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
          ((Gtilde s s).comp (fundamentalOp (fun τ ↦ A τ + B τ) s))).comp
          (fundamentalOpInv (fun τ ↦ A τ + B τ) s)) =
          Q.comp (fundamentalOpInv (fun τ ↦ A τ + B τ) s) at h
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        fundamentalOp_comp_fundamentalOpInv_self hAB_cont s, ContinuousLinearMap.comp_id] at h
      exact h
    have hdAB : HasExpDichotomy (fun t ↦ A t + B t) β (5 * K ^ 2 / 2) Q := by
      refine ⟨hβ_pos, by positivity, hQ_idem, hAB_cont, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
      · have h_eq : (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            (Q.comp (fundamentalOpInv (fun τ ↦ A τ + B τ) s)) = Gtilde t s := by
          rw [(h_const_inv s).1 t hst, h_Gss_conj s]
        rw [h_eq]
        have hexp : Real.exp (-γ * |t - s|) ≤ Real.exp (-β * (t - s)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hst)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ_le_γ)
            (sub_nonneg.mpr hst))
        exact (hGtilde_norm t s).trans
          (mul_le_mul hC₀_le_target hexp (Real.exp_nonneg _) (by positivity))
      · have h_eq : (fundamentalOp (fun τ ↦ A τ + B τ) t).comp
            ((ContinuousLinearMap.id ℝ E - Q).comp
              (fundamentalOpInv (fun τ ↦ A τ + B τ) s)) = -Gtilde t s := by
          have hsub : (fundamentalOpInv (fun τ ↦ A τ + B τ) s).comp
              (Gtilde s s - ContinuousLinearMap.id ℝ E) =
              -(ContinuousLinearMap.id ℝ E - Q).comp
                (fundamentalOpInv (fun τ ↦ A τ + B τ) s) := by
            ext x
            have h_conj := DFunLike.congr_fun (h_Gss_conj s) x
            simp only [ContinuousLinearMap.comp_apply, neg_apply, sub_apply,
              ContinuousLinearMap.id_apply, map_sub] at h_conj ⊢
            rw [h_conj]; abel
          rw [(h_const_inv s).2 t hts, hsub, ContinuousLinearMap.comp_neg, neg_neg]
        rw [h_eq, norm_neg]
        have hexp : Real.exp (-γ * |t - s|) ≤ Real.exp (-β * (s - t)) := by
          rw [abs_of_neg (sub_neg.mpr hts), neg_sub]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ_le_γ)
            (sub_nonneg.mpr hts.le))
        exact (hGtilde_norm t s).trans
          (mul_le_mul hC₀_le_target hexp (Real.exp_nonneg _) (by positivity))
    have hQP_lt : ‖Q - P‖ < 1 := by
      have hQP_eq : Q - P = tail 0 0 := by
        have hG00 : greenKernel A P 0 0 = P := by
          rw [greenKernel_of_le A P le_rfl, fundamentalOp_zero hd.continuous_gen,
            fundamentalOpInv_zero hd.continuous_gen, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_id]
        have h0 := hGtilde_eq 0 0
        rw [hG00] at h0
        exact sub_eq_of_eq_add' h0
      have h_num : 2 * K ^ 2 * δ < α - 2 * K * δ := by
        have h1 : 2 * K ^ 2 * δ < α / 2 := by
          have hmul := mul_lt_mul_of_pos_left hδ (by positivity : (0 : ℝ) < 2 * K ^ 2)
          have hrhs : 2 * K ^ 2 * (α / (4 * K ^ 2)) = α / 2 := by
            have hKne : K ≠ 0 := hd.const_pos.ne'
            field_simp [hKne]
            norm_num
          linarith
        have h2 : 2 * K * δ < α / 2 := by
          have hdiv : α / (2 * K) ≤ α / 2 :=
            div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
          linarith
        linarith
      have h_bound_lt : K * (2 * K * δ / α) / (1 - 2 * K * δ / α) < 1 := by
        have h1_pos : 0 < 1 - 2 * K * δ / α := sub_pos.mpr hr_lt_one
        rw [div_lt_one h1_pos]
        have heq1 : K * (2 * K * δ / α) = (2 * K ^ 2 * δ) / α := by ring
        have heq2 : 1 - 2 * K * δ / α = (α - 2 * K * δ) / α := by field_simp [hα.ne']
        rw [heq1, heq2]
        exact div_lt_div_of_pos_right h_num hα
      rw [hQP_eq]
      exact (htail_unif_bound 0 0).trans_lt h_bound_lt
    exact ⟨Q, hdAB, fun Q' hQ' ↦ (hdAB.proj_unique hQ').symm,
      kato_intertwiner hd.idempotent hQ_idem hQP_lt⟩

/-- **Coppel's roughness theorem** (Section 1 of `arXiv:2509.11069v1`): if `x' = A(t) x` admits an
`(α, K, P)`-exponential dichotomy on `ℝ` and `B : ℝ → E →L[ℝ] E` is continuous with bounded norm
satisfying `δ := ⨆ t, ‖B(t)‖ < α / (4 K^2)`, then there exists a unique projection `Q` such that
`x' = (A(t) + B(t)) x` has an `(α - 2 K δ, 5 K^2 / 2, Q)`-exponential dichotomy. Moreover, `Q` is
conjugate to `P` via a continuous linear equivalence `J : E ≃L[ℝ] E` (so in particular
`ker Q ≃L[ℝ] ker P` via `kerEquiv_of_conj`). -/
theorem roughness_expDichotomy [CompleteSpace E] {A B : ℝ → E →L[ℝ] E} {α K : ℝ}
    {P : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hB_cont : Continuous B)
    (hB_bdd : BddAbove (Set.range fun t ↦ ‖B t‖))
    (hδ : (⨆ t : ℝ, ‖B t‖) < α / (4 * K ^ 2)) :
    ∃ (Q : E →L[ℝ] E),
      HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * (⨆ t : ℝ, ‖B t‖)) (5 * K ^ 2 / 2) Q ∧
      (∀ Q' : E →L[ℝ] E,
        HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * (⨆ t : ℝ, ‖B t‖))
          (5 * K ^ 2 / 2) Q' → Q' = Q) ∧
      ∃ J : E ≃L[ℝ] E, Q = (J : E →L[ℝ] E).comp (P.comp (J.symm : E →L[ℝ] E)) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hδ0 : (⨆ t : ℝ, ‖B t‖) = 0 := by
      have hfn : (fun t ↦ ‖B t‖) = fun _ ↦ 0 := funext fun t ↦ by
        have hBt0 : B t = 0 := Subsingleton.elim _ _
        rw [hBt0, norm_zero]
      rw [hfn, ciSup_const]
    have hβ : 0 < α - 2 * K * (⨆ t : ℝ, ‖B t‖) := by rw [hδ0]; linarith [hd.rate_pos]
    have hK : 0 < 5 * K ^ 2 / 2 := by positivity [hd.const_pos]
    have hd0 : HasExpDichotomy (fun t ↦ A t + B t)
        (α - 2 * K * (⨆ t : ℝ, ‖B t‖)) (5 * K ^ 2 / 2) 0 := by
      refine ⟨hβ, hK, by simp [IsIdempotentElem], hd.continuous_gen.add hB_cont,
        fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
      · have h0 : (fundamentalOp (fun t ↦ A t + B t) t).comp
            ((0 : E →L[ℝ] E).comp (fundamentalOpInv (fun t ↦ A t + B t) s)) = 0 :=
          Subsingleton.elim _ _
        rw [h0, norm_zero]
        exact mul_nonneg hK.le (Real.exp_nonneg _)
      · have h0 : (fundamentalOp (fun t ↦ A t + B t) t).comp
            ((ContinuousLinearMap.id ℝ E - 0).comp
              (fundamentalOpInv (fun t ↦ A t + B t) s)) = 0 :=
          Subsingleton.elim _ _
        rw [h0, norm_zero]
        exact mul_nonneg hK.le (Real.exp_nonneg _)
    refine ⟨0, hd0, fun Q' _ ↦ Subsingleton.elim Q' 0, ContinuousLinearEquiv.refl ℝ E, ?_⟩
    exact Subsingleton.elim _ _
  · exact roughness_of_nontrivial hd hB_cont hB_bdd hδ

end Roughness

/-! ### 4. Planar counterexample to `ker Q = ker P` on `ℝ` -/

section Counterexample

/-- On `EuclideanSpace ℝ (Fin 2)`, the diagonal hyperbolic generator `A = diag(-1, 1)` has a
`(1, 1, P)`-exponential dichotomy with `P(x₀, x₁) = (x₀, 0)` (`ker P = span {e₁}`). Under the
constant bounded perturbation `B(t)(x₀, x₁) = ((1/8) x₁, 0)`, every hypothesis of Coppel's
roughness theorem holds (`‖B(t)‖ = 1/8 < 1/4 = α / (4 K^2)`), yet every dichotomy projection `Q` of
`A + B` satisfies `LinearMap.ker (Q : _ →ₗ[ℝ] _) ≠ LinearMap.ker (P : _ →ₗ[ℝ] _)`. -/
theorem counterexample_roughness_same_ker :
    ∃ (A B : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (α K : ℝ) (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasExpDichotomy A α K P ∧
      Continuous B ∧
      BddAbove (Set.range fun t ↦ ‖B t‖) ∧
      (⨆ t : ℝ, ‖B t‖) < α / (4 * K ^ 2) ∧
      ∀ (α' K' : ℝ) (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        HasExpDichotomy (fun t ↦ A t + B t) α' K' Q →
        LinearMap.ker (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠
          LinearMap.ker (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let π0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(π0.smulRight e0) + π1.smulRight e1
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := π0.smulRight e0
  let B₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 8 : ℝ) • π1).smulRight e0
  have he0_0 : (e0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [e0]
  have he0_1 : (e0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e0]
  have he1_0 : (e1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp [e1]
  have he1_1 : (e1 : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp [e1]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    ext x i
    fin_cases i <;> simp [P, π0, he0_0, he0_1]
  have hA_cont : Continuous (fun _ : ℝ ↦ A₀) := continuous_const
  have hB_cont : Continuous (fun _ : ℝ ↦ B₀) := continuous_const
  have hΦ_A : ∀ t s : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      fundamentalOp (fun _ ↦ A₀) t (fundamentalOpInv (fun _ ↦ A₀) s x) =
        (Real.exp (-(t - s)) * x 0) • e0 + (Real.exp (t - s) * x 1) • e1 := by
    intro t s x
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
      (Real.exp (-(τ - s)) * x 0) • e0 + (Real.exp (τ - s) * x 1) • e1
    have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (A₀ (φ τ)) τ := fun τ ↦ by
      have hd0 : HasDerivAt (fun τ ↦ Real.exp (-(τ - s)) * x 0)
          (-(Real.exp (-(τ - s)) * x 0)) τ := by
        have h := (Real.hasDerivAt_exp (-(τ - s))).comp τ ((hasDerivAt_id τ).sub_const s).neg
        simpa [mul_comm] using h.mul_const (x 0)
      have hd1 : HasDerivAt (fun τ ↦ Real.exp (τ - s) * x 1) (Real.exp (τ - s) * x 1) τ := by
        have h := (Real.hasDerivAt_exp (τ - s)).comp τ ((hasDerivAt_id τ).sub_const s)
        simpa using h.mul_const (x 1)
      refine ((hd0.smul_const e0).add (hd1.smul_const e1)).congr_deriv ?_
      ext i
      fin_cases i <;> simp [φ, A₀, π0, π1, he0_0, he0_1, he1_0, he1_1]
    have hφ_s : φ s = x := by
      ext i
      fin_cases i <;> simp [φ, he0_0, he0_1, he1_0, he1_1]
    have h_eq := eq_fundamentalOp_of_hasDerivAt hA_cont hφ_deriv t s
    rw [hφ_s] at h_eq
    exact h_eq.symm
  have hdA : HasExpDichotomy (fun _ ↦ A₀) 1 1 P := by
    refine ⟨one_pos, one_pos, hP_idem, hA_cont, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
    · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
      intro x
      have h_ev : (fundamentalOp (fun _ ↦ A₀) t).comp
          (P.comp (fundamentalOpInv (fun _ ↦ A₀) s)) x =
          (Real.exp (-(t - s)) * x 0) • e0 := by
        have h0 := hΦ_A 0 s x
        rw [fundamentalOp_zero hA_cont, ContinuousLinearMap.id_apply, zero_sub, neg_neg] at h0
        simp only [ContinuousLinearMap.comp_apply, h0]
        have hP_eval : P ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) =
            (Real.exp s * x 0) • e0 := by
          ext i; fin_cases i <;> simp [P, π0, he0_0, he0_1, he1_0]
        rw [hP_eval]
        have ht0 := hΦ_A t 0 ((Real.exp s * x 0) • e0)
        rw [fundamentalOpInv_zero hA_cont, ContinuousLinearMap.id_apply] at ht0
        rw [ht0]
        ext i
        fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he0_1, mul_one,
            mul_zero, sub_zero, zero_mul, add_zero]
          calc Real.exp (-t) * (Real.exp s * x 0) * e0 0
              = (Real.exp (-t) * Real.exp s) * x 0 * e0 0 := by ring
            _ = Real.exp (-(t - s)) * x 0 * e0 0 := by rw [← Real.exp_add]; congr 2; ring
        · simp [he0_1]
      rw [h_ev, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), one_mul]
      have hx0 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      rw [neg_one_mul]
      exact mul_le_mul_of_nonneg_left hx0 (Real.exp_nonneg _)
    · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
      intro x
      have h_ev : (fundamentalOp (fun _ ↦ A₀) t).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P).comp
            (fundamentalOpInv (fun _ ↦ A₀) s)) x =
          (Real.exp (t - s) * x 1) • e1 := by
        have h0 := hΦ_A 0 s x
        rw [fundamentalOp_zero hA_cont, ContinuousLinearMap.id_apply, zero_sub, neg_neg] at h0
        simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, h0]
        have hQ_eval : ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) -
            P ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) =
            (Real.exp (-s) * x 1) • e1 := by
          ext i; fin_cases i <;> simp [P, π0, he0_0, he1_0, he1_1]
        rw [hQ_eval]
        have ht0 := hΦ_A t 0 ((Real.exp (-s) * x 1) • e1)
        rw [fundamentalOpInv_zero hA_cont, ContinuousLinearMap.id_apply] at ht0
        rw [ht0]
        ext i
        fin_cases i
        · simp [he1_0]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1_0, he1_1, mul_zero,
            mul_one, sub_zero, zero_mul, zero_add]
          calc Real.exp t * (Real.exp (-s) * x 1) * e1 1
              = (Real.exp t * Real.exp (-s)) * x 1 * e1 1 := by ring
            _ = Real.exp (t - s) * x 1 * e1 1 := by rw [← Real.exp_add, sub_eq_add_neg]
      rw [h_ev, norm_smul, he1_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), one_mul]
      have hx1 : |x 1| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
      rw [neg_one_mul, neg_sub]
      exact mul_le_mul_of_nonneg_left hx1 (Real.exp_nonneg _)
  have hB_norm_le : ‖B₀‖ ≤ 1 / 8 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
    intro x
    have h_ev : B₀ x = ((1 / 8 : ℝ) * x 1) • e0 := rfl
    have hx1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    rw [h_ev, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left hx1 (by norm_num)
  have hB_bdd : BddAbove (Set.range fun _ : ℝ ↦ ‖B₀‖) :=
    ⟨‖B₀‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hδ_lt : (⨆ _ : ℝ, ‖B₀‖) < 1 / (4 * (1 : ℝ) ^ 2) := by
    have hsup : (⨆ _ : ℝ, ‖B₀‖) = ‖B₀‖ := ciSup_const
    rw [hsup]
    linarith
  refine ⟨fun _ ↦ A₀, fun _ ↦ B₀, 1, 1, P, hdA, hB_cont, hB_bdd, hδ_lt, ?_⟩
  intro α' K' Q hdQ hker
  have he1_kerP :
      e1 ∈ LinearMap.ker (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    change P e1 = 0
    ext i; fin_cases i <;> simp [P, π0, he1_0]
  have he1_kerQ : Q e1 = 0 := by
    have hmem :
        e1 ∈ LinearMap.ker (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [hker]; exact he1_kerP
    exact hmem
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ((1 / 16 : ℝ) * (Real.exp t - Real.exp (-t))) • e0 + (Real.exp t) • e1
  have hu_deriv : ∀ t : ℝ, HasDerivAt u ((A₀ + B₀) (u t)) t := fun t ↦ by
    have hd0 : HasDerivAt (fun t ↦ (1 / 16 : ℝ) * (Real.exp t - Real.exp (-t)))
        ((1 / 16 : ℝ) * (Real.exp t + Real.exp (-t))) t := by
      have h1 := Real.hasDerivAt_exp t
      have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      simpa [sub_neg_eq_add] using (h1.sub h2).const_mul (1 / 16 : ℝ)
    have hd1 : HasDerivAt (fun t ↦ Real.exp t) (Real.exp t) t := Real.hasDerivAt_exp t
    refine ((hd0.smul_const e0).add (hd1.smul_const e1)).congr_deriv ?_
    ext i
    have hπ0 : π0 (u t) = (1 / 16 : ℝ) * (Real.exp t - Real.exp (-t)) := by
      simp [π0, u, he0_0, he1_0]
    have hπ1 : π1 (u t) = Real.exp t := by
      simp [π1, u, he0_1, he1_1]
    have hAB_eval : (A₀ + B₀) (u t) =
        (-π0 (u t) + (1 / 8 : ℝ) * π1 (u t)) • e0 + (π1 (u t)) • e1 := by
      ext j
      fin_cases j <;> simp [A₀, B₀, he0_0, he0_1, he1_0, he1_1]
    rw [hAB_eval, hπ0, hπ1]
    fin_cases i
    · change (((1 / 16 : ℝ) * (Real.exp t + Real.exp (-t))) • e0 + Real.exp t • e1) 0 =
          ((-((1 / 16 : ℝ) * (Real.exp t - Real.exp (-t))) + (1 / 8 : ℝ) * Real.exp t) • e0 +
            Real.exp t • e1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he1_0]
      ring
    · change (((1 / 16 : ℝ) * (Real.exp t + Real.exp (-t))) • e0 + Real.exp t • e1) 1 =
          ((-((1 / 16 : ℝ) * (Real.exp t - Real.exp (-t))) + (1 / 8 : ℝ) * Real.exp t) • e0 +
            Real.exp t • e1) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_1, he1_1]
      ring
  have hu_0 : u 0 = e1 := by
    ext i; fin_cases i <;> simp [u, he1_0, he1_1]
  have hAB_cont0 : Continuous (fun _ : ℝ ↦ A₀ + B₀) := continuous_const
  have hu_eq : ∀ t : ℝ, u t = fundamentalOp (fun _ ↦ A₀ + B₀) t e1 := fun t ↦ by
    have h := eq_fundamentalOp_of_hasDerivAt hAB_cont0 hu_deriv t 0
    rw [hu_0, fundamentalOpInv_zero hAB_cont0] at h
    exact h
  have h_upper : ∀ t : ℝ, t < 0 →
      (1 / 16 : ℝ) * (Real.exp (-t) - Real.exp t) ≤ K' * Real.exp (α' * t) := fun t ht ↦ by
    have h_op : u t = (fundamentalOp (fun _ ↦ A₀ + B₀) t).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - Q).comp
          (fundamentalOpInv (fun _ ↦ A₀ + B₀) 0)) e1 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        fundamentalOpInv_zero hAB_cont0, ContinuousLinearMap.id_apply, sub_apply,
        ContinuousLinearMap.id_apply, he1_kerQ, sub_zero, hu_eq t]
    have hbd := hdQ.norm_unstable_lt_le ht
    have hnorm_u : ‖u t‖ ≤ K' * Real.exp (α' * t) := by
      rw [h_op]
      calc ‖(fundamentalOp (fun _ ↦ A₀ + B₀) t).comp
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - Q).comp
                (fundamentalOpInv (fun _ ↦ A₀ + B₀) 0)) e1‖
          ≤ ‖(fundamentalOp (fun _ ↦ A₀ + B₀) t).comp
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - Q).comp
                (fundamentalOpInv (fun _ ↦ A₀ + B₀) 0))‖ * ‖e1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K' * Real.exp (-α' * (0 - t))) * 1 :=
            mul_le_mul hbd (le_of_eq he1_norm) (norm_nonneg _)
              (mul_nonneg hdQ.const_pos.le (Real.exp_nonneg _))
        _ = K' * Real.exp (α' * t) := by
            rw [zero_sub, mul_neg, mul_one]; congr 2; ring
    have hcoord0 : (1 / 16 : ℝ) * (Real.exp (-t) - Real.exp t) ≤ ‖u t‖ := by
      have h0 : |u t 0| ≤ ‖u t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u t) 0
      have hut0 : u t 0 = (1 / 16 : ℝ) * (Real.exp t - Real.exp (-t)) := by
        simp [u, he0_0, he1_0]
      have hneg_pos : 0 ≤ (1 / 16 : ℝ) * (Real.exp (-t) - Real.exp t) := by
        have : Real.exp t ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
        linarith
      calc (1 / 16 : ℝ) * (Real.exp (-t) - Real.exp t)
          = |u t 0| := by
            rw [hut0, show (1 / 16 : ℝ) * (Real.exp t - Real.exp (-t)) =
              -((1 / 16 : ℝ) * (Real.exp (-t) - Real.exp t)) by ring, abs_neg,
              abs_of_nonneg hneg_pos]
        _ ≤ ‖u t‖ := h0
    exact hcoord0.trans hnorm_u
  have h_lim_rhs : Tendsto (fun s : ℝ ↦ K' * Real.exp (α' * (-s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ α' * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hdQ.rate_pos tendsto_id
    simpa only [Function.comp_def, mul_neg, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K'
  have h_lim_lhs : Tendsto (fun s : ℝ ↦ (1 / 16 : ℝ) * (Real.exp s - Real.exp (-s)))
      atTop atTop := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp s - Real.exp (-s)) atTop atTop := by
      have ht : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero
      have he : Tendsto (fun s : ℝ ↦ Real.exp s + (-Real.exp (-s))) atTop atTop :=
        Filter.Tendsto.atTop_add Real.tendsto_exp_atTop ht.neg
      simpa only [sub_eq_add_neg] using he
    exact h1.const_mul_atTop (by norm_num)
  obtain ⟨s, hs⟩ := (((h_lim_lhs.eventually_gt_atTop 1).and
    (h_lim_rhs.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).and
    (Ioi_mem_atTop (0 : ℝ))).exists
  have h_ctr := h_upper (-s) (by linarith [hs.2])
  rw [neg_neg] at h_ctr
  linarith [hs.1.1, hs.1.2]

end Counterexample

end Papers.arxiv_2509_11069
