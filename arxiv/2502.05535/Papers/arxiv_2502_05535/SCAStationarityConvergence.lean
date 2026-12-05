module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.SCAStationarityNLP
public import PaperLib.Optimization.SuccessiveConvex.InnerApproxKKT

import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# KKT Stationary-Point Convergence for RSMA Rate-Matching SCA

This module establishes the Karush–Kuhn–Tucker (KKT) stationary-point convergence theorems for
the successive convex approximation (SCA) algorithm applied to the rate-splitting multiple access
(RSMA) rate-matching problem (`Remark 4`, Marks and Wright 1978), building on the nonlinear
programming formulations and surrogate regularity properties in `SCAStationarityNLP`:

1. **Active-constraint KKT transfer and active derivative identities**:
   proves the active-constraint KKT transfer theorem (`isKKTPoint_of_innerApprox_active`) and
   exact tightness at active second-order cone rate constraints
   (`socRate_eq_log_of_socRateCon_eq_zero`).
2. **Subsequential limit optimality and KKT convergence (`Remark 4`)**:
   proves closedness of the `P₄` feasible set along SCA subsequences
   (`isFeasibleP4Vars_of_tendsto_scaSeq`), limit subproblem optimality
   (`isFeasibleP5_and_isMinOn_of_scaSeq`), KKT stationarity for the limit subproblem `P₅(xStar)`
   (`exists_isKKTPoint_p5Limit_of_scaSeq`), KKT stationary-point convergence for both `p4ClearedNLP`
   and `p4FracNLP` (`exists_isKKTPoint_p4Cleared_of_subseq`, `exists_isKKTPoint_p4Frac_of_subseq`),
   and Bolzano–Weierstrass cluster-point extraction (`exists_subseq_isFeasibleP4Vars_of_scaSeq`,
   `exists_cluster_isKKTPoint_p4Frac_of_scaSeq`).
3. **Positive-rate SINR positivity and KKT corollaries**:
   derives strict positivity of common and private SINR slacks from strictly positive common
   or private rates (`commonSinrSlack_pos_of_pos_commonShare`,
   `privSinrSlack_pos_of_pos_privRateSlack`) and the resulting positive-rate KKT convergence
   corollary (`exists_isKKTPoint_p4Frac_of_pos_rates_of_subseq`).
4. **Accumulation-point KKT convergence (`MapClusterPt`)**:
   proves Marks–Wright KKT convergence directly for every `MapClusterPt` accumulation point of an
   SCA iterate sequence (`exists_isKKTPoint_p4Frac_of_mapClusterPt`,
   `exists_isKKTPoint_p4Frac_of_pos_rates_of_mapClusterPt`).
5. **Concrete non-degenerate KKT witness**:
   constructs a strictly positive-rate, positive-SINR stationary-point witness
   (`exists_scaSeq_isKKTPoint_p4Frac_witness`).

## Main declarations

* `Papers.arxiv_2502_05535.isKKTPoint_of_innerApprox_active`,
  `Papers.arxiv_2502_05535.socRate_eq_log_of_socRateCon_eq_zero`:
  active-constraint KKT transfer and active SOC rate exactness.
* `Papers.arxiv_2502_05535.isFeasibleP4Vars_of_tendsto_scaSeq`,
  `Papers.arxiv_2502_05535.isFeasibleP5_and_isMinOn_of_scaSeq`,
  `Papers.arxiv_2502_05535.exists_isKKTPoint_p5Limit_of_scaSeq`,
  `Papers.arxiv_2502_05535.exists_isKKTPoint_p4Cleared_of_subseq`,
  `Papers.arxiv_2502_05535.exists_isKKTPoint_p4Frac_of_subseq`,
  `Papers.arxiv_2502_05535.exists_subseq_isFeasibleP4Vars_of_scaSeq`,
  `Papers.arxiv_2502_05535.exists_cluster_isKKTPoint_p4Frac_of_scaSeq`:
  subsequential KKT stationary-point convergence theorems.
* `Papers.arxiv_2502_05535.commonSinrSlack_pos_of_pos_commonShare`,
  `Papers.arxiv_2502_05535.privSinrSlack_pos_of_pos_privRateSlack`,
  `Papers.arxiv_2502_05535.exists_isKKTPoint_p4Frac_of_pos_rates_of_subseq`:
  positive-rate SINR-positivity lemmas and positive-rate KKT convergence corollary.
* `Papers.arxiv_2502_05535.exists_isKKTPoint_p4Frac_of_mapClusterPt`,
  `Papers.arxiv_2502_05535.exists_isKKTPoint_p4Frac_of_pos_rates_of_mapClusterPt`:
  `MapClusterPt` accumulation-point KKT convergence theorems.
* `Papers.arxiv_2502_05535.exists_scaSeq_isKKTPoint_p4Frac_witness`:
  concrete positive-rate KKT stationary-point witness.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section III):

* `Eq. (23)`, `Eq. (25)`–`(32)`, and `Remark 4` (`\textbf{(Convergence analysis)}`,
  lines 902–906): `isFeasibleP5_and_isMinOn_of_scaSeq`, `exists_isKKTPoint_p5Limit_of_scaSeq`,
  `exists_isKKTPoint_p4Cleared_of_subseq`, `exists_isKKTPoint_p4Frac_of_subseq`,
  `exists_cluster_isKKTPoint_p4Frac_of_scaSeq`,
  `exists_isKKTPoint_p4Frac_of_pos_rates_of_subseq`,
  `exists_isKKTPoint_p4Frac_of_mapClusterPt`,
  `exists_isKKTPoint_p4Frac_of_pos_rates_of_mapClusterPt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_05535

open Filter Optimization
open scoped Topology InnerProductSpace BigOperators ComplexOrder

private lemma blm_commonPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖x.precoder.common‖ ^ 2 ≤ ‖x.precoder‖ ^ 2 := by
      rw [RSMAPrecoder.norm_sq_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2)⟩

private lemma blm_privPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.priv k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖x.precoder.priv k‖ ^ 2 ≤ ‖x.precoder‖ ^ 2 := by
      rw [RSMAPrecoder.norm_sq_eq]
      have hle : ‖x.precoder.priv k‖ ^ 2 ≤ ∑ j : κ, ‖x.precoder.priv j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : κ ↦ ‖x.precoder.priv j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith [sq_nonneg ‖x.precoder.common‖]
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2)⟩

private lemma blm_commonShare {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.commonShare k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_commonShare_le x k⟩

private lemma blm_privRateSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.privRateSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_privRateSlack_le x k⟩

private lemma blm_commonSinrSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.commonSinrSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_commonSinrSlack_le x k⟩

private lemma blm_privSinrSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.privSinrSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_privSinrSlack_le x k⟩

private lemma continuous_finset_sum_real {E α : Type*} [TopologicalSpace E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Active-Constraint KKT Transfer and Active Derivative Identities -/

/-- Active-constraint KKT transfer: if `subP` and `P` share the same objective, `x` is feasible
for `P` and a KKT point of `subP` with multipliers `lamSub`, and on every active constraint
`subP.ineqCon j x = 0` we have `P.ineqCon j x = 0`, `0 ≤ c j`, and
`fderiv ℝ (subP.ineqCon j) x = c j • fderiv ℝ (P.ineqCon j) x`, then `x` is a KKT point of `P`
with multipliers `fun j ↦ if subP.ineqCon j x = 0 then c j * lamSub j else 0`. -/
theorem isKKTPoint_of_innerApprox_active {E ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    {P subP : NonlinearProgram E Empty ιIneq} {x : E} {lamSub c : ιIneq → ℝ}
    [DecidablePred (fun j : ιIneq ↦ subP.ineqCon j x = 0)]
    (hkkt : subP.IsKKTPoint x isEmptyElim lamSub)
    (hfeas : P.IsFeasible x)
    (hobj : subP.obj = P.obj)
    (hact_val : ∀ j, subP.ineqCon j x = 0 → P.ineqCon j x = 0)
    (hc_nonneg : ∀ j, subP.ineqCon j x = 0 → 0 ≤ c j)
    (hact_deriv : ∀ j, subP.ineqCon j x = 0 →
      fderiv ℝ (subP.ineqCon j) x = c j • fderiv ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x isEmptyElim (fun j ↦ if subP.ineqCon j x = 0 then c j * lamSub j else 0) := by
  have hkkt' := (NonlinearProgram.isKKTPoint_iff subP x isEmptyElim lamSub).mp hkkt
  rcases hkkt' with ⟨_, hlam_nonneg, _, hstat⟩
  refine (NonlinearProgram.isKKTPoint_iff P x isEmptyElim _).mpr ⟨hfeas, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · split_ifs with hj
    · exact mul_nonneg (hc_nonneg j hj) (hlam_nonneg j)
    · exact le_rfl
  · split_ifs with hj
    · rw [hact_val j hj, mul_zero]
    · exact zero_mul _
  · have hsum :
        (∑ j : ιIneq,
          (if subP.ineqCon j x = 0 then c j * lamSub j else 0) • fderiv ℝ (P.ineqCon j) x) =
          ∑ j : ιIneq, lamSub j • fderiv ℝ (subP.ineqCon j) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : subP.ineqCon j x = 0
      · simp only [hj, ↓reduceIte]
        rw [mul_comm (c j) (lamSub j), mul_smul, hact_deriv j hj]
      · have hnot : j ∉ subP.activeSet x := hj
        simp only [hj, ↓reduceIte, hkkt.lam_eq_zero_of_not_mem_activeSet hnot, zero_smul]
    rw [← hobj, hsum]
    exact hstat

/-- Exactness of the logarithmic rate at an active SOC rate constraint: if `0 < a₀` and
`socRateCon a₀ a₀ rStar = 0`, then `rStar = Real.log (1 + a₀)`. -/
theorem socRate_eq_log_of_socRateCon_eq_zero {a₀ rStar : ℝ} (ha₀ : 0 < a₀)
    (hzero : socRateCon a₀ a₀ rStar = 0) :
    rStar = Real.log (1 + a₀) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [socRateCon_def, div_eq_zero_iff] at hzero
  have hnum :
      a₀ + socV a₀ - rStar -
        ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a₀ - socV a₀ + rStar] : Fin 2 → ℝ)‖ = 0 :=
    hzero.resolve_right hlog2.ne'
  have hnorm :
      ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a₀ - socV a₀ + rStar] : Fin 2 → ℝ)‖ =
        a₀ + socV a₀ - rStar := by
    linarith
  have hsq :
      ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a₀ - socV a₀ + rStar] : Fin 2 → ℝ)‖ ^ 2 =
        (a₀ + socV a₀ - rStar) ^ 2 :=
    congr_arg (· ^ 2) hnorm
  have hu_nonneg : 0 ≤ socU a₀ := by
    rw [socU_def]
    positivity
  rw [PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hu_nonneg] at hsq
  have hmul : socU a₀ = a₀ * (socV a₀ - rStar) := by linarith
  rw [socU_def, socV_def] at hmul
  have ha_cancel : a₀ * (a₀ / (1 + a₀)) = a₀ * (Real.log (1 + a₀) + a₀ / (1 + a₀) - rStar) := by
    calc
      a₀ * (a₀ / (1 + a₀)) = a₀ ^ 2 / (1 + a₀) := by ring
      _ = a₀ * (Real.log (1 + a₀) + a₀ / (1 + a₀) - rStar) := hmul
  have hcancel := mul_left_cancel₀ ha₀.ne' ha_cancel
  linarith

private lemma fderiv_div_sub_eq_smul_of_active {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N D a : E → ℝ} {xStar : E}
    (hN : DifferentiableAt ℝ N xStar) (hD : DifferentiableAt ℝ D xStar)
    (ha : DifferentiableAt ℝ a xStar)
    (ha₀ : 0 < a xStar) (hD₀ : 0 < D xStar)
    (hact : N xStar / a xStar - D xStar = 0) :
    (N xStar / D xStar - a xStar = 0) ∧
      fderiv ℝ (fun x : E ↦ N x / a x - D x) xStar =
        (D xStar / a xStar) • fderiv ℝ (fun x : E ↦ N x / D x - a x) xStar := by
  have hN_eq : N xStar = D xStar * a xStar := (div_eq_iff ha₀.ne').mp (sub_eq_zero.mp hact)
  refine ⟨by rw [hN_eq, mul_div_cancel_left₀ _ hD₀.ne', sub_self], ?_⟩
  have hinv_a := (hasDerivAt_inv ha₀.ne').comp_hasFDerivAt xStar ha.hasFDerivAt
  have h1 : HasFDerivAt (fun x : E ↦ N x / a x - D x)
      ((N xStar • (-(a xStar ^ 2)⁻¹ • fderiv ℝ a xStar) + (a xStar)⁻¹ • fderiv ℝ N xStar) -
        fderiv ℝ D xStar) xStar :=
    ((hN.hasFDerivAt.mul hinv_a).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).sub hD.hasFDerivAt
  have hinv_D := (hasDerivAt_inv hD₀.ne').comp_hasFDerivAt xStar hD.hasFDerivAt
  have h2 : HasFDerivAt (fun x : E ↦ N x / D x - a x)
      ((N xStar • (-(D xStar ^ 2)⁻¹ • fderiv ℝ D xStar) + (D xStar)⁻¹ • fderiv ℝ N xStar) -
        fderiv ℝ a xStar) xStar :=
    ((hN.hasFDerivAt.mul hinv_D).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).sub ha.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hN_eq]
  have ha_ne : a xStar ≠ 0 := ha₀.ne'
  have hD_ne : D xStar ≠ 0 := hD₀.ne'
  field_simp
  ring

/-! ### Subsequential Limit Optimality and KKT Stationary-Point Convergence (`Remark 4`) -/

/-- Any cluster point `xStar` of a convergent subsequence `x ∘ φ → xStar` of `IsOptimalP5` iterates
initialized from a positive-SINR `P₄`-feasible point is feasible for `P₄` whenever `0 < σnSq`. -/
theorem isFeasibleP4Vars_of_tendsto_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {rTarget : κ → ℝ} {η : ℝ}
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar := by
  have hxφ : ∀ n : ℕ, IsFeasibleP4Vars hHat δfb δce σnSq Pt (x (φ n)) := fun n ↦
    scaSeq_isFeasibleP4Vars hσ hinit hcomm0 hpriv0 hstep (φ n)
  have hshare : ∀ k : κ, 0 ≤ xStar.commonShare k := fun k ↦
    ge_of_tendsto' ((blm_commonShare k).continuous.continuousAt.tendsto.comp hφ_lim)
      fun n ↦ (hxφ n).1 k
  have hpow : ∀ m : ι, perFeedPower xStar.precoder m ≤ Pt / Fintype.card ι := fun m ↦
    le_of_tendsto'
      ((differentiableAt_perFeedPower m xStar).continuousAt.tendsto.comp hφ_lim)
      fun n ↦ (hxφ n).2.1 m
  have hcomm_nn : ∀ k : κ, 0 ≤ xStar.commonSinrSlack k := fun k ↦
    ge_of_tendsto' ((blm_commonSinrSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      fun n ↦ ((hxφ n).2.2.1 k).1
  have hpriv_nn : ∀ k : κ, 0 ≤ xStar.privSinrSlack k := fun k ↦
    ge_of_tendsto' ((blm_privSinrSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      fun n ↦ ((hxφ n).2.2.1 k).2.1
  have hrate_nn : ∀ k : κ, 0 ≤ xStar.privRateSlack k := fun k ↦
    ge_of_tendsto' ((blm_privRateSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      fun n ↦ ((hxφ n).2.2.1 k).2.2
  have hcommRate : ∀ k : κ, ∑ j : κ, xStar.commonShare j ≤
      Real.logb 2 (1 + xStar.commonSinrSlack k) := fun k ↦ by
    have h1a : 0 < 1 + xStar.commonSinrSlack k := by linarith [hcomm_nn k]
    have hlim_c : Tendsto (fun n : ℕ ↦ ∑ j : κ, (x (φ n)).commonShare j) atTop
        (𝓝 (∑ j : κ, xStar.commonShare j)) :=
      (continuous_finset_sum_real Finset.univ _ fun j _ ↦
        (blm_commonShare j).continuous).continuousAt.tendsto.comp hφ_lim
    have hc : ContinuousAt (fun z : SCAVariables ι κ ↦
        Real.log (1 + z.commonSinrSlack k) / Real.log 2) xStar :=
      ((Real.continuousAt_log h1a.ne').comp (x := xStar)
        (continuousAt_const.add (blm_commonSinrSlack k).continuous.continuousAt :
          ContinuousAt (fun z : SCAVariables ι κ ↦ 1 + z.commonSinrSlack k) xStar)).div_const _
    have hlim_log : Tendsto (fun n : ℕ ↦ Real.logb 2 (1 + (x (φ n)).commonSinrSlack k)) atTop
        (𝓝 (Real.logb 2 (1 + xStar.commonSinrSlack k))) := by
      change Tendsto (fun n : ℕ ↦ Real.log (1 + (x (φ n)).commonSinrSlack k) / Real.log 2)
        atTop (𝓝 (Real.log (1 + xStar.commonSinrSlack k) / Real.log 2))
      exact hc.tendsto.comp hφ_lim
    exact le_of_tendsto_of_tendsto' hlim_c hlim_log fun n ↦ (hxφ n).2.2.2.1 k
  have hcommSinr : ∀ k : κ, xStar.commonSinrSlack k ≤
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) xStar.precoder.common /
        (commonInterference (hHat k) δfb δce xStar.precoder + σnSq) := fun k ↦ by
    have hden : 0 < commonInterference (hHat k) δfb δce xStar.precoder + σnSq := by
      linarith [commonInterference_nonneg (hHat k) δfb δce xStar.precoder]
    have hnum : ContinuousAt (fun z : SCAVariables ι κ ↦
        quadForm (effectiveFeedbackMatrix (hHat k) δfb) z.precoder.common) xStar :=
      ContinuousAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
        (differentiableAt_quadForm _ _).continuousAt blm_commonPrecoder.continuous.continuousAt
    have hden_c : ContinuousAt (fun z : SCAVariables ι κ ↦
        commonInterference (hHat k) δfb δce z.precoder + σnSq) xStar :=
      (differentiableAt_commonInterference _ _ _ xStar).continuousAt.add continuousAt_const
    have hc_rhs : ContinuousAt (fun z : SCAVariables ι κ ↦
        quadForm (effectiveFeedbackMatrix (hHat k) δfb) z.precoder.common /
          (commonInterference (hHat k) δfb δce z.precoder + σnSq)) xStar :=
      hnum.div hden_c hden.ne'
    exact le_of_tendsto_of_tendsto'
      ((blm_commonSinrSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      (hc_rhs.tendsto.comp hφ_lim) fun n ↦ (hxφ n).2.2.2.2.1 k
  have hprivRate : ∀ k : κ, xStar.privRateSlack k ≤
      Real.logb 2 (1 + xStar.privSinrSlack k) := fun k ↦ by
    have h1b : 0 < 1 + xStar.privSinrSlack k := by linarith [hpriv_nn k]
    have hc : ContinuousAt (fun z : SCAVariables ι κ ↦
        Real.log (1 + z.privSinrSlack k) / Real.log 2) xStar :=
      ((Real.continuousAt_log h1b.ne').comp (x := xStar)
        (continuousAt_const.add (blm_privSinrSlack k).continuous.continuousAt :
          ContinuousAt (fun z : SCAVariables ι κ ↦ 1 + z.privSinrSlack k) xStar)).div_const _
    have hlim_log : Tendsto (fun n : ℕ ↦ Real.logb 2 (1 + (x (φ n)).privSinrSlack k)) atTop
        (𝓝 (Real.logb 2 (1 + xStar.privSinrSlack k))) := by
      change Tendsto (fun n : ℕ ↦ Real.log (1 + (x (φ n)).privSinrSlack k) / Real.log 2)
        atTop (𝓝 (Real.log (1 + xStar.privSinrSlack k) / Real.log 2))
      exact hc.tendsto.comp hφ_lim
    exact le_of_tendsto_of_tendsto'
      ((blm_privRateSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      hlim_log fun n ↦ (hxφ n).2.2.2.2.2.1 k
  have hprivSinr : ∀ k : κ, xStar.privSinrSlack k ≤
      quadForm (effectiveFeedbackMatrix (hHat k) δfb) (xStar.precoder.priv k) /
        (privateInterference (hHat k) δfb δce k xStar.precoder + σnSq) := fun k ↦ by
    have hden : 0 < privateInterference (hHat k) δfb δce k xStar.precoder + σnSq := by
      linarith [privateInterference_nonneg (hHat k) δfb δce k xStar.precoder]
    have hnum : ContinuousAt (fun z : SCAVariables ι κ ↦
        quadForm (effectiveFeedbackMatrix (hHat k) δfb) (z.precoder.priv k)) xStar :=
      ContinuousAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
        (differentiableAt_quadForm _ _).continuousAt
        (blm_privPrecoder k).continuous.continuousAt
    have hden_c : ContinuousAt (fun z : SCAVariables ι κ ↦
        privateInterference (hHat k) δfb δce k z.precoder + σnSq) xStar :=
      (differentiableAt_privateInterference _ _ _ _ xStar).continuousAt.add continuousAt_const
    have hc_rhs : ContinuousAt (fun z : SCAVariables ι κ ↦
        quadForm (effectiveFeedbackMatrix (hHat k) δfb) (z.precoder.priv k) /
          (privateInterference (hHat k) δfb δce k z.precoder + σnSq)) xStar :=
      hnum.div hden_c hden.ne'
    exact le_of_tendsto_of_tendsto'
      ((blm_privSinrSlack k).continuous.continuousAt.tendsto.comp hφ_lim)
      (hc_rhs.tendsto.comp hφ_lim) fun n ↦ (hxφ n).2.2.2.2.2.2 k
  exact (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt xStar).mpr
    ⟨hshare, hpow, fun k ↦ ⟨hcomm_nn k, hpriv_nn k, hrate_nn k⟩,
      hcommRate, hcommSinr, hprivRate, hprivSinr⟩

/-- Subsequential limit optimality (`Marks and Wright 1978, Lemma 1`): any cluster point `xStar`
with strictly positive common and private SINR slacks of a sequence of `IsOptimalP5` iterates
is feasible for `P₅(xStar)` and globally minimizes `scaObjective rTarget η` over
`feasibleSetP5 ... xStar` when `0 < σnSq` and `0 < Pt`. -/
theorem isFeasibleP5_and_isMinOn_of_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ}
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcomm_star : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv_star : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    IsFeasibleP5 hHat δfb δce σnSq Pt xStar xStar ∧
      IsMinOn (scaObjective rTarget η) (feasibleSetP5 hHat δfb δce σnSq Pt xStar) xStar := by
  have hf_cont : Continuous (scaObjective (ι := ι) rTarget η) :=
    continuous_iff_continuousAt.mpr fun z ↦ (differentiableAt_scaObjective rTarget η z).continuousAt
  have hx4 : IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar :=
    isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hφ_lim
  obtain ⟨xSl, hxSl⟩ := exists_isStrictFeasibleP5_of_pos_sinr hHat δfb δce hσ hPt hx4
    hcomm_star hpriv_star
  have hSlater : ∃ xSl : SCAVariables ι κ,
      ∀ j : P4IneqIdx ι κ, 0 < p5Surrogate hHat δfb δce σnSq Pt j xStar xSl :=
    ⟨xSl, (forall_pos_p5Surrogate_iff_isStrictFeasibleP5 hHat δfb δce σnSq Pt xStar xSl).mpr hxSl⟩
  have hres := NonlinearProgram.isMinOn_of_innerApprox_subseq
    (hHat := p5Surrogate hHat δfb δce σnSq Pt)
    hf_cont hφ_mono hφ_lim
    (scaSeq_antitone_objective hσ hinit hcomm0 hpriv0 hstep)
    (fun n z hz ↦ (hstep n).2 z
      ((forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt (x n) z).mp hz))
    (fun n j ↦ (forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt (x n) (x n)).mpr
      (scaSeq_isFeasibleP5_self hσ hinit hcomm0 hpriv0 hstep n) j)
    (continuousAt_joint_p5Surrogate hHat δfb δce σnSq Pt hcomm_star hpriv_star)
    (continuousAt_anchor_p5Surrogate hHat δfb δce σnSq Pt hcomm_star hpriv_star)
    (concaveOn_p5Surrogate hHat δfb δce σnSq Pt xStar)
    hSlater
  refine ⟨(forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt xStar xStar).mp hres.1,
    fun z hz ↦ hres.2
      ((forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt xStar z).mpr hz)⟩

/-- KKT stationarity for the limit convex SCA subproblem `p5SurrogateNLP ... xStar` at any
cluster point `xStar` with strictly positive SINR slacks whenever `0 < σnSq`, `0 < Pt`, and
`0 ≤ η ≤ 1`. -/
theorem exists_isKKTPoint_p5Limit_of_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcomm_star : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv_star : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    ∃ lam : P4IneqIdx ι κ → ℝ,
      (p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η xStar).IsKKTPoint xStar isEmptyElim lam := by
  have hx4 : IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar :=
    isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hφ_lim
  obtain ⟨xSl, hxSl⟩ := exists_isStrictFeasibleP5_of_pos_sinr hHat δfb δce hσ hPt hx4
    hcomm_star hpriv_star
  exact NonlinearProgram.exists_isKKTPoint_of_innerApprox_subseq
    (p5SurrogateNLP hHat δfb δce σnSq Pt rTarget η xStar)
    (hHat := p5Surrogate hHat δfb δce σnSq Pt) (c := fun _ ↦ 1)
    (convexOn_scaObjective rTarget hη0 hη1)
    (differentiableAt_scaObjective rTarget η xStar)
    hφ_mono hφ_lim
    (scaSeq_antitone_objective hσ hinit hcomm0 hpriv0 hstep)
    (fun n z hz ↦ (hstep n).2 z
      ((forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt (x n) z).mp hz))
    (fun n j ↦ (forall_nonneg_p5Surrogate_iff_isFeasibleP5 hHat δfb δce σnSq Pt (x n) (x n)).mpr
      (scaSeq_isFeasibleP5_self hσ hinit hcomm0 hpriv0 hstep n) j)
    (continuousAt_joint_p5Surrogate hHat δfb δce σnSq Pt hcomm_star hpriv_star)
    (continuousAt_anchor_p5Surrogate hHat δfb δce σnSq Pt hcomm_star hpriv_star)
    (concaveOn_p5Surrogate hHat δfb δce σnSq Pt xStar)
    (differentiableAt_p5Surrogate hHat δfb δce σnSq Pt hcomm_star hpriv_star)
    ⟨xSl, (forall_pos_p5Surrogate_iff_isStrictFeasibleP5 hHat δfb δce σnSq Pt xStar xSl).mpr hxSl⟩
    (fun _ ↦ rfl)
    (fun _ ↦ zero_le_one)
    (fun _ ↦ (one_smul _ _).symm)

/-- **SCA KKT stationary-point convergence for the cleared-denominator problem `P₄`** (`Eq. (25)` /
`Eq. (28)`, `Remark 4`, Marks and Wright 1978): any cluster point `xStar` with strictly positive
SINR slacks of a sequence of `IsOptimalP5` iterates is `P₄`-feasible and a KKT stationary point of
`p4ClearedNLP` whenever `0 < σnSq`, `0 < Pt`, and `0 ≤ η ≤ 1`. -/
theorem exists_isKKTPoint_p4Cleared_of_subseq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcomm_star : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv_star : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      ∃ lam : P4IneqIdx ι κ → ℝ,
        (p4ClearedNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  classical
  have hx4 : IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar :=
    isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hφ_lim
  obtain ⟨lamSub, hkktSub⟩ := exists_isKKTPoint_p5Limit_of_scaSeq hσ hPt hη0 hη1 hinit hcomm0
    hpriv0 hstep hφ_mono hφ_lim hcomm_star hpriv_star
  let c : P4IneqIdx ι κ → ℝ := fun j ↦ match j with
    | .commonRate k => 2 * (1 + xStar.commonSinrSlack k) / (xStar.commonSinrSlack k + 2)
    | .privRate k => 2 * (1 + xStar.privSinrSlack k) / (xStar.privSinrSlack k + 2)
    | _ => 1
  have hfeas : (p4ClearedNLP hHat δfb δce σnSq Pt rTarget η).IsFeasible xStar :=
    (p4ClearedNLP_isFeasible_iff_isFeasibleP4Vars hσ rTarget η hcomm_star hpriv_star).mpr hx4
  refine ⟨hx4, _, isKKTPoint_of_innerApprox_active (c := c) hkktSub hfeas rfl
    (fun j hj ↦ ?_) (fun j _ ↦ ?_) (fun j hj ↦ ?_)⟩
  · cases j with
    | commonShare k => exact hj
    | perFeedPower m => exact hj
    | commonSinrSlackNonneg k => exact hj
    | privSinrSlackNonneg k => exact hj
    | privRateSlackNonneg k => exact hj
    | commonSinr k =>
      rw [p5SurrogateNLP_ineqCon, p5Surrogate_def] at hj
      rw [p4ClearedNLP_def]
      simpa only [quadOverLinTaylor_self _ _ (hcomm_star k).ne'] using hj
    | privSinr k =>
      rw [p5SurrogateNLP_ineqCon, p5Surrogate_def] at hj
      rw [p4ClearedNLP_def]
      simpa only [quadOverLinTaylor_self _ _ (hpriv_star k).ne'] using hj
    | commonRate k =>
      have hrate := socRate_eq_log_of_socRateCon_eq_zero (hcomm_star k) hj
      change Real.logb 2 (1 + xStar.commonSinrSlack k) - ∑ i : κ, xStar.commonShare i = 0
      rw [Real.logb, ← hrate, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', sub_self]
    | privRate k =>
      have hrate := socRate_eq_log_of_socRateCon_eq_zero (hpriv_star k) hj
      change Real.logb 2 (1 + xStar.privSinrSlack k) - xStar.privRateSlack k = 0
      rw [Real.logb, ← hrate, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', sub_self]
  · cases j with
    | commonRate k => have := hcomm_star k; positivity
    | privRate k => have := hpriv_star k; positivity
    | _ => exact zero_le_one
  · cases j with
    | commonShare k => exact (one_smul _ _).symm
    | perFeedPower m => exact (one_smul _ _).symm
    | commonSinrSlackNonneg k => exact (one_smul _ _).symm
    | privSinrSlackNonneg k => exact (one_smul _ _).symm
    | privRateSlackNonneg k => exact (one_smul _ _).symm
    | commonSinr k =>
      have hlin := differentiableAt_quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb)
        xStar.precoder.common (xStar.commonSinrSlack k) (xStar := xStar)
        blm_commonPrecoder.hasFDerivAt.differentiableAt
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt
      have hdiv := differentiableAt_quadOverLin_div (effectiveFeedbackMatrix (hHat k) δfb)
        blm_commonPrecoder.hasFDerivAt.differentiableAt
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt (hcomm_star k)
      have hden := (differentiableAt_commonInterference (hHat k) δfb δce xStar).fun_add
        (differentiableAt_const σnSq)
      have heq_fderiv := fderiv_quadOverLinTaylor_eq_fderiv_quadOverLin_div
        (posSemidef_effectiveFeedbackMatrix (hHat k) δfb).isHermitian
        blm_commonPrecoder.hasFDerivAt.differentiableAt
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt (hcomm_star k)
      change fderiv ℝ (fun z : SCAVariables ι κ ↦
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) xStar.precoder.common
            (xStar.commonSinrSlack k) z.precoder.common (z.commonSinrSlack k) -
            (commonInterference (hHat k) δfb δce z.precoder + σnSq)) xStar =
        (1 : ℝ) • fderiv ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) z.precoder.common /
            z.commonSinrSlack k -
            (commonInterference (hHat k) δfb δce z.precoder + σnSq)) xStar
      rw [one_smul, (hlin.hasFDerivAt.fun_sub hden.hasFDerivAt).fderiv,
        (hdiv.hasFDerivAt.fun_sub hden.hasFDerivAt).fderiv, ← hlin.hasFDerivAt.fderiv,
        ← hdiv.hasFDerivAt.fderiv, heq_fderiv]
    | privSinr k =>
      have hlin := differentiableAt_quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb)
        (xStar.precoder.priv k) (xStar.privSinrSlack k) (xStar := xStar)
        (blm_privPrecoder k).hasFDerivAt.differentiableAt
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt
      have hdiv := differentiableAt_quadOverLin_div (effectiveFeedbackMatrix (hHat k) δfb)
        (blm_privPrecoder k).hasFDerivAt.differentiableAt
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt (hpriv_star k)
      have hden := (differentiableAt_privateInterference (hHat k) δfb δce k xStar).fun_add
        (differentiableAt_const σnSq)
      have heq_fderiv := fderiv_quadOverLinTaylor_eq_fderiv_quadOverLin_div
        (posSemidef_effectiveFeedbackMatrix (hHat k) δfb).isHermitian
        (blm_privPrecoder k).hasFDerivAt.differentiableAt
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt (hpriv_star k)
      change fderiv ℝ (fun z : SCAVariables ι κ ↦
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (xStar.precoder.priv k)
            (xStar.privSinrSlack k) (z.precoder.priv k) (z.privSinrSlack k) -
            (privateInterference (hHat k) δfb δce k z.precoder + σnSq)) xStar =
        (1 : ℝ) • fderiv ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (z.precoder.priv k) /
            z.privSinrSlack k -
            (privateInterference (hHat k) δfb δce k z.precoder + σnSq)) xStar
      rw [one_smul, (hlin.hasFDerivAt.fun_sub hden.hasFDerivAt).fderiv,
        (hdiv.hasFDerivAt.fun_sub hden.hasFDerivAt).fderiv, ← hlin.hasFDerivAt.fderiv,
        ← hdiv.hasFDerivAt.fderiv, heq_fderiv]
    | commonRate k =>
      have hrate := socRate_eq_log_of_socRateCon_eq_zero (hcomm_star k) hj
      have ha : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ z.commonSinrSlack k) xStar :=
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt
      have hr : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ ∑ i : κ, z.commonShare i) xStar :=
        DifferentiableAt.fun_sum fun i _ ↦ (blm_commonShare i).hasFDerivAt.differentiableAt
      exact fderiv_socRateCon_eq_fderiv_logb_sub ha hr (hcomm_star k) hrate
    | privRate k =>
      have hrate := socRate_eq_log_of_socRateCon_eq_zero (hpriv_star k) hj
      have ha : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ z.privSinrSlack k) xStar :=
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt
      have hr : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦ z.privRateSlack k) xStar :=
        (blm_privRateSlack k).hasFDerivAt.differentiableAt
      exact fderiv_socRateCon_eq_fderiv_logb_sub ha hr (hpriv_star k) hrate

/-- **SCA KKT stationary-point convergence for the fractional auxiliary problem `P₄`** (`Eq. (23)`,
`Remark 4`, Marks and Wright 1978): any cluster point `xStar` with strictly positive SINR slacks of
a sequence of `IsOptimalP5` iterates is `P₄`-feasible and a KKT stationary point of `p4FracNLP`
whenever `0 < σnSq`, `0 < Pt`, and `0 ≤ η ≤ 1`. -/
theorem exists_isKKTPoint_p4Frac_of_subseq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcomm_star : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv_star : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      ∃ lam : P4IneqIdx ι κ → ℝ,
        (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  classical
  obtain ⟨hx4, lamCleared, hkktCleared⟩ := exists_isKKTPoint_p4Cleared_of_subseq hσ hPt hη0 hη1
    hinit hcomm0 hpriv0 hstep hφ_mono hφ_lim hcomm_star hpriv_star
  let c : P4IneqIdx ι κ → ℝ := fun j ↦ match j with
    | .commonSinr k =>
      (commonInterference (hHat k) δfb δce xStar.precoder + σnSq) / xStar.commonSinrSlack k
    | .privSinr k =>
      (privateInterference (hHat k) δfb δce k xStar.precoder + σnSq) / xStar.privSinrSlack k
    | _ => 1
  have hfeas : (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsFeasible xStar :=
    (p4FracNLP_isFeasible_iff_isFeasibleP4Vars hHat δfb δce σnSq Pt rTarget η xStar).mpr hx4
  refine ⟨hx4, _, isKKTPoint_of_innerApprox_active (c := c) hkktCleared hfeas rfl
    (fun j hj ↦ ?_) (fun j _ ↦ ?_) (fun j hj ↦ ?_)⟩
  · cases j with
    | commonSinr k =>
      have hD₀ : 0 < commonInterference (hHat k) δfb δce xStar.precoder + σnSq := by
        linarith [commonInterference_nonneg (hHat k) δfb δce xStar.precoder]
      have hN : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) z.precoder.common) xStar :=
        DifferentiableAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
          (f := fun z : SCAVariables ι κ ↦ z.precoder.common) xStar
          (differentiableAt_quadForm _ _) blm_commonPrecoder.hasFDerivAt.differentiableAt
      have hD := (differentiableAt_commonInterference (hHat k) δfb δce xStar).fun_add
        (differentiableAt_const σnSq)
      exact (fderiv_div_sub_eq_smul_of_active hN hD
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt (hcomm_star k) hD₀ hj).1
    | privSinr k =>
      have hD₀ : 0 < privateInterference (hHat k) δfb δce k xStar.precoder + σnSq := by
        linarith [privateInterference_nonneg (hHat k) δfb δce k xStar.precoder]
      have hN : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (z.precoder.priv k)) xStar :=
        DifferentiableAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
          (f := fun z : SCAVariables ι κ ↦ z.precoder.priv k) xStar
          (differentiableAt_quadForm _ _) (blm_privPrecoder k).hasFDerivAt.differentiableAt
      have hD := (differentiableAt_privateInterference (hHat k) δfb δce k xStar).fun_add
        (differentiableAt_const σnSq)
      exact (fderiv_div_sub_eq_smul_of_active hN hD
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt (hpriv_star k) hD₀ hj).1
    | _ => exact hj
  · cases j with
    | commonSinr k =>
      have hD₀ : 0 < commonInterference (hHat k) δfb δce xStar.precoder + σnSq := by
        linarith [commonInterference_nonneg (hHat k) δfb δce xStar.precoder]
      exact div_nonneg hD₀.le (hcomm_star k).le
    | privSinr k =>
      have hD₀ : 0 < privateInterference (hHat k) δfb δce k xStar.precoder + σnSq := by
        linarith [privateInterference_nonneg (hHat k) δfb δce k xStar.precoder]
      exact div_nonneg hD₀.le (hpriv_star k).le
    | _ => exact zero_le_one
  · cases j with
    | commonSinr k =>
      have hD₀ : 0 < commonInterference (hHat k) δfb δce xStar.precoder + σnSq := by
        linarith [commonInterference_nonneg (hHat k) δfb δce xStar.precoder]
      have hN : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) z.precoder.common) xStar :=
        DifferentiableAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
          (f := fun z : SCAVariables ι κ ↦ z.precoder.common) xStar
          (differentiableAt_quadForm _ _) blm_commonPrecoder.hasFDerivAt.differentiableAt
      have hD := (differentiableAt_commonInterference (hHat k) δfb δce xStar).fun_add
        (differentiableAt_const σnSq)
      exact (fderiv_div_sub_eq_smul_of_active hN hD
        (blm_commonSinrSlack k).hasFDerivAt.differentiableAt (hcomm_star k) hD₀ hj).2
    | privSinr k =>
      have hD₀ : 0 < privateInterference (hHat k) δfb δce k xStar.precoder + σnSq := by
        linarith [privateInterference_nonneg (hHat k) δfb δce k xStar.precoder]
      have hN : DifferentiableAt ℝ (fun z : SCAVariables ι κ ↦
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (z.precoder.priv k)) xStar :=
        DifferentiableAt.comp (g := quadForm (effectiveFeedbackMatrix (hHat k) δfb))
          (f := fun z : SCAVariables ι κ ↦ z.precoder.priv k) xStar
          (differentiableAt_quadForm _ _) (blm_privPrecoder k).hasFDerivAt.differentiableAt
      have hD := (differentiableAt_privateInterference (hHat k) δfb δce k xStar).fun_add
        (differentiableAt_const σnSq)
      exact (fderiv_div_sub_eq_smul_of_active hN hD
        (blm_privSinrSlack k).hasFDerivAt.differentiableAt (hpriv_star k) hD₀ hj).2
    | _ => exact (one_smul _ _).symm

/-- Unconditional subsequential feasibility extraction (`Remark 4`): every SCA iterate sequence
initialized from a positive-SINR `P₄`-feasible point with `0 < σnSq` and `0 ≤ Pt` admits a
convergent subsequence whose limit `xStar` is `P₄`-feasible. -/
theorem exists_subseq_isFeasibleP4Vars_of_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) {rTarget : κ → ℝ} {η : ℝ}
    {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) :
    ∃ xStar : SCAVariables ι κ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧
        IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar := by
  obtain ⟨xStar, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_scaSeq hσ hPt hinit hcomm0 hpriv0 hstep
  exact ⟨xStar, φ, hφ, hlim, isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hlim⟩

/-- Combined Bolzano–Weierstrass and Marks–Wright KKT convergence theorem (`Remark 4`): every SCA
iterate sequence initialized from a positive-SINR `P₄`-feasible point with `0 < σnSq`, `0 < Pt`, and
`0 ≤ η ≤ 1` admits a convergent subsequence `x ∘ φ → xStar` whose limit is `P₄`-feasible and is a
KKT stationary point of `p4FracNLP` whenever `xStar` has strictly positive SINR slacks. -/
theorem exists_cluster_isKKTPoint_p4Frac_of_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) :
    ∃ xStar : SCAVariables ι κ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧
        IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
        ((∀ k : κ, 0 < xStar.commonSinrSlack k ∧ 0 < xStar.privSinrSlack k) →
          ∃ lam : P4IneqIdx ι κ → ℝ,
            (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam) := by
  obtain ⟨xStar, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_of_scaSeq hσ hPt.le hinit hcomm0 hpriv0 hstep
  refine ⟨xStar, φ, hφ, hlim,
    isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hlim, fun hpos ↦ ?_⟩
  exact (exists_isKKTPoint_p4Frac_of_subseq hσ hPt hη0 hη1 hinit hcomm0 hpriv0 hstep hφ hlim
    (fun k ↦ (hpos k).1) (fun k ↦ (hpos k).2)).2

/-! ### Positive-Rate Automatic SINR Positivity and KKT Corollary -/

/-- Any `P₄`-feasible point with strictly positive total common rate `∑ j, x.commonShare j > 0`
automatically has strictly positive common SINR slack `0 < x.commonSinrSlack k` for every user. -/
theorem commonSinrSlack_pos_of_pos_commonShare {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {x : SCAVariables ι κ}
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt x)
    (hsum : 0 < ∑ j : κ, x.commonShare j) :
    ∀ k : κ, 0 < x.commonSinrSlack k := by
  intro k
  have hx' := (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx
  have hlog : 0 < Real.logb 2 (1 + x.commonSinrSlack k) := hsum.trans_le (hx'.2.2.2.1 k)
  by_contra hle
  have hzero : x.commonSinrSlack k = 0 := le_antisymm (not_lt.mp hle) (hx'.2.2.1 k).1
  rw [hzero, add_zero, Real.logb_one] at hlog
  exact lt_irrefl 0 hlog

/-- Any `P₄`-feasible point with strictly positive private rate `0 < x.privRateSlack k` for user
`k` automatically has strictly positive private SINR slack `0 < x.privSinrSlack k`. -/
theorem privSinrSlack_pos_of_pos_privRateSlack {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {x : SCAVariables ι κ}
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt x) (k : κ)
    (hrate : 0 < x.privRateSlack k) :
    0 < x.privSinrSlack k := by
  have hx' := (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx
  have hlog : 0 < Real.logb 2 (1 + x.privSinrSlack k) := hrate.trans_le (hx'.2.2.2.2.2.1 k)
  by_contra hle
  have hzero : x.privSinrSlack k = 0 := le_antisymm (not_lt.mp hle) (hx'.2.2.1 k).2.1
  rw [hzero, add_zero, Real.logb_one] at hlog
  exact lt_irrefl 0 hlog

/-- Positive-rate subsequential KKT stationary-point convergence for `p4FracNLP`: replacing the
strictly positive SINR-slack hypotheses at `xStar` with strictly positive common sum rate and
per-user private rates yields `P₄` feasibility and KKT stationarity at `xStar`. -/
theorem exists_isKKTPoint_p4Frac_of_pos_rates_of_subseq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {φ : ℕ → ℕ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcomm_rate : 0 < ∑ j : κ, xStar.commonShare j)
    (hpriv_rate : ∀ k : κ, 0 < xStar.privRateSlack k) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      ∃ lam : P4IneqIdx ι κ → ℝ,
        (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  have hx4 : IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar :=
    isFeasibleP4Vars_of_tendsto_scaSeq hσ hinit hcomm0 hpriv0 hstep hφ_lim
  exact exists_isKKTPoint_p4Frac_of_subseq hσ hPt hη0 hη1 hinit hcomm0 hpriv0 hstep hφ_mono hφ_lim
    (commonSinrSlack_pos_of_pos_commonShare hx4 hcomm_rate)
    (fun k ↦ privSinrSlack_pos_of_pos_privRateSlack hx4 k (hpriv_rate k))

/-! ### Accumulation-Point (`MapClusterPt`) KKT Convergence -/

/-- Marks–Wright KKT stationary-point convergence for any accumulation point (`MapClusterPt`)
with strictly positive SINR slacks of an SCA iterate sequence initialized from a positive-SINR
`P₄`-feasible point whenever `0 < σnSq`, `0 < Pt`, and `0 ≤ η ≤ 1`. -/
theorem exists_isKKTPoint_p4Frac_of_mapClusterPt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hclust : MapClusterPt xStar atTop x)
    (hcomm_star : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv_star : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      ∃ lam : P4IneqIdx ι κ → ℝ,
        (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := Filter.subseq_tendsto_of_neBot (mapClusterPt_def.mp hclust)
  exact exists_isKKTPoint_p4Frac_of_subseq hσ hPt hη0 hη1 hinit hcomm0 hpriv0 hstep hφ_mono hφ_lim
    hcomm_star hpriv_star

/-- Marks–Wright KKT stationary-point convergence for any accumulation point (`MapClusterPt`)
with strictly positive common sum rate and per-user private rates of an SCA iterate sequence
initialized from a positive-SINR `P₄`-feasible point whenever `0 < σnSq`, `0 < Pt`, and
`0 ≤ η ≤ 1`. -/
theorem exists_isKKTPoint_p4Frac_of_pos_rates_of_mapClusterPt {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι}
    {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {rTarget : κ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → SCAVariables ι κ} {xStar : SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1)))
    (hclust : MapClusterPt xStar atTop x)
    (hcomm_rate : 0 < ∑ j : κ, xStar.commonShare j)
    (hpriv_rate : ∀ k : κ, 0 < xStar.privRateSlack k) :
    IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      ∃ lam : P4IneqIdx ι κ → ℝ,
        (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := Filter.subseq_tendsto_of_neBot (mapClusterPt_def.mp hclust)
  exact exists_isKKTPoint_p4Frac_of_pos_rates_of_subseq hσ hPt hη0 hη1 hinit hcomm0 hpriv0 hstep
    hφ_mono hφ_lim hcomm_rate hpriv_rate

/-! ### Concrete Non-Degenerate Positive-Rate Stationary-Point Witness -/

/-- Non-degenerate 2-feed, 2-user positive-rate stationary-point witness for
`exists_isKKTPoint_p4Frac_of_subseq`: for an RSMA system (`ι = Fin 2`, `κ = Fin 2`) with distinct
non-orthogonal channels `hHat = ![![2, 1], ![1, 2]]`, nonzero feedback and estimation phase
perturbations (`δfb = 1`, `δce = 1`), `σnSq = 1`, `Pt = 4`, `η = 1`, and achievable target rates,
the constant SCA sequence at `xStar` achieves global optimality at each `P₅` step and converges to
a `p4FracNLP` KKT point with strictly positive common/private rates, positive SINR slacks, and
nonzero common/private precoders. -/
theorem exists_scaSeq_isKKTPoint_p4Frac_witness :
    ∃ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2)) (δfb δce σnSq Pt : ℝ)
      (rTarget : Fin 2 → ℝ) (η : ℝ) (x : ℕ → SCAVariables (Fin 2) (Fin 2))
      (xStar : SCAVariables (Fin 2) (Fin 2)) (φ : ℕ → ℕ)
      (lam : P4IneqIdx (Fin 2) (Fin 2) → ℝ),
      0 < δfb ∧ 0 < δce ∧ 0 < σnSq ∧ 0 < Pt ∧ 0 ≤ η ∧ η ≤ 1 ∧
      IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0) ∧
      (∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) ∧
      StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 xStar) ∧
      IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar ∧
      (∀ k : Fin 2,
        0 < xStar.commonShare k ∧ 0 < xStar.privRateSlack k ∧
        0 < xStar.commonSinrSlack k ∧ 0 < xStar.privSinrSlack k ∧
        0 < commonRate (hHat k) δfb δce σnSq xStar.precoder ∧
        0 < privateRate (hHat k) δfb δce k σnSq xStar.precoder) ∧
      xStar.precoder.common ≠ 0 ∧
      (∀ k : Fin 2, xStar.precoder.priv k ≠ 0) ∧
      (p4FracNLP hHat δfb δce σnSq Pt rTarget η).IsKKTPoint xStar isEmptyElim lam := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]]
  let P : RSMAPrecoder (Fin 2) (Fin 2) :=
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]]⟩
  let a : Fin 2 → ℝ := fun k ↦
    quadForm (effectiveFeedbackMatrix (hHat k) 1) P.common /
      (commonInterference (hHat k) 1 1 P + 1)
  let b : Fin 2 → ℝ := fun k ↦
    quadForm (effectiveFeedbackMatrix (hHat k) 1) (P.priv k) /
      (privateInterference (hHat k) 1 1 k P + 1)
  let rMin : ℝ := min (Real.logb 2 (1 + a 0)) (Real.logb 2 (1 + a 1))
  let c : Fin 2 → ℝ := fun _ ↦ rMin / 2
  let α : Fin 2 → ℝ := fun k ↦ Real.logb 2 (1 + b k)
  let xStar : SCAVariables (Fin 2) (Fin 2) := ⟨P, c, α, a, b⟩
  let rTarget : Fin 2 → ℝ := fun k ↦ c k + α k
  have hquad_pos : ∀ (u p : EuclideanSpace ℂ (Fin 2)), ⟪u, p⟫_ℂ ≠ 0 →
      0 < quadForm (effectiveFeedbackMatrix u 1) p := fun u p hne ↦ by
    rw [quadForm_effectiveFeedbackMatrix_eq]
    have h1 : 0 < Real.exp (-(1 : ℝ) ^ 2) * ‖⟪u, p⟫_ℂ‖ ^ 2 :=
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have h2 : 0 ≤ (1 - Real.exp (-(1 : ℝ) ^ 2)) * ∑ m : Fin 2, ‖u.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith
  have ha_pos : ∀ k : Fin 2, 0 < a k := fun k ↦ by
    refine div_pos (hquad_pos (hHat k) P.common ?_)
      (by linarith [commonInterference_nonneg (hHat k) 1 1 P])
    fin_cases k <;>
      simp [hHat, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_ofNat] <;> norm_num
  have hb_pos : ∀ k : Fin 2, 0 < b k := fun k ↦ by
    refine div_pos (hquad_pos (hHat k) (P.priv k) ?_)
      (by linarith [privateInterference_nonneg (hHat k) 1 1 k P])
    fin_cases k <;>
      simp [hHat, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_ofNat]
  have hlog_a_pos : ∀ k : Fin 2, 0 < Real.logb 2 (1 + a k) := fun k ↦
    Real.logb_pos one_lt_two (by linarith [ha_pos k])
  have hα_pos : ∀ k : Fin 2, 0 < α k := fun k ↦
    Real.logb_pos one_lt_two (by linarith [hb_pos k])
  have hrMin_pos : 0 < rMin := lt_min (hlog_a_pos 0) (hlog_a_pos 1)
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun _ ↦ by dsimp [c]; linarith
  have hx4 : IsFeasibleP4Vars hHat 1 1 1 4 xStar := by
    refine (isFeasibleP4Vars_iff hHat 1 1 1 4 xStar).mpr
      ⟨fun k ↦ (hc_pos k).le, fun m ↦ ?_,
        fun k ↦ ⟨(ha_pos k).le, (hb_pos k).le, (hα_pos k).le⟩,
        fun k ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · fin_cases m <;>
        simp [xStar, P, perFeedPower_def, Fin.sum_univ_two] <;> norm_num
    · have hsum : ∑ j : Fin 2, xStar.commonShare j = rMin := by
        simp [xStar, c]; ring
      rw [hsum]
      fin_cases k
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hx5 : IsFeasibleP5 hHat 1 1 1 4 xStar xStar :=
    isFeasibleP5_self_of_p4Vars zero_lt_one ha_pos hb_pos hx4
  have hobj_zero : scaObjective rTarget 1 xStar = 0 := by
    simp [scaObjective_def, rTarget, xStar]
  have hstep : ∀ n : ℕ, IsOptimalP5 hHat 1 1 1 4 rTarget 1 xStar xStar := fun _ ↦
    ⟨hx5, fun y _ ↦ by rw [hobj_zero]; exact scaObjective_nonneg rTarget zero_le_one le_rfl y⟩
  obtain ⟨_, lam, hkkt⟩ := exists_isKKTPoint_p4Frac_of_subseq (x := fun _ ↦ xStar) (φ := id)
    zero_lt_one (by norm_num : (0 : ℝ) < 4) zero_le_one le_rfl hx4 ha_pos hb_pos hstep
    strictMono_id tendsto_const_nhds ha_pos hb_pos
  have hcomm_ne : P.common ≠ 0 := by
    intro h0
    have h00 : P.common.ofLp 0 = 0 := by rw [h0]; rfl
    simp [P] at h00
  have hpriv_ne : ∀ k : Fin 2, P.priv k ≠ 0 := fun k h0 ↦ by
    fin_cases k
    · simpa [P] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    · simpa [P] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
  refine ⟨hHat, 1, 1, 1, 4, rTarget, 1, (fun _ ↦ xStar), xStar, id, lam,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_le_one, le_rfl, hx4, hstep,
    strictMono_id, tendsto_const_nhds, hx4, fun k ↦ ?_, hcomm_ne, hpriv_ne, hkkt⟩
  refine ⟨hc_pos k, hα_pos k, ha_pos k, hb_pos k, ?_, ?_⟩
  · rw [commonRate_def]; exact hlog_a_pos k
  · rw [privateRate_def]; exact hα_pos k

end Papers.arxiv_2502_05535
