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

public import Papers.arxiv_2502_05535.SCAConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inner Product Geometry, Compactness, Slater Feasibility, and Derivatives for SCA Stationarity

This module provides the finite-dimensional Hilbert-space geometry, iterate compactness,
strict Slater constraint qualification, and Fréchet derivative / active-constraint scaling
identities needed for the KKT stationary-point convergence analysis of the successive convex
approximation (SCA) algorithm for rate-splitting multiple access (RSMA) multibeam LEO satellite
communications:

1. **Real inner product and finite-dimensional normed space on `SCAVariables ι κ`**: equips
   `SCAVariables ι κ` with `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ`,
   inner-product/norm-squared identities (`SCAVariables.inner_def`, `SCAVariables.norm_sq_eq`),
   and component norm bounds (`SCAVariables.norm_precoder_le`, `SCAVariables.abs_commonShare_le`,
   `SCAVariables.abs_privRateSlack_le`, `SCAVariables.abs_commonSinrSlack_le`,
   `SCAVariables.abs_privSinrSlack_le`).
2. **Uniform boundedness and Bolzano–Weierstrass subsequential convergence**: proves that the
   auxiliary feasible set of `P₄` is uniformly norm-bounded (`exists_norm_le_of_isFeasibleP4Vars`)
   and extracts a convergent subsequence `x ∘ φ → xStar` for every SCA iterate sequence
   (`exists_subseq_tendsto_of_scaSeq`).
3. **Automatic Slater feasibility of `P₅(xStar)`**: defines the strict feasibility predicate
   `IsStrictFeasibleP5` and proves `exists_isStrictFeasibleP5_of_pos_sinr` whenever `xStar` is
   `P₄`-feasible with strictly positive SINR slacks and `0 < σnSq`, `0 < Pt`.
4. **Fréchet differentiability and active-constraint derivative scaling at `xStar`**: establishes
   Fréchet differentiability of `scaObjective`, `perFeedPower`, `quadForm`, `commonInterference`,
   `privateInterference`, quadratic-over-linear ratios, and the SOC rate-bound function
   `socRateCon`, together with exact first-order agreement between `quadOverLinTaylor` and
   `quadForm M (proj x) / slack x` (`fderiv_quadOverLinTaylor_eq_fderiv_quadOverLin_div`) and the
   active SOC derivative-scaling identity (`fderiv_socRateCon_eq_fderiv_logb_sub`).

## Main declarations

* `Papers.arxiv_2502_05535.SCAVariables.instNormedAddCommGroup`,
  `Papers.arxiv_2502_05535.SCAVariables.instInnerProductSpaceReal`,
  `Papers.arxiv_2502_05535.SCAVariables.inner_def`,
  `Papers.arxiv_2502_05535.SCAVariables.norm_sq_eq`,
  `Papers.arxiv_2502_05535.SCAVariables.instFiniteDimensional`: finite-dimensional real inner
  product space structure on `SCAVariables ι κ`.
* `Papers.arxiv_2502_05535.SCAVariables.norm_precoder_le`,
  `Papers.arxiv_2502_05535.SCAVariables.abs_commonShare_le`,
  `Papers.arxiv_2502_05535.SCAVariables.abs_privRateSlack_le`,
  `Papers.arxiv_2502_05535.SCAVariables.abs_commonSinrSlack_le`,
  `Papers.arxiv_2502_05535.SCAVariables.abs_privSinrSlack_le`: component norm bounds.
* `Papers.arxiv_2502_05535.exists_norm_le_of_isFeasibleP4Vars`,
  `Papers.arxiv_2502_05535.exists_subseq_tendsto_of_scaSeq`: uniform boundedness of `P₄` and
  subsequential convergence of SCA iterates.
* `Papers.arxiv_2502_05535.IsStrictFeasibleP5`,
  `Papers.arxiv_2502_05535.isStrictFeasibleP5_def`,
  `Papers.arxiv_2502_05535.isStrictFeasibleP5_iff`,
  `Papers.arxiv_2502_05535.isFeasibleP5_of_isStrictFeasibleP5`,
  `Papers.arxiv_2502_05535.exists_isStrictFeasibleP5_of_pos_sinr`: strict Slater feasibility of
  the limit SCA subproblem `P₅(xStar)`.
* `Papers.arxiv_2502_05535.differentiableAt_scaObjective`,
  `Papers.arxiv_2502_05535.differentiableAt_perFeedPower`,
  `Papers.arxiv_2502_05535.differentiableAt_quadForm`,
  `Papers.arxiv_2502_05535.differentiableAt_commonInterference`,
  `Papers.arxiv_2502_05535.differentiableAt_privateInterference`,
  `Papers.arxiv_2502_05535.differentiableAt_quadOverLin_div`,
  `Papers.arxiv_2502_05535.fderiv_quadOverLinTaylor_eq_fderiv_quadOverLin_div`,
  `Papers.arxiv_2502_05535.socRateCon`, `Papers.arxiv_2502_05535.socRateCon_def`,
  `Papers.arxiv_2502_05535.socRateCon_nonneg_iff_isSOCRateBound`,
  `Papers.arxiv_2502_05535.differentiableAt_socRateCon`,
  `Papers.arxiv_2502_05535.fderiv_socRateCon_eq_fderiv_logb_sub`: Fréchet differentiability and
  active-constraint derivative-scaling identities.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section III,
`Remark 4`, `\textbf{(Convergence analysis)}`, lines 902–906).

## Formalization notes

None.
-/

public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2502_05535

/-! ### Real Inner Product and Finite-Dimensional Normed Space on `SCAVariables ι κ` -/

namespace SCAVariables

section InnerProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Normed additive commutative group structure on `SCAVariables ι κ` induced by its Euclidean
product inner product, definitionally compatible with `SCAVariables.instAddCommGroup`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SCAVariables ι κ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SCAVariables ι κ) _
    instAddCommGroup instModuleReal
    { inner := fun x y ↦
        ⟪x.precoder, y.precoder⟫_ℝ +
          ∑ k : κ,
            (x.commonShare k * y.commonShare k + x.privRateSlack k * y.privRateSlack k +
              x.commonSinrSlack k * y.commonSinrSlack k + x.privSinrSlack k * y.privSinrSlack k)
      conj_inner_symm := fun x y ↦ by
        simp only [starRingEnd_apply, star_trivial, real_inner_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      re_inner_nonneg := fun x ↦ by
        simp only [RCLike.re_to_real]
        refine add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
        exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
          (mul_self_nonneg _)) (mul_self_nonneg _)
      add_left := fun x y z ↦ by
        simp only [add_precoder, add_commonShare, add_privRateSlack, add_commonSinrSlack,
          add_privSinrSlack, Pi.add_apply, inner_add_left]
        have hsum :
            ∑ k : κ,
              ((x.commonShare k + y.commonShare k) * z.commonShare k +
                (x.privRateSlack k + y.privRateSlack k) * z.privRateSlack k +
                (x.commonSinrSlack k + y.commonSinrSlack k) * z.commonSinrSlack k +
                (x.privSinrSlack k + y.privSinrSlack k) * z.privSinrSlack k) =
            (∑ k : κ,
              (x.commonShare k * z.commonShare k + x.privRateSlack k * z.privRateSlack k +
                x.commonSinrSlack k * z.commonSinrSlack k +
                x.privSinrSlack k * z.privSinrSlack k)) +
            ∑ k : κ,
              (y.commonShare k * z.commonShare k + y.privRateSlack k * z.privRateSlack k +
                y.commonSinrSlack k * z.commonSinrSlack k +
                y.privSinrSlack k * z.privSinrSlack k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum]
        ring
      smul_left := fun x y r ↦ by
        simp only [smul_precoder, smul_commonShare, smul_privRateSlack, smul_commonSinrSlack,
          smul_privSinrSlack, Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial,
          real_inner_smul_left]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      definite := fun x hx ↦ by
        have hp_nonneg : 0 ≤ ⟪x.precoder, x.precoder⟫_ℝ := real_inner_self_nonneg
        have hterm_nonneg :
            ∀ k : κ,
              0 ≤ x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
                x.commonSinrSlack k * x.commonSinrSlack k +
                x.privSinrSlack k * x.privSinrSlack k := fun k ↦
          add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
            (mul_self_nonneg _)) (mul_self_nonneg _)
        have hsum_nonneg :
            0 ≤ ∑ k : κ,
              (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
                x.commonSinrSlack k * x.commonSinrSlack k +
                x.privSinrSlack k * x.privSinrSlack k) :=
          Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
        have hp : ⟪x.precoder, x.precoder⟫_ℝ = 0 := by linarith
        have hsum :
            ∑ k : κ,
              (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
                x.commonSinrSlack k * x.commonSinrSlack k +
                x.privSinrSlack k * x.privSinrSlack k) = 0 := by
          linarith
        have hk :
            ∀ k ∈ (Finset.univ : Finset κ),
              x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
                x.commonSinrSlack k * x.commonSinrSlack k +
                x.privSinrSlack k * x.privSinrSlack k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hsum
        ext m
        · rw [inner_self_eq_zero.mp hp, zero_precoder]
        · rw [inner_self_eq_zero.mp hp, zero_precoder]
        · have h0 := hk m (Finset.mem_univ m)
          have h1 := mul_self_nonneg (x.commonShare m)
          have h2 := mul_self_nonneg (x.privRateSlack m)
          have h3 := mul_self_nonneg (x.commonSinrSlack m)
          have h4 := mul_self_nonneg (x.privSinrSlack m)
          exact mul_self_eq_zero.mp (by linarith)
        · have h0 := hk m (Finset.mem_univ m)
          have h1 := mul_self_nonneg (x.commonShare m)
          have h2 := mul_self_nonneg (x.privRateSlack m)
          have h3 := mul_self_nonneg (x.commonSinrSlack m)
          have h4 := mul_self_nonneg (x.privSinrSlack m)
          exact mul_self_eq_zero.mp (by linarith)
        · have h0 := hk m (Finset.mem_univ m)
          have h1 := mul_self_nonneg (x.commonShare m)
          have h2 := mul_self_nonneg (x.privRateSlack m)
          have h3 := mul_self_nonneg (x.commonSinrSlack m)
          have h4 := mul_self_nonneg (x.privSinrSlack m)
          exact mul_self_eq_zero.mp (by linarith)
        · have h0 := hk m (Finset.mem_univ m)
          have h1 := mul_self_nonneg (x.commonShare m)
          have h2 := mul_self_nonneg (x.privRateSlack m)
          have h3 := mul_self_nonneg (x.commonSinrSlack m)
          have h4 := mul_self_nonneg (x.privSinrSlack m)
          exact mul_self_eq_zero.mp (by linarith) }

/-- Real inner product space structure on `SCAVariables ι κ`. -/
noncomputable instance instInnerProductSpaceReal : InnerProductSpace ℝ (SCAVariables ι κ) where
  toModule := instModuleReal
  inner x y :=
    ⟪x.precoder, y.precoder⟫_ℝ +
      ∑ k : κ,
        (x.commonShare k * y.commonShare k + x.privRateSlack k * y.privRateSlack k +
          x.commonSinrSlack k * y.commonSinrSlack k + x.privSinrSlack k * y.privSinrSlack k)
  norm_sq_eq_re_inner x := by
    change
      (√(⟪x.precoder, x.precoder⟫_ℝ +
          ∑ k : κ,
            (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
              x.commonSinrSlack k * x.commonSinrSlack k +
              x.privSinrSlack k * x.privSinrSlack k))) ^ 2 =
        ⟪x.precoder, x.precoder⟫_ℝ +
          ∑ k : κ,
            (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
              x.commonSinrSlack k * x.commonSinrSlack k + x.privSinrSlack k * x.privSinrSlack k)
    refine Real.sq_sqrt (add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun k _ ↦ ?_))
    exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (mul_self_nonneg _)) (mul_self_nonneg _)
  norm_smul_le r x := by
    have hnonneg :
        ∀ z : SCAVariables ι κ,
          0 ≤ ⟪z.precoder, z.precoder⟫_ℝ +
            ∑ k : κ,
              (z.commonShare k * z.commonShare k + z.privRateSlack k * z.privRateSlack k +
                z.commonSinrSlack k * z.commonSinrSlack k +
                z.privSinrSlack k * z.privSinrSlack k) := fun z ↦
      add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun k _ ↦
        add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
          (mul_self_nonneg _)) (mul_self_nonneg _))
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    change
      (√(⟪(r • x).precoder, (r • x).precoder⟫_ℝ +
          ∑ k : κ,
            ((r • x).commonShare k * (r • x).commonShare k +
              (r • x).privRateSlack k * (r • x).privRateSlack k +
              (r • x).commonSinrSlack k * (r • x).commonSinrSlack k +
              (r • x).privSinrSlack k * (r • x).privSinrSlack k))) ^ 2 ≤
        (‖r‖ *
          √(⟪x.precoder, x.precoder⟫_ℝ +
            ∑ k : κ,
              (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
                x.commonSinrSlack k * x.commonSinrSlack k +
                x.privSinrSlack k * x.privSinrSlack k))) ^ 2
    rw [Real.sq_sqrt (hnonneg (r • x)), mul_pow, Real.sq_sqrt (hnonneg x)]
    simp only [smul_precoder, smul_commonShare, smul_privRateSlack, smul_commonSinrSlack,
      smul_privSinrSlack, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, sq_abs]
    have hsum :
        ∑ k : κ,
          (r * x.commonShare k * (r * x.commonShare k) +
            r * x.privRateSlack k * (r * x.privRateSlack k) +
            r * x.commonSinrSlack k * (r * x.commonSinrSlack k) +
            r * x.privSinrSlack k * (r * x.privSinrSlack k)) =
        r ^ 2 *
          ∑ k : κ,
            (x.commonShare k * x.commonShare k + x.privRateSlack k * x.privRateSlack k +
              x.commonSinrSlack k * x.commonSinrSlack k +
              x.privSinrSlack k * x.privSinrSlack k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring_nf
    exact le_rfl
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial, real_inner_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  add_left x y z := by
    simp only [add_precoder, add_commonShare, add_privRateSlack, add_commonSinrSlack,
      add_privSinrSlack, Pi.add_apply, inner_add_left]
    have hsum :
        ∑ k : κ,
          ((x.commonShare k + y.commonShare k) * z.commonShare k +
            (x.privRateSlack k + y.privRateSlack k) * z.privRateSlack k +
            (x.commonSinrSlack k + y.commonSinrSlack k) * z.commonSinrSlack k +
            (x.privSinrSlack k + y.privSinrSlack k) * z.privSinrSlack k) =
        (∑ k : κ,
          (x.commonShare k * z.commonShare k + x.privRateSlack k * z.privRateSlack k +
            x.commonSinrSlack k * z.commonSinrSlack k +
            x.privSinrSlack k * z.privSinrSlack k)) +
        ∑ k : κ,
          (y.commonShare k * z.commonShare k + y.privRateSlack k * z.privRateSlack k +
            y.commonSinrSlack k * z.commonSinrSlack k +
            y.privSinrSlack k * z.privSinrSlack k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  smul_left x y r := by
    simp only [smul_precoder, smul_commonShare, smul_privRateSlack, smul_commonSinrSlack,
      smul_privSinrSlack, Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial,
      real_inner_smul_left]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Unfolds the real inner product on `SCAVariables ι κ`. -/
theorem inner_def (x y : SCAVariables ι κ) :
    ⟪x, y⟫_ℝ =
      ⟪x.precoder, y.precoder⟫_ℝ +
        ∑ k : κ,
          (x.commonShare k * y.commonShare k + x.privRateSlack k * y.privRateSlack k +
            x.commonSinrSlack k * y.commonSinrSlack k + x.privSinrSlack k * y.privSinrSlack k) :=
  rfl

/-- Euclidean norm squared identity on `SCAVariables ι κ`. -/
theorem norm_sq_eq (x : SCAVariables ι κ) :
    ‖x‖ ^ 2 =
      ‖x.precoder‖ ^ 2 +
        ∑ k : κ,
          (x.commonShare k ^ 2 + x.privRateSlack k ^ 2 +
            x.commonSinrSlack k ^ 2 + x.privSinrSlack k ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]
  simp only [sq]

end InnerProduct

/-- Finite-dimensionality of `SCAVariables ι κ` over `ℝ` for finite feed and user index sets. -/
instance instFiniteDimensional {ι κ : Type*} [Finite ι] [Finite κ] :
    FiniteDimensional ℝ (SCAVariables ι κ) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  exact LinearEquiv.finiteDimensional
    (V := (EuclideanSpace ℂ ι × (κ → EuclideanSpace ℂ ι)) ×
      ((κ → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)))
    { toFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun x ↦
        ((x.precoder.common, x.precoder.priv),
          (x.commonShare, x.privRateSlack, x.commonSinrSlack, x.privSinrSlack))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

section InnerProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Precoder Frobenius norm bound `‖x.precoder‖ ≤ ‖x‖`. -/
theorem norm_precoder_le (x : SCAVariables ι κ) : ‖x.precoder‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma sq_component_le_norm_sq (x : SCAVariables ι κ) (k : κ) :
    x.commonShare k ^ 2 + x.privRateSlack k ^ 2 +
      x.commonSinrSlack k ^ 2 + x.privSinrSlack k ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq]
  have hsingle :
      x.commonShare k ^ 2 + x.privRateSlack k ^ 2 +
        x.commonSinrSlack k ^ 2 + x.privSinrSlack k ^ 2 ≤
      ∑ j : κ,
        (x.commonShare j ^ 2 + x.privRateSlack j ^ 2 +
          x.commonSinrSlack j ^ 2 + x.privSinrSlack j ^ 2) :=
    Finset.single_le_sum
      (f := fun j : κ ↦
        x.commonShare j ^ 2 + x.privRateSlack j ^ 2 +
          x.commonSinrSlack j ^ 2 + x.privSinrSlack j ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  linarith [sq_nonneg ‖x.precoder‖]

/-- Coordinate norm bound `|x.commonShare k| ≤ ‖x‖`. -/
theorem abs_commonShare_le (x : SCAVariables ι κ) (k : κ) : |x.commonShare k| ≤ ‖x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  have h := sq_component_le_norm_sq x k
  linarith [sq_nonneg (x.privRateSlack k), sq_nonneg (x.commonSinrSlack k),
    sq_nonneg (x.privSinrSlack k)]

/-- Coordinate norm bound `|x.privRateSlack k| ≤ ‖x‖`. -/
theorem abs_privRateSlack_le (x : SCAVariables ι κ) (k : κ) : |x.privRateSlack k| ≤ ‖x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  have h := sq_component_le_norm_sq x k
  linarith [sq_nonneg (x.commonShare k), sq_nonneg (x.commonSinrSlack k),
    sq_nonneg (x.privSinrSlack k)]

/-- Coordinate norm bound `|x.commonSinrSlack k| ≤ ‖x‖`. -/
theorem abs_commonSinrSlack_le (x : SCAVariables ι κ) (k : κ) :
    |x.commonSinrSlack k| ≤ ‖x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  have h := sq_component_le_norm_sq x k
  linarith [sq_nonneg (x.commonShare k), sq_nonneg (x.privRateSlack k),
    sq_nonneg (x.privSinrSlack k)]

/-- Coordinate norm bound `|x.privSinrSlack k| ≤ ‖x‖`. -/
theorem abs_privSinrSlack_le (x : SCAVariables ι κ) (k : κ) : |x.privSinrSlack k| ≤ ‖x‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  have h := sq_component_le_norm_sq x k
  linarith [sq_nonneg (x.commonShare k), sq_nonneg (x.privRateSlack k),
    sq_nonneg (x.commonSinrSlack k)]

end InnerProduct

end SCAVariables

/-! ### Uniform Boundedness and Subsequential Convergence of SCA Iterates -/

private lemma quadForm_effectiveFeedbackMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat : EuclideanSpace ℂ ι) (δfb : ℝ) (p : EuclideanSpace ℂ ι) :
    quadForm (effectiveFeedbackMatrix hHat δfb) p ≤
      (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
  rw [quadForm_effectiveFeedbackMatrix_eq]
  have hexp_nonneg : 0 ≤ Real.exp (-δfb ^ 2) := Real.exp_nonneg _
  have h1_nonneg : 0 ≤ 1 - Real.exp (-δfb ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg δfb)))
  have hcs : ‖⟪hHat, p⟫_ℂ‖ ^ 2 ≤ (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm hHat p) 2
  have hentry :
      ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2 ≤
        (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
    calc
      ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2
        ≤ ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun j : ι ↦ ‖p.ofLp j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      _ = (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by
          rw [← Finset.sum_mul]
  calc
    Real.exp (-δfb ^ 2) * ‖⟪hHat, p⟫_ℂ‖ ^ 2 +
        (1 - Real.exp (-δfb ^ 2)) * ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 * ‖p.ofLp m‖ ^ 2
      ≤ Real.exp (-δfb ^ 2) * ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) +
          (1 - Real.exp (-δfb ^ 2)) * ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hcs hexp_nonneg)
          (mul_le_mul_of_nonneg_left hentry h1_nonneg)
    _ = (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 := by ring

/-- Uniform norm boundedness of the feasible set of the nonconvex auxiliary problem `P₄`
(`Remark 4`): for `0 < σnSq` and `0 ≤ Pt`, there exists a constant `R : ℝ` depending only on
`hHat`, `σnSq`, and `Pt` such that every `P₄`-feasible `x` satisfies `‖x‖ ≤ R`. -/
theorem exists_norm_le_of_isFeasibleP4Vars {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) :
    ∃ R : ℝ, ∀ x : SCAVariables ι κ, IsFeasibleP4Vars hHat δfb δce σnSq Pt x → ‖x‖ ≤ R := by
  let S : ℝ := ∑ k : κ, ∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2
  let B : ℝ := S * Pt / σnSq
  let L : ℝ := Real.logb 2 (1 + B)
  let R : ℝ := Real.sqrt (Pt + Fintype.card κ * (2 * L ^ 2 + 2 * B ^ 2))
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hS hPt) hσ.le
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by linarith)
  have hR_arg : 0 ≤ Pt + Fintype.card κ * (2 * L ^ 2 + 2 * B ^ 2) := by positivity
  refine ⟨R, fun x hx ↦ ?_⟩
  rcases (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt x).mp hx with
    ⟨hshare, hpow, hslack, hcommRate, hcommSinr, hprivRate, hprivSinr⟩
  have hprec : ‖x.precoder‖ ^ 2 ≤ Pt :=
    norm_sq_le_of_perFeedPower_le_of_nonneg hPt hpow
  have hcomm_vec : ‖x.precoder.common‖ ^ 2 ≤ Pt := by
    have h1 := RSMAPrecoder.norm_sq_eq x.precoder
    have h2 : 0 ≤ ∑ k : κ, ‖x.precoder.priv k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hpriv_vec : ∀ k : κ, ‖x.precoder.priv k‖ ^ 2 ≤ Pt := by
    intro k
    have h1 := RSMAPrecoder.norm_sq_eq x.precoder
    have h2 : ‖x.precoder.priv k‖ ^ 2 ≤ ∑ j : κ, ‖x.precoder.priv j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : κ ↦ ‖x.precoder.priv j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    linarith [sq_nonneg ‖x.precoder.common‖]
  have hSk : ∀ k : κ, ∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2 ≤ S := fun k ↦
    Finset.single_le_sum (f := fun j : κ ↦ ∑ m : ι, ‖(hHat j).ofLp m‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have ha_le : ∀ k : κ, x.commonSinrSlack k ≤ B := by
    intro k
    have hden : σnSq ≤ commonInterference (hHat k) δfb δce x.precoder + σnSq := by
      linarith [commonInterference_nonneg (hHat k) δfb δce x.precoder]
    have hq_nonneg := quadForm_effectiveFeedbackMatrix_nonneg (hHat k) δfb x.precoder.common
    have hq_le := quadForm_effectiveFeedbackMatrix_le (hHat k) δfb x.precoder.common
    calc
      x.commonSinrSlack k
        ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common /
            (commonInterference (hHat k) δfb δce x.precoder + σnSq) := hcommSinr k
      _ ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) x.precoder.common / σnSq :=
          div_le_div_of_nonneg_left hq_nonneg hσ hden
      _ ≤ ((∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2) * ‖x.precoder.common‖ ^ 2) / σnSq :=
          div_le_div_of_nonneg_right hq_le hσ.le
      _ ≤ (S * Pt) / σnSq :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hSk k) hcomm_vec (sq_nonneg _) hS) hσ.le
  have hb_le : ∀ k : κ, x.privSinrSlack k ≤ B := by
    intro k
    have hden : σnSq ≤ privateInterference (hHat k) δfb δce k x.precoder + σnSq := by
      linarith [privateInterference_nonneg (hHat k) δfb δce k x.precoder]
    have hq_nonneg := quadForm_effectiveFeedbackMatrix_nonneg (hHat k) δfb (x.precoder.priv k)
    have hq_le := quadForm_effectiveFeedbackMatrix_le (hHat k) δfb (x.precoder.priv k)
    calc
      x.privSinrSlack k
        ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) /
            (privateInterference (hHat k) δfb δce k x.precoder + σnSq) := hprivSinr k
      _ ≤ quadForm (effectiveFeedbackMatrix (hHat k) δfb) (x.precoder.priv k) / σnSq :=
          div_le_div_of_nonneg_left hq_nonneg hσ hden
      _ ≤ ((∑ m : ι, ‖(hHat k).ofLp m‖ ^ 2) * ‖x.precoder.priv k‖ ^ 2) / σnSq :=
          div_le_div_of_nonneg_right hq_le hσ.le
      _ ≤ (S * Pt) / σnSq :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hSk k) (hpriv_vec k) (sq_nonneg _) hS) hσ.le
  have hc_le : ∀ k : κ, x.commonShare k ≤ L := by
    intro k
    have hsingle : x.commonShare k ≤ ∑ j : κ, x.commonShare j :=
      Finset.single_le_sum (fun j _ ↦ hshare j) (Finset.mem_univ k)
    have h1a : 0 < 1 + x.commonSinrSlack k := by linarith [(hslack k).1]
    have hlog : Real.logb 2 (1 + x.commonSinrSlack k) ≤ L :=
      Real.logb_le_logb_of_le one_lt_two h1a (by linarith [ha_le k])
    exact hsingle.trans ((hcommRate k).trans hlog)
  have hr_le : ∀ k : κ, x.privRateSlack k ≤ L := by
    intro k
    have h1b : 0 < 1 + x.privSinrSlack k := by linarith [(hslack k).2.1]
    have hlog : Real.logb 2 (1 + x.privSinrSlack k) ≤ L :=
      Real.logb_le_logb_of_le one_lt_two h1b (by linarith [hb_le k])
    exact (hprivRate k).trans hlog
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt hR_arg, SCAVariables.norm_sq_eq]
  have hsum_le :
      ∑ k : κ,
        (x.commonShare k ^ 2 + x.privRateSlack k ^ 2 +
          x.commonSinrSlack k ^ 2 + x.privSinrSlack k ^ 2) ≤
      Fintype.card κ * (2 * L ^ 2 + 2 * B ^ 2) := by
    calc
      ∑ k : κ,
          (x.commonShare k ^ 2 + x.privRateSlack k ^ 2 +
            x.commonSinrSlack k ^ 2 + x.privSinrSlack k ^ 2)
        ≤ ∑ _k : κ, (2 * L ^ 2 + 2 * B ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hc2 : x.commonShare k ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (hshare k) (hc_le k) 2
          have hr2 : x.privRateSlack k ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (hslack k).2.2 (hr_le k) 2
          have ha2 : x.commonSinrSlack k ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (hslack k).1 (ha_le k) 2
          have hb2 : x.privSinrSlack k ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (hslack k).2.1 (hb_le k) 2
          linarith
      _ = Fintype.card κ * (2 * L ^ 2 + 2 * B ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Bolzano–Weierstrass subsequential convergence of SCA iterates (`Remark 4`): for `0 < σnSq` and
`0 ≤ Pt`, every SCA sequence initialized from a positive-SINR `P₄`-feasible point admits a
convergent subsequence `x ∘ φ → xStar` in `SCAVariables ι κ`. -/
theorem exists_subseq_tendsto_of_scaSeq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 ≤ Pt) {rTarget : κ → ℝ} {η : ℝ}
    {x : ℕ → SCAVariables ι κ}
    (hinit : IsFeasibleP4Vars hHat δfb δce σnSq Pt (x 0))
    (hcomm0 : ∀ k : κ, 0 < (x 0).commonSinrSlack k)
    (hpriv0 : ∀ k : κ, 0 < (x 0).privSinrSlack k)
    (hstep : ∀ n : ℕ, IsOptimalP5 hHat δfb δce σnSq Pt rTarget η (x n) (x (n + 1))) :
    ∃ xStar : SCAVariables ι κ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 xStar) := by
  have : ProperSpace (SCAVariables ι κ) := FiniteDimensional.proper ℝ (SCAVariables ι κ)
  obtain ⟨R, hR⟩ := exists_norm_le_of_isFeasibleP4Vars hHat δfb δce hσ hPt
  have hmem : ∀ n : ℕ, x n ∈ Metric.closedBall (0 : SCAVariables ι κ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR (x n) (scaSeq_isFeasibleP4Vars hσ hinit hcomm0 hpriv0 hstep n)
  obtain ⟨xStar, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : SCAVariables ι κ) R).tendsto_subseq hmem
  exact ⟨xStar, φ, hφ, hlim⟩

/-! ### Automatic Slater Condition for the Limit Convex Subproblem `P₅(xStar)` -/

/-- Strict feasibility (Slater interior condition) for the convex SCA subproblem `P₅` around
reference iterate `ref`. -/
@[expose] noncomputable def IsStrictFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) : Prop :=
  (∀ k : κ, 0 < x.commonShare k) ∧
    (∀ m : ι, perFeedPower x.precoder m < Pt / Fintype.card ι) ∧
    (∀ k : κ, 0 < x.commonSinrSlack k ∧ 0 < x.privSinrSlack k ∧ 0 < x.privRateSlack k) ∧
    (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq <
      quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
        (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
    (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq <
      quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
        (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
    (∀ k : κ,
      ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.commonSinrSlack k)),
        x.commonSinrSlack k - socV (ref.commonSinrSlack k) +
          (∑ j : κ, x.commonShare j) * Real.log 2] : Fin 2 → ℝ)‖ <
      x.commonSinrSlack k + socV (ref.commonSinrSlack k) -
        (∑ j : κ, x.commonShare j) * Real.log 2) ∧
    (∀ k : κ,
      ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.privSinrSlack k)),
        x.privSinrSlack k - socV (ref.privSinrSlack k) +
          x.privRateSlack k * Real.log 2] : Fin 2 → ℝ)‖ <
      x.privSinrSlack k + socV (ref.privSinrSlack k) -
        x.privRateSlack k * Real.log 2)

/-- Definitional unfolding lemma for `IsStrictFeasibleP5`. -/
theorem isStrictFeasibleP5_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    IsStrictFeasibleP5 hHat δfb δce σnSq Pt ref x =
      ((∀ k : κ, 0 < x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m < Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 < x.commonSinrSlack k ∧ 0 < x.privSinrSlack k ∧ 0 < x.privRateSlack k) ∧
        (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq <
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
            (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
        (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq <
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
            (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
        (∀ k : κ,
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.commonSinrSlack k)),
            x.commonSinrSlack k - socV (ref.commonSinrSlack k) +
              (∑ j : κ, x.commonShare j) * Real.log 2] : Fin 2 → ℝ)‖ <
          x.commonSinrSlack k + socV (ref.commonSinrSlack k) -
            (∑ j : κ, x.commonShare j) * Real.log 2) ∧
        (∀ k : κ,
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.privSinrSlack k)),
            x.privSinrSlack k - socV (ref.privSinrSlack k) +
              x.privRateSlack k * Real.log 2] : Fin 2 → ℝ)‖ <
          x.privSinrSlack k + socV (ref.privSinrSlack k) -
            x.privRateSlack k * Real.log 2)) :=
  rfl

/-- Characterization of `IsStrictFeasibleP5` in terms of its seven strict constraint families. -/
@[simp, grind =]
theorem isStrictFeasibleP5_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce σnSq Pt : ℝ)
    (ref x : SCAVariables ι κ) :
    IsStrictFeasibleP5 hHat δfb δce σnSq Pt ref x ↔
      (∀ k : κ, 0 < x.commonShare k) ∧
        (∀ m : ι, perFeedPower x.precoder m < Pt / Fintype.card ι) ∧
        (∀ k : κ, 0 < x.commonSinrSlack k ∧ 0 < x.privSinrSlack k ∧ 0 < x.privRateSlack k) ∧
        (∀ k : κ, commonInterference (hHat k) δfb δce x.precoder + σnSq <
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) ref.precoder.common
            (ref.commonSinrSlack k) x.precoder.common (x.commonSinrSlack k)) ∧
        (∀ k : κ, privateInterference (hHat k) δfb δce k x.precoder + σnSq <
          quadOverLinTaylor (effectiveFeedbackMatrix (hHat k) δfb) (ref.precoder.priv k)
            (ref.privSinrSlack k) (x.precoder.priv k) (x.privSinrSlack k)) ∧
        (∀ k : κ,
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.commonSinrSlack k)),
            x.commonSinrSlack k - socV (ref.commonSinrSlack k) +
              (∑ j : κ, x.commonShare j) * Real.log 2] : Fin 2 → ℝ)‖ <
          x.commonSinrSlack k + socV (ref.commonSinrSlack k) -
            (∑ j : κ, x.commonShare j) * Real.log 2) ∧
        (∀ k : κ,
          ‖WithLp.toLp 2 (![2 * Real.sqrt (socU (ref.privSinrSlack k)),
            x.privSinrSlack k - socV (ref.privSinrSlack k) +
              x.privRateSlack k * Real.log 2] : Fin 2 → ℝ)‖ <
          x.privSinrSlack k + socV (ref.privSinrSlack k) -
            x.privRateSlack k * Real.log 2) :=
  Iff.rfl

/-- Every strictly feasible point of `P₅` is feasible for `P₅`. -/
theorem isFeasibleP5_of_isStrictFeasibleP5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb δce σnSq Pt : ℝ}
    {ref x : SCAVariables ι κ} (hx : IsStrictFeasibleP5 hHat δfb δce σnSq Pt ref x) :
    IsFeasibleP5 hHat δfb δce σnSq Pt ref x := by
  rcases (isStrictFeasibleP5_iff hHat δfb δce σnSq Pt ref x).mp hx with
    ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact (isFeasibleP5_iff hHat δfb δce σnSq Pt ref x).mpr
    ⟨fun k ↦ (h1 k).le, fun m ↦ (h2 m).le,
      fun k ↦ ⟨(h3 k).1.le, (h3 k).2.1.le, (h3 k).2.2.le⟩,
      fun k ↦ (h4 k).le, fun k ↦ (h5 k).le, fun k ↦ (h6 k).le, fun k ↦ (h7 k).le⟩

private lemma quadOverLinTaylor_scale_self {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (p₀ : EuclideanSpace ℂ ι) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (c₁ c₂ : ℝ) :
    quadOverLinTaylor M p₀ a₀ (c₁ • p₀) (c₂ * a₀) =
      (2 * c₁ - c₂) * (quadForm M p₀ / a₀) := by
  rw [quadOverLinTaylor_def, quadForm_def]
  have hp : (c₁ • p₀).ofLp = (c₁ : ℂ) • p₀.ofLp := by
    ext m
    simp [Complex.real_smul]
  rw [hp, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  field_simp

private lemma strictSOCRateBound_of_quarter_shrink {a₀ rateLn2 : ℝ} (ha₀ : 0 < a₀)
    (hr_pos : 0 < rateLn2) (hr_lt : rateLn2 < (2 / 3) * (a₀ / (1 + a₀))) :
    ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀),
      (3 / 4 : ℝ) * a₀ - socV a₀ + rateLn2] : Fin 2 → ℝ)‖ <
    (3 / 4 : ℝ) * a₀ + socV a₀ - rateLn2 := by
  have h1a₀ : 0 < 1 + a₀ := by linarith
  have hlog_ge : a₀ / (1 + a₀) ≤ Real.log (1 + a₀) := by
    have h := Real.one_sub_inv_le_log_of_pos h1a₀
    have hid : 1 - (1 + a₀)⁻¹ = a₀ / (1 + a₀) := by
      field_simp
      ring
    linarith
  have hfrac_pos : 0 < a₀ / (1 + a₀) := div_pos ha₀ h1a₀
  have hv_pos : 0 < socV a₀ - rateLn2 := by
    rw [socV_def]
    linarith
  have hu_nonneg : 0 ≤ socU a₀ := by
    rw [socU_def]
    positivity
  have hrhs_pos : 0 < (3 / 4 : ℝ) * a₀ + socV a₀ - rateLn2 := by linarith
  have hmul : socU a₀ < ((3 / 4 : ℝ) * a₀) * (socV a₀ - rateLn2) := by
    rw [socU_def, socV_def]
    have hdiff :
        ((3 / 4 : ℝ) * a₀) * (Real.log (1 + a₀) + a₀ / (1 + a₀) - rateLn2) -
          a₀ ^ 2 / (1 + a₀) =
        (3 / 4 : ℝ) * a₀ * ((Real.log (1 + a₀) - a₀ / (1 + a₀)) +
          ((2 / 3 : ℝ) * (a₀ / (1 + a₀)) - rateLn2)) := by
      ring
    have hpos1 : 0 ≤ Real.log (1 + a₀) - a₀ / (1 + a₀) := sub_nonneg.mpr hlog_ge
    have hpos2 : 0 < (2 / 3 : ℝ) * (a₀ / (1 + a₀)) - rateLn2 := sub_pos.mpr hr_lt
    have hprod :
        0 < (3 / 4 : ℝ) * a₀ * ((Real.log (1 + a₀) - a₀ / (1 + a₀)) +
          ((2 / 3 : ℝ) * (a₀ / (1 + a₀)) - rateLn2)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  refine (sq_lt_sq₀ (norm_nonneg _) hrhs_pos.le).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hu_nonneg]
  nlinarith

/-- Automatic Slater feasibility of the convex SCA subproblem `P₅(xStar)` (`Remark 4`): whenever
`0 < σnSq`, `0 < Pt`, and `xStar` is `P₄`-feasible with strictly positive common and private SINR
slacks, there exists a strictly feasible interior point `xSl` of `P₅(xStar)`. -/
theorem exists_isStrictFeasibleP5_of_pos_sinr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq Pt : ℝ}
    (hσ : 0 < σnSq) (hPt : 0 < Pt) {xStar : SCAVariables ι κ}
    (hx : IsFeasibleP4Vars hHat δfb δce σnSq Pt xStar)
    (hcomm : ∀ k : κ, 0 < xStar.commonSinrSlack k)
    (hpriv : ∀ k : κ, 0 < xStar.privSinrSlack k) :
    ∃ xSl : SCAVariables ι κ, IsStrictFeasibleP5 hHat δfb δce σnSq Pt xStar xSl := by
  let γ : κ → ℝ := fun k ↦
    min (xStar.commonSinrSlack k / (1 + xStar.commonSinrSlack k))
      (xStar.privSinrSlack k / (1 + xStar.privSinrSlack k))
  have hγ_pos : ∀ k : κ, 0 < γ k := fun k ↦
    lt_min (div_pos (hcomm k) (by linarith [hcomm k]))
      (div_pos (hpriv k) (by linarith [hpriv k]))
  let M : ℝ := 1 + ∑ k : κ, (γ k)⁻¹
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hγ_pos k).le)
  have hM_gt : ∀ k : κ, 1 / M < γ k := by
    intro k
    have hle : (γ k)⁻¹ ≤ ∑ j : κ, (γ j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hγ_pos j).le) (Finset.mem_univ k)
    have hlt : (γ k)⁻¹ < M := by linarith
    refine (div_lt_iff₀ hM_pos).mpr ?_
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ (hγ_pos k)).mp hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δc : ℝ := 1 / (2 * M * (1 + Fintype.card κ) * Real.log 2)
  let δp : ℝ := 1 / (2 * M * Real.log 2)
  have hδc_pos : 0 < δc := by positivity
  have hδp_pos : 0 < δp := by positivity
  let xSl : SCAVariables ι κ :=
    { precoder := (11 / 12 : ℝ) • xStar.precoder
      commonShare := fun _ ↦ δc
      privRateSlack := fun _ ↦ δp
      commonSinrSlack := fun k ↦ (3 / 4 : ℝ) * xStar.commonSinrSlack k
      privSinrSlack := fun k ↦ (3 / 4 : ℝ) * xStar.privSinrSlack k }
  rcases (isFeasibleP4Vars_iff hHat δfb δce σnSq Pt xStar).mp hx with
    ⟨_, hpow, _, _, hcommSinr, _, hprivSinr⟩
  refine ⟨xSl, ?_⟩
  refine (isStrictFeasibleP5_iff hHat δfb δce σnSq Pt xStar xSl).mpr
    ⟨fun _ ↦ hδc_pos, fun m ↦ ?_,
      fun k ↦ ⟨mul_pos (by norm_num) (hcomm k), mul_pos (by norm_num) (hpriv k), hδp_pos⟩,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [xSl]
    rw [perFeedPower_smul_real]
    have hcard_pos : (0 : ℝ) < Fintype.card ι :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨m⟩)
    have hcap_pos : 0 < Pt / Fintype.card ι := div_pos hPt hcard_pos
    have hle : perFeedPower xStar.precoder m ≤ Pt / Fintype.card ι := hpow m
    nlinarith
  · dsimp only [xSl]
    rw [commonInterference_smul_real, RSMAPrecoder.smul_common,
      quadOverLinTaylor_scale_self _ _ (hcomm k).ne']
    have hden_pos : 0 < commonInterference (hHat k) δfb δce xStar.precoder + σnSq := by
      linarith [commonInterference_nonneg (hHat k) δfb δce xStar.precoder]
    have hsinr_le := (le_div_iff₀ hden_pos).mp (hcommSinr k)
    have hratio :
        commonInterference (hHat k) δfb δce xStar.precoder + σnSq ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) xStar.precoder.common /
            xStar.commonSinrSlack k := by
      rw [le_div_iff₀ (hcomm k)]
      linarith
    have hci_nonneg := commonInterference_nonneg (hHat k) δfb δce xStar.precoder
    nlinarith
  · dsimp only [xSl]
    rw [privateInterference_smul_real, RSMAPrecoder.smul_priv,
      quadOverLinTaylor_scale_self _ _ (hpriv k).ne']
    have hden_pos : 0 < privateInterference (hHat k) δfb δce k xStar.precoder + σnSq := by
      linarith [privateInterference_nonneg (hHat k) δfb δce k xStar.precoder]
    have hsinr_le := (le_div_iff₀ hden_pos).mp (hprivSinr k)
    have hratio :
        privateInterference (hHat k) δfb δce k xStar.precoder + σnSq ≤
          quadForm (effectiveFeedbackMatrix (hHat k) δfb) (xStar.precoder.priv k) /
            xStar.privSinrSlack k := by
      rw [le_div_iff₀ (hpriv k)]
      linarith
    have hpi_nonneg := privateInterference_nonneg (hHat k) δfb δce k xStar.precoder
    nlinarith
  · dsimp only [xSl]
    have hsum_pos : 0 < (∑ _j : κ, δc) * Real.log 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_pos : (0 : ℝ) < Fintype.card κ :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩)
      positivity
    have hsum_lt : (∑ _j : κ, δc) * Real.log 2 < (2 / 3 : ℝ) * (xStar.commonSinrSlack k /
        (1 + xStar.commonSinrSlack k)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      set Y : ℝ := xStar.commonSinrSlack k / (1 + xStar.commonSinrSlack k)
      have hcalc : (Fintype.card κ : ℝ) * δc * Real.log 2 < 1 / (2 * M) := by
        dsimp only [δc]
        have h1 : (Fintype.card κ : ℝ) * (1 / (2 * M * (1 + Fintype.card κ) * Real.log 2)) *
            Real.log 2 = Fintype.card κ / (2 * M * (1 + Fintype.card κ)) := by
          field_simp
        rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hk_nonneg : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
        nlinarith
      have hγ_le : γ k ≤ Y := min_le_left _ _
      have hM_lt : 1 / M < Y := (hM_gt k).trans_le hγ_le
      have h1M_pos : 0 < 1 / M := div_pos zero_lt_one hM_pos
      have hhalf : 1 / (2 * M) = (1 / 2 : ℝ) * (1 / M) := by ring_nf
      linarith
    exact strictSOCRateBound_of_quarter_shrink (hcomm k) hsum_pos hsum_lt
  · dsimp only [xSl]
    have hr_pos : 0 < δp * Real.log 2 := mul_pos hδp_pos hlog2
    have hr_lt : δp * Real.log 2 < (2 / 3 : ℝ) * (xStar.privSinrSlack k /
        (1 + xStar.privSinrSlack k)) := by
      set Y : ℝ := xStar.privSinrSlack k / (1 + xStar.privSinrSlack k)
      have hcalc : δp * Real.log 2 = 1 / (2 * M) := by
        dsimp only [δp]
        field_simp
      have hγ_le : γ k ≤ Y := min_le_right _ _
      have hM_lt : 1 / M < Y := (hM_gt k).trans_le hγ_le
      have h1M_pos : 0 < 1 / M := div_pos zero_lt_one hM_pos
      have hhalf : 1 / (2 * M) = (1 / 2 : ℝ) * (1 / M) := by ring_nf
      linarith
    exact strictSOCRateBound_of_quarter_shrink (hpriv k) hr_pos hr_lt

/-! ### Fréchet Differentiability and Active-Constraint Derivative Scaling at `xStar` -/

private lemma isBoundedLinearMap_precoder {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsBoundedLinearMap ℝ (SCAVariables.precoder : SCAVariables ι κ → RSMAPrecoder ι κ) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [one_mul] using SCAVariables.norm_precoder_le x⟩

private lemma isBoundedLinearMap_commonPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖x.precoder.common‖ ^ 2 ≤ ‖x.precoder‖ ^ 2 := by
      rw [RSMAPrecoder.norm_sq_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : ‖x.precoder‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2
    exact h1.trans h2⟩

private lemma isBoundedLinearMap_privPrecoder {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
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
    have h2 : ‖x.precoder‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (SCAVariables.norm_precoder_le x) 2
    exact h1.trans h2⟩

private lemma isBoundedLinearMap_commonShare {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.commonShare k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_commonShare_le x k⟩

private lemma isBoundedLinearMap_privRateSlack {ι κ : Type*} [Fintype ι] [Fintype κ] (k : κ) :
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.privRateSlack k) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun x ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using SCAVariables.abs_privRateSlack_le x k⟩

private lemma isBoundedLinearMap_coordComplex {ι : Type*} [Fintype ι] (m : ι) :
    IsBoundedLinearMap ℝ (fun p : EuclideanSpace ℂ ι ↦ p.ofLp m) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨1, zero_lt_one, fun p ↦ by
    rw [one_mul]
    exact PiLp.norm_apply_le p m⟩

/-- Fréchet differentiability of the regularized SCA objective `scaObjective rTarget η` at any
`xStar : SCAVariables ι κ`. -/
theorem differentiableAt_scaObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rTarget : κ → ℝ) (η : ℝ) (xStar : SCAVariables ι κ) :
    DifferentiableAt ℝ (scaObjective rTarget η) xStar := by
  have hsum :
      DifferentiableAt ℝ
        (fun x : SCAVariables ι κ ↦
          ∑ j : κ, (rTarget j - (x.commonShare j + x.privRateSlack j)) ^ 2) xStar := by
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact ((differentiableAt_const (rTarget j)).sub
      ((isBoundedLinearMap_commonShare j).hasFDerivAt.differentiableAt.add
        (isBoundedLinearMap_privRateSlack j).hasFDerivAt.differentiableAt)).pow 2
  have hnorm :
      DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ ‖x.precoder‖ ^ 2) xStar :=
    ((isBoundedLinearMap_precoder (ι := ι) (κ := κ)).hasFDerivAt.norm_sq).differentiableAt
  exact ((differentiableAt_const η).mul hsum).add ((differentiableAt_const (1 - η)).mul hnorm)

/-- Fréchet differentiability of the per-antenna-feed transmit power `x ↦ perFeedPower x.precoder m`
at any `xStar : SCAVariables ι κ`. -/
theorem differentiableAt_perFeedPower {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι) (xStar : SCAVariables ι κ) :
    DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ perFeedPower x.precoder m) xStar := by
  have hcomm : IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common.ofLp m) :=
    (isBoundedLinearMap_coordComplex m).comp isBoundedLinearMap_commonPrecoder
  have hpriv : ∀ k : κ,
    IsBoundedLinearMap ℝ (fun x : SCAVariables ι κ ↦ (x.precoder.priv k).ofLp m) :=
    fun k ↦ (isBoundedLinearMap_coordComplex m).comp (isBoundedLinearMap_privPrecoder k)
  refine (hcomm.hasFDerivAt.norm_sq).differentiableAt.add ?_
  exact DifferentiableAt.fun_sum fun k _ ↦ (hpriv k).hasFDerivAt.norm_sq.differentiableAt

private lemma isBoundedLinearMap_starMulEntry {ι : Type*} [Fintype ι] (c : ℂ) (i : ι) :
    IsBoundedLinearMap ℝ (fun p : EuclideanSpace ℂ ι ↦ star (p.ofLp i) * c) where
  map_add p q := by
    simp only [PiLp.add_apply, star_add]
    ring
  map_smul r p := by
    simp only [PiLp.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    ring
  bound := ⟨‖c‖ + 1, by positivity, fun p ↦ by
    simp only [norm_mul, norm_star]
    have hp : ‖p.ofLp i‖ ≤ ‖p‖ := PiLp.norm_apply_le p i
    nlinarith [norm_nonneg c, norm_nonneg (p.ofLp i)]⟩

/-- Fréchet differentiability of the Hermitian quadratic form `quadForm M` on
`EuclideanSpace ℂ ι`. -/
theorem differentiableAt_quadForm {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (p₀ : EuclideanSpace ℂ ι) :
    DifferentiableAt ℝ (quadForm M) p₀ := by
  have hfn :
      quadForm M =
        fun p : EuclideanSpace ℂ ι ↦
          ∑ i : ι, ∑ j : ι, Complex.reCLM (star (p.ofLp i) * M i j * p.ofLp j) := by
    ext p
    rw [quadForm_def]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      Complex.reCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [hfn]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact Complex.reCLM.hasFDerivAt.differentiableAt.comp p₀
    ((isBoundedLinearMap_starMulEntry (M i j) i).hasFDerivAt.differentiableAt.mul
      (isBoundedLinearMap_coordComplex j).hasFDerivAt.differentiableAt)

/-- Fréchet differentiability of the common-stream interference power
`x ↦ commonInterference hHat δfb δce x.precoder` at any `xStar : SCAVariables ι κ`. -/
theorem differentiableAt_commonInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (xStar : SCAVariables ι κ) :
    DifferentiableAt ℝ
      (fun x : SCAVariables ι κ ↦ commonInterference hHat δfb δce x.precoder) xStar := by
  have hc : DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common) xStar :=
    (isBoundedLinearMap_commonPrecoder (ι := ι) (κ := κ)).hasFDerivAt.differentiableAt
  have hp : ∀ j : κ, DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ x.precoder.priv j) xStar :=
    fun j ↦ (isBoundedLinearMap_privPrecoder (ι := ι) j).hasFDerivAt.differentiableAt
  have h1 := ((differentiableAt_quadForm (effectiveSelfInterfMatrix hHat δfb δce)
    xStar.precoder.common).comp xStar hc).hasFDerivAt
  have h2 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset κ)) fun j _ ↦
    ((differentiableAt_quadForm (effectiveSelfInterfMatrix hHat δfb δce)
      (xStar.precoder.priv j)).comp xStar (hp j)).hasFDerivAt
  have h3 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset κ)) fun j _ ↦
    ((differentiableAt_quadForm (effectiveFeedbackMatrix hHat δfb)
      (xStar.precoder.priv j)).comp xStar (hp j)).hasFDerivAt
  exact ((h1.add h2).add h3).differentiableAt

/-- Fréchet differentiability of the private-stream interference power
`x ↦ privateInterference hHat δfb δce k x.precoder` at any `xStar : SCAVariables ι κ`. -/
theorem differentiableAt_privateInterference {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ)
    (xStar : SCAVariables ι κ) :
    DifferentiableAt ℝ
      (fun x : SCAVariables ι κ ↦ privateInterference hHat δfb δce k x.precoder) xStar := by
  have hc : DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ x.precoder.common) xStar :=
    (isBoundedLinearMap_commonPrecoder (ι := ι) (κ := κ)).hasFDerivAt.differentiableAt
  have hp : ∀ j : κ, DifferentiableAt ℝ (fun x : SCAVariables ι κ ↦ x.precoder.priv j) xStar :=
    fun j ↦ (isBoundedLinearMap_privPrecoder (ι := ι) j).hasFDerivAt.differentiableAt
  have h1 := ((differentiableAt_quadForm (effectiveSelfInterfMatrix hHat δfb δce)
    xStar.precoder.common).comp xStar hc).hasFDerivAt
  have h2 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset κ)) fun j _ ↦
    ((differentiableAt_quadForm (effectiveSelfInterfMatrix hHat δfb δce)
      (xStar.precoder.priv j)).comp xStar (hp j)).hasFDerivAt
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ.erase k) fun j _ ↦
    ((differentiableAt_quadForm (effectiveFeedbackMatrix hHat δfb)
      (xStar.precoder.priv j)).comp xStar (hp j)).hasFDerivAt
  exact ((h1.add h2).add h3).differentiableAt

/-- Fréchet differentiability of a quadratic-over-linear ratio `x ↦ quadForm M (proj x) / slack x`
at `xStar` when `0 < slack xStar`. -/
theorem differentiableAt_quadOverLin_div {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Matrix ι ι ℂ) {proj : E → EuclideanSpace ℂ ι}
    {slack : E → ℝ} {xStar : E}
    (hproj : DifferentiableAt ℝ proj xStar) (hslack : DifferentiableAt ℝ slack xStar)
    (hsl : 0 < slack xStar) :
    DifferentiableAt ℝ (fun x : E ↦ quadForm M (proj x) / slack x) xStar := by
  have hnum : DifferentiableAt ℝ (fun x : E ↦ quadForm M (proj x)) xStar :=
    (differentiableAt_quadForm M (proj xStar)).comp xStar hproj
  exact (hnum.mul (hslack.inv hsl.ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)

private noncomputable def quadFormGradCLM {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (p₀ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ 2 * (star p₀.ofLp ⬝ᵥ M.mulVec h.ofLp).re
      map_add' := fun h₁ h₂ ↦ by
        have hvec : (h₁ + h₂).ofLp = h₁.ofLp + h₂.ofLp := rfl
        rw [hvec, Matrix.mulVec_add, dotProduct_add, Complex.add_re]
        ring
      map_smul' := fun r h ↦ by
        have hvec : (r • h).ofLp = (r : ℂ) • h.ofLp := by
          ext i
          simp [Complex.real_smul]
        rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul]
        ring }
    (2 * ∑ i : ι, ∑ j : ι, ‖p₀.ofLp i‖ * ‖M i j‖)
    (fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul,
        Nat.abs_ofNat]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_two : (0 : ℝ) ≤ 2)
      have habs : |(star p₀.ofLp ⬝ᵥ M.mulVec h.ofLp).re| ≤ ‖star p₀.ofLp ⬝ᵥ M.mulVec h.ofLp‖ :=
        Complex.abs_re_le_norm _
      refine habs.trans ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc
        ‖∑ i : ι, ∑ j : ι, star (p₀.ofLp i) * (M i j * h.ofLp j)‖
          ≤ ∑ i : ι, ‖∑ j : ι, star (p₀.ofLp i) * (M i j * h.ofLp j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : ι, ∑ j : ι, ‖star (p₀.ofLp i) * (M i j * h.ofLp j)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ ≤ (∑ i : ι, ∑ j : ι, ‖p₀.ofLp i‖ * ‖M i j‖) * ‖h‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [norm_mul, norm_star]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h j) (norm_nonneg _))
            (norm_nonneg _))

private lemma re_dotProduct_mulVec_comm_hermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    (star u.ofLp ⬝ᵥ M.mulVec v.ofLp).re = (star v.ofLp ⬝ᵥ M.mulVec u.ofLp).re := by
  have hconj : star (star v.ofLp ⬝ᵥ M.mulVec u.ofLp) = star u.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hM i j
    rw [hij]
    ring
  simpa using congrArg Complex.re hconj.symm

private lemma quadForm_add_smul_hermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (p₀ h : EuclideanSpace ℂ ι) (t : ℝ) :
    quadForm M (p₀ + t • h) =
      quadForm M p₀ + (quadFormGradCLM M p₀ h) * t + (quadForm M h) * t ^ 2 := by
  rw [quadForm_def, quadForm_def, quadForm_def]
  have hvec : (p₀ + t • h).ofLp = p₀.ofLp + (t : ℂ) • h.ofLp := by
    ext i
    simp [Complex.real_smul]
  have hstar : star (p₀ + t • h).ofLp = star p₀.ofLp + (t : ℂ) • star h.ofLp := by
    rw [hvec, star_add, star_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hmul : M.mulVec (p₀ + t • h).ofLp = M.mulVec p₀.ofLp + (t : ℂ) • M.mulVec h.ofLp := by
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hstar, hmul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, quadFormGradCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [re_dotProduct_mulVec_comm_hermitian hM h p₀]
  ring

private lemma hasFDerivAt_quadForm_of_isHermitian {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (p₀ : EuclideanSpace ℂ ι) :
    HasFDerivAt (quadForm M) (quadFormGradCLM M p₀) p₀ := by
  have hd : DifferentiableAt ℝ (quadForm M) p₀ := differentiableAt_quadForm M p₀
  have hgrad : fderiv ℝ (quadForm M) p₀ = quadFormGradCLM M p₀ := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hline : HasDerivAt (fun t : ℝ ↦ quadForm M (p₀ + t • h))
        (fderiv ℝ (quadForm M) p₀ h) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ p₀ + t • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add p₀
      have hd0 : HasFDerivAt (quadForm M) (fderiv ℝ (quadForm M) p₀) (p₀ + (0 : ℝ) • h) := by
        simpa using hd.hasFDerivAt
      exact hd0.comp_hasDerivAt (0 : ℝ) harg
    have hpoly : HasDerivAt (fun t : ℝ ↦ quadForm M (p₀ + t • h))
        (quadFormGradCLM M p₀ h) 0 := by
      have hquad :
          (fun t : ℝ ↦ quadForm M (p₀ + t • h)) =
            fun t : ℝ ↦
              quadForm M p₀ + (quadFormGradCLM M p₀ h) * t + (quadForm M h) * t ^ 2 := by
        ext t
        exact quadForm_add_smul_hermitian hM p₀ h t
      rw [hquad]
      have h1 : HasDerivAt (fun t : ℝ ↦ (quadFormGradCLM M p₀ h) * t)
          (quadFormGradCLM M p₀ h) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (quadFormGradCLM M p₀ h)
      have h2 : HasDerivAt (fun t : ℝ ↦ (quadForm M h) * t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (quadForm M h)
      have h12 :
          HasDerivAt (fun t : ℝ ↦ quadForm M p₀ + (quadFormGradCLM M p₀ h) * t +
            (quadForm M h) * t ^ 2) ((quadFormGradCLM M p₀ h) + 0) 0 :=
        (h1.const_add (quadForm M p₀)).add h2
      simpa only [add_zero] using h12
    exact hline.unique hpoly
  rw [← hgrad]
  exact hd.hasFDerivAt

/-- Exact Fréchet derivative agreement at `xStar` between the affine quadratic-over-linear Taylor
minorant `quadOverLinTaylor M (proj xStar) (slack xStar) (proj x) (slack x)` and the true
quadratic-over-linear ratio `quadForm M (proj x) / slack x` when `M` is Hermitian and
`0 < slack xStar`. -/
theorem fderiv_quadOverLinTaylor_eq_fderiv_quadOverLin_div {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {proj : E → EuclideanSpace ℂ ι} {slack : E → ℝ}
    {xStar : E}
    (hproj : DifferentiableAt ℝ proj xStar) (hslack : DifferentiableAt ℝ slack xStar)
    (hsl : 0 < slack xStar) :
    fderiv ℝ (fun x : E ↦
      quadOverLinTaylor M (proj xStar) (slack xStar) (proj x) (slack x)) xStar =
    fderiv ℝ (fun x : E ↦ quadForm M (proj x) / slack x) xStar := by
  let p₀ := proj xStar
  let a₀ := slack xStar
  let L : (EuclideanSpace ℂ ι × ℝ) →L[ℝ] ℝ :=
    ((1 / a₀) • (quadFormGradCLM M p₀).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ ι) ℝ)) -
      ((quadForm M p₀ / a₀ ^ 2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ ι) ℝ)
  have hL_apply : ∀ q : EuclideanSpace ℂ ι × ℝ,
      L q = quadOverLinTaylor M p₀ a₀ q.1 q.2 := by
    intro q
    simp only [L, quadOverLinTaylor_def, quadFormGradCLM, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    change (1 / a₀) * (2 * (star p₀.ofLp ⬝ᵥ M.mulVec q.1.ofLp).re) -
      (quadForm M p₀ / a₀ ^ 2) * q.2 = _
    ring
  have h1 := L.hasFDerivAt.comp xStar (hproj.hasFDerivAt.prodMk hslack.hasFDerivAt)
  have h2_pair : HasFDerivAt (fun q : EuclideanSpace ℂ ι × ℝ ↦ quadForm M q.1 / q.2) L (p₀,
    a₀) := by
    have hnum := (hasFDerivAt_quadForm_of_isHermitian hM p₀).comp (p₀, a₀)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ ι) ℝ).hasFDerivAt
    have hden := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ ι) ℝ).hasFDerivAt (x := (p₀, a₀))
    have hinv : HasFDerivAt (fun q : EuclideanSpace ℂ ι × ℝ ↦ q.2⁻¹)
        ((-(a₀ ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℂ ι) ℝ) (p₀, a₀) :=
      (hasDerivAt_inv hsl.ne').comp_hasFDerivAt (p₀, a₀) hden
    refine ((hnum.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp only [L, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
    set g := quadFormGradCLM M p₀ q.1
    set c := quadForm M p₀
    have ha₀_ne : a₀ ≠ 0 := hsl.ne'
    change (quadForm M p₀ * (-(a₀ ^ 2)⁻¹ * q.2) + a₀⁻¹ * g) =
      (1 / a₀ * g - c / a₀ ^ 2 * q.2)
    field_simp
    ring
  have h2 := h2_pair.comp xStar (hproj.hasFDerivAt.prodMk hslack.hasFDerivAt)
  have hfn1 :
      (fun x : E ↦ quadOverLinTaylor M p₀ a₀ (proj x) (slack x)) =
        L ∘ fun x ↦ (proj x, slack x) := by
    ext x
    exact (hL_apply (proj x, slack x)).symm
  have hfn2 :
      (fun x : E ↦ quadForm M (proj x) / slack x) =
        (fun q : EuclideanSpace ℂ ι × ℝ ↦ quadForm M q.1 / q.2) ∘ fun x ↦ (proj x, slack x) :=
    rfl
  rw [hfn1, hfn2, h1.fderiv, h2.fderiv]

/-- Signed second-order cone logarithmic rate-bound slack function
`(a + socV a₀ - r - ‖[2 * √(socU a₀), a - socV a₀ + r]‖₂) / Real.log 2`, nonnegative if and only
if `IsSOCRateBound a₀ a r`. -/
@[expose] noncomputable def socRateCon (a₀ a r : ℝ) : ℝ :=
  (a + socV a₀ - r -
    ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + r] : Fin 2 → ℝ)‖) /
  Real.log 2

/-- Definitional unfolding lemma for `socRateCon`. -/
theorem socRateCon_def (a₀ a r : ℝ) :
    socRateCon a₀ a r =
      (a + socV a₀ - r -
        ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), a - socV a₀ + r] : Fin 2 → ℝ)‖) /
      Real.log 2 :=
  rfl

/-- Nonnegativity of `socRateCon a₀ a r` characterizes `IsSOCRateBound a₀ a r`. -/
theorem socRateCon_nonneg_iff_isSOCRateBound (a₀ a r : ℝ) :
    0 ≤ socRateCon a₀ a r ↔ IsSOCRateBound a₀ a r := by
  rw [socRateCon_def, isSOCRateBound_def, div_nonneg_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hlog2.le⟩

private lemma norm_socPair_eq_sqrt {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (y : ℝ) :
    ‖WithLp.toLp 2 (![2 * Real.sqrt (socU a₀), y] : Fin 2 → ℝ)‖ =
      Real.sqrt (4 * socU a₀ + y ^ 2) := by
  have hu : 0 ≤ socU a₀ := by
    rw [socU_def]
    positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hu]
  ring

private lemma hasFDerivAt_socRateCon {a₀ : ℝ} (ha₀ : 0 < a₀) (a rStar : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ socRateCon a₀ q.1 q.2)
      ((1 / Real.log 2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ -
          ((a - socV a₀ + rStar) /
              Real.sqrt (4 * socU a₀ + (a - socV a₀ + rStar) ^ 2)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (a, rStar) := by
  have hu_pos : 0 < socU a₀ := by
    rw [socU_def]
    positivity
  let y : ℝ × ℝ → ℝ := fun q ↦ q.1 - socV a₀ + q.2
  have hy : HasFDerivAt y
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (a, rStar) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const (socV a₀)).add
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have harg_pos : ∀ q : ℝ × ℝ, 0 < 4 * socU a₀ + (y q) ^ 2 := fun q ↦ by positivity
  have hsqrt := ((hy.pow 2).const_add (4 * socU a₀)).sqrt (harg_pos (a, rStar)).ne'
  have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + socV a₀ - q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (a, rStar) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add_const (socV a₀)).sub
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hfun :
      (fun q : ℝ × ℝ ↦ socRateCon a₀ q.1 q.2) =
        fun q : ℝ × ℝ ↦
          (1 / Real.log 2) *
            ((q.1 + socV a₀ - q.2) - Real.sqrt (4 * socU a₀ + (y q) ^ 2)) := by
    ext q
    rw [socRateCon_def, norm_socPair_eq_sqrt ha₀.le (y q), one_div_mul_eq_div]
  rw [hfun]
  refine ((hlin.sub hsqrt).const_mul (1 / Real.log 2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp only [y, smul_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsq_ne : Real.sqrt (4 * socU a₀ + (a - socV a₀ + rStar) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (harg_pos (a, rStar))).ne'
  field_simp
  ring

/-- Fréchet differentiability of the SOC rate-bound function `q ↦ socRateCon a₀ q.1 q.2` at any
point `(a, rStar)` whenever `0 < a₀`. -/
theorem differentiableAt_socRateCon {a₀ : ℝ} (ha₀ : 0 < a₀) (a rStar : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ socRateCon a₀ q.1 q.2) (a, rStar) :=
  (hasFDerivAt_socRateCon ha₀ a rStar).differentiableAt

/-- Active-constraint derivative-scaling identity (`Remark 4`): when `0 < a xStar` and the SOC
rate-bound constraint is active at `xStar` (`r xStar * Real.log 2 = Real.log (1 + a xStar)`), the
Fréchet derivative of `x ↦ socRateCon (a xStar) (a x) (r x * Real.log 2)` at `xStar` is a
positive scalar multiple `2 * (1 + a xStar) / (a xStar + 2)` of the Fréchet derivative of the
original logarithmic rate constraint `x ↦ Real.logb 2 (1 + a x) - r x`. -/
theorem fderiv_socRateCon_eq_fderiv_logb_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {r : E → ℝ} {xStar : E}
    (ha : DifferentiableAt ℝ a xStar) (hr : DifferentiableAt ℝ r xStar)
    (ha₀ : 0 < a xStar) (hact : r xStar * Real.log 2 = Real.log (1 + a xStar)) :
    fderiv ℝ (fun x : E ↦ socRateCon (a xStar) (a x) (r x * Real.log 2)) xStar =
      (2 * (1 + a xStar) / (a xStar + 2)) •
        fderiv ℝ (fun x : E ↦ Real.logb 2 (1 + a x) - r x) xStar := by
  set a₀ := a xStar
  set rStar := r xStar * Real.log 2
  have h1a₀ : 0 < 1 + a₀ := by linarith
  have ha₂ : 0 < a₀ + 2 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy₀ : a₀ - socV a₀ + rStar = a₀ ^ 2 / (1 + a₀) := by
    rw [socV_def, hact]
    field_simp
    ring
  have hsq_arg :
      4 * socU a₀ + (a₀ - socV a₀ + rStar) ^ 2 = (a₀ * (a₀ + 2) / (1 + a₀)) ^ 2 := by
    rw [hy₀, socU_def]
    field_simp
    ring
  have hsqrt₀ :
      Real.sqrt (4 * socU a₀ + (a₀ - socV a₀ + rStar) ^ 2) = a₀ * (a₀ + 2) / (1 + a₀) := by
    rw [hsq_arg, Real.sqrt_sq (by positivity)]
  have hgrad_ratio :
      (a₀ - socV a₀ + rStar) / Real.sqrt (4 * socU a₀ + (a₀ - socV a₀ + rStar) ^ 2) =
        a₀ / (a₀ + 2) := by
    rw [hsqrt₀, hy₀]
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have h1a₀_ne : 1 + a₀ ≠ 0 := h1a₀.ne'
    have ha₂_ne : a₀ + 2 ≠ 0 := ha₂.ne'
    field_simp
  have hg := ha.hasFDerivAt.prodMk (hr.hasFDerivAt.mul_const (Real.log 2))
  have hs_comp := (hasFDerivAt_socRateCon ha₀ a₀ rStar).comp xStar hg
  have hlog_comp :
      HasFDerivAt (fun x : E ↦ Real.logb 2 (1 + a x) - r x)
        (((1 / ((1 + a₀) * Real.log 2)) • fderiv ℝ a xStar) - fderiv ℝ r xStar) xStar := by
    have h1 : HasFDerivAt (fun x : E ↦ Real.log (1 + a x))
        ((1 + a₀)⁻¹ • fderiv ℝ a xStar) xStar :=
      (ha.hasFDerivAt.const_add 1).log h1a₀.ne'
    have h2 : HasFDerivAt (fun x : E ↦ Real.log (1 + a x) / Real.log 2 - r x)
        (((1 / ((1 + a₀) * Real.log 2)) • fderiv ℝ a xStar) - fderiv ℝ r xStar) xStar := by
      refine ((h1.mul_const (Real.log 2)⁻¹).sub hr.hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [sub_apply, smul_apply, smul_eq_mul]
      have h1a₀_ne : 1 + a₀ ≠ 0 := h1a₀.ne'
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
    simpa only [Real.logb] using h2
  change fderiv ℝ ((fun q : ℝ × ℝ ↦ socRateCon a₀ q.1 q.2) ∘ fun x ↦ (a x, r x * Real.log 2))
      xStar =
    (2 * (1 + a₀) / (a₀ + 2)) • fderiv ℝ (fun x : E ↦ Real.logb 2 (1 + a x) - r x) xStar
  rw [hs_comp.fderiv, hlog_comp.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, hgrad_ratio]
  have h1a₀_ne : 1 + a₀ ≠ 0 := h1a₀.ne'
  have ha₂_ne : a₀ + 2 ≠ 0 := ha₂.ne'
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp
  ring

end Papers.arxiv_2502_05535
