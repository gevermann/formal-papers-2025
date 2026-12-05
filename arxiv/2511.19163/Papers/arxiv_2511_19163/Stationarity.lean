module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2511_19163.Problem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Subdifferential Bridges, Constraint Qualification, and Subproblem Feasibility

This module establishes the Hilbert-space subdifferential and normal-cone identifications, the
Mangasarian–Fromovitz constraint qualification and KKT necessity of local minimizers, the concave
tangent majorizations motivating the relaxed outer subproblems, the equivalence of the linearized
and slack-ball subproblems, the strict positivity and upper bound of the relaxed radius `σ_k`, the
feasibility retraction properties of `P_k`, and optimal solution attainment for the outer convex
subproblem from Sections 2 and 3 of Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun, *"A double
iteratively reweighted algorithm for solving group sparse nonconvex optimization models"*,
`arXiv:2511.19163v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19163.innerFrechetSubdiff_eq_subdifferential`,
  `innerLimitingSubdiff_eq_subdifferential`, `innerLimitingSubdiff_eq_weightedGroupSubdiff`,
  `subdifferential_charIndicator_eq_convexNormalCone`,
  `innerFrechetSubdiff_charIndicator_eq_convexNormalCone`,
  `innerLimitingSubdiff_charIndicator_eq_convexNormalCone`:
  reduction of regular and limiting subdifferentials of convex extended-real functionals and
  characteristic indicators to classical convex subdifferentials and normal cones.
- `Papers.arxiv_2511_19163.convex_girBall`, `isClosed_girBall`, `isCompact_girBall`,
  `mem_convexNormalCone_sq_le_iff`, `mem_convexNormalCone_girBall_iff`:
  geometry and explicit multiplier normal-cone characterization of squared-norm Euclidean balls.
- `Papers.arxiv_2511_19163.lossSupEReal_pos`, `continuous_residualLoss`,
  `continuous_groupPenaltyObj`, `isClosed_feasibleSet`, `pinvVec_mem_feasibleSet`,
  `exists_residualLoss_eq_sigma`, `holdsMFCQ_of_isSigmaNonDegenerate`,
  `hasDerivAt_residualLoss_line`, `isStationaryPoint_of_isLocalMinOn`,
  `isStationaryPoint_of_isLocalMinOn_of_isSigmaNonDegenerate`:
  non-degeneracy of the constraint level, Mangasarian–Fromovitz constraint qualification, and KKT
  stationarity of local minimizers.
- `Papers.arxiv_2511_19163.groupPenaltyObj_le_add_weightedGroupL1_sub`,
  `residualLoss_le_add_norm_girMatrix_sq_sub`, `mem_girSubFeasibleSet_iff_linearized_le`,
  `mem_girSubFeasibleSet_iff_exists_girBall`, `girSigma_le_sigma`, `girSigma_pos`,
  `self_mem_girSubFeasibleSet`, `pinvVec_mem_girSubFeasibleSet`,
  `girSubFeasibleSet_subset_feasibleSet`, `girRetract_of_mem`,
  `girRetract_mem_girSubFeasibleSet`, `girRetract_mem_feasibleSet`,
  `exists_isMinOn_girSubFeasibleSet`:
  concave majorizations, subproblem equivalence, radius bounds `0 < σ_k ≤ σ`, retraction
  feasibility, and outer subproblem solution attainment.

## Source correspondence

- Section 2 convex subdifferential and normal-cone preliminaries (`main.tex:337-350`):
  `innerFrechetSubdiff_eq_subdifferential`, `innerLimitingSubdiff_eq_subdifferential`,
  `innerLimitingSubdiff_eq_weightedGroupSubdiff`,
  `subdifferential_charIndicator_eq_convexNormalCone`,
  `innerFrechetSubdiff_charIndicator_eq_convexNormalCone`,
  `innerLimitingSubdiff_charIndicator_eq_convexNormalCone`, `mem_convexNormalCone_sq_le_iff`,
  `mem_convexNormalCone_girBall_iff`.
- Fact 2 (`\label{implyMFCQ}`, `main.tex:416-431`):
  `lossSupEReal_pos`, `exists_residualLoss_eq_sigma`, `holdsMFCQ_of_isSigmaNonDegenerate`,
  `hasDerivAt_residualLoss_line`, `isStationaryPoint_of_isLocalMinOn`,
  `isStationaryPoint_of_isLocalMinOn_of_isSigmaNonDegenerate`.
- Section 3 concave majorization, subproblems (10)–(11), attainment, and Remark 1(i),(iii),(iv)
  (`\label{original_subproblem}`,
  `main.tex:440-543`): `groupPenaltyObj_le_add_weightedGroupL1_sub`,
  `residualLoss_le_add_norm_girMatrix_sq_sub`, `mem_girSubFeasibleSet_iff_linearized_le`,
  `mem_girSubFeasibleSet_iff_exists_girBall`, `pinvVec_mem_feasibleSet`, `girSigma_le_sigma`,
  `girSigma_pos`, `self_mem_girSubFeasibleSet`, `pinvVec_mem_girSubFeasibleSet`,
  `girSubFeasibleSet_subset_feasibleSet`, `girRetract_of_mem`,
  `girRetract_mem_girSubFeasibleSet`, `girRetract_mem_feasibleSet`,
  `exists_isMinOn_girSubFeasibleSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

/-! ### Section 2 variational bridges and Euclidean ball normal cones -/

/-- On a real inner product space, the Riesz-identified regular subdifferential of any
extended-real functional with convex epigraph coincides with its classical convex
subdifferential. -/
theorem innerFrechetSubdiff_eq_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff f x = TauCeti.subdifferential (innerₗ H) f x := by
  ext g
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hf_conv,
    TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply, innerₗ_apply_apply,
    real_inner_comm]

/-- On a Hilbert space, the Riesz-identified Mordukhovich limiting subdifferential of any
extended-real functional with convex epigraph coincides with its classical convex
subdifferential. -/
theorem innerLimitingSubdiff_eq_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff f x = TauCeti.subdifferential (innerₗ H) f x := by
  refine Subset.antisymm ?_ ?_
  · intro g hg
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hg
    rcases hg with ⟨_, htop, u, d, hmem, hu, hval, hd⟩
    have hd_sub : ∀ n, d n ∈ TauCeti.subdifferential (innerₗ H) f (u n) := fun n ↦ by
      rw [← innerFrechetSubdiff_eq_subdifferential hf_conv (u n)]
      exact hmem n
    have hf_bot : ∀ y, f y ≠ ⊥ :=
      TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) (hd_sub 0)
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf_bot htop]
    intro y hy
    have hle : ∀ n, (f (u n)).toReal + ⟪y - u n, d n⟫_ℝ ≤ (f y).toReal := fun n ↦ by
      simpa only [innerₗ_apply_apply] using
        TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hd_sub n) hy
    have hlim : Tendsto (fun n ↦ (f (u n)).toReal + ⟪y - u n, d n⟫_ℝ) atTop
        (𝓝 ((f x).toReal + ⟪y - x, g⟫_ℝ)) :=
      hval.add ((tendsto_const_nhds.sub hu).inner hd)
    simpa only [innerₗ_apply_apply] using le_of_tendsto' hlim hle
  · rw [← innerFrechetSubdiff_eq_subdifferential hf_conv x]
    exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x

private lemma convex_epigraph_coe_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have hcomb := hg.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hcomb
  nlinarith

/-- Convexity of the nonnegative-weighted group `ℓ_{2,1}` seminorm `u ↦ ∑ i, ω_i ‖u_{𝒢_i}‖`. -/
theorem convexOn_sum_mul_norm_groupBlock {n q : ℕ} {ω : EuclideanSpace ℝ (Fin q)}
    (hω : ∀ i, 0 ≤ ω i) (𝒢 : Fin q → Finset (Fin n)) :
    ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖groupBlock 𝒢 i (a • x + b • y)‖ ≤
      a * ‖groupBlock 𝒢 i x‖ + b * ‖groupBlock 𝒢 i y‖ := by
    rw [groupBlock_add, groupBlock_smul, groupBlock_smul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hmul := mul_le_mul_of_nonneg_left htri (hω i)
  linarith

/-- For nonnegative group weights `ω_i ≥ 0`, the Hilbert-space limiting subdifferential of
`u ↦ ∑ i, ω_i ‖u_{𝒢_i}‖` agrees with `weightedGroupSubdiff ω 𝒢 x`. -/
theorem innerLimitingSubdiff_eq_weightedGroupSubdiff {n q : ℕ} {ω : EuclideanSpace ℝ (Fin q)}
    (hω : ∀ i, 0 ≤ ω i) (𝒢 : Fin q → Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerLimitingSubdiff
        (fun u ↦ ((∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ : ℝ) : EReal)) x =
      weightedGroupSubdiff ω 𝒢 x := by
  rw [innerLimitingSubdiff_eq_subdifferential
    (convex_epigraph_coe_of_convexOn_univ (convexOn_sum_mul_norm_groupBlock hω 𝒢)) x,
    weightedGroupSubdiff_def]

/-- On a real inner product space, the classical subdifferential of the characteristic indicator
`charIndicator S` equals `convexNormalCone S`. -/
theorem subdifferential_charIndicator_eq_convexNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : Set H) (x : H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator S) x =
      VariationalAnalysis.convexNormalCone S x := by
  ext v
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- For a convex subset `S` of a real inner product space, the regular subdifferential of
`charIndicator S` equals `convexNormalCone S`. -/
theorem innerFrechetSubdiff_charIndicator_eq_convexNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (VariationalAnalysis.charIndicator S) x =
      VariationalAnalysis.convexNormalCone S x := by
  rw [innerFrechetSubdiff_eq_subdifferential
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hS) x,
    subdifferential_charIndicator_eq_convexNormalCone]

/-- For a convex subset `S` of a Hilbert space, the limiting subdifferential of `charIndicator S`
equals `convexNormalCone S`. -/
theorem innerLimitingSubdiff_charIndicator_eq_convexNormalCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS : Convex ℝ S) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (VariationalAnalysis.charIndicator S) x =
      VariationalAnalysis.convexNormalCone S x := by
  rw [innerLimitingSubdiff_eq_subdifferential
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hS) x,
    subdifferential_charIndicator_eq_convexNormalCone]

private lemma convex_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) : Convex ℝ {u : E | ‖u‖ ^ 2 ≤ r} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu hv ⊢
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ r := by
    have hid : (a * ‖u‖ + b * ‖v‖) ^ 2 =
        a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 - a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
    rw [hid, hab, mul_one, mul_one]
    have hdiff : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hlin : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 ≤ (a + b) * r := by
      nlinarith
    rw [hab, one_mul] at hlin
    linarith
  nlinarith [norm_nonneg (a • u + b • v), mul_nonneg ha (norm_nonneg u),
    mul_nonneg hb (norm_nonneg v)]

private lemma isClosed_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    IsClosed {u : E | ‖u‖ ^ 2 ≤ r} :=
  isClosed_le (continuous_norm.pow 2) continuous_const

/-- Convexity of the slack ball `girBall φ A b σ xk = {u | ‖u‖^2 ≤ σ_k}`. -/
theorem convex_girBall {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (girBall φ A b σ xk) := by
  rw [girBall_def]
  exact convex_norm_sq_le _

/-- Closedness of the slack ball `girBall φ A b σ xk = {u | ‖u‖^2 ≤ σ_k}`. -/
theorem isClosed_girBall {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    IsClosed (girBall φ A b σ xk) := by
  rw [girBall_def]
  exact isClosed_norm_sq_le _

/-- Compactness of the finite-dimensional slack ball `girBall φ A b σ xk`. -/
theorem isCompact_girBall {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    IsCompact (girBall φ A b σ xk) := by
  rw [girBall_def]
  rcases lt_or_ge (girSigma φ A b σ xk) 0 with hneg | hnn
  · convert isCompact_empty using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hneg.trans_le (sq_nonneg _)
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m))
        (Real.sqrt (girSigma φ A b σ xk))).of_isClosed_subset (isClosed_norm_sq_le _) fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hu

/-- Explicit multiplier characterization of the convex normal cone to `{w | ‖w‖^2 ≤ r}` for
`r > 0` at any feasible point `u`: `v ∈ N(u)` holds iff `v = λ u` for some `λ ≥ 0` satisfying
`λ (‖u‖^2 - r) = 0`. -/
theorem mem_convexNormalCone_sq_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} (hr : 0 < r) {u : H} (hu : ‖u‖ ^ 2 ≤ r) (v : H) :
    v ∈ VariationalAnalysis.convexNormalCone {w : H | ‖w‖ ^ 2 ≤ r} u ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • u ∧ lam * (‖u‖ ^ 2 - r) = 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, hv⟩
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact ⟨0, le_rfl, (zero_smul ℝ u).symm, zero_mul _⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    rcases lt_or_eq_of_le hu with hlt | heq
    · exfalso
      have hu_lt : ‖u‖ < Real.sqrt r := Real.lt_sqrt_of_sq_lt hlt
      let t : ℝ := (Real.sqrt r - ‖u‖) / ‖v‖
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hu_lt) hv_pos
      have hy_mem : ‖u + t • v‖ ^ 2 ≤ r := by
        have htri : ‖u + t • v‖ ≤ Real.sqrt r := by
          calc
            ‖u + t • v‖ ≤ ‖u‖ + ‖t • v‖ := norm_add_le _ _
            _ = ‖u‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            _ = Real.sqrt r := by dsimp [t]; field_simp [hv_pos.ne']; ring
        have hsq : ‖u + t • v‖ ^ 2 ≤ (Real.sqrt r) ^ 2 := by
          nlinarith [norm_nonneg (u + t • v)]
        rwa [Real.sq_sqrt hr.le] at hsq
      have hineq := hv (u + t • v) hy_mem
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
      nlinarith [mul_pos ht_pos (pow_pos hv_pos 2)]
    · have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      let y : H := (Real.sqrt r / ‖v‖) • v
      have hy_mem : ‖y‖ ^ 2 ≤ r := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsqrt_pos.le hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne', Real.sq_sqrt hr.le]
      have hineq := hv y hy_mem
      rw [inner_sub_right] at hineq
      have hvy : ⟪v, y⟫_ℝ = Real.sqrt r * ‖v‖ := by
        dsimp [y]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      let lam : ℝ := ‖v‖ / Real.sqrt r
      have hlam_nn : 0 ≤ lam := div_nonneg hv_pos.le hsqrt_pos.le
      have hdiff_sq : ‖v - lam • u‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam_nn, real_inner_smul_right]
        have h1 : (lam * ‖u‖) ^ 2 = ‖v‖ ^ 2 := by
          dsimp [lam]
          rw [mul_pow, div_pow, heq, Real.sq_sqrt hr.le, div_mul_cancel₀ _ hr.ne']
        have h2 : ‖v‖ ^ 2 ≤ lam * ⟪v, u⟫_ℝ := by
          have hvu : Real.sqrt r * ‖v‖ ≤ ⟪v, u⟫_ℝ := by linarith
          calc
            ‖v‖ ^ 2 = lam * (Real.sqrt r * ‖v‖) := by
              dsimp [lam]; field_simp [hsqrt_pos.ne']
            _ ≤ lam * ⟪v, u⟫_ℝ := mul_le_mul_of_nonneg_left hvu hlam_nn
        linarith
      have hnorm0 : ‖v - lam • u‖ = 0 := by
        nlinarith [sq_nonneg ‖v - lam • u‖]
      refine ⟨lam, hlam_nn, sub_eq_zero.mp (norm_eq_zero.mp hnorm0), ?_⟩
      rw [heq, sub_self, mul_zero]
  · rintro ⟨lam, hlam_nn, rfl, hcomp⟩
    refine ⟨hu, fun y hy ↦ ?_⟩
    have hy_sq : ‖y‖ ^ 2 ≤ r := hy
    rcases mul_eq_zero.mp hcomp with rfl | hbd
    · simp
    · have hu_eq : ‖u‖ ^ 2 = r := sub_eq_zero.mp hbd
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hu_eq]
      have hcs : ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
      have hprod_sq : (‖u‖ * ‖y‖) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow, hu_eq]
        nlinarith [hy_sq, hr]
      have hprod_le : ‖u‖ * ‖y‖ ≤ r := by
        nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg y)]
      exact mul_nonpos_of_nonneg_of_nonpos hlam_nn (by linarith)

/-- Multiplier characterization of `convexNormalCone (girBall φ A b σ xk) u` when `0 < σ_k` and
`u ∈ girBall φ A b σ xk`. -/
theorem mem_convexNormalCone_girBall_iff {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hσk : 0 < girSigma φ A b σ xk) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ girBall φ A b σ xk) (v : EuclideanSpace ℝ (Fin m)) :
    v ∈ VariationalAnalysis.convexNormalCone (girBall φ A b σ xk) u ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • u ∧ lam * (‖u‖ ^ 2 - girSigma φ A b σ xk) = 0 := by
  rw [girBall_def]
  exact mem_convexNormalCone_sq_le_iff hσk (mem_girBall_iff.mp hu) v

/-! ### Constraint qualification and KKT stationarity of local minimizers -/

/-- Under `IsModelAssumption ψ φ A b σ`, the extended-real supremum `lossSupEReal φ` over `[0, ∞)`
is strictly positive. -/
theorem lossSupEReal_pos {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    (0 : EReal) < lossSupEReal φ := by
  have hsum_pos : 0 < ∑ i : Fin m, φ ((b i) ^ 2) := lt_trans h.2.2.2.1 h.2.2.2.2
  obtain ⟨i, _, hi_pos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)), 0 < φ ((b i) ^ 2) := by
    by_contra! hle
    linarith [Finset.sum_nonpos hle]
  rw [lossSupEReal_def]
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hi_pos)
    (le_biSup (fun t ↦ (φ t : EReal)) (sq_nonneg (b i)))

private lemma continuous_sum_finset {X α ι : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- Continuity of the nonconvex residual loss `residualLoss φ A b` under `IsLossPhi φ`. -/
theorem continuous_residualLoss {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (residualLoss φ A b) := by
  have heq : residualLoss φ A b =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, φ ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) :=
    funext (residualLoss_eq_sum φ A b)
  rw [heq]
  refine continuous_sum_finset _ fun i _ ↦ ?_
  exact hφ.1.comp_continuous
    (((continuous_const.inner continuous_id).sub continuous_const).pow 2) fun x ↦ sq_nonneg _

/-- Continuity of the group-sparsity objective `groupPenaltyObj ψ 𝒢` under `IsPenaltyPsi ψ`. -/
theorem continuous_groupPenaltyObj {n q : ℕ} {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    (𝒢 : Fin q → Finset (Fin n)) :
    Continuous (groupPenaltyObj ψ 𝒢) := by
  have heq : groupPenaltyObj ψ 𝒢 =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin q, ψ ‖groupBlock 𝒢 i x‖ :=
    funext (groupPenaltyObj_eq_sum ψ 𝒢)
  rw [heq]
  refine continuous_sum_finset _ fun i _ ↦ ?_
  exact hψ.1.comp_continuous (continuous_groupBlock 𝒢 i).norm fun x ↦ norm_nonneg _

/-- Closedness of the feasible set `feasibleSet φ A b σ` under `IsLossPhi φ`. -/
theorem isClosed_feasibleSet {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    IsClosed (feasibleSet φ A b σ) := by
  rw [feasibleSet_def]
  exact isClosed_le (continuous_residualLoss hφ A b) continuous_const

/-- At the Moore–Penrose pseudoinverse solution `pinvVec A b`, the residual loss vanishes whenever
`φ 0 = 0` and `A` has full row rank `m`. -/
theorem residualLoss_pinvVec_of_rank_eq {m n : ℕ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) :
    residualLoss φ A b (pinvVec A b) = 0 := by
  rw [residualLoss_def, matVecLp_pinvVec hA b, sub_self, hadamard_zero_left, lossPhiSum_def]
  simp [hφ0]

/-- Under `IsModelAssumption ψ φ A b σ`, `residualLoss φ A b (pinvVec A b) = 0`. -/
theorem residualLoss_pinvVec {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    residualLoss φ A b (pinvVec A b) = 0 :=
  residualLoss_pinvVec_of_rank_eq h.2.1.2.2.1 h.2.2.1 b

/-- Under `IsModelAssumption ψ φ A b σ`, the initial point `pinvVec A b` is feasible. -/
theorem pinvVec_mem_feasibleSet {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    pinvVec A b ∈ feasibleSet φ A b σ := by
  rw [mem_feasibleSet_iff, residualLoss_pinvVec h]
  exact h.2.2.2.1.le

/-- Under `IsModelAssumption ψ φ A b σ`, the boundary level `{x | residualLoss φ A b x = σ}` is
nonempty. -/
theorem exists_residualLoss_eq_sigma {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    ∃ x : EuclideanSpace ℝ (Fin n), residualLoss φ A b x = σ := by
  let γ : ℝ → ℝ := fun t ↦ residualLoss φ A b ((1 - t) • pinvVec A b)
  have hγ_cont : Continuous γ :=
    (continuous_residualLoss h.2.1 A b).comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hγ0 : γ 0 = 0 := by
    dsimp [γ]
    rw [sub_zero, one_smul, residualLoss_pinvVec h]
  have hγ1 : γ 1 = ∑ i : Fin m, φ ((b i) ^ 2) := by
    dsimp [γ]
    rw [sub_self, zero_smul, residualLoss_eq_sum]
    simp
  have hσ_mem : σ ∈ Set.Icc (γ 0) (γ 1) :=
    ⟨by rw [hγ0]; exact h.2.2.2.1.le, by rw [hγ1]; exact h.2.2.2.2.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hγ_cont.continuousOn hσ_mem
  exact ⟨(1 - t) • pinvVec A b, ht⟩

/-- Under `IsModelAssumption ψ φ A b σ` and `IsSigmaNonDegenerate φ m σ`, the Mangasarian–Fromovitz
constraint qualification `HoldsMFCQ φ A b σ` holds. -/
theorem holdsMFCQ_of_isSigmaNonDegenerate {m n : ℕ} {ψ φ : ℝ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (hσ : IsSigmaNonDegenerate φ m σ) :
    HoldsMFCQ φ A b σ := by
  classical
  rw [holdsMFCQ_iff]
  intro x hx hgrad
  rw [constraintGradHalf_def] at hgrad
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_rowVec_of_rank_eq h.2.2.1)
    (fun i ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) *
      (⟪rowVec A i, x⟫_ℝ - b i)) hgrad
  let r : Fin m → ℝ := fun i ↦ ⟪rowVec A i, x⟫_ℝ - b i
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ r i ≠ 0)
  have hS_sup : ∀ i ∈ S, (φ ((r i) ^ 2) : EReal) = lossSupEReal φ := by
    intro i hi
    have hri : r i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hderiv0 : derivWithin φ (Set.Ici 0) ((r i) ^ 2) = 0 :=
      (mul_eq_zero.mp (hlin i)).resolve_right hri
    have hmax := (h.2.1.derivWithin_eq_zero_iff_forall_le (sq_nonneg (r i))).mp hderiv0
    rw [lossSupEReal_def]
    exact le_antisymm
      (le_biSup (fun t ↦ (φ t : EReal)) (sq_nonneg (r i)))
      (iSup₂_le fun s hs ↦ EReal.coe_le_coe_iff.mpr (hmax s hs))
  have hsum_eq : ∑ i ∈ S, φ ((r i) ^ 2) = σ := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun i ↦ r i ≠ 0)
      (f := fun i ↦ φ ((r i) ^ 2))).symm
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ r i ≠ 0), φ ((r i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hri0 : r i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      rw [hri0, sq, mul_zero, h.2.1.2.2.1]
    rw [← hx, residualLoss_eq_sum]
    change ∑ i ∈ S, φ ((r i) ^ 2) = ∑ i : Fin m, φ ((r i) ^ 2)
    rw [hsplit, hzero, add_zero]
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨i₀, hi₀⟩
  · rw [hS_empty, Finset.sum_empty] at hsum_eq
    linarith [h.2.2.2.1]
  · have hval_eq : ∀ i ∈ S, φ ((r i) ^ 2) = φ ((r i₀) ^ 2) := fun i hi ↦
      EReal.coe_eq_coe_iff.mp ((hS_sup i hi).trans (hS_sup i₀ hi₀).symm)
    have hcard_mul : (S.card : ℝ) * φ ((r i₀) ^ 2) = σ := by
      rw [← hsum_eq, Finset.sum_congr rfl hval_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard_mem : S.card ∈ Finset.Icc 1 m := by
      rw [Finset.mem_Icc]
      exact ⟨Finset.one_le_card.mpr ⟨i₀, hi₀⟩,
        S.card_le_univ.trans_eq (Fintype.card_fin m)⟩
    have hσ_eq : (σ : EReal) = (S.card : EReal) * lossSupEReal φ := by
      rw [← hcard_mul, EReal.coe_mul, ← hS_sup i₀ hi₀, EReal.coe_natCast]
    exact isSigmaNonDegenerate_iff.mp hσ S.card hcard_mem hσ_eq

private lemma hasDerivAt_add_real {f g : ℝ → ℝ} {f' g' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t : ℝ ↦ f t + g t) (f' + g') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hg ⊢
  have hcongr : slope (fun t : ℝ ↦ f t + g t) t₀ = fun t : ℝ ↦ slope f t₀ t + slope g t₀ t := by
    ext t
    simp only [slope_def_field]
    ring
  rw [hcongr]
  exact hf.add hg

private lemma hasDerivWithinAt_add_real {f g : ℝ → ℝ} {f' g' : ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hf : HasDerivWithinAt f f' U t₀) (hg : HasDerivWithinAt g g' U t₀) :
    HasDerivWithinAt (fun t : ℝ ↦ f t + g t) (f' + g') U t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf hg ⊢
  have hcongr : slope (fun t : ℝ ↦ f t + g t) t₀ = fun t : ℝ ↦ slope f t₀ t + slope g t₀ t := by
    ext t
    simp only [slope_def_field]
    ring
  rw [hcongr]
  exact hf.add hg

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hasDerivAt_add_real h1 h2

private lemma hasDerivWithinAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) U t₀) :
    HasDerivWithinAt (fun t : ℝ ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) U t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t₀ U (0 : ℝ)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hasDerivWithinAt_add_real h1 h2

/-- Directional derivative of `t ↦ residualLoss φ A b (x + t • d)` at `t = 0` under `IsLossPhi φ`.
-/
theorem hasDerivAt_residualLoss_line {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ residualLoss φ A b (x + t • d))
      ⟪(2 : ℝ) • constraintGradHalf φ A b x, d⟫_ℝ 0 := by
  have heq : (fun t : ℝ ↦ residualLoss φ A b (x + t • d)) =
      fun t : ℝ ↦ ∑ i : Fin m, φ ((⟪rowVec A i, x + t • d⟫_ℝ - b i) ^ 2) :=
    funext fun t ↦ residualLoss_eq_sum φ A b (x + t • d)
  rw [heq]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin m, φ ((⟪rowVec A i, x + t • d⟫_ℝ - b i) ^ 2))
      (∑ i : Fin m,
        (2 * (⟪rowVec A i, x⟫_ℝ - b i) *
          derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2)) *
          ⟪rowVec A i, d⟫_ℝ) 0 := by
    refine hasDerivAt_sum_finset _ fun i _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ ⟪rowVec A i, x + t • d⟫_ℝ - b i) ⟪rowVec A i, d⟫_ℝ 0 := by
      have haff : (fun t : ℝ ↦ ⟪rowVec A i, x + t • d⟫_ℝ - b i) =
          fun t : ℝ ↦ (⟪rowVec A i, x⟫_ℝ - b i) + t * ⟪rowVec A i, d⟫_ℝ := by
        ext t
        rw [inner_add_right, real_inner_smul_right]
        ring
      rw [haff]
      have hc := hasDerivAt_const (0 : ℝ) (⟪rowVec A i, x⟫_ℝ - b i)
      have hm : HasDerivAt (fun t : ℝ ↦ t * ⟪rowVec A i, d⟫_ℝ) ⟪rowVec A i, d⟫_ℝ 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const ⟪rowVec A i, d⟫_ℝ
      simpa only [zero_add] using hasDerivAt_add_real hc hm
    let r₀ : ℝ := ⟪rowVec A i, x⟫_ℝ - b i
    have hr₀ : (fun t : ℝ ↦ ⟪rowVec A i, x + t • d⟫_ℝ - b i) 0 = r₀ := by
      simp [r₀]
    have houter : HasDerivAt (fun r : ℝ ↦ φ (r ^ 2))
        (2 * r₀ * derivWithin φ (Set.Ici 0) (r₀ ^ 2))
        ((fun t : ℝ ↦ ⟪rowVec A i, x + t • d⟫_ℝ - b i) 0) := by
      rw [hr₀]
      exact hφ.hasDerivAt_comp_sq r₀
    simpa only [Function.comp_def] using houter.comp (0 : ℝ) hlin
  convert hsum using 1
  rw [constraintGradHalf_def, real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]
  ring

private def normRightDirDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ := by
  classical exact if u = 0 then ‖v‖ else ⟪(‖u‖)⁻¹ • u, v⟫_ℝ

private lemma normRightDirDeriv_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    normRightDirDeriv u 0 = 0 := by
  classical simp [normRightDirDeriv]

private lemma normRightDirDeriv_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v₁ v₂ : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    normRightDirDeriv u (a • v₁ + b • v₂) ≤
      a * normRightDirDeriv u v₁ + b * normRightDirDeriv u v₂ := by
  classical
  dsimp [normRightDirDeriv]
  split_ifs with hu
  · exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private lemma add_normRightDirDeriv_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u w : E) :
    ‖u‖ + normRightDirDeriv u (w - u) ≤ ‖w‖ := by
  classical
  dsimp [normRightDirDeriv]
  split_ifs with hu
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcancel : (‖u‖)⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_pos.ne']
    have hcs : (‖u‖)⁻¹ * ⟪u, w⟫_ℝ ≤ ‖w‖ := by
      calc
        (‖u‖)⁻¹ * ⟪u, w⟫_ℝ ≤ (‖u‖)⁻¹ * (‖u‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm u w) (inv_nonneg.mpr hu_pos.le)
        _ = ‖w‖ := inv_mul_cancel_left₀ hu_pos.ne' ‖w‖
    linarith

private lemma hasDerivWithinAt_norm_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    HasDerivWithinAt (fun t : ℝ ↦ ‖u + t • v‖) (normRightDirDeriv u v) (Set.Ici 0) 0 := by
  classical
  dsimp [normRightDirDeriv]
  split_ifs with hu
  · subst hu
    have heq : Set.EqOn (fun t : ℝ ↦ ‖(0 : E) + t • v‖) (fun t : ℝ ↦ t * ‖v‖) (Set.Ici 0) :=
      fun t ht ↦ by
        dsimp only
        rw [zero_add, norm_smul, Real.norm_of_nonneg ht]
    have hd : HasDerivWithinAt (fun t : ℝ ↦ t * ‖v‖) ‖v‖ (Set.Ici 0) 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const ‖v‖).hasDerivWithinAt
    exact hd.congr heq (by simp)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      have hc := hasDerivAt_const (0 : ℝ) u
      have hm : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hadd := hc.add hm
      rw [zero_add] at hadd
      exact hadd
    have hnsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (2 • innerSL ℝ u)
        ((fun t : ℝ ↦ u + t • v) 0) := by
      dsimp only
      rw [zero_smul, add_zero]
      exact (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    have hsq : HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖ ^ 2) (2 * ⟪u, v⟫_ℝ) 0 := by
      have hcomp := hnsq.comp_hasDerivAt (0 : ℝ) hline
      simpa only [Function.comp_def, smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat] using hcomp
    have houter : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖u‖ ^ 2)))
        ((fun t : ℝ ↦ ‖u + t • v‖ ^ 2) 0) := by
      dsimp only
      rw [zero_smul, add_zero]
      exact Real.hasDerivAt_sqrt (pow_pos hu_pos 2).ne'
    have hsqrt := houter.comp (0 : ℝ) hsq
    have hfn : (Real.sqrt ∘ fun t : ℝ ↦ ‖u + t • v‖ ^ 2) = fun t : ℝ ↦ ‖u + t • v‖ :=
      funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfn, Real.sqrt_sq hu_pos.le] at hsqrt
    have hval : 1 / (2 * ‖u‖) * (2 * ⟪u, v⟫_ℝ) = ⟪(‖u‖)⁻¹ • u, v⟫_ℝ := by
      rw [real_inner_smul_left]
      field_simp [hu_pos.ne']
    rw [hval] at hsqrt
    exact hsqrt.hasDerivWithinAt

private lemma nonneg_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Set.Ici 0) 0) (hle : ∀ᶠ t in 𝓝[>] 0, f 0 ≤ f t) :
    0 ≤ f' := by
  have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff] at hd
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope f 0 t := by
    filter_upwards [hle, self_mem_nhdsWithin] with t hft ht_pos
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hft) ht_pos.le
  exact ge_of_tendsto hd hslope_nn

private lemma exists_nonneg_multiplier_of_neg_inner_imp_nonneg {n : ℕ}
    {D : EuclideanSpace ℝ (Fin n) → ℝ} (hD0 : D 0 = 0)
    (hD_conv : ∀ d₁ d₂ : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → D (a • d₁ + b • d₂) ≤ a * D d₁ + b * D d₂)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    (himp : ∀ d : EuclideanSpace ℝ (Fin n), ⟪g, d⟫_ℝ < 0 → 0 ≤ D d) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ D d + lam * ⟪g, d⟫_ℝ := by
  let K : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ∃ d : EuclideanSpace ℝ (Fin n), D d < p.1 ∧ ⟪g, d⟫_ℝ < p.2}
  have hK_open : IsOpen K := by
    have heq : K = ⋃ d : EuclideanSpace ℝ (Fin n), Set.Ioi (D d) ×ˢ Set.Ioi ⟪g, d⟫_ℝ := by
      ext ⟨p₁, p₂⟩
      simp [K]
    rw [heq]
    exact isOpen_iUnion fun d ↦ isOpen_Ioi.prod isOpen_Ioi
  have hK_conv : Convex ℝ K := by
    rintro ⟨x₁, y₁⟩ ⟨d₁, hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨d₂, hx₂, hy₂⟩ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      refine ⟨d₂, by simpa using hx₂, by simpa using hy₂⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      refine ⟨d₁, by simpa using hx₁, by simpa using hy₁⟩
    refine ⟨a • d₁ + b • d₂, (hD_conv d₁ d₂ a b ha hb hab).trans_lt ?_, ?_⟩
    · linarith [mul_lt_mul_of_pos_left hx₁ ha_pos, mul_lt_mul_of_pos_left hx₂ hb_pos]
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_lt_mul_of_pos_left hy₁ ha_pos, mul_lt_mul_of_pos_left hy₂ hb_pos]
  have h0_notMem : (0 : ℝ × ℝ) ∉ K := by
    rintro ⟨d, hDd, hgd⟩
    simp only [Prod.fst_zero, Prod.snd_zero] at hDd hgd
    linarith [himp d hgd]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hK_conv hK_open h0_notMem
  rw [map_zero] at hL
  let α : ℝ := -L (1, 0)
  let β : ℝ := -L (0, 1)
  have hK_pos : ∀ p₁ p₂ : ℝ, (p₁, p₂) ∈ K → 0 < α * p₁ + β * p₂ := fun p₁ p₂ hp_mem ↦ by
    have hlt := hL (p₁, p₂) hp_mem
    have hp : (p₁, p₂) = p₁ • ((1 : ℝ), (0 : ℝ)) + p₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlt
    dsimp [α, β]
    linarith
  have hβ_nn : 0 ≤ β := by
    by_contra hβ_neg
    have hβ_lt : β < 0 := not_le.mp hβ_neg
    let t : ℝ := (|α| + 1) / (-β)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hβ_lt)
    have hmem : ((1 : ℝ), t) ∈ K := ⟨0, by simp [hD0], by simpa using ht_pos⟩
    have hpos := hK_pos 1 t hmem
    have hbt : β * t = -(|α| + 1) := by
      dsimp [t]
      field_simp [hβ_lt.ne]
    linarith [le_abs_self α]
  have hα_pos : 0 < α := by
    have hg_pos : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
    by_contra hα_le
    have hα_np : α ≤ 0 := not_lt.mp hα_le
    have hmem2 : (max 1 (D (-g) + 1), -(‖g‖ ^ 2 / 2)) ∈ K := by
      refine ⟨-g, lt_of_lt_of_le (by linarith) (le_max_right _ _), ?_⟩
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      linarith
    have hpos2 := hK_pos _ _ hmem2
    have h1 : α * max 1 (D (-g) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hα_np (zero_le_one.trans (le_max_left _ _))
    have h2 : β * -(‖g‖ ^ 2 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ_nn (by linarith)
    linarith
  refine ⟨β / α, div_nonneg hβ_nn hα_pos.le, fun d ↦ ?_⟩
  have hcomb_nn : 0 ≤ α * D d + β * ⟪g, d⟫_ℝ := by
    by_contra hneg
    have hlt : α * D d + β * ⟪g, d⟫_ℝ < 0 := not_le.mp hneg
    let ε : ℝ := -(α * D d + β * ⟪g, d⟫_ℝ) / (2 * (α + β))
    have hden_pos : 0 < 2 * (α + β) := by linarith
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) hden_pos
    have hmem : (D d + ε, ⟪g, d⟫_ℝ + ε) ∈ K := ⟨d, by linarith, by linarith⟩
    have hpos := hK_pos _ _ hmem
    have hexp : α * (D d + ε) + β * (⟪g, d⟫_ℝ + ε) =
        (α * D d + β * ⟪g, d⟫_ℝ) / 2 := by
      dsimp [ε]
      have hab_ne : α + β ≠ 0 := by linarith
      field_simp [hab_ne]
      ring
    linarith
  have hdiv := div_nonneg hcomb_nn hα_pos.le
  have heq : (α * D d + β * ⟪g, d⟫_ℝ) / α = D d + (β / α) * ⟪g, d⟫_ℝ := by
    field_simp [hα_pos.ne']
  linarith

/-- Any feasible local minimizer `xBar` of `groupPenaltyObj ψ 𝒢` on `feasibleSet φ A b σ` under
`IsModelAssumption ψ φ A b σ` and `HoldsMFCQ φ A b σ` is a KKT stationary point
(`IsStationaryPoint ψ φ 𝒢 A b σ xBar`). -/
theorem isStationaryPoint_of_isLocalMinOn {m n q : ℕ} {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (hmfcq : HoldsMFCQ φ A b σ)
    (hx : xBar ∈ feasibleSet φ A b σ)
    (hmin : IsLocalMinOn (groupPenaltyObj ψ 𝒢) (feasibleSet φ A b σ) xBar) :
    IsStationaryPoint ψ φ 𝒢 A b σ xBar := by
  let ω : EuclideanSpace ℝ (Fin q) := penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 xBar)
  have hω_nn : ∀ i : Fin q, 0 ≤ ω i := fun i ↦ by
    rw [penaltyPsiRightDerivVec_apply, groupNormVec_apply]
    exact (h.1.derivWithin_pos (norm_nonneg _)).le
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun d ↦
    ∑ i : Fin q, ω i * normRightDirDeriv (groupBlock 𝒢 i xBar) (groupBlock 𝒢 i d)
  have hD_deriv : ∀ d : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun t : ℝ ↦ groupPenaltyObj ψ 𝒢 (xBar + t • d)) (D d) (Set.Ici 0) 0 := by
    intro d
    have heq : (fun t : ℝ ↦ groupPenaltyObj ψ 𝒢 (xBar + t • d)) =
        fun t : ℝ ↦ ∑ i : Fin q, ψ ‖groupBlock 𝒢 i xBar + t • groupBlock 𝒢 i d‖ := by
      ext t
      rw [groupPenaltyObj_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [groupBlock_add, groupBlock_smul]
    rw [heq]
    refine hasDerivWithinAt_sum_finset _ fun i _ ↦ ?_
    have h0_norm : (fun t : ℝ ↦ ‖groupBlock 𝒢 i xBar + t • groupBlock 𝒢 i d‖) 0 =
        ‖groupBlock 𝒢 i xBar‖ := by simp
    have houter : HasDerivWithinAt ψ (ω i)
        (Set.Ici 0) ((fun t : ℝ ↦ ‖groupBlock 𝒢 i xBar + t • groupBlock 𝒢 i d‖) 0) := by
      rw [h0_norm]
      dsimp [ω]
      rw [penaltyPsiRightDerivVec_apply, groupNormVec_apply]
      exact h.1.hasDerivWithinAt (norm_nonneg _)
    have hcomp := HasDerivWithinAt.comp (0 : ℝ) houter
      (hasDerivWithinAt_norm_line (groupBlock 𝒢 i xBar) (groupBlock 𝒢 i d))
      (fun t _ ↦ norm_nonneg _)
    simpa only [Function.comp_def] using hcomp
  have hD_subgrad : ∀ u : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin q, ω i * ‖groupBlock 𝒢 i xBar‖) + D (u - xBar) ≤
        ∑ i : Fin q, ω i * ‖groupBlock 𝒢 i u‖ := by
    intro u
    dsimp [D]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [groupBlock_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (add_normRightDirDeriv_le_norm (groupBlock 𝒢 i xBar) (groupBlock 𝒢 i u)) (hω_nn i)
  have hmin_nhds : ∀ᶠ y in 𝓝 xBar,
      y ∈ feasibleSet φ A b σ → groupPenaltyObj ψ 𝒢 xBar ≤ groupPenaltyObj ψ 𝒢 y :=
    eventually_nhdsWithin_iff.mp hmin
  have hex_lam : ∃ lam : ℝ, 0 ≤ lam ∧ lam * (residualLoss φ A b xBar - σ) = 0 ∧
      ∀ d : EuclideanSpace ℝ (Fin n),
        0 ≤ D d + lam * ⟪(2 : ℝ) • constraintGradHalf φ A b xBar, d⟫_ℝ := by
    rw [mem_feasibleSet_iff] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · refine ⟨0, le_rfl, zero_mul _, fun d ↦ ?_⟩
      rw [zero_mul, add_zero]
      have hline_cont : Continuous (fun t : ℝ ↦ xBar + t • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝 0) (𝓝 xBar) := by
        simpa only [zero_smul, add_zero] using hline_cont.tendsto 0
      have hfeas_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | residualLoss φ A b y < σ} :=
        isOpen_lt (continuous_residualLoss h.2.1 A b) continuous_const
      have hev_nhds : ∀ᶠ t : ℝ in 𝓝 0,
          groupPenaltyObj ψ 𝒢 (xBar + (0 : ℝ) • d) ≤ groupPenaltyObj ψ 𝒢 (xBar + t • d) := by
        have h1 := htend.eventually hmin_nhds
        have h2 := htend.eventually (hfeas_open.mem_nhds hlt)
        filter_upwards [h1, h2] with t ht1 ht2
        rw [zero_smul, add_zero]
        exact ht1 (mem_feasibleSet_iff.mpr (le_of_lt ht2))
      exact nonneg_of_hasDerivWithinAt_Ici_zero (hD_deriv d)
        (hev_nhds.filter_mono nhdsWithin_le_nhds)
    · let g : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • constraintGradHalf φ A b xBar
      have hg_ne : g ≠ 0 := smul_ne_zero two_ne_zero (holdsMFCQ_iff.mp hmfcq xBar heq)
      have hD0 : D 0 = 0 := by
        dsimp [D]
        simp [normRightDirDeriv_zero_right]
      have hD_conv : ∀ d₁ d₂ : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ,
          0 ≤ a → 0 ≤ b → a + b = 1 → D (a • d₁ + b • d₂) ≤ a * D d₁ + b * D d₂ := by
        intro d₁ d₂ a b ha hb _
        dsimp [D]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [groupBlock_add, groupBlock_smul, groupBlock_smul]
        have hconv := mul_le_mul_of_nonneg_left
          (normRightDirDeriv_convex (groupBlock 𝒢 i xBar) (groupBlock 𝒢 i d₁)
            (groupBlock 𝒢 i d₂) ha hb) (hω_nn i)
        linarith
      have himp : ∀ d : EuclideanSpace ℝ (Fin n), ⟪g, d⟫_ℝ < 0 → 0 ≤ D d := by
        intro d hgd
        have hc : Tendsto (slope (fun s : ℝ ↦ residualLoss φ A b (xBar + s • d)) 0)
            (𝓝[{0}ᶜ] 0) (𝓝 ⟪g, d⟫_ℝ) :=
          hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_residualLoss_line h.2.1 A b xBar d)
        have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[{0}ᶜ] (0 : ℝ) :=
          nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne'
        have hsl_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            slope (fun s : ℝ ↦ residualLoss φ A b (xBar + s • d)) 0 t < 0 :=
          (hc.mono_left hmono).eventually (Iio_mem_nhds hgd)
        have hline_cont : Continuous (fun t : ℝ ↦ xBar + t • d) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have htend : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝 0) (𝓝 xBar) := by
          simpa only [zero_smul, add_zero] using hline_cont.tendsto 0
        have hev_min : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            xBar + t • d ∈ feasibleSet φ A b σ →
              groupPenaltyObj ψ 𝒢 xBar ≤ groupPenaltyObj ψ 𝒢 (xBar + t • d) :=
          (htend.eventually hmin_nhds).filter_mono nhdsWithin_le_nhds
        have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            groupPenaltyObj ψ 𝒢 (xBar + (0 : ℝ) • d) ≤ groupPenaltyObj ψ 𝒢 (xBar + t • d) := by
          filter_upwards [hsl_neg, self_mem_nhdsWithin, hev_min] with t hsl ht_pos ht_min
          rw [slope_def_field, sub_zero, zero_smul, add_zero, heq] at hsl
          have hsub_neg : residualLoss φ A b (xBar + t • d) - σ < 0 := by
            by_contra hnn
            have hge : 0 ≤ (residualLoss φ A b (xBar + t • d) - σ) / t :=
              div_nonneg (not_lt.mp hnn) ht_pos.le
            linarith
          rw [zero_smul, add_zero]
          exact ht_min (mem_feasibleSet_iff.mpr (by linarith))
        exact nonneg_of_hasDerivWithinAt_Ici_zero (hD_deriv d) hev_le
      obtain ⟨lam, hlam_nn, hlam_ineq⟩ :=
        exists_nonneg_multiplier_of_neg_inner_imp_nonneg hD0 hD_conv hg_ne himp
      exact ⟨lam, hlam_nn, by rw [heq, sub_self, mul_zero], hlam_ineq⟩
  obtain ⟨lam, hlam_nn, hcomp, hlam_ineq⟩ := hex_lam
  rw [isStationaryPoint_iff]
  refine ⟨lam, hlam_nn, hcomp, mem_feasibleSet_iff.mp hx, ?_⟩
  let glam : EuclideanSpace ℝ (Fin n) := (2 * lam) • constraintGradHalf φ A b xBar
  refine Set.mem_add.mpr ⟨-glam, ?_, glam, rfl, neg_add_cancel glam⟩
  rw [mem_weightedGroupSubdiff_iff_forall_le]
  intro u
  have hd := hlam_ineq (u - xBar)
  have hinner_eq : lam * ⟪(2 : ℝ) • constraintGradHalf φ A b xBar, u - xBar⟫_ℝ =
      ⟪u - xBar, glam⟫_ℝ := by
    dsimp [glam]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  rw [inner_neg_right, ← hinner_eq]
  linarith [hD_subgrad u]

/-- Under `IsModelAssumption ψ φ A b σ` and `IsSigmaNonDegenerate φ m σ`, every feasible local
minimizer of `groupPenaltyObj ψ 𝒢` on `feasibleSet φ A b σ` is a KKT stationary point. -/
theorem isStationaryPoint_of_isLocalMinOn_of_isSigmaNonDegenerate {m n q : ℕ} {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (hσ : IsSigmaNonDegenerate φ m σ)
    (hx : xBar ∈ feasibleSet φ A b σ)
    (hmin : IsLocalMinOn (groupPenaltyObj ψ 𝒢) (feasibleSet φ A b σ) xBar) :
    IsStationaryPoint ψ φ 𝒢 A b σ xBar :=
  isStationaryPoint_of_isLocalMinOn h (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hx hmin

/-! ### Section 3 concave majorizations, subproblem equivalence, radius bounds, and retraction -/

/-- Squared Euclidean norm expansion
`‖A_k x - b^k‖^2 = ∑ i, φ_+'((a_i^T x^k - b_i)^2) (a_i^T x - b_i)^2` under `IsLossPhi φ`. -/
theorem norm_matVecLp_girMatrix_sub_girRhs_sq {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk x : EuclideanSpace ℝ (Fin n)) :
    ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 =
      ∑ i : Fin m,
        derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) *
          (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matVecLp_girMatrix_sub_girRhs_apply, Real.norm_eq_abs, sq_abs, mul_pow, girUpsilon_apply,
    girRes_apply, Real.sq_sqrt (hφ.derivWithin_nonneg (sq_nonneg _))]

/-- Concave tangent majorization of `groupPenaltyObj ψ 𝒢` by `weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢`
at any iterate `xk`. -/
theorem groupPenaltyObj_le_add_weightedGroupL1_sub {n q : ℕ} {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    (𝒢 : Fin q → Finset (Fin n)) (xk x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj ψ 𝒢 x ≤
      groupPenaltyObj ψ 𝒢 xk +
        (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 x - weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xk) := by
  have hω_nn : ∀ i : Fin q, 0 ≤ girOmega ψ 𝒢 xk i := fun i ↦ by
    rw [girOmega_apply]
    exact (hψ.derivWithin_pos (norm_nonneg _)).le
  rw [groupPenaltyObj_eq_sum, groupPenaltyObj_eq_sum, weightedGroupL1_eq_sum_of_nonneg hω_nn,
    weightedGroupL1_eq_sum_of_nonneg hω_nn, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [girOmega_apply, ← mul_sub]
  exact hψ.apply_le_add_derivWithin_mul (norm_nonneg _) (norm_nonneg _)

/-- Concave tangent majorization of `residualLoss φ A b` by the quadratic surrogate
`‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖^2` at any iterate `xk`. -/
theorem residualLoss_le_add_norm_girMatrix_sq_sub {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk x : EuclideanSpace ℝ (Fin n)) :
    residualLoss φ A b x ≤
      residualLoss φ A b xk +
        (‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖ ^ 2 -
          ‖matVecLp (girMatrix φ A b xk) xk - girRhs φ A b xk‖ ^ 2) := by
  rw [residualLoss_eq_sum, residualLoss_eq_sum, norm_matVecLp_girMatrix_sub_girRhs_sq hφ A b xk x,
    norm_matVecLp_girMatrix_sub_girRhs_sq hφ A b xk xk, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact hφ.apply_le_add_derivWithin_mul (sq_nonneg _) (sq_nonneg _)

/-- Equivalence between membership in `girSubFeasibleSet φ A b σ xk` and the linearized residual
constraint under `IsLossPhi φ`. -/
theorem mem_girSubFeasibleSet_iff_linearized_le {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    x ∈ girSubFeasibleSet φ A b σ xk ↔
      residualLoss φ A b xk +
        ∑ i : Fin m,
          derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) *
            ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2 - (⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) ≤ σ := by
  rw [mem_girSubFeasibleSet_iff, girSigma_def, norm_matVecLp_girMatrix_sub_girRhs_sq hφ A b xk x,
    norm_matVecLp_girMatrix_sub_girRhs_sq hφ A b xk xk]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- Equivalence between membership in `girSubFeasibleSet φ A b σ xk` and existence of a slack
vector `u ∈ girBall φ A b σ xk` satisfying `A_k x - u = b^k`. -/
theorem mem_girSubFeasibleSet_iff_exists_girBall {m n : ℕ} (φ : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    x ∈ girSubFeasibleSet φ A b σ xk ↔
      ∃ u ∈ girBall φ A b σ xk, matVecLp (girMatrix φ A b xk) x - u = girRhs φ A b xk := by
  rw [mem_girSubFeasibleSet_iff]
  constructor
  · intro hx
    exact ⟨matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk, mem_girBall_iff.mpr hx,
      sub_sub_cancel _ _⟩
  · rintro ⟨u, hu, heq⟩
    have hu_eq : matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk = u :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp heq).trans (add_comm _ _))
    rw [hu_eq]
    exact mem_girBall_iff.mp hu

/-- Convexity of the subproblem feasible set `girSubFeasibleSet φ A b σ xk`. -/
theorem convex_girSubFeasibleSet {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (girSubFeasibleSet φ A b σ xk) := by
  have hpre : girSubFeasibleSet φ A b σ xk =
      (fun x ↦ matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk) ⁻¹' girBall φ A b σ xk := by
    ext x
    simp [mem_girSubFeasibleSet_iff, mem_girBall_iff]
  rw [hpre]
  intro x hx y hy c d hc hd hcd
  simp only [Set.mem_preimage] at hx hy ⊢
  have hcomb : matVecLp (girMatrix φ A b xk) (c • x + d • y) - girRhs φ A b xk =
      c • (matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk) +
        d • (matVecLp (girMatrix φ A b xk) y - girRhs φ A b xk) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc
      c • matVecLp (girMatrix φ A b xk) x + d • matVecLp (girMatrix φ A b xk) y -
          girRhs φ A b xk
        = c • matVecLp (girMatrix φ A b xk) x + d • matVecLp (girMatrix φ A b xk) y -
            (c + d) • girRhs φ A b xk := by rw [hcd, one_smul]
      _ = c • matVecLp (girMatrix φ A b xk) x - c • girRhs φ A b xk +
            (d • matVecLp (girMatrix φ A b xk) y - d • girRhs φ A b xk) := by
          rw [add_smul]; abel
  rw [hcomb]
  exact convex_girBall φ A b σ xk hx hy hc hd hcd

/-- Closedness of the subproblem feasible set `girSubFeasibleSet φ A b σ xk`. -/
theorem isClosed_girSubFeasibleSet {m n : ℕ} (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    IsClosed (girSubFeasibleSet φ A b σ xk) := by
  rw [girSubFeasibleSet_def]
  exact isClosed_le
    ((((matVecLp (girMatrix φ A b xk)).continuous.sub continuous_const).norm).pow 2)
    continuous_const

/-- Reweighted pseudoinverse identity `A_k (A^† b) = b^k` under full row rank `A.rank = m`. -/
theorem matVecLp_girMatrix_pinvVec_eq_girRhs {m n : ℕ} (φ : ℝ → ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) :
    matVecLp (girMatrix φ A b xk) (pinvVec A b) = girRhs φ A b xk := by
  refine sub_eq_zero.mp ?_
  ext i
  rw [matVecLp_girMatrix_sub_girRhs_apply]
  have hi : ⟪rowVec A i, pinvVec A b⟫_ℝ = b i := by
    rw [← matVecLp_apply, matVecLp_pinvVec hA b]
  simp [hi]

/-- Nonnegativity of `girSigma φ A b σ xk` whenever `xk ∈ feasibleSet φ A b σ`. -/
theorem girSigma_nonneg {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) :
    0 ≤ girSigma φ A b σ xk := by
  rw [girSigma_def]
  rw [mem_feasibleSet_iff] at hxk
  nlinarith [sq_nonneg ‖matVecLp (girMatrix φ A b xk) xk - girRhs φ A b xk‖]

/-- Under `IsModelAssumption ψ φ A b σ`, the relaxed radius satisfies `girSigma φ A b σ xk ≤ σ`
for every `xk`. -/
theorem girSigma_le_sigma {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    girSigma φ A b σ xk ≤ σ := by
  have hmaj := residualLoss_le_add_norm_girMatrix_sq_sub h.2.1 A b xk (pinvVec A b)
  rw [residualLoss_pinvVec h, matVecLp_girMatrix_pinvVec_eq_girRhs φ h.2.2.1 b xk, sub_self,
    norm_zero, zero_pow two_ne_zero] at hmaj
  rw [girSigma_def]
  linarith

/-- Under `IsModelAssumption ψ φ A b σ` and `HoldsMFCQ φ A b σ`, every feasible iterate `xk`
has strictly positive relaxed radius `0 < girSigma φ A b σ xk`. -/
theorem girSigma_pos {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (hmfcq : HoldsMFCQ φ A b σ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) :
    0 < girSigma φ A b σ xk := by
  rw [mem_feasibleSet_iff] at hxk
  rcases lt_or_eq_of_le hxk with hlt | heq
  · rw [girSigma_def]
    nlinarith [sq_nonneg ‖matVecLp (girMatrix φ A b xk) xk - girRhs φ A b xk‖]
  · rw [girSigma_def, heq, norm_matVecLp_girMatrix_sub_girRhs_sq h.2.1 A b xk xk]
    have hgrad_ne := holdsMFCQ_iff.mp hmfcq xk heq
    have hex_ne : ∃ i : Fin m,
        derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) *
          (⟪rowVec A i, xk⟫_ℝ - b i) ≠ 0 := by
      by_contra! hall0
      apply hgrad_ne
      rw [constraintGradHalf_def]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, zero_smul]
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hderiv_ne : derivWithin φ (Set.Ici 0) ((⟪rowVec A i₀, xk⟫_ℝ - b i₀) ^ 2) ≠ 0 :=
      left_ne_zero_of_mul hi₀
    have hres_ne : ⟪rowVec A i₀, xk⟫_ℝ - b i₀ ≠ 0 := right_ne_zero_of_mul hi₀
    have hderiv_pos : 0 < derivWithin φ (Set.Ici 0) ((⟪rowVec A i₀, xk⟫_ℝ - b i₀) ^ 2) :=
      lt_of_le_of_ne (h.2.1.derivWithin_nonneg (sq_nonneg _)) hderiv_ne.symm
    have hsum_pos : 0 < ∑ i : Fin m,
        derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) *
          (⟪rowVec A i, xk⟫_ℝ - b i) ^ 2 :=
      Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (h.2.1.derivWithin_nonneg (sq_nonneg _)) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos hderiv_pos (pow_pos (abs_pos.mpr hres_ne) 2 |>.trans_eq
          (sq_abs _))⟩
    linarith

/-- Under `IsModelAssumption ψ φ A b σ` and `IsSigmaNonDegenerate φ m σ`, every feasible iterate
`xk` satisfies `0 < girSigma φ A b σ xk`. -/
theorem girSigma_pos_of_isSigmaNonDegenerate {m n : ℕ} {ψ φ : ℝ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (hσ : IsSigmaNonDegenerate φ m σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) :
    0 < girSigma φ A b σ xk :=
  girSigma_pos h (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hxk

/-- Any feasible iterate `xk ∈ feasibleSet φ A b σ` belongs to its own relaxed feasible set
`girSubFeasibleSet φ A b σ xk`. -/
theorem self_mem_girSubFeasibleSet {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) :
    xk ∈ girSubFeasibleSet φ A b σ xk := by
  rw [mem_girSubFeasibleSet_iff, girSigma_def]
  rw [mem_feasibleSet_iff] at hxk
  linarith

/-- Whenever `A.rank = m` and `0 ≤ girSigma φ A b σ xk`, `pinvVec A b` belongs to
`girSubFeasibleSet φ A b σ xk`. -/
theorem pinvVec_mem_girSubFeasibleSet {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hσk : 0 ≤ girSigma φ A b σ xk) :
    pinvVec A b ∈ girSubFeasibleSet φ A b σ xk := by
  rw [mem_girSubFeasibleSet_iff, matVecLp_girMatrix_pinvVec_eq_girRhs φ hA b xk, sub_self,
    norm_zero, zero_pow two_ne_zero]
  exact hσk

/-- Under `IsLossPhi φ`, the relaxed feasible set `girSubFeasibleSet φ A b σ xk` is contained in
`feasibleSet φ A b σ`. -/
theorem girSubFeasibleSet_subset_feasibleSet {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} :
    girSubFeasibleSet φ A b σ xk ⊆ feasibleSet φ A b σ := by
  intro x hx
  rw [mem_girSubFeasibleSet_iff, girSigma_def] at hx
  rw [mem_feasibleSet_iff]
  linarith [residualLoss_le_add_norm_girMatrix_sq_sub hφ A b xk x]

/-- The retraction `girRetract φ A b σ xk` fixes every point already in
`girSubFeasibleSet φ A b σ xk`. -/
theorem girRetract_of_mem {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ girSubFeasibleSet φ A b σ xk) :
    girRetract φ A b σ xk x = x := by
  rw [girRetract_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_girSubFeasibleSet_iff.mp hx) hnot

/-- Whenever `A.rank = m` and `0 ≤ girSigma φ A b σ xk`, `girRetract φ A b σ xk x` lies in
`girSubFeasibleSet φ A b σ xk` for every `x`. -/
theorem girRetract_mem_girSubFeasibleSet {m n : ℕ} {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hσk : 0 ≤ girSigma φ A b σ xk) (x : EuclideanSpace ℝ (Fin n)) :
    girRetract φ A b σ xk x ∈ girSubFeasibleSet φ A b σ xk := by
  rw [mem_girSubFeasibleSet_iff, girRetract_def]
  split_ifs with hle
  · exact hle
  · let r : ℝ := ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖
    have hr_sq_gt : girSigma φ A b σ xk < r ^ 2 := not_le.mp hle
    have hr_pos : 0 < r := by
      by_contra hr_np
      have hr0 : r = 0 := le_antisymm (not_lt.mp hr_np) (norm_nonneg _)
      rw [hr0, zero_pow two_ne_zero] at hr_sq_gt
      linarith
    let α : ℝ := Real.sqrt (girSigma φ A b σ xk) / r
    have hα_nn : 0 ≤ α := div_nonneg (Real.sqrt_nonneg _) hr_pos.le
    have hvec : matVecLp (girMatrix φ A b xk) ((1 - α) • pinvVec A b + α • x) -
        girRhs φ A b xk = α • (matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk) := by
      rw [map_add, map_smul, map_smul, matVecLp_girMatrix_pinvVec_eq_girRhs φ hA b xk, sub_smul,
        one_smul, smul_sub]
      abel
    change ‖matVecLp (girMatrix φ A b xk) ((1 - α) • pinvVec A b + α • x) -
      girRhs φ A b xk‖ ^ 2 ≤ girSigma φ A b σ xk
    rw [hvec, norm_smul, Real.norm_of_nonneg hα_nn]
    change (α * r) ^ 2 ≤ girSigma φ A b σ xk
    dsimp [α]
    rw [div_mul_cancel₀ _ hr_pos.ne', Real.sq_sqrt hσk]

/-- Under `IsModelAssumption ψ φ A b σ` and `xk ∈ feasibleSet φ A b σ`, the retracted point
`girRetract φ A b σ xk x` lies in `feasibleSet φ A b σ` for every `x`. -/
theorem girRetract_mem_feasibleSet {m n : ℕ} {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    girRetract φ A b σ xk x ∈ feasibleSet φ A b σ :=
  girSubFeasibleSet_subset_feasibleSet h.2.1
    (girRetract_mem_girSubFeasibleSet h.2.2.1 (girSigma_nonneg hxk) x)

/-! ### Subproblem objective continuity, level-boundedness, and solution attainment -/

/-- Continuity of `weightedGroupL1 ω 𝒢` for any weight vector `ω` and group family `𝒢`. -/
theorem continuous_weightedGroupL1 {n q : ℕ} (ω : EuclideanSpace ℝ (Fin q))
    (𝒢 : Fin q → Finset (Fin n)) :
    Continuous (weightedGroupL1 ω 𝒢) := by
  have heq : weightedGroupL1 ω 𝒢 =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin q, |ω i * ‖groupBlock 𝒢 i x‖| := by
    ext x
    rw [weightedGroupL1_def]
    simp
  rw [heq]
  refine continuous_sum_finset _ fun i _ ↦ ?_
  exact (continuous_const.mul (continuous_groupBlock 𝒢 i).norm).abs

/-- Under a group partition `𝒢` and strictly positive weights `ω_i > 0`, every sublevel set of
`weightedGroupL1 ω 𝒢` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_sublevel_weightedGroupL1 {n q : ℕ} {𝒢 : Fin q → Finset (Fin n)}
    (h𝒢 : IsGroupPartition 𝒢) {ω : EuclideanSpace ℝ (Fin q)} (hω : ∀ i, 0 < ω i) (R : ℝ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | weightedGroupL1 ω 𝒢 x ≤ R} := by
  let M : ℝ := max 0 R
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ i : Fin q, (M / ω i) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxM : weightedGroupL1 ω 𝒢 x ≤ M := le_trans hx (le_max_right 0 R)
  have hω_nn : ∀ i, 0 ≤ ω i := fun i ↦ (hω i).le
  rw [weightedGroupL1_eq_sum_of_nonneg hω_nn] at hxM
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sum_norm_groupBlock_sq_eq h𝒢 x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm : ω i * ‖groupBlock 𝒢 i x‖ ≤ M := by
    refine le_trans ?_ hxM
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hω_nn j) (norm_nonneg (groupBlock 𝒢 j x))) (Finset.mem_univ i)
  have hdiv : ‖groupBlock 𝒢 i x‖ ≤ M / ω i := (le_div_iff₀' (hω i)).mpr hterm
  nlinarith [norm_nonneg (groupBlock 𝒢 i x), div_nonneg (le_max_left 0 R) (hω_nn i)]

/-- Under `IsModelAssumption ψ φ A b σ`, `IsGroupPartition 𝒢`, and `xk ∈ feasibleSet φ A b σ`,
the outer convex subproblem of minimizing `weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢` over
`girSubFeasibleSet φ A b σ xk` attains a global minimum. -/
theorem exists_isMinOn_girSubFeasibleSet {m n q : ℕ} {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) :
    {x ∈ girSubFeasibleSet φ A b σ xk |
      IsMinOn (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢)
        (girSubFeasibleSet φ A b σ xk) x}.Nonempty := by
  let ω : EuclideanSpace ℝ (Fin q) := girOmega ψ 𝒢 xk
  have hω_pos : ∀ i : Fin q, 0 < ω i := fun i ↦ by
    dsimp [ω]
    rw [girOmega_apply]
    exact h.1.derivWithin_pos (norm_nonneg _)
  let R : ℝ := weightedGroupL1 ω 𝒢 xk
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    girSubFeasibleSet φ A b σ xk ∩ {x | weightedGroupL1 ω 𝒢 x ≤ R}
  have hK_ne : K.Nonempty := ⟨xk, self_mem_girSubFeasibleSet hxk, le_refl R⟩
  have hK_cl : IsClosed K :=
    (isClosed_girSubFeasibleSet φ A b σ xk).inter
      (isClosed_le (continuous_weightedGroupL1 ω 𝒢) continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    (isBounded_sublevel_weightedGroupL1 h𝒢 hω_pos R).subset Set.inter_subset_right
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_cl hK_bdd
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_weightedGroupL1 ω 𝒢).continuousOn
  refine ⟨xStar, hxStar_K.1, fun y hy ↦ ?_⟩
  by_cases hyR : weightedGroupL1 ω 𝒢 y ≤ R
  · exact hxStar_min ⟨hy, hyR⟩
  · exact le_trans hxStar_K.2 (le_of_not_ge hyR)

end

end Papers.arxiv_2511_19163
