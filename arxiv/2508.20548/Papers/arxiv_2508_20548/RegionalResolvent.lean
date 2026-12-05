module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.IntegrationByParts

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# One-Dimensional Regional Operator and Kochubei Resolvent Inversion

Formalization of Section 7.1 operator reductions and Kochubei resolvent theory
(`Neumann_AK-10.tex`, `\eqref{7-3}`--`\eqref{7-6}`)
under standard Lean axioms: the regional operator $\Delta^\alpha_N$, ground Dirichlet eigenvalue
$\lambda_N$, restricted Dirichlet operator $D^{\alpha, 1}_N$, ultrametric reductions
`\eqref{7-3}`--`\eqref{7-6}`, variational bound, Kochubei resolvent kernel $r_\mu$, and exact
two-sided/distributional inversion for $R_\mu = (\Delta^\alpha_N + \mu I)^{-1}$ ($\alpha > 1$,
$\mu > 0$).

## Source correspondence

* `Neumann_AK-10.tex` (`\label{sec7}`, L609--665):
  - `regionalVladimirovOp`, `ballEigenvalue`, `restrictedDirichletOp`: L609--615.
  - `\eqref{7-3}`: `vladimirovConst_mul_exterior_ball`; variational bound (L629):
    `ballEigenvalue_mul_integral_sq_le`.
  - `\eqref{7-4}`--`\eqref{7-6}`: `vladimirovOp_ball_eq_regional_add_sub`,
    `neumannNormalOp_ball_eq_zero_iff`, `vladimirovOp_ball_eq_of_eqOn_compl_const`.
  - Kochubei kernel and resolvent (L654--659): `kochubeiKernel`, `kochubeiResolvent`,
    `kochubeiResolvent_regionalVladimirovOp_add_eq`,
    `regionalVladimirovOp_add_kochubeiResolvent_eq`,
    `integral_kochubeiResolvent_mul_regionalVladimirovOp_add`,
    `integral_kochubeiResolvent_ballEigenvalue_mul_vladimirovOp`.

## Formalization Notes: None in this module.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_20548

/-! ### Regional Vladimirov--Taibleson Operator and Ultrametric Reductions -/

section BallEigenvalue

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Ground Dirichlet eigenvalue $\lambda_N = \frac{q - 1}{q(1 - q^{-\alpha - 1})} q^{-\alpha N}$
of $D^{\alpha, 1}_N$ on $L^2(B_N(K^1))$. -/
noncomputable def ballEigenvalue (α : ℝ) (N : ℤ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) - 1) / ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
    (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ))

/-- Unfolding equation for `ballEigenvalue`. -/
theorem ballEigenvalue_def (α : ℝ) (N : ℤ) : ballEigenvalue K α N =
    ((Nat.card 𝓀[K] : ℝ) - 1) / ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
      (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) := by rfl

variable {K}

private lemma card_res_gt_one : (1 : ℝ) < Nat.card 𝓀[K] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma card_res_pos : (0 : ℝ) < Nat.card 𝓀[K] :=
  zero_lt_one.trans (card_res_gt_one (K := K))

/-- For $\alpha > 0$, `ballEigenvalue K α N` is strictly positive. -/
theorem ballEigenvalue_pos {α : ℝ} (hα : 0 < α) (N : ℤ) : 0 < ballEigenvalue K α N := by
  have hq1 := card_res_gt_one (K := K); rw [ballEigenvalue_def]
  exact mul_pos (div_pos (sub_pos.mpr hq1) (mul_pos (zero_lt_one.trans hq1)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)))))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hq1) _)

private lemma isLocallyConstant_indicator_of_isLocallyConstant {E : Type*} [Zero E] {n : ℕ}
    (N : ℤ) {u : (Fin n → K) → E} (hu : IsLocallyConstant u) :
    IsLocallyConstant ((localClosedBall K n N).indicator u) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x; by_cases hx : x ∈ localClosedBall K n N
  · filter_upwards [(isOpen_localClosedBall n N).mem_nhds hx, hu.eventually_eq x] with y hy hyu
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, hyu]
  · filter_upwards [(isClosed_localClosedBall n N).isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

private lemma exists_bound_of_isLocallyConstant_supp {n : ℕ} (N : ℤ) {u : (Fin n → K) → ℝ}
    (hu_loc : IsLocallyConstant u) (hu_supp : EqOn u 0 (localClosedBall K n N)ᶜ) :
    ∃ C : ℝ, ∀ w : Fin n → K, |u w| ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_localClosedBall (K := K) n N).image hu_loc.continuous.norm).bddAbove
  refine ⟨max C 0, fun w ↦ ?_⟩; by_cases hw : w ∈ localClosedBall K n N
  · exact (hC ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  · simp [hu_supp hw]

private lemma exists_bound_indicator_localClosedBall {n : ℕ} (N : ℤ) {u : (Fin n → K) → ℝ}
    (hu : IsLocallyConstant ((localClosedBall K n N).indicator u)) :
    ∃ C : ℝ, ∀ x : Fin n → K, |(localClosedBall K n N).indicator u x| ≤ C :=
  exists_bound_of_isLocallyConstant_supp N hu fun _ hx ↦ Set.indicator_of_notMem hx _

end BallEigenvalue

section RegionalOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- One-dimensional regional Vladimirov--Taibleson operator on $B_N(K^1)$:
$(\Delta^\alpha_N u)(x) = c_{1, \alpha} \int_{B_N}
  \frac{u(x) - u(y)}{\lVert x - y \rVert_{K^1}^{1 + \alpha}}\, dy$. -/
noncomputable def regionalVladimirovOp (α : ℝ) (N : ℤ) (u : (Fin 1 → K) → ℝ)
    (x : Fin 1 → K) : ℝ :=
  vladimirovConst K 1 α * ∫ y in localClosedBall K 1 N,
    (u x - u y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α) ∂(localVecAddHaar K 1)

/-- Unfolding equation for `regionalVladimirovOp`. -/
theorem regionalVladimirovOp_def (α : ℝ) (N : ℤ) (u : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    regionalVladimirovOp K α N u x = vladimirovConst K 1 α * ∫ y in localClosedBall K 1 N,
      (u x - u y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α) ∂(localVecAddHaar K 1) := by rfl

/-- Restricted Dirichlet Vladimirov--Taibleson operator $D^{\alpha, 1}_N u
= D^{\alpha, 1}(\mathbf{1}_{B_N} u)$ on $B_N(K^1)$. -/
noncomputable def restrictedDirichletOp (α : ℝ) (N : ℤ) (u : (Fin 1 → K) → ℝ)
    (x : Fin 1 → K) : ℝ :=
  vladimirovOp K 1 α ((localClosedBall K 1 N).indicator u) x

/-- Unfolding equation for `restrictedDirichletOp`. -/
theorem restrictedDirichletOp_def (α : ℝ) (N : ℤ) (u : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    restrictedDirichletOp K α N u x =
      vladimirovOp K 1 α ((localClosedBall K 1 N).indicator u) x := by rfl

variable {K}

private lemma isFiniteMeasure_ball (N : ℤ) :
    IsFiniteMeasure ((localVecAddHaar K 1).restrict (localClosedBall K 1 N)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall 1 N).measure_lt_top⟩

/-- Constant functions lie in the kernel of `regionalVladimirovOp`. -/
@[simp] theorem regionalVladimirovOp_const (α : ℝ) (N : ℤ) (c : ℝ) (x : Fin 1 → K) :
    regionalVladimirovOp K α N (fun _ ↦ c) x = 0 := by simp [regionalVladimirovOp_def]

/-- Scalar homogeneity of `regionalVladimirovOp`. -/
theorem regionalVladimirovOp_smul (α : ℝ) (N : ℤ) (c : ℝ) (u : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    regionalVladimirovOp K α N (c • u) x = c * regionalVladimirovOp K α N u x := by
  simp_rw [regionalVladimirovOp_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc,
    integral_const_mul]; ring

/-- Pointwise additivity of `regionalVladimirovOp` under integrability on $B_N(K^1)$. -/
theorem regionalVladimirovOp_add {α : ℝ} {N : ℤ} {u v : (Fin 1 → K) → ℝ} {x : Fin 1 → K}
    (hu : IntegrableOn (fun y : Fin 1 → K ↦
      (u x - u y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α))
      (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hv : IntegrableOn (fun y : Fin 1 → K ↦
      (v x - v y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α))
      (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    regionalVladimirovOp K α N (u + v) x =
      regionalVladimirovOp K α N u x + regionalVladimirovOp K α N v x := by
  simp_rw [regionalVladimirovOp_def, Pi.add_apply, add_sub_add_comm, add_div]
  rw [integral_add hu hv, mul_add]

private lemma integrableOn_regionalVladimirovIntegrand {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u : (Fin 1 → K) → ℝ} (hu : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    IntegrableOn (fun y : Fin 1 → K ↦
      (u x - u y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α))
      (localClosedBall K 1 N) (localVecAddHaar K 1) := by
  obtain ⟨C, hC⟩ := exists_bound_indicator_localClosedBall N hu
  refine ((integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu
    ⟨C, fun y ↦ Real.norm_eq_abs _ ▸ hC y⟩ x).integrableOn).congr_fun (fun y hy ↦ by
      dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Nat.cast_one])
    (measurableSet_localClosedBall 1 N)

/-- **Exterior constant integral `\eqref{7-3}`:** for $\alpha > 0$,
$c_{1, \alpha} \int_{\lvert y \rvert_K > q^N} \lvert y \rvert_K^{-(\alpha + 1)}\, dy =
\lambda_N$. -/
theorem vladimirovConst_mul_exterior_ball {α : ℝ} (hα : 0 < α) (N : ℤ) :
    vladimirovConst K 1 α * ∫ y in (localClosedBall K 1 N)ᶜ,
      ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹ ∂(localVecAddHaar K 1) =
      ballEigenvalue K α N := by
  have hden_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (card_res_gt_one (K := K))
      (by linarith))).ne'
  rw [show ((1 : ℝ) + α) = ((1 : ℕ) : ℝ) + α from by norm_num,
    vladimirovConst_mul_exterior K 1 hα N, ballEigenvalue_def]
  simp only [Nat.cast_one, zpow_neg_one, neg_mul, mul_comm (N : ℝ) α]
  field_simp [(card_res_pos (K := K)).ne', hden_ne]

/-- **One-dimensional ultrametric identity `\eqref{7-4}`:** for $\alpha > 0$, $u$ locally constant
on $B_N(K^1)$ with $u / \lVert \cdot \rVert^{1 + \alpha} \in L^1(B_N^c)$, and $x \in B_N(K^1)$,
$(D^{\alpha, 1} u)(x) = (\Delta^\alpha_N u)(x) + \lambda_N u(x) -
  c_{1, \alpha} \int_{B_N^c} u(y) \lVert y \rVert_{K^1}^{-(1 + \alpha)}\, dy$. -/
theorem vladimirovOp_ball_eq_regional_add_sub {α : ℝ} (hα : 0 < α) {N : ℤ}
    {u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hu_int_compl : IntegrableOn (fun y : Fin 1 → K ↦
      u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α))
      (localClosedBall K 1 N)ᶜ (localVecAddHaar K 1))
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    vladimirovOp K 1 α u x =
      regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x -
        vladimirovConst K 1 α * ∫ y in (localClosedBall K 1 N)ᶜ,
          u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α) ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  have hint_inv : IntegrableOn (fun y ↦ u x * ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹) Bᶜ μ := by
    rw [IntegrableOn]; simpa only [Nat.cast_one] using
      (integrableOn_inv_rpow_localClosedBall_compl (K := K) (n := 1) hα N).const_mul (u x)
  have hcompl_eq : EqOn (fun y ↦ (u x - u y) / (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α))
      (fun y ↦ u x * ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹ -
        u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α)) Bᶜ := fun y hy ↦ by
    dsimp only; rw [localSupNorm_sub_eq_right_of_lt
      ((mem_localClosedBall_iff.mp hx).trans_lt (not_le.mp hy)), sub_div, div_eq_mul_inv]
  rw [vladimirovOp_def]; simp only [Nat.cast_one]; rw [← setIntegral_univ,
    ← Set.union_compl_self B, setIntegral_union disjoint_compl_right hB_meas.compl
      (integrableOn_regionalVladimirovIntegrand hα N hu_loc hx)
      ((hint_inv.sub hu_int_compl).congr_fun hcompl_eq.symm hB_meas.compl),
    setIntegral_congr_fun hB_meas.compl hcompl_eq, integral_sub hint_inv hu_int_compl,
    integral_const_mul, mul_add, mul_sub, ← regionalVladimirovOp_def, mul_left_comm _ (u x),
    vladimirovConst_mul_exterior_ball hα N]; ring

/-- **Restricted Dirichlet decomposition (Section 7.1, L613):** for $\alpha > 0$,
$D^{\alpha, 1}_N u = \Delta^\alpha_N u + \lambda_N u$ on $B_N(K^1)$. -/
theorem restrictedDirichletOp_eq_regionalVladimirovOp_add {α : ℝ} (hα : 0 < α) {N : ℤ}
    {u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    restrictedDirichletOp K α N u x =
      regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x := by
  set B := localClosedBall K 1 N
  have hzero : EqOn (fun y ↦ B.indicator u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α))
      (fun _ ↦ 0) Bᶜ := fun y hy ↦ by dsimp only; rw [Set.indicator_of_notMem hy, zero_div]
  have hu_ind : IsLocallyConstant ((localClosedBall K 1 N).indicator (B.indicator u)) := by
    simpa [B, Set.indicator_indicator, Set.inter_self] using hu_loc
  rw [restrictedDirichletOp_def, vladimirovOp_ball_eq_regional_add_sub hα hu_ind
      (integrableOn_zero.congr_fun hzero.symm (measurableSet_localClosedBall 1 N).compl) hx,
    setIntegral_congr_fun (measurableSet_localClosedBall 1 N).compl hzero,
    integral_zero, mul_zero, sub_zero, Set.indicator_of_mem hx]
  simp_rw [regionalVladimirovOp_def]
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun y hy ↦ by
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]]

/-- Constant functions on $B_N(K^1)$ lie in the kernel of $\Delta^\alpha_N$ on $B_N(K^1)$. -/
theorem regionalVladimirovOp_indicator_localClosedBall (α : ℝ) (N : ℤ) {x : Fin 1 → K}
    (hx : x ∈ localClosedBall K 1 N) :
    regionalVladimirovOp K α N ((localClosedBall K 1 N).indicator fun _ ↦ 1) x = 0 := by
  have h0 : EqOn (fun y ↦ ((localClosedBall K 1 N).indicator (fun _ ↦ (1 : ℝ)) x -
      (localClosedBall K 1 N).indicator (fun _ ↦ (1 : ℝ)) y) /
      (localSupNorm K 1 (x - y)) ^ ((1 : ℝ) + α)) (fun _ ↦ 0) (localClosedBall K 1 N) :=
    fun y hy ↦ by
      dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, sub_self, zero_div]
  rw [regionalVladimirovOp_def, setIntegral_congr_fun (measurableSet_localClosedBall 1 N) h0,
    integral_zero, mul_zero]

/-- $\mathbf{1}_{B_N(K^1)}$ is an eigenfunction of $D^{\alpha, 1}_N$ with eigenvalue
$\lambda_N$. -/
theorem restrictedDirichletOp_indicator_localClosedBall {α : ℝ} (hα : 0 < α) (N : ℤ)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    restrictedDirichletOp K α N ((localClosedBall K 1 N).indicator fun _ ↦ 1) x =
      ballEigenvalue K α N := by
  have hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator
      ((localClosedBall K 1 N).indicator fun _ : Fin 1 → K ↦ (1 : ℝ))) := by
    rw [Set.indicator_indicator, Set.inter_self]
    exact isLocallyConstant_indicator_of_isLocallyConstant N (IsLocallyConstant.const 1)
  rw [restrictedDirichletOp_eq_regionalVladimirovOp_add hα hu_loc hx,
    regionalVladimirovOp_indicator_localClosedBall α N hx, Set.indicator_of_mem hx,
    mul_one, zero_add]

/-- Nonnegativity of $\int_{B_N} u\, \Delta^\alpha_N u\, dx$ via coordinate symmetrization. -/
theorem integral_mul_regionalVladimirovOp_nonneg {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u)) :
    0 ≤ ∫ x in localClosedBall K 1 N, u x * regionalVladimirovOp K α N u x
      ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ := localVecAddHaar K 1; set uN := B.indicator u
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  obtain ⟨C, hC⟩ := exists_bound_indicator_localClosedBall N hu_loc
  let F : (Fin 1 → K) × (Fin 1 → K) → ℝ := fun p ↦
    uN p.1 * ((uN p.1 - uN p.2) / (localSupNorm K 1 (p.1 - p.2)) ^ ((1 : ℝ) + α))
  let F' : (Fin 1 → K) × (Fin 1 → K) → ℝ := fun p ↦
    uN p.2 * ((uN p.2 - uN p.1) / (localSupNorm K 1 (p.1 - p.2)) ^ ((1 : ℝ) + α))
  have hden_m : Measurable (fun p : (Fin 1 → K) × (Fin 1 → K) ↦
      (localSupNorm K 1 (p.1 - p.2)) ^ ((1 : ℝ) + α)) :=
    ((continuous_localSupNorm 1).comp (continuous_fst.sub continuous_snd)).measurable.pow_const _
  have hu1 : Measurable (fun p : (Fin 1 → K) × (Fin 1 → K) ↦ uN p.1) :=
    hu_loc.continuous.measurable.comp measurable_fst
  have hu2 : Measurable (fun p : (Fin 1 → K) × (Fin 1 → K) ↦ uN p.2) :=
    hu_loc.continuous.measurable.comp measurable_snd
  have hdom := ((integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded hα N hu_loc
    ⟨C, hC⟩).mono_set (prod_subset_offComplDomain_left : B ×ˢ B ⊆ _)).norm.const_mul C
  have hInt_F : IntegrableOn F (B ×ˢ B) (μ.prod μ) :=
    hdom.mono' (hu1.mul ((hu1.sub hu2).div hden_m)).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F, uN]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (hC p.1) (abs_nonneg _))
  have hInt_F' : IntegrableOn F' (B ×ˢ B) (μ.prod μ) :=
    hdom.mono' (hu2.mul ((hu2.sub hu1).div hden_m)).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [F', uN]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Nat.cast_one,
          abs_div (uN p.2 - uN p.1), abs_sub_comm (uN p.2) (uN p.1), ← abs_div]
        exact mul_le_mul_of_nonneg_right (hC p.2) (abs_nonneg _))
  have hswap_eq : ∫ p in B ×ˢ B, F' p ∂(μ.prod μ) = ∫ p in B ×ˢ B, F p ∂(μ.prod μ) := by
    have hInt_F'_prod : Integrable F' ((μ.restrict B).prod (μ.restrict B)) := by
      rwa [Measure.prod_restrict]
    rw [setIntegral_prod _ hInt_F', setIntegral_prod _ hInt_F,
      integral_integral_swap hInt_F'_prod]
    exact setIntegral_congr_fun hB_meas fun y _ ↦ setIntegral_congr_fun hB_meas fun x _ ↦ by
      dsimp only [F, F']; rw [localSupNorm_sub_comm y x]
  have hadd : 0 ≤ ∫ p in B ×ˢ B, F p ∂(μ.prod μ) + ∫ p in B ×ˢ B, F' p ∂(μ.prod μ) := by
    rw [← integral_add hInt_F hInt_F']
    refine integral_nonneg fun p ↦ (div_nonneg (sq_nonneg (uN p.1 - uN p.2))
      (Real.rpow_nonneg (localSupNorm_nonneg (K := K) (p.1 - p.2)) _)).trans_eq
        (by dsimp only [F, F']; ring)
  have hprod_eq : ∫ x in B, u x * regionalVladimirovOp K α N u x ∂μ =
      vladimirovConst K 1 α * ∫ p in B ×ˢ B, F p ∂(μ.prod μ) := by
    rw [setIntegral_prod F hInt_F, ← integral_const_mul]
    refine setIntegral_congr_fun hB_meas fun x hx ↦ ?_
    rw [regionalVladimirovOp_def, mul_left_comm, ← integral_const_mul]; congr 1
    exact setIntegral_congr_fun hB_meas fun y hy ↦ by
      dsimp only [F, uN]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  rw [hprod_eq]; exact mul_nonneg (vladimirovConst_pos K 1 hα).le (by linarith)

/-- **Variational lower bound for the ground eigenvalue (Section 7.1, L629):**
for $\alpha > 0$ and $u$ locally constant on $B_N(K^1)$,
$\lambda_N \int_{B_N} u(x)^2\, dx \le \int_{B_N} u(x) (D^{\alpha, 1}_N u)(x)\, dx$. -/
theorem ballEigenvalue_mul_integral_sq_le {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u)) :
    ballEigenvalue K α N * ∫ x in localClosedBall K 1 N, u x ^ 2 ∂(localVecAddHaar K 1) ≤
      ∫ x in localClosedBall K 1 N, u x * restrictedDirichletOp K α N u x
        ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  obtain ⟨C, hC⟩ := exists_bound_indicator_localClosedBall N hu_loc
  have := isFiniteMeasure_ball (K := K) N
  have hu_L2 : MemLp u 2 (μ.restrict B) :=
    (MemLp.of_bound hu_loc.continuous.aestronglyMeasurable.restrict C
      (Filter.Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hC x)).ae_eq
      ((ae_restrict_mem hB_meas).mono fun x hx ↦ Set.indicator_of_mem hx _)
  have hreg_L2 : MemLp (regionalVladimirovOp K α N u) 2 (μ.restrict B) :=
    ((memLp_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hu_loc ⟨C, hC⟩).sub
      (hu_L2.const_mul (ballEigenvalue K α N))).ae_eq
      ((ae_restrict_mem hB_meas).mono fun x hx ↦ by
        dsimp only [Pi.sub_apply]; rw [← restrictedDirichletOp_def K α N u x,
          restrictedDirichletOp_eq_regionalVladimirovOp_add hα hu_loc hx]; ring)
  have hcongr : EqOn (fun x ↦ u x * restrictedDirichletOp K α N u x)
      (fun x ↦ u x * regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x ^ 2) B :=
    fun x hx ↦ by
      dsimp only; rw [restrictedDirichletOp_eq_regionalVladimirovOp_add hα hu_loc hx]; ring
  have h1 : IntegrableOn (fun x ↦ u x * regionalVladimirovOp K α N u x) B μ :=
    hu_L2.integrable_mul hreg_L2
  have h2 : IntegrableOn (fun x ↦ ballEigenvalue K α N * u x ^ 2) B μ :=
    hu_L2.integrable_sq.const_mul _
  rw [setIntegral_congr_fun hB_meas hcongr, integral_add h1 h2, integral_const_mul]
  linarith [integral_mul_regionalVladimirovOp_nonneg hα N hu_loc]

/-- **Exterior Neumann condition equivalence `\eqref{7-5}`:** for $\alpha > 0$,
$u \in L^1(B_N(K^1))$, and $y \in (B_N(K^1))^c$,
$(\mathcal{N}_\alpha u)(y) = 0 \iff u(y) = q^{-N} \int_{B_N} u(z)\, dz$. -/
theorem neumannNormalOp_ball_eq_zero_iff {α : ℝ} (hα : 0 < α) {N : ℤ} {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1))
    {y : Fin 1 → K} (hy : y ∈ (localClosedBall K 1 N)ᶜ) :
    neumannNormalOp K 1 α (localClosedBall K 1 N) u y = 0 ↔
      u y = (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ z in localClosedBall K 1 N, u z ∂(localVecAddHaar K 1) := by
  have hq0 := card_res_pos (K := K)
  have hcoeff_ne : vladimirovConst K 1 α / (localSupNorm K 1 y) ^ (((1 : ℕ) : ℝ) + α) ≠ 0 :=
    (div_pos (vladimirovConst_pos K 1 hα) (Real.rpow_pos_of_pos ((zpow_pos hq0 N).trans
      (not_le.mp hy)) _)).ne'
  rw [neumannNormalOp_localClosedBall_eq α hy hu, mul_eq_zero, or_iff_right hcoeff_ne,
    sub_eq_zero]; simp only [Nat.cast_one, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, ← mul_assoc, ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero, one_mul]⟩
  rw [← one_mul (u y), ← inv_mul_cancel₀ (zpow_ne_zero N hq0.ne'), mul_assoc, h, zpow_neg]

/-- **Exterior-constant reduction `\eqref{7-6}`:** if $\alpha > 0$, $u$ is locally constant on
$B_N(K^1)$, and $u(y) = h$ for $y \in (B_N(K^1))^c$, then for $x \in B_N(K^1)$,
$(D^{\alpha, 1} u)(x) = (\Delta^\alpha_N u)(x) + \lambda_N u(x) - \lambda_N h$. -/
theorem vladimirovOp_ball_eq_of_eqOn_compl_const {α : ℝ} (hα : 0 < α) {N : ℤ} {h : ℝ}
    {u : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant ((localClosedBall K 1 N).indicator u))
    (hu_compl : ∀ y ∈ (localClosedBall K 1 N)ᶜ, u y = h)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    vladimirovOp K 1 α u x =
      regionalVladimirovOp K α N u x + ballEigenvalue K α N * u x -
        ballEigenvalue K α N * h := by
  set B := localClosedBall K 1 N
  have hcongr : EqOn (fun y ↦ u y / (localSupNorm K 1 y) ^ ((1 : ℝ) + α))
      (fun y ↦ h * ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹) Bᶜ := fun y hy ↦ by
    dsimp only; rw [hu_compl y hy, div_eq_mul_inv]
  have h0 : IntegrableOn (fun y ↦ h * ((localSupNorm K 1 y) ^ ((1 : ℝ) + α))⁻¹) Bᶜ
      (localVecAddHaar K 1) := by
    rw [IntegrableOn]; simpa only [Nat.cast_one] using
      (integrableOn_inv_rpow_localClosedBall_compl (K := K) (n := 1) hα N).const_mul h
  rw [vladimirovOp_ball_eq_regional_add_sub hα hu_loc
      (h0.congr_fun hcongr.symm (measurableSet_localClosedBall 1 N).compl) hx,
    setIntegral_congr_fun (measurableSet_localClosedBall 1 N).compl hcongr, integral_const_mul,
    mul_left_comm _ h, vladimirovConst_mul_exterior_ball hα N, mul_comm h]

end RegionalOperator

/-! ### Kochubei Resolvent Kernel -/

section KochubeiKernel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Kochubei's one-dimensional resolvent kernel on $K$ ($\alpha > 1$, $\mu > 0$):
$r_\mu(x) = \int_{\lvert \eta \rvert_K \ge q^{-N + 1}}
  \frac{\chi(\eta x)}{\lvert \eta \rvert_K^\alpha - \lambda_N + \mu}\, d\eta$. -/
noncomputable def kochubeiKernel [MeasurableSpace K] [BorelSpace K] (χ : AddChar K ℂ) (α : ℝ)
    (N : ℤ) (μ : ℝ) (x : K) : ℝ :=
  Complex.re (∫ η in (valuationBall K N)ᶜ, χ (η * x) /
    (((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ : ℝ) : ℂ)
    ∂(localAddHaar K))

/-- Unfolding equation for `kochubeiKernel`. -/
theorem kochubeiKernel_def [MeasurableSpace K] [BorelSpace K] (χ : AddChar K ℂ) (α : ℝ)
    (N : ℤ) (μ : ℝ) (x : K) :
    kochubeiKernel K χ α N μ x = Complex.re (∫ η in (valuationBall K N)ᶜ, χ (η * x) /
      (((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ : ℝ) : ℂ)
      ∂(localAddHaar K)) := by rfl

private noncomputable def kDenom (α : ℝ) (N : ℤ) (μ : ℝ) (η : K) : ℝ :=
  (normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ

variable {K}

private lemma continuous_normalizedAbsoluteValue_real :
    Continuous (fun η : K ↦ (normalizedAbsoluteValue K η : ℝ)) := by
  simpa only [Function.comp_def, id_eq, localSupNorm_fin_one] using
    (continuous_localSupNorm (K := K) 1).comp (continuous_pi fun _ : Fin 1 ↦ continuous_id)

private lemma normalizedAbsoluteValue_neg_real (η : K) :
    (normalizedAbsoluteValue K (-η) : ℝ) = (normalizedAbsoluteValue K η : ℝ) := by
  rw [← localSupNorm_fin_one (K := K) (fun _ ↦ -η),
    show (fun _ : Fin 1 ↦ -η) = -(fun _ : Fin 1 ↦ η) from rfl,
    localSupNorm_neg, localSupNorm_fin_one]

private lemma kDenom_neg (α : ℝ) (N : ℤ) (μ : ℝ) (η : K) :
    kDenom K α N μ (-η) = kDenom K α N μ η := by
  simp only [kDenom, normalizedAbsoluteValue_neg_real]

private lemma isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall K n) := by
  rw [show valuationBall K n = (Homeomorph.funUnique (Fin 1) K) '' localClosedBall K 1 (-n) from
    Set.ext fun x ↦ by
      simp only [mem_image, Homeomorph.funUnique_apply, mem_localClosedBall_fin_one_iff, neg_neg]
      exact ⟨fun hx ↦ ⟨fun _ ↦ x, hx, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩]
  exact (isCompact_localClosedBall 1 (-n)).image (Homeomorph.funUnique (Fin 1) K).continuous

/-- Characterization of `(valuationBall K N)ᶜ` as
$\{\eta \in K \mid q^{-N + 1} \le \lvert \eta \rvert_K\}$. -/
theorem compl_valuationBall_eq_setOf_le (N : ℤ) :
    (valuationBall K N)ᶜ =
      {η : K | (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) ≤ (normalizedAbsoluteValue K η : ℝ)} := by
  have hq1 := card_res_gt_one (K := K); ext η; refine ⟨fun hη ↦ ?_, fun hle hmem ↦ ?_⟩
  · have hz : (fun _ : Fin 1 ↦ η) ∈ (localClosedBall K 1 (-N))ᶜ := by
      rwa [mem_compl_iff, mem_localClosedBall_fin_one_iff, neg_neg]
    rw [compl_localClosedBall_eq_iUnion_localSphere 1 (-N), mem_iUnion] at hz
    rcases hz with ⟨k, hk⟩; rw [mem_localSphere_iff, localSupNorm_fin_one] at hk
    change (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) ≤ (normalizedAbsoluteValue K η : ℝ)
    rw [hk]; exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
  · rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hmem
    exact ((zpow_lt_zpow_right₀ hq1 (by omega : -N < -N + 1)).trans_le hle).not_ge
      (by simpa using (NNRat.cast_le (K := ℝ)).mpr hmem)

/-- Strict eigenvalue bound $\lambda_N < q^{-\alpha N}$ for $\alpha > 0$. -/
theorem ballEigenvalue_lt_zpow {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ballEigenvalue K α N < (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) := by
  have hq1 := card_res_gt_one (K := K); have hq0 := card_res_pos (K := K)
  have hratio : ((Nat.card 𝓀[K] : ℝ) - 1) /
      ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) < 1 := by
    rw [div_lt_one (mul_pos hq0 (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))))]
    have hq_inv : (Nat.card 𝓀[K] : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hq0.ne'
    linarith [mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith : -α - 1 < (-1 : ℝ))) hq0]
  rw [ballEigenvalue_def]; simpa using mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hq0 _)

/-- **Kochubei symbol lower bound:** for $\alpha > 0$, $\mu \in \mathbb{R}$, and
$\lvert \eta \rvert_K > q^{-N}$, $(1 - q^{-\alpha}) \lvert \eta \rvert_K^\alpha + \mu \le
\lvert \eta \rvert_K^\alpha - \lambda_N + \mu$. -/
theorem kochubeiSymbol_lower_bound {α : ℝ} (hα : 0 < α) (N : ℤ) (μ : ℝ)
    {η : K} (hη : η ∈ (valuationBall K N)ᶜ) :
    (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α)) * (normalizedAbsoluteValue K η : ℝ) ^ α + μ ≤
      (normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ := by
  have hq0 := card_res_pos (K := K); rw [compl_valuationBall_eq_setOf_le] at hη
  have hpow : (Nat.card 𝓀[K] : ℝ) ^ (((-N + 1 : ℤ) : ℝ) * α) ≤
      (normalizedAbsoluteValue K η : ℝ) ^ α :=
    (Real.rpow_le_rpow (zpow_pos hq0 _).le hη hα.le).trans_eq'
      (by rw [Real.rpow_mul hq0.le, Real.rpow_intCast])
  have hmul : (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) ≤
      (Nat.card 𝓀[K] : ℝ) ^ (-α) * (normalizedAbsoluteValue K η : ℝ) ^ α := by
    rw [show (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) =
        (Nat.card 𝓀[K] : ℝ) ^ (-α) * (Nat.card 𝓀[K] : ℝ) ^ (((-N + 1 : ℤ) : ℝ) * α) by
      rw [← Real.rpow_add hq0]; congr 1; push_cast; ring]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hq0.le _)
  linarith [ballEigenvalue_lt_zpow (K := K) hα N]

/-- Strict positivity of the Kochubei denominator on $(B_K(N))^c$ ($\alpha > 0$, $\mu > 0$). -/
theorem kochubeiSymbol_pos {α : ℝ} (hα : 0 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ)
    {η : K} (hη : η ∈ (valuationBall K N)ᶜ) :
    μ ≤ (normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ ∧
      0 < (normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ := by
  have hc : 0 ≤ (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α)) * (normalizedAbsoluteValue K η : ℝ) ^ α :=
    mul_nonneg (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (card_res_gt_one (K := K))
      (neg_lt_zero.mpr hα))).le (Real.rpow_nonneg (by positivity) _)
  have h1 := kochubeiSymbol_lower_bound (K := K) hα N μ hη; exact ⟨by linarith, by linarith⟩

private lemma norm_addChar_div_kDenom {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 0 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {η : K}
    (hη : η ∈ (valuationBall K N)ᶜ) (a : K) :
    ‖χ a / (kDenom K α N μ η : ℂ)‖ = (kDenom K α N μ η)⁻¹ := by
  have hden_pos := (kochubeiSymbol_pos hα N hμ hη).2; dsimp only [kDenom]
  rw [norm_div, hχ.2.1, one_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]

section

variable [MeasurableSpace K] [BorelSpace K]

private lemma measurable_kDenom (α : ℝ) (N : ℤ) (μ : ℝ) : Measurable (kDenom K α N μ) :=
  ((continuous_normalizedAbsoluteValue_real.measurable.pow_const α).sub_const _).add_const _

private lemma measurableSet_valuationBall (n : ℤ) : MeasurableSet (valuationBall K n) := by
  rw [show valuationBall K n =
      (Homeomorph.funUnique (Fin 1) K).symm ⁻¹' localClosedBall K 1 (-n) from
    Set.ext fun x ↦ by simp [localClosedBall_fin_one_eq]]
  exact (measurableSet_localClosedBall 1 (-n)).preimage
    (Homeomorph.funUnique (Fin 1) K).symm.measurable

private lemma measureReal_valuationBall (n : ℤ) :
    (localAddHaar K).real (valuationBall K n) = (Nat.card 𝓀[K] : ℝ) ^ (-n) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Measure.real, localAddHaar_valuationBall, ← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq0,
    ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]

/-- **$L^1$ integrability of the Kochubei symbol reciprocal** on $(B_K(N))^c$
($\alpha > 1$, $\mu > 0$). -/
theorem integrableOn_inv_kochubeiSymbol {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun η : K ↦
        ((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹)
      (valuationBall K N)ᶜ (localAddHaar K) := by
  have hq1 := card_res_gt_one (K := K)
  have hc : 0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  have hbase : IntegrableOn (fun η : K ↦ ((normalizedAbsoluteValue K η : ℝ) ^ α)⁻¹)
      (valuationBall K N)ᶜ (localAddHaar K) := by
    simpa only [neg_neg, sub_add_cancel] using
      integrableOn_inv_rpow_valuationBall_compl (K := K) (by linarith : 0 < α - 1) (-N)
  refine (hbase.const_mul (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹).mono'
    (measurable_kDenom α N μ).inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_valuationBall N).compl] with η hη
  have hη' := hη; rw [compl_valuationBall_eq_setOf_le] at hη'
  have hleft := mul_pos hc
    (Real.rpow_pos_of_pos ((zpow_pos (zero_lt_one.trans hq1) _).trans_le hη') α)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (kochubeiSymbol_pos (by linarith) N hμ hη).2.le)]
  exact (inv_anti₀ hleft (by
    linarith [kochubeiSymbol_lower_bound (K := K) (by linarith : 0 < α) N μ hη])).trans_eq
    (mul_inv _ _)

private lemma integrableOn_kochubeiIntegrand {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) (x : K) :
    IntegrableOn (fun η : K ↦ χ (η * x) / (kDenom K α N μ η : ℂ))
      (valuationBall K N)ᶜ (localAddHaar K) := by
  refine (integrableOn_inv_kochubeiSymbol (K := K) hα N hμ).mono'
    ((hχ.1.comp (continuous_id.mul continuous_const)).measurable.div
      (Complex.measurable_ofReal.comp (measurable_kDenom α N μ))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_valuationBall N).compl] with η hη
  exact (norm_addChar_div_kDenom hχ (by linarith) N hμ hη _).le

/-- **Real-valuedness of the Kochubei kernel integral:** the imaginary part vanishes. -/
theorem kochubeiKernel_im_eq_zero {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    (α : ℝ) (N : ℤ) (μ : ℝ) (x : K) :
    (∫ η in (valuationBall K N)ᶜ, χ (η * x) /
      (((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ : ℝ) : ℂ)
      ∂(localAddHaar K)).im = 0 := by
  set S := (valuationBall K N)ᶜ; set μK := localAddHaar K
  let F : K → ℂ := fun η ↦ χ (η * x) / (kDenom K α N μ η : ℂ)
  let eneg : K ≃ᵐ K := (Homeomorph.neg K).toMeasurableEquiv
  have hpre : eneg ⁻¹' S = S := by
    ext η; change (-η) ∉ valuationBall K N ↔ η ∉ valuationBall K N
    exact not_congr ⟨fun h ↦ by simpa using neg_mem_valuationBall h, neg_mem_valuationBall⟩
  have hmp : MeasurePreserving eneg μK μK := measurePreserving_neg μK
  have hself : ∫ η in S, F η ∂μK = starRingEnd ℂ (∫ η in S, F η ∂μK) := by
    conv_lhs => rw [← hmp.map_eq, setIntegral_map_equiv eneg F S, hpre]
    rw [← integral_conj]
    exact setIntegral_congr_fun (measurableSet_valuationBall N).compl fun η _ ↦ by
      change χ ((-η) * x) / (kDenom K α N μ (-η) : ℂ) = starRingEnd ℂ (F η)
      rw [neg_mul, hχ.apply_neg, kDenom_neg, RCLike.star_def, map_div₀, Complex.conj_ofReal]
  have him : (∫ η in S, F η ∂μK).im = -(∫ η in S, F η ∂μK).im := by
    simpa using congrArg Complex.im hself
  change (∫ η in S, F η ∂μK).im = 0; linarith

/-- Casting `kochubeiKernel` to $\mathbb{C}$ recovers the full complex Fourier integral. -/
theorem ofReal_kochubeiKernel {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    (α : ℝ) (N : ℤ) (μ : ℝ) (x : K) :
    ((kochubeiKernel K χ α N μ x : ℝ) : ℂ) = ∫ η in (valuationBall K N)ᶜ, χ (η * x) /
      (((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ : ℝ) : ℂ)
      ∂(localAddHaar K) :=
  Complex.ext rfl (kochubeiKernel_im_eq_zero hχ α N μ x).symm

/-- Evenness of `kochubeiKernel`: $r_\mu(-x) = r_\mu(x)$. -/
theorem kochubeiKernel_neg {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    (α : ℝ) (N : ℤ) (μ : ℝ) (x : K) :
    kochubeiKernel K χ α N μ (-x) = kochubeiKernel K χ α N μ x := by
  rw [kochubeiKernel_def, kochubeiKernel_def]
  change (∫ η in (valuationBall K N)ᶜ, χ (η * (-x)) / (kDenom K α N μ η : ℂ)
    ∂(localAddHaar K)).re = _
  have hcongr : EqOn (fun η ↦ χ (η * (-x)) / (kDenom K α N μ η : ℂ))
      (fun η ↦ starRingEnd ℂ (χ (η * x) / (kDenom K α N μ η : ℂ))) (valuationBall K N)ᶜ :=
    fun η _ ↦ by
      dsimp only; rw [mul_neg, hχ.apply_neg, RCLike.star_def, map_div₀, Complex.conj_ofReal]
  rw [setIntegral_congr_fun (measurableSet_valuationBall N).compl hcongr,
    integral_conj]; simp [kDenom]

/-- **Compact support of `kochubeiKernel`:** $r_\mu(x) = 0$ for $x \notin B_K(-N)$
($\alpha > 1$, $\mu > 0$). -/
theorem kochubeiKernel_eq_zero_of_notMem {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {x : K}
    (hx : x ∉ valuationBall K (-N)) : kochubeiKernel K χ α N μ x = 0 := by
  have hq1 := card_res_gt_one (K := K)
  have hx_norm : (Nat.card 𝓀[K] : ℝ) ^ N < localSupNorm K 1 (fun _ : Fin 1 ↦ x) := by
    rw [localSupNorm_fin_one]; by_contra! hle
    exact hx (mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
      (by rw [← NNRat.cast_le (K := ℝ)]; push_cast; simpa using hle))
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre : e ⁻¹' (valuationBall K N)ᶜ = (localClosedBall K 1 (-N))ᶜ :=
    Set.ext fun z ↦ by simp [e, localClosedBall_fin_one_eq]
  let f : K → ℂ := fun η ↦ χ (η * x) / (kDenom K α N μ η : ℂ)
  have hint_z : IntegrableOn (f ∘ e) (localClosedBall K 1 (-N))ᶜ (localVecAddHaar K 1) := by
    rw [← hpre, measurePreserving_funUnique_localVecAddHaar.integrableOn_comp_preimage
      e.measurableEmbedding]
    exact integrableOn_kochubeiIntegrand hχ.isSmoothUnitaryAddChar hα N hμ x
  rw [kochubeiKernel_def]; change (∫ η in (valuationBall K N)ᶜ, f η ∂(localAddHaar K)).re = 0
  rw [← measurePreserving_funUnique_localVecAddHaar.map_eq,
    setIntegral_map_equiv e f (valuationBall K N)ᶜ, hpre,
    compl_localClosedBall_eq_iUnion_localSphere 1 (-N),
    integral_iUnion (f := fun z ↦ f (e z))
      (fun k : ℕ ↦ measurableSet_localSphere 1 (-N + 1 + (k : ℤ)))
      (fun _ _ hij ↦ pairwiseDisjoint_localSphere 1 (by omega))
      ((compl_localClosedBall_eq_iUnion_localSphere (K := K) 1 (-N)) ▸ hint_z)]
  have hterm (k : ℕ) :
      ∫ z in localSphere K 1 (-N + 1 + (k : ℤ)), f (e z) ∂(localVecAddHaar K 1) = 0 := by
    set m : ℤ := -N + 1 + (k : ℤ)
    let c : ℂ := (((((Nat.card 𝓀[K] : ℝ) ^ m) ^ α - ballEigenvalue K α N + μ : ℝ) : ℂ))⁻¹
    have hcongr : EqOn (fun z ↦ f (e z))
        (fun z : Fin 1 → K ↦ c * χ (localDotProduct z (fun _ ↦ x))) (localSphere K 1 m) :=
      fun z hz ↦ by
        rw [mem_localSphere_iff, localSupNorm_fin_one] at hz; dsimp only [f, c, e, kDenom]
        rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, hz, localDotProduct_fin_one,
          div_eq_inv_mul]
    have hint_m : IntegrableOn (fun z : Fin 1 → K ↦ χ (localDotProduct z (fun _ ↦ x)))
        (localClosedBall K 1 m) (localVecAddHaar K 1) :=
      (hχ.1.1.comp (continuous_localDotProduct_left
        (fun _ : Fin 1 ↦ x))).continuousOn.integrableOn_compact (isCompact_localClosedBall 1 m)
    rw [setIntegral_congr_fun (measurableSet_localSphere 1 m) hcongr, integral_const_mul,
      localSphere_eq_diff, setIntegral_sdiff (measurableSet_localClosedBall 1 (m - 1))
        hint_m (localClosedBall_monotone 1 (by omega)),
      setIntegral_localClosedBall_addChar_of_gt hχ
        ((zpow_lt_zpow_right₀ hq1 (by omega : -m < N)).trans hx_norm),
      setIntegral_localClosedBall_addChar_of_gt hχ
        ((zpow_le_zpow_right₀ hq1.le (by omega : -(m - 1) ≤ N)).trans_lt hx_norm),
      sub_zero, mul_zero]
  simp only [hterm, tsum_zero, Complex.zero_re]

/-- Uniform $L^\infty$ bound on `kochubeiKernel` for $\alpha > 1$ and $\mu > 0$. -/
theorem abs_kochubeiKernel_le {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) (x : K) :
    |kochubeiKernel K χ α N μ x| ≤ ∫ η in (valuationBall K N)ᶜ,
      ((normalizedAbsoluteValue K η : ℝ) ^ α - ballEigenvalue K α N + μ)⁻¹ ∂(localAddHaar K) := by
  rw [kochubeiKernel_def]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (integrableOn_kochubeiIntegrand hχ hα N hμ x).norm
      (integrableOn_inv_kochubeiSymbol (K := K) hα N hμ) (measurableSet_valuationBall N).compl
      fun η hη ↦ (norm_addChar_div_kDenom hχ (by linarith) N hμ hη _).le))

/-- Continuity of `kochubeiKernel K χ α N μ` on $K$ for $\alpha > 1$ and $\mu > 0$. -/
theorem continuous_kochubeiKernel {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (kochubeiKernel K χ α N μ) := by
  refine Complex.continuous_re.comp (continuous_of_dominated
    (fun _ ↦ ((hχ.1.comp (continuous_id.mul continuous_const)).measurable.div
      (Complex.measurable_ofReal.comp (measurable_kDenom α N μ))).aestronglyMeasurable)
    (fun _ ↦ (ae_restrict_mem (measurableSet_valuationBall N).compl).mono fun η hη ↦
      (norm_addChar_div_kDenom hχ (by linarith) N hμ hη _).le)
    (integrableOn_inv_kochubeiSymbol (K := K) hα N hμ) (Filter.Eventually.of_forall fun _ ↦
      (hχ.1.comp (continuous_const.mul continuous_id)).div_const _))

/-- **Vanishing ball integral of `kochubeiKernel`:**
$\int_{B_K(-N)} r_\mu(x)\, dx = 0$ ($\alpha > 1$, $\mu > 0$). -/
theorem setIntegral_kochubeiKernel_eq_zero {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in valuationBall K (-N), kochubeiKernel K χ α N μ x ∂(localAddHaar K) = 0 := by
  set S₁ := valuationBall K (-N); set S₂ := (valuationBall K N)ᶜ
  let G : K × K → ℂ := fun p ↦ χ (p.2 * p.1) / (kDenom K α N μ p.2 : ℂ)
  have : IsFiniteMeasure ((localAddHaar K).restrict S₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_valuationBall (-N)).measure_lt_top⟩
  have hG_int :
      Integrable G (((localAddHaar K).restrict S₁).prod ((localAddHaar K).restrict S₂)) := by
    refine ((integrable_const (1 : ℝ)).mul_prod
      (integrableOn_inv_kochubeiSymbol (K := K) hα N hμ)).mono'
      (((hχ.1.1.comp (continuous_snd.mul continuous_fst)).measurable.div
        (Complex.measurable_ofReal.comp ((measurable_kDenom α N μ).comp
          measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_valuationBall N).compl)] with p hp2
    rw [one_mul]; exact (norm_addChar_div_kDenom hχ.1 (by linarith) N hμ hp2 _).le
  have hre : ∫ x in S₁, kochubeiKernel K χ α N μ x ∂(localAddHaar K) =
      Complex.re (∫ x in S₁, ∫ η in S₂, G (x, η) ∂(localAddHaar K) ∂(localAddHaar K)) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hG_int.integral_prod_left]; rfl
  have hinner : EqOn (fun η : K ↦ ∫ x in S₁, G (x, η) ∂(localAddHaar K)) (fun _ ↦ 0) S₂ :=
    fun η hη ↦ by
      dsimp only [G]; simp_rw [div_eq_inv_mul]
      rw [integral_const_mul, setIntegral_valuationBall_addChar hχ N η,
        ite_eq_right_iff.mpr fun hle ↦ (hη (mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
          (by rw [← NNRat.cast_le (K := ℝ)]; push_cast; exact hle))).elim, mul_zero]
  rw [hre, integral_integral_swap hG_int, setIntegral_congr_fun
    (measurableSet_valuationBall N).compl hinner, integral_zero, Complex.zero_re]

end

end KochubeiKernel

/-! ### Kochubei Resolvent Operator and Exact Inversion -/

section KochubeiResolventOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Kochubei's resolvent operator $R_\mu = (\Delta^\alpha_N + \mu I)^{-1}$ on $L^1(B_N(K^1))$:
$(R_\mu u)(x) = \int_{B_N} r_\mu(x_0 - \xi_0) u(\xi)\, d\xi
  + \mu^{-1} q^{-N} \int_{B_N} u(\xi)\, d\xi$. -/
noncomputable def kochubeiResolvent (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (μ : ℝ)
    (u : (Fin 1 → K) → ℝ) (x : Fin 1 → K) : ℝ :=
  (∫ ξ in localClosedBall K 1 N,
    kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ ∂(localVecAddHaar K 1)) +
    μ⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in localClosedBall K 1 N, u ξ ∂(localVecAddHaar K 1)

/-- Unfolding equation for `kochubeiResolvent`. -/
theorem kochubeiResolvent_def (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (μ : ℝ)
    (u : (Fin 1 → K) → ℝ) (x : Fin 1 → K) :
    kochubeiResolvent K χ α N μ u x = (∫ ξ in localClosedBall K 1 N,
        kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ ∂(localVecAddHaar K 1)) +
      μ⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ ξ in localClosedBall K 1 N, u ξ ∂(localVecAddHaar K 1) := by rfl

variable {K}

/-- When $\int_{B_N} u = 0$, `kochubeiResolvent` reduces to the pure kernel convolution. -/
theorem kochubeiResolvent_eq_integral_of_integral_eq_zero (χ : AddChar K ℂ) (α : ℝ) (N : ℤ)
    (μ : ℝ) {u : (Fin 1 → K) → ℝ}
    (hu0 : ∫ ξ in localClosedBall K 1 N, u ξ ∂(localVecAddHaar K 1) = 0) (x : Fin 1 → K) :
    kochubeiResolvent K χ α N μ u x =
      ∫ ξ in localClosedBall K 1 N,
        kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ ∂(localVecAddHaar K 1) := by
  rw [kochubeiResolvent_def, hu0, mul_zero, add_zero]

/-- Global continuity of $R_\mu u$ on $K^1$ for $u \in L^1(B_N(K^1))$
($\alpha > 1$, $\mu > 0$). -/
theorem continuous_kochubeiResolvent {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    Continuous (kochubeiResolvent K χ α N μ u) := by
  rw [funext (kochubeiResolvent_def K χ α N μ u)]; refine Continuous.add ?_ continuous_const
  let M : ℝ := ∫ η in (valuationBall K N)ᶜ, (kDenom K α N μ η)⁻¹ ∂(localAddHaar K)
  have hker := continuous_kochubeiKernel (K := K) hχ hα N hμ
  refine continuous_of_dominated (fun _ ↦
      ((hker.comp (continuous_const.sub (continuous_apply 0))).aestronglyMeasurable).mul
        hu.aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, Real.norm_eq_abs (kochubeiKernel _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (abs_kochubeiKernel_le hχ hα N hμ _) (norm_nonneg _))
    (hu.norm.const_mul M) (Filter.Eventually.of_forall fun _ ↦
      (hker.comp ((continuous_apply 0).sub continuous_const)).mul continuous_const)

/-- Continuity of $R_\mu u$ on $B_N(K^1)$ for $u \in L^1(B_N(K^1))$. -/
theorem kochubeiResolvent_continuousOn_ball {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    ContinuousOn (kochubeiResolvent K χ α N μ u) (localClosedBall K 1 N) :=
  (continuous_kochubeiResolvent hχ hα N hμ hu).continuousOn

/-- Integrability of $R_\mu u$ on $B_N(K^1)$ for $u \in L^1(B_N(K^1))$. -/
theorem integrableOn_kochubeiResolvent_ball {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    IntegrableOn (kochubeiResolvent K χ α N μ u) (localClosedBall K 1 N) (localVecAddHaar K 1) :=
  (kochubeiResolvent_continuousOn_ball hχ hα N hμ hu).integrableOn_compact
    (isCompact_localClosedBall 1 N)

/-- Boundedness of $R_\mu u$ on $B_N(K^1)$ for $u \in L^1(B_N(K^1))$. -/
theorem kochubeiResolvent_bounded_on_ball {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    ∃ C : ℝ, ∀ x ∈ localClosedBall K 1 N, |kochubeiResolvent K χ α N μ u x| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_localClosedBall (K := K) 1 N).image
    (continuous_kochubeiResolvent hχ hα N hμ hu).norm).bddAbove
  exact ⟨C, fun x hx ↦ hC ⟨x, hx, rfl⟩⟩

private lemma integrableOn_ball_lc {N : ℤ} {u : (Fin 1 → K) → ℝ} (hu : IsLocallyConstant u) :
    IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1) :=
  hu.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall 1 N)

private lemma setIntegral_add_right_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℤ} {w : Fin 1 → K} (hw : w ∈ localClosedBall K 1 N) (f : (Fin 1 → K) → E) :
    ∫ x in localClosedBall K 1 N, f (x + w) ∂(localVecAddHaar K 1) =
      ∫ x in localClosedBall K 1 N, f x ∂(localVecAddHaar K 1) := by
  have hB := measurableSet_localClosedBall (K := K) 1 N
  have hpre (x : Fin 1 → K) : x + w ∈ localClosedBall K 1 N ↔ x ∈ localClosedBall K 1 N :=
    ⟨fun h ↦ by simpa using sub_mem_localClosedBall h hw, fun h ↦ add_mem_localClosedBall h hw⟩
  rw [← integral_indicator hB, ← integral_indicator hB,
    ← integral_add_right_eq_self ((localClosedBall K 1 N).indicator f) w]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ localClosedBall K 1 N
    · dsimp only; rw [Set.indicator_of_mem ((hpre x).mpr hx), Set.indicator_of_mem hx]
    · dsimp only; rw [Set.indicator_of_notMem (mt (hpre x).mp hx), Set.indicator_of_notMem hx])

omit [MeasurableSpace K] [BorelSpace K] in
private lemma mem_vadd_localClosedBall_iff (x y : Fin 1 → K) (m : ℤ) :
    y ∈ x +ᵥ localClosedBall K 1 m ↔ y - x ∈ localClosedBall K 1 m := by
  simp only [mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ by simpa using hz, fun h ↦ ⟨y - x, h, by abel⟩⟩

private lemma measureReal_vadd_localClosedBall (x : Fin 1 → K) (m : ℤ) :
    (localVecAddHaar K 1).real (x +ᵥ localClosedBall K 1 m) = (Nat.card 𝓀[K] : ℝ) ^ m := by
  have hpre : (fun z : Fin 1 → K ↦ z + (-x)) ⁻¹' localClosedBall K 1 m =
      x +ᵥ localClosedBall K 1 m := by ext z; simp [mem_vadd_localClosedBall_iff, sub_eq_add_neg]
  rw [Measure.real, ← hpre, (measurePreserving_add_right (localVecAddHaar K 1)
    (-x)).measure_preimage (measurableSet_localClosedBall 1 m).nullMeasurableSet,
    ← Measure.real, measureReal_localVecAddHaar_localClosedBall]; simp

omit [MeasurableSpace K] [BorelSpace K] in
private lemma vadd_localClosedBall_subset {x : Fin 1 → K} {N m : ℤ}
    (hx : x ∈ localClosedBall K 1 N) (hm : m ≤ N) :
    x +ᵥ localClosedBall K 1 m ⊆ localClosedBall K 1 N :=
  fun _ ⟨_, hz, h⟩ ↦ h ▸ add_mem_localClosedBall hx (localClosedBall_monotone 1 hm hz)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma isLocallyConstant_vadd_indicator (x : Fin 1 → K) (m : ℤ) :
    IsLocallyConstant ((x +ᵥ localClosedBall K 1 m).indicator fun _ : Fin 1 → K ↦ (1 : ℝ)) := by
  have hcomp : ((x +ᵥ localClosedBall K 1 m).indicator fun _ : Fin 1 → K ↦ (1 : ℝ)) =
      ((localClosedBall K 1 m).indicator fun _ : Fin 1 → K ↦ (1 : ℝ)) ∘ fun y ↦ y - x := by
    ext y; dsimp only [Function.comp_apply]
    by_cases h : y ∈ x +ᵥ localClosedBall K 1 m
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem ((mem_vadd_localClosedBall_iff x y m).mp h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt (mem_vadd_localClosedBall_iff x y m).mpr h)]
  rw [hcomp]; exact (isLocallyConstant_indicator_of_isLocallyConstant m
    (IsLocallyConstant.const 1)).comp_continuous (continuous_id.sub continuous_const)

private lemma setIntegral_mul_vadd_indicator {N m : ℤ} {x : Fin 1 → K}
    (hx : x ∈ localClosedBall K 1 N) (hm : m ≤ N) {F : (Fin 1 → K) → ℝ}
    (hF : ∀ y ∈ x +ᵥ localClosedBall K 1 m, F y = F x) :
    ∫ y in localClosedBall K 1 N,
        F y * (x +ᵥ localClosedBall K 1 m).indicator (fun _ ↦ (1 : ℝ)) y ∂(localVecAddHaar K 1) =
      (Nat.card 𝓀[K] : ℝ) ^ m * F x := by
  have hB := measurableSet_localClosedBall (K := K) 1 N
  have hcongr : EqOn (fun y ↦ F y * (x +ᵥ localClosedBall K 1 m).indicator (fun _ ↦ (1 : ℝ)) y)
      ((x +ᵥ localClosedBall K 1 m).indicator fun _ ↦ F x) (localClosedBall K 1 N) := fun y _ ↦ by
    dsimp only; by_cases hy : y ∈ x +ᵥ localClosedBall K 1 m
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hF y hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [setIntegral_congr_fun hB hcongr, ← integral_indicator hB, Set.indicator_indicator,
    Set.inter_eq_right.mpr (vadd_localClosedBall_subset hx hm),
    integral_indicator ((isOpen_localClosedBall 1 m).vadd x).measurableSet, setIntegral_const,
    measureReal_vadd_localClosedBall x m, smul_eq_mul]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma addChar_mul_ball_eq_one {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) {N : ℤ}
    {η : K} (hη : η ∈ valuationBall K N) {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    χ (η * x 0) = 1 := hχ.2.1 _ (by
  rw [← valuationBall_zero (K := K)]
  simpa [add_neg_cancel] using mul_mem_valuationBall hη (mem_localClosedBall_fin_one_iff.mp hx))

private lemma integrableOn_addChar_mul_ofReal {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {N : ℤ} {f : (Fin 1 → K) → ℝ}
    (hf : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1)) (η : K) :
    IntegrableOn (fun ξ ↦ χ (-η * ξ 0) * (f ξ : ℂ))
      (localClosedBall K 1 N) (localVecAddHaar K 1) :=
  (Complex.ofRealCLM.integrable_comp hf).norm.mono'
    ((hχ.1.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ by
      change ‖χ (-η * ξ 0) * (f ξ : ℂ)‖ ≤ ‖(f ξ : ℂ)‖; rw [norm_mul, hχ.2.1, one_mul])

/-- **Preservation of $\mathcal{D}(B_N)$ by $R_\mu$:** if $\mathbf{1}_{B_N} u$ is locally
constant, then $\mathbf{1}_{B_N} (R_\mu u)$ is locally constant. -/
theorem kochubeiResolvent_isLocallyConstant_on_ball (χ : AddChar K ℂ) (α : ℝ) (N : ℤ) (μ : ℝ)
    {u : (Fin 1 → K) → ℝ} (hu : IsLocallyConstant ((localClosedBall K 1 N).indicator u)) :
    IsLocallyConstant ((localClosedBall K 1 N).indicator (kochubeiResolvent K χ α N μ u)) := by
  set B := localClosedBall K 1 N
  obtain ⟨M, hMN, huM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hu
  have hcoset (x z : Fin 1 → K) (hx : x ∈ B) (hz : z ∈ localClosedBall K 1 M) :
      kochubeiResolvent K χ α N μ u (x + z) = kochubeiResolvent K χ α N μ u x := by
    have hzB := localClosedBall_monotone 1 hMN hz
    rw [kochubeiResolvent_def, kochubeiResolvent_def]; congr 1
    rw [← setIntegral_add_right_ball hzB
      (fun w ↦ kochubeiKernel K χ α N μ ((x + z) 0 - w 0) * u w)]
    refine setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun w hw ↦ ?_
    have h1 := huM w hw z hz
    rw [Set.indicator_of_mem (add_mem_localClosedBall hw hzB), Set.indicator_of_mem hw] at h1
    rw [Pi.add_apply, Pi.add_apply, show x 0 + z 0 - (w 0 + z 0) = x 0 - w 0 by ring, h1]
  rw [IsLocallyConstant.iff_eventually_eq]; intro x; by_cases hx : x ∈ B
  · have hopen := (isOpen_localClosedBall (K := K) 1 M).preimage
      (continuous_id.sub (continuous_const : Continuous fun _ : Fin 1 → K ↦ x))
    filter_upwards [hopen.mem_nhds
      (by simpa using zero_mem_localClosedBall (K := K) 1 M)] with y hy
    have hyB : y ∈ B := (show y = x + (y - x) by abel) ▸
      add_mem_localClosedBall hx (localClosedBall_monotone 1 hMN hy)
    rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hx, show y = x + (y - x) by abel]
    exact hcoset x (y - x) hx hy
  · filter_upwards [(isClosed_localClosedBall 1 N).isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

private lemma integrable_kochubeiKernel_prod {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u v : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hv : IntegrableOn v (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    Integrable (fun p : (Fin 1 → K) × (Fin 1 → K) ↦
        kochubeiKernel K χ α N μ (p.1 0 - p.2 0) * u p.2 * v p.1)
      (((localVecAddHaar K 1).restrict (localClosedBall K 1 N)).prod
        ((localVecAddHaar K 1).restrict (localClosedBall K 1 N))) := by
  let M : ℝ := ∫ η in (valuationBall K N)ᶜ, (kDenom K α N μ η)⁻¹ ∂(localAddHaar K)
  refine ((hv.norm.const_mul M).mul_prod hu.norm).mono'
    ((((continuous_kochubeiKernel (K := K) hχ hα N hμ).comp
        ((continuous_apply 0).comp continuous_fst |>.sub
          ((continuous_apply 0).comp continuous_snd))).aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_kochubeiKernel_le hχ hα N hμ _) (abs_nonneg _))
    (abs_nonneg _)

/-- Total integral of $R_\mu u$ over $B_N(K^1)$ equals $\mu^{-1} \int_{B_N} u$. -/
theorem setIntegral_kochubeiResolvent_ball {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    ∫ x in localClosedBall K 1 N, kochubeiResolvent K χ α N μ u x ∂(localVecAddHaar K 1) =
      μ⁻¹ * ∫ x in localClosedBall K 1 N, u x ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  have := isFiniteMeasure_ball (K := K) N
  have hF_prod := integrable_kochubeiKernel_prod hχ.isSmoothUnitaryAddChar hα N hμ hu
    (integrableOn_const (C := (1 : ℝ)) (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne))
  simp only [mul_one] at hF_prod
  have hker_int :
      ∫ x in B, (∫ ξ in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ ∂μ1) ∂μ1 = 0 := by
    rw [integral_integral_swap hF_prod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_; rw [integral_mul_const]
    have hshift : ∫ x in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) ∂μ1 =
        ∫ z in B, kochubeiKernel K χ α N μ (z 0) ∂μ1 := by
      rw [← setIntegral_add_right_ball (neg_mem_localClosedBall hξ)
        (fun z ↦ kochubeiKernel K χ α N μ (z 0))]
      exact setIntegral_congr_fun hB_meas fun x _ ↦ congrArg _ (sub_eq_add_neg _ _)
    let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
    have hpre : e ⁻¹' valuationBall K (-N) = B := (localClosedBall_fin_one_eq N).symm
    have h1d : ∫ z in B, kochubeiKernel K χ α N μ (z 0) ∂μ1 = 0 := by
      rw [← setIntegral_kochubeiKernel_eq_zero hχ hα N hμ,
        ← measurePreserving_funUnique_localVecAddHaar.map_eq,
        setIntegral_map_equiv e (kochubeiKernel K χ α N μ) (valuationBall K (-N)), hpre]; rfl
    rw [hshift, h1d, zero_mul]
  simp_rw [kochubeiResolvent_def]
  rw [integral_add hF_prod.integral_prod_left
      (integrableOn_const (hs := (isCompact_localClosedBall 1 N).measure_lt_top.ne)),
    hker_int, zero_add, setIntegral_const, measureReal_localVecAddHaar_localClosedBall,
    smul_eq_mul, Int.ofNat_one, one_mul, mul_assoc,
    mul_left_comm ((Nat.card 𝓀[K] : ℝ) ^ N) μ⁻¹, ← mul_assoc ((Nat.card 𝓀[K] : ℝ) ^ N),
    ← zpow_add₀ (card_res_pos (K := K)).ne', add_neg_cancel, zpow_zero, one_mul]

/-- **Symmetry of $R_\mu$ on $L^1(B_N)$:** for $\alpha > 1$, $\mu > 0$, and
$u, v \in L^1(B_N(K^1))$,
$\int_{B_N} (R_\mu u)(x) v(x)\, dx = \int_{B_N} u(x) (R_\mu v)(x)\, dx$. -/
theorem kochubeiResolvent_symm {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ) {u v : (Fin 1 → K) → ℝ}
    (hu : IntegrableOn u (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hv : IntegrableOn v (localClosedBall K 1 N) (localVecAddHaar K 1)) :
    ∫ x in localClosedBall K 1 N, kochubeiResolvent K χ α N μ u x * v x
        ∂(localVecAddHaar K 1) =
      ∫ x in localClosedBall K 1 N, u x * kochubeiResolvent K χ α N μ v x
        ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  let K_op (w : (Fin 1 → K) → ℝ) (x : Fin 1 → K) : ℝ :=
    ∫ ξ in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * w ξ ∂μ1
  have hF_prod := integrable_kochubeiKernel_prod hχ hα N hμ hu hv
  have hint_Ku_v : IntegrableOn (fun x ↦ K_op u x * v x) B μ1 := by
    rw [IntegrableOn]; simpa only [K_op, integral_mul_const] using hF_prod.integral_prod_left
  have hsymm_in (ξ : Fin 1 → K) : ∫ x in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ * v x ∂μ1 =
      u ξ * K_op v ξ := by
    simp only [K_op, ← integral_const_mul]; refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
    rw [show x 0 - ξ 0 = -(ξ 0 - x 0) by ring, kochubeiKernel_neg hχ]; ring
  have hint_u_Kv : IntegrableOn (fun ξ ↦ u ξ * K_op v ξ) B μ1 :=
    hF_prod.integral_prod_right.congr (Filter.Eventually.of_forall hsymm_in)
  have hker_swap : ∫ x in B, K_op u x * v x ∂μ1 = ∫ ξ in B, u ξ * K_op v ξ ∂μ1 := by
    trans ∫ x in B, ∫ ξ in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * u ξ * v x ∂μ1 ∂μ1
    · exact setIntegral_congr_fun hB_meas fun x _ ↦ by simp only [K_op, integral_mul_const]
    · rw [integral_integral_swap hF_prod]
      exact setIntegral_congr_fun hB_meas fun ξ _ ↦ hsymm_in ξ
  simp_rw [kochubeiResolvent_def, add_mul, mul_add]
  rw [integral_add hint_Ku_v (hv.const_mul _), integral_add hint_u_Kv (hu.mul_const _),
    integral_const_mul, integral_mul_const, hker_swap]; congr 1; ring

private lemma green_ball_symm_of_eqOn_compl_zero {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u v : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant u)
    (hu_supp : EqOn u 0 (localClosedBall K 1 N)ᶜ) (hv_loc : IsLocallyConstant v)
    (hv_supp : EqOn v 0 (localClosedBall K 1 N)ᶜ) :
    ∫ y in localClosedBall K 1 N, v y * vladimirovOp K 1 α u y ∂(localVecAddHaar K 1) =
      ∫ y in localClosedBall K 1 N, u y * vladimirovOp K 1 α v y ∂(localVecAddHaar K 1) := by
  have hub := exists_bound_of_isLocallyConstant_supp N hu_loc hu_supp
  have hvb := exists_bound_of_isLocallyConstant_supp N hv_loc hv_supp
  have h1 := section4_green_identity hα N hu_loc hub hv_loc hvb
  have h2 := section4_green_identity hα N hv_loc hvb hu_loc hub
  have hc1 : ∫ y in (localClosedBall K 1 N)ᶜ, v y * neumannNormalOp K 1 α
      (localClosedBall K 1 N) u y ∂(localVecAddHaar K 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hv_supp hy, Pi.zero_apply, zero_mul]
  have hc2 : ∫ y in (localClosedBall K 1 N)ᶜ, u y * neumannNormalOp K 1 α
      (localClosedBall K 1 N) v y ∂(localVecAddHaar K 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hu_supp hy, Pi.zero_apply, zero_mul]
  rw [gagliardoEnergy_symm] at h1; linarith [h1, h2, hc1, hc2]

private lemma regionalVladimirovOp_add_eq_vladimirovOp_on_ball {α : ℝ} (hα : 0 < α) {N : ℤ}
    (μ : ℝ) {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ) {y : Fin 1 → K}
    (hy : y ∈ localClosedBall K 1 N) :
    regionalVladimirovOp K α N φ y + μ * φ y =
      vladimirovOp K 1 α φ y + (-ballEigenvalue K α N + μ) * φ y := by
  have hreg := restrictedDirichletOp_eq_regionalVladimirovOp_add hα
    (isLocallyConstant_indicator_of_isLocallyConstant N hφ_loc) hy
  have hind : (localClosedBall K 1 N).indicator φ = φ :=
    Set.indicator_eq_self.mpr fun w h0 ↦ by_contra fun hw ↦ h0 (hφ_supp hw)
  rw [restrictedDirichletOp_def, hind] at hreg; linarith

private lemma integrableOn_regionalVladimirovOp_add_ball {α : ℝ} (hα : 0 < α) (N : ℤ) (μ : ℝ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ) :
    IntegrableOn (fun y ↦ regionalVladimirovOp K α N φ y + μ * φ y)
      (localClosedBall K 1 N) (localVecAddHaar K 1) :=
  ((integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hφ_loc
      (exists_bound_of_isLocallyConstant_supp N hφ_loc hφ_supp)).add
    ((integrableOn_ball_lc hφ_loc).const_mul _)).congr_fun
    (fun _ hy ↦ (regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα μ hφ_loc hφ_supp hy).symm)
    (measurableSet_localClosedBall 1 N)

private lemma integral_mul_regionalVladimirovOp_add_symm {α : ℝ} (hα : 0 < α) (N : ℤ) (μ : ℝ)
    {u v : (Fin 1 → K) → ℝ} (hu_loc : IsLocallyConstant u)
    (hu_supp : EqOn u 0 (localClosedBall K 1 N)ᶜ) (hv_loc : IsLocallyConstant v)
    (hv_supp : EqOn v 0 (localClosedBall K 1 N)ᶜ) :
    ∫ y in localClosedBall K 1 N, (regionalVladimirovOp K α N u y + μ * u y) * v y
        ∂(localVecAddHaar K 1) =
      ∫ y in localClosedBall K 1 N, u y * (regionalVladimirovOp K α N v y + μ * v y)
        ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  have h1 : EqOn (fun y ↦ (regionalVladimirovOp K α N u y + μ * u y) * v y)
      (fun y ↦ v y * vladimirovOp K 1 α u y + (-ballEigenvalue K α N + μ) * (u y * v y)) B :=
    fun y hy ↦ by
      dsimp only
      rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα μ hu_loc hu_supp hy]; ring
  have h2 : EqOn (fun y ↦ u y * (regionalVladimirovOp K α N v y + μ * v y))
      (fun y ↦ u y * vladimirovOp K 1 α v y + (-ballEigenvalue K α N + μ) * (u y * v y)) B :=
    fun y hy ↦ by
      dsimp only
      rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα μ hv_loc hv_supp hy]; ring
  have hint_prod : IntegrableOn (fun y ↦ u y * v y) B (localVecAddHaar K 1) :=
    integrableOn_ball_lc (hu_loc.mul hv_loc)
  have hu_bdd := exists_bound_of_isLocallyConstant_supp N hu_loc hu_supp
  have hv_bdd := exists_bound_of_isLocallyConstant_supp N hv_loc hv_supp
  rw [setIntegral_congr_fun hB_meas h1, setIntegral_congr_fun hB_meas h2,
    integral_add (integrableOn_mul_vladimirovOp_ball hα hu_loc hu_bdd
      (memFractionalSobolev_zero_of_isLocallyConstant_bounded hα N hv_loc hv_bdd))
      (hint_prod.const_mul _),
    integral_add (integrableOn_mul_vladimirovOp_ball hα hv_loc hv_bdd
      (memFractionalSobolev_zero_of_isLocallyConstant_bounded hα N hu_loc hu_bdd))
      (hint_prod.const_mul _),
    green_ball_symm_of_eqOn_compl_zero hα N hu_loc hu_supp hv_loc hv_supp]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma isLocallyConstant_addChar_dotProduct {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (η₁ : Fin 1 → K) : IsLocallyConstant (fun w : Fin 1 → K ↦ χ (localDotProduct w η₁)) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro w₀; rcases eq_or_ne η₁ 0 with rfl | hη₁
  · filter_upwards with w; simp
  · obtain ⟨k, hk⟩ := exists_int_localSupNorm_eq_zpow hη₁
    filter_upwards [((isOpen_localClosedBall 1 (-k)).vadd w₀).mem_nhds
      ⟨0, zero_mem_localClosedBall 1 (-k), by simp [vadd_eq_add]⟩] with w ⟨z, hz, hw⟩
    change w₀ + z = w at hw; subst hw; rw [localDotProduct_add_left, AddChar.map_add_eq_mul]
    have hq0 := card_res_pos (K := K)
    have hz_triv : χ (localDotProduct z η₁) = 1 := hχ.2.1 _ (by
      rw [SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hle : (normalizedAbsoluteValue K (localDotProduct z η₁) : ℝ) ≤ 1 := by
        refine (normalizedAbsoluteValue_localDotProduct_le z η₁).trans ?_
        rw [hk, show (1 : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-k) * (Nat.card 𝓀[K] : ℝ) ^ k by
          rw [← zpow_add₀ hq0.ne', neg_add_cancel, zpow_zero]]
        exact mul_le_mul_of_nonneg_right (mem_localClosedBall_iff.mp hz) (zpow_pos hq0 k).le
      exact_mod_cast hle)
    rw [hz_triv, mul_one]

private lemma integral_ofReal_add_I_mul {B : Set (Fin 1 → K)} {f g : (Fin 1 → K) → ℝ}
    (hf : IntegrableOn f B (localVecAddHaar K 1))
    (hg : IntegrableOn g B (localVecAddHaar K 1)) :
    ∫ ξ in B, (((f ξ : ℝ) : ℂ) + Complex.I * ((g ξ : ℝ) : ℂ)) ∂(localVecAddHaar K 1) =
      ((∫ ξ in B, f ξ ∂(localVecAddHaar K 1) : ℝ) : ℂ) +
        Complex.I * ((∫ ξ in B, g ξ ∂(localVecAddHaar K 1) : ℝ) : ℂ) := by
  change ∫ ξ in B, (Complex.ofRealCLM (f ξ) + Complex.I * Complex.ofRealCLM (g ξ))
      ∂(localVecAddHaar K 1) = _
  rw [integral_add (Complex.ofRealCLM.integrable_comp hf)
      ((Complex.ofRealCLM.integrable_comp hg).const_mul _), integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm hf, Complex.ofRealCLM.integral_comp_comm hg]; rfl

private lemma integral_addChar_mul_vladimirovOp_ball {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) (N : ℤ) {φ : (Fin 1 → K) → ℝ}
    (hφ_loc : IsLocallyConstant φ) (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ)
    {η : K} (hη : η ∈ (valuationBall K N)ᶜ) :
    ∫ ξ in localClosedBall K 1 N, χ (-η * ξ 0) * (vladimirovOp K 1 α φ ξ : ℂ)
        ∂(localVecAddHaar K 1) =
      (((normalizedAbsoluteValue K η : ℝ) ^ α : ℝ) : ℂ) *
        ∫ ξ in localClosedBall K 1 N, χ (-η * ξ 0) * (φ ξ : ℂ) ∂(localVecAddHaar K 1) := by
  set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N; let η₁ : Fin 1 → K := fun _ ↦ -η
  have hη_gt : (Nat.card 𝓀[K] : ℝ) ^ (-N) < localSupNorm K 1 η₁ := by
    rw [localSupNorm_fin_one, normalizedAbsoluteValue_neg_real]; by_contra! hle
    exact hη (mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
      (by rw [← NNRat.cast_le (K := ℝ)]; push_cast; exact hle))
  let uη : (Fin 1 → K) → ℂ := B.indicator fun w ↦ χ (localDotProduct w η₁)
  have huη_loc := isLocallyConstant_indicator_of_isLocallyConstant N
    (isLocallyConstant_addChar_dotProduct hχ η₁)
  let ure : (Fin 1 → K) → ℝ := fun w ↦ (uη w).re
  let uim : (Fin 1 → K) → ℝ := fun w ↦ (uη w).im
  have hre_loc : IsLocallyConstant ure := huη_loc.comp Complex.re
  have him_loc : IsLocallyConstant uim := huη_loc.comp Complex.im
  have hre_supp : EqOn ure 0 Bᶜ := fun w hw ↦ by
    dsimp only [ure, uη]; rw [Set.indicator_of_notMem hw, Complex.zero_re]; rfl
  have him_supp : EqOn uim 0 Bᶜ := fun w hw ↦ by
    dsimp only [uim, uη]; rw [Set.indicator_of_notMem hw, Complex.zero_im]; rfl
  have hnorm_uη (w : Fin 1 → K) : ‖uη w‖ ≤ 1 := by by_cases hw : w ∈ B <;> simp [uη, hw, hχ.1.2.1]
  have hre_le (w : Fin 1 → K) : |ure w| ≤ 1 := (Complex.abs_re_le_norm _).trans (hnorm_uη w)
  have him_le (w : Fin 1 → K) : |uim w| ≤ 1 := (Complex.abs_im_le_norm _).trans (hnorm_uη w)
  have hφ_b := exists_bound_of_isLocallyConstant_supp N hφ_loc hφ_supp
  have hD_uη (ξ : Fin 1 → K) : vladimirovOpComplex K 1 α uη ξ =
      (vladimirovOp K 1 α ure ξ : ℂ) + Complex.I * (vladimirovOp K 1 α uim ξ : ℂ) := by
    have hsplit : uη = (fun w ↦ (ure w : ℂ)) + (Complex.I • fun w ↦ (uim w : ℂ)) := by
      ext w; apply Complex.ext <;> simp [ure, uim]
    have hre_c : IsLocallyConstant (fun w ↦ (ure w : ℂ)) := hre_loc.comp Complex.ofReal
    have him_c : IsLocallyConstant (Complex.I • fun w ↦ (uim w : ℂ)) :=
      him_loc.comp (fun r : ℝ ↦ Complex.I * (r : ℂ))
    have h1 := integrable_vladimirovIntegrandComplex_of_isLocallyConstant_bounded hα hre_c
      ⟨1, fun w ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hre_le w⟩ ξ
    have h2 := integrable_vladimirovIntegrandComplex_of_isLocallyConstant_bounded hα him_c
      ⟨1, fun w ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]; exact him_le w⟩ ξ
    rw [hsplit, vladimirovOpComplex_add h1 h2, vladimirovOpComplex_smul,
      vladimirovOpComplex_ofReal, vladimirovOpComplex_ofReal]
  have hI {f g : (Fin 1 → K) → ℝ} (hf : IsLocallyConstant f) (hfb : ∃ C, ∀ w, |f w| ≤ C)
      (hg : IsLocallyConstant g) (hgb : ∃ C, ∀ w, |g w| ≤ C) :=
    integrableOn_mul_vladimirovOp_ball hα hf hfb
      (memFractionalSobolev_zero_of_isLocallyConstant_bounded hα N hg hgb)
  have hl : EqOn (fun ξ ↦ uη ξ * (vladimirovOp K 1 α φ ξ : ℂ)) (fun ξ ↦
      ((ure ξ * vladimirovOp K 1 α φ ξ : ℝ) : ℂ) +
        Complex.I * ((uim ξ * vladimirovOp K 1 α φ ξ : ℝ) : ℂ)) B :=
    fun _ _ ↦ Complex.ext (by simp [ure]) (by simp [uim])
  have hr : EqOn (fun ξ ↦ (φ ξ : ℂ) * vladimirovOpComplex K 1 α uη ξ) (fun ξ ↦
      ((φ ξ * vladimirovOp K 1 α ure ξ : ℝ) : ℂ) +
        Complex.I * ((φ ξ * vladimirovOp K 1 α uim ξ : ℝ) : ℂ)) B :=
    fun ξ _ ↦ by dsimp only; rw [hD_uη ξ]; push_cast; ring
  have hcomplex_green : ∫ ξ in B, uη ξ * (vladimirovOp K 1 α φ ξ : ℂ) ∂μ1 =
      ∫ ξ in B, (φ ξ : ℂ) * vladimirovOpComplex K 1 α uη ξ ∂μ1 := by
    rw [setIntegral_congr_fun hB_meas hl, setIntegral_congr_fun hB_meas hr,
      integral_ofReal_add_I_mul (hI hφ_loc hφ_b hre_loc ⟨1, hre_le⟩)
        (hI hφ_loc hφ_b him_loc ⟨1, him_le⟩),
      integral_ofReal_add_I_mul (hI hre_loc ⟨1, hre_le⟩ hφ_loc hφ_b)
        (hI him_loc ⟨1, him_le⟩ hφ_loc hφ_b),
      green_ball_symm_of_eqOn_compl_zero hα N hφ_loc hφ_supp hre_loc hre_supp,
      green_ball_symm_of_eqOn_compl_zero hα N hφ_loc hφ_supp him_loc him_supp]
  have hq1 : EqOn (fun ξ ↦ χ (-η * ξ 0) * (vladimirovOp K 1 α φ ξ : ℂ))
      (fun ξ ↦ uη ξ * (vladimirovOp K 1 α φ ξ : ℂ)) B := fun ξ hξ ↦ by
    dsimp only [uη]; rw [Set.indicator_of_mem hξ, localDotProduct_fin_one, mul_comm (ξ 0)]
  have hq2 : EqOn (fun ξ ↦ (φ ξ : ℂ) * vladimirovOpComplex K 1 α uη ξ) (fun ξ ↦
      (((normalizedAbsoluteValue K η : ℝ) ^ α : ℝ) : ℂ) * (χ (-η * ξ 0) * (φ ξ : ℂ))) B :=
    fun ξ hξ ↦ by
      dsimp only [uη]; rw [vladimirovOpComplex_indicator_mul_addChar hχ hα N hη_gt hξ,
        localDotProduct_fin_one, localSupNorm_fin_one, normalizedAbsoluteValue_neg_real,
        mul_comm (ξ 0) (-η)]; ring
  rw [setIntegral_congr_fun hB_meas hq1, hcomplex_green, setIntegral_congr_fun hB_meas hq2,
    integral_const_mul]

private lemma ball_fourier_inversion {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (N : ℤ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    Complex.re (∫ η in (valuationBall K N)ᶜ,
      χ (η * x 0) * ∫ ξ in localClosedBall K 1 N, χ (-η * ξ 0) * (φ ξ : ℂ)
        ∂(localVecAddHaar K 1) ∂(localAddHaar K)) +
      (Nat.card 𝓀[K] : ℝ) ^ (-N) *
        ∫ ξ in localClosedBall K 1 N, φ ξ ∂(localVecAddHaar K 1) = φ x := by
  set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1; set μK := localAddHaar K
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N
  let Fφ : K → ℂ := fun η ↦ ∫ ξ in B, χ (-η * ξ 0) * (φ ξ : ℂ) ∂μ1
  let g : K → ℂ := fun η ↦ χ (η * x 0) * Fφ η
  have hφ_int := integrableOn_ball_lc (K := K) (N := N) hφ_loc
  have hFφ_cont : Continuous Fφ := continuous_of_dominated
    (fun _ ↦ (hχ.1.1.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hφ_int).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [norm_mul, hχ.1.2.1, one_mul, Complex.norm_real]) hφ_int.norm
    (Filter.Eventually.of_forall fun _ ↦
      (hχ.1.1.comp (continuous_id.neg.mul continuous_const)).mul continuous_const)
  obtain ⟨M, hMN, hφM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hφ_loc
  have hFφ_supp : ∀ η : K, η ∉ valuationBall K M → Fφ η = 0 := by
    intro η hη; rw [← mem_compl_iff, compl_valuationBall_eq_setOf_le] at hη
    have hq0 := card_res_pos (K := K)
    have hη_pos : 0 < (normalizedAbsoluteValue K η : ℝ) := (zpow_pos hq0 _).trans_le hη
    have hη_ne : η ≠ 0 := by rintro rfl; simp at hη_pos
    rcases hχ.2.2 with ⟨x₀, hx₀_abs, hx₀_ne⟩; let w : Fin 1 → K := fun _ ↦ (-η)⁻¹ * x₀
    have hwM : w ∈ localClosedBall K 1 M := by
      rw [mem_localClosedBall_iff, localSupNorm_fin_one, map_mul, map_inv₀, NNRat.cast_mul,
        NNRat.cast_inv, normalizedAbsoluteValue_neg_real, hx₀_abs, inv_mul_le_iff₀ hη_pos,
        mul_comm (normalizedAbsoluteValue K η : ℝ)]
      exact le_trans (le_of_eq (by rw [← zpow_add₀ hq0.ne']; simp))
        (mul_le_mul_of_nonneg_left hη (zpow_pos hq0 M).le)
    have hshift : Fφ η = χ x₀ * Fφ η := by
      calc Fφ η = ∫ ξ in B, χ (-η * (ξ + w) 0) * (φ (ξ + w) : ℂ) ∂μ1 :=
            (setIntegral_add_right_ball (localClosedBall_monotone 1 hMN hwM) _).symm
        _ = ∫ ξ in B, χ x₀ * (χ (-η * ξ 0) * (φ ξ : ℂ)) ∂μ1 :=
            setIntegral_congr_fun hB_meas fun ξ hξ ↦ by
              rw [hφM ξ hξ w hwM, Pi.add_apply, show -η * (ξ 0 + w 0) = x₀ + -η * ξ 0 by
                dsimp only [w]; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hη_ne),
                  one_mul]; ring, AddChar.map_add_eq_mul, mul_assoc]
        _ = χ x₀ * Fφ η := integral_const_mul _ _
    exact (mul_eq_zero.mp (by linear_combination hshift : (1 - χ x₀) * Fφ η = 0)).resolve_left
      (sub_ne_zero.mpr hx₀_ne.symm)
  have hval_in : ∫ η in valuationBall K N, g η ∂μK =
      (((Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, φ ξ ∂μ1 : ℝ) : ℂ) := by
    have hconst : EqOn g (fun _ ↦ ((∫ ξ in B, φ ξ ∂μ1 : ℝ) : ℂ)) (valuationBall K N) :=
      fun η hη ↦ by
        have hξ1 : EqOn (fun ξ ↦ χ (-η * ξ 0) * (φ ξ : ℂ)) (fun ξ ↦ (φ ξ : ℂ)) B := fun ξ hξ ↦ by
          dsimp only; rw [addChar_mul_ball_eq_one hχ (neg_mem_valuationBall hη) hξ, one_mul]
        dsimp only [g, Fφ]; rw [addChar_mul_ball_eq_one hχ hη hx, one_mul,
          setIntegral_congr_fun hB_meas hξ1]; exact Complex.ofRealCLM.integral_comp_comm hφ_int
    rw [setIntegral_congr_fun (measurableSet_valuationBall N) hconst, setIntegral_const,
      measureReal_valuationBall N, Complex.real_smul]; push_cast; rfl
  have hsub : valuationBall K N ⊆ valuationBall K M := fun η hη ↦ by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hη ⊢
    exact hη.trans (zpow_le_zpow_right₀ (by exact_mod_cast Nat.card_pos) (by omega : -N ≤ -M))
  have hg_int (k : ℤ) : IntegrableOn g (valuationBall K k) μK :=
    ((hχ.1.1.comp (continuous_id.mul continuous_const)).mul hFφ_cont).continuousOn
      |>.integrableOn_compact (isCompact_valuationBall k)
  have hind_eq : (valuationBall K N)ᶜ.indicator g =
      (valuationBall K M).indicator g - (valuationBall K N).indicator g := by
    ext η; by_cases hM : η ∈ valuationBall K M <;> by_cases hN : η ∈ valuationBall K N
    · simp [hM, hN]
    · simp [hM, hN]
    · exact absurd (hsub hN) hM
    · simp [g, hM, hN, hFφ_supp η hM]
  have hsum_eq : (∫ η in (valuationBall K N)ᶜ, g η ∂μK) +
      (((Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ ξ in B, φ ξ ∂μ1 : ℝ) : ℂ) =
      ∫ η in valuationBall K M, g η ∂μK := by
    rw [← hval_in, ← integral_indicator (measurableSet_valuationBall N).compl,
      ← integral_indicator (measurableSet_valuationBall N),
      ← integral_indicator (measurableSet_valuationBall M), hind_eq]; simp_rw [Pi.sub_apply]
    rw [integral_sub ((hg_int M).integrable_indicator (measurableSet_valuationBall M))
      ((hg_int N).integrable_indicator (measurableSet_valuationBall N))]; ring
  have hM_fubini : ∫ η in valuationBall K M, g η ∂μK = ((φ x : ℝ) : ℂ) := by
    let H : K × (Fin 1 → K) → ℂ := fun p ↦ (φ p.2 : ℂ) * χ (p.1 * (x 0 - p.2 0))
    have hH_prod : Integrable H ((μK.restrict (valuationBall K M)).prod (μ1.restrict B)) := by
      rw [Measure.prod_restrict]; exact ((Complex.continuous_ofReal.comp
        (hφ_loc.continuous.comp continuous_snd)).mul (hχ.1.1.comp (continuous_fst.mul
          (continuous_const.sub ((continuous_apply 0).comp continuous_snd))))).continuousOn
        |>.integrableOn_compact ((isCompact_valuationBall M).prod (isCompact_localClosedBall 1 N))
    have hpull : ∫ η in valuationBall K M, g η ∂μK =
        ∫ η in valuationBall K M, ∫ ξ in B, H (η, ξ) ∂μ1 ∂μK := by
      refine setIntegral_congr_fun (measurableSet_valuationBall M) fun η _ ↦ ?_
      dsimp only [g, Fφ]; rw [← integral_const_mul]
      exact setIntegral_congr_fun hB_meas fun ξ _ ↦ by
        dsimp only [H]; rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← neg_mul]; ring
    have hinner (ξ : Fin 1 → K) : ∫ η in valuationBall K M, H (η, ξ) ∂μK =
        (x +ᵥ localClosedBall K 1 M).indicator
          (fun _ ↦ (φ x : ℂ) * ((Nat.card 𝓀[K] : ℝ) ^ (-M) : ℂ)) ξ := by
      simp_rw [H, integral_const_mul, mul_comm _ (x 0 - ξ 0)]
      have hmem : (normalizedAbsoluteValue K (x 0 - ξ 0) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ M ↔
          ξ ∈ x +ᵥ localClosedBall K 1 M := by
        rw [show x 0 - ξ 0 = (x - ξ) 0 from rfl, ← localSupNorm_fin_one, localSupNorm_sub_comm,
          ← mem_localClosedBall_iff, ← mem_vadd_localClosedBall_iff]
      rw [show valuationBall K M = valuationBall K (-(-M)) by rw [neg_neg],
        setIntegral_valuationBall_addChar hχ (-M) (x 0 - ξ 0), neg_neg]
      by_cases hξ : ξ ∈ x +ᵥ localClosedBall K 1 M
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (hmem.mpr hξ)).elim, Set.indicator_of_mem hξ]
        rcases hξ with ⟨z, hz, rfl⟩; dsimp only [vadd_eq_add]; rw [hφM x hx z hz]
      · rw [ite_eq_right_iff.mpr fun hle ↦ (hξ (hmem.mp hle)).elim,
          Set.indicator_of_notMem hξ, mul_zero]
    rw [hpull, integral_integral_swap hH_prod]; simp_rw [hinner]
    rw [← integral_indicator hB_meas, Set.indicator_indicator,
      Set.inter_eq_right.mpr (vadd_localClosedBall_subset hx hMN),
      integral_indicator ((isOpen_localClosedBall 1 M).vadd x).measurableSet, setIntegral_const,
      measureReal_vadd_localClosedBall x M, Complex.real_smul]; push_cast
    rw [mul_left_comm, ← zpow_add₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), add_neg_cancel,
      zpow_zero, mul_one]
  simpa only [Complex.add_re, Complex.ofReal_re, hM_fubini] using congrArg Complex.re hsum_eq

/-- **Left inverse on $\mathcal{D}(B_N)$:** for $\alpha > 1$, $\mu > 0$, rank-zero $\chi$, and
$\varphi \in \mathcal{D}(B_N(K^1))$,
$R_\mu(\Delta^\alpha_N \varphi + \mu \varphi)(x) = \varphi(x)$ ($x \in B_N(K^1)$). -/
theorem kochubeiResolvent_regionalVladimirovOp_add_eq {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    (hφ_supp : EqOn φ 0 (localClosedBall K 1 N)ᶜ)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    kochubeiResolvent K χ α N μ
        (fun y ↦ regionalVladimirovOp K α N φ y + μ * φ y) x = φ x := by
  set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1; set μK := localAddHaar K
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N; have hα0 : 0 < α := by linarith
  let ψ : (Fin 1 → K) → ℝ := fun y ↦ regionalVladimirovOp K α N φ y + μ * φ y
  have hφ_bdd := exists_bound_of_isLocallyConstant_supp N hφ_loc hφ_supp
  have hφ_int := integrableOn_ball_lc (K := K) (N := N) hφ_loc
  have hDφ_int := integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded hα0 N hφ_loc hφ_bdd
  have hψ_int := integrableOn_regionalVladimirovOp_add_ball hα0 N μ hφ_loc hφ_supp
  have hreg_int : IntegrableOn (regionalVladimirovOp K α N φ) B μ1 :=
    (hψ_int.sub (hφ_int.const_mul _)).congr_fun
      (fun y _ ↦ by dsimp only [ψ, Pi.sub_apply]; ring) hB_meas
  have hzero_mode : μ⁻¹ * (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ y in B, ψ y ∂μ1 =
      (Nat.card 𝓀[K] : ℝ) ^ (-N) * ∫ y in B, φ y ∂μ1 := by
    have hreg0 : ∫ y in B, regionalVladimirovOp K α N φ y ∂μ1 = 0 := by
      simp_rw [regionalVladimirovOp_def, integral_const_mul]
      simpa only [Nat.cast_one] using section4_iterated_ball_integral_eq_zero
        ((integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded hα0 N hφ_loc
          hφ_bdd).mono_set (prod_subset_offComplDomain_left (S := B)))
    rw [show ∫ y in B, ψ y ∂μ1 = μ * ∫ y in B, φ y ∂μ1 from by
      simp_rw [ψ]; rw [integral_add hreg_int (hφ_int.const_mul _), hreg0, zero_add,
        integral_const_mul]]; field_simp [hμ.ne']
  let G : (Fin 1 → K) × K → ℂ := fun p ↦
    (χ (p.2 * (x 0 - p.1 0)) / (kDenom K α N μ p.2 : ℂ)) * (ψ p.1 : ℂ)
  have := isFiniteMeasure_ball (K := K) N
  have hG_int : Integrable G ((μ1.restrict B).prod (μK.restrict (valuationBall K N)ᶜ)) := by
    refine (hψ_int.norm.mul_prod (integrableOn_inv_kochubeiSymbol (K := K) hα N hμ)).mono'
      ((((hχ.1.1.comp (continuous_snd.mul (continuous_const.sub ((continuous_apply 0).comp
        continuous_fst)))).measurable.div (Complex.measurable_ofReal.comp
        ((measurable_kDenom α N μ).comp measurable_snd))).aestronglyMeasurable).mul
        ((Complex.ofRealCLM.integrable_comp hψ_int).aestronglyMeasurable
          |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_valuationBall N).compl)] with p hp2
    dsimp only [G]; rw [norm_mul, norm_addChar_div_kDenom hχ.1 hα0 N hμ hp2 _,
      Complex.norm_real, Real.norm_eq_abs, mul_comm]; exact le_rfl
  have hre_kern : ∫ ξ in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * ψ ξ ∂μ1 =
      Complex.re (∫ η in (valuationBall K N)ᶜ,
        (χ (η * x 0) / (kDenom K α N μ η : ℂ)) * ∫ ξ in B, χ (-η * ξ 0) * (ψ ξ : ℂ) ∂μ1 ∂μK) := by
    have hlhs : ∫ ξ in B, kochubeiKernel K χ α N μ (x 0 - ξ 0) * ψ ξ ∂μ1 =
        Complex.re (∫ ξ in B, ∫ η in (valuationBall K N)ᶜ, G (ξ, η) ∂μK ∂μ1) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hG_int.integral_prod_left]
      dsimp only [Complex.reCLM_apply]; refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
      rw [← Complex.ofReal_re (kochubeiKernel K χ α N μ (x 0 - ξ 0) * ψ ξ), Complex.ofReal_mul,
        ofReal_kochubeiKernel hχ.isSmoothUnitaryAddChar α N μ (x 0 - ξ 0)]
      congr 1; simp_rw [G, kDenom, μK]; exact (integral_mul_const _ _).symm
    rw [hlhs, integral_integral_swap hG_int]; congr 1
    refine setIntegral_congr_fun (measurableSet_valuationBall N).compl fun η _ ↦ ?_
    rw [← integral_const_mul]; exact setIntegral_congr_fun hB_meas fun ξ _ ↦ by
      dsimp only [G]; rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← neg_mul]; ring
  have hcancel : EqOn (fun η ↦ (χ (η * x 0) / (kDenom K α N μ η : ℂ)) *
      ∫ ξ in B, χ (-η * ξ 0) * (ψ ξ : ℂ) ∂μ1)
      (fun η ↦ χ (η * x 0) * ∫ ξ in B, χ (-η * ξ 0) * (φ ξ : ℂ) ∂μ1) (valuationBall K N)ᶜ := by
    intro η hη; have hsplit : ∫ ξ in B, χ (-η * ξ 0) * (ψ ξ : ℂ) ∂μ1 =
        (∫ ξ in B, χ (-η * ξ 0) * (vladimirovOp K 1 α φ ξ : ℂ) ∂μ1) +
          ((-ballEigenvalue K α N + μ : ℝ) : ℂ) * ∫ ξ in B, χ (-η * ξ 0) * (φ ξ : ℂ) ∂μ1 := by
      rw [setIntegral_congr_fun hB_meas (fun ξ hξ ↦ by
            dsimp only [ψ]; rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα0 μ hφ_loc
              hφ_supp hξ]; push_cast; ring :
            EqOn (fun ξ ↦ χ (-η * ξ 0) * (ψ ξ : ℂ))
              (fun ξ ↦ χ (-η * ξ 0) * (vladimirovOp K 1 α φ ξ : ℂ) +
                (-ballEigenvalue K α N + μ : ℂ) * (χ (-η * ξ 0) * (φ ξ : ℂ))) B),
        integral_add (integrableOn_addChar_mul_ofReal hχ.1 hDφ_int η)
          ((integrableOn_addChar_mul_ofReal hχ.1 hφ_int η).const_mul _),
        integral_const_mul]; push_cast; rfl
    have hden_ne : (kDenom K α N μ η : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (kochubeiSymbol_pos hα0 N hμ hη).2.ne'
    dsimp only; rw [hsplit, integral_addChar_mul_vladimirovOp_ball hχ hα0 N hφ_loc hφ_supp hη,
      ← add_mul, show (((normalizedAbsoluteValue K η : ℝ) ^ α : ℝ) : ℂ) +
        ((-ballEigenvalue K α N + μ : ℝ) : ℂ) = (kDenom K α N μ η : ℂ) by
          dsimp only [kDenom]; push_cast; ring]; field_simp [hden_ne]; rfl
  rw [kochubeiResolvent_def, hzero_mode, hre_kern,
    setIntegral_congr_fun (measurableSet_valuationBall N).compl hcancel]
  exact ball_fourier_inversion hχ N hφ_loc hx

/-- **Right inverse on locally constant functions:** for $\alpha > 1$, $\mu > 0$, rank-zero
$\chi$, locally constant $\varphi$, and $\psi = \mathbf{1}_{B_N} R_\mu \varphi$,
$(\Delta^\alpha_N \psi)(x) + \mu \psi(x) = \varphi(x)$ ($x \in B_N(K^1)$). -/
theorem regionalVladimirovOp_add_kochubeiResolvent_eq {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ)
    {φ : (Fin 1 → K) → ℝ} (hφ_loc : IsLocallyConstant φ)
    {x : Fin 1 → K} (hx : x ∈ localClosedBall K 1 N) :
    let ψ := (localClosedBall K 1 N).indicator (kochubeiResolvent K χ α N μ φ)
    regionalVladimirovOp K α N ψ x + μ * ψ x = φ x := by
  intro ψ; set B := localClosedBall K 1 N; set μ1 := localVecAddHaar K 1
  have hB_meas := measurableSet_localClosedBall (K := K) 1 N; have hα0 : 0 < α := by linarith
  have hψ_loc := kochubeiResolvent_isLocallyConstant_on_ball χ α N μ
    (isLocallyConstant_indicator_of_isLocallyConstant N hφ_loc)
  have hψ_supp : EqOn ψ 0 Bᶜ := fun y hy ↦ Set.indicator_of_notMem hy _
  obtain ⟨M, hMN, hψM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hψ_loc
  obtain ⟨m₁, _, hm₁⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hφ_loc
  set m : ℤ := min m₁ M; have hmN : m ≤ N := (min_le_right _ _).trans hMN
  have hL_const : ∀ y ∈ x +ᵥ localClosedBall K 1 m,
      regionalVladimirovOp K α N ψ y + μ * ψ y = regionalVladimirovOp K α N ψ x + μ * ψ x := by
    rintro y ⟨z, hz, rfl⟩; dsimp only [vadd_eq_add]
    have hzM := localClosedBall_monotone 1 (min_le_right _ _) hz
    rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα0 μ hψ_loc hψ_supp hx,
      regionalVladimirovOp_add_eq_vladimirovOp_on_ball hα0 μ hψ_loc hψ_supp
        (add_mem_localClosedBall hx (localClosedBall_monotone 1 hMN hzM)),
      vladimirovOp_eq_of_uniform_ball_on_ball α hψM hx hzM, hψM x hx z hzM]
  have hφ_const : ∀ y ∈ x +ᵥ localClosedBall K 1 m, φ y = φ x := by
    rintro _ ⟨z, hz, rfl⟩; exact hm₁ x hx z (localClosedBall_monotone 1 (min_le_left _ _) hz)
  let θ : (Fin 1 → K) → ℝ := (x +ᵥ localClosedBall K 1 m).indicator fun _ ↦ 1
  have hθ_loc := isLocallyConstant_vadd_indicator x m
  have hθ_supp : EqOn θ 0 Bᶜ := fun _ hy ↦
    Set.indicator_of_notMem (fun h ↦ hy (vadd_localClosedBall_subset hx hmN h)) _
  have hsymm_step : ∫ y in B, ψ y * (regionalVladimirovOp K α N θ y + μ * θ y) ∂μ1 =
      ∫ y in B, φ y * θ y ∂μ1 := by
    have hpt : EqOn (fun y ↦ ψ y * (regionalVladimirovOp K α N θ y + μ * θ y))
        (fun y ↦ kochubeiResolvent K χ α N μ φ y * (regionalVladimirovOp K α N θ y + μ * θ y))
        B := fun y hy ↦ by dsimp only [ψ]; rw [Set.indicator_of_mem hy]
    rw [setIntegral_congr_fun hB_meas hpt,
      kochubeiResolvent_symm hχ.isSmoothUnitaryAddChar hα N hμ (integrableOn_ball_lc hφ_loc)
        (integrableOn_regionalVladimirovOp_add_ball hα0 N μ hθ_loc hθ_supp)]
    exact setIntegral_congr_fun hB_meas fun y hy ↦ by
      rw [kochubeiResolvent_regionalVladimirovOp_add_eq hχ hα N hμ hθ_loc hθ_supp hy]
  exact mul_left_cancel₀ (zpow_pos (card_res_pos (K := K)) m).ne'
    (by rw [← setIntegral_mul_vadd_indicator hx hmN hL_const,
      integral_mul_regionalVladimirovOp_add_symm hα0 N μ hψ_loc hψ_supp hθ_loc hθ_supp,
      hsymm_step, setIntegral_mul_vadd_indicator hx hmN hφ_const])

/-- **Distributional resolvent identity on $L^1(B_N)$:** for $\alpha > 1$, $\mu > 0$, rank-zero
$\chi$, $f \in L^1(B_N(K^1))$, and $\theta \in \mathcal{D}(B_N(K^1))$, $\int_{B_N} (R_\mu f)(x)
(\Delta^\alpha_N \theta + \mu \theta)(x)\, dx = \int_{B_N} f(x) \theta(x)\, dx$. -/
theorem integral_kochubeiResolvent_mul_regionalVladimirovOp_add {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) (N : ℤ) {μ : ℝ} (hμ : 0 < μ)
    {f θ : (Fin 1 → K) → ℝ} (hf : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hθ_loc : IsLocallyConstant θ) (hθ_supp : EqOn θ 0 (localClosedBall K 1 N)ᶜ) :
    ∫ x in localClosedBall K 1 N, kochubeiResolvent K χ α N μ f x *
      (regionalVladimirovOp K α N θ x + μ * θ x) ∂(localVecAddHaar K 1) =
      ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1) := by
  rw [kochubeiResolvent_symm hχ.isSmoothUnitaryAddChar hα N hμ hf
    (integrableOn_regionalVladimirovOp_add_ball (by linarith : 0 < α) N μ hθ_loc hθ_supp)]
  exact setIntegral_congr_fun (measurableSet_localClosedBall 1 N) fun x hx ↦ by
    rw [kochubeiResolvent_regionalVladimirovOp_add_eq hχ hα N hμ hθ_loc hθ_supp hx]

/-- **Distributional inversion at $\mu = \lambda_N$:** for $\alpha > 1$, rank-zero $\chi$,
$f \in L^1(B_N(K^1))$, and $\theta \in \mathcal{D}(B_N(K^1))$, $\int_{B_N} (R_{\lambda_N} f)(x)
(D^{\alpha, 1} \theta)(x)\, dx = \int_{B_N} f(x) \theta(x)\, dx$. -/
theorem integral_kochubeiResolvent_ballEigenvalue_mul_vladimirovOp {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 1 < α) (N : ℤ) {f θ : (Fin 1 → K) → ℝ}
    (hf : IntegrableOn f (localClosedBall K 1 N) (localVecAddHaar K 1))
    (hθ_loc : IsLocallyConstant θ) (hθ_supp : EqOn θ 0 (localClosedBall K 1 N)ᶜ) :
    ∫ x in localClosedBall K 1 N, kochubeiResolvent K χ α N (ballEigenvalue K α N) f x *
      vladimirovOp K 1 α θ x ∂(localVecAddHaar K 1) =
      ∫ x in localClosedBall K 1 N, f x * θ x ∂(localVecAddHaar K 1) := by
  have hpt : EqOn (fun x ↦ kochubeiResolvent K χ α N (ballEigenvalue K α N) f x *
      vladimirovOp K 1 α θ x) (fun x ↦ kochubeiResolvent K χ α N (ballEigenvalue K α N) f x *
      (regionalVladimirovOp K α N θ x + ballEigenvalue K α N * θ x))
      (localClosedBall K 1 N) := fun x hx ↦ by
    dsimp only; rw [regionalVladimirovOp_add_eq_vladimirovOp_on_ball (by linarith : 0 < α)
      (ballEigenvalue K α N) hθ_loc hθ_supp hx]; ring
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N) hpt]
  exact integral_kochubeiResolvent_mul_regionalVladimirovOp_add hχ hα N
    (ballEigenvalue_pos (by linarith : 0 < α) N) hf hθ_loc hθ_supp

end KochubeiResolventOperator

end Papers.arxiv_2508_20548
