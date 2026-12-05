module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00209.FractionalWeightedTikhonov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iterated Fractional Weighted Tikhonov Regularization (Section 3, Definition 3.4 & Theorem 3.5)

Formalizes the iterated fractional weighted Tikhonov regularization method of Pang and Wang
(`arXiv:2504.00209`, Section 3):

1. **Iterated filter function `Q_l^{m, r}(α, μ)`** (`iterFracFilter`):
   `Q_l^{m, r}(α, μ) = 1 - (1 - Q_l^r(α, μ)) ^ m`, its geometric-series expansion, the two-sided
   sandwich `Q_l^r ≤ Q_l^{m, r} ≤ m * Q_l^r`, and verification of the regularizing filter axioms
   (`isFilterFunction_iterFracFilter`).
2. **Operator iteration recurrence (`\label{eq:newiter}`)** (`iterFracIterate`,
   `iterFracLHSOp_iterFracIterate_succ`):
   `(K^* K + α (I - K^* K / ‖K^* K‖)^l)^r x^{m, α} =`
   `(K^* K)^{r - 1} K^* y + [(K^* K + α (I - K^* K / ‖K^* K‖)^l)^r - (K^* K)^r] x^{m - 1, α}`
   starting from `x^{0, α} = 0`, and proof (`iterFracIterate_eq_iterFracOp`) that `x^{m, α}`
   coincides with the filter-based regularization operator `iterFracOp` with filter `Q_l^{m, r}`.
3. **Optimal convergence rate (Theorem 3.5, `\label{thm:lrrate}`)** (`iterFracFilter_B1`,
   `iterFracFilter_B2`, `isOptimalOrder_iterFracOp`, `isOptimalOrder_iterFracIterate`):
   for `m ≥ 1`, `l ∈ ℕ`, `r ≥ 1 / 2`, and `0 < σ ≤ 2 * m`, the a-priori parameter choice
   `α(δ) = c_hat * (δ / E) ^ (2 / (σ + 1))` yields optimal order `O(δ^(σ/(σ+1)) E^(1/(σ+1)))`
   (and `O(δ^(2m/(2m+1)))` at `σ = 2m`).
4. **Source erratum witness (`iterFrac_wrong_exponent_suboptimal`)**:
   proves that the manuscript's misprinted exponent `α = (δ / E) ^ (2 * m / (1 + σ))` in
   Theorem 3.5 is suboptimal for all `m ≥ 2` at `σ = 2m`, yielding error
   `≥ (1 / 4) * δ^((m + 1) / (2m + 1))` instead of `O(δ^(2m / (2m + 1)))`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2504_00209

/-! ### Iterated Fractional Weighted Filter Function (`Q_l^{m, r}`) -/

section IteratedFilter

/-- Iterated fractional weighted Tikhonov filter function
`Q_l^{m, r}(α, μ) = 1 - (1 - Q_l^r(α, μ)) ^ m` (Theorem 3.5). -/
noncomputable def iterFracFilter (μ₁ : ℝ) (m l : ℕ) (r α μ : ℝ) : ℝ :=
  1 - (1 - fracWeightedFilter μ₁ l r α μ) ^ m

theorem iterFracFilter_def (μ₁ : ℝ) (m l : ℕ) (r α μ : ℝ) :
    iterFracFilter μ₁ m l r α μ = 1 - (1 - fracWeightedFilter μ₁ l r α μ) ^ m := rfl

@[simp]
theorem iterFracFilter_zero (μ₁ : ℝ) (l : ℕ) (r α μ : ℝ) :
    iterFracFilter μ₁ 0 l r α μ = 0 := by
  simp [iterFracFilter]

@[simp]
theorem iterFracFilter_one (μ₁ : ℝ) (l : ℕ) (r α μ : ℝ) :
    iterFracFilter μ₁ 1 l r α μ = fracWeightedFilter μ₁ l r α μ := by
  simp [iterFracFilter]

theorem iterFracFilter_succ (μ₁ : ℝ) (m l : ℕ) (r α μ : ℝ) :
    iterFracFilter μ₁ (m + 1) l r α μ =
      iterFracFilter μ₁ m l r α μ +
        (1 - iterFracFilter μ₁ m l r α μ) * fracWeightedFilter μ₁ l r α μ := by
  simp only [iterFracFilter, pow_succ]
  ring

/-- Geometric-sum expansion of `iterFracFilter`:
`Q_l^{m, r}(α, μ) = ∑ k < m, (1 - Q_l^r(α, μ))^k * Q_l^r(α, μ)` (proof of Theorem 3.5). -/
theorem iterFracFilter_eq_geom_sum (μ₁ : ℝ) (m l : ℕ) (r α μ : ℝ) :
    iterFracFilter μ₁ m l r α μ =
      ∑ k ∈ Finset.range m,
        (1 - fracWeightedFilter μ₁ l r α μ) ^ k * fracWeightedFilter μ₁ l r α μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, iterFracFilter_succ, iterFracFilter_def]
    ring

theorem iterFracFilter_nonneg {μ₁ α μ r : ℝ} (m l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) :
    0 ≤ iterFracFilter μ₁ m l r α μ := by
  have hq1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr
  rw [iterFracFilter_def, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr hq1)
    (by linarith [fracWeightedFilter_nonneg (r := r) l hα hμ hμμ₁])

theorem iterFracFilter_le_one {μ₁ α μ r : ℝ} (m l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) :
    iterFracFilter μ₁ m l r α μ ≤ 1 := by
  have hq1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr
  rw [iterFracFilter_def, sub_le_self_iff]
  exact pow_nonneg (sub_nonneg.mpr hq1) m

/-- Two-sided sandwich `Q_l^r(α, μ) ≤ Q_l^{m, r}(α, μ) ≤ m * Q_l^r(α, μ)` for `m ≥ 1`
(proof of Theorem 3.5). -/
theorem iterFracFilter_sandwiched {μ₁ α μ r : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (hα : 0 < α) (hμ : 0 < μ) (hμμ₁ : μ ≤ μ₁) (hr : 0 < r) :
    fracWeightedFilter μ₁ l r α μ ≤ iterFracFilter μ₁ m l r α μ ∧
      iterFracFilter μ₁ m l r α μ ≤ (m : ℝ) * fracWeightedFilter μ₁ l r α μ := by
  set q : ℝ := fracWeightedFilter μ₁ l r α μ
  have hq0 : 0 ≤ q := fracWeightedFilter_nonneg l hα hμ hμμ₁
  have hq1 : q ≤ 1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr
  have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1q1 : 1 - q ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [iterFracFilter_def]
    have hpow : (1 - q) ^ m ≤ 1 - q := pow_le_of_le_one h1q0 h1q1 (Nat.ne_of_gt hm)
    linarith
  · rw [iterFracFilter_eq_geom_sum]
    calc ∑ k ∈ Finset.range m, (1 - q) ^ k * q
        ≤ ∑ _k ∈ Finset.range m, 1 * q := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (pow_le_one₀ h1q0 h1q1) hq0
      _ = (m : ℝ) * q := by simp

theorem iterFracFilter_div_sv_le {μ₁ α μ r : ℝ} (m l : ℕ) (hα : 0 < α) (hμ : 0 < μ)
    (hμμ₁ : μ ≤ μ₁) (hr : 1 / 2 ≤ r) :
    iterFracFilter μ₁ m l r α μ / μ ≤
      (m : ℝ) * max (Real.sqrt 2 / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hr_pos : 0 < r := by linarith
    have hle := (iterFracFilter_sandwiched hm l hα hμ hμμ₁ hr_pos).2
    calc iterFracFilter μ₁ m l r α μ / μ
        ≤ ((m : ℝ) * fracWeightedFilter μ₁ l r α μ) / μ :=
          div_le_div_of_nonneg_right hle hμ.le
      _ = (m : ℝ) * (fracWeightedFilter μ₁ l r α μ / μ) := mul_div_assoc _ _ _
      _ ≤ (m : ℝ) * max (Real.sqrt 2 / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (fracWeightedFilter_div_sv_le l hα hμ hμμ₁ hr)
            (Nat.cast_nonneg m)

/-- `iterFracFilter` satisfies the regularizing filter axioms (`\label{eq:A1}`–`\label{eq:A3}`)
for every `m ≥ 1`, `l ∈ ℕ`, and `r ≥ 1 / 2` (Theorem 3.5). -/
theorem isFilterFunction_iterFracFilter {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (m l : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 1 / 2 ≤ r) :
    IsFilterFunction (iterFracFilter (S.sv 0) m l r) S.sv where
  ratio_bddAbove {α} hα := by
    have hr_pos : 0 < r := by linarith
    refine ⟨(m : ℝ) * max (Real.sqrt 2 / S.sv 0)
        ((2 : ℝ) ^ ((l : ℝ) / 2) * α ^ (-(1 / 2 : ℝ))), ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    rw [abs_of_nonneg (div_nonneg (iterFracFilter_nonneg m l hα hμ hμμ₁ hr_pos) hμ.le)]
    exact iterFracFilter_div_sv_le m l hα hμ hμμ₁ hr
  uniform_bdd := by
    refine ⟨1, zero_le_one, fun {α} hα j ↦ ?_⟩
    have hr_pos : 0 < r := by linarith
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    rw [abs_of_nonneg (iterFracFilter_nonneg m l hα hμ hμμ₁ hr_pos)]
    exact iterFracFilter_le_one m l hα hμ hμμ₁ hr_pos
  tendsto_one j := by
    have hq1 := (isFilterFunction_fracWeightedFilter S l hr).tendsto_one j
    have hlim : Tendsto (fun α : ℝ ↦ 1 - (1 - fracWeightedFilter (S.sv 0) l r α (S.sv j)) ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - (1 - (1 : ℝ)) ^ m)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hq1).pow m)
    simpa [iterFracFilter_def, Nat.ne_of_gt hm] using hlim

/-- Filter-based regularization operator `R_{\alpha, l}^{m, r} : Y →L[ℝ] X` associated with
`iterFracFilter` (Theorem 3.5). -/
noncomputable def iterFracOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (m l : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) : Y →L[ℝ] X :=
  filterOp S (iterFracFilter (S.sv 0) m l r) (isFilterFunction_iterFracFilter S m l hm hr) hα

theorem iterFracOp_def {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (m l : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) :
    iterFracOp S m l hm hr hα =
      filterOp S (iterFracFilter (S.sv 0) m l r)
        (isFilterFunction_iterFracFilter S m l hm hr) hα := rfl

@[simp]
theorem iterFracOp_apply {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) (m l : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 1 / 2 ≤ r)
    {α : ℝ} (hα : 0 < α) (y : Y) :
    iterFracOp S m l hm hr hα y =
      filterOp S (iterFracFilter (S.sv 0) m l r)
        (isFilterFunction_iterFracFilter S m l hm hr) hα y := rfl

end IteratedFilter

/-! ### Iterated Operator Recurrence (`\label{eq:newiter}`) and Filter Equivalence -/

section IteratedOperator

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Scalar spectral symbol `t ↦ (t + α (1 - t / μ₁_sq)^l)^r` of the left-hand side operator `C`
in (`\label{eq:newiter}`). -/
noncomputable def iterFracLHSFun (μ₁_sq : ℝ) (l : ℕ) (r α t : ℝ) : ℝ :=
  (t + α * (1 - t / μ₁_sq) ^ l) ^ r

/-- Left-hand side operator `C = (K^* K + α (I - K^* K / ‖K^* K‖)^l)^r` in (`\label{eq:newiter}`),
defined via the continuous functional calculus on `K.gramOp = K^* K`. -/
noncomputable def iterFracLHSOp (K : X →L[ℝ] Y) (l : ℕ) (r α : ℝ) : X →L[ℝ] X :=
  cfc (iterFracLHSFun ‖K.gramOp‖ l r α) K.gramOp

/-- Inverse operator `C⁻¹ = ((K^* K + α (I - K^* K / ‖K^* K‖)^l)^r)⁻¹` in the proof of
Theorem 3.5. -/
noncomputable def iterFracLHSOpInv (K : X →L[ℝ] Y) (l : ℕ) (r α : ℝ) : X →L[ℝ] X :=
  cfc (fun t : ℝ ↦ (iterFracLHSFun ‖K.gramOp‖ l r α t)⁻¹) K.gramOp

/-- Fractional power `(K^* K) ^ s` defined via `cfc (fun t ↦ t ^ s) K.gramOp`. -/
noncomputable def iterFracGramRpow (K : X →L[ℝ] Y) (s : ℝ) : X →L[ℝ] X :=
  cfc (fun t : ℝ ↦ t ^ s) K.gramOp

/-- Source operator `(K^* K)^{r - 1} K^*` on the right-hand side of (`\label{eq:newiter}`),
equal to `K^*` at `r = 1` and `(K^* K)^{r - 1} ∘L K^*` for `r > 1`. -/
noncomputable def iterFracSourceOp (K : X →L[ℝ] Y) (r : ℝ) : Y →L[ℝ] X :=
  if r = 1 then K.adjoint else (iterFracGramRpow K (r - 1)).comp K.adjoint

/-- Iterated fractional weighted Tikhonov sequence `x^{m, α}` defined by (`\label{eq:newiter}`):
`x^{0, α} = 0` and
`C x^{m+1, α} = (K^* K)^{r - 1} K^* y + (C - (K^* K)^r) x^{m, α}`. -/
noncomputable def iterFracIterate (K : X →L[ℝ] Y) (l : ℕ) (r α : ℝ) (y : Y) : ℕ → X
  | 0 => 0
  | m + 1 =>
      iterFracLHSOpInv K l r α
        (iterFracSourceOp K r y +
          (iterFracLHSOp K l r α - iterFracGramRpow K r) (iterFracIterate K l r α y m))

private lemma spectrum_le_norm {T : X →L[ℝ] X} {t : ℝ} (ht : t ∈ spectrum ℝ T) :
    t ≤ ‖T‖ := by
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < t := (norm_nonneg T).trans_lt hlt
  have ha : ‖t⁻¹ • T‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
      inv_mul_lt_iff₀ ht_pos, mul_one]
    exact hlt
  have hu : IsUnit ((((IsUnit.mk0 t ht_pos.ne').unit • Units.oneSub (t⁻¹ • T) ha) : (X →L[ℝ] X)ˣ) :
      X →L[ℝ] X) :=
    Units.isUnit _
  have heq : ((((IsUnit.mk0 t ht_pos.ne').unit • Units.oneSub (t⁻¹ • T) ha) : (X →L[ℝ] X)ˣ) :
      X →L[ℝ] X) = algebraMap ℝ (X →L[ℝ] X) t - T := by
    change t • (1 - t⁻¹ • T) = algebraMap ℝ (X →L[ℝ] X) t - T
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
      Algebra.algebraMap_eq_smul_one]
  rw [heq] at hu
  exact ht hu

private lemma iterFracLHSBase_pos {μ₁_sq α t : ℝ} (l : ℕ) (hμ₁ : 0 < μ₁_sq) (hα : 0 < α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ μ₁_sq) :
    0 < t + α * (1 - t / μ₁_sq) ^ l := by
  have hw : 0 ≤ (1 - t / μ₁_sq) ^ l :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one hμ₁).mpr ht1)) l
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [hα]
  · linarith [mul_nonneg hα.le hw]

private lemma iterFracLHSFun_continuousOn {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (iterFracLHSFun ‖K.gramOp‖ l r α) (spectrum ℝ K.gramOp) := by
  have hnorm : ‖K.gramOp‖ = S.sv 0 ^ 2 := S.opNorm_gramOp_eq
  have hμ₁ : 0 < ‖K.gramOp‖ := by rw [hnorm]; exact sq_pos_of_pos (S.sv_pos 0)
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.nonneg_gramOp ht
  have ht1 : t ≤ ‖K.gramOp‖ := spectrum_le_norm ht
  have hbase := iterFracLHSBase_pos l hμ₁ hα ht0 ht1
  have hcont_base : ContinuousAt (fun s : ℝ ↦ s + α * (1 - s / ‖K.gramOp‖) ^ l) t :=
    continuousAt_id.add (continuousAt_const.mul
      ((continuousAt_const.sub (continuousAt_id.div_const ‖K.gramOp‖)).pow l))
  exact (hcont_base.rpow_const (Or.inl hbase.ne')).continuousWithinAt

private lemma iterFracLHSFun_differentiableAt {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ S.sv 0 ^ 2) :
    DifferentiableAt ℝ (iterFracLHSFun ‖K.gramOp‖ l r α) t := by
  have hnorm : ‖K.gramOp‖ = S.sv 0 ^ 2 := S.opNorm_gramOp_eq
  have hμ₁ : 0 < ‖K.gramOp‖ := by rw [hnorm]; exact sq_pos_of_pos (S.sv_pos 0)
  have hbase := iterFracLHSBase_pos l hμ₁ hα ht0 (hnorm ▸ ht1)
  have hdiff_base : DifferentiableAt ℝ (fun s : ℝ ↦ s + α * (1 - s / ‖K.gramOp‖) ^ l) t := by
    fun_prop
  exact hdiff_base.rpow_const (Or.inl hbase.ne')

theorem iterFracLHSOp_mul_inv {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    iterFracLHSOp K l r α * iterFracLHSOpInv K l r α = 1 := by
  have hsa := K.isSelfAdjoint_gramOp
  have hnorm : ‖K.gramOp‖ = S.sv 0 ^ 2 := S.opNorm_gramOp_eq
  have hμ₁ : 0 < ‖K.gramOp‖ := by rw [hnorm]; exact sq_pos_of_pos (S.sv_pos 0)
  have hc := iterFracLHSFun_continuousOn S l r hα
  have hinv_c : ContinuousOn (fun t : ℝ ↦ (iterFracLHSFun ‖K.gramOp‖ l r α t)⁻¹)
      (spectrum ℝ K.gramOp) := by
    refine hc.inv₀ fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.nonneg_gramOp ht
    have ht1 : t ≤ ‖K.gramOp‖ := spectrum_le_norm ht
    exact (Real.rpow_pos_of_pos (iterFracLHSBase_pos l hμ₁ hα ht0 ht1) _).ne'
  rw [iterFracLHSOp, iterFracLHSOpInv, ← cfc_mul _ _ K.gramOp hc hinv_c]
  have h1 : cfc (fun t : ℝ ↦ iterFracLHSFun ‖K.gramOp‖ l r α t *
      (iterFracLHSFun ‖K.gramOp‖ l r α t)⁻¹) K.gramOp = cfc (fun _ : ℝ ↦ (1 : ℝ)) K.gramOp := by
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.nonneg_gramOp ht
    have ht1 : t ≤ ‖K.gramOp‖ := spectrum_le_norm ht
    exact mul_inv_cancel₀
      (Real.rpow_pos_of_pos (iterFracLHSBase_pos l hμ₁ hα ht0 ht1) _).ne'
  rw [h1, cfc_const_one ℝ K.gramOp]

/-- The operator recurrence (`\label{eq:newiter}`) holds at every iteration `m + 1`:
`C x^{m+1, α} = (K^* K)^{r - 1} K^* y + (C - (K^* K)^r) x^{m, α}`. -/
theorem iterFracLHSOp_iterFracIterate_succ {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) (y : Y) (m : ℕ) :
    iterFracLHSOp K l r α (iterFracIterate K l r α y (m + 1)) =
      iterFracSourceOp K r y +
        (iterFracLHSOp K l r α - iterFracGramRpow K r) (iterFracIterate K l r α y m) := by
  simp only [iterFracIterate]
  rw [← mul_apply_eq_comp, iterFracLHSOp_mul_inv S l r hα, one_apply_eq_self]

theorem iterFracLHSOp_apply_rightVec {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) (j : ℕ) :
    iterFracLHSOp K l r α (S.rightVec j) =
      ((S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r) • S.rightVec j := by
  have hμ := S.sv_pos j
  have hμμ₁ := S.sv_le_zero j
  have hsq_le : S.sv j ^ 2 ≤ S.sv 0 ^ 2 :=
    pow_le_pow_left₀ hμ.le hμμ₁ 2
  rw [iterFracLHSOp, cfc_apply_of_differentiableAt_eigenvec (S.gramOp_apply_rightVec j)
    (iterFracLHSFun_continuousOn S l r hα)
    (iterFracLHSFun_differentiableAt S l r hα (sq_nonneg _) hsq_le) K.isSelfAdjoint_gramOp]
  congr 1
  simp only [iterFracLHSFun, S.opNorm_gramOp_eq, div_pow]

theorem iterFracGramRpow_apply_rightVec {K : X →L[ℝ] Y} (S : SingularSystem K)
    {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    iterFracGramRpow K s (S.rightVec j) = (S.sv j ^ (2 * s)) • S.rightVec j := by
  have hμ := S.sv_pos j
  rw [iterFracGramRpow, cfc_apply_of_differentiableAt_eigenvec (f := fun t : ℝ ↦ t ^ s)
    (S.gramOp_apply_rightVec j)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs)
    (Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hμ).ne')).differentiableAt
    K.isSelfAdjoint_gramOp]
  congr 1
  rw [← Real.rpow_natCast (S.sv j) 2, ← Real.rpow_mul hμ.le]
  simp only [Nat.cast_ofNat]

private lemma isSelfAdjoint_iterFracLHSOp (K : X →L[ℝ] Y) (l : ℕ) (r α : ℝ) :
    IsSelfAdjoint (iterFracLHSOp K l r α) := by
  rw [IsSelfAdjoint, iterFracLHSOp, ← cfc_star]
  simp

private lemma isSelfAdjoint_iterFracGramRpow (K : X →L[ℝ] Y) (s : ℝ) :
    IsSelfAdjoint (iterFracGramRpow K s) := by
  rw [IsSelfAdjoint, iterFracGramRpow, ← cfc_star]
  simp

private lemma hasSum_smul_rightVec_mem_ker_orthogonal {K : X →L[ℝ] Y} (S : SingularSystem K)
    (c : ℕ → ℝ) {v : X} (hv : HasSum (fun j ↦ c j • S.rightVec j) v) :
    v ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  have hterm : ∀ j, c j • S.rightVec j ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    intro j
    refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : K w = 0 := hw
    have hadj : K.adjoint (S.leftVec j) = S.sv j • S.rightVec j := S.adjoint_apply_left j
    have hμ := S.sv_pos j
    have hr : S.rightVec j = (S.sv j)⁻¹ • K.adjoint (S.leftVec j) := by
      rw [hadj, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    rw [hr, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hKw, inner_zero_left,
      mul_zero]
  exact (Submodule.isClosed_orthogonal _).mem_of_tendsto hv
    (Eventually.of_forall fun s ↦ sum_mem fun j _ ↦ hterm j)

private lemma eq_of_mem_ker_orthogonal_of_inner_rightVec_eq {K : X →L[ℝ] Y} (S : SingularSystem K)
    {u v : X} (hu : u ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ)
    (hv : v ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ)
    (hinner : ∀ j, ⟪S.rightVec j, u⟫_ℝ = ⟪S.rightVec j, v⟫_ℝ) :
    u = v := by
  have horth : u - v ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := Submodule.sub_mem _ hu hv
  have hker : u - v ∈ LinearMap.ker (K : X →ₗ[ℝ] Y) := by
    rw [LinearMap.mem_ker]
    refine S.ker_of_inner_right_eq_zero (u - v) fun j ↦ ?_
    rw [inner_sub_right, hinner j, sub_self]
  have hbot : u - v ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y)) ⊓ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ :=
    ⟨hker, horth⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
  exact hbot

private lemma iterFracLHSOp_injective {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) :
    Function.Injective (iterFracLHSOp K l r α) := by
  intro u v huv
  have hsa := K.isSelfAdjoint_gramOp
  have h1 := congrArg (iterFracLHSOpInv K l r α) huv
  have hmul : iterFracLHSOpInv K l r α * iterFracLHSOp K l r α = 1 := by
    have hnorm : ‖K.gramOp‖ = S.sv 0 ^ 2 := S.opNorm_gramOp_eq
    have hμ₁ : 0 < ‖K.gramOp‖ := by rw [hnorm]; exact sq_pos_of_pos (S.sv_pos 0)
    have hc := iterFracLHSFun_continuousOn S l r hα
    have hinv_c : ContinuousOn (fun t : ℝ ↦ (iterFracLHSFun ‖K.gramOp‖ l r α t)⁻¹)
        (spectrum ℝ K.gramOp) := by
      refine hc.inv₀ fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.nonneg_gramOp ht
      have ht1 : t ≤ ‖K.gramOp‖ := spectrum_le_norm ht
      exact (Real.rpow_pos_of_pos (iterFracLHSBase_pos l hμ₁ hα ht0 ht1) _).ne'
    rw [iterFracLHSOpInv, iterFracLHSOp, ← cfc_mul _ _ K.gramOp hinv_c hc]
    have h1' : cfc (fun t : ℝ ↦ (iterFracLHSFun ‖K.gramOp‖ l r α t)⁻¹ *
        iterFracLHSFun ‖K.gramOp‖ l r α t) K.gramOp = cfc (fun _ : ℝ ↦ (1 : ℝ)) K.gramOp := by
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg K.nonneg_gramOp ht
      have ht1 : t ≤ ‖K.gramOp‖ := spectrum_le_norm ht
      exact inv_mul_cancel₀
        (Real.rpow_pos_of_pos (iterFracLHSBase_pos l hμ₁ hα ht0 ht1) _).ne'
    rw [h1', cfc_const_one ℝ K.gramOp]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hmul, one_apply_eq_self, one_apply_eq_self] at h1
  exact h1

private lemma iterFracLHSOp_mem_ker_orthogonal {K : X →L[ℝ] Y} (S : SingularSystem K)
    (l : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α) {u : X}
    (hu : u ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ) :
    iterFracLHSOp K l r α u ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  have hnorm : ‖K.gramOp‖ = S.sv 0 ^ 2 := S.opNorm_gramOp_eq
  have hμ₁ : 0 < ‖K.gramOp‖ := by rw [hnorm]; exact sq_pos_of_pos (S.sv_pos 0)
  rw [Submodule.mem_orthogonal] at hu ⊢
  intro w hw
  have hKw : K w = 0 := hw
  have hgram_w : K.gramOp w = (0 : ℝ) • w := by
    rw [zero_smul]
    change K.adjoint (K w) = 0
    rw [hKw, map_zero]
  have hCw : iterFracLHSOp K l r α w = (α ^ r) • w := by
    rw [iterFracLHSOp, cfc_apply_of_differentiableAt_eigenvec hgram_w
      (iterFracLHSFun_continuousOn S l r hα)
      (iterFracLHSFun_differentiableAt S l r hα le_rfl (sq_nonneg _)) K.isSelfAdjoint_gramOp]
    congr 1
    simp [iterFracLHSFun]
  calc ⟪w, iterFracLHSOp K l r α u⟫_ℝ
      = ⟪iterFracLHSOp K l r α w, u⟫_ℝ := by
        nth_rw 1 [← (isSelfAdjoint_iterFracLHSOp K l r α).adjoint_eq]
        exact ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = α ^ r * ⟪w, u⟫_ℝ := by rw [hCw, inner_smul_left, RCLike.conj_to_real]
    _ = 0 := by rw [hu w hw, mul_zero]

private lemma iterFracSourceOp_mem_ker_orthogonal {K : X →L[ℝ] Y} (S : SingularSystem K)
    {r : ℝ} (hr1 : 1 ≤ r) (y : Y) :
    iterFracSourceOp K r y ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  have hadj_orth : K.adjoint y ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hKw : K w = 0 := hw
    rw [ContinuousLinearMap.adjoint_inner_right, hKw, inner_zero_left]
  have hadj_has : HasSum (fun j ↦ (S.sv j * ⟪S.leftVec j, y⟫_ℝ) • S.rightVec j) (K.adjoint y) := by
    have hp := S.hasSum_proj_ker_orthogonal (K.adjoint y)
    rw [Submodule.starProjection_eq_self_iff.mpr hadj_orth] at hp
    refine hp.congr_fun fun j ↦ ?_
    rw [S.inner_rightVec_adjoint_apply]
  rw [iterFracSourceOp]
  split_ifs with hr
  · exact hadj_orth
  · have hmap := hadj_has.map (iterFracGramRpow K (r - 1)) (iterFracGramRpow K (r - 1)).continuous
    have hhas : HasSum
        (fun j ↦ (S.sv j ^ (2 * (r - 1)) * (S.sv j * ⟪S.leftVec j, y⟫_ℝ)) • S.rightVec j)
        (iterFracGramRpow K (r - 1) (K.adjoint y)) := by
      refine hmap.congr_fun fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [map_smul, iterFracGramRpow_apply_rightVec S (by linarith), smul_smul]
      congr 1; ring
    exact hasSum_smul_rightVec_mem_ker_orthogonal S _ hhas

private lemma inner_rightVec_iterFracSourceOp {K : X →L[ℝ] Y} (S : SingularSystem K)
    {r : ℝ} (hr1 : 1 ≤ r) (y : Y) (j : ℕ) :
    ⟪S.rightVec j, iterFracSourceOp K r y⟫_ℝ = S.sv j ^ (2 * r - 1) * ⟪S.leftVec j, y⟫_ℝ := by
  have hμ := S.sv_pos j
  rw [iterFracSourceOp]
  split_ifs with hr
  · subst hr
    rw [S.inner_rightVec_adjoint_apply]
    congr 1
    norm_num
  · rw [ContinuousLinearMap.comp_apply]
    calc ⟪S.rightVec j, iterFracGramRpow K (r - 1) (K.adjoint y)⟫_ℝ
        = ⟪iterFracGramRpow K (r - 1) (S.rightVec j), K.adjoint y⟫_ℝ := by
          nth_rw 1 [← (isSelfAdjoint_iterFracGramRpow K (r - 1)).adjoint_eq]
          exact ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = S.sv j ^ (2 * (r - 1)) * ⟪S.rightVec j, K.adjoint y⟫_ℝ := by
          rw [iterFracGramRpow_apply_rightVec S (by linarith), inner_smul_left,
            RCLike.conj_to_real]
      _ = S.sv j ^ (2 * r - 1) * ⟪S.leftVec j, y⟫_ℝ := by
          rw [S.inner_rightVec_adjoint_apply, ← mul_assoc]
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (S.sv j)]
          rw [← Real.rpow_add hμ]
          congr 1; ring

/-- **Equivalence of (`\label{eq:newiter}`) and `iterFracOp` (Theorem 3.5)**:
for every `m ≥ 1`, `l ∈ ℕ`, `r ≥ 1`, `α > 0`, and `y ∈ Y`, the `m`-th iterate `x^{m, α}` of
(`\label{eq:newiter}`) equals `R_{\alpha, l}^{m, r} y = iterFracOp S m l hm hr hα y`. -/
theorem iterFracIterate_eq_iterFracOp {K : X →L[ℝ] Y} (S : SingularSystem K)
    (m l : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr1 : 1 ≤ r) {α : ℝ} (hα : 0 < α) (y : Y) :
    iterFracIterate K l r α y m = iterFracOp S m l hm (by linarith : 1 / 2 ≤ r) hα y := by
  have hr : 1 / 2 ≤ r := by linarith
  have hfilter_has : ∀ (k : ℕ) (hk : 1 ≤ k),
      HasSum (fun j ↦
        (iterFracFilter (S.sv 0) k l r α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) •
          S.rightVec j)
        (iterFracOp S k l hk hr hα y) := by
    intro k hk
    have hq := isFilterFunction_iterFracFilter S k l hk hr
    obtain ⟨B, hB⟩ := hq.ratio_bddAbove hα
    have hsumm : Summable fun j ↦
        (iterFracFilter (S.sv 0) k l r α (S.sv j) / S.sv j * ⟪S.leftVec j, y⟫_ℝ) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        ((orthonormal_summable_inner_sq S.orthonormal_left y).mul_left ((max B 0) ^ 2))
      rw [mul_pow, ← sq_abs (iterFracFilter (S.sv 0) k l r α (S.sv j) / S.sv j)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) ((hB (Set.mem_range_self j)).trans (le_max_left _ _)) 2)
        (sq_nonneg _)
    rw [iterFracOp_apply, filterOp_apply]
    exact orthonormal_hasSum_smul_of_summable_sq S.orthonormal_right hsumm
  have hR_orth : ∀ (k : ℕ) (hk : 1 ≤ k),
      iterFracOp S k l hk hr hα y ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ :=
    fun k hk ↦ hasSum_smul_rightVec_mem_ker_orthogonal S _ (hfilter_has k hk)
  have hCR_inner : ∀ (k : ℕ) (hk : 1 ≤ k) (j : ℕ),
      ⟪S.rightVec j, iterFracLHSOp K l r α (iterFracOp S k l hk hr hα y)⟫_ℝ =
        (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
          (iterFracFilter (S.sv 0) k l r α (S.sv j) / S.sv j) * ⟪S.leftVec j, y⟫_ℝ := by
    intro k hk j
    calc ⟪S.rightVec j, iterFracLHSOp K l r α (iterFracOp S k l hk hr hα y)⟫_ℝ
        = ⟪iterFracLHSOp K l r α (S.rightVec j), iterFracOp S k l hk hr hα y⟫_ℝ := by
          nth_rw 1 [← (isSelfAdjoint_iterFracLHSOp K l r α).adjoint_eq]
          exact ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
            ⟪S.rightVec j, iterFracOp S k l hk hr hα y⟫_ℝ := by
          rw [iterFracLHSOp_apply_rightVec S l r hα j, inner_smul_left, RCLike.conj_to_real]
      _ = (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
            (iterFracFilter (S.sv 0) k l r α (S.sv j) / S.sv j) * ⟪S.leftVec j, y⟫_ℝ := by
          rw [iterFracOp_apply, inner_rightVec_filterOp, mul_assoc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    refine iterFracLHSOp_injective S l r hα ?_
    rw [iterFracLHSOp_iterFracIterate_succ S l r hα y 0]
    simp only [iterFracIterate, map_zero, add_zero]
    refine eq_of_mem_ker_orthogonal_of_inner_rightVec_eq S
      (iterFracSourceOp_mem_ker_orthogonal S hr1 y)
      (iterFracLHSOp_mem_ker_orthogonal S l r hα (hR_orth 1 le_rfl)) fun j ↦ ?_
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    have hden : 0 < S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l := by
      have := fracWeightedDenom_pos l hα hμ hμμ₁; linarith
    rw [inner_rightVec_iterFracSourceOp S hr1 y j, hCR_inner 1 le_rfl j, iterFracFilter_one,
      fracWeightedFilter_def]
    congr 1
    have hden_eq : (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r =
        (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r := by congr 1; ring
    have hden_ne : (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r ≠ 0 :=
      (Real.rpow_pos_of_pos (fracWeightedDenom_pos l hα hμ hμμ₁) _).ne'
    rw [hden_eq, div_div, mul_comm _ (S.sv j), ← div_div, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hden_ne, Real.rpow_sub hμ, Real.rpow_one]
  | succ d ih =>
    have hk : 1 ≤ 1 + d := Nat.le_add_right 1 d
    have ih' := ih hk
    refine iterFracLHSOp_injective S l r hα ?_
    conv_lhs => rw [← Nat.add_assoc, iterFracLHSOp_iterFracIterate_succ S l r hα y (1 + d), ih']
    have hgram_orth : iterFracGramRpow K r (iterFracOp S (1 + d) l hk hr hα y) ∈
        (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
      have hmap := (hfilter_has (1 + d) hk).map (iterFracGramRpow K r)
        (iterFracGramRpow K r).continuous
      have hhas1 : HasSum (fun j ↦
          (S.sv j ^ (2 * r) * (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j *
            ⟪S.leftVec j, y⟫_ℝ)) • S.rightVec j)
          (iterFracGramRpow K r (iterFracOp S (1 + d) l hk hr hα y)) := by
        refine hmap.congr_fun fun j ↦ ?_
        dsimp only [Function.comp_apply]
        rw [map_smul, iterFracGramRpow_apply_rightVec S (by linarith), smul_smul]
        congr 1; ring
      exact hasSum_smul_rightVec_mem_ker_orthogonal S _ hhas1
    have hlhs_orth : iterFracSourceOp K r y +
        (iterFracLHSOp K l r α - iterFracGramRpow K r) (iterFracOp S (1 + d) l hk hr hα y) ∈
          (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ :=
      Submodule.add_mem _ (iterFracSourceOp_mem_ker_orthogonal S hr1 y)
        (Submodule.sub_mem _
          (iterFracLHSOp_mem_ker_orthogonal S l r hα (hR_orth (1 + d) hk)) hgram_orth)
    refine eq_of_mem_ker_orthogonal_of_inner_rightVec_eq S hlhs_orth
      (iterFracLHSOp_mem_ker_orthogonal S l r hα (hR_orth (1 + (d + 1)) hm)) fun j ↦ ?_
    have hμ := S.sv_pos j
    have hμμ₁ := S.sv_le_zero j
    have hden_eq : (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r =
        (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r := by congr 1; ring
    have hden_ne : (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r ≠ 0 :=
      (Real.rpow_pos_of_pos (fracWeightedDenom_pos l hα hμ hμμ₁) _).ne'
    have hgram_inner : ⟪S.rightVec j, iterFracGramRpow K r (iterFracOp S (1 + d) l hk hr hα y)⟫_ℝ =
        S.sv j ^ (2 * r) * (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) *
          ⟪S.leftVec j, y⟫_ℝ := by
      calc ⟪S.rightVec j, iterFracGramRpow K r (iterFracOp S (1 + d) l hk hr hα y)⟫_ℝ
          = ⟪iterFracGramRpow K r (S.rightVec j), iterFracOp S (1 + d) l hk hr hα y⟫_ℝ := by
            nth_rw 1 [← (isSelfAdjoint_iterFracGramRpow K r).adjoint_eq]
            exact ContinuousLinearMap.adjoint_inner_right _ _ _
        _ = S.sv j ^ (2 * r) * ⟪S.rightVec j, iterFracOp S (1 + d) l hk hr hα y⟫_ℝ := by
            rw [iterFracGramRpow_apply_rightVec S (by linarith), inner_smul_left,
              RCLike.conj_to_real]
        _ = S.sv j ^ (2 * r) * (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) *
              ⟪S.leftVec j, y⟫_ℝ := by
            rw [iterFracOp_apply, inner_rightVec_filterOp, mul_assoc]
    rw [inner_add_right, sub_apply, inner_sub_right, inner_rightVec_iterFracSourceOp S hr1 y j,
      hCR_inner (1 + d) hk j, hgram_inner, hCR_inner (1 + (d + 1)) hm j, ← Nat.add_assoc,
      iterFracFilter_succ, fracWeightedFilter_def]
    have hq_cancel :
        (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
          (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r / S.sv j) =
            S.sv j ^ (2 * r - 1) := by
      rw [hden_eq, div_div, mul_comm _ (S.sv j), ← div_div, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hden_ne, Real.rpow_sub hμ, Real.rpow_one]
    have hq_mul :
        (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
          ((1 - iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j)) *
            (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r) / S.sv j) =
          ((S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r - S.sv j ^ (2 * r)) *
            (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) +
              (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
                (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r /
                  S.sv j) -
            (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
              (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) := by
      have h1 :
          (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
            ((1 - iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j)) *
              (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r) /
                S.sv j) =
            (1 - iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j)) *
              ((S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
                (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r /
                  S.sv j)) := by ring
      rw [h1, hq_cancel]
      have h2 : S.sv j ^ (2 * r) = S.sv j ^ (2 * r - 1) * S.sv j := by
        conv_rhs => rhs; rw [← Real.rpow_one (S.sv j)]
        rw [← Real.rpow_add hμ]; congr 1; ring
      rw [h2]
      field_simp [hμ.ne']
      ring
    calc S.sv j ^ (2 * r - 1) * ⟪S.leftVec j, y⟫_ℝ +
            ((S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
                (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) * ⟪S.leftVec j, y⟫_ℝ -
              S.sv j ^ (2 * r) *
                (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) * ⟪S.leftVec j, y⟫_ℝ)
        = (((S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r - S.sv j ^ (2 * r)) *
              (iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) / S.sv j) +
            (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
              (S.sv j ^ (2 * r) / (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r /
                S.sv j)) * ⟪S.leftVec j, y⟫_ℝ := by
          rw [hq_cancel]; ring
      _ = (S.sv j ^ 2 + α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l) ^ r *
            ((iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j) +
              (1 - iterFracFilter (S.sv 0) (1 + d) l r α (S.sv j)) *
                (S.sv j ^ (2 * r) /
                  (α * (1 - (S.sv j / S.sv 0) ^ 2) ^ l + S.sv j ^ 2) ^ r)) / S.sv j) *
              ⟪S.leftVec j, y⟫_ℝ := by
          rw [add_div, mul_add, hq_mul]; ring

end IteratedOperator

/-! ### Optimal Order of Iterated Fractional Weighted Tikhonov (Theorem 3.5) -/

section OptimalOrderTheorem35

/-- Condition (`\label{eq:B1}`) for `iterFracFilter` with `γ = 1 / 2` on `(0, α_max]`. -/
theorem iterFracFilter_B1 {μ₁ α_max α μ r : ℝ} (m l : ℕ) (hα_max : 0 < α_max)
    (hα : 0 < α) (hα_le : α ≤ α_max) (hμ : 0 < μ) (hμμ₁ : μ ≤ μ₁) (hr : 1 / 2 ≤ r) :
    |iterFracFilter μ₁ m l r α μ / μ| ≤
      (m : ℝ) * max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
        α ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hr_pos : 0 < r := by linarith
    have hq0 := iterFracFilter_nonneg m l hα hμ hμμ₁ hr_pos
    rw [abs_of_nonneg (div_nonneg hq0 hμ.le)]
    have hle := (iterFracFilter_sandwiched hm l hα hμ hμμ₁ hr_pos).2
    have hq_abs : |fracWeightedFilter μ₁ l r α μ / μ| =
        fracWeightedFilter μ₁ l r α μ / μ :=
      abs_of_nonneg (div_nonneg (fracWeightedFilter_nonneg l hα hμ hμμ₁) hμ.le)
    calc iterFracFilter μ₁ m l r α μ / μ
        ≤ ((m : ℝ) * fracWeightedFilter μ₁ l r α μ) / μ :=
          div_le_div_of_nonneg_right hle hμ.le
      _ = (m : ℝ) * |fracWeightedFilter μ₁ l r α μ / μ| := by
          rw [hq_abs, mul_div_assoc]
      _ ≤ (m : ℝ) * (max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
            α ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (fracWeightedFilter_B1 l hα_max hα hα_le hμ hμμ₁ hr) (Nat.cast_nonneg m)
      _ = (m : ℝ) * max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / μ₁) ((2 : ℝ) ^ ((l : ℝ) / 2)) *
            α ^ (-(1 / 2 : ℝ)) := by ring

/-- Condition (`\label{eq:B2}`) for `iterFracFilter` with `γ = 1 / 2` and `0 < σ ≤ 2 * m`
(proof of Theorem 3.5). -/
theorem iterFracFilter_B2 {μ₁ α μ r σ : ℝ} {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (hα : 0 < α) (hμ : 0 < μ) (hμμ₁ : μ ≤ μ₁) (hr : 0 < r)
    (hσ0 : 0 < σ) (hσ2m : σ ≤ 2 * (m : ℝ)) :
    |(1 - iterFracFilter μ₁ m l r α μ) * μ ^ σ| ≤
      (max 1 r) ^ m * α ^ ((1 / 2 : ℝ) * σ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq0 := iterFracFilter_nonneg m l hα hμ hμμ₁ hr
  have hq1 := iterFracFilter_le_one m l hα hμ hμμ₁ hr
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (Real.rpow_nonneg hμ.le _))]
  have hsub : 1 - iterFracFilter μ₁ m l r α μ = (1 - fracWeightedFilter μ₁ l r α μ) ^ m := by
    simp [iterFracFilter_def]
  have hμ_split : μ ^ σ = (μ ^ (σ / (m : ℝ))) ^ m := by
    rw [← Real.rpow_natCast (μ ^ (σ / (m : ℝ))) m, ← Real.rpow_mul hμ.le]
    congr 1
    exact (div_mul_cancel₀ σ hm_pos.ne').symm
  have hB2_step := fracWeightedFilter_B2 l hα hμ hμμ₁ hr
    (div_pos hσ0 hm_pos) ((div_le_iff₀ hm_pos).mpr hσ2m)
  have h1q1 := fracWeightedFilter_le_one l hα hμ hμμ₁ hr
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1q1) (Real.rpow_nonneg hμ.le _))] at hB2_step
  rw [hsub, hμ_split, ← mul_pow]
  calc ((1 - fracWeightedFilter μ₁ l r α μ) * μ ^ (σ / (m : ℝ))) ^ m
      ≤ (max 1 r * α ^ ((1 / 2 : ℝ) * (σ / (m : ℝ)))) ^ m :=
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h1q1) (Real.rpow_nonneg hμ.le _)) hB2_step m
    _ = (max 1 r) ^ m * (α ^ ((1 / 2 : ℝ) * (σ / (m : ℝ)))) ^ m := mul_pow _ _ m
    _ = (max 1 r) ^ m * α ^ ((1 / 2 : ℝ) * σ) := by
        congr 1
        rw [← Real.rpow_natCast (α ^ ((1 / 2 : ℝ) * (σ / (m : ℝ)))) m, ← Real.rpow_mul hα.le]
        congr 1
        field_simp [hm_pos.ne']

/-- **Theorem 3.5 (`\label{thm:lrrate}`, operator form)**:
for every `m ≥ 1`, `l ∈ ℕ`, `r ≥ 1 / 2`, `0 < σ ≤ 2 * m`, `E > 0`, and `c_hat > 0`, the iterated
fractional weighted Tikhonov operator `R_{\alpha, l}^{m, r}` with
`α(δ) = c_hat * (δ / E) ^ (2 / (σ + 1))` achieves optimal order
`O(δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)))` on `X_{σ, E}` for `0 < δ ≤ E * S.sv 0 ^ (σ + 1)`
(and in particular `O(δ ^ (2m / (2m + 1)))` at `σ = 2 * m, c_hat = 1`). -/
theorem isOptimalOrder_iterFracOp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    {r σ E c_hat : ℝ} (hr : 1 / 2 ≤ r) (hσ0 : 0 < σ) (hσ2m : σ ≤ 2 * (m : ℝ))
    (hE : 0 < E) (hchat : 0 < c_hat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ E * S.sv 0 ^ (σ + 1) →
      ∀ {x : X} {yδ : Y}, InSourceSet K σ E x → ‖K x - yδ‖ ≤ δ →
        have hα : 0 < c_hat * (δ / E) ^ (2 / (σ + 1)) :=
          mul_pos hchat (Real.rpow_pos_of_pos (div_pos hδ hE) _)
        ‖x - iterFracOp S m l hm hr hα yδ‖ ≤
          C * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
  have hr_pos : 0 < r := by linarith
  let α_max : ℝ := c_hat * S.sv 0 ^ 2
  have hα_max : 0 < α_max := mul_pos hchat (sq_pos_of_pos (S.sv_pos 0))
  let c : ℝ := (m : ℝ) *
    max (Real.sqrt 2 * α_max ^ (1 / 2 : ℝ) / S.sv 0) ((2 : ℝ) ^ ((l : ℝ) / 2))
  let c_σ : ℝ := (max 1 r) ^ m
  have hc_nonneg : 0 ≤ c := mul_nonneg (Nat.cast_nonneg m) (by positivity)
  have hcσ_nonneg : 0 ≤ c_σ := by positivity
  refine ⟨c * c_hat ^ (-(1 / 2 : ℝ)) + c_σ * c_hat ^ ((1 / 2 : ℝ) * σ),
    add_nonneg (mul_nonneg hc_nonneg (by positivity)) (mul_nonneg hcσ_nonneg (by positivity)), ?_⟩
  intro δ hδ hδ_le x yδ hx hnoise hα
  have hα_le : c_hat * (δ / E) ^ (2 / (σ + 1)) ≤ α_max := by
    have hdiv : δ / E ≤ S.sv 0 ^ (σ + 1) := by
      rw [div_le_iff₀ hE]
      calc δ ≤ E * S.sv 0 ^ (σ + 1) := hδ_le
        _ = S.sv 0 ^ (σ + 1) * E := mul_comm _ _
    have hrpow : (δ / E) ^ (2 / (σ + 1)) ≤ S.sv 0 ^ 2 := by
      calc (δ / E) ^ (2 / (σ + 1))
          ≤ (S.sv 0 ^ (σ + 1)) ^ (2 / (σ + 1)) :=
            Real.rpow_le_rpow (div_nonneg hδ.le hE.le) hdiv (by positivity)
        _ = S.sv 0 ^ ((σ + 1) * (2 / (σ + 1))) :=
            (Real.rpow_mul (S.sv_pos 0).le _ _).symm
        _ = S.sv 0 ^ (2 : ℝ) := by
            congr 1; field_simp [(by linarith : σ + 1 ≠ 0)]
        _ = S.sv 0 ^ 2 := Real.rpow_natCast _ 2
    exact mul_le_mul_of_nonneg_left hrpow hchat.le
  have herr := filterOp_error_le_of_bounds S (isFilterFunction_iterFracFilter S m l hm hr)
    hα hσ0 hE hc_nonneg hcσ_nonneg
    (fun j ↦ iterFracFilter_B1 m l hα_max hα hα_le (S.sv_pos j) (S.sv_le_zero j) hr)
    (fun j ↦ iterFracFilter_B2 hm l hα (S.sv_pos j) (S.sv_le_zero j) hr_pos hσ0 hσ2m)
    hx hnoise
  let α : ℝ := c_hat * (δ / E) ^ (2 / (σ + 1))
  have hα_eq : α = c_hat * (δ / E) ^ (1 / ((1 / 2 : ℝ) * (σ + 1))) := by
    dsimp only [α]; congr 2; field_simp
  have hterm1 : α ^ (-(1 / 2 : ℝ)) * δ =
      c_hat ^ (-(1 / 2 : ℝ)) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / ((1 / 2 : ℝ) * (σ + 1))) * (-(1 / 2 : ℝ)) = -(1 / (σ + 1)) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv (δ ^ _), ← Real.rpow_neg hE.le, neg_neg]
    have hδ1 : δ ^ (-(1 / (σ + 1))) * δ = δ ^ (σ / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]; congr 1; field_simp; ring
    calc c_hat ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / (σ + 1))) * E ^ (1 / (σ + 1))) * δ
        = c_hat ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / (σ + 1))) * δ) * E ^ (1 / (σ + 1)) := by ring
      _ = c_hat ^ (-(1 / 2 : ℝ)) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hδ1]
  have hterm2 : α ^ ((1 / 2 : ℝ) * σ) * E =
      c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / ((1 / 2 : ℝ) * (σ + 1))) * ((1 / 2 : ℝ) * σ) = σ / (σ + 1) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv (δ ^ _), ← Real.rpow_neg hE.le]
    have hE1 : E ^ (-(σ / (σ + 1))) * E = E ^ (1 / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one E]
      rw [← Real.rpow_add hE]; congr 1; field_simp; ring
    calc c_hat ^ ((1 / 2 : ℝ) * σ) * (δ ^ (σ / (σ + 1)) * E ^ (-(σ / (σ + 1)))) * E
        = c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * (E ^ (-(σ / (σ + 1))) * E) := by ring
      _ = c_hat ^ ((1 / 2 : ℝ) * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hE1]
  change ‖x - iterFracOp S m l hm hr hα yδ‖ ≤ c * α ^ (-(1 / 2 : ℝ)) * δ +
    c_σ * α ^ ((1 / 2 : ℝ) * σ) * E at herr
  calc ‖x - iterFracOp S m l hm hr hα yδ‖
      ≤ c * (α ^ (-(1 / 2 : ℝ)) * δ) + c_σ * (α ^ ((1 / 2 : ℝ) * σ) * E) := by linarith
    _ = (c * c_hat ^ (-(1 / 2 : ℝ)) + c_σ * c_hat ^ ((1 / 2 : ℝ) * σ)) *
          δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
        rw [hterm1, hterm2]; ring

/-- **Theorem 3.5 (`\label{thm:lrrate}`, iterate form)**:
for every `m ≥ 1`, `l ∈ ℕ`, `r ≥ 1`, `0 < σ ≤ 2 * m`, `E > 0`, and `c_hat > 0`, the `m`-th iterate
`x^{m, α(δ), δ}` of (`\label{eq:newiter}`) with `α(δ) = c_hat * (δ / E) ^ (2 / (σ + 1))` achieves
optimal order `O(δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)))` on `X_{σ, E}`. -/
theorem isOptimalOrder_iterFracIterate {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K : X →L[ℝ] Y} (S : SingularSystem K) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    {r σ E c_hat : ℝ} (hr1 : 1 ≤ r) (hσ0 : 0 < σ) (hσ2m : σ ≤ 2 * (m : ℝ))
    (hE : 0 < E) (hchat : 0 < c_hat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ E * S.sv 0 ^ (σ + 1) →
      ∀ {x : X} {yδ : Y}, InSourceSet K σ E x → ‖K x - yδ‖ ≤ δ →
        ‖x - iterFracIterate K l r (c_hat * (δ / E) ^ (2 / (σ + 1))) yδ m‖ ≤
          C * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
  have hr : 1 / 2 ≤ r := by linarith
  obtain ⟨C, hC, hmain⟩ := isOptimalOrder_iterFracOp S hm l hr hσ0 hσ2m hE hchat
  refine ⟨C, hC, fun {δ} hδ hδ_le {x yδ} hx hnoise ↦ ?_⟩
  have hα : 0 < c_hat * (δ / E) ^ (2 / (σ + 1)) :=
    mul_pos hchat (Real.rpow_pos_of_pos (div_pos hδ hE) _)
  rw [iterFracIterate_eq_iterFracOp S m l hm hr1 hα yδ]
  exact hmain hδ hδ_le hx hnoise

/-- **Source erratum counterexample to the misprinted exponent in Theorem 3.5**:
Theorem 3.5 (`\label{thm:lrrate}`) states `α = (δ / E) ^ (2 * m / (1 + σ))`, which misprints
`2 / (1 + σ)` with an extra factor of `m` in the numerator. On `l2InvSuccSingularSystem` with
`l = 0, r = 1, E = 1, σ = 2 * m` (`m ≥ 2`), taking `x = 0 ∈ X_{2m, 1}` and noise `y^δ = δ • y_j`
at index `j = ⌊δ ^ (-m / (2m + 1))⌋` with `α(δ) = (δ / 1) ^ (2 * m / (1 + 2 * m))` yields
`‖0 - x^{m, α(δ), δ}‖ ≥ (1 / 4) * δ ^ ((m + 1) / (2 * m + 1))` for all `0 < δ ≤ 1`,
failing the claimed `O(δ ^ (2 * m / (2 * m + 1)))` rate since `(m + 1) / (2m + 1) < 2m / (2m + 1)`
for all `m ≥ 2`. -/
theorem iterFrac_wrong_exponent_suboptimal {m : ℕ} (hm : 2 ≤ m) :
    let S := l2InvSuccSingularSystem
    let σ : ℝ := 2 * (m : ℝ)
    InSourceSet l2InvSuccOp σ 1 0 ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        let α_wrong : ℝ := (δ / 1) ^ ((2 * (m : ℝ)) / (1 + σ))
        ∃ j : ℕ,
          let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := δ • S.leftVec j
          ‖l2InvSuccOp 0 - yδ‖ ≤ δ ∧
            (1 / 4 : ℝ) * δ ^ (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) ≤
              ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2) - iterFracIterate l2InvSuccOp 0 1 α_wrong yδ m‖ := by
  intro S σ
  have hS_sv0 : S.sv 0 = 1 := by simp [S]
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  refine ⟨⟨0, by simp, by simp⟩, ?_⟩
  intro δ hδ hδ1 α_wrong
  have hα_pos : 0 < α_wrong := Real.rpow_pos_of_pos (div_pos hδ zero_lt_one) _
  set L : ℝ := δ ^ (-(m : ℝ) / (2 * (m : ℝ) + 1))
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by positivity))
  refine ⟨Nat.floor L, ?_⟩
  intro yδ
  have hnoise : ‖l2InvSuccOp 0 - yδ‖ ≤ δ := by
    dsimp only [yδ]
    rw [map_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
      S.orthonormal_left.1 _, mul_one]
  refine ⟨hnoise, ?_⟩
  set j : ℕ := Nat.floor L
  have hj_le : (j : ℝ) ≤ L := Nat.floor_le (by positivity)
  have hL_lt : L < (j : ℝ) + 1 := Nat.lt_floor_add_one L
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj1_le : (j : ℝ) + 1 ≤ 2 * L := by linarith
  have hS_svj : S.sv j = 1 / ((j : ℝ) + 1) := by simp [S]
  have hμj_ub : S.sv j ≤ δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) := by
    rw [hS_svj, div_le_iff₀ hj1_pos, mul_comm]
    calc (1 : ℝ)
        = L * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) := by
          dsimp only [L]
          rw [← Real.rpow_add hδ]
          have hexp : -(m : ℝ) / (2 * (m : ℝ) + 1) + (m : ℝ) / (2 * (m : ℝ) + 1) = 0 := by ring
          rw [hexp, Real.rpow_zero]
      _ ≤ ((j : ℝ) + 1) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hL_lt.le (by positivity)
  have hμj_lb : (1 / 2 : ℝ) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) ≤ S.sv j := by
    rw [hS_svj, le_div_iff₀ hj1_pos]
    calc (1 / 2 : ℝ) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) * ((j : ℝ) + 1)
        ≤ (1 / 2 : ℝ) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) * (2 * L) :=
          mul_le_mul_of_nonneg_left hj1_le (by positivity)
      _ = L * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) := by ring
      _ = 1 := by
          dsimp only [L]
          rw [← Real.rpow_add hδ]
          have hexp : -(m : ℝ) / (2 * (m : ℝ) + 1) + (m : ℝ) / (2 * (m : ℝ) + 1) = 0 := by ring
          rw [hexp, Real.rpow_zero]
  have hμj_sq_le : S.sv j ^ 2 ≤ α_wrong := by
    calc S.sv j ^ 2
        ≤ (δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1))) ^ 2 :=
          pow_le_pow_left₀ (S.sv_pos j).le hμj_ub 2
      _ = α_wrong := by
          dsimp only [α_wrong, σ]
          rw [div_one, ← Real.rpow_natCast (δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1))) 2,
            ← Real.rpow_mul hδ.le]
          congr 1; ring
  rw [iterFracIterate_eq_iterFracOp S m 0 hm1 le_rfl hα_pos yδ, iterFracOp_apply,
    zero_sub, norm_neg]
  have hy_eq : yδ = δ • S.leftVec j := rfl
  rw [hy_eq, map_smul, filterOp_apply_leftVec, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hδ, S.orthonormal_right.1 j, mul_one]
  have hq_nonneg : 0 ≤ iterFracFilter (S.sv 0) m 0 1 α_wrong (S.sv j) / S.sv j :=
    div_nonneg (iterFracFilter_nonneg m 0 hα_pos (S.sv_pos j) (S.sv_le_zero j) zero_lt_one)
      (S.sv_pos j).le
  rw [abs_of_nonneg hq_nonneg]
  have hq_lb : fracWeightedFilter (S.sv 0) 0 1 α_wrong (S.sv j) ≤
      iterFracFilter (S.sv 0) m 0 1 α_wrong (S.sv j) :=
    (iterFracFilter_sandwiched hm1 0 hα_pos (S.sv_pos j) (S.sv_le_zero j) zero_lt_one).1
  have hq1_eq : fracWeightedFilter (S.sv 0) 0 1 α_wrong (S.sv j) =
      S.sv j ^ 2 / (α_wrong + S.sv j ^ 2) := by
    rw [fracWeightedFilter_zero_one, tikhonovFilter_def]
  have hden_pos : 0 < α_wrong + S.sv j ^ 2 := by positivity
  calc (1 / 4 : ℝ) * δ ^ (((m : ℝ) + 1) / (2 * (m : ℝ) + 1))
      = ((1 / 2 : ℝ) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) / (2 * α_wrong)) * δ := by
        have hδ_split : δ ^ (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) =
            δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) * (δ / α_wrong) := by
          dsimp only [α_wrong, σ]
          rw [div_one]
          conv_rhs => rhs; lhs; rw [← Real.rpow_one δ]
          rw [← Real.rpow_sub hδ, ← Real.rpow_add hδ]
          congr 1
          field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
          ring
        rw [hδ_split]
        ring
    _ ≤ (S.sv j / (α_wrong + S.sv j ^ 2)) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ.le
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        calc (1 / 2 : ℝ) * δ ^ ((m : ℝ) / (2 * (m : ℝ) + 1)) * (α_wrong + S.sv j ^ 2)
            ≤ S.sv j * (α_wrong + S.sv j ^ 2) :=
              mul_le_mul_of_nonneg_right hμj_lb hden_pos.le
          _ ≤ S.sv j * (2 * α_wrong) :=
              mul_le_mul_of_nonneg_left (by linarith) (S.sv_pos j).le
    _ = (fracWeightedFilter (S.sv 0) 0 1 α_wrong (S.sv j) / S.sv j) * δ := by
        rw [hq1_eq, div_div, mul_comm (α_wrong + S.sv j ^ 2), ← div_div, sq,
          mul_div_cancel_right₀ _ (S.sv_pos j).ne']
    _ ≤ (iterFracFilter (S.sv 0) m 0 1 α_wrong (S.sv j) / S.sv j) * δ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_lb (S.sv_pos j).le) hδ.le
    _ = δ * (iterFracFilter (S.sv 0) m 0 1 α_wrong (S.sv j) / S.sv j) := mul_comm _ _

end OptimalOrderTheorem35

end Papers.arxiv_2504_00209
