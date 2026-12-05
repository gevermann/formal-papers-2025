/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.SpectralGapRates

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spectral-Gap Coercivity and KL Exponent $1/2$ for the Support-Restricted Objective

This module completes the variational-analytic proof of Theorem 5.6 (second part,
`\label{conv-who}`, `IP2025.tex`, lines 1534–1609):

1. **First-order differentiability of $\psi_{\Upsilon^*}$**: `hasFDerivAt_restrictedObjective` and
   `contDiffAt_one_restrictedObjective` on $\{\mathbf{w} : \forall r,\, \mathbf{D}_r \mathbf{w}
   \neq 0\}$.
2. **Uniform spectral-gap coercivity (`lines 1545–1582`)**:
   `exists_ball_spectral_gap_coercivity` proves that on a neighborhood $B(\mathbf{w}^*, r)$ of a
   stationary point $\mathbf{w}^*$ satisfying the spectral-gap inequality with slack
   $\varepsilon_2 > 0$, every element $M \in \partial_C \nabla \psi_{\Upsilon^*}(\mathbf{z})$
   satisfies $\langle M v, v \rangle \ge (\varepsilon_2 / 2) \|v\|^2$, yielding
   $(\varepsilon_2 / 2) \|\mathbf{w} - \mathbf{w}^*\| \le \|\nabla \psi_{\Upsilon^*}(\mathbf{w})\|$
   via the Clarke vector mean value theorem (`le_norm_sub_of_clarkeJacobian_sub`), together with the
   quadratic upper bound $\psi_{\Upsilon^*}(\mathbf{w}) - \psi_{\Upsilon^*}(\mathbf{w}^*) \le
   L_{\psi^*} \|\mathbf{w} - \mathbf{w}^*\|^2$ (`lines 1585–1600`).
3. **Kurdyka–Łojasiewicz exponent $\varrho = 1/2$ (`lines 1601–1608`)**:
   `satisfiesSubdiffKLOn_restrictedObjective_half` establishes
   `VariationalAnalysis.SatisfiesSubdiffKLOn` for $\psi_{\Upsilon^*}$ at $\mathbf{w}^*$ with
   desingularizing profile $\phi(t) = c_{\mathrm{KL}} t^{1/2}$ (`c_kl > 0`).

## Main declarations

* `Papers.«arxiv-2505.23273».hasFDerivAt_restrictedObjective`
* `Papers.«arxiv-2505.23273».contDiffAt_one_restrictedObjective`
* `Papers.«arxiv-2505.23273».exists_ball_spectral_gap_coercivity`
* `Papers.«arxiv-2505.23273».satisfiesSubdiffKLOn_restrictedObjective_half`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.3, lines 1534–1609):

* Lines 1545–1582: `exists_ball_spectral_gap_coercivity` (coercivity lower bound).
* Lines 1585–1600: `exists_ball_spectral_gap_coercivity` (quadratic upper bound).
* Lines 1601–1608: `satisfiesSubdiffKLOn_restrictedObjective_half`.
-/

public section

open Filter MeasureTheory Set VariationalAnalysis
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology Real

namespace Papers.arxiv_2505_23273

section SpectralGapKL

/-- Exact Fréchet derivative of `restrictedObjective α lam B b D` at any point where all blocks
`D r w ≠ 0`. -/
theorem hasFDerivAt_restrictedObjective {n m s q : ℕ} {α lam : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    HasFDerivAt (restrictedObjective α lam B b D)
      (innerSL ℝ (restrictedObjGrad α lam B b D w)) w := by
  have h1 := hasFDerivAt_restrictedLoss hα hB b w
  have h2 := (hasFDerivAt_restrictedReg D hw).const_mul lam
  refine (h1.add h2).congr_fderiv ?_
  ext v
  rw [restrictedObjGrad_def]
  simp

/-- `restrictedObjective α lam B b D` is $C^1$ at any point where all blocks `D r w ≠ 0`. -/
theorem contDiffAt_one_restrictedObjective {n m s q : ℕ} {α lam : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    ContDiffAt ℝ 1 (restrictedObjective α lam B b D) w :=
  (contDiff_one_restrictedLoss hα hB b).contDiffAt.add
    (contDiffAt_const.mul (contDiffAt_one_restrictedReg D hw))

private lemma isOpen_forall_ne_zero {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q))) :
    IsOpen {w : EuclideanSpace ℝ (Fin m) | ∀ r : Fin s, D r w ≠ 0} := by
  have heq : {w : EuclideanSpace ℝ (Fin m) | ∀ r : Fin s, D r w ≠ 0} =
      ⋂ r : Fin s, {w : EuclideanSpace ℝ (Fin m) | D r w ≠ 0} := by
    ext w
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun r ↦ isOpen_ne.preimage (D r).continuous

private lemma continuousAt_restrictedRegHessOp {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    ContinuousAt (restrictedRegHessOp D) w := by
  rw [show restrictedRegHessOp D = fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ r : Fin s,
        ((1 / (2 * ‖D r z‖ ^ ((3 : ℝ) / 2))) • ((D r).adjoint.comp (D r)) -
          (3 / (4 * ‖D r z‖ ^ ((7 : ℝ) / 2))) •
            ((D r).adjoint.comp
              ((ContinuousLinearMap.smulRight (innerSL ℝ (D r z)) (D r z)).comp (D r)))) from
    funext fun z ↦ restrictedRegHessOp_def D z]
  suffices hterm : ∀ r : Fin s, ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        (1 / (2 * ‖D r z‖ ^ ((3 : ℝ) / 2))) • ((D r).adjoint.comp (D r)) -
          (3 / (4 * ‖D r z‖ ^ ((7 : ℝ) / 2))) •
            ((D r).adjoint.comp
              ((ContinuousLinearMap.smulRight (innerSL ℝ (D r z)) (D r z)).comp (D r)))) w by
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  intro r
  have hnw_ne : ‖D r w‖ ≠ 0 := norm_ne_zero_iff.2 (hw r)
  have hpow3 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖ ^ ((3 : ℝ) / 2)) w :=
    ContinuousAt.comp (g := fun t : ℝ ↦ t ^ ((3 : ℝ) / 2))
      (f := fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖) (x := w)
      (Real.continuousAt_rpow_const ‖D r w‖ _ (Or.inl hnw_ne))
      (D r).continuous.norm.continuousAt
  have hpow7 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖ ^ ((7 : ℝ) / 2)) w :=
    ContinuousAt.comp (g := fun t : ℝ ↦ t ^ ((7 : ℝ) / 2))
      (f := fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖) (x := w)
      (Real.continuousAt_rpow_const ‖D r w‖ _ (Or.inl hnw_ne))
      (D r).continuous.norm.continuousAt
  have hd3_ne : 2 * ‖D r w‖ ^ ((3 : ℝ) / 2) ≠ 0 := by
    have : 0 < ‖D r w‖ := norm_pos_iff.2 (hw r)
    positivity
  have hd7_ne : 4 * ‖D r w‖ ^ ((7 : ℝ) / 2) ≠ 0 := by
    have : 0 < ‖D r w‖ := norm_pos_iff.2 (hw r)
    positivity
  have hc1 : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 / (2 * ‖D r z‖ ^ ((3 : ℝ) / 2))) w :=
    continuousAt_const.div (continuousAt_const.mul hpow3) hd3_ne
  have hc2 : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦ 3 / (4 * ‖D r z‖ ^ ((7 : ℝ) / 2))) w :=
    continuousAt_const.div (continuousAt_const.mul hpow7) hd7_ne
  have hop_cont : Continuous
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        (D r).adjoint.comp
          ((ContinuousLinearMap.smulRight (innerSL ℝ (D r z)) (D r z)).comp (D r))) := by
    let post : (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin m)) (D r).adjoint).comp
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin q))
          (EuclideanSpace ℝ (Fin q))).flip (D r))
    have hbil : Continuous (fun y : EuclideanSpace ℝ (Fin q) ↦
        ContinuousLinearMap.smulRight (innerSL ℝ y) y) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin q))).isBoundedBilinearMap.continuous.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact post.continuous.comp (hbil.comp (D r).continuous)
  exact (hc1.smul continuousAt_const).sub (hc2.smul hop_cont.continuousAt)

private lemma hasStrictFDerivAt_restrictedRegGrad {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    HasStrictFDerivAt (restrictedRegGrad D) (restrictedRegHessOp D w) w :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.mono ((isOpen_forall_ne_zero D).mem_nhds hw)
      fun _ hz ↦ hasFDerivAt_restrictedRegGrad D hz)
    (continuousAt_restrictedRegHessOp D hw)

private lemma isHermitian_restrictedSmoothHessBlock {n m : ℕ}
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (restrictedSmoothHessBlock n B b w i).IsHermitian := by
  ext r c
  have hsym : B i c r = B i r c := by simpa using congr_fun (congr_fun (hB i).eq r) c
  simp only [Matrix.conjTranspose_apply, star_trivial,
    restrictedSmoothHessBlock_apply, hsym]
  ring

/-- The sum of smooth Huber quadratic-form Hessian blocks is Hermitian. -/
lemma isHermitian_sum_restrictedSmoothHessBlock {n m : ℕ}
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (S : Finset (Fin n)) :
    (∑ i ∈ S, restrictedSmoothHessBlock n B b w i).IsHermitian := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (isHermitian_restrictedSmoothHessBlock hB b w a).add ih

private lemma minEigenvalue_mul_norm_le_opNorm {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin m)) :
    hA.minEigenvalue * ‖v‖ ^ 2 ≤ ‖(euclideanCLMToMatrix m m).symm A v‖ * ‖v‖ := by
  have h1 : hA.minEigenvalue * ‖v‖ ^ 2 ≤
      RCLike.re ⟪v, (euclideanCLMToMatrix m m).symm A v⟫_ℝ := by
    rw [euclideanCLMToMatrix_symm_eq_toEuclideanCLM]
    exact hA.minEigenvalue_mul_norm_sq_le_re_inner v
  have h2 : RCLike.re ⟪v, (euclideanCLMToMatrix m m).symm A v⟫_ℝ ≤
      ‖(euclideanCLMToMatrix m m).symm A v‖ * ‖v‖ :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
  exact h1.trans h2

private lemma continuous_restrictedSmoothHessBlock {n m : ℕ}
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ restrictedSmoothHessBlock n B b z i) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) :=
    (contDiff_quadForm_sub (B i) (b i)).continuous
  have hmulr : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) r) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hmulc : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) c) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  simp only [restrictedSmoothHessBlock_apply]
  fun_prop

/-- **Spectral-gap coercivity and quadratic growth on a ball around `w_star`**
(`IP2025.tex`, lines 1545–1600): if `w_star` is a stationary point of `restrictedObjective` with
non-degenerate blocks `D r w_star ≠ 0` and satisfies the spectral-gap inequality with slack
`ε₂ > 0`, then on an open ball `Metric.ball w_star r_ball` around `w_star`:
1. `(ε₂ / 2) * ‖w - w_star‖ ≤ ‖restrictedObjGrad α lam B b D w‖`, and
2. `restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star ≤
    L_grad * ‖w - w_star‖ ^ 2`. -/
theorem exists_ball_spectral_gap_coercivity {n m s q : ℕ} [Nonempty (Fin m)]
    {α lam ε₁ ε₂ c_block M_reg : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hε₁_pos : 0 < ε₁) (_hε₁_lt : ε₁ < α) (hε₂ : 0 < ε₂)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (horth_cross : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ∀ (y₁ y₂ : EuclideanSpace ℝ (Fin q)),
      ⟪(D r₁).adjoint y₁, (D r₂).adjoint y₂⟫_ℝ = 0)
    (hiso : ∀ r : Fin s, ∀ y : EuclideanSpace ℝ (Fin q), ‖(D r).adjoint y‖ = ‖y‖)
    (hsum_sq : ∀ v : EuclideanSpace ℝ (Fin m), ∑ r : Fin s, ‖D r v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hc_pos : 0 < c_block)
    (hblock : ∀ (_r : Fin s) (y z : EuclideanSpace ℝ (Fin q)), y ≠ 0 →
      ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ≤ c_block * ‖z‖)
    {w_star : EuclideanSpace ℝ (Fin m)} (hw_star : ∀ r, D r w_star ≠ 0)
    (hgrad_zero : restrictedObjGrad α lam B b D w_star = 0)
    (hM_nn : 0 ≤ M_reg) (hM_reg : ∀ r : Fin s, ‖D r w_star‖ ^ (-(3 : ℝ) / 2) ≤ M_reg)
    (hgap :
      let Γ₁ := Finset.univ.filter fun i : Fin n ↦
        |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁
      let Γ₂ := Finset.univ.filter fun i : Fin n ↦
        abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - α) < ε₁
      (isHermitian_sum_restrictedSmoothHessBlock hB b w_star Γ₁).minEigenvalue ≥
        ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ +
          ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ +
          lam * ((c_block / 2) * M_reg) + ε₂) :
    ∃ (r_ball L_grad : ℝ), 0 < r_ball ∧ 0 < L_grad ∧
      ∀ w ∈ Metric.ball w_star r_ball,
        (∀ r, D r w ≠ 0) ∧
        (ε₂ / 2) * ‖w - w_star‖ ≤ ‖restrictedObjGrad α lam B b D w‖ ∧
        restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star ≤
          L_grad * ‖w - w_star‖ ^ 2 := by
  classical
  let Γ₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁
  let Γ₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - α) < ε₁
  let Γ₃ : Finset (Fin n) := Finset.univ \ (Γ₁ ∪ Γ₂)
  have hΓ₁_disj_Γ₂ : Disjoint Γ₁ Γ₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 : |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁ := (Finset.mem_filter.1 hi₁).2
    have h2 : abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - α) < ε₁ :=
      (Finset.mem_filter.1 hi₂).2
    linarith [(abs_lt.1 h2).1]
  have hΓ₂_union_Γ₃ : Γ₂ ∪ Γ₃ = Finset.univ \ Γ₁ := by
    ext i
    simp only [Γ₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (h2 | ⟨h1, _⟩)
      · exact fun h1 ↦ Finset.disjoint_left.1 hΓ₁_disj_Γ₂ h1 h2
      · exact h1
    · intro h1
      by_cases h2 : i ∈ Γ₂
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
  have hΓ₂_disj_Γ₃ : Disjoint Γ₂ Γ₃ := by
    rw [Finset.disjoint_left]
    intro i hi₂ hi₃
    exact (Finset.mem_sdiff.1 hi₃).2 (Finset.mem_union_right _ hi₂)
  have huniv_part : ∀ (f : Fin n → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      ∑ i : Fin n, f i = (∑ i ∈ Γ₁, f i) + (∑ i ∈ Γ₂, f i) + (∑ i ∈ Γ₃, f i) := fun f ↦ by
    have h1 : ∑ i : Fin n, f i = (∑ i ∈ Γ₁, f i) + ∑ i ∈ Finset.univ \ Γ₁, f i :=
      (Finset.sum_sdiff (Finset.subset_univ Γ₁)).symm.trans (add_comm _ _)
    rw [h1, ← hΓ₂_union_Γ₃, Finset.sum_union hΓ₂_disj_Γ₃, add_assoc]
  let H₁_star : Matrix (Fin m) (Fin m) ℝ := ∑ i ∈ Γ₁, restrictedSmoothHessBlock n B b w_star i
  let hH₁_herm : H₁_star.IsHermitian := isHermitian_sum_restrictedSmoothHessBlock hB b w_star Γ₁
  let A_star : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (euclideanCLMToMatrix m m).symm H₁_star
  let δ_star : ℝ :=
    ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ +
      ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ +
      lam * ((c_block / 2) * M_reg) + ε₂ / 2
  have hgap' : hH₁_herm.minEigenvalue ≥
      ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ +
        ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ +
        lam * ((c_block / 2) * M_reg) + ε₂ := hgap
  have hμ_sub_δ : ε₂ / 2 ≤ hH₁_herm.minEigenvalue - δ_star := by
    dsimp only [δ_star]
    linarith
  have hev_ne : ∀ᶠ z in 𝓝 w_star, ∀ r : Fin s, D r z ≠ 0 :=
    (isOpen_forall_ne_zero D).mem_nhds hw_star
  have hev_Γ₁ : ∀ᶠ z in 𝓝 w_star, ∀ i ∈ Γ₁, |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| < α := by
    have hi : ∀ i ∈ Γ₁, ∀ᶠ z in 𝓝 w_star, |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| < α := fun i hi ↦ by
      have hle : |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁ := (Finset.mem_filter.1 hi).2
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin m) | |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| < α} :=
        isOpen_lt (contDiff_quadForm_sub (B i) (b i)).continuous.abs continuous_const
      refine hopen.mem_nhds ?_
      dsimp only [Set.mem_ofPred_eq]
      linarith
    exact Filter.eventually_all_finset Γ₁ |>.2 hi
  have hev_Γ₃ : ∀ᶠ z in 𝓝 w_star, ∀ i ∈ Γ₃, α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := by
    have hi : ∀ i ∈ Γ₃, ∀ᶠ z in 𝓝 w_star, α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := fun i hi ↦ by
      have hnot : i ∉ Γ₁ ∪ Γ₂ := (Finset.mem_sdiff.1 hi).2
      have hnot₁ : ¬ (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁) := by
        intro hle
        exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hle⟩))
      have hnot₂ : ¬ (abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - α) < ε₁) := by
        intro hlt
        exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩))
      rw [not_le] at hnot₁
      rw [not_lt, le_abs] at hnot₂
      have hgt : α < |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| := by
        rcases hnot₂ with hge | hle <;> linarith
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin m) | α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i|} :=
        isOpen_lt continuous_const (contDiff_quadForm_sub (B i) (b i)).continuous.abs
      exact hopen.mem_nhds hgt
    exact Filter.eventually_all_finset Γ₃ |>.2 hi
  have hev_H₁ : ∀ᶠ z in 𝓝 w_star,
      ‖(∑ i ∈ Γ₁, restrictedSmoothHessBlock n B b z i) - H₁_star‖ ≤ ε₂ / 6 := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ i ∈ Γ₁, restrictedSmoothHessBlock n B b z i) := by
      induction Γ₁ using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_restrictedSmoothHessBlock B b a).add ih
    have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin m) ↦
        ‖(∑ i ∈ Γ₁, restrictedSmoothHessBlock n B b z i) - H₁_star‖) (𝓝 w_star) (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]
      exact hc.tendsto w_star
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₂ / 6))).mono fun _ h ↦ h.le
  have hev_Γ₂ : ∀ᶠ z in 𝓝 w_star,
      ∀ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b z i - restrictedSmoothHessBlock n B b w_star i‖ ≤
        ε₂ / (6 * (n + 1 : ℝ)) := by
    have hi : ∀ i ∈ Γ₂, ∀ᶠ z in 𝓝 w_star,
        ‖restrictedSmoothHessBlock n B b z i - restrictedSmoothHessBlock n B b w_star i‖ ≤
          ε₂ / (6 * (n + 1 : ℝ)) := fun i _ ↦ by
      have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin m) ↦
          ‖restrictedSmoothHessBlock n B b z i - restrictedSmoothHessBlock n B b w_star i‖)
          (𝓝 w_star) (𝓝 0) := by
        rw [← tendsto_iff_norm_sub_tendsto_zero]
        exact (continuous_restrictedSmoothHessBlock B b i).tendsto w_star
      exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₂ / (6 * (n + 1 : ℝ))))).mono
        fun _ h ↦ h.le
    exact Filter.eventually_all_finset Γ₂ |>.2 hi
  have hev_reg : ∀ᶠ z in 𝓝 w_star,
      lam * ‖restrictedRegHessOp D z‖ ≤ lam * ((c_block / 2) * M_reg) + ε₂ / 6 := by
    have hop_w := opNorm_restrictedRegHessOp_le D horth_cross hiso hsum_sq hc_pos hblock
      hw_star hM_nn hM_reg
    have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin m) ↦ lam * ‖restrictedRegHessOp D z‖)
        (𝓝 w_star) (𝓝 (lam * ‖restrictedRegHessOp D w_star‖)) :=
      tendsto_const_nhds.mul (continuousAt_restrictedRegHessOp D hw_star).norm.tendsto
    have hlt : lam * ‖restrictedRegHessOp D w_star‖ < lam * ((c_block / 2) * M_reg) + ε₂ / 6 := by
      have : lam * ‖restrictedRegHessOp D w_star‖ ≤ lam * ((c_block / 2) * M_reg) :=
        mul_le_mul_of_nonneg_left hop_w hlam.le
      linarith
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  obtain ⟨r_ball, hr_pos, hball⟩ := Metric.mem_nhds_iff.1
    (hev_ne.and (hev_Γ₁.and (hev_Γ₃.and (hev_H₁.and (hev_Γ₂.and hev_reg)))))
  have hdev_ball : ∀ z ∈ Metric.ball w_star r_ball,
      ∀ M ∈ clarkeJacobian (restrictedObjGrad α lam B b D) z, ‖M - A_star‖ ≤ δ_star := by
    intro z hz M hM
    obtain ⟨hz_ne, hz_Γ₁, hz_Γ₃, hz_H₁, hz_Γ₂, hz_reg⟩ := hball hz
    let G : Option (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
      | some i => restrictedLossGradAtom α B b i
      | none => fun y ↦ lam • restrictedRegGrad D y
    have hsumG : (fun y ↦ ∑ o : Option (Fin n), G o y) = restrictedObjGrad α lam B b D := by
      funext y
      rw [Fintype.sum_option, add_comm, restrictedObjGrad_def, restrictedLossGrad_def]
      ext k
      simp only [G, restrictedLossGradAtom_def, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply, Finset.smul_sum, smul_eq_mul]
    have hG_lip : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), LocallyLipschitzAt (G o) z := by
      intro o _
      cases o with
      | some i => exact locallyLipschitzAt_restrictedLossGradAtom hα b i z
      | none =>
        exact ((hasStrictFDerivAt_restrictedRegGrad D hz_ne).const_smul lam).locallyLipschitzAt
    rw [← hsumG] at hM
    obtain ⟨Ms, hMs_mem, hMs_eq⟩ := exists_sum_mem_clarkeJacobian_eq Finset.univ hG_lip hM
    have hMs_none : Ms none = lam • restrictedRegHessOp D z := by
      have hst : HasStrictFDerivAt (G none) (lam • restrictedRegHessOp D z) z :=
        (hasStrictFDerivAt_restrictedRegGrad D hz_ne).const_smul lam
      have hsing := hst.clarkeJacobian_eq_singleton
      have hm := hMs_mem none (Finset.mem_univ none)
      rw [hsing, mem_singleton_iff] at hm
      exact hm
    have hM_decomp : M = (∑ i : Fin n, Ms (some i)) + lam • restrictedRegHessOp D z := by
      rw [hMs_eq, Fintype.sum_option, add_comm, hMs_none]
    have hΓ₁_bound : ‖(∑ i ∈ Γ₁, Ms (some i)) - A_star‖ ≤ ε₂ / 6 := by
      have hsum_eq : ∑ i ∈ Γ₁, Ms (some i) =
          (euclideanCLMToMatrix m m).symm (∑ i ∈ Γ₁, restrictedSmoothHessBlock n B b z i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (clarkeJacobian_restrictedLossGradAtom_subset hα hB b i z
          (hMs_mem (some i) (Finset.mem_univ _))).2.1 (hz_Γ₁ i hi)
      rw [hsum_eq]
      dsimp only [A_star]
      rw [← map_sub, norm_euclideanCLMToMatrix_symm]
      exact hz_H₁
    have hΓ₂_bound : ‖∑ i ∈ Γ₂, Ms (some i)‖ ≤
        ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ +
          ∑ i ∈ Γ₂, (2 * α / (n : ℝ)) * ‖B i‖ + ε₂ / 6 := by
      have hterm : ∀ i ∈ Γ₂, ‖Ms (some i)‖ ≤
          ‖restrictedSmoothHessBlock n B b w_star i‖ + (2 * α / (n : ℝ)) * ‖B i‖ +
            ε₂ / (6 * (n + 1 : ℝ)) := fun i hi ↦ by
        obtain ⟨⟨κ, hκ, hκ_eq⟩, _, _⟩ := clarkeJacobian_restrictedLossGradAtom_subset hα hB b i z
          (hMs_mem (some i) (Finset.mem_univ _))
        have hκ0 : 0 ≤ κ := hκ.1
        have hκ1 : 0 ≤ 1 - κ := sub_nonneg.2 hκ.2
        have hOut_le : ‖restrictedOutlierHessBlock n α B b z i‖ ≤ (2 * α / (n : ℝ)) * ‖B i‖ := by
          rw [restrictedOutlierHessBlock_def, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity)]
          calc (2 / (n : ℝ)) * |huberScoreDeriv α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i)| * ‖B i‖
              ≤ (2 / (n : ℝ)) * α * ‖B i‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (abs_huberScoreDeriv_le hα.le _) (by positivity))
                  (norm_nonneg _)
            _ = (2 * α / (n : ℝ)) * ‖B i‖ := by ring
        have hSm_le : ‖restrictedSmoothHessBlock n B b z i‖ ≤
            ‖restrictedSmoothHessBlock n B b w_star i‖ + ε₂ / (6 * (n + 1 : ℝ)) := by
          have htri := norm_sub_norm_le (restrictedSmoothHessBlock n B b z i)
            (restrictedSmoothHessBlock n B b w_star i)
          linarith [hz_Γ₂ i hi]
        rw [hκ_eq]
        calc ‖(1 - κ) • (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b z i) +
              κ • (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b z i)‖
            ≤ ‖(1 - κ) • (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b z i)‖ +
              ‖κ • (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b z i)‖ :=
              norm_add_le _ _
          _ = (1 - κ) * ‖restrictedOutlierHessBlock n α B b z i‖ +
              κ * ‖restrictedSmoothHessBlock n B b z i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hκ1, Real.norm_of_nonneg hκ0,
                norm_euclideanCLMToMatrix_symm, norm_euclideanCLMToMatrix_symm]
          _ ≤ 1 * ((2 * α / (n : ℝ)) * ‖B i‖) +
              1 * (‖restrictedSmoothHessBlock n B b w_star i‖ + ε₂ / (6 * (n + 1 : ℝ))) :=
              add_le_add
                (mul_le_mul (by linarith) hOut_le (norm_nonneg _) zero_le_one)
                (mul_le_mul hκ.2 hSm_le (norm_nonneg _) zero_le_one)
          _ = ‖restrictedSmoothHessBlock n B b w_star i‖ + (2 * α / (n : ℝ)) * ‖B i‖ +
                ε₂ / (6 * (n + 1 : ℝ)) := by ring
      calc ‖∑ i ∈ Γ₂, Ms (some i)‖ ≤ ∑ i ∈ Γ₂, ‖Ms (some i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Γ₂, (‖restrictedSmoothHessBlock n B b w_star i‖ +
              (2 * α / (n : ℝ)) * ‖B i‖ + ε₂ / (6 * (n + 1 : ℝ))) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖) +
              (∑ i ∈ Γ₂, (2 * α / (n : ℝ)) * ‖B i‖) +
              (Γ₂.card : ℝ) * (ε₂ / (6 * (n + 1 : ℝ))) := by
              simp [Finset.sum_add_distrib, add_assoc]
        _ ≤ (∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖) +
              (∑ i ∈ Γ₂, (2 * α / (n : ℝ)) * ‖B i‖) + ε₂ / 6 := by
              have hcard : (Γ₂.card : ℝ) ≤ (n + 1 : ℝ) := by
                have hc : Γ₂.card ≤ n := by simpa using Γ₂.card_le_univ
                exact_mod_cast Nat.le_succ_of_le hc
              have hfrac : (Γ₂.card : ℝ) * (ε₂ / (6 * (n + 1 : ℝ))) ≤ ε₂ / 6 := by
                have h1 : (Γ₂.card : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 hcard
                have h2 : ((Γ₂.card : ℝ) / (n + 1 : ℝ)) * (ε₂ / 6) ≤ 1 * (ε₂ / 6) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
                have h3 : (Γ₂.card : ℝ) * (ε₂ / (6 * (n + 1 : ℝ))) =
                    ((Γ₂.card : ℝ) / (n + 1 : ℝ)) * (ε₂ / 6) := by
                  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv,
                    mul_comm (6 : ℝ)⁻¹]
                  ring
                linarith
              linarith
    have hΓ₃_bound : ‖∑ i ∈ Γ₃, Ms (some i)‖ ≤ ∑ i ∈ Γ₃, (2 * α / (n : ℝ)) * ‖B i‖ := by
      calc ‖∑ i ∈ Γ₃, Ms (some i)‖ ≤ ∑ i ∈ Γ₃, ‖Ms (some i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Γ₃, (2 * α / (n : ℝ)) * ‖B i‖ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [(clarkeJacobian_restrictedLossGradAtom_subset hα hB b i z
              (hMs_mem (some i) (Finset.mem_univ _))).2.2 (hz_Γ₃ i hi),
              norm_euclideanCLMToMatrix_symm, restrictedOutlierHessBlock_def,
              norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            calc (2 / (n : ℝ)) * |huberScoreDeriv α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i)| * ‖B i‖
                ≤ (2 / (n : ℝ)) * α * ‖B i‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (abs_huberScoreDeriv_le hα.le _) (by positivity))
                    (norm_nonneg _)
              _ = (2 * α / (n : ℝ)) * ‖B i‖ := by ring
    have hout_sum :
        (∑ i ∈ Γ₂, (2 * α / (n : ℝ)) * ‖B i‖) + (∑ i ∈ Γ₃, (2 * α / (n : ℝ)) * ‖B i‖) =
          ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ := by
      rw [← Finset.sum_union hΓ₂_disj_Γ₃, hΓ₂_union_Γ₃]
    have hreg_norm : ‖lam • restrictedRegHessOp D z‖ ≤ lam * ((c_block / 2) * M_reg) + ε₂ / 6 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      exact hz_reg
    have hsplit_M : M - A_star =
        ((∑ i ∈ Γ₁, Ms (some i)) - A_star) + (∑ i ∈ Γ₂, Ms (some i)) +
          (∑ i ∈ Γ₃, Ms (some i)) + lam • restrictedRegHessOp D z := by
      rw [hM_decomp, huniv_part (fun i ↦ Ms (some i))]
      abel
    rw [hsplit_M]
    calc ‖((∑ i ∈ Γ₁, Ms (some i)) - A_star) + (∑ i ∈ Γ₂, Ms (some i)) +
            (∑ i ∈ Γ₃, Ms (some i)) + lam • restrictedRegHessOp D z‖
        ≤ ‖((∑ i ∈ Γ₁, Ms (some i)) - A_star) + (∑ i ∈ Γ₂, Ms (some i)) +
              (∑ i ∈ Γ₃, Ms (some i))‖ + ‖lam • restrictedRegHessOp D z‖ := norm_add_le _ _
      _ ≤ ‖((∑ i ∈ Γ₁, Ms (some i)) - A_star) + (∑ i ∈ Γ₂, Ms (some i))‖ +
            ‖∑ i ∈ Γ₃, Ms (some i)‖ + ‖lam • restrictedRegHessOp D z‖ := by
            linarith [norm_add_le (((∑ i ∈ Γ₁, Ms (some i)) - A_star) + (∑ i ∈ Γ₂, Ms (some i)))
              (∑ i ∈ Γ₃, Ms (some i))]
      _ ≤ ‖(∑ i ∈ Γ₁, Ms (some i)) - A_star‖ + ‖∑ i ∈ Γ₂, Ms (some i)‖ +
            ‖∑ i ∈ Γ₃, Ms (some i)‖ + ‖lam • restrictedRegHessOp D z‖ := by
            linarith [norm_add_le ((∑ i ∈ Γ₁, Ms (some i)) - A_star) (∑ i ∈ Γ₂, Ms (some i))]
      _ ≤ (ε₂ / 6) +
            ((∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖) +
              (∑ i ∈ Γ₂, (2 * α / (n : ℝ)) * ‖B i‖) + ε₂ / 6) +
            (∑ i ∈ Γ₃, (2 * α / (n : ℝ)) * ‖B i‖) +
            (lam * ((c_block / 2) * M_reg) + ε₂ / 6) := by linarith
      _ = δ_star := by
            dsimp only [δ_star]
            linarith [hout_sum]
  have hG_ball_lip : ∀ z ∈ Metric.ball w_star r_ball,
      LocallyLipschitzAt (restrictedObjGrad α lam B b D) z := by
    intro z hz
    obtain ⟨hz_ne, _, _, _, _, _⟩ := hball hz
    have h1 : LocallyLipschitzAt (restrictedLossGrad α B b) z := by
      have hfin := LocallyLipschitzAt.finset_sum Finset.univ
        (fun i _ ↦ locallyLipschitzAt_restrictedLossGradAtom (B := B) hα b i z)
      have hfn : (fun y ↦ ∑ i : Fin n, restrictedLossGradAtom α B b i y) =
          restrictedLossGrad α B b := by
        funext y
        rw [restrictedLossGrad_def]
        simp only [restrictedLossGradAtom_def, Finset.smul_sum]
      rwa [hfn] at hfin
    have h2 : LocallyLipschitzAt (fun y ↦ lam • restrictedRegGrad D y) z :=
      ((hasStrictFDerivAt_restrictedRegGrad D hz_ne).const_smul lam).locallyLipschitzAt
    exact h1.add h2
  have hA_lb : ∀ v : EuclideanSpace ℝ (Fin m), hH₁_herm.minEigenvalue * ‖v‖ ≤ ‖A_star v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hsq := minEigenvalue_mul_norm_le_opNorm hH₁_herm v
      nlinarith
  let L_grad : ℝ := ‖A_star‖ + δ_star + 1
  have hL_pos : 0 < L_grad := by
    have hnn1 : 0 ≤ ‖A_star‖ := norm_nonneg _
    have hnn2 : 0 ≤ δ_star := by
      have h1 : 0 ≤ ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have h3 : 0 ≤ lam * ((c_block / 2) * M_reg) := by positivity
      dsimp only [δ_star]
      positivity
    dsimp only [L_grad]
    linarith
  refine ⟨r_ball, L_grad, hr_pos, hL_pos, fun w hw ↦ ?_⟩
  obtain ⟨hw_ne, _, _, _, _, _⟩ := hball hw
  have hseg_sub : segment ℝ w_star w ⊆ Metric.ball w_star r_ball :=
    (convex_ball w_star r_ball).segment_subset (Metric.mem_ball_self hr_pos) hw
  have hcoerc : (ε₂ / 2) * ‖w - w_star‖ ≤ ‖restrictedObjGrad α lam B b D w‖ := by
    have hlb := le_norm_sub_of_clarkeJacobian_sub (x := w_star) (y := w)
      (fun z hz ↦ hG_ball_lip z (hseg_sub hz))
      hA_lb
      (fun z hz M hM ↦ hdev_ball z (hseg_sub hz) M hM)
    rw [hgrad_zero, sub_zero] at hlb
    exact (mul_le_mul_of_nonneg_right hμ_sub_δ (norm_nonneg _)).trans hlb
  have hquad : restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star ≤
      L_grad * ‖w - w_star‖ ^ 2 := by
    have hderiv_seg : ∀ z ∈ segment ℝ w_star w,
        HasFDerivWithinAt (restrictedObjective α lam B b D)
          (innerSL ℝ (restrictedObjGrad α lam B b D z)) (segment ℝ w_star w) z := by
      intro z hz
      obtain ⟨hz_ne, _, _, _, _, _⟩ := hball (hseg_sub hz)
      exact (hasFDerivAt_restrictedObjective hα hB b D hz_ne).hasFDerivWithinAt
    have hnorm_seg : ∀ z ∈ segment ℝ w_star w,
        ‖innerSL ℝ (restrictedObjGrad α lam B b D z)‖ ≤ L_grad * ‖w - w_star‖ := by
      intro z hz
      rw [innerSL_apply_norm]
      have hseg_z : segment ℝ w_star z ⊆ Metric.ball w_star r_ball :=
        (convex_ball w_star r_ball).segment_subset (Metric.mem_ball_self hr_pos) (hseg_sub hz)
      have hbd := norm_sub_le_of_clarkeJacobian (x := w_star) (y := z) (r := L_grad)
        (fun u hu ↦ hG_ball_lip u (hseg_z hu))
        (fun u hu M hM ↦ by
          have hdev := hdev_ball u (hseg_z hu) M hM
          have htri : ‖M‖ ≤ ‖A_star‖ + ‖M - A_star‖ := by
            calc ‖M‖ = ‖A_star + (M - A_star)‖ := by abel_nf
              _ ≤ ‖A_star‖ + ‖M - A_star‖ := norm_add_le _ _
          have hL_eq : L_grad = ‖A_star‖ + δ_star + 1 := rfl
          linarith)
      rw [hgrad_zero, sub_zero] at hbd
      have hz_sub : ‖z - w_star‖ ≤ ‖w - w_star‖ := by
        rw [segment_eq_image] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        have heq : (1 - t) • w_star + t • w - w_star = t • (w - w_star) := by module
        rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact hbd.trans (mul_le_mul_of_nonneg_left hz_sub hL_pos.le)
    have hlip := (convex_segment w_star w).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv_seg hnorm_seg (left_mem_segment ℝ w_star w) (right_mem_segment ℝ w_star w)
    calc restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star
        ≤ ‖restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star‖ :=
          Real.le_norm_self _
      _ ≤ (L_grad * ‖w - w_star‖) * ‖w - w_star‖ := hlip
      _ = L_grad * ‖w - w_star‖ ^ 2 := by ring
  exact ⟨hw_ne, hcoerc, hquad⟩

/-- **Kurdyka–Łojasiewicz property with exponent $\varrho = 1/2$ for `restrictedObjective`**
(`IP2025.tex`, lines 1601–1608): under the spectral-gap inequality at a stationary point
`w_star` (`∀ r, D r w_star ≠ 0`), there exist an open ball `U ∈ 𝓝 w_star` and a constant
`c_kl > 0` such that `restrictedObjective α lam B b D` satisfies `SatisfiesSubdiffKLOn` on `U`
at level `restrictedObjective α lam B b D w_star` with desingularizing function
`φ(t) = c_kl * t ^ (1 - 1/2)`. -/
theorem satisfiesSubdiffKLOn_restrictedObjective_half {n m s q : ℕ} [Nonempty (Fin m)]
    {α lam ε₁ ε₂ c_block M_reg : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hε₁_pos : 0 < ε₁) (hε₁_lt : ε₁ < α) (hε₂ : 0 < ε₂)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (horth_cross : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ∀ (y₁ y₂ : EuclideanSpace ℝ (Fin q)),
      ⟪(D r₁).adjoint y₁, (D r₂).adjoint y₂⟫_ℝ = 0)
    (hiso : ∀ r : Fin s, ∀ y : EuclideanSpace ℝ (Fin q), ‖(D r).adjoint y‖ = ‖y‖)
    (hsum_sq : ∀ v : EuclideanSpace ℝ (Fin m), ∑ r : Fin s, ‖D r v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hc_pos : 0 < c_block)
    (hblock : ∀ (_r : Fin s) (y z : EuclideanSpace ℝ (Fin q)), y ≠ 0 →
      ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ≤ c_block * ‖z‖)
    {w_star : EuclideanSpace ℝ (Fin m)} (hw_star : ∀ r, D r w_star ≠ 0)
    (hgrad_zero : restrictedObjGrad α lam B b D w_star = 0)
    (hM_nn : 0 ≤ M_reg) (hM_reg : ∀ r : Fin s, ‖D r w_star‖ ^ (-(3 : ℝ) / 2) ≤ M_reg)
    (hgap :
      let Γ₁ := Finset.univ.filter fun i : Fin n ↦
        |w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| ≤ α - ε₁
      let Γ₂ := Finset.univ.filter fun i : Fin n ↦
        abs (|w_star.ofLp ⬝ᵥ (B i *ᵥ w_star.ofLp) - b i| - α) < ε₁
      (isHermitian_sum_restrictedSmoothHessBlock hB b w_star Γ₁).minEigenvalue ≥
        ∑ i ∈ Γ₂, ‖restrictedSmoothHessBlock n B b w_star i‖ +
          ∑ i ∈ Finset.univ \ Γ₁, (2 * α / (n : ℝ)) * ‖B i‖ +
          lam * ((c_block / 2) * M_reg) + ε₂) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m))) (c_kl : ℝ),
      U ∈ 𝓝 w_star ∧ 0 < c_kl ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn
        (fun z ↦ (restrictedObjective α lam B b D z : EReal))
        U (restrictedObjective α lam B b D w_star) 1
        (fun t ↦ c_kl * t ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ))) := by
  obtain ⟨r_ball, L_grad, hr_pos, hL_pos, hball⟩ := exists_ball_spectral_gap_coercivity
    hα hlam hε₁_pos hε₁_lt hε₂ hB b D horth_cross hiso hsum_sq hc_pos hblock
    hw_star hgrad_zero hM_nn hM_reg hgap
  let c_kl : ℝ := (4 * Real.sqrt L_grad) / ε₂
  have hc_pos' : 0 < c_kl := by positivity
  refine ⟨Metric.ball w_star r_ball, c_kl, Metric.ball_mem_nhds w_star hr_pos, hc_pos', ?_⟩
  have hprof_eq : Set.EqOn
      (fun t : ℝ ↦ c_kl * t ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ)))
      (TauCeti.lojasiewiczProfile (c_kl / 2) ((1 : ℝ) / 2))
      (Set.Ico 0 1) := fun t ht ↦ by
    rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg (by norm_num) ht.1]
    have hexp : ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ)) = (1 : ℝ) - (1 : ℝ) / 2 := by norm_num
    rw [hexp]
    ring
  have hraw := (TauCeti.isDesingularizingOn_iff).1
    (TauCeti.isDesingularizingOn_lojasiewiczProfile zero_lt_one (by positivity : 0 < c_kl / 2)
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 : ℝ) / 2 < 1)⟩)
  have hdesing : TauCeti.IsDesingularizingOn 1
      (fun t : ℝ ↦ c_kl * t ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ))) := by
    rw [TauCeti.isDesingularizingOn_iff]
    refine ⟨hraw.1, ?_, hraw.2.2.1.congr hprof_eq, hraw.2.2.2.1.congr hprof_eq.symm, fun r hr ↦ ?_⟩
    · have h0 := hprof_eq ⟨le_rfl, zero_lt_one⟩
      dsimp only at h0
      rw [h0]
      exact hraw.2.1
    · have hev : (fun t : ℝ ↦ c_kl * t ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ))) =ᶠ[𝓝 r]
          TauCeti.lojasiewiczProfile (c_kl / 2) ((1 : ℝ) / 2) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦
          hprof_eq ⟨ht.1.le, ht.2⟩
      obtain ⟨hd_raw, hderiv_pos⟩ := hraw.2.2.2.2 r hr
      exact ⟨hd_raw.congr_of_eventuallyEq hev, hev.deriv_eq ▸ hderiv_pos⟩
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine ⟨hdesing, fun w hw _ _ hval ξ hξ ↦ ?_⟩
  simp only [EReal.toReal_coe] at hval
  obtain ⟨hw_ne, hcoerc, hquad⟩ := hball w hw
  have hcd : ContDiffAt ℝ 1 (restrictedObjective α lam B b D) w :=
    contDiffAt_one_restrictedObjective hα hB b D hw_ne
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
    mem_singleton_iff] at hξ
  rw [hξ, (hasFDerivAt_restrictedObjective hα hB b D hw_ne).fderiv, innerSL_apply_norm]
  set t : ℝ := restrictedObjective α lam B b D w - restrictedObjective α lam B b D w_star
  have ht_pos : 0 < t := sub_pos.2 hval.1
  have hderiv : deriv (fun s : ℝ ↦ c_kl * s ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ))) t =
      c_kl * (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ c_kl * s ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ)))
        (c_kl * ((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))) t := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul c_kl).congr_deriv ?_
      have hexp : ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
      have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, hsub]
    rw [hd.deriv]
    ring
  simp only [EReal.toReal_coe]
  rw [hderiv]
  have hw_ne_star : w ≠ w_star := by
    intro heq
    dsimp only [t] at ht_pos
    rw [heq, sub_self] at ht_pos
    exact lt_irrefl 0 ht_pos
  have hnorm_pos : 0 < ‖w - w_star‖ := norm_pos_iff.2 (sub_ne_zero.2 hw_ne_star)
  have ht_le : t ≤ L_grad * ‖w - w_star‖ ^ 2 := hquad
  have hsqrt_le : Real.sqrt t ≤ Real.sqrt L_grad * ‖w - w_star‖ := by
    calc Real.sqrt t ≤ Real.sqrt (L_grad * ‖w - w_star‖ ^ 2) := Real.sqrt_le_sqrt ht_le
      _ = Real.sqrt L_grad * Real.sqrt (‖w - w_star‖ ^ 2) := Real.sqrt_mul hL_pos.le _
      _ = Real.sqrt L_grad * ‖w - w_star‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hrpow_ge : (Real.sqrt L_grad * ‖w - w_star‖)⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
    have hneg : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
      rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
    rw [hneg]
    exact inv_anti₀ (Real.sqrt_pos.2 ht_pos) hsqrt_le
  have hcoef_nn : 0 ≤ c_kl * (1 / 2 : ℝ) := by positivity
  calc 1 = (c_kl * (1 / 2 : ℝ) * (Real.sqrt L_grad * ‖w - w_star‖)⁻¹) *
          ((ε₂ / 2) * ‖w - w_star‖) := by
        dsimp only [c_kl]
        have hsqL_ne : Real.sqrt L_grad ≠ 0 := (Real.sqrt_pos.2 hL_pos).ne'
        field_simp [hsqL_ne, hnorm_pos.ne', hε₂.ne']
        norm_num
    _ ≤ (c_kl * (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * ((ε₂ / 2) * ‖w - w_star‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge hcoef_nn) (by positivity)
    _ ≤ (c_kl * (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * ‖restrictedObjGrad α lam B b D w‖ :=
        mul_le_mul_of_nonneg_left hcoerc
          (mul_nonneg hcoef_nn (Real.rpow_nonneg ht_pos.le _))

end SpectralGapKL

end Papers.arxiv_2505_23273
