module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.StoppingRenewal
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.EqualControls
public import Papers.arxiv_2512_10919.StochasticLocal
public import Papers.arxiv_2512_10919.StochasticPreliminaries
public import Papers.arxiv_2512_10919.VariableControlStability

import Mathlib.Tactic.FinCases

/-!
# Stochastic Equal-Control Local Stabilization via Diagonalization

Section 5.4 (stochastic part) of Braverman and Rodkina, *Global stabilization of the planar
Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.eigenvectorMatrix`,
  `RickerParams.eigenvectorEquiv`: invertible matrix of column eigenvectors of the uncontrolled
  Jacobian $J_{0, 0}$ and the induced linear equivalence on `Fin 2 → ℝ`.
* `RickerParams.conjCLM_eigenvectorEquiv_symm_pbcJacobian`: simultaneous diagonalization
  $P^{-1} J_{\kappa, \kappa} P = \mathrm{diag}(\kappa + (1 - \kappa)\lambda_{\min},
  \kappa + (1 - \kappa)\lambda_{\max})$ for all equal controls $\kappa \in \mathbb{R}$.
* `RickerParams.expect_old_eq`, `RickerParams.expect_old_iff`: equivalence between the two forms
  of the stochastic equal-control spectral condition `\label{expect_old}`.
* `RickerParams.thm_locKolm_equalControls`,
  `RickerParams.thm_locKolm_equalControls_of_neg_one_lt_lambdaMax`: local exponential
  stabilization with arbitrary probability close to `1` after an almost-surely finite stopping
  time under diagonal log-eigenvalue contraction (and in particular from `\label{expect_old}`
  alone whenever `-1 < P.lambdaMax`).

## Source correspondence

Corresponds to Section 5.4 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`.

Note: As illustrated in Example 6.2 at $\alpha = \beta = 1/4$ and
$\ell = 0.225$, condition `\label{expect_old}` ($\mathbb{E} \ln |\mu_1| < 0$) can hold even
when the operator norm $\max(|\mu_1|, |\mu_2|)$ fails $\mathbb{E} \ln \|P^{-1} J P\| < 0$.
`RickerParams.thm_locKolm_equalControls` avoids that artifact by estimating the diagonal linear
propagators $\prod \mu_1$ and $\prod \mu_2$ coordinatewise in the Duhamel expansion.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section DiagonalizationAndExpectOld

namespace RickerParams

variable (P : RickerParams)

/-- Matrix $M_{\mathrm{eig}}$ whose columns are right eigenvectors of `P.pbcJacobian 0 0` for
`P.lambdaMin` and `P.lambdaMax`. -/
noncomputable def eigenvectorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => P.a * P.p
    | 0, 1 => P.a * P.p
    | 1, 0 => 1 - P.p - P.lambdaMin
    | 1, 1 => 1 - P.p - P.lambdaMax

/-- Definitional equation for `RickerParams.eigenvectorMatrix`. -/
theorem eigenvectorMatrix_def :
    P.eigenvectorMatrix = Matrix.of fun (i j : Fin 2) ↦ match i, j with
      | 0, 0 => P.a * P.p
      | 0, 1 => P.a * P.p
      | 1, 0 => 1 - P.p - P.lambdaMin
      | 1, 1 => 1 - P.p - P.lambdaMax := by rfl

@[simp] theorem eigenvectorMatrix_zero_zero : P.eigenvectorMatrix 0 0 = P.a * P.p := by rfl
@[simp] theorem eigenvectorMatrix_zero_one : P.eigenvectorMatrix 0 1 = P.a * P.p := by rfl
@[simp] theorem eigenvectorMatrix_one_zero :
    P.eigenvectorMatrix 1 0 = 1 - P.p - P.lambdaMin := by rfl
@[simp] theorem eigenvectorMatrix_one_one :
    P.eigenvectorMatrix 1 1 = 1 - P.p - P.lambdaMax := by rfl

/-- Explicit determinant `P.a * P.p * (P.lambdaMin - P.lambdaMax) < 0` of
`RickerParams.eigenvectorMatrix`. -/
theorem eigenvectorMatrix_det :
    P.eigenvectorMatrix.det = P.a * P.p * (P.lambdaMin - P.lambdaMax) := by
  rw [Matrix.det_fin_two]; simp only [eigenvectorMatrix_zero_zero, eigenvectorMatrix_zero_one,
    eigenvectorMatrix_one_zero, eigenvectorMatrix_one_one]; ring

/-- Strict negativity and nonvanishing of `(P.eigenvectorMatrix).det`. -/
theorem eigenvectorMatrix_det_neg : P.eigenvectorMatrix.det < 0 := by
  rw [P.eigenvectorMatrix_det]
  exact mul_neg_of_pos_of_neg (mul_pos P.a_pos P.p_pos) (sub_neg.mpr P.lambdaMin_lt_lambdaMax)

/-- Nonvanishing of `(P.eigenvectorMatrix).det`. -/
theorem eigenvectorMatrix_det_ne_zero : P.eigenvectorMatrix.det ≠ 0 :=
  P.eigenvectorMatrix_det_neg.ne

/-- Explicit inverse matrix of `RickerParams.eigenvectorMatrix`. -/
noncomputable def eigenvectorMatrixInv : Matrix (Fin 2) (Fin 2) ℝ :=
  (P.eigenvectorMatrix.det)⁻¹ • Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => 1 - P.p - P.lambdaMax
    | 0, 1 => -(P.a * P.p)
    | 1, 0 => -(1 - P.p - P.lambdaMin)
    | 1, 1 => P.a * P.p

private lemma eigenvectorMatrixInv_mul : P.eigenvectorMatrixInv * P.eigenvectorMatrix = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => 1 - P.p - P.lambdaMax
    | 0, 1 => -(P.a * P.p)
    | 1, 0 => -(1 - P.p - P.lambdaMin)
    | 1, 1 => P.a * P.p
  have hmul : A * P.eigenvectorMatrix =
      P.eigenvectorMatrix.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [P.eigenvectorMatrix_det]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, eigenvectorMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  change (P.eigenvectorMatrix.det⁻¹ • A) * P.eigenvectorMatrix = 1
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ P.eigenvectorMatrix_det_ne_zero, one_smul]

private lemma mul_eigenvectorMatrixInv : P.eigenvectorMatrix * P.eigenvectorMatrixInv = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => 1 - P.p - P.lambdaMax
    | 0, 1 => -(P.a * P.p)
    | 1, 0 => -(1 - P.p - P.lambdaMin)
    | 1, 1 => P.a * P.p
  have hmul : P.eigenvectorMatrix * A =
      P.eigenvectorMatrix.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [P.eigenvectorMatrix_det]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, eigenvectorMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  change P.eigenvectorMatrix * (P.eigenvectorMatrix.det⁻¹ • A) = 1
  rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ P.eigenvectorMatrix_det_ne_zero, one_smul]

/-- Invertible linear equivalence `w ↦ P.eigenvectorMatrix *ᵥ w` mapping eigenvector
coordinates to standard coordinates. -/
noncomputable def eigenvectorEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun w ↦ P.eigenvectorMatrix *ᵥ w
  invFun := fun v ↦ P.eigenvectorMatrixInv *ᵥ v
  map_add' := Matrix.mulVec_add P.eigenvectorMatrix
  map_smul' := Matrix.mulVec_smul P.eigenvectorMatrix
  left_inv := fun w ↦ by
    dsimp only; rw [Matrix.mulVec_mulVec, P.eigenvectorMatrixInv_mul, Matrix.one_mulVec]
  right_inv := fun v ↦ by
    dsimp only; rw [Matrix.mulVec_mulVec, P.mul_eigenvectorMatrixInv, Matrix.one_mulVec]

/-- Forward action of `RickerParams.eigenvectorEquiv`. -/
theorem eigenvectorEquiv_apply (w : Fin 2 → ℝ) :
    P.eigenvectorEquiv w = P.eigenvectorMatrix *ᵥ w := by rfl

/-- Inverse action of `RickerParams.eigenvectorEquiv`. -/
theorem eigenvectorEquiv_symm_apply (v : Fin 2 → ℝ) :
    P.eigenvectorEquiv.symm v = P.eigenvectorMatrixInv *ᵥ v := by rfl

private lemma charpoly_lambdaMin :
    P.lambdaMin ^ 2 - (2 - P.p - P.q) * P.lambdaMin +
      (1 - P.p - P.q + P.p * P.q * (1 - P.a * P.b)) = 0 := by
  have hΔ : 0 ≤ (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by
    have := P.a_pos; have := P.b_pos; have := P.p_pos; have := P.q_pos; positivity
  have h2 : 2 * P.lambdaMin - (2 - P.p - P.q) =
      -√((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) := by
    rw [lambdaMin_def]; ring
  have hsq : (2 * P.lambdaMin - (2 - P.p - P.q)) ^ 2 =
      (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by
    rw [h2, neg_sq, Real.sq_sqrt hΔ]
  linarith [show 4 * (P.lambdaMin ^ 2 - (2 - P.p - P.q) * P.lambdaMin +
    (1 - P.p - P.q + P.p * P.q * (1 - P.a * P.b))) =
    (2 * P.lambdaMin - (2 - P.p - P.q)) ^ 2 -
      ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) by ring]

private lemma charpoly_lambdaMax :
    P.lambdaMax ^ 2 - (2 - P.p - P.q) * P.lambdaMax +
      (1 - P.p - P.q + P.p * P.q * (1 - P.a * P.b)) = 0 := by
  have hΔ : 0 ≤ (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by
    have := P.a_pos; have := P.b_pos; have := P.p_pos; have := P.q_pos; positivity
  have h2 : 2 * P.lambdaMax - (2 - P.p - P.q) =
      √((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) := by
    rw [lambdaMax_def]; ring
  have hsq : (2 * P.lambdaMax - (2 - P.p - P.q)) ^ 2 =
      (P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q := by
    rw [h2, Real.sq_sqrt hΔ]
  linarith [show 4 * (P.lambdaMax ^ 2 - (2 - P.p - P.q) * P.lambdaMax +
    (1 - P.p - P.q + P.p * P.q * (1 - P.a * P.b))) =
    (2 * P.lambdaMax - (2 - P.p - P.q)) ^ 2 -
      ((P.p - P.q) ^ 2 + 4 * P.a * P.b * P.p * P.q) by ring]

private lemma pbcJacobian_zero_mul_eigenvectorMatrix :
    P.pbcJacobian 0 0 * P.eigenvectorMatrix =
      P.eigenvectorMatrix * Matrix.diagonal ![P.lambdaMin, P.lambdaMax] := by
  have hmin := P.charpoly_lambdaMin
  have hmax := P.charpoly_lambdaMax
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, pAlpha_def]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, pAlpha_def]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, qBeta_def]; linear_combination hmin
  · simp [Matrix.mul_apply, Fin.sum_univ_two, qBeta_def]; linear_combination hmax

/-- Simultaneous diagonalization `P⁻¹ J_{κ, κ} P = diag(κ + (1 - κ) λ_min, κ + (1 - κ) λ_max)`
for any equal control `κ : ℝ`. -/
theorem eigenvectorMatrixInv_mul_pbcJacobian_diag_mul_eigenvectorMatrix (κ : ℝ) :
    P.eigenvectorMatrixInv * P.pbcJacobian κ κ * P.eigenvectorMatrix =
      Matrix.diagonal ![κ + (1 - κ) * P.lambdaMin, κ + (1 - κ) * P.lambdaMax] := by
  have hJ : P.pbcJacobian κ κ =
      (1 - κ) • P.pbcJacobian 0 0 + κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pAlpha_def, qBeta_def] <;> ring
  rw [hJ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, P.pbcJacobian_zero_mul_eigenvectorMatrix,
    ← Matrix.mul_assoc, P.eigenvectorMatrixInv_mul, Matrix.one_mul, Matrix.mul_one,
    P.eigenvectorMatrixInv_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Coordinatewise action of `conjCLM P.eigenvectorEquiv.symm (P.pbcJacobian κ κ)`. -/
theorem conjCLM_eigenvectorEquiv_symm_pbcJacobian (κ : ℝ) (w : Fin 2 → ℝ) :
    conjCLM P.eigenvectorEquiv.symm (P.pbcJacobian κ κ) w =
      ![(κ + (1 - κ) * P.lambdaMin) * w 0, (κ + (1 - κ) * P.lambdaMax) * w 1] := by
  have hw : w = P.eigenvectorEquiv.symm (P.eigenvectorEquiv w) :=
    (P.eigenvectorEquiv.left_inv w).symm
  nth_rw 1 [hw]
  rw [conjCLM_apply]
  simp only [eigenvectorEquiv_symm_apply, eigenvectorEquiv_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, P.eigenvectorMatrixInv_mul_pbcJacobian_diag_mul_eigenvectorMatrix κ]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Algebraic identity equating the two integral expressions for the expected log-modulus of the
smaller eigenvalue branch under equal stochastically perturbed controls. -/
theorem expect_old_eq {Ω : Type*} [MeasurableSpace Ω] (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (μ : Measure Ω) :
    ∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ =
      ∫ ω, Real.log |α + (1 - α) * P.lambdaMin + l * ξ 0 ω * (1 - P.lambdaMin)| ∂μ := by
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact congrArg (fun t ↦ Real.log |t|) (by ring)

/-- Equivalence between the two forms of the negative expected log-eigenvalue condition for equal
stochastically perturbed controls. -/
theorem expect_old_iff {Ω : Type*} [MeasurableSpace Ω] (α l : ℝ) (ξ : ℕ → Ω → ℝ)
    (μ : Measure Ω) :
    ∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ < 0 ↔
      ∫ ω, Real.log |α + (1 - α) * P.lambdaMin + l * ξ 0 ω * (1 - P.lambdaMin)| ∂μ < 0 := by
  rw [P.expect_old_eq]

end RickerParams

end DiagonalizationAndExpectOld

section DiagonalDuhamelDecay

private lemma cor_Kolm1_range_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {υ : ℕ → Ω → ℝ} (hυ : IsIIDSample υ ν μ) (hint : Integrable (υ 0) μ)
    {γ ε : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ (N : ℕ) (Ωγ : Set Ω), 1 ≤ N ∧ MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
      ∀ ω ∈ Ωγ, ∀ r ≥ N,
        (∫ x, υ 0 x ∂μ - ε) * r < ∑ k ∈ Finset.range r, υ k ω ∧
          ∑ k ∈ Finset.range r, υ k ω < (∫ x, υ 0 x ∂μ + ε) * r := by
  have := hυ.isProbabilityMeasure_left
  let m : ℝ := ∫ x, υ 0 x ∂μ
  let avg : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, υ k ω) / n
  let E : ℕ → Set Ω := fun M ↦ ⋂ n ≥ M, {ω | |avg n ω - m| ≤ ε / 2}
  have hE : ∀ M, MeasurableSet (E M) := fun M ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (((Finset.measurable_sum _ fun k _ ↦
        hυ.measurable k).div_const _).sub measurable_const)) measurable_const
  have htend : Tendsto (fun M : ℕ ↦ μ (E M)) atTop (𝓝 1) := by
    have hae := lem_Kolm hint (fun _ _ hij ↦ hυ.iIndepFun.indepFun hij)
      (fun i ↦ hυ.identDistrib i 0)
    have hsub : {ω | Tendsto (fun n ↦ avg n ω) atTop (𝓝 m)} ⊆ ⋃ M : ℕ, E M := fun ω hω ↦ by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
      exact mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun n hn ↦ (hM n hn).le⟩
    rw [← (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE)).mp
      (measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hae))]
    exact tendsto_measure_iUnion_atTop fun _ _ hM _ hω ↦
      mem_iInter₂.mpr fun n hn ↦ mem_iInter₂.mp hω n (hM.trans hn)
  obtain ⟨N, hN_ge, hN_lt⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 htend).1
    (ENNReal.ofReal (1 - γ)) (ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1])))).exists
  refine ⟨N, E N, hN_ge, hE N, hN_lt, fun ω hω r hr ↦ ?_⟩
  have hbd := abs_le.mp (by simpa only [Set.mem_ofPred_eq, avg] using mem_iInter₂.mp hω r hr)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hN_ge.trans hr)
  have h1 : (m - ε / 2) * r ≤ ∑ k ∈ Finset.range r, υ k ω :=
    (le_div_iff₀ hr_pos).mp (by linarith [hbd.1])
  have h2 : ∑ k ∈ Finset.range r, υ k ω ≤ (m + ε / 2) * r :=
    (div_le_iff₀ hr_pos).mp (by linarith [hbd.2])
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def diagLinProd (μ₁ μ₂ : ℕ → ℝ) (a : ℕ) :
    ℕ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  | 0 => ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  | b + 1 =>
    if a ≤ b then
      (Matrix.mulVecLin (Matrix.diagonal ![μ₁ b, μ₂ b])).toContinuousLinearMap.comp
        (diagLinProd μ₁ μ₂ a b)
    else ContinuousLinearMap.id ℝ (Fin 2 → ℝ)

private lemma diagLinProd_eq_id_of_le (μ₁ μ₂ : ℕ → ℝ) {a b : ℕ} (h : b ≤ a) :
    diagLinProd μ₁ μ₂ a b = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  cases b with
  | zero => rfl
  | succ b => simp [diagLinProd, show ¬ (a ≤ b) by omega]

private lemma diagLinProd_succ_of_le (μ₁ μ₂ : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    diagLinProd μ₁ μ₂ a (b + 1) =
      (Matrix.mulVecLin (Matrix.diagonal ![μ₁ b, μ₂ b])).toContinuousLinearMap.comp
        (diagLinProd μ₁ μ₂ a b) := by
  change (if a ≤ b then _ else _) = _; split_ifs; rfl

private lemma diagLinProd_succ_of_gt (μ₁ μ₂ : ℕ → ℝ) {a b : ℕ} (h : b < a) :
    diagLinProd μ₁ μ₂ a (b + 1) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  change (if a ≤ b then _ else _) = _
  split_ifs with h'
  · exact absurd h (not_lt_of_ge h')
  · rfl

private lemma diagLinProd_comp (μ₁ μ₂ : ℕ → ℝ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (diagLinProd μ₁ μ₂ c b).comp (diagLinProd μ₁ μ₂ a c) = diagLinProd μ₁ μ₂ a b := by
  induction b with
  | zero =>
    obtain rfl : c = 0 := Nat.eq_zero_of_le_zero hcb
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hac
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · rw [diagLinProd_eq_id_of_le μ₁ μ₂ le_rfl, ContinuousLinearMap.id_comp]
    · have hcb' : c ≤ b := Nat.lt_succ_iff.mp hlt
      rw [diagLinProd_succ_of_le μ₁ μ₂ hcb', diagLinProd_succ_of_le μ₁ μ₂ (hac.trans hcb'),
        ContinuousLinearMap.comp_assoc, ih hcb']

private lemma diagLinProd_apply (μ₁ μ₂ : ℕ → ℝ) (a b : ℕ) (w : Fin 2 → ℝ) (i : Fin 2) :
    diagLinProd μ₁ μ₂ a b w i =
      (∏ m ∈ Finset.Ico a b, if i = 0 then μ₁ m else μ₂ m) * w i := by
  induction b with
  | zero => simp [diagLinProd]
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hico : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [diagLinProd_succ_of_le μ₁ μ₂ hab, ContinuousLinearMap.comp_apply, hico,
        Finset.prod_insert Finset.right_notMem_Ico]
      change (Matrix.diagonal ![μ₁ b, μ₂ b] *ᵥ diagLinProd μ₁ μ₂ a b w) i = _
      rw [Matrix.mulVec_diagonal, ih]
      fin_cases i <;> simp <;> ring
    · rw [diagLinProd_succ_of_gt μ₁ μ₂ (not_le.mp hab),
        Finset.Ico_eq_empty_of_le (by omega : b + 1 ≤ a), Finset.prod_empty, one_mul]
      rfl

private lemma norm_diagLinProd_le (μ₁ μ₂ : ℕ → ℝ) (a b : ℕ) :
    ‖diagLinProd μ₁ μ₂ a b‖ ≤
      max (∏ m ∈ Finset.Ico a b, |μ₁ m|) (∏ m ∈ Finset.Ico a b, |μ₂ m|) := by
  have hmax_nn :
      0 ≤ max (∏ m ∈ Finset.Ico a b, |μ₁ m|) (∏ m ∈ Finset.Ico a b, |μ₂ m|) :=
    le_max_of_le_left (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hmax_nn fun w ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hmax_nn (norm_nonneg w))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, diagLinProd_apply, abs_mul, Finset.abs_prod]
  have hwi : |w i| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
  have hpi : ∏ m ∈ Finset.Ico a b, |if i = 0 then μ₁ m else μ₂ m| ≤
      max (∏ m ∈ Finset.Ico a b, |μ₁ m|) (∏ m ∈ Finset.Ico a b, |μ₂ m|) := by
    fin_cases i <;> simp
  exact mul_le_mul hpi hwi (abs_nonneg _) hmax_nn

private lemma diag_duhamel_formula (μ₁ μ₂ : ℕ → ℝ) (Z R : ℕ → Fin 2 → ℝ)
    (hstep : ∀ n : ℕ, Z (n + 1) =
      (Matrix.mulVecLin (Matrix.diagonal ![μ₁ n, μ₂ n])).toContinuousLinearMap (Z n) + R n)
    (n : ℕ) :
    Z n = diagLinProd μ₁ μ₂ 0 n (Z 0) +
      ∑ m ∈ Finset.range n, diagLinProd μ₁ μ₂ (m + 1) n (R m) := by
  induction n with
  | zero => simp [diagLinProd]
  | succ n ih =>
    rw [hstep n, ih, map_add, map_sum]
    have h0 :
        (Matrix.mulVecLin (Matrix.diagonal ![μ₁ n, μ₂ n])).toContinuousLinearMap
          (diagLinProd μ₁ μ₂ 0 n (Z 0)) = diagLinProd μ₁ μ₂ 0 (n + 1) (Z 0) := by
      rw [diagLinProd_succ_of_le μ₁ μ₂ (Nat.zero_le n)]; rfl
    have hsum :
        ∑ m ∈ Finset.range n,
          (Matrix.mulVecLin (Matrix.diagonal ![μ₁ n, μ₂ n])).toContinuousLinearMap
            (diagLinProd μ₁ μ₂ (m + 1) n (R m)) =
          ∑ m ∈ Finset.range n, diagLinProd μ₁ μ₂ (m + 1) (n + 1) (R m) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [diagLinProd_succ_of_le μ₁ μ₂ (Finset.mem_range.mp hm)]; rfl
    have hlast : diagLinProd μ₁ μ₂ (n + 1) (n + 1) (R n) = R n := by
      rw [diagLinProd_eq_id_of_le μ₁ μ₂ le_rfl]; rfl
    rw [h0, hsum, Finset.sum_range_succ, hlast]; abel

private lemma abs_le_exp_log_abs (x : ℝ) : |x| ≤ Real.exp (Real.log |x|) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (Real.exp_log (abs_pos.mpr hx)).symm.le

private lemma prod_abs_le_exp_sum {ι : Type*} (I : Finset ι) (f s : ι → ℝ)
    (hf : ∀ m ∈ I, |f m| ≤ Real.exp (s m)) :
    ∏ m ∈ I, |f m| ≤ Real.exp (∑ m ∈ I, s m) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    exact mul_le_mul (hf a (Finset.mem_insert_self a I))
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.exp_pos _).le

private lemma prod_abs_le_const_pow {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ m ∈ I, |f m| ≤ C) :
    ∏ m ∈ I, |f m| ≤ C ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a I))
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hC

namespace RickerParams

variable (P : RickerParams)

private lemma exists_exp_decay_of_diag_log_bounds {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {N : ℕ} (hN : 1 ≤ N) {Jmax : ℝ} (hJmax : 1 ≤ Jmax) :
    let μ_rate := min 1 (min ν₁ ν₂ / 4)
    let ε := μ_rate / 4
    ∃ δ > 0, ∃ η > 0, ∀ (α_s s₁ s₂ : ℕ → ℝ),
      (∀ m, |1 - α_s (m + 1)| ≤ 1) →
      (∀ m, |α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMin| ≤ Jmax) →
      (∀ m, |α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMax| ≤ Jmax) →
      (∀ m, |α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMin| ≤ Real.exp (s₁ m)) →
      (∀ m, |α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMax| ≤ Real.exp (s₂ m)) →
      (∀ r ≥ N, (-ν₁ - ε) * r < ∑ m ∈ Finset.range r, s₁ m ∧
        ∑ m ∈ Finset.range r, s₁ m < (-ν₁ + ε) * r) →
      (∀ r ≥ N, (-ν₂ - ε) * r < ∑ m ∈ Finset.range r, s₂ m ∧
        ∑ m ∈ Finset.range r, s₂ m < (-ν₂ + ε) * r) →
      ∀ u₀ : Fin 2 → ℝ, ‖P.eigenvectorEquiv.symm (u₀ - P.equilibrium)‖ < δ → ∀ n : ℕ,
        ‖P.eigenvectorEquiv.symm (P.varTrajectory α_s α_s u₀ n - P.equilibrium)‖ ≤
          η * Real.exp (-μ_rate * n) := by
  intro μ_rate ε
  let e₀ := P.eigenvectorEquiv.symm
  have hμ_pos : 0 < μ_rate := lt_min one_pos (by linarith [lt_min hν₁ hν₂])
  have h4μ₁ : 4 * μ_rate ≤ ν₁ := by
    linarith [min_le_right (1 : ℝ) (min ν₁ ν₂ / 4), min_le_left ν₁ ν₂]
  have h4μ₂ : 4 * μ_rate ≤ ν₂ := by
    linarith [min_le_right (1 : ℝ) (min ν₁ ν₂ / 4), min_le_right ν₁ ν₂]
  have hε_eq : ε = μ_rate / 4 := rfl
  obtain ⟨M_hat, hM_hat, δ₁, hδ₁, hrem⟩ := P.exists_uniform_pbcRemainder_bound e₀ zero_le_one
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJpow_ge : (1 : ℝ) ≤ Jmax ^ N := one_le_pow₀ hJmax
  have h1m_pos : 0 < 1 - Real.exp (-μ_rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let ν_max : ℝ := max ν₁ ν₂
  let B₁ : ℝ := (1 / 3 : ℝ) * Real.exp (-μ_rate * N) / (N * Jmax ^ N * M_hat)
  let B₂ : ℝ := (1 / 3 : ℝ) / (N * Jmax ^ N * Real.exp ((ν_max + ε) * N) * M_hat)
  let B₃ : ℝ := (1 / 3 : ℝ) / (M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹)
  let η : ℝ := min (min δ₁ B₁) (min B₂ B₃)
  have hη_pos : 0 < η :=
    lt_min (lt_min hδ₁ (by positivity)) (lt_min (by positivity) (by positivity))
  let δ : ℝ := (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) / Jmax ^ N
  have hδ_pos : 0 < δ := by positivity
  have hη_δ₁ : η ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_B₁ : η ≤ B₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_B₂ : η ≤ B₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_B₃ : η ≤ B₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_η3 : δ ≤ η / 3 := by
    dsimp [δ]
    have hexp_le : Real.exp (-μ_rate * N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) / Jmax ^ N
        ≤ (1 / 3 : ℝ) * η * 1 / Jmax ^ N :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
      _ ≤ (1 / 3 : ℝ) * η * 1 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hJpow_ge
      _ = η / 3 := by ring
  refine ⟨δ, hδ_pos, η, hη_pos,
    fun α_s s₁ s₂ hα hJ₁ hJ₂ hle₁ hle₂ hsum₁ hsum₂ u₀ hu₀ ↦ ?_⟩
  let μ₁ : ℕ → ℝ := fun m ↦ α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMin
  let μ₂ : ℕ → ℝ := fun m ↦ α_s (m + 1) + (1 - α_s (m + 1)) * P.lambdaMax
  let Z : ℕ → Fin 2 → ℝ := fun m ↦ e₀ (P.varTrajectory α_s α_s u₀ m - P.equilibrium)
  let R : ℕ → Fin 2 → ℝ := fun m ↦ e₀ (P.pbcRemainder (α_s (m + 1)) (α_s (m + 1))
    (P.varTrajectory α_s α_s u₀ m - P.equilibrium))
  have hstep (m : ℕ) : Z (m + 1) =
      (Matrix.mulVecLin (Matrix.diagonal ![μ₁ m, μ₂ m])).toContinuousLinearMap (Z m) + R m := by
    dsimp only [Z, R]
    rw [P.varTrajectory_sub_equilibrium_succ, map_add]
    congr 1
    rw [← conjCLM_apply e₀ (P.pbcJacobian (α_s (m + 1)) (α_s (m + 1)))
        (P.varTrajectory α_s α_s u₀ m - P.equilibrium),
      P.conjCLM_eigenvectorEquiv_symm_pbcJacobian]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, μ₁, μ₂]
  have hlin_bd_coord (a b : ℕ) (hNa : N ≤ a) (hab : a ≤ b) :
      ∏ m ∈ Finset.Ico a b, |μ₁ m| ≤ Real.exp ((-ν₁ + ε) * b + (ν₁ + ε) * a) ∧
        ∏ m ∈ Finset.Ico a b, |μ₂ m| ≤ Real.exp ((-ν₂ + ε) * b + (ν₂ + ε) * a) := by
    have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hsplit (s : ℕ → ℝ) : ∑ m ∈ Finset.Ico a b, s m =
        ∑ m ∈ Finset.range b, s m - ∑ m ∈ Finset.range a, s m := by
      rw [← hunion, Finset.sum_union hdisj]; ring
    refine ⟨(prod_abs_le_exp_sum _ μ₁ s₁ fun m _ ↦ hle₁ m).trans (Real.exp_le_exp.mpr ?_),
        (prod_abs_le_exp_sum _ μ₂ s₂ fun m _ ↦ hle₂ m).trans (Real.exp_le_exp.mpr ?_)⟩
    · rw [hsplit]; linarith [(hsum₁ b (hNa.trans hab)).2, (hsum₁ a hNa).1]
    · rw [hsplit]; linarith [(hsum₂ b (hNa.trans hab)).2, (hsum₂ a hNa).1]
  have hlin_Jmax (a b : ℕ) (hba : b - a ≤ N) : ‖diagLinProd μ₁ μ₂ a b‖ ≤ Jmax ^ N := by
    have hpow (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ Jmax) : ∏ m ∈ Finset.Ico a b, |f m| ≤ Jmax ^ N :=
      calc ∏ m ∈ Finset.Ico a b, |f m|
          ≤ Jmax ^ (Finset.Ico a b).card :=
            prod_abs_le_const_pow (Finset.Ico a b) f (zero_le_one.trans hJmax) (fun m _ ↦ hf m)
        _ = Jmax ^ (b - a) := by rw [Nat.card_Ico]
        _ ≤ Jmax ^ N := pow_le_pow_right₀ hJmax hba
    exact (norm_diagLinProd_le μ₁ μ₂ a b).trans (max_le (hpow μ₁ hJ₁) (hpow μ₂ hJ₂))
  have hstrong : ∀ n : ℕ, ∀ m ≤ n, ‖Z m‖ ≤ η * Real.exp (-μ_rate * m) := by
    intro n; induction n with
    | zero =>
      intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      simp only [Z, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact hu₀.le.trans (hδ_η3.trans (by linarith))
    | succ n ih =>
      intro m hm
      rcases Nat.le_succ_iff.mp hm with hmn | rfl
      · exact ih m hmn
      · rw [Nat.succ_eq_add_one]
        have hR (k : ℕ) (hk : k ≤ n) :
            ‖R k‖ ≤ M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k) := by
          have hZk := ih k hk
          have hZk_δ₁ : ‖Z k‖ ≤ δ₁ := hZk.trans
            ((mul_le_of_le_one_right hη_pos.le
              (Real.exp_le_one_iff.mpr (by nlinarith))).trans hη_δ₁)
          calc ‖R k‖ ≤ M_hat * ‖Z k‖ ^ 2 := hrem (hα k) (hα k) hZk_δ₁
            _ ≤ M_hat * (η * Real.exp (-μ_rate * k)) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZk 2) hM_hat.le
            _ = M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k) := by
                rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]; congr 2; push_cast; ring
        have hduh : ‖Z (n + 1)‖ ≤ ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ * ‖Z 0‖ +
            ∑ k ∈ Finset.range (n + 1), ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ := by
          rw [diag_duhamel_formula μ₁ μ₂ Z R hstep (n + 1)]
          exact (norm_add_le _ _).trans (add_le_add
            ((diagLinProd μ₁ μ₂ 0 (n + 1)).le_opNorm _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
              (diagLinProd μ₁ μ₂ (k + 1) (n + 1)).le_opNorm _)))
        have hJpow_ne : Jmax ^ N ≠ 0 := (zero_lt_one.trans_le hJpow_ge).ne'
        have hle_rate₁ : -ν₁ + ε ≤ -μ_rate := by linarith
        have hle_rate₂ : -ν₂ + ε ≤ -μ_rate := by linarith
        by_cases hNn : n + 1 < N
        · have hexp : Real.exp (-μ_rate * (n + 1 : ℕ)) ≥ Real.exp (-μ_rate * N) := by
            refine Real.exp_le_exp.mpr ?_
            have hle : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNn.le
            nlinarith
          have hterm1 : ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ * ‖Z 0‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            calc ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ * ‖Z 0‖
                ≤ Jmax ^ N * δ :=
                  mul_le_mul (hlin_Jmax 0 (n + 1) (by omega)) hu₀.le (norm_nonneg _) (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) := by
                  dsimp [δ]; field_simp [hJpow_ne]
              _ ≤ (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
          have hterm2 : ∑ k ∈ Finset.range (n + 1),
              ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hmem (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
                ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤ Jmax ^ N * (M_hat * η ^ 2) :=
              (mul_le_mul (hlin_Jmax (k + 1) (n + 1) (by omega))
                ((hR k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
                  (mul_le_of_le_one_right (by positivity)
                    (Real.exp_le_one_iff.mpr (by nlinarith))))
                (norm_nonneg _) (by positivity)).trans_eq (by ring)
            have hcard : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNn.le
            calc ∑ k ∈ Finset.range (n + 1), ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ _k ∈ Finset.range (n + 1), Jmax ^ N * (M_hat * η ^ 2) :=
                  Finset.sum_le_sum hmem
              _ = ((n + 1 : ℕ) : ℝ) * Jmax ^ N * M_hat * η * η := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
              _ ≤ N * Jmax ^ N * M_hat * η * B₁ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcard (by positivity)) hM_hat.le) hη_pos.le)
                    hη_B₁ hη_pos.le (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * N) := by
                  dsimp [B₁]; field_simp [hN_pos.ne', hJpow_ne, hM_hat.ne']
              _ ≤ (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hexp (by positivity)
          have hexp_pos : 0 < η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by positivity
          exact hduh.trans (by linarith [hterm1, hterm2, hexp_pos])
        · have hN_le : N ≤ n + 1 := not_lt.mp hNn
          have hterm1 : ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ * ‖Z 0‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hcoord (f s : ℕ → ℝ) (ν : ℝ) (hf : ∀ m, |f m| ≤ Real.exp (s m))
                (hs : ∑ m ∈ Finset.range (n + 1), s m < (-ν + ε) * (n + 1 : ℕ))
                (hνr : -ν + ε ≤ -μ_rate) :
                ∏ m ∈ Finset.Ico 0 (n + 1), |f m| ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) :=
              (prod_abs_le_exp_sum _ f s fun m _ ↦ hf m).trans <| Real.exp_le_exp.mpr <| by
                rw [Nat.Ico_zero_eq_range]
                exact hs.le.trans (mul_le_mul_of_nonneg_right hνr (Nat.cast_nonneg (n + 1)))
            have h0 : ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) :=
              (norm_diagLinProd_le μ₁ μ₂ 0 (n + 1)).trans (max_le
                (hcoord μ₁ s₁ ν₁ hle₁ (hsum₁ (n + 1) hN_le).2 hle_rate₁)
                (hcoord μ₂ s₂ ν₂ hle₂ (hsum₂ (n + 1) hN_le).2 hle_rate₂))
            calc ‖diagLinProd μ₁ μ₂ 0 (n + 1)‖ * ‖Z 0‖
                ≤ Real.exp (-μ_rate * (n + 1 : ℕ)) * (η / 3) :=
                  mul_le_mul h0 (hu₀.le.trans hδ_η3) (norm_nonneg _) (Real.exp_pos _).le
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by ring
          have hsplit_sum : Finset.range (n + 1) = Finset.range N ∪ Finset.Ico N (n + 1) := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range N) (Finset.Ico N (n + 1)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
          have hA1 : ∑ k ∈ Finset.range N,
              ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have htail_N : ‖diagLinProd μ₁ μ₂ N (n + 1)‖ ≤
                Real.exp ((ν_max + ε) * N) * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
              obtain ⟨hc₁, hc₂⟩ := hlin_bd_coord N (n + 1) le_rfl hN_le
              have he1 : (-ν₁ + ε) * (n + 1 : ℕ) + (ν₁ + ε) * N ≤
                  (ν_max + ε) * N + -μ_rate * (n + 1 : ℕ) := by
                have h1 := mul_le_mul_of_nonneg_right hle_rate₁ (Nat.cast_nonneg (n + 1))
                have h2 := mul_le_mul_of_nonneg_right (le_max_left ν₁ ν₂ : ν₁ ≤ ν_max)
                  (Nat.cast_nonneg N)
                linarith
              have he2 : (-ν₂ + ε) * (n + 1 : ℕ) + (ν₂ + ε) * N ≤
                  (ν_max + ε) * N + -μ_rate * (n + 1 : ℕ) := by
                have h1 := mul_le_mul_of_nonneg_right hle_rate₂ (Nat.cast_nonneg (n + 1))
                have h2 := mul_le_mul_of_nonneg_right (le_max_right ν₁ ν₂ : ν₂ ≤ ν_max)
                  (Nat.cast_nonneg N)
                linarith
              rw [← Real.exp_add]
              exact (norm_diagLinProd_le μ₁ μ₂ N (n + 1)).trans (max_le
                (hc₁.trans (Real.exp_le_exp.mpr he1)) (hc₂.trans (Real.exp_le_exp.mpr he2)))
            have hmem (k : ℕ) (hk : k ∈ Finset.range N) :
                ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤ Jmax ^ N *
                  Real.exp ((ν_max + ε) * N) * M_hat * η ^ 2 *
                  Real.exp (-μ_rate * (n + 1 : ℕ)) := by
              have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
              have hL : ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ ≤
                  Real.exp ((ν_max + ε) * N) * Real.exp (-μ_rate * (n + 1 : ℕ)) * Jmax ^ N := by
                rw [← diagLinProd_comp μ₁ μ₂ hkN hN_le]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul htail_N
                  (hlin_Jmax (k + 1) N (by omega)) (norm_nonneg _) (by positivity))
              have hRk := (hR k (by omega)).trans (mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr (by nlinarith)))
              exact (mul_le_mul hL hRk (norm_nonneg _) (by positivity)).trans_eq (by ring)
            calc ∑ k ∈ Finset.range N, ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ _k ∈ Finset.range N, Jmax ^ N * Real.exp ((ν_max + ε) * N) * M_hat * η ^ 2 *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) := Finset.sum_le_sum hmem
              _ = N * Jmax ^ N * Real.exp ((ν_max + ε) * N) * M_hat * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * η := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
              _ ≤ N * Jmax ^ N * Real.exp ((ν_max + ε) * N) * M_hat * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * B₂ :=
                  mul_le_mul_of_nonneg_left hη_B₂ (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
                  dsimp [B₂]
                  field_simp [hN_pos.ne', hJpow_ne, (Real.exp_pos _).ne', hM_hat.ne']
          have hA2 : ∑ k ∈ Finset.Ico N (n + 1),
              ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤
              (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
            have hmem (k : ℕ) (hk : k ∈ Finset.Ico N (n + 1)) :
                ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤ M_hat * η ^ 2 *
                  Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                  (Real.exp (-μ_rate)) ^ (n - k) := by
              have hNk : N ≤ k := (Finset.mem_Ico.mp hk).1
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
              obtain ⟨hc₁, hc₂⟩ := hlin_bd_coord (k + 1) (n + 1) (by omega) (by omega)
              have hexp_alg {ν : ℝ} (h4ν : 4 * μ_rate ≤ ν) :
                  (-ν + ε) * (n + 1 : ℕ) + (ν + ε) * (k + 1 : ℕ) + (-2 * μ_rate * k) ≤
                    2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) + (n - k : ℕ) * (-μ_rate) := by
                rw [Nat.cast_sub hkn]
                have ha : (2 * ε - μ_rate) * (k + 1 : ℝ) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
                have hb : (-ν + ε + 2 * μ_rate) * ((n : ℝ) - k) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith)
                    (sub_nonneg.mpr (by exact_mod_cast hkn))
                push_cast; linarith
              have hboth : ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖ ≤
                  M_hat * η ^ 2 * Real.exp (2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                    (n - k : ℕ) * (-μ_rate)) := by
                have hterm {p ν : ℝ} (hp : p ≤ Real.exp ((-ν + ε) * (n + 1 : ℕ) +
                    (ν + ε) * (k + 1 : ℕ))) (hp0 : 0 ≤ p) (h4ν : 4 * μ_rate ≤ ν) :
                    p * ‖R k‖ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                      (n - k : ℕ) * (-μ_rate)) := calc
                  p * ‖R k‖ ≤ Real.exp ((-ν + ε) * (n + 1 : ℕ) + (ν + ε) * (k + 1 : ℕ)) *
                        (M_hat * η ^ 2 * Real.exp (-2 * μ_rate * k)) :=
                      mul_le_mul hp (hR k hkn) (norm_nonneg _) (Real.exp_pos _).le
                  _ = M_hat * η ^ 2 *
                        (Real.exp ((-ν + ε) * (n + 1 : ℕ) + (ν + ε) * (k + 1 : ℕ)) *
                          Real.exp (-2 * μ_rate * k)) := by ring
                  _ = M_hat * η ^ 2 * Real.exp ((-ν + ε) * (n + 1 : ℕ) +
                        (ν + ε) * (k + 1 : ℕ) + (-2 * μ_rate * k)) := by rw [← Real.exp_add]
                  _ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                        (n - k : ℕ) * (-μ_rate)) :=
                      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_alg h4ν)) (by positivity)
                calc ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖
                    ≤ max (∏ m ∈ Finset.Ico (k + 1) (n + 1), |μ₁ m|)
                          (∏ m ∈ Finset.Ico (k + 1) (n + 1), |μ₂ m|) * ‖R k‖ :=
                        mul_le_mul_of_nonneg_right (norm_diagLinProd_le μ₁ μ₂ _ _) (norm_nonneg _)
                  _ = max ((∏ m ∈ Finset.Ico (k + 1) (n + 1), |μ₁ m|) * ‖R k‖)
                          ((∏ m ∈ Finset.Ico (k + 1) (n + 1), |μ₂ m|) * ‖R k‖) :=
                        max_mul_of_nonneg _ _ (norm_nonneg _)
                  _ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate + (-μ_rate * (n + 1 : ℕ)) +
                        (n - k : ℕ) * (-μ_rate)) :=
                        max_le (hterm hc₁ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) h4μ₁)
                          (hterm hc₂ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) h4μ₂)
              refine hboth.trans_eq ?_
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]; ring
            have hgeom_sum : ∑ k ∈ Finset.Ico N (n + 1), (Real.exp (-μ_rate)) ^ (n - k) ≤
                (1 - Real.exp (-μ_rate))⁻¹ := by
              let r : ℝ := Real.exp (-μ_rate)
              have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              have hinj : Set.InjOn (fun k : ℕ ↦ n - k) (Finset.Ico N (n + 1) : Set ℕ) := by
                intro k₁ hk₁ k₂ hk₂ heq
                have h1 : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₁)).2
                have h2 : k₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₂)).2
                change n - k₁ = n - k₂ at heq; omega
              have hsub : (Finset.Ico N (n + 1)).image (fun k ↦ n - k) ⊆ Finset.range (n + 1) := by
                intro d hd; rcases Finset.mem_image.mp hd with ⟨k, _, rfl⟩
                exact Finset.mem_range.mpr (by omega)
              calc ∑ k ∈ Finset.Ico N (n + 1), r ^ (n - k)
                  = ∑ d ∈ (Finset.Ico N (n + 1)).image (fun k ↦ n - k), r ^ d :=
                      (Finset.sum_image hinj).symm
                _ ≤ ∑ d ∈ Finset.range (n + 1), r ^ d := Finset.sum_le_sum_of_subset_of_nonneg
                    hsub fun _ _ _ ↦ pow_nonneg (Real.exp_pos _).le _
                _ = (r ^ (n + 1) - 1) / (r - 1) := geom_sum_eq hr_lt.ne (n + 1)
                _ = (1 - r ^ (n + 1)) / (1 - r) := by
                    field_simp [h1m_pos.ne', sub_ne_zero.mpr hr_lt.ne]; ring
                _ ≤ 1 / (1 - r) :=
                    div_le_div_of_nonneg_right
                      (by linarith [pow_nonneg (Real.exp_pos (-μ_rate)).le (n + 1)]) h1m_pos.le
                _ = (1 - r)⁻¹ := one_div _
            calc ∑ k ∈ Finset.Ico N (n + 1), ‖diagLinProd μ₁ μ₂ (k + 1) (n + 1)‖ * ‖R k‖
                ≤ ∑ k ∈ Finset.Ico N (n + 1),
                    (M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ))) *
                      (Real.exp (-μ_rate)) ^ (n - k) := Finset.sum_le_sum hmem
              _ = M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                    ∑ k ∈ Finset.Ico N (n + 1), (Real.exp (-μ_rate)) ^ (n - k) := by
                  rw [← Finset.mul_sum]
              _ ≤ M_hat * η ^ 2 * Real.exp (2 * μ_rate) * Real.exp (-μ_rate * (n + 1 : ℕ)) *
                    (1 - Real.exp (-μ_rate))⁻¹ :=
                  mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
              _ = M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹ * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * η := by ring
              _ ≤ M_hat * Real.exp (2 * μ_rate) * (1 - Real.exp (-μ_rate))⁻¹ * η *
                    Real.exp (-μ_rate * (n + 1 : ℕ)) * B₃ :=
                  mul_le_mul_of_nonneg_left hη_B₃ (by positivity)
              _ = (1 / 3 : ℝ) * η * Real.exp (-μ_rate * (n + 1 : ℕ)) := by
                  dsimp [B₃]; field_simp [hM_hat.ne', (Real.exp_pos _).ne', h1m_pos.ne']
          rw [hsplit_sum, Finset.sum_union hdisj] at hduh
          exact hduh.trans (by linarith [hterm1, hA1, hA2])
  exact fun n ↦ hstrong n n le_rfl

private lemma thm_locKolm_equalControls_from_diag_prefix
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {α l ν₁ ν₂ : ℝ} (hctrl : StochControlAdmissible α α l l)
    {ξ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ ξ ν μ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    {N : ℕ} (hN : 1 ≤ N) {B : Set (ℕ → ℝ)} (hB_meas : MeasurableSet B)
    (s₁ s₂ : ℝ → ℝ)
    (hle₁ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |α + l * x + (1 - α - l * x) * P.lambdaMin| ≤ Real.exp (s₁ x))
    (hle₂ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |α + l * x + (1 - α - l * x) * P.lambdaMax| ≤ Real.exp (s₂ x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hB_lt : ENNReal.ofReal (1 - γ / 2) <
      Measure.infinitePi (fun _ : ℕ ↦ ν.map Prod.fst) B)
    (hB_pref : ∀ w ∈ B, ∀ r ≥ N,
      let μ_rate := min 1 (min ν₁ ν₂ / 4)
      let ε := μ_rate / 4
      ((-ν₁ - ε) * r < ∑ m ∈ Finset.range r, s₁ (w m) ∧
        ∑ m ∈ Finset.range r, s₁ (w m) < (-ν₁ + ε) * r) ∧
      ((-ν₂ - ε) * r < ∑ m ∈ Finset.range r, s₂ (w m) ∧
        ∑ m ∈ Finset.range r, s₂ (w m) < (-ν₂ + ε) * r)) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ (u₀ : Fin 2 → ℝ) (τ : Ω → WithTop ℕ),
        IsStoppingTime (stochFiltration ξ ξ hnoise.measurable_ξ hnoise.measurable_ξ) τ →
        (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
        (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
          ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖ < δ) →
        (∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
          ∀ ω ∈ Ωγ,
            (∀ m ≥ (τ ω).untopD 0,
              ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
            Tendsto (fun m : ℕ ↦ P.stochTrajectory α α l l ξ ξ u₀ ω m)
              atTop (𝓝 P.equilibrium)) ∧
        (∃ (Ωγ1 : Set Ω) (n₀ : ℕ), MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
          ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
            ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
              η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  have := hnoise.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure (ν.map Prod.fst) :=
    hnoise.isIIDSample_ξ.isProbabilityMeasure_right
  let e₀ := P.eigenvectorEquiv.symm
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  let e₀L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := e₀.toContinuousLinearEquiv
  let Jmax : ℝ := max 1
    (|α - l + (1 - (α - l)) * P.lambdaMin| + |α + l + (1 - (α + l)) * P.lambdaMin| +
     |α - l + (1 - (α - l)) * P.lambdaMax| + |α + l + (1 - (α + l)) * P.lambdaMax|)
  have hJmax : 1 ≤ Jmax := le_max_left _ _
  have hJ₁ (κ : ℝ) (hκ : κ ∈ Set.Icc (α - l) (α + l)) :
      |κ + (1 - κ) * P.lambdaMin| ≤ Jmax := by
    let m₁ := α - l + (1 - (α - l)) * P.lambdaMin
    let M₁ := α + l + (1 - (α + l)) * P.lambdaMin
    have hid : ∀ t : ℝ, t + (1 - t) * P.lambdaMin = t * (1 - P.lambdaMin) + P.lambdaMin :=
      fun t ↦ by ring
    have h1 : 0 < 1 - P.lambdaMin := P.one_sub_lambdaMin_pos
    have hlin : κ + (1 - κ) * P.lambdaMin ≤ max m₁ M₁ := by
      dsimp [m₁, M₁]; rw [hid, hid, hid]; exact le_max_of_le_right (by nlinarith [hκ.2])
    have hlin_lo : min m₁ M₁ ≤ κ + (1 - κ) * P.lambdaMin := by
      dsimp [m₁, M₁]; rw [hid, hid, hid]; exact min_le_of_left_le (by nlinarith [hκ.1])
    have habs : |κ + (1 - κ) * P.lambdaMin| ≤ |m₁| + |M₁| :=
      abs_le.mpr
        ⟨(le_min (by linarith [neg_abs_le m₁, abs_nonneg M₁])
            (by linarith [neg_abs_le M₁, abs_nonneg m₁])).trans hlin_lo,
         hlin.trans (max_le (by linarith [le_abs_self m₁, abs_nonneg M₁])
           (by linarith [le_abs_self M₁, abs_nonneg m₁]))⟩
    dsimp [m₁, M₁] at habs
    have hsum_le : |α - l + (1 - (α - l)) * P.lambdaMin| + |α + l + (1 - (α + l)) * P.lambdaMin| ≤
        |α - l + (1 - (α - l)) * P.lambdaMin| + |α + l + (1 - (α + l)) * P.lambdaMin| +
          |α - l + (1 - (α - l)) * P.lambdaMax| +
          |α + l + (1 - (α + l)) * P.lambdaMax| := by
      linarith [abs_nonneg (α - l + (1 - (α - l)) * P.lambdaMax),
        abs_nonneg (α + l + (1 - (α + l)) * P.lambdaMax)]
    exact habs.trans (hsum_le.trans (le_max_right _ _))
  have hJ₂ (κ : ℝ) (hκ : κ ∈ Set.Icc (α - l) (α + l)) :
      |κ + (1 - κ) * P.lambdaMax| ≤ Jmax := by
    let m₂ := α - l + (1 - (α - l)) * P.lambdaMax
    let M₂ := α + l + (1 - (α + l)) * P.lambdaMax
    have hid : ∀ t : ℝ, t + (1 - t) * P.lambdaMax = t * (1 - P.lambdaMax) + P.lambdaMax :=
      fun t ↦ by ring
    have h1 : 0 < 1 - P.lambdaMax := sub_pos.mpr P.lambdaMax_lt_one
    have hlin : κ + (1 - κ) * P.lambdaMax ≤ max m₂ M₂ := by
      dsimp [m₂, M₂]; rw [hid, hid, hid]; exact le_max_of_le_right (by nlinarith [hκ.2])
    have hlin_lo : min m₂ M₂ ≤ κ + (1 - κ) * P.lambdaMax := by
      dsimp [m₂, M₂]; rw [hid, hid, hid]; exact min_le_of_left_le (by nlinarith [hκ.1])
    have habs : |κ + (1 - κ) * P.lambdaMax| ≤ |m₂| + |M₂| :=
      abs_le.mpr
        ⟨(le_min (by linarith [neg_abs_le m₂, abs_nonneg M₂])
            (by linarith [neg_abs_le M₂, abs_nonneg m₂])).trans hlin_lo,
         hlin.trans (max_le (by linarith [le_abs_self m₂, abs_nonneg M₂])
           (by linarith [le_abs_self M₂, abs_nonneg m₂]))⟩
    dsimp [m₂, M₂] at habs
    have hsum_le : |α - l + (1 - (α - l)) * P.lambdaMax| + |α + l + (1 - (α + l)) * P.lambdaMax| ≤
        |α - l + (1 - (α - l)) * P.lambdaMin| + |α + l + (1 - (α + l)) * P.lambdaMin| +
          |α - l + (1 - (α - l)) * P.lambdaMax| +
          |α + l + (1 - (α + l)) * P.lambdaMax| := by
      linarith [abs_nonneg (α - l + (1 - (α - l)) * P.lambdaMin),
        abs_nonneg (α + l + (1 - (α + l)) * P.lambdaMin)]
    exact habs.trans (hsum_le.trans (le_max_right _ _))
  obtain ⟨δ₀, hδ₀, η₀, hη₀, hdecay⟩ :=
    P.exists_exp_decay_of_diag_log_bounds hν₁ hν₂ hN hJmax
  let c₁ : ℝ := ‖eL.toContinuousLinearMap‖ * ‖e₀L.symm.toContinuousLinearMap‖ + 1
  let c₂ : ℝ := ‖e₀L.toContinuousLinearMap‖ * ‖eL.symm.toContinuousLinearMap‖ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have he_le (z : Fin 2 → ℝ) : ‖e z‖ ≤ c₁ * ‖e₀ z‖ := by
    have h1 := eL.toContinuousLinearMap.le_opNorm (e₀.symm (e₀ z))
    rw [e₀.symm_apply_apply] at h1
    have h2 := e₀L.symm.toContinuousLinearMap.le_opNorm (e₀ z)
    change ‖e₀.symm (e₀ z)‖ ≤ ‖e₀L.symm.toContinuousLinearMap‖ * ‖e₀ z‖ at h2
    rw [e₀.symm_apply_apply] at h2
    calc ‖e z‖ ≤ ‖eL.toContinuousLinearMap‖ * (‖e₀L.symm.toContinuousLinearMap‖ * ‖e₀ z‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖eL.toContinuousLinearMap‖ * ‖e₀L.symm.toContinuousLinearMap‖) * ‖e₀ z‖ := by ring
      _ ≤ c₁ * ‖e₀ z‖ := mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (norm_nonneg _)
  have he₀_le (z : Fin 2 → ℝ) : ‖e₀ z‖ ≤ c₂ * ‖e z‖ := by
    have h1 := e₀L.toContinuousLinearMap.le_opNorm (e.symm (e z))
    rw [e.symm_apply_apply] at h1
    have h2 := eL.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖e z‖ at h2
    rw [e.symm_apply_apply] at h2
    calc ‖e₀ z‖ ≤ ‖e₀L.toContinuousLinearMap‖ * (‖eL.symm.toContinuousLinearMap‖ * ‖e z‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖e₀L.toContinuousLinearMap‖ * ‖eL.symm.toContinuousLinearMap‖) * ‖e z‖ := by ring
      _ ≤ c₂ * ‖e z‖ := mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg _)
  let μ_rate : ℝ := min 1 (min ν₁ ν₂ / 4)
  have hμ_pos : 0 < μ_rate := lt_min one_pos (by linarith [lt_min hν₁ hν₂])
  refine ⟨μ_rate, hμ_pos, c₁ * η₀, mul_pos hc₁ hη₀, δ₀ / c₂, div_pos hδ₀ hc₂,
    fun u₀ τ hτ hfin hball ↦ ?_⟩
  let ℱ := stochFiltration ξ ξ hnoise.measurable_ξ hnoise.measurable_ξ
  let A : Set Ω := {ω | τ ω ≠ ⊤ ∧
    ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω ((τ ω).untopD 0) - P.equilibrium)‖ < δ₀ / c₂}
  have hA_meas : MeasurableSet[hτ.measurableSpace] A := by
    rw [show A = ⋃ k : ℕ, ({ω | ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖ <
        δ₀ / c₂} ∩ {ω | τ ω = (k : WithTop ℕ)}) by
      ext ω; simp only [A, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hne, hbd⟩ ↦ ?_, fun ⟨k, hbd, hval⟩ ↦ ?_⟩
      · cases hval : τ ω with
        | top => exact (hne hval).elim
        | coe k => simp only [hval, WithTop.untopD_coe] at hbd; exact ⟨k, hbd, rfl⟩
      · simp only [hval]; exact ⟨WithTop.coe_ne_top, hbd⟩]
    refine MeasurableSet.iUnion fun k ↦ (hτ.measurableSet_inter_eq_iff _ k).mpr ?_
    have h2m : Measurable[ℱ k] (fun ω ↦
        ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖) :=
      (continuous_norm.comp
        (eL.continuous.comp (continuous_id.sub continuous_const))).measurable.comp
        (P.stronglyAdapted_stochTrajectory α α l l ξ ξ hnoise.measurable_ξ
          hnoise.measurable_ξ u₀ k).measurable
    exact (h2m measurableSet_Iio).inter (hτ.measurableSet_eq_of_countable k)
  have hμA : μ A = 1 := by
    have hae : ∀ᵐ ω ∂μ, ω ∈ A := by
      filter_upwards [hfin, hball] with ω h1 h2
      cases hval : τ ω with
      | top => exact (h1 hval).elim
      | coe k =>
        dsimp only [A, mem_ofPred_eq]
        rw [hval, WithTop.untopD_coe]
        exact ⟨WithTop.coe_ne_top, h2 k hval⟩
    exact (prob_compl_eq_zero_iff (hτ.measurableSpace_le _ hA_meas)).mp (ae_iff.mp hae)
  let w : ℕ → Ω → ℝ := fun m ω ↦ ξ (m + 1) ω
  have hw : IsIIDSample w (ν.map Prod.fst) μ :=
    hnoise.isIIDSample_ξ.comp_injective Nat.succ_injective
  let Ωγ : Set Ω := A ∩ (fun ω (m : ℕ) ↦ w ((τ ω).untopD 0 + m) ω) ⁻¹' B
  have hm_post : Measurable (fun ω (m : ℕ) ↦ w ((τ ω).untopD 0 + m) ω) := by
    refine Measurable.of_eval fun m s hs ↦ ?_
    have htop : MeasurableSet {ω | τ ω = ⊤} := by
      have hne : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} := by
        convert MeasurableSet.iUnion hτ.measurableSet_eq_of_countable' using 1
        ext ω; simp only [mem_iUnion, mem_ofPred_eq, ne_eq]; cases τ ω <;> simp
      exact hτ.measurableSpace_le _ (by convert hne.compl using 1; ext ω; simp)
    convert (htop.inter (hw.measurable m hs)).union (MeasurableSet.iUnion fun k ↦
      (ℱ.le k _ (hτ.measurableSet_eq_of_countable k)).inter (hw.measurable (k + m) hs)) using 1
    ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    cases τ ω with
    | top => simp
    | coe k =>
      simp only [WithTop.untopD_coe, WithTop.coe_ne_top, false_and, false_or]
      exact ⟨fun h ↦ ⟨k, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  have hΩγ_meas : MeasurableSet Ωγ := (hτ.measurableSpace_le _ hA_meas).inter (hm_post hB_meas)
  have hμΩγ_gt : ENNReal.ofReal (1 - γ / 2) < μ Ωγ := by
    have hℱ_le : ℱ ≤ strictPrefixFiltration w hw.measurable := fun k ↦ by
      change stochFiltration ξ ξ hnoise.measurable_ξ hnoise.measurable_ξ k ≤ _
      rw [stochFiltration_def, strictPrefixFiltration_apply]
      refine iSup_le fun i ↦ ?_
      exact ((measurable_id.prodMk measurable_id).comp
        (measurable_strictPrefixFiltration_of_lt w hw.measurable i.isLt)).comap_le
    have hμ_eq : μ Ωγ = μ A * Measure.infinitePi (fun _ : ℕ ↦ ν.map Prod.fst) B :=
      hw.measure_inter_postStoppedTraj_eq_mul_of_subset_ne_top hℱ_le
        hτ hA_meas (fun _ h ↦ h.1) hB_meas
    rwa [hμ_eq, hμA, one_mul]
  have hpart1 : ENNReal.ofReal (1 - γ) < μ Ωγ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hγ.2])).mpr (by linarith [hγ.1])).trans hμΩγ_gt
  have hctrl' := stochControlAdmissible_iff.mp hctrl
  have hΩγ_prop : ∀ ω ∈ Ωγ,
      (∀ m ≥ (τ ω).untopD 0,
        ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
          (c₁ * η₀) * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
      Tendsto (fun m : ℕ ↦ P.stochTrajectory α α l l ξ ξ u₀ ω m) atTop (𝓝 P.equilibrium) := by
    intro ω ⟨hωA, hωB⟩
    have hbound : ∀ m ≥ (τ ω).untopD 0,
        ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
          (c₁ * η₀) * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ))) := by
      intro m hm; let k := (τ ω).untopD 0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [P.stochTrajectory_add, P.stochTrajectory_apply, Nat.cast_add, add_sub_cancel_left]
      have hu_k : ‖e₀ (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖ < δ₀ :=
        (he₀_le _).trans_lt
          ((mul_lt_mul_of_pos_left hωA.2 hc₂).trans_eq (mul_div_cancel₀ _ hc₂.ne'))
      have hmem_Icc (j : ℕ) : α + l * ξ (k + (j + 1)) ω ∈ Set.Icc (α - l) (α + l) := by
        have hξm := hnoise.ξ_mem_Icc (k + (j + 1)) ω
        have hl_nn : 0 ≤ l := hctrl'.2.2.1.1
        exact ⟨by nlinarith [hξm.1], by nlinarith [hξm.2]⟩
      have hα_bd (j : ℕ) : |1 - (α + l * ξ (k + (j + 1)) ω)| ≤ 1 :=
        (hctrl.abs_one_sub_le_one (hnoise.ξ_abs_le_one (k + (j + 1)) ω)
          (hnoise.ξ_abs_le_one (k + (j + 1)) ω)).1
      have hJ₁_bd (j : ℕ) :
          |(α + l * ξ (k + (j + 1)) ω) +
            (1 - (α + l * ξ (k + (j + 1)) ω)) * P.lambdaMin| ≤ Jmax := hJ₁ _ (hmem_Icc j)
      have hJ₂_bd (j : ℕ) :
          |(α + l * ξ (k + (j + 1)) ω) +
            (1 - (α + l * ξ (k + (j + 1)) ω)) * P.lambdaMax| ≤ Jmax := hJ₂ _ (hmem_Icc j)
      have hp := hB_pref _ hωB
      have hdec := hdecay (fun j ↦ α + l * ξ (k + j) ω)
        (fun j ↦ s₁ (ξ (k + j + 1) ω)) (fun j ↦ s₂ (ξ (k + j + 1) ω))
        hα_bd hJ₁_bd hJ₂_bd
        (fun j ↦ by
          simpa only [Nat.add_assoc, sub_sub] using hle₁ _ (hnoise.ξ_mem_Icc (k + (j + 1)) ω))
        (fun j ↦ by
          simpa only [Nat.add_assoc, sub_sub] using hle₂ _ (hnoise.ξ_mem_Icc (k + (j + 1)) ω))
        (fun r hr ↦ by simpa only [mem_preimage, w, Nat.add_assoc] using (hp r hr).1)
        (fun r hr ↦ by simpa only [mem_preimage, w, Nat.add_assoc] using (hp r hr).2)
        (P.stochTrajectory α α l l ξ ξ u₀ ω k) hu_k n
      exact (he_le _).trans ((mul_le_mul_of_nonneg_left hdec hc₁.le).trans_eq (by ring))
    refine ⟨hbound, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le (m : ℕ) : ‖P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium‖ ≤
        ‖eL.symm.toContinuousLinearMap‖ *
          ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ := by
      have h := eL.symm.toContinuousLinearMap.le_opNorm
        (e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium))
      change ‖e.symm (e _)‖ ≤ _ at h; rwa [e.symm_apply_apply] at h
    have hdom : Tendsto (fun m : ℕ ↦ ‖eL.symm.toContinuousLinearMap‖ *
        ((c₁ * η₀) * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun m : ℕ ↦ -μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))
          atTop atBot := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (Real.tendsto_exp_atBot.comp hexp |>.const_mul (c₁ * η₀)).const_mul
        ‖eL.symm.toContinuousLinearMap‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop ((τ ω).untopD 0)] with m hm
    exact (hnorm_le m).trans (mul_le_mul_of_nonneg_left (hbound m hm) (norm_nonneg _))
  refine ⟨⟨Ωγ, hΩγ_meas, hpart1, hΩγ_prop⟩, ?_⟩
  let E_τ : ℕ → Set Ω := fun n ↦ {ω | τ ω ≤ (n : WithTop ℕ)}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E_τ n) := fun n ↦ ℱ.le n _ (hτ n)
  have htend : Tendsto (fun n : ℕ ↦ μ (E_τ n)) atTop (𝓝 1) := by
    have hsub : {ω | τ ω ≠ ⊤} ⊆ ⋃ n : ℕ, E_τ n := fun ω hω ↦ by
      cases hval : τ ω with
      | top => exact (hω hval).elim
      | coe n => exact mem_iUnion.mpr ⟨n, by simp [E_τ, hval]⟩
    rw [← (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp
      (measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hfin))]
    exact tendsto_measure_iUnion_atTop fun _ _ h _ hω ↦ hω.trans (WithTop.coe_le_coe.mpr h)
  obtain ⟨n₀, hn₀_lt⟩ := ((tendsto_order.1 htend).1 (ENNReal.ofReal (1 - γ / 2))
    (ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1]))).exists
  let Ωγ1 : Set Ω := Ωγ ∩ E_τ n₀
  have hΩγ1_meas : MeasurableSet Ωγ1 := hΩγ_meas.inter (hE_meas n₀)
  have hcompl_lt (S : Set Ω) (hS : MeasurableSet S) (hgt : ENNReal.ofReal (1 - γ / 2) < μ S) :
      μ Sᶜ < ENNReal.ofReal (γ / 2) := by
    by_contra! hle
    have hsum := measure_add_measure_compl hS (μ := μ); rw [measure_univ] at hsum
    have h1 : (1 : ℝ≥0∞) < μ S + μ Sᶜ := calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 - γ / 2) + ENNReal.ofReal (γ / 2) := by
        rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
          ENNReal.ofReal_one]
      _ < μ S + ENNReal.ofReal (γ / 2) := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hgt
      _ ≤ μ S + μ Sᶜ := add_le_add_right hle _
    exact h1.ne hsum.symm
  have hΩγ1_gt : ENNReal.ofReal (1 - γ) < μ Ωγ1 := by
    have hcompl_union : μ Ωγ1ᶜ < ENNReal.ofReal γ := calc
      μ Ωγ1ᶜ = μ (Ωγᶜ ∪ (E_τ n₀)ᶜ) := by rw [Set.compl_inter]
      _ ≤ μ Ωγᶜ + μ (E_τ n₀)ᶜ := measure_union_le _ _
      _ < ENNReal.ofReal (γ / 2) + ENNReal.ofReal (γ / 2) :=
          ENNReal.add_lt_add (hcompl_lt Ωγ hΩγ_meas hμΩγ_gt)
            (hcompl_lt (E_τ n₀) (hE_meas n₀) hn₀_lt)
      _ = ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.1]) (by linarith [hγ.1]), add_halves]
    by_contra! hle
    have hsum := measure_add_measure_compl hΩγ1_meas (μ := μ); rw [measure_univ] at hsum
    have hlt : μ Ωγ1 + μ Ωγ1ᶜ < 1 := calc
      μ Ωγ1 + μ Ωγ1ᶜ ≤ ENNReal.ofReal (1 - γ) + μ Ωγ1ᶜ := add_le_add_left hle _
      _ < ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hcompl_union
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
            ENNReal.ofReal_one]
    exact hlt.ne hsum
  refine ⟨Ωγ1, n₀, hΩγ1_meas, hΩγ1_gt, fun ω ⟨hω1, hω2⟩ m hm ↦ ?_⟩
  have hk_le : (τ ω).untopD 0 ≤ n₀ := by
    have hne : τ ω ≠ ⊤ := hω1.1.1
    cases hval : τ ω with
    | top => exact (hne hval).elim
    | coe k =>
      simp only [E_τ, mem_ofPred_eq, hval] at hω2
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp hω2
  refine (hΩγ_prop ω hω1).1 m (hk_le.trans hm) |>.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_pos hc₁ hη₀).le)
  have hk_cast : (((τ ω).untopD 0 : ℕ) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hk_le
  nlinarith

/-- Stochastic equal-control local asymptotic stability theorem: when both eigenvalue branches
`μ₁(κ) = κ + (1 - κ) λ_min` and `μ₂(κ) = κ + (1 - κ) λ_max` satisfy negative expected log
magnitude `∫ log |μ_i(α + l ξ₀)| < 0`, any a.e.-finite stopping time `τ` entering `B_e(K, δ)` yields
exponential decay to `K` on an event of probability `> 1 - γ`. -/
theorem thm_locKolm_equalControls {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α l : ℝ} (hctrl : StochControlAdmissible α α l l)
    {ξ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ ξ ν μ)
    (hcond₁ : ∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ < 0)
    (hcond₂ : ∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMax| ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ (u₀ : Fin 2 → ℝ) (τ : Ω → WithTop ℕ),
        IsStoppingTime (stochFiltration ξ ξ hnoise.measurable_ξ hnoise.measurable_ξ) τ →
        (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
        (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
          ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖ < δ) →
        (∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
          ∀ ω ∈ Ωγ,
            (∀ m ≥ (τ ω).untopD 0,
              ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
            Tendsto (fun m : ℕ ↦ P.stochTrajectory α α l l ξ ξ u₀ ω m)
              atTop (𝓝 P.equilibrium)) ∧
        (∃ (Ωγ1 : Set Ω) (n₀ : ℕ), MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
          ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
            ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
              η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  have := hnoise.isProbabilityMeasure_left
  let ν₁ : ℝ := -(∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ)
  let ν₂ : ℝ := -(∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMax| ∂μ)
  have hν₁ : 0 < ν₁ := neg_pos.mpr hcond₁
  have hν₂ : 0 < ν₂ := neg_pos.mpr hcond₂
  have hint₁ : Integrable
      (fun ω ↦ Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin|) μ := by
    by_contra hn; rw [integral_undef hn] at hcond₁; exact lt_irrefl 0 hcond₁
  have hint₂ : Integrable
      (fun ω ↦ Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMax|) μ := by
    by_contra hn; rw [integral_undef hn] at hcond₂; exact lt_irrefl 0 hcond₂
  let s₁ : ℝ → ℝ := fun x ↦ Real.log |α + l * x + (1 - α - l * x) * P.lambdaMin|
  let s₂ : ℝ → ℝ := fun x ↦ Real.log |α + l * x + (1 - α - l * x) * P.lambdaMax|
  have hs₁_meas : Measurable s₁ := by unfold s₁; fun_prop
  have hs₂_meas : Measurable s₂ := by unfold s₂; fun_prop
  let ν_marg : Measure ℝ := ν.map Prod.fst
  let _ : IsProbabilityMeasure ν_marg := hnoise.isIIDSample_ξ.isProbabilityMeasure_right
  let ν_inf : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ ν_marg)
  have hiid_inf := isIIDSample_eval_infinitePi (ι := ℕ) ν_marg
  have := hiid_inf.isProbabilityMeasure_left
  let υ₁ : ℕ → (ℕ → ℝ) → ℝ := fun m w ↦ s₁ (w m)
  let υ₂ : ℕ → (ℕ → ℝ) → ℝ := fun m w ↦ s₂ (w m)
  have hυ₁_iid : IsIIDSample υ₁ (ν_marg.map s₁) ν_inf := hiid_inf.comp_measurable hs₁_meas
  have hυ₂_iid : IsIIDSample υ₂ (ν_marg.map s₂) ν_inf := hiid_inf.comp_measurable hs₂_meas
  have hmap_fst : ν_marg = μ.map (ξ 0) := (hnoise.isIIDSample_ξ.map_eq 0).symm
  have hυ₁_int : Integrable (υ₁ 0) ν_inf := by
    change Integrable (s₁ ∘ fun w : ℕ → ℝ ↦ w 0) ν_inf
    rw [← integrable_map_measure hs₁_meas.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integrable_map_measure hs₁_meas.aestronglyMeasurable (hnoise.measurable_ξ 0).aemeasurable]
    exact hint₁
  have hυ₂_int : Integrable (υ₂ 0) ν_inf := by
    change Integrable (s₂ ∘ fun w : ℕ → ℝ ↦ w 0) ν_inf
    rw [← integrable_map_measure hs₂_meas.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integrable_map_measure hs₂_meas.aestronglyMeasurable (hnoise.measurable_ξ 0).aemeasurable]
    exact hint₂
  have hmean₁ : ∫ w : ℕ → ℝ, υ₁ 0 w ∂ν_inf = -ν₁ := by
    change ∫ w : ℕ → ℝ, s₁ (w 0) ∂ν_inf = -ν₁
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hs₁_meas.aestronglyMeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integral_map (hnoise.measurable_ξ 0).aemeasurable hs₁_meas.aestronglyMeasurable]
    dsimp [ν₁, s₁]; ring
  have hmean₂ : ∫ w : ℕ → ℝ, υ₂ 0 w ∂ν_inf = -ν₂ := by
    change ∫ w : ℕ → ℝ, s₂ (w 0) ∂ν_inf = -ν₂
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hs₂_meas.aestronglyMeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integral_map (hnoise.measurable_ξ 0).aemeasurable hs₂_meas.aestronglyMeasurable]
    dsimp [ν₂, s₂]; ring
  let ε : ℝ := min 1 (min ν₁ ν₂ / 4) / 4
  have hε : 0 < ε := div_pos (lt_min one_pos (by linarith [lt_min hν₁ hν₂])) (by norm_num)
  have hγ4 : γ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨N₁, G₁, hN₁, hG₁_meas, hG₁_lt, hG₁_bd⟩ := cor_Kolm1_range_eq hυ₁_iid hυ₁_int hγ4 hε
  obtain ⟨N₂, G₂, hN₂, hG₂_meas, hG₂_lt, hG₂_bd⟩ := cor_Kolm1_range_eq hυ₂_iid hυ₂_int hγ4 hε
  rw [hmean₁] at hG₁_bd
  rw [hmean₂] at hG₂_bd
  have hcompl_lt (S : Set (ℕ → ℝ)) (hS : MeasurableSet S)
      (hgt : ENNReal.ofReal (1 - γ / 4) < ν_inf S) : ν_inf Sᶜ < ENNReal.ofReal (γ / 4) := by
    by_contra! hle
    have hsum := measure_add_measure_compl hS (μ := ν_inf); rw [measure_univ] at hsum
    have h1 : (1 : ℝ≥0∞) < ν_inf S + ν_inf Sᶜ := calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 - γ / 4) + ENNReal.ofReal (γ / 4) := by
        rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
          ENNReal.ofReal_one]
      _ < ν_inf S + ENNReal.ofReal (γ / 4) := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hgt
      _ ≤ ν_inf S + ν_inf Sᶜ := add_le_add_right hle _
    exact h1.ne hsum.symm
  have hB_lt : ENNReal.ofReal (1 - γ / 2) < ν_inf (G₁ ∩ G₂) := by
    have hcompl : ν_inf (G₁ ∩ G₂)ᶜ < ENNReal.ofReal (γ / 2) := calc
      ν_inf (G₁ ∩ G₂)ᶜ = ν_inf (G₁ᶜ ∪ G₂ᶜ) := by rw [Set.compl_inter]
      _ ≤ ν_inf G₁ᶜ + ν_inf G₂ᶜ := measure_union_le _ _
      _ < ENNReal.ofReal (γ / 4) + ENNReal.ofReal (γ / 4) :=
          ENNReal.add_lt_add (hcompl_lt G₁ hG₁_meas hG₁_lt) (hcompl_lt G₂ hG₂_meas hG₂_lt)
      _ = ENNReal.ofReal (γ / 2) := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.1]) (by linarith [hγ.1]),
            show γ / 4 + γ / 4 = γ / 2 by ring]
    by_contra! hle
    have hsum := measure_add_measure_compl (hG₁_meas.inter hG₂_meas) (μ := ν_inf)
    rw [measure_univ] at hsum
    have hlt : ν_inf (G₁ ∩ G₂) + ν_inf (G₁ ∩ G₂)ᶜ < 1 := calc
      ν_inf (G₁ ∩ G₂) + ν_inf (G₁ ∩ G₂)ᶜ ≤ ENNReal.ofReal (1 - γ / 2) + ν_inf (G₁ ∩ G₂)ᶜ :=
          add_le_add_left hle _
      _ < ENNReal.ofReal (1 - γ / 2) + ENNReal.ofReal (γ / 2) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hcompl
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1]), sub_add_cancel,
            ENNReal.ofReal_one]
    exact hlt.ne hsum
  exact P.thm_locKolm_equalControls_from_diag_prefix e hctrl hnoise hν₁ hν₂
    (le_trans hN₁ (le_max_left _ _)) (hG₁_meas.inter hG₂_meas) s₁ s₂
    (fun x _ ↦ abs_le_exp_log_abs _) (fun x _ ↦ abs_le_exp_log_abs _) hγ hB_lt
    fun w ⟨hw₁, hw₂⟩ r hr ↦ ⟨hG₁_bd w hw₁ r ((le_max_left N₁ N₂).trans hr),
      hG₂_bd w hw₂ r ((le_max_right N₁ N₂).trans hr)⟩

/-- Equal-control local asymptotic stability under the smaller-eigenvalue integral condition
alone whenever `-1 < P.lambdaMax`: because `α - l > 0` and `α + l < 1` hold under
`StochControlAdmissible α α l l`, the larger eigenvalue branch `μ₂(κ) = κ + (1 - κ) λ_max`
satisfies `|μ₂| ≤ r₂ < 1` uniformly, so `∫ log |μ₁| < 0` suffices for stochastic local
asymptotic stability. -/
theorem thm_locKolm_equalControls_of_neg_one_lt_lambdaMax {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hmax : -1 < P.lambdaMax) {α l : ℝ} (hctrl : StochControlAdmissible α α l l)
    {ξ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ ξ ν μ)
    (hcond₁ : ∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ < 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
      ∀ (u₀ : Fin 2 → ℝ) (τ : Ω → WithTop ℕ),
        IsStoppingTime (stochFiltration ξ ξ hnoise.measurable_ξ hnoise.measurable_ξ) τ →
        (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
        (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
          ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω k - P.equilibrium)‖ < δ) →
        (∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
          ∀ ω ∈ Ωγ,
            (∀ m ≥ (τ ω).untopD 0,
              ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
            Tendsto (fun m : ℕ ↦ P.stochTrajectory α α l l ξ ξ u₀ ω m)
              atTop (𝓝 P.equilibrium)) ∧
        (∃ (Ωγ1 : Set Ω) (n₀ : ℕ), MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
          ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
            ‖e (P.stochTrajectory α α l l ξ ξ u₀ ω m - P.equilibrium)‖ ≤
              η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  have := hnoise.isProbabilityMeasure_left
  let ν₁ : ℝ := -(∫ ω, Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin| ∂μ)
  have hν₁ : 0 < ν₁ := neg_pos.mpr hcond₁
  have hint₁ : Integrable
      (fun ω ↦ Real.log |α + l * ξ 0 ω + (1 - α - l * ξ 0 ω) * P.lambdaMin|) μ := by
    by_contra hn; rw [integral_undef hn] at hcond₁; exact lt_irrefl 0 hcond₁
  let α_lo : ℝ := α - l; let α_hi : ℝ := α + l
  have hlo_pos : 0 < α_lo := hctrl.sub_pos.1
  have hhi_lt : α_hi < 1 := hctrl.add_lt_one.1
  have hctrl' := stochControlAdmissible_iff.mp hctrl
  have hl_nn : 0 ≤ l := hctrl'.2.2.1.1
  have hlo_le_hi : α_lo ≤ α_hi := by dsimp [α_lo, α_hi]; linarith
  have hmax_lt : P.lambdaMax < 1 := P.lambdaMax_lt_one
  have hμ₂_lt_one (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) : |κ + (1 - κ) * P.lambdaMax| < 1 := by
    rw [abs_lt]
    constructor
    · nlinarith [hmax, hκ0, hκ1]
    · nlinarith [hmax_lt, hκ0, hκ1]
  let r₂ : ℝ := max (1 / 2)
    (max |α_lo + (1 - α_lo) * P.lambdaMax| |α_hi + (1 - α_hi) * P.lambdaMax|)
  have hr₂_pos : 0 < r₂ := lt_max_of_lt_left (by norm_num)
  have hr₂_lt : r₂ < 1 := max_lt (by norm_num)
    (max_lt (hμ₂_lt_one α_lo hlo_pos (hlo_le_hi.trans_lt hhi_lt))
      (hμ₂_lt_one α_hi (hlo_pos.trans_le hlo_le_hi) hhi_lt))
  let ν₂ : ℝ := -Real.log r₂
  have hν₂ : 0 < ν₂ := neg_pos.mpr (Real.log_neg hr₂_pos hr₂_lt)
  let s₁ : ℝ → ℝ := fun x ↦ Real.log |α + l * x + (1 - α - l * x) * P.lambdaMin|
  let s₂ : ℝ → ℝ := fun _ ↦ -ν₂
  have hs₁_meas : Measurable s₁ := by unfold s₁; fun_prop
  let ν_marg : Measure ℝ := ν.map Prod.fst
  let _ : IsProbabilityMeasure ν_marg := hnoise.isIIDSample_ξ.isProbabilityMeasure_right
  let ν_inf : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ ν_marg)
  have hiid_inf := isIIDSample_eval_infinitePi (ι := ℕ) ν_marg
  have := hiid_inf.isProbabilityMeasure_left
  let υ₁ : ℕ → (ℕ → ℝ) → ℝ := fun m w ↦ s₁ (w m)
  have hυ₁_iid : IsIIDSample υ₁ (ν_marg.map s₁) ν_inf := hiid_inf.comp_measurable hs₁_meas
  have hmap_fst : ν_marg = μ.map (ξ 0) := (hnoise.isIIDSample_ξ.map_eq 0).symm
  have hυ₁_int : Integrable (υ₁ 0) ν_inf := by
    change Integrable (s₁ ∘ fun w : ℕ → ℝ ↦ w 0) ν_inf
    rw [← integrable_map_measure hs₁_meas.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integrable_map_measure hs₁_meas.aestronglyMeasurable (hnoise.measurable_ξ 0).aemeasurable]
    exact hint₁
  have hmean₁ : ∫ w : ℕ → ℝ, υ₁ 0 w ∂ν_inf = -ν₁ := by
    change ∫ w : ℕ → ℝ, s₁ (w 0) ∂ν_inf = -ν₁
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hs₁_meas.aestronglyMeasurable,
      hiid_inf.map_eq 0, hmap_fst,
      integral_map (hnoise.measurable_ξ 0).aemeasurable hs₁_meas.aestronglyMeasurable]
    dsimp [ν₁, s₁]; ring
  let ε : ℝ := min 1 (min ν₁ ν₂ / 4) / 4
  have hε : 0 < ε := div_pos (lt_min one_pos (by linarith [lt_min hν₁ hν₂])) (by norm_num)
  have hγ2 : γ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  obtain ⟨N, G, hN, hG_meas, hG_lt, hG_bd⟩ := cor_Kolm1_range_eq hυ₁_iid hυ₁_int hγ2 hε
  rw [hmean₁] at hG_bd
  have hle₁ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |α + l * x + (1 - α - l * x) * P.lambdaMin| ≤ Real.exp (s₁ x) :=
    fun _ _ ↦ abs_le_exp_log_abs _
  have hle₂ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |α + l * x + (1 - α - l * x) * P.lambdaMax| ≤ Real.exp (s₂ x) := by
    intro x hx
    have hκ : α + l * x ∈ Set.Icc α_lo α_hi :=
      ⟨by dsimp [α_lo]; nlinarith [hx.1], by dsimp [α_hi]; nlinarith [hx.2]⟩
    have h1 : 0 < 1 - P.lambdaMax := sub_pos.mpr hmax_lt
    have hup : α + l * x + (1 - α - l * x) * P.lambdaMax ≤
        α_hi + (1 - α_hi) * P.lambdaMax := by
      have hid : α + l * x + (1 - α - l * x) * P.lambdaMax -
          (α_hi + (1 - α_hi) * P.lambdaMax) = (α + l * x - α_hi) * (1 - P.lambdaMax) := by ring
      nlinarith [hκ.2]
    have hdn : α_lo + (1 - α_lo) * P.lambdaMax ≤
        α + l * x + (1 - α - l * x) * P.lambdaMax := by
      have hid : α + l * x + (1 - α - l * x) * P.lambdaMax -
          (α_lo + (1 - α_lo) * P.lambdaMax) = (α + l * x - α_lo) * (1 - P.lambdaMax) := by ring
      nlinarith [hκ.1]
    have habs : |α + l * x + (1 - α - l * x) * P.lambdaMax| ≤
        max |α_lo + (1 - α_lo) * P.lambdaMax| |α_hi + (1 - α_hi) * P.lambdaMax| :=
      abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans
            (by linarith [neg_abs_le (α_lo + (1 - α_lo) * P.lambdaMax)]),
         hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hexp_s₂ : Real.exp (s₂ x) = r₂ := by
      dsimp [s₂, ν₂]; rw [neg_neg, Real.exp_log hr₂_pos]
    exact (habs.trans (le_max_right _ _)).trans_eq hexp_s₂.symm
  refine P.thm_locKolm_equalControls_from_diag_prefix e hctrl hnoise hν₁ hν₂ hN hG_meas
    s₁ s₂ hle₁ hle₂ hγ hG_lt fun w hw r hr ↦ ⟨hG_bd w hw r hr, ?_⟩
  have hsum₂ : ∑ m ∈ Finset.range r, s₂ (w m) = (r : ℝ) * (-ν₂) := by
    simp [s₂, Finset.sum_const, nsmul_eq_mul]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hN.trans hr)
  have hε_pos : 0 < min 1 (min ν₁ ν₂ / 4) / 4 := hε
  rw [hsum₂]
  exact ⟨by nlinarith, by nlinarith⟩

end RickerParams

end DiagonalDuhamelDecay

end Papers.arxiv_2512_10919
