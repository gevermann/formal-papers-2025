module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Ding, Dongling Wang, "Random Greedy
   Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems", arXiv:2508.09596,
   https://arxiv.org/abs/2508.09596. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2508_09596.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Counterexamples for Literal Source Discrepancies in `arXiv:2508.09596v1`

This module formalizes five explicit counterexamples on genuine Euclidean-space carriers satisfying
all standing hypotheses of Assumption 2.1 (`StandingAssumptions`), demonstrating why each literal
source discrepancy in Renjie Ding and Dongling Wang, *"Random Greedy Fast Block Kaczmarz Method
for Solving Large-Scale Nonlinear Systems"* (`arXiv:2508.09596v1`, `AML25.tex`) requires the
repaired formulation proved in `Papers.«arxiv-2508.09596».Defs` and
`Papers.«arxiv-2508.09596».Convergence`. All proofs rely only on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.09596».unsquaredUpdateStep`,
  `Papers.«arxiv-2508.09596».counterexample_unsquared_update_step`:
  refutes the literal unsquared denominator in Eq. `\label{eq:update}`, Algorithm 1, and Lemma 2.1.
* `Papers.«arxiv-2508.09596».arctanPerturb1D`,
  `Papers.«arxiv-2508.09596».counterexample_prop_2_1_literal_denom`:
  refutes the literal denominator factor `1 / (1 + η ^ 2)` in Proposition 2.1 Eq. (3.2).
* `Papers.«arxiv-2508.09596».counterexample_lemma_2_1_general_weight`:
  refutes the literal general-weight bound in Lemma 2.1 Eq. (8) for non-collinear weights `ω`.
* `Papers.«arxiv-2508.09596».counterexample_theorem_2_1_literal_subsampling`:
  refutes the literal Theorem 2.1 contraction factor in the subsampling regime `β < n`.
* `Papers.«arxiv-2508.09596».counterexample_greedyBlock_not_injective`:
  refutes the claim that all `Nat.choose m α` greedy block realizations are distinct.

## Source correspondence

* `AML25.tex`, Section 2:
  - Eq. `\label{eq:update}` (Line 125), Algorithm 1 (Line 142), Lemma 2.1 (Line 190) ->
    `unsquaredUpdateStep`, `counterexample_unsquared_update_step`
  - Proposition 2.1 `\label{pro}` Eq. (3.2) (Line 185) ->
    `arctanPerturb1D`, `counterexample_prop_2_1_literal_denom`
  - Lemma 2.1 `\label{le:key lem}` Eq. (8) (Line 192) ->
    `counterexample_lemma_2_1_general_weight`
  - Theorem 2.1 `\label{thm}` (Line 232) ->
    `counterexample_theorem_2_1_literal_subsampling`
  - Realization count claim (Lines 108–112) ->
    `counterexample_greedyBlock_not_injective`
-/

public section

open scoped InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2508_09596

/-! ### 0. Shared Private Linear-Algebra Helpers -/

private lemma toEuclideanLin_apply_coord {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (v : EuclideanSpace ℝ J) (i : I) :
    A.toEuclideanLin v i = ∑ j : J, A i j * v j := by
  rfl

private lemma rank_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).rank = n := by
  have hunit : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
    exact (IsUnit.mk0 c hc).pow n
  simpa using Matrix.rank_of_isUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) hunit

private lemma fderiv_smul_id {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) x =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((hasFDerivAt_id x).const_smul c).fderiv

private lemma jacobianMatrix_smul_id {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) x =
      c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.toEuclideanLin.injective
  rw [jacobianMatrix_toEuclideanLin, fderiv_smul_id]
  ext v i
  rw [toEuclideanLin_apply_coord]
  simp [Matrix.one_apply]

private lemma jacobianMatrix_id {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h : (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ (1 : ℝ) • y := by
    ext y i; simp
  rw [h, jacobianMatrix_smul_id, one_smul]

private lemma norm_jacobianRow_smul_id {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    ‖jacobianRow (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) x i‖ = |c| := by
  have hsq : ‖jacobianRow (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) x i‖ ^ 2 = |c| ^ 2 := by
    rw [jacobianRow_def, EuclideanSpace.norm_sq_eq]
    simp [jacobianMatrix_smul_id, Matrix.one_apply, Finset.sum_ite_eq, Real.norm_eq_abs]
  nlinarith [norm_nonneg (jacobianRow (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) x i),
    abs_nonneg c]

private lemma standingAssumptions_smul_id {n : ℕ} {c : ℝ} (hc : 0 < c) :
    StandingAssumptions (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) Set.univ
      (fun _ ↦ 0) 0 c := by
  rw [standingAssumptions_iff, localTangentialCone_iff, rowBoundedFullRankJacobian_iff]
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl, by norm_num, fun i x₁ x₂ ↦ ?_⟩
    rw [fderiv_smul_id]
    simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, zero_mul]
    have h0 : c * x₁ i - c * x₂ i - c * (x₁ i - x₂ i) = 0 := by ring
    rw [h0, abs_zero]
  · refine ⟨isClosed_univ, contDiff_id.const_smul c, hc, fun x _ i ↦ ?_, fun x _ ↦ ?_⟩
    · rw [norm_jacobianRow_smul_id, abs_of_pos hc]
    · rw [jacobianMatrix_smul_id]
      exact rank_smul_one hc.ne'

private lemma sigmaMax_rowSubmatrix_smul_one_univ {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    sigmaMax (rowSubmatrix (c • (1 : Matrix (Fin n) (Fin n) ℝ)) Finset.univ) = c := by
  set A := rowSubmatrix (c • (1 : Matrix (Fin n) (Fin n) ℝ)) Finset.univ
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin v‖ = c * ‖v‖ := by
    intro v
    have hsq : ‖A.toEuclideanLin v‖ ^ 2 = (c * ‖v‖) ^ 2 := by
      rw [rowSubmatrix_toEuclideanLin_apply, norm_subvector_sq_eq, mul_pow,
        EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toEuclideanLin_apply_coord]
      simp [Matrix.one_apply, Real.norm_eq_abs, mul_pow]
    nlinarith [norm_nonneg (A.toEuclideanLin v), mul_nonneg hc (norm_nonneg v)]
  apply le_antisymm
  · rw [sigmaMax_def, Matrix.spectralNorm_le_iff hc]
    intro v
    exact (hnorm v).le
  · let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ if j.1 = 0 then 1 else 0)
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
        · simp [e]
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [e, hj0]
        · intro h; exact absurd h0 h
      nlinarith [norm_nonneg e]
    have hle := norm_toEuclideanLin_le_sigmaMax A e
    rw [hnorm e, he_norm, mul_one, mul_one] at hle
    exact hle

/-! ### 1. Counterexample 1: Literal Unsquared Denominator in Update Step -/

section Counterexample1

variable {m n : ℕ}

/-- The literal unsquared-denominator update step printed in `AML25.tex` Eq. `\label{eq:update}`
(Line 125), Algorithm 1 (Line 142), and Lemma 2.1 (Line 190):
$x_{k+1} = x_k - \gamma \frac{\omega_k^T F_I(x_k)}{\|F'_I(x_k)^T \omega_k\|_2}
F'_I(x_k)^T \omega_k$. -/
noncomputable def unsquaredUpdateStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) : EuclideanSpace ℝ (Fin n) :=
  x - (γ * ⟪ω, subvector (F x) I⟫_ℝ / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖) •
    (blockJacobian F x I)ᵀ.toEuclideanLin ω

/-- Definitional expansion of `unsquaredUpdateStep`. -/
theorem unsquaredUpdateStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    (ω : EuclideanSpace ℝ I) :
    unsquaredUpdateStep F γ x I ω =
      x - (γ * ⟪ω, subvector (F x) I⟫_ℝ / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖) •
        (blockJacobian F x I)ᵀ.toEuclideanLin ω := by rfl

/-- **Counterexample 1**: for $F(x) = 4 x$ on $\mathbb{R}^1$ ($D = \mathbb{R}^1$, $\eta = 0$,
$\varepsilon = 4$, $x_* = 0$, $x = (1)$, $I = \{0\}$, $\omega = F_I(x)$, $\gamma = 1$), all
standing hypotheses of Assumption 2.1 hold, yet the literal unsquared-denominator update
`unsquaredUpdateStep` fails the Lemma 2.1 contraction bound (indeed $\|x_{k+1} - x_*\|_2^2 = 225$
while $\|x_k - x_*\|_2^2 = 1$ and the RHS bound is $0$). -/
theorem counterexample_unsquared_update_step :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (4 : ℝ) • x
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let I : Finset (Fin 1) := Finset.univ
    StandingAssumptions F Set.univ (fun _ ↦ 0) 0 4 ∧
    F 0 = 0 ∧
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) ∧
    ‖unsquaredUpdateStep F 1 x I (subvector (F x) I) - 0‖ ^ 2 >
      ‖x - 0‖ ^ 2 - (2 * 1 * (1 - 0) - 1 ^ 2) *
        (‖subvector (F x) I‖ ^ 2 / sigmaMax (blockJacobian F x I) ^ 2) := by
  intro F x I
  have hStand : StandingAssumptions F Set.univ (fun _ ↦ 0) 0 4 :=
    standingAssumptions_smul_id (by norm_num)
  have hF0 : F 0 = 0 := by simp [F]
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) := by norm_num
  have hFx_norm_sq : ‖subvector (F x) I‖ ^ 2 = 16 := by
    rw [norm_subvector_sq_eq]
    simp [F, x, I]
    norm_num
  have hx_norm_sq : ‖x - 0‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    simp [x]
  have hσ : sigmaMax (blockJacobian F x I) = 4 := by
    rw [blockJacobian_def, jacobianMatrix_smul_id]
    exact sigmaMax_rowSubmatrix_smul_one_univ (by omega) (by norm_num)
  have hinner : ⟪subvector (F x) I, subvector (F x) I⟫_ℝ = 16 := by
    rw [real_inner_self_eq_norm_sq, hFx_norm_sq]
  have hJtω : (blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (16 : ℝ)) := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rw [toEuclideanLin_apply_coord, blockJacobian_def, jacobianMatrix_smul_id]
    simp only [Matrix.transpose_apply, rowSubmatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, subvector_apply, F, x, I, PiLp.smul_apply]
    norm_num
  have hJtω_norm : ‖(blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I)‖ = 16 := by
    rw [hJtω]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (16 : ℝ))‖ ^ 2 = 16 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (16 : ℝ)))]
  have hlhs : ‖unsquaredUpdateStep F 1 x I (subvector (F x) I) - 0‖ ^ 2 = 225 := by
    rw [sub_zero, unsquaredUpdateStep_def, hinner, hJtω_norm, hJtω, EuclideanSpace.norm_sq_eq]
    simp [x, Real.norm_eq_abs]
    norm_num
  refine ⟨hStand, hF0, hγ, ?_⟩
  rw [hlhs, hx_norm_sq, hFx_norm_sq, hσ]
  norm_num

end Counterexample1

/-! ### 2. Counterexample 2: Literal Denominator `1 / (1 + η ^ 2)` in Proposition 2.1 -/

section Counterexample2

/-- One-dimensional nonlinear map $F(x) = x + \frac{1}{4}\arctan(x)$ on $\mathbb{R}^1$, used to
refute the literal denominator $1 + \eta^2$ in Proposition 2.1 Eq. (3.2) (`AML25.tex` Line 185). -/
noncomputable def arctanPerturb1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + (1 / 4 : ℝ) * Real.arctan (x 0))

/-- Definitional expansion of `arctanPerturb1D`. -/
theorem arctanPerturb1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    arctanPerturb1D x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 + (1 / 4 : ℝ) * Real.arctan (x 0)) := by
  rfl

@[simp]
theorem arctanPerturb1D_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    arctanPerturb1D x i = x 0 + (1 / 4 : ℝ) * Real.arctan (x 0) := by rfl

private noncomputable def arctanScalar (t : ℝ) : ℝ :=
  t + (1 / 4 : ℝ) * Real.arctan t

private noncomputable def arctanScalarDeriv (t : ℝ) : ℝ :=
  1 + (1 / 4 : ℝ) * (1 / (1 + t ^ 2))

private lemma hasDerivAt_arctanScalar (t : ℝ) :
    HasDerivAt arctanScalar (arctanScalarDeriv t) t :=
  (hasDerivAt_id t).add ((Real.hasDerivAt_arctan t).const_mul (1 / 4 : ℝ))

private lemma one_le_arctanScalarDeriv (t : ℝ) : 1 ≤ arctanScalarDeriv t := by
  unfold arctanScalarDeriv
  have hpos : 0 < 1 / (1 + t ^ 2) := by positivity
  linarith

private lemma arctanScalarDeriv_le_five_fourths (t : ℝ) :
    arctanScalarDeriv t ≤ 5 / 4 := by
  unfold arctanScalarDeriv
  have hle : 1 / (1 + t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg t]
  linarith

private lemma contDiff_arctanScalar : ContDiff ℝ 1 arctanScalar := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_arctanScalar t).differentiableAt, ?_⟩
  have hderiv : deriv arctanScalar = arctanScalarDeriv := by
    ext t
    exact (hasDerivAt_arctanScalar t).deriv
  rw [hderiv]
  unfold arctanScalarDeriv
  refine continuous_const.add (continuous_const.mul ?_)
  exact continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t ↦ by positivity)

private noncomputable def proj0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private noncomputable def embed0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))

private lemma arctanPerturb1D_eq_comp :
    arctanPerturb1D = fun x ↦ embed0CLM (arctanScalar (proj0CLM x)) := by
  ext x i
  simp [arctanPerturb1D_apply, embed0CLM, proj0CLM, arctanScalar]

private lemma hasFDerivAt_arctanPerturb1D (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt arctanPerturb1D
      (arctanScalarDeriv (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ proj0CLM y) proj0CLM x :=
    proj0CLM.hasFDerivAt
  have h2 : HasFDerivAt arctanScalar
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (arctanScalarDeriv (proj0CLM x)))
      (proj0CLM x) := (hasDerivAt_arctanScalar (proj0CLM x)).hasFDerivAt
  have h3 : HasFDerivAt (fun t : ℝ ↦ embed0CLM t) embed0CLM (arctanScalar (proj0CLM x)) :=
    embed0CLM.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ embed0CLM (arctanScalar (proj0CLM y)))
      (embed0CLM.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (arctanScalarDeriv (proj0CLM x))).comp proj0CLM)) x :=
    h3.comp x (h2.comp x h1)
  have hmap : embed0CLM.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (arctanScalarDeriv (proj0CLM x))).comp proj0CLM) =
      arctanScalarDeriv (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i
    rw [Fin.eq_zero i]
    simp [embed0CLM, proj0CLM, mul_comm]
  rw [hmap] at hcomp
  rwa [arctanPerturb1D_eq_comp]

private lemma fderiv_arctanPerturb1D (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ arctanPerturb1D x =
      arctanScalarDeriv (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (hasFDerivAt_arctanPerturb1D x).fderiv

private lemma jacobianMatrix_arctanPerturb1D (x : EuclideanSpace ℝ (Fin 1)) :
    jacobianMatrix arctanPerturb1D x =
      arctanScalarDeriv (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply Matrix.toEuclideanLin.injective
  rw [jacobianMatrix_toEuclideanLin, fderiv_arctanPerturb1D]
  ext v i
  rw [toEuclideanLin_apply_coord, Fin.eq_zero i]
  simp [Matrix.one_apply]

private lemma arctanScalar_tangential_bound (a b : ℝ) :
    |arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b)| ≤
      (1 / 4 : ℝ) * |arctanScalar a - arctanScalar b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn arctanScalar (Set.Icc a b) :=
      contDiff_arctanScalar.continuous.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt arctanScalar (arctanScalarDeriv t) t :=
      fun t _ ↦ hasDerivAt_arctanScalar t
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope arctanScalar arctanScalarDeriv hab hcont hderiv
    have hdiff : arctanScalar a - arctanScalar b = arctanScalarDeriv ξ * (a - b) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hmul : arctanScalarDeriv ξ * (b - a) = arctanScalar b - arctanScalar a :=
        (eq_div_iff hne).mp hξ
      linarith
    have hgap : |arctanScalarDeriv ξ - arctanScalarDeriv a| ≤
        (1 / 4 : ℝ) * |arctanScalarDeriv ξ| := by
      have hξ1 := one_le_arctanScalarDeriv ξ
      have hξ2 := arctanScalarDeriv_le_five_fourths ξ
      have ha1 := one_le_arctanScalarDeriv a
      have ha2 := arctanScalarDeriv_le_five_fourths a
      rw [abs_of_nonneg (by linarith : 0 ≤ arctanScalarDeriv ξ), abs_le]
      constructor <;> linarith
    have hrew : arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b) =
        (arctanScalarDeriv ξ - arctanScalarDeriv a) * (a - b) := by
      rw [hdiff]; ring
    rw [hrew, hdiff, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn arctanScalar (Set.Icc b a) :=
      contDiff_arctanScalar.continuous.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo b a, HasDerivAt arctanScalar (arctanScalarDeriv t) t :=
      fun t _ ↦ hasDerivAt_arctanScalar t
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope arctanScalar arctanScalarDeriv hba hcont hderiv
    have hdiff : arctanScalar a - arctanScalar b = arctanScalarDeriv ξ * (a - b) := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      exact ((eq_div_iff hne).mp hξ).symm
    have hgap : |arctanScalarDeriv ξ - arctanScalarDeriv a| ≤
        (1 / 4 : ℝ) * |arctanScalarDeriv ξ| := by
      have hξ1 := one_le_arctanScalarDeriv ξ
      have hξ2 := arctanScalarDeriv_le_five_fourths ξ
      have ha1 := one_le_arctanScalarDeriv a
      have ha2 := arctanScalarDeriv_le_five_fourths a
      rw [abs_of_nonneg (by linarith : 0 ≤ arctanScalarDeriv ξ), abs_le]
      constructor <;> linarith
    have hrew : arctanScalar a - arctanScalar b - arctanScalarDeriv a * (a - b) =
        (arctanScalarDeriv ξ - arctanScalarDeriv a) * (a - b) := by
      rw [hdiff]; ring
    rw [hrew, hdiff, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)

/-- **Counterexample 2**: `arctanPerturb1D` satisfies all hypotheses of Assumption 2.1 on
$D = \mathbb{R}^1$ with $\eta_0 = \eta = 1/4$, $\varepsilon = 1$, and $F(0) = 0$, yet at
$x_1 = 0$, $x_2 = (10)$, and $I = \{0\}$, the literal Proposition 2.1 Eq. (3.2) bound with factor
$1 / (1 + \eta^2) = 16 / 17$ fails strictly (`441 / 4 < 2500 / 17`). -/
theorem counterexample_prop_2_1_literal_denom :
    let x₁ : EuclideanSpace ℝ (Fin 1) := 0
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (10 : ℝ))
    let I : Finset (Fin 1) := Finset.univ
    StandingAssumptions arctanPerturb1D Set.univ (fun _ ↦ 1 / 4) (1 / 4) 1 ∧
    arctanPerturb1D 0 = 0 ∧
    ‖subvector (arctanPerturb1D x₁) I - subvector (arctanPerturb1D x₂) I‖ ^ 2 <
      (1 / (1 + (1 / 4 : ℝ) ^ 2)) *
        ‖(blockJacobian arctanPerturb1D x₁ I).toEuclideanLin (x₁ - x₂)‖ ^ 2 := by
  intro x₁ x₂ I
  have hStand : StandingAssumptions arctanPerturb1D Set.univ (fun _ ↦ 1 / 4) (1 / 4) 1 := by
    rw [standingAssumptions_iff, localTangentialCone_iff, rowBoundedFullRankJacobian_iff]
    refine ⟨?_, ?_⟩
    · refine ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl, by norm_num, by norm_num, fun i a b ↦ ?_⟩
      rw [Fin.eq_zero i, fderiv_arctanPerturb1D]
      simpa [arctanPerturb1D_apply, arctanScalar] using arctanScalar_tangential_bound (a 0) (b 0)
    · refine ⟨isClosed_univ, ?_, by norm_num, fun x _ i ↦ ?_, fun x _ ↦ ?_⟩
      · rw [arctanPerturb1D_eq_comp]
        exact (embed0CLM.contDiff.comp contDiff_arctanScalar).comp proj0CLM.contDiff
      · rw [Fin.eq_zero i]
        have hsq : ‖jacobianRow arctanPerturb1D x 0‖ ^ 2 = arctanScalarDeriv (x 0) ^ 2 := by
          rw [jacobianRow_def, EuclideanSpace.norm_sq_eq]
          simp [jacobianMatrix_arctanPerturb1D, Real.norm_eq_abs]
        have hge := one_le_arctanScalarDeriv (x 0)
        nlinarith [norm_nonneg (jacobianRow arctanPerturb1D x 0)]
      · rw [jacobianMatrix_arctanPerturb1D]
        exact rank_smul_one (by linarith [one_le_arctanScalarDeriv (x 0)])
  have hF0 : arctanPerturb1D 0 = 0 := by
    ext i
    simp [arctanPerturb1D_apply]
  have hatan_nonneg : 0 ≤ Real.arctan 10 := Real.arctan_nonneg.mpr (by norm_num)
  have hatan_lt : Real.arctan 10 < 2 := by
    have h1 : Real.arctan 10 < Real.pi / 2 := Real.arctan_lt_pi_div_two 10
    have h2 : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hlhs_lt :
      ‖subvector (arctanPerturb1D x₁) I - subvector (arctanPerturb1D x₂) I‖ ^ 2 < 441 / 4 := by
    rw [show x₁ = 0 from rfl, hF0, subvector_zero, zero_sub, norm_neg, norm_subvector_sq_eq]
    simp only [I, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      arctanPerturb1D_apply, x₂]
    nlinarith
  have hrhs_eq :
      (1 / (1 + (1 / 4 : ℝ) ^ 2)) *
          ‖(blockJacobian arctanPerturb1D x₁ I).toEuclideanLin (x₁ - x₂)‖ ^ 2 =
        2500 / 17 := by
    rw [blockJacobian_toEuclideanLin_apply, fderiv_arctanPerturb1D, norm_subvector_sq_eq]
    simp only [I, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, x₁, x₂,
      PiLp.zero_apply, arctanScalarDeriv]
    norm_num
  refine ⟨hStand, hF0, ?_⟩
  rw [hrhs_eq]
  linarith

end Counterexample2

/-! ### 3. Counterexample 3: Literal General-Weight Lemma 2.1 Bound -/

section Counterexample3

/-- **Counterexample 3**: for $F = \mathrm{id}$ on $\mathbb{R}^2$ ($D = \mathbb{R}^2$, $\eta = 0$,
$\varepsilon = 1$, $x_* = 0$, $\gamma = 1$, $I = \{0, 1\}$, $x = (1, 0)$, $\omega = (1, 1)$), all
standing hypotheses of Assumption 2.1 hold, yet the literal general-weight bound of Lemma 2.1
Eq. (8) (`AML25.tex` Line 192) fails strictly ($1/2 > 1 - 1/\sqrt{2}$). -/
theorem counterexample_lemma_2_1_general_weight :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let I : Finset (Fin 2) := Finset.univ
    let ω : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ : I ↦ (1 : ℝ))
    StandingAssumptions F Set.univ (fun _ ↦ 0) 0 1 ∧
    F 0 = 0 ∧
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) ∧
    ‖rgfbkStep F 1 x I ω - 0‖ ^ 2 >
      ‖x - 0‖ ^ 2 - (2 * 1 * (1 - 0) - 1 ^ 2) *
        (|⟪ω, subvector (F x) I⟫_ℝ| * ‖subvector (F x) I‖ /
          (sigmaMax (blockJacobian F x I) ^ 2 * ‖ω‖)) := by
  intro F x I ω
  have hF_eq : F = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) • y := by
    ext y i; simp [F]
  have hStand : StandingAssumptions F Set.univ (fun _ ↦ 0) 0 1 := by
    rw [hF_eq]
    exact standingAssumptions_smul_id (by norm_num)
  have hF0 : F 0 = 0 := rfl
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) := by norm_num
  have hσ : sigmaMax (blockJacobian F x I) = 1 := by
    rw [blockJacobian_def, jacobianMatrix_id]
    simpa using sigmaMax_rowSubmatrix_smul_one_univ (n := 2) (by omega) (c := 1) (by norm_num)
  have hx_norm_sq : ‖x - 0‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
  have hFx_norm : ‖subvector (F x) I‖ = 1 := by
    have hsq : ‖subvector (F x) I‖ ^ 2 = 1 := by
      rw [norm_subvector_sq_eq, Fin.sum_univ_two]
      simp [F, x]
    nlinarith [norm_nonneg (subvector (F x) I)]
  have hω_norm : ‖ω‖ = Real.sqrt 2 := by
    have hsq : ‖ω‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ω, I]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg ω, Real.sqrt_nonneg 2]
  have hinner : ⟪ω, subvector (F x) I⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    change ∑ i : I, subvector (F x) I i * ω i = 1
    simp only [subvector_apply, F, id_eq, ω, mul_one]
    have hsum : ∑ i : I, x i.1 = ∑ i ∈ I, x i := Finset.sum_attach I (fun i ↦ x i)
    rw [hsum, show I = Finset.univ from rfl, Fin.sum_univ_two]
    simp [x]
  have hJtω : (blockJacobian F x I)ᵀ.toEuclideanLin ω = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    ext j
    rw [toEuclideanLin_apply_coord, blockJacobian_def, jacobianMatrix_id]
    simp only [Matrix.transpose_apply, rowSubmatrix_apply, Matrix.one_apply, ω, mul_one]
    have hsum : ∑ i : I, (if i.1 = j then (1 : ℝ) else 0) =
        ∑ i ∈ I, (if i = j then (1 : ℝ) else 0) :=
      Finset.sum_attach I (fun i ↦ if i = j then (1 : ℝ) else 0)
    rw [hsum, show I = Finset.univ from rfl]
    fin_cases j <;> simp
  have hJtω_norm_sq : ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2 = 2 := by
    rw [hJtω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlhs : ‖rgfbkStep F 1 x I ω - 0‖ ^ 2 = 1 / 2 := by
    rw [sub_zero, rgfbkStep_def, hinner, hJtω_norm_sq, hJtω, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [x]
    norm_num
  refine ⟨hStand, hF0, hγ, ?_⟩
  rw [hlhs, hx_norm_sq, hinner, hFx_norm, hσ, hω_norm]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hinv_gt : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hsqrt_pos]
    linarith
  have hrhs_simp :
      1 - (2 * 1 * (1 - 0) - 1 ^ 2) * (|(1 : ℝ)| * 1 / (1 ^ 2 * Real.sqrt 2)) =
        1 - 1 / Real.sqrt 2 := by
    norm_num
  rw [hrhs_simp]
  linarith

end Counterexample3

/-! ### 4. Counterexample 4: Literal Theorem 2.1 in the Subsampling Regime `β < n` -/

section Counterexample4

private lemma rank_rowSubmatrix_one_singleton (k : Fin 2) :
    (rowSubmatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) {k}).rank = 1 := by
  set A := rowSubmatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) {k}
  have hle : A.rank ≤ 1 := by
    simpa [A] using Matrix.rank_le_card_height A
  have hpos : 0 < A.rank := by
    by_contra h0
    have hrank0 : A.rank = 0 := by omega
    have hzero : A = 0 := by
      have hsing : A.singularValue 0 = 0 :=
        (Matrix.singularValue_eq_zero_iff A 0).mpr (by omega)
      rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_eq_zero_iff] at hsing
      exact hsing
    have hentry : A ⟨k, Finset.mem_singleton_self k⟩ k = 1 := by
      simp [A, rowSubmatrix_apply]
    rw [hzero] at hentry
    norm_num at hentry
  omega

private lemma matrixCondNum_rowSubmatrix_one_singleton (k : Fin 2) :
    matrixCondNum (rowSubmatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) {k}) = 1 := by
  set A := rowSubmatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) {k}
  have hrank : A.rank = 1 := rank_rowSubmatrix_one_singleton k
  have hσmin_pos : 0 < sigmaMin A := sigmaMin_pos_of_rank_pos (by omega)
  have hσeq : sigmaMin A = sigmaMax A := by
    rw [sigmaMin_def, hrank, Nat.sub_self, sigmaMax_eq_singularValue_zero]
  rw [matrixCondNum_def, hσeq, div_self (hσeq ▸ hσmin_pos).ne']

private lemma norm_rgfbkResidualStep_id_singleton (k : Fin 2) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    ‖rgfbkResidualStep (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 x₀ {k} - 0‖ ^
        2 = 1 := by
  intro x₀
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hsub_norm_sq : ‖subvector (F x₀) {k}‖ ^ 2 = 1 := by
    rw [norm_subvector_sq_eq, Finset.sum_singleton]
    fin_cases k <;> simp [F, x₀]
  have hinner : ⟪subvector (F x₀) {k}, subvector (F x₀) {k}⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsub_norm_sq]
  have hJtω :
      (blockJacobian F x₀ {k})ᵀ.toEuclideanLin (subvector (F x₀) {k}) =
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = k then (1 : ℝ) else 0) := by
    ext j
    rw [toEuclideanLin_apply_coord, blockJacobian_def, jacobianMatrix_id]
    simp only [Matrix.transpose_apply, rowSubmatrix_apply, Matrix.one_apply, subvector_apply, F,
      id_eq]
    have hsum :
        ∑ i : ({k} : Finset (Fin 2)), (if i.1 = j then (1 : ℝ) else 0) * x₀ i.1 =
          ∑ i ∈ ({k} : Finset (Fin 2)), (if i = j then (1 : ℝ) else 0) * x₀ i :=
      Finset.sum_attach ({k} : Finset (Fin 2)) (fun i ↦ (if i = j then (1 : ℝ) else 0) * x₀ i)
    rw [hsum, Finset.sum_singleton]
    have hval : x₀ k = 1 := by fin_cases k <;> simp [x₀]
    rw [hval, mul_one]
    change (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0
    simp [eq_comm]
  have hJtω_norm_sq :
      ‖(blockJacobian F x₀ {k})ᵀ.toEuclideanLin (subvector (F x₀) {k})‖ ^ 2 = 1 := by
    rw [hJtω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases k <;> norm_num
  rw [sub_zero, rgfbkResidualStep_def, rgfbkStep_def, hinner, hJtω_norm_sq, hJtω,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases k <;> simp [x₀]

/-- **Counterexample 4**: for $F = \mathrm{id}$ on $\mathbb{R}^2$ ($D = \mathbb{R}^2$, $\eta = 0$,
$\varepsilon = 1$, $x_* = 0$, $\alpha = 1$, $\beta = 1 < 2 = n$, $\gamma = 1$, $x_0 = (1, 1)$),
all standing hypotheses of Assumption 2.1 hold, $\kappa_{1,1}(F'(x_0)) = 1$, and
$\mathbb{E}_0[\|x_1 - x_*\|_2^2] = 1$, whereas the literal Theorem 2.1 upper bound
(`AML25.tex` Line 232) evaluates to $0 < 1$. Because $\eta = 0$ satisfies
$1 + \eta^2 = (1 + \eta)^2 = 1$, this simultaneously shows that Theorem 2.1 requires a
full-column-rank / row-space block hypothesis (or the subsampling factor $\beta / m$). -/
theorem counterexample_theorem_2_1_literal_subsampling :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    StandingAssumptions F Set.univ (fun _ ↦ 0) 0 1 ∧
    F 0 = 0 ∧
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) ∧
    stochasticGreedyCondNum (jacobianMatrix F x₀) (F x₀) 1 1 = 1 ∧
    expectedStepErrorSq F 1 1 1 x₀ 0 = 1 ∧
    (1 - (2 * 1 * (1 - 0) - 1 ^ 2) /
      ((1 + (0 : ℝ) ^ 2) *
        stochasticGreedyCondNum (jacobianMatrix F x₀) (F x₀) 1 1 ^ 2)) * ‖x₀ - 0‖ ^ 2 <
      expectedStepErrorSq F 1 1 1 x₀ 0 := by
  intro F x₀
  have hF_eq : F = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) • y := by
    ext y i; simp [F]
  have hStand : StandingAssumptions F Set.univ (fun _ ↦ 0) 0 1 := by
    rw [hF_eq]
    exact standingAssumptions_smul_id (by norm_num)
  have hF0 : F 0 = 0 := rfl
  have hγ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * (1 - 0)) := by norm_num
  have hgreedy_eq : ∀ J ∈ sampleSpace 2 1, greedyBlock (F x₀) 1 J = J := by
    intro J hJ
    have hcard : J.card = 1 := mem_sampleSpace_iff.mp hJ
    exact Finset.eq_of_subset_of_card_le (greedyBlock_subset (F x₀) 1 J)
      (by rw [card_greedyBlock (F x₀) (by omega), hcard])
  have hκ : stochasticGreedyCondNum (jacobianMatrix F x₀) (F x₀) 1 1 = 1 := by
    rw [stochasticGreedyCondNum_eq_sup' (jacobianMatrix F x₀) (F x₀) (by omega), jacobianMatrix_id]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro I hI
      rw [greedyRealizations_def, Finset.mem_image] at hI
      obtain ⟨J, hJ, rfl⟩ := hI
      rw [hgreedy_eq J hJ]
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (mem_sampleSpace_iff.mp hJ)
      exact (matrixCondNum_rowSubmatrix_one_singleton k).le
    · have hmem : ({0} : Finset (Fin 2)) ∈ greedyRealizations (F x₀) 1 1 := by
        have h0 : ({0} : Finset (Fin 2)) ∈ sampleSpace 2 1 := by simp
        simpa [hgreedy_eq {0} h0] using greedyBlock_mem_greedyRealizations (F x₀) (β := 1) h0
      have hle := Finset.le_sup'
        (fun I ↦ matrixCondNum (rowSubmatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) I)) hmem
      rwa [matrixCondNum_rowSubmatrix_one_singleton 0] at hle
  have hexp : expectedStepErrorSq F 1 1 1 x₀ 0 = 1 := by
    rw [expectedStepErrorSq_def]
    have hsum : ∑ J ∈ sampleSpace 2 1,
        ‖rgfbkResidualStep F 1 x₀ (greedyBlock (F x₀) 1 J) - 0‖ ^ 2 =
        ∑ _J ∈ sampleSpace 2 1, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [hgreedy_eq J hJ]
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (mem_sampleSpace_iff.mp hJ)
      exact norm_rgfbkResidualStep_id_singleton k
    rw [hsum, Finset.sum_const, card_sampleSpace, nsmul_eq_mul, mul_one]
    norm_num
  refine ⟨hStand, hF0, hγ, hκ, hexp, ?_⟩
  rw [hκ, hexp]
  norm_num

end Counterexample4

/-! ### 5. Counterexample 5: Non-Injectivity of Greedy Block Realizations -/

section Counterexample5

/-- **Counterexample 5**: for $m = 3$, $\alpha = 2$, $\beta = 1$, and $r = (3, 2, 1)$, the two
distinct subsets $J_1 = \{0, 1\}, J_2 = \{0, 2\} \in \Omega^2$ both select the same greedy block
$\{0\}$, refuting the claim in `AML25.tex` Lines 108–112 that $\mathcal{I}^{\alpha, \beta}$ has
$\binom{m}{\alpha}$ distinct elements. -/
theorem counterexample_greedyBlock_not_injective :
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(3 : ℝ), 2, 1]
    (∃ J₁ ∈ sampleSpace 3 2, ∃ J₂ ∈ sampleSpace 3 2,
      J₁ ≠ J₂ ∧ greedyBlock r 1 J₁ = greedyBlock r 1 J₂) ∧
    (greedyRealizations r 2 1).card < Nat.choose 3 2 := by
  intro r
  let J₁ : Finset (Fin 3) := {0, 1}
  let J₂ : Finset (Fin 3) := {0, 2}
  have hJ₁ : J₁ ∈ sampleSpace 3 2 := by rw [mem_sampleSpace_iff]; decide
  have hJ₂ : J₂ ∈ sampleSpace 3 2 := by rw [mem_sampleSpace_iff]; decide
  have hne : J₁ ≠ J₂ := by decide
  have hgb₁ : greedyBlock r 1 J₁ = {0} := by
    have hcard : (greedyBlock r 1 J₁).card = 1 :=
      card_greedyBlock r (by rw [mem_sampleSpace_iff.mp hJ₁]; omega)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ J₁ :=
      greedyBlock_subset r 1 J₁ (by rw [ha]; exact Finset.mem_singleton_self a)
    have ha0 : a = 0 := by
      have ha_cases : a = 0 ∨ a = 1 := by simpa [J₁] using ha_mem
      rcases ha_cases with rfl | rfl
      · rfl
      · have h0_sdiff : (0 : Fin 3) ∈ J₁ \ greedyBlock r 1 J₁ := by
          rw [Finset.mem_sdiff, ha]
          refine ⟨by decide, by decide⟩
        have h1_mem : (1 : Fin 3) ∈ greedyBlock r 1 J₁ := by
          rw [ha]; exact Finset.mem_singleton_self 1
        have hle := abs_le_of_mem_greedyBlock r 1 J₁ h1_mem h0_sdiff
        simp [r] at hle
        norm_num at hle
    rw [ha, ha0]
  have hgb₂ : greedyBlock r 1 J₂ = {0} := by
    have hcard : (greedyBlock r 1 J₂).card = 1 :=
      card_greedyBlock r (by rw [mem_sampleSpace_iff.mp hJ₂]; omega)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ J₂ :=
      greedyBlock_subset r 1 J₂ (by rw [ha]; exact Finset.mem_singleton_self a)
    have ha0 : a = 0 := by
      have ha_cases : a = 0 ∨ a = 2 := by simpa [J₂] using ha_mem
      rcases ha_cases with rfl | rfl
      · rfl
      · have h0_sdiff : (0 : Fin 3) ∈ J₂ \ greedyBlock r 1 J₂ := by
          rw [Finset.mem_sdiff, ha]
          refine ⟨by decide, by decide⟩
        have h2_mem : (2 : Fin 3) ∈ greedyBlock r 1 J₂ := by
          rw [ha]; exact Finset.mem_singleton_self 2
        have hle := abs_le_of_mem_greedyBlock r 1 J₂ h2_mem h0_sdiff
        simp [r] at hle
    rw [ha, ha0]
  have hgb_eq : greedyBlock r 1 J₁ = greedyBlock r 1 J₂ := hgb₁.trans hgb₂.symm
  refine ⟨⟨J₁, hJ₁, J₂, hJ₂, hne, hgb_eq⟩, ?_⟩
  have himage_sub :
      greedyRealizations r 2 1 ⊆ ((sampleSpace 3 2).erase J₂).image (greedyBlock r 1) := by
    intro I hI
    rw [greedyRealizations_def, Finset.mem_image] at hI
    obtain ⟨J, hJ, rfl⟩ := hI
    rw [Finset.mem_image]
    by_cases hJJ₂ : J = J₂
    · refine ⟨J₁, Finset.mem_erase.mpr ⟨hne, hJ₁⟩, ?_⟩
      rw [hJJ₂, hgb_eq]
    · exact ⟨J, Finset.mem_erase.mpr ⟨hJJ₂, hJ⟩, rfl⟩
  calc
    (greedyRealizations r 2 1).card
      ≤ (((sampleSpace 3 2).erase J₂).image (greedyBlock r 1)).card :=
        Finset.card_le_card himage_sub
    _ ≤ ((sampleSpace 3 2).erase J₂).card := Finset.card_image_le
    _ = (sampleSpace 3 2).card - 1 := Finset.card_erase_of_mem hJ₂
    _ < (sampleSpace 3 2).card := by
        rw [card_sampleSpace]
        decide
    _ = Nat.choose 3 2 := card_sampleSpace 3 2

end Counterexample5

end Papers.arxiv_2508_09596
