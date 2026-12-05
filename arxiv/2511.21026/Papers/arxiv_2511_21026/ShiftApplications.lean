module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OperatorDilation.WeightedShift
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_21026.Preliminaries
public import Papers.arxiv_2511_21026.SpectralDecomposition
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Bilateral and Weighted Shift Applications on Sequence Hilbert Spaces

This module formalizes Sections 5.1 and 5.3 of Marwa Ennaceur, *"Spectral Theory and Almost
Periodic Structures in Hom--Lie Banach Algebras"* (`arXiv:2511.21026`, 2025-11-26), on
$\mathcal{B}(\ell^2(\mathbb{Z}))$ and $\mathcal{B}(\ell^2(\mathbb{N}))$ under standard Lean
axioms:

1. **Bilateral shift operators on $\mathcal{B}(\ell^2(\mathbb{Z}))$ (§5.1, Example 5.1,
   Remark 5.2)**: unitary bilateral shift $U$ (`JacobiOperator.bilateralShift`), inner automorphism
   $\alpha(T) = U T U^*$, unitary Laurent multiplier $M_\phi$ ($\phi(n) = e^{i\theta n}$), action
   of $\mathrm{ad}_\alpha(M_\phi)$ on rank-one operators, unconditional compact orbits and Bohr
   spectrum $\{0\}$ at $\theta = 0$, unbounded orbit of $|e_0\rangle\langle e_1|$ at
   $\theta = \pi/2$, quadratic orbit blowup for the self-adjoint rank-one generator
   $|e_0\rangle\langle e_0|$ (`not_isCompact_orbit_shiftTwist_selfAdjoint_rankOne`), commutation
   for $X = c I$, and the non-scalar shift-invariant convolution witness $U$
   (`shiftTwist_bilateralShift`, `bilateralShift_ne_smul_one`,
   `shiftTwistCLM_comm_adTwisted_bilateralShift`).
2. **Unilateral and bilateral weighted shifts (§5.3)**: isometric unilateral weighted shifts $W$ on
   $\ell^2(\mathbb{N})$ ($|w_n| = 1$, via `OperatorDilation.weightedShift`), backward adjoints $W^*$
   ($W^* W = I$), refutations of unitarity ($W W^* \neq I$), unitality ($\alpha(I) \neq I$), and
   nonzero fixed points ($\alpha(X) = X \implies X = 0$), plus the unitary bilateral weighted shift
   on $\mathcal{B}(\ell^2(\mathbb{Z}))$ with nonzero fixed points $c I$ and non-fixity of
   `laurentMul Real.pi` (`bilateralWeightedShiftTwist_laurentMul_ne`).

## Source correspondence

- `main.tex`: §5.1 (ll. 704–732), §5.3 (ll. 783–800; see
  `Papers/arxiv_2511_21026/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

open scoped ENNReal ComplexConjugate

section Helpers

private lemma conj_clm_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (T S : H →L[ℂ] H) :
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((T * S).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) *
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (S.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  change U (T (S (U.symm ξ))) = U (T (U.symm (U (S (U.symm ξ)))))
  rw [LinearIsometryEquiv.symm_apply_apply]

private lemma norm_conj_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
    change ‖U (T (U.symm ξ))‖ ≤ ‖T‖ * ‖ξ‖
    rw [U.norm_map]; exact (T.le_opNorm _).trans_eq (by rw [U.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    have hξ : T ξ = U.symm (U (T (U.symm (U ξ)))) := by simp
    rw [hξ, U.symm.norm_map]
    exact ((U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm (U ξ)).trans_eq
      (by rw [U.norm_map])

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

private lemma clm_exp_smul_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (D : A →L[ℂ] A) (t : ℝ) (a : A) :
    NormedSpace.exp ((t : ℂ) • D) a =
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • D) ^ m)) a := by
  let ev : (A →L[ℂ] A) →L[ℂ] A := ContinuousLinearMap.apply ℂ A a
  have hsum : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (((t : ℂ) • D) ^ m)) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • D)
  change ev (NormedSpace.exp ((t : ℂ) • D)) = _
  rw [NormedSpace.exp_eq_tsum ℂ, ev.map_tsum hsum]
  rfl

end Helpers

/-! ### 1. Bilateral Shift Operators on `ℬ(ℓ²(ℤ))` (§5.1, Example 5.1, Remark 5.2) -/

section BilateralShift

/-- The Hilbert space `ℓ²(ℤ)` of square-summable complex sequences on `ℤ`. -/
abbrev L2Z := lp (fun _ : ℤ ↦ ℂ) 2

/-- The unitary bilateral shift operator `(U ξ) n = ξ (n + 1)` on `ℓ²(ℤ)`. -/
abbrev bilateralShift : L2Z ≃ₗᵢ[ℂ] L2Z := JacobiOperator.bilateralShift

@[grind =]
theorem bilateralShift_apply (ξ : L2Z) (n : ℤ) : bilateralShift ξ n = ξ (n + 1) :=
  JacobiOperator.bilateralShift_apply ξ n

@[grind =]
theorem bilateralShift_symm_apply (ξ : L2Z) (n : ℤ) : bilateralShift.symm ξ n = ξ (n - 1) :=
  JacobiOperator.bilateralShift_symm_apply ξ n

@[simp]
theorem bilateralShift_single (k : ℤ) (c : ℂ) :
    bilateralShift (lp.single 2 k c) = lp.single 2 (k - 1) c := by
  ext n; simp only [bilateralShift_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

@[simp]
theorem bilateralShift_symm_single (k : ℤ) (c : ℂ) :
    bilateralShift.symm (lp.single 2 k c) = lp.single 2 (k + 1) c := by
  ext n; simp only [bilateralShift_symm_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> first | rfl | omega

/-- The inner conjugation automorphism `α(T) = U T U^*` on `ℬ(ℓ²(ℤ))`. -/
def shiftTwist (T : L2Z →L[ℂ] L2Z) : L2Z →L[ℂ] L2Z :=
  bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp bilateralShift.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem shiftTwist_def (T : L2Z →L[ℂ] L2Z) :
    shiftTwist T =
      bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp bilateralShift.symm.toContinuousLinearEquiv.toContinuousLinearMap) := rfl

@[simp, grind =]
theorem shiftTwist_apply (T : L2Z →L[ℂ] L2Z) (ξ : L2Z) :
    shiftTwist T ξ = bilateralShift (T (bilateralShift.symm ξ)) := rfl

theorem shiftTwist_mul (T S : L2Z →L[ℂ] L2Z) : shiftTwist (T * S) = shiftTwist T * shiftTwist S :=
  conj_clm_mul bilateralShift T S

theorem shiftTwist_one : shiftTwist (1 : L2Z →L[ℂ] L2Z) = 1 :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [shiftTwist_apply]

theorem norm_shiftTwist (T : L2Z →L[ℂ] L2Z) : ‖shiftTwist T‖ = ‖T‖ :=
  norm_conj_clm bilateralShift T

/-- The bounded linear twisting automorphism `α : ℬ(ℓ²(ℤ)) →L[ℂ] ℬ(ℓ²(ℤ))`. -/
def shiftTwistCLM : (L2Z →L[ℂ] L2Z) →L[ℂ] (L2Z →L[ℂ] L2Z) :=
  LinearMap.mkContinuous
    { toFun := shiftTwist
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [shiftTwist_apply]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [shiftTwist_apply] }
    1 fun T ↦ by change ‖shiftTwist T‖ ≤ 1 * ‖T‖; rw [one_mul, norm_shiftTwist]

@[simp, grind =]
theorem shiftTwistCLM_apply (T : L2Z →L[ℂ] L2Z) : shiftTwistCLM T = shiftTwist T := rfl

theorem norm_shiftTwistCLM_le : ‖shiftTwistCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `(ℬ(ℓ²(ℤ)), [·, ·]_α, α)` is a Hom--Lie Banach algebra. -/
theorem isHomLie_shiftTwist :
    (HomBanachBracketAlgebra.ofBanachAlgebra
      (L2Z →L[ℂ] L2Z) shiftTwistCLM).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
    (L2Z →L[ℂ] L2Z) shiftTwistCLM shiftTwist_mul

private lemma norm_laurent_phase (θ : ℝ) (n : ℤ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))‖ = 1 := by
  have harg : Complex.I * (θ : ℂ) * (n : ℂ) = Complex.I * ((θ * (n : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.norm_exp]; simp

/-- The Laurent multiplication operator `(M_φ ξ) n = exp(i θ n) * ξ n` on `ℓ²(ℤ)`. -/
def laurentMul (θ : ℝ) : L2Z →L[ℂ] L2Z :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        ⟨fun n : ℤ ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ξ n, memℓp_gen <|
          ((lp.memℓp ξ).summable (by norm_num)).congr fun n ↦ by
            rw [norm_mul, norm_laurent_phase θ n, one_mul]⟩
      map_add' := fun ξ η ↦ lp.ext (funext fun n ↦ by
        change Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * (ξ n + η n) =
          Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ξ n +
            Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * η n; ring)
      map_smul' := fun c ξ ↦ lp.ext (funext fun n ↦ by
        change Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * (c * ξ n) =
          c * (Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ξ n); ring) }
    1 fun ξ ↦ by
      rw [one_mul]; have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; refine le_of_eq ?_; congr 1
      refine tsum_congr fun n ↦ ?_
      change ‖Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ξ n‖ ^ (2 : ℝ≥0∞).toReal =
        ‖ξ n‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_mul, norm_laurent_phase θ n, one_mul]

@[simp, grind =]
theorem laurentMul_apply (θ : ℝ) (ξ : L2Z) (n : ℤ) :
    laurentMul θ ξ n = Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ξ n := rfl

theorem norm_laurentMul_le (θ : ℝ) : ‖laurentMul θ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem laurentMul_single (θ : ℝ) (k : ℤ) (c : ℂ) :
    laurentMul θ (lp.single 2 k c) =
      (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * c) • lp.single 2 k 1 := by
  ext n; simp only [laurentMul_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- The rank-one bounded operator `x ↦ ⟪u, x⟫ • v` on a complex Hilbert space. -/
abbrev rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ v u

@[simp, grind =]
theorem rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v x : H) : rankOneOp u v x = inner ℂ u x • v :=
  InnerProductSpace.rankOne_apply v u x

theorem rankOneOp_single_l2z (j k : ℤ) (ξ : L2Z) :
    rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) ξ =
      ξ j • lp.single 2 k (1 : ℂ) := by
  rw [rankOneOp_apply, lp.inner_single_left]; simp

theorem shiftTwist_rankOneOp_single (j k : ℤ) :
    shiftTwist (rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ))) =
      rankOneOp (lp.single 2 (j - 1) (1 : ℂ)) (lp.single 2 (k - 1) (1 : ℂ)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [shiftTwist_apply, rankOneOp_single_l2z, rankOneOp_single_l2z, map_smul,
    bilateralShift_single, bilateralShift_symm_apply]

/-- Explicit action of `adTwisted shiftTwistCLM (laurentMul θ)` on elementary rank-one operators
`|e_k⟩⟨e_j|` (Example 5.1). -/
theorem adTwisted_laurentMul_rankOneOp_single (θ : ℝ) (j k : ℤ) :
    adTwisted shiftTwistCLM (laurentMul θ)
        (rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ))) =
      (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) -
        Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) •
        rankOneOp (lp.single 2 (j - 1) (1 : ℂ)) (lp.single 2 (k - 1) (1 : ℂ)) := by
  have hcomm :
      (laurentMul θ) * rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) -
        rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) * (laurentMul θ) =
      (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) -
        Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) •
        rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) := by
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    change laurentMul θ (rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) ξ) -
        rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) (laurentMul θ ξ) =
      (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) -
        Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) •
        rankOneOp (lp.single 2 j (1 : ℂ)) (lp.single 2 k (1 : ℂ)) ξ
    rw [rankOneOp_single_l2z, rankOneOp_single_l2z, map_smul, laurentMul_single, mul_one,
      laurentMul_apply, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [adTwisted_apply, hcomm, map_smul, shiftTwistCLM_apply, shiftTwist_rankOneOp_single]

/-- Scalar multiples `c • 1` are shift-invariant under `shiftTwist`. -/
theorem shiftTwist_smul_one (c : ℂ) :
    shiftTwist (c • (1 : L2Z →L[ℂ] L2Z)) = c • (1 : L2Z →L[ℂ] L2Z) :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [shiftTwist_apply]

/-- When `X = c • 1`, the shift automorphism commutes with `adTwisted shiftTwistCLM X`. -/
theorem shiftTwistCLM_comm_adTwisted_smul_one (c : ℂ) :
    shiftTwistCLM.comp (adTwisted shiftTwistCLM (c • (1 : L2Z →L[ℂ] L2Z))) =
      (adTwisted shiftTwistCLM (c • (1 : L2Z →L[ℂ] L2Z))).comp shiftTwistCLM :=
  adTwisted_comm_twist_of_map_mul shiftTwistCLM shiftTwist_mul (shiftTwist_smul_one c)

/-- The bilateral shift operator is shift-invariant under `shiftTwist`, providing a concrete
convolution-operator witness (`α(U) = U U U^* = U`). -/
theorem shiftTwist_bilateralShift :
    shiftTwist bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap =
      bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun ξ ↦ by
    change bilateralShift (bilateralShift (bilateralShift.symm ξ)) = bilateralShift ξ
    rw [LinearIsometryEquiv.apply_symm_apply]

/-- The bilateral shift operator is not a scalar multiple `c • 1` on `ℓ²(ℤ)`. -/
theorem bilateralShift_ne_smul_one :
    ∀ c : ℂ, bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap ≠
      c • (1 : L2Z →L[ℂ] L2Z) := by
  intro c h
  have hm1 := congrArg
    (fun L : L2Z →L[ℂ] L2Z ↦ L (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (-1 : ℤ)) h
  have hlhs :
      (bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap
        (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))) (-1 : ℤ) = 1 := by
    change bilateralShift (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (-1 : ℤ) = 1
    rw [bilateralShift_apply, lp.single_apply, Pi.single_apply]
    split_ifs with heq
    · rfl
    · omega
  have hrhs :
      ((c • (1 : L2Z →L[ℂ] L2Z)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))) (-1 : ℤ) = 0 := by
    simp only [smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_apply]
    rw [ite_eq_right (by omega), mul_zero]
  rw [hlhs, hrhs] at hm1
  exact one_ne_zero hm1

/-- For the non-scalar shift-invariant convolution operator `X = U`, `shiftTwistCLM` commutes with
`adTwisted shiftTwistCLM X`. -/
theorem shiftTwistCLM_comm_adTwisted_bilateralShift :
    shiftTwistCLM.comp
        (adTwisted shiftTwistCLM bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap) =
      (adTwisted shiftTwistCLM
        bilateralShift.toContinuousLinearEquiv.toContinuousLinearMap).comp shiftTwistCLM :=
  adTwisted_comm_twist_of_map_mul shiftTwistCLM shiftTwist_mul shiftTwist_bilateralShift

private lemma laurentMul_mul_laurentMul (θ₁ θ₂ : ℝ) :
    laurentMul θ₁ * laurentMul θ₂ = laurentMul (θ₁ + θ₂) := by
  refine ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun n ↦ ?_)
  change Complex.exp (Complex.I * (θ₁ : ℂ) * (n : ℂ)) *
      (Complex.exp (Complex.I * (θ₂ : ℂ) * (n : ℂ)) * ξ n) =
    Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) * (n : ℂ)) * ξ n
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- At `θ = 0`, `laurentMul 0 = 1`. -/
theorem laurentMul_zero_eq_one : laurentMul 0 = (1 : L2Z →L[ℂ] L2Z) :=
  ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun n ↦ by simp [laurentMul_apply])

/-- Every Laurent multiplier `laurentMul θ` is invertible (unitary, hence normal) on `ℓ²(ℤ)`. -/
theorem laurentMul_isUnit (θ : ℝ) : IsUnit (laurentMul θ) :=
  ⟨⟨laurentMul θ, laurentMul (-θ),
    by rw [laurentMul_mul_laurentMul, add_neg_cancel, laurentMul_zero_eq_one],
    by rw [laurentMul_mul_laurentMul, neg_add_cancel, laurentMul_zero_eq_one]⟩, rfl⟩

/-- At `θ = 0`, `innerTwistedGroup shiftTwistCLM (laurentMul 0) t T = T` for all `t : ℝ` and `T`. -/
theorem innerTwistedGroup_laurentMul_zero_apply (t : ℝ) (T : L2Z →L[ℂ] L2Z) :
    innerTwistedGroup shiftTwistCLM (laurentMul 0) t T = T := by
  have hδ : adTwisted shiftTwistCLM (laurentMul 0) = 0 := by
    ext S ξ; simp [adTwisted_apply, laurentMul_zero_eq_one]
  rw [innerTwistedGroup_apply, hδ]; simp

/-- At `θ = 0`, every orbit `{T(t) T : t ∈ ℝ}` is the singleton `{T}` and is therefore
unconditionally compact. -/
theorem isCompact_orbit_laurentMul_zero (T : L2Z →L[ℂ] L2Z) :
    IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup shiftTwistCLM (laurentMul 0) t T)) := by
  have hfn : (fun t : ℝ ↦ innerTwistedGroup shiftTwistCLM (laurentMul 0) t T) = fun _ ↦ T :=
    funext fun t ↦ innerTwistedGroup_laurentMul_zero_apply t T
  rw [hfn, Set.range_const, closure_singleton]; exact isCompact_singleton

/-- At `θ = 0`, all orbits of `innerTwistedGroup shiftTwistCLM (laurentMul 0)` are singletons
(hence compact) and the Bohr spectrum is `{0}` (Example 5.1, `θ = 0`). -/
theorem bohrSpectrum_laurentMul_zero :
    bohrSpectrum shiftTwistCLM (laurentMul 0) isCompact_orbit_laurentMul_zero =
      ({0} : Set ℂ) := by
  have hbohr0 : ∀ T : L2Z →L[ℂ] L2Z,
      bohrCoeff shiftTwistCLM (laurentMul 0) isCompact_orbit_laurentMul_zero 0 T = T := fun T ↦ by
    rw [bohrCoeff_def]
    exact ((innerTwistedGroup shiftTwistCLM (laurentMul 0)).bohrProj_apply_eq_self_iff
      (isComplexLinear_innerTwistedGroup shiftTwistCLM (laurentMul 0))
      isCompact_orbit_laurentMul_zero 0 T).mpr fun t ↦ by
        rw [innerTwistedGroup_laurentMul_zero_apply]; simp
  ext lam; simp only [mem_bohrSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, rfl, hne⟩
    have hω : ω = 0 := by
      by_contra hω0; apply hne; refine ContinuousLinearMap.ext fun T ↦ ?_
      rw [← hbohr0 T, bohrCoeff_def, bohrCoeff_def]
      exact (innerTwistedGroup shiftTwistCLM (laurentMul 0)).bohrProj_bohrProj_eq_zero
        (isComplexLinear_innerTwistedGroup shiftTwistCLM (laurentMul 0))
        isCompact_orbit_laurentMul_zero hω0 T
    simp [hω]
  · rintro rfl; refine ⟨0, by simp, fun hzero ↦ ?_⟩
    have h0 := hbohr0 (1 : L2Z →L[ℂ] L2Z); rw [hzero, zero_apply] at h0
    have h00 := congrArg (fun L : L2Z →L[ℂ] L2Z ↦ L (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) 0) h0
    simp at h00

private lemma adTwisted_laurentMul_pow_rankOneOp_zero_one (θ : ℝ) :
    ∀ m : ℕ, ∃ c : ℂ,
      ((adTwisted shiftTwistCLM (laurentMul θ) ^ m)
        (rankOneOp (lp.single 2 (0 : ℤ) (1 : ℂ)) (lp.single 2 (1 : ℤ) (1 : ℂ)))) =
        c • rankOneOp (lp.single 2 (-(m : ℤ)) (1 : ℂ))
              (lp.single 2 (1 - (m : ℤ)) (1 : ℂ))
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
    obtain ⟨c, hc⟩ := adTwisted_laurentMul_pow_rankOneOp_zero_one θ m
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hc, map_smul,
      adTwisted_laurentMul_rankOneOp_single]
    refine ⟨c * (Complex.exp (Complex.I * (θ : ℂ) * ((1 - (m : ℤ) : ℤ) : ℂ)) -
      Complex.exp (Complex.I * (θ : ℂ) * ((-(m : ℤ) : ℤ) : ℂ))), ?_⟩
    rw [smul_smul, show (-(m : ℤ)) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (1 - (m : ℤ)) - 1 = 1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring]

private lemma adTwisted_laurentMul_pi_div_two_pow_apply_em1 (m : ℕ) :
    ((adTwisted shiftTwistCLM (laurentMul (Real.pi / 2)) ^ m)
      (rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
        (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ))))
      (lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)) =
      if m = 1 then (Complex.I - 1) • lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ) else 0 := by
  let em1 : L2Z := lp.single 2 (-1 : ℤ) (1 : ℂ)
  rcases m with _ | _ | k
  · simp only [pow_zero, one_apply_eq_self, zero_ne_one, ↓reduceIte]
    rw [rankOneOp_single_l2z]
    have h0 : em1 0 = 0 := by simp [em1]
    rw [h0, zero_smul]
  · simp only [Nat.reduceAdd, pow_one, ↓reduceIte]
    have hraw := adTwisted_laurentMul_rankOneOp_single (Real.pi / 2) 0 1
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ)) =
        Complex.I := by
      have ha : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, Complex.exp_mul_I]; norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hexp0 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((0 : ℤ) : ℂ)) = 1 := by
      simp
    rw [hexp1, hexp0] at hraw; rw [hraw, smul_apply, rankOneOp_single_l2z]
    have hm1 : em1 ((0 : ℤ) - 1) = 1 := by simp [em1]
    have h10 : (lp.single (2 : ℝ≥0∞) ((1 : ℤ) - 1) (1 : ℂ) : L2Z) =
        lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ) := by norm_num
    rw [hm1, one_smul, h10]
  · have hne1 : k + 2 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    obtain ⟨c, hc⟩ := adTwisted_laurentMul_pow_rankOneOp_zero_one (Real.pi / 2) (k + 2)
    rw [hc, smul_apply, rankOneOp_single_l2z]
    have hne : (-1 : ℤ) ≠ -((k + 2 : ℕ) : ℤ) := by omega
    have hm1 : em1 (-((k + 2 : ℕ) : ℤ)) = 0 := by
      rw [lp.single_apply, Pi.single_apply]
      split_ifs with heq
      · exact False.elim (hne heq.symm)
      · rfl
    rw [hm1, zero_smul, smul_zero]

/-- For `θ = π / 2`, the orbit `{T(t)(|e_0⟩⟨e_1|) : t ∈ ℝ}` under
`T(t) = exp(t ad_α(M_φ))` is unbounded and hence not relatively compact, because
`‖T(t)(|e_0⟩⟨e_1|)(e_{-1})‖ ≥ |t|` for all `t : ℝ` (Example 5.1 discrepancy). -/
theorem not_isCompact_orbit_laurentMul_pi_div_two_rankOneOp :
    let E01 := rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
      (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ))
    ¬ IsCompact (closure (Set.range fun t : ℝ ↦
      innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01)) := by
  dsimp only
  set δ := adTwisted shiftTwistCLM (laurentMul (Real.pi / 2))
  set E01 : L2Z →L[ℂ] L2Z := rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ))
  set em1 : L2Z := lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)
  have hpow : ∀ (t : ℝ) (m : ℕ), (((t : ℂ) • δ) ^ m) E01 = ((t : ℂ) ^ m) • ((δ ^ m) E01) := by
    intro t m; induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, smul_smul, ← pow_succ',
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
  have hnorm_ge : ∀ t : ℝ,
      |t| ≤ ‖innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01‖ := by
    intro t
    have heval : (innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01) em1 =
        ((t : ℂ) * (Complex.I - 1)) • lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ) := by
      let ev1 : ((L2Z →L[ℂ] L2Z) →L[ℂ] (L2Z →L[ℂ] L2Z)) →L[ℂ] (L2Z →L[ℂ] L2Z) :=
        ContinuousLinearMap.apply ℂ (L2Z →L[ℂ] L2Z) E01
      let ev2 : (L2Z →L[ℂ] L2Z) →L[ℂ] L2Z := ContinuousLinearMap.apply ℂ L2Z em1
      have hsum : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m)) := by
        simpa only [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • δ)
      have hsum1 : Summable (fun m : ℕ ↦ ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) :=
        hsum.map ev1 ev1.continuous
      rw [innerTwistedGroup_apply, clm_exp_smul_apply]
      change ev2 (∑' m : ℕ, ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) = _
      rw [ev2.map_tsum hsum1]
      have hterm : ∀ m : ℕ, ev2 (ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) =
          if m = 1 then ((t : ℂ) * (Complex.I - 1)) • lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)
          else 0 := fun m ↦ by
        change (((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m)) E01) em1 = _
        rw [smul_apply, hpow t m, smul_apply, smul_apply,
          adTwisted_laurentMul_pi_div_two_pow_apply_em1 m]
        split_ifs with hm
        · subst hm; simp [smul_smul]
        · simp
      simp_rw [hterm]; rw [tsum_eq_single 1 (fun m hm ↦ by simp [hm])]; simp
    have h1 : |t| ≤ ‖(innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01) em1‖ := by
      rw [heval, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        lp.norm_single (by norm_num), norm_one, mul_one]
      exact le_mul_of_one_le_right (abs_nonneg t)
        (by simpa using Complex.abs_re_le_norm (Complex.I - 1))
    calc |t| ≤ ‖(innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01) em1‖ := h1
      _ ≤ ‖innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01‖ * ‖em1‖ :=
          (innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01).le_opNorm em1
      _ = ‖innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) t E01‖ := by
          simp [em1, lp.norm_single]
  intro hcomp; obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
  have hle := hM (innerTwistedGroup shiftTwistCLM (laurentMul (Real.pi / 2)) (max M 0 + 1) E01)
    (subset_closure ⟨max M 0 + 1, rfl⟩)
  have hge := hnorm_ge (max M 0 + 1)
  have habs : |max M 0 + 1| = max M 0 + 1 := abs_of_pos (by positivity)
  linarith [le_max_left M 0]

private lemma rankOneOp_single_mul_single (j₁ k₁ j₂ k₂ : ℤ) :
    rankOneOp (lp.single (2 : ℝ≥0∞) j₁ (1 : ℂ)) (lp.single (2 : ℝ≥0∞) k₁ (1 : ℂ)) *
      rankOneOp (lp.single (2 : ℝ≥0∞) j₂ (1 : ℂ)) (lp.single (2 : ℝ≥0∞) k₂ (1 : ℂ)) =
      if j₁ = k₂ then
        rankOneOp (lp.single (2 : ℝ≥0∞) j₂ (1 : ℂ) : L2Z)
          (lp.single (2 : ℝ≥0∞) k₁ (1 : ℂ) : L2Z)
      else 0 := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, rankOneOp_single_l2z,
    rankOneOp_single_l2z, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply]
  split_ifs with h
  · subst h; rw [mul_one, rankOneOp_single_l2z]
  · simp

/-- Any diagonal rank-one operator `rankOneOp u u` on a complex Hilbert space is self-adjoint. -/
theorem isSelfAdjoint_rankOneOp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : H) :
    IsSelfAdjoint (rankOneOp u u) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (InnerProductSpace.adjoint_rankOne u u)

private lemma adTwisted_rankOne_zero_pow_apply_em1 (m : ℕ) :
    let X : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    let E01 : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    ((adTwisted shiftTwistCLM X ^ m) E01) (lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)) =
      if m = 2 then -(lp.single (2 : ℝ≥0∞) (-2 : ℤ) (1 : ℂ)) else 0 := by
  dsimp only
  set X : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
  set E01 : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
  set Em10 : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ))
  set Em2m1 : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (-2 : ℤ) (1 : ℂ))
  set em1 : L2Z := lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)
  set δ := adTwisted shiftTwistCLM X
  have hδ1 : δ E01 = Em10 := by
    rw [adTwisted_apply, shiftTwistCLM_apply]
    have hcomm : X * E01 - E01 * X = E01 := by
      rw [rankOneOp_single_mul_single 0 0 1 0, rankOneOp_single_mul_single 1 0 0 0]
      norm_num [E01]
    rw [hcomm, shiftTwist_rankOneOp_single]
    norm_num [Em10]
  have hδ2 : (δ ^ 2) E01 = -Em2m1 := by
    rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hδ1,
      adTwisted_apply]
    have hcomm : X * Em10 - Em10 * X = -Em10 := by
      rw [rankOneOp_single_mul_single 0 0 0 (-1), rankOneOp_single_mul_single 0 (-1) 0 0]
      norm_num [Em10]
    rw [hcomm, map_neg, shiftTwistCLM_apply, shiftTwist_rankOneOp_single]
    norm_num [Em2m1]
  have hδ3 : (δ ^ 3) E01 = 0 := by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hδ2, map_neg,
      adTwisted_apply]
    have hcomm : X * Em2m1 - Em2m1 * X = 0 := by
      rw [rankOneOp_single_mul_single 0 0 (-1) (-2), rankOneOp_single_mul_single (-1) (-2) 0 0]
      norm_num
    rw [hcomm, map_zero, neg_zero]
  have hpow_ge3 : ∀ k : ℕ, 3 ≤ k → (δ ^ k) E01 = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hδ3, map_zero]
  rcases m with _ | _ | _ | k
  · simp only [pow_zero, one_apply_eq_self, OfNat.zero_ne_ofNat, ↓reduceIte]
    rw [rankOneOp_single_l2z]
    have h1 : em1 1 = 0 := by simp [em1]
    rw [h1, zero_smul]
  · simp only [Nat.reduceAdd, pow_one, OfNat.one_ne_ofNat, ↓reduceIte, hδ1]
    rw [rankOneOp_single_l2z]
    have h0' : em1 0 = 0 := by simp [em1]
    rw [h0', zero_smul]
  · simp only [Nat.reduceAdd, ↓reduceIte, hδ2, neg_apply]
    rw [rankOneOp_single_l2z]
    have hm1 : em1 (-1) = 1 := by simp [em1]
    rw [hm1, one_smul]
  · have hne2 : k + 3 ≠ 2 := by omega
    simp only [hne2, ↓reduceIte, hpow_ge3 (k + 3) (by omega), zero_apply]

private lemma norm_innerTwistedGroup_rankOne_zero_ge (t : ℝ) :
    let X : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    let E01 : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    t ^ 2 / 2 ≤ ‖innerTwistedGroup shiftTwistCLM X t E01‖ := by
  dsimp only
  set X : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
  set E01 : L2Z →L[ℂ] L2Z :=
    rankOneOp (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
  set δ := adTwisted shiftTwistCLM X
  set em1 : L2Z := lp.single (2 : ℝ≥0∞) (-1 : ℤ) (1 : ℂ)
  have hpow : ∀ m : ℕ, (((t : ℂ) • δ) ^ m) E01 = ((t : ℂ) ^ m) • ((δ ^ m) E01) := by
    intro m; induction m with
    | zero => simp only [pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, smul_smul, ← pow_succ',
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
  have heval : (innerTwistedGroup shiftTwistCLM X t E01) em1 =
      (-((t : ℂ) ^ 2 / 2)) • lp.single (2 : ℝ≥0∞) (-2 : ℤ) (1 : ℂ) := by
    let ev1 : ((L2Z →L[ℂ] L2Z) →L[ℂ] (L2Z →L[ℂ] L2Z)) →L[ℂ] (L2Z →L[ℂ] L2Z) :=
      ContinuousLinearMap.apply ℂ (L2Z →L[ℂ] L2Z) E01
    let ev2 : (L2Z →L[ℂ] L2Z) →L[ℂ] L2Z := ContinuousLinearMap.apply ℂ L2Z em1
    have hsum : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m)) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • δ)
    have hsum1 : Summable (fun m : ℕ ↦ ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) :=
      hsum.map ev1 ev1.continuous
    rw [innerTwistedGroup_apply, clm_exp_smul_apply]
    change ev2 (∑' m : ℕ, ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) = _
    rw [ev2.map_tsum hsum1]
    have hterm : ∀ m : ℕ, ev2 (ev1 ((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m))) =
        if m = 2 then (-((t : ℂ) ^ 2 / 2)) • lp.single (2 : ℝ≥0∞) (-2 : ℤ) (1 : ℂ)
        else 0 := fun m ↦ by
      change (((m.factorial : ℂ)⁻¹ • (((t : ℂ) • δ) ^ m)) E01) em1 = _
      rw [smul_apply, hpow m, smul_apply, smul_apply, adTwisted_rankOne_zero_pow_apply_em1 m]
      split_ifs with hm
      · subst hm; rw [smul_neg, smul_neg, smul_smul, ← neg_smul]
        congr 1; simp only [Nat.factorial_two, Nat.cast_ofNat]; ring
      · simp only [smul_zero]
    simp_rw [hterm]
    rw [tsum_eq_single 2 (fun m hm ↦ by simp only [hm, ↓reduceIte])]
    simp only [↓reduceIte]
  have hnorm_em2 : t ^ 2 / 2 ≤ ‖(innerTwistedGroup shiftTwistCLM X t E01) em1‖ := by
    rw [heval, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, norm_neg, norm_div,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat]
  calc t ^ 2 / 2 ≤ ‖(innerTwistedGroup shiftTwistCLM X t E01) em1‖ := hnorm_em2
    _ ≤ ‖innerTwistedGroup shiftTwistCLM X t E01‖ * ‖em1‖ :=
        (innerTwistedGroup shiftTwistCLM X t E01).le_opNorm em1
    _ = ‖innerTwistedGroup shiftTwistCLM X t E01‖ := by
        rw [lp.norm_single (by norm_num), norm_one, mul_one]

/-- Refutation of `main.tex:714`: on `ℬ(ℓ²(ℤ))` with `α = shiftTwistCLM`, the self-adjoint
rank-one operator `X = rankOneOp e₀ e₀` (`IsSelfAdjoint X`) generates a group
`T(t) = exp(t ad_α(X))` whose orbit on `E₀₁ = rankOneOp e₁ e₀` grows quadratically
(`‖T(t)(E₀₁)(e_{-1})‖ ≥ t² / 2 → ∞`) and is therefore neither uniformly bounded nor
relatively compact. -/
theorem not_isCompact_orbit_shiftTwist_selfAdjoint_rankOne :
    let X : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    let E01 : L2Z →L[ℂ] L2Z :=
      rankOneOp (lp.single (2 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)) (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ))
    IsSelfAdjoint X ∧
      ¬ IsCompact (closure (Set.range fun t : ℝ ↦
        innerTwistedGroup shiftTwistCLM X t E01)) := by
  dsimp only
  refine ⟨isSelfAdjoint_rankOneOp_self _, fun hcomp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
  set t₀ : ℝ := max M 0 + 2
  have hle := hM (innerTwistedGroup shiftTwistCLM _ t₀ _) (subset_closure ⟨t₀, rfl⟩)
  have hge := norm_innerTwistedGroup_rankOne_zero_ge t₀
  have ht0_ge2 : 2 ≤ t₀ := by linarith [le_max_right M 0]
  have ht0_gtM : M < t₀ := by linarith [le_max_left M 0]
  nlinarith

end BilateralShift

/-! ### 2. Unilateral and Bilateral Weighted Shifts (§5.3) -/

section WeightedShift

/-- The Hilbert space `ℓ²(ℕ)` of square-summable complex sequences on `ℕ`. -/
abbrev L2N := lp (fun _ : ℕ ↦ ℂ) 2

/-- The unilateral weighted shift `(W ξ) 0 = 0`, `(W ξ) (n + 1) = w n * ξ n` on `ℓ²(ℕ)`. -/
def weightedShift (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) : L2N →L[ℂ] L2N :=
  _root_.OperatorDilation.weightedShift (fun n ↦ w n • ContinuousLinearMap.id ℂ ℂ)
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [norm_smul, hw n, one_mul]
      exact ContinuousLinearMap.norm_id_le⟩

@[simp, grind =]
theorem weightedShift_zero_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (ξ : L2N) :
    weightedShift w hw ξ 0 = 0 :=
  _root_.OperatorDilation.weightedShift_apply_zero _ _ ξ

@[simp, grind =]
theorem weightedShift_succ_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (ξ : L2N) (n : ℕ) :
    weightedShift w hw ξ (n + 1) = w n * ξ n := by
  trans (w n • ContinuousLinearMap.id ℂ ℂ) (ξ n)
  · exact _root_.OperatorDilation.weightedShift_apply_succ _ _ ξ n
  · simp

/-- The backward weighted shift `(W^* ξ) n = star (w n) * ξ (n + 1)` on `ℓ²(ℕ)`. -/
def weightedShiftAdj (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) : L2N →L[ℂ] L2N :=
  ContinuousLinearMap.adjoint (weightedShift w hw)

@[simp, grind =]
theorem weightedShiftAdj_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (ξ : L2N) (n : ℕ) :
    weightedShiftAdj w hw ξ n = star (w n) * ξ (n + 1) := by
  trans ContinuousLinearMap.adjoint (w n • ContinuousLinearMap.id ℂ ℂ) (ξ (n + 1))
  · exact _root_.OperatorDilation.adjoint_weightedShift_apply _ _ ξ n
  · rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id]
    simp

private lemma norm_weightedShift_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    ‖weightedShift w hw‖ ≤ 1 := by
  have hnorm : ‖weightedShift w hw‖ = ⨆ n : ℕ, ‖w n • ContinuousLinearMap.id ℂ ℂ‖ :=
    _root_.OperatorDilation.opNorm_weightedShift_eq _ _
  rw [hnorm]
  refine ciSup_le fun n ↦ ?_
  rw [norm_smul, hw n, one_mul]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_weightedShiftAdj_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    ‖weightedShiftAdj w hw‖ ≤ 1 := by
  rw [weightedShiftAdj, ContinuousLinearMap.adjoint.norm_map]
  exact norm_weightedShift_le w hw

/-- The unilateral weighted shift is an isometry: `W^* W = I` on `ℓ²(ℕ)`. -/
theorem weightedShiftAdj_comp_weightedShift (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (weightedShiftAdj w hw).comp (weightedShift w hw) = ContinuousLinearMap.id ℂ L2N := by
  ext ξ n
  simp only [ContinuousLinearMap.comp_apply, weightedShiftAdj_apply, weightedShift_succ_apply,
    ContinuousLinearMap.id_apply, ← mul_assoc, star_mul_self_of_norm_eq_one (hw n), one_mul]

/-- The twisted endomorphism `α(T) = W T W^*` on `ℬ(ℓ²(ℕ))` induced by a unilateral weighted
shift `W`. -/
def weightedShiftTwist (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (T : L2N →L[ℂ] L2N) :
    L2N →L[ℂ] L2N :=
  (weightedShift w hw).comp (T.comp (weightedShiftAdj w hw))

theorem weightedShiftTwist_def (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (T : L2N →L[ℂ] L2N) :
    weightedShiftTwist w hw T = (weightedShift w hw).comp (T.comp (weightedShiftAdj w hw)) := rfl

@[simp, grind =]
theorem weightedShiftTwist_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T : L2N →L[ℂ] L2N) (ξ : L2N) :
    weightedShiftTwist w hw T ξ = weightedShift w hw (T (weightedShiftAdj w hw ξ)) := rfl

theorem weightedShiftTwist_mul (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (T S : L2N →L[ℂ] L2N) :
    weightedShiftTwist w hw (T * S) = weightedShiftTwist w hw T * weightedShiftTwist w hw S := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hid := congr_arg (fun L : L2N →L[ℂ] L2N ↦ L (S (weightedShiftAdj w hw ξ)))
    (weightedShiftAdj_comp_weightedShift w hw)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  change weightedShift w hw (T (S (weightedShiftAdj w hw ξ))) =
    weightedShift w hw
      (T (weightedShiftAdj w hw (weightedShift w hw (S (weightedShiftAdj w hw ξ)))))
  rw [hid]

/-- The bounded linear twisting map `α : ℬ(ℓ²(ℕ)) →L[ℂ] ℬ(ℓ²(ℕ))` associated with a weighted
shift. -/
def weightedShiftTwistCLM (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (L2N →L[ℂ] L2N) →L[ℂ] (L2N →L[ℂ] L2N) :=
  LinearMap.mkContinuous
    { toFun := weightedShiftTwist w hw
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [weightedShiftTwist_apply]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by simp [weightedShiftTwist_apply] }
    1 fun T ↦ by
      change ‖weightedShiftTwist w hw T‖ ≤ 1 * ‖T‖; rw [one_mul]
      calc ‖weightedShiftTwist w hw T‖
          ≤ ‖weightedShift w hw‖ * ‖T.comp (weightedShiftAdj w hw)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T‖ * ‖weightedShiftAdj w hw‖) :=
            mul_le_mul (norm_weightedShift_le w hw)
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_weightedShiftAdj_le w hw) (norm_nonneg T))
              zero_le_one
        _ = ‖T‖ := by ring

@[simp, grind =]
theorem weightedShiftTwistCLM_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (T : L2N →L[ℂ] L2N) :
    weightedShiftTwistCLM w hw T = weightedShiftTwist w hw T := rfl

/-- `(ℬ(ℓ²(ℕ)), [·, ·]_α, α)` is a Hom--Lie Banach algebra for any unimodular weighted shift. -/
theorem isHomLie_weightedShiftTwist (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (HomBanachBracketAlgebra.ofBanachAlgebra
      (L2N →L[ℂ] L2N) (weightedShiftTwistCLM w hw)).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
    (L2N →L[ℂ] L2N) (weightedShiftTwistCLM w hw) (weightedShiftTwist_mul w hw)

theorem weightedShiftTwist_smul_id (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (c : ℂ) :
    weightedShiftTwist w hw (c • ContinuousLinearMap.id ℂ L2N) =
      c • ((weightedShift w hw).comp (weightedShiftAdj w hw)) :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [weightedShiftTwist_apply]

/-- Refutation of unitarity in §5.3: the unilateral weighted shift `W` on `ℓ²(ℕ)` is a proper
isometry (`W W^* ≠ I`). -/
theorem weightedShift_comp_weightedShiftAdj_ne_id (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (weightedShift w hw).comp (weightedShiftAdj w hw) ≠ ContinuousLinearMap.id ℂ L2N := by
  intro h
  have h0 := congrArg (fun L : L2N →L[ℂ] L2N ↦ L (lp.single (2 : ℝ≥0∞) 0 (1 : ℂ)) 0) h
  simp at h0

/-- Refutation of unitality/automorphicity in §5.3: `α(I) = W W^* ≠ I` on `ℬ(ℓ²(ℕ))`. -/
theorem weightedShiftTwist_one_ne_one (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    weightedShiftTwist w hw 1 ≠ 1 := by
  intro h; apply weightedShift_comp_weightedShiftAdj_ne_id w hw
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hξ := congrArg (fun L : L2N →L[ℂ] L2N ↦ L ξ) h
  simpa [weightedShiftTwist_apply] using hξ

/-- Refutation of shift-invariant generators in §5.3 on `ℬ(ℓ²(ℕ))`: the only operator
`X ∈ ℬ(ℓ²(ℕ))` satisfying `α(X) = W X W^* = X` is `X = 0`. -/
theorem eq_zero_of_weightedShiftTwist_eq_self (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    {X : L2N →L[ℂ] L2N} (hX : weightedShiftTwist w hw X = X) : X = 0 := by
  have hsingle : ∀ n : ℕ, X (lp.single 2 n (1 : ℂ)) = 0 := by
    intro n; induction n with
    | zero =>
      have hadj : weightedShiftAdj w hw (lp.single 2 0 (1 : ℂ)) = 0 := by
        ext k; simp [weightedShiftAdj_apply, lp.single_apply]
      have h0 := congrArg (fun L : L2N →L[ℂ] L2N ↦ L (lp.single (2 : ℝ≥0∞) 0 (1 : ℂ))) hX
      simpa [weightedShiftTwist_apply, hadj] using h0.symm
    | succ m ih =>
      have hadj : weightedShiftAdj w hw (lp.single 2 (m + 1) (1 : ℂ)) =
          star (w m) • lp.single 2 m (1 : ℂ) := by
        ext k; simp only [weightedShiftAdj_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
          Pi.single_apply, smul_eq_mul]
        split_ifs with h1 h2
        · subst h2; simp
        · omega
        · omega
        · simp
      have hm := congrArg (fun L : L2N →L[ℂ] L2N ↦ L (lp.single (2 : ℝ≥0∞) (m + 1) (1 : ℂ))) hX
      rw [weightedShiftTwist_apply, hadj, map_smul, ih, smul_zero, map_zero] at hm
      exact hm.symm
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hhas : HasSum (fun n : ℕ ↦ X (lp.single 2 n (ξ n))) (X ξ) :=
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).map X X.continuous
  have hzero : (fun n : ℕ ↦ X (lp.single 2 n (ξ n))) = fun _ ↦ 0 := funext fun n ↦ by
    have hsmul : (lp.single 2 n (ξ n) : L2N) = ξ n • (lp.single 2 n (1 : ℂ) : L2N) := by
      ext k; simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsmul, map_smul, hsingle n, smul_zero]
  rw [hzero] at hhas; exact hhas.unique hasSum_zero

/-- The unitary bilateral weighted shift `(U_w ξ) n = w (n - 1) * ξ (n - 1)` on `ℓ²(ℤ)`
(`U_w e_k = w_k e_{k+1}`), correcting the unilateral domain in §5.3. -/
def bilateralWeightedShift (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) : L2Z ≃ₗᵢ[ℂ] L2Z where
  toFun ξ := ⟨fun n : ℤ ↦ w (n - 1) * ξ (n - 1), by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : ℤ ↦ ‖ξ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp ξ).summable (by norm_num)
    exact ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hsum).congr fun n ↦ by simp [hw (n - 1)]⟩
  invFun ξ := ⟨fun n : ℤ ↦ star (w n) * ξ (n + 1), by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : ℤ ↦ ‖ξ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp ξ).summable (by norm_num)
    exact ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum).congr fun n ↦ by simp [hw n]⟩
  map_add' ξ η := lp.ext (funext fun n ↦ by
    change w (n - 1) * (ξ (n - 1) + η (n - 1)) =
      w (n - 1) * ξ (n - 1) + w (n - 1) * η (n - 1); ring)
  map_smul' c ξ := lp.ext (funext fun n ↦ by
    change w (n - 1) * (c * ξ (n - 1)) = c * (w (n - 1) * ξ (n - 1)); ring)
  left_inv ξ := lp.ext (funext fun n ↦ by
    change star (w n) * (w (n + 1 - 1) * ξ (n + 1 - 1)) = ξ n
    simp only [add_sub_cancel_right, ← mul_assoc, star_mul_self_of_norm_eq_one (hw n), one_mul])
  right_inv ξ := lp.ext (funext fun n ↦ by
    change w (n - 1) * (star (w (n - 1)) * ξ (n - 1 + 1)) = ξ n
    simp only [sub_add_cancel, ← mul_assoc]
    rw [mul_comm (w (n - 1)), star_mul_self_of_norm_eq_one (hw (n - 1)), one_mul])
  norm_map' ξ := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; congr 1
    have hcongr :
        (∑' n : ℤ, ‖w (n - 1) * ξ (n - 1)‖ ^ (2 : ℝ≥0∞).toReal) =
          ∑' n : ℤ, ‖ξ (n - 1)‖ ^ (2 : ℝ≥0∞).toReal :=
      tsum_congr fun n ↦ by simp [hw (n - 1)]
    exact hcongr.trans ((Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ ‖ξ n‖ ^ (2 : ℝ≥0∞).toReal))

@[simp, grind =]
theorem bilateralWeightedShift_apply (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (ξ : L2Z) (n : ℤ) :
    bilateralWeightedShift w hw ξ n = w (n - 1) * ξ (n - 1) := rfl

@[simp, grind =]
theorem bilateralWeightedShift_symm_apply (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (ξ : L2Z) (n : ℤ) :
    (bilateralWeightedShift w hw).symm ξ n = star (w n) * ξ (n + 1) := rfl

/-- The inner conjugation automorphism `α_w(T) = U_w T U_w^*` on `ℬ(ℓ²(ℤ))` for a bilateral
weighted shift. -/
def bilateralWeightedShiftTwist (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (T : L2Z →L[ℂ] L2Z) :
    L2Z →L[ℂ] L2Z :=
  (bilateralWeightedShift w hw).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (bilateralWeightedShift w hw).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem bilateralWeightedShiftTwist_def (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T : L2Z →L[ℂ] L2Z) :
    bilateralWeightedShiftTwist w hw T =
      (bilateralWeightedShift w hw).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp (bilateralWeightedShift w hw).symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
  rfl

@[simp, grind =]
theorem bilateralWeightedShiftTwist_apply (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T : L2Z →L[ℂ] L2Z) (ξ : L2Z) :
    bilateralWeightedShiftTwist w hw T ξ =
      bilateralWeightedShift w hw (T ((bilateralWeightedShift w hw).symm ξ)) := rfl

theorem bilateralWeightedShiftTwist_mul (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T S : L2Z →L[ℂ] L2Z) :
    bilateralWeightedShiftTwist w hw (T * S) =
      bilateralWeightedShiftTwist w hw T * bilateralWeightedShiftTwist w hw S :=
  conj_clm_mul (bilateralWeightedShift w hw) T S

theorem bilateralWeightedShiftTwist_one (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    bilateralWeightedShiftTwist w hw (1 : L2Z →L[ℂ] L2Z) = 1 :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [bilateralWeightedShiftTwist_apply]

theorem norm_bilateralWeightedShiftTwist (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T : L2Z →L[ℂ] L2Z) : ‖bilateralWeightedShiftTwist w hw T‖ = ‖T‖ :=
  norm_conj_clm (bilateralWeightedShift w hw) T

/-- The bounded linear twisting automorphism `α_w : ℬ(ℓ²(ℤ)) →L[ℂ] ℬ(ℓ²(ℤ))`. -/
def bilateralWeightedShiftTwistCLM (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (L2Z →L[ℂ] L2Z) →L[ℂ] (L2Z →L[ℂ] L2Z) :=
  LinearMap.mkContinuous
    { toFun := bilateralWeightedShiftTwist w hw
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by
        simp [bilateralWeightedShiftTwist_apply]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ξ ↦ by
        simp [bilateralWeightedShiftTwist_apply] }
    1 fun T ↦ by
      change ‖bilateralWeightedShiftTwist w hw T‖ ≤ 1 * ‖T‖
      rw [one_mul, norm_bilateralWeightedShiftTwist]

@[simp, grind =]
theorem bilateralWeightedShiftTwistCLM_apply (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (T : L2Z →L[ℂ] L2Z) :
    bilateralWeightedShiftTwistCLM w hw T = bilateralWeightedShiftTwist w hw T := rfl

/-- `(ℬ(ℓ²(ℤ)), [·, ·]_{α_w}, α_w)` is a Hom--Lie Banach algebra for any unimodular bilateral
weighted shift. -/
theorem isHomLie_bilateralWeightedShiftTwist (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    (HomBanachBracketAlgebra.ofBanachAlgebra
      (L2Z →L[ℂ] L2Z) (bilateralWeightedShiftTwistCLM w hw)).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_map_mul
    (L2Z →L[ℂ] L2Z) (bilateralWeightedShiftTwistCLM w hw)
    (bilateralWeightedShiftTwist_mul w hw)

/-- On `ℬ(ℓ²(ℤ))`, scalar multiples `c • 1` are nonzero fixed points of
`bilateralWeightedShiftTwist w hw`. -/
theorem bilateralWeightedShiftTwist_smul_one (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (c : ℂ) :
    bilateralWeightedShiftTwist w hw (c • (1 : L2Z →L[ℂ] L2Z)) = c • (1 : L2Z →L[ℂ] L2Z) :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [bilateralWeightedShiftTwist_apply]

/-- When `X = c • 1`, `bilateralWeightedShiftTwistCLM w hw` commutes with
`adTwisted (bilateralWeightedShiftTwistCLM w hw) X`. -/
theorem bilateralWeightedShiftTwistCLM_comm_adTwisted_smul_one
    (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) (c : ℂ) :
    (bilateralWeightedShiftTwistCLM w hw).comp
        (adTwisted (bilateralWeightedShiftTwistCLM w hw) (c • (1 : L2Z →L[ℂ] L2Z))) =
      (adTwisted (bilateralWeightedShiftTwistCLM w hw) (c • (1 : L2Z →L[ℂ] L2Z))).comp
        (bilateralWeightedShiftTwistCLM w hw) :=
  adTwisted_comm_twist_of_map_mul (bilateralWeightedShiftTwistCLM w hw)
    (bilateralWeightedShiftTwist_mul w hw)
    (bilateralWeightedShiftTwist_smul_one w hw c)

/-- Non-fixity of non-scalar diagonal Laurent multipliers under `bilateralWeightedShiftTwist`
(§5.3): scalar operators `c • 1` are shift-invariant because `w_n * star w_n = 1`, whereas
`laurentMul π` (`X e_n = (-1)^n e_n`) is negated (`α_w(M_π) e₀ = -e₀ ≠ e₀`). -/
theorem bilateralWeightedShiftTwist_laurentMul_ne (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    bilateralWeightedShiftTwist w hw (laurentMul Real.pi) ≠ laurentMul Real.pi := by
  intro h
  have h0 := congrArg (fun L : L2Z →L[ℂ] L2Z ↦ L (lp.single (2 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)) 0) h
  simp only [bilateralWeightedShiftTwist_apply, bilateralWeightedShift_apply, laurentMul_apply,
    bilateralWeightedShift_symm_apply, zero_sub, Int.reduceNeg, neg_add_cancel, lp.single_apply,
    Pi.single_apply, ↓reduceIte, mul_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero,
    Complex.exp_zero] at h0
  have hw_prod : w (-1) * star (w (-1)) = 1 := by
    rw [mul_comm]
    exact star_mul_self_of_norm_eq_one (hw (-1))
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) * (-1)) = -1 := by
    have ha : Complex.I * (Real.pi : ℂ) * (-1) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [mul_comm (Complex.exp _), ← mul_assoc, hw_prod, one_mul, hexp] at h0
  norm_num at h0

end WeightedShift

end

end Papers.arxiv_2511_21026
