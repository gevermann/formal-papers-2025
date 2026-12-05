module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.RelativeMotionDynamics
public import Papers.arxiv_2512_18984.RemainderAndLinearBound
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Hessian Bilinear Forms, Reshaped Hessian Matrices, Matrix Norms, and Tube Taylor Bounds

Formalizes Section 5.4 (`sections/experimental_results.tex`, Eq. `eq:hessian_norms`) and its link
to the uniform tubular Hessian remainder bound (`eq:remainder_bound` in `sections/appendix.tex`)
from `arXiv:2512.18984v1`, under standard Lean axioms:

* **Second-order Hessian bilinear evaluation**: `hessianBilinearEval`, standard-basis expansion
  `hessianBilinearEval_eq_sum`, and `C²` symmetry `hessianBilinearEval_symm`.
* **Matrix norms (`eq:hessian_norms`)**: Euclidean `ℓ²` operator norm `matOpNorm`, Frobenius norm
  `matFrobNorm`, spectral radius `matSpecRadius`, the comparison chain `matNorm_chain`
  (`‖A‖_spec ≤ ‖A‖_oper ≤ ‖A‖_frob ≤ √|n| ‖A‖_oper`), symmetry coincidence
  `matSpecRadius_eq_matOpNorm_of_isSymm`, and continuity of `matOpNorm` and `matFrobNorm`.
* **Reshaped Hessian matrices**: coordinate Hessian matrices `componentHessianMatrix` (`n × n`
  matrix `[∂²f_i / (∂ξ_j ∂ξ_k)]_{j,k}`) and directional Hessian linear maps
  `directionalHessianMatrix` (`v ↦ ∇²f(x)[v, w]`, so `directionalHessianMatrix f x v *ᵥ v =
  hessianBilinearEval f x v v`), symmetry `componentHessianMatrix_isSymm`, dot-product
  representations, and two-sided norm bridges to `fderiv ℝ (fderiv ℝ f) x`.
* **Uniform tube bounds `H(ρ)` and second-order Taylor remainder bounds**: both on
  `EuclideanSpace ℝ (Fin n)` (via Frobenius / operator matrix norms) and on `Fin n → ℝ` with
  explicit tube envelopes `hessianOpTubeBound`, `hessianFrobTubeBound`, and
  `hessianSpecTubeBound` constructed from `componentHessianMatrix` norms.
* **Third-order circular CWH Hessian structure**: `C²` smoothness `contDiff_cwhThirdOrderBlockRHS`,
  complete vanishing of velocity-direction second derivatives
  (`cwhThirdOrderBlockRHS_sndFDeriv_vel_zero` and
  `componentHessianMatrix_cwhThirdOrderBlockRHS_vel_entry_eq_zero`), and vanishing of position-row
  Hessian matrices (`componentHessianMatrix_cwhThirdOrderBlockRHS_pos_eq_zero`).

## Main declarations

* `Papers.arxiv_2512_18984.hessianBilinearEval`,
  `Papers.arxiv_2512_18984.hessianBilinearEval_eq_sum`,
  `Papers.arxiv_2512_18984.hessianBilinearEval_symm`.
* `Papers.arxiv_2512_18984.matOpNorm`, `Papers.arxiv_2512_18984.matFrobNorm`,
  `Papers.arxiv_2512_18984.matSpecRadius`, `Papers.arxiv_2512_18984.matNorm_chain`,
  `Papers.arxiv_2512_18984.matSpecRadius_eq_matOpNorm_of_isSymm`.
* `Papers.arxiv_2512_18984.componentHessianMatrix`,
  `Papers.arxiv_2512_18984.directionalHessianMatrix`,
  `Papers.arxiv_2512_18984.directionalHessianMatrix_mulVec`,
  `Papers.arxiv_2512_18984.componentHessianMatrix_isSymm`,
  `Papers.arxiv_2512_18984.matSpecRadius_componentHessianMatrix`,
  `Papers.arxiv_2512_18984.hessianBilinearEval_coord_eq_dotProduct`,
  `Papers.arxiv_2512_18984.norm_sndFDeriv_le_nat_mul_maxComponentHessianOpNorm`,
  `Papers.arxiv_2512_18984.matOpNorm_componentHessianMatrix_le`.
* `Papers.arxiv_2512_18984.euclideanLift`,
  `Papers.arxiv_2512_18984.hessianOpTubeBound`,
  `Papers.arxiv_2512_18984.hessianFrobTubeBound`,
  `Papers.arxiv_2512_18984.hessianSpecTubeBound`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_euclideanLift_le_of_frobTube`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_of_hessianOpTubeBound`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_of_hessianFrobTubeBound`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_of_hessianSpecTubeBound`.
* `Papers.arxiv_2512_18984.velEmbed`, `Papers.arxiv_2512_18984.contDiff_cwhThirdOrderBlockRHS`,
  `Papers.arxiv_2512_18984.cwhThirdOrderBlockRHS_sndFDeriv_vel_zero`,
  `Papers.arxiv_2512_18984.componentHessianMatrix_cwhThirdOrderBlockRHS_pos_eq_zero`,
  `Papers.arxiv_2512_18984.componentHessianMatrix_cwhThirdOrderBlockRHS_vel_entry_eq_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2512_18984

section HessianBilinearAndMatrixNorms

/-- Second-order Hessian bilinear evaluation `∇²f(x)[v, w]` of `f : (Fin n → ℝ) → (Fin n → ℝ)`
at `x` along directions `v, w` (`§5.4`). -/
noncomputable def hessianBilinearEval {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x v w : Fin n → ℝ) : Fin n → ℝ :=
  fderiv ℝ (fderiv ℝ f) x v w

/-- Definitional characterization of `hessianBilinearEval`. -/
theorem hessianBilinearEval_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) :
    hessianBilinearEval f x v w = fderiv ℝ (fderiv ℝ f) x v w := rfl

/-- Coordinate bilinear expansion of `hessianBilinearEval` over the standard basis of `Fin n → ℝ`:
`∇²f(x)[v, w] = ∑ j, ∑ k, (v j * w k) • ∇²f(x)[e_j, e_k]`. -/
theorem hessianBilinearEval_eq_sum {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) :
    hessianBilinearEval f x v w =
      ∑ j : Fin n, ∑ k : Fin n,
        (v j * w k) • hessianBilinearEval f x (Pi.single j 1) (Pi.single k 1) := by
  have hv : v = ∑ j : Fin n, v j • Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ k : Fin n, w k • Pi.single (M := fun _ : Fin n ↦ ℝ) k 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hessianBilinearEval_def]
  have step1 : fderiv ℝ (fderiv ℝ f) x v w =
      ∑ j : Fin n, v j • fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) w := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply]
  rw [step1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, hessianBilinearEval_def]

/-- Symmetry of the Hessian bilinear form for any `C²` map `f : (Fin n → ℝ) → (Fin n → ℝ)` at `x`
(`ContDiffAt.isSymmSndFDerivAt`). -/
theorem hessianBilinearEval_symm {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (v w : Fin n → ℝ) :
    hessianBilinearEval f x v w = hessianBilinearEval f x w v :=
  (hf.isSymmSndFDerivAt (by simp)).eq v w

/-- Euclidean `ℓ²` operator norm `‖A‖_oper` on `Matrix n n ℝ` (`eq:hessian_norms`). -/
noncomputable def matOpNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Frobenius norm `‖A‖_frob` on `Matrix n n ℝ` (`eq:hessian_norms`). -/
noncomputable def matFrobNorm {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  @Norm.norm (Matrix n n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Spectral radius `‖A‖_spec` on `Matrix n n ℝ` (`eq:hessian_norms`). -/
noncomputable def matSpecRadius {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  Matrix.realSpectralRadius A

/-- Definitional characterization of `matOpNorm`. -/
theorem matOpNorm_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    matOpNorm A = @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

/-- Definitional characterization of `matFrobNorm`. -/
theorem matFrobNorm_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matFrobNorm A = @Norm.norm (Matrix n n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := rfl

/-- Definitional characterization of `matSpecRadius`. -/
theorem matSpecRadius_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matSpecRadius A = Matrix.realSpectralRadius A := rfl

/-- Nonnegativity of `matOpNorm`. -/
theorem matOpNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    0 ≤ matOpNorm A := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

/-- Nonnegativity of `matFrobNorm`. -/
theorem matFrobNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ matFrobNorm A := by
  open scoped Matrix.Norms.Frobenius in exact norm_nonneg A

/-- Nonnegativity of `matSpecRadius`. -/
theorem matSpecRadius_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    0 ≤ matSpecRadius A :=
  Matrix.realSpectralRadius_nonneg A

/-- The Euclidean operator norm of the zero matrix is `0`. -/
@[simp]
theorem matOpNorm_zero {n : Type*} [Fintype n] [DecidableEq n] :
    matOpNorm (0 : Matrix n n ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in exact norm_zero

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp]
theorem matFrobNorm_zero {n : Type*} [Fintype n] :
    matFrobNorm (0 : Matrix n n ℝ) = 0 := by
  open scoped Matrix.Norms.Frobenius in exact norm_zero

/-- The spectral radius of the zero matrix is `0`. -/
@[simp]
theorem matSpecRadius_zero {n : Type*} [Fintype n] :
    matSpecRadius (0 : Matrix n n ℝ) = 0 :=
  Matrix.realSpectralRadius_zero

/-- Squared Frobenius norm equals the sum of squared entries `∑ i, ∑ j, A i j ^ 2`. -/
theorem matFrobNorm_sq_eq_sum {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matFrobNorm A ^ 2 = ∑ i : n, ∑ j : n, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖A‖ ^ 2 = ∑ i : n, ∑ j : n, A i j ^ 2
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Frobenius norm in explicit square-root sum-of-squares form (`eq:hessian_norms`). -/
theorem matFrobNorm_eq_sqrt_sum {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matFrobNorm A = Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) := by
  rw [← matFrobNorm_sq_eq_sum A, Real.sqrt_sq (matFrobNorm_nonneg A)]

/-- Euclidean `ℓ²` operator-norm amplification bound `‖A x‖₂ ≤ matOpNorm A * ‖x‖₂`. -/
theorem matOpNorm_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ x)‖ ≤ matOpNorm A * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in exact A.l2_opNorm_mulVec x

/-- Characterization of `matOpNorm A ≤ C` via Euclidean `ℓ²` action on `EuclideanSpace ℝ n`. -/
theorem matOpNorm_le_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ n, ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ x)‖ ≤ C * ‖x‖) :
    matOpNorm A ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [matOpNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).opNorm_le_bound hC h

/-- Spectral radius is bounded above by the Euclidean operator norm:
`matSpecRadius A ≤ matOpNorm A` (`§5.4`). -/
theorem matSpecRadius_le_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    matSpecRadius A ≤ matOpNorm A := by
  have hop_nn : 0 ≤ matOpNorm A := matOpNorm_nonneg A
  have hof : ENNReal.ofReal (matSpecRadius A) ≤ ENNReal.ofReal (matOpNorm A) := by
    rw [matSpecRadius_def, A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    let vRe : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm fun j ↦ (v j).re
    let vIm : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm fun j ↦ (v j).im
    have hnorm_v : ∑ i : n, ‖v i‖ ^ 2 = ‖vRe‖ ^ 2 + ‖vIm‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [vRe, vIm, sq]
    have hnorm_Av :
        ‖z‖ ^ 2 * (‖vRe‖ ^ 2 + ‖vIm‖ ^ 2) =
          ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ vRe)‖ ^ 2 +
            ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ vIm)‖ ^ 2 := by
      rw [← hnorm_v, Finset.mul_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrFun hAv i
      have hre_eq : (z * v i).re = (A *ᵥ vRe) i := by
        simpa [Matrix.mulVec, dotProduct, vRe] using (congrArg Complex.re hi).symm
      have him_eq : (z * v i).im = (A *ᵥ vIm) i := by
        simpa [Matrix.mulVec, dotProduct, vIm] using (congrArg Complex.im hi).symm
      rw [← mul_pow, ← norm_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        hre_eq, him_eq]
      simp [sq]
    have hbd_re := pow_le_pow_left₀ (norm_nonneg _) (matOpNorm_mulVec_le A vRe) 2
    have hbd_im := pow_le_pow_left₀ (norm_nonneg _) (matOpNorm_mulVec_le A vIm) 2
    have hsq_le : ‖z‖ ^ 2 * (‖vRe‖ ^ 2 + ‖vIm‖ ^ 2) ≤
        matOpNorm A ^ 2 * (‖vRe‖ ^ 2 + ‖vIm‖ ^ 2) := by linarith [hbd_re, hbd_im]
    have hpos_v : 0 < ‖vRe‖ ^ 2 + ‖vIm‖ ^ 2 := by
      rw [← hnorm_v]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i₀))
    have hz_le : ‖z‖ ≤ matOpNorm A :=
      (sq_le_sq₀ (norm_nonneg z) hop_nn).mp (le_of_mul_le_mul_right hsq_le hpos_v)
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hz_le
  exact (ENNReal.ofReal_le_ofReal_iff hop_nn).mp hof

/-- Euclidean operator norm is bounded above by the Frobenius norm:
`matOpNorm A ≤ matFrobNorm A` (`§5.4`). -/
theorem matOpNorm_le_matFrobNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    matOpNorm A ≤ matFrobNorm A := by
  refine matOpNorm_le_bound A (matFrobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matFrobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, matFrobNorm_sq_eq_sum]
  have hrow : ∀ i : n, ((A *ᵥ x) i) ^ 2 ≤ (∑ j : n, A i j ^ 2) * ‖x‖ ^ 2 := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  calc
    ∑ i : n, ((A *ᵥ x) i) ^ 2
        ≤ ∑ i : n, (∑ j : n, A i j ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : n, ∑ j : n, A i j ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm

/-- Frobenius norm is bounded above by `√|n| * matOpNorm A` (`§5.4`). -/
theorem matFrobNorm_le_sqrt_card_mul_matOpNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    matFrobNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * matOpNorm A :=
  Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

/-- Combined norm comparison chain `‖A‖_spec ≤ ‖A‖_oper ≤ ‖A‖_frob ≤ √|n| ‖A‖_oper` (`§5.4`). -/
theorem matNorm_chain {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    matSpecRadius A ≤ matOpNorm A ∧
      matOpNorm A ≤ matFrobNorm A ∧
      matFrobNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * matOpNorm A :=
  ⟨matSpecRadius_le_matOpNorm A, matOpNorm_le_matFrobNorm A,
    matFrobNorm_le_sqrt_card_mul_matOpNorm A⟩

/-- For any real symmetric matrix `A`, the spectral radius equals the Euclidean operator norm:
`matSpecRadius A = matOpNorm A` (`§5.4`). -/
theorem matSpecRadius_eq_matOpNorm_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    matSpecRadius A = matOpNorm A := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    simp
  · let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    have hop_eq : matOpNorm A = ‖hH.eigenvalues‖ := by
      open scoped Matrix.Norms.L2Operator in exact hH.l2_opNorm_eq_norm_eigenvalues
    have hnorm_sup : ‖hH.eigenvalues‖ =
        Finset.univ.sup' Finset.univ_nonempty fun i : n ↦ |hH.eigenvalues i| := by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
        · obtain ⟨i₀⟩ := hNonempty
          exact (abs_nonneg _).trans
            (Finset.le_sup' (fun j : n ↦ |hH.eigenvalues j|) (Finset.mem_univ i₀))
        · rw [Real.norm_eq_abs]
          exact Finset.le_sup' (fun j : n ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
      · exact Finset.sup'_le _ _ fun i _ ↦ by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm hH.eigenvalues i
    rw [matSpecRadius_def, hA.realSpectralRadius_eq_max_abs_eigenvalues, hop_eq, hnorm_sup]

/-- Continuity of `matFrobNorm` with respect to the product topology on `Matrix n n ℝ`. -/
theorem continuous_matFrobNorm {n : Type*} [Fintype n] :
    Continuous (matFrobNorm : Matrix n n ℝ → ℝ) := by
  have heq : (matFrobNorm : Matrix n n ℝ → ℝ) =
      fun A ↦ Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2) := funext matFrobNorm_eq_sqrt_sum
  rw [heq]
  fun_prop

/-- Continuity of `matOpNorm` with respect to the product topology on `Matrix n n ℝ`. -/
theorem continuous_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (matOpNorm : Matrix n n ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hcont_frob : ContinuousAt (fun B : Matrix n n ℝ ↦ matFrobNorm (B - A)) A :=
    continuous_matFrobNorm.continuousAt.comp (continuous_id.sub continuous_const).continuousAt
  have h0 : matFrobNorm (A - A) = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_frob ε hε
  refine ⟨δ, hδ_pos, fun {B} hBA ↦ ?_⟩
  have hdiff : |matOpNorm B - matOpNorm A| ≤ matOpNorm (B - A) := by
    rw [matOpNorm_def, matOpNorm_def, matOpNorm_def]
    exact @abs_norm_sub_norm_le (Matrix n n ℝ)
      Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup B A
  have hfrob_lt : matFrobNorm (B - A) < ε := by
    have hb := hδ hBA
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (matFrobNorm_nonneg _)] at hb
    exact hb
  rw [Real.dist_eq]
  exact hdiff.trans_lt ((matOpNorm_le_matFrobNorm (B - A)).trans_lt hfrob_lt)

end HessianBilinearAndMatrixNorms

section ReshapedHessianMatrices

/-- Componentwise `n × n` Hessian matrix `[∂²f_i / (∂ξ_j ∂ξ_k)(x)]_{j,k}` for the `i`-th
coordinate of `f : (Fin n → ℝ) → (Fin n → ℝ)` (`§5.4`). -/
noncomputable def componentHessianMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ hessianBilinearEval f x (Pi.single j 1) (Pi.single k 1) i

/-- Definitional characterization of `componentHessianMatrix`. -/
theorem componentHessianMatrix_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    componentHessianMatrix f x i =
      Matrix.of fun j k ↦ hessianBilinearEval f x (Pi.single j 1) (Pi.single k 1) i := rfl

/-- Entrywise evaluation of `componentHessianMatrix`. -/
@[simp, grind =]
lemma componentHessianMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i j k : Fin n) :
    componentHessianMatrix f x i j k =
      hessianBilinearEval f x (Pi.single j 1) (Pi.single k 1) i := rfl

/-- Directional `n × n` Hessian matrix `v ↦ ∇²f(x)[v, w]` (`§5.4`, where `w = v` yields
`directionalHessianMatrix f x v *ᵥ v = hessianBilinearEval f x v v`). -/
noncomputable def directionalHessianMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ hessianBilinearEval f x (Pi.single j 1) w i

/-- Definitional characterization of `directionalHessianMatrix`. -/
theorem directionalHessianMatrix_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x w : Fin n → ℝ) :
    directionalHessianMatrix f x w =
      Matrix.of fun i j ↦ hessianBilinearEval f x (Pi.single j 1) w i := rfl

/-- Entrywise evaluation of `directionalHessianMatrix`. -/
@[simp, grind =]
lemma directionalHessianMatrix_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x w : Fin n → ℝ) (i j : Fin n) :
    directionalHessianMatrix f x w i j = hessianBilinearEval f x (Pi.single j 1) w i := rfl

/-- Matrix-vector action of `directionalHessianMatrix f x w` on `v` equals
`hessianBilinearEval f x v w` (`§5.4`). -/
@[simp]
theorem directionalHessianMatrix_mulVec {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x w v : Fin n → ℝ) :
    directionalHessianMatrix f x w *ᵥ v = hessianBilinearEval f x v w := by
  have hv : v = ∑ j : Fin n, v j • Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, directionalHessianMatrix_apply]
  conv_rhs => rw [hv]
  rw [hessianBilinearEval_def]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (v _)]
  rfl

/-- Diagonal evaluation `directionalHessianMatrix f x v *ᵥ v = hessianBilinearEval f x v v`
(`§5.4`). -/
theorem directionalHessianMatrix_mulVec_self {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x v : Fin n → ℝ) :
    directionalHessianMatrix f x v *ᵥ v = hessianBilinearEval f x v v :=
  directionalHessianMatrix_mulVec f x v v

/-- For any `C²` map `f` at `x`, each component Hessian matrix `componentHessianMatrix f x i`
is symmetric (`§5.4`). -/
theorem componentHessianMatrix_isSymm {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    (componentHessianMatrix f x i).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, componentHessianMatrix_apply]
  exact congrFun (hessianBilinearEval_symm hf (Pi.single k 1) (Pi.single j 1)) i

/-- For any `C²` map `f` at `x`, the spectral radius of `componentHessianMatrix f x i` equals
its Euclidean `ℓ²` operator norm (`§5.4`). -/
theorem matSpecRadius_componentHessianMatrix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    matSpecRadius (componentHessianMatrix f x i) =
      matOpNorm (componentHessianMatrix f x i) :=
  matSpecRadius_eq_matOpNorm_of_isSymm (componentHessianMatrix_isSymm hf i)

/-- Quadratic/bilinear coordinate identity via `componentHessianMatrix`:
`∇²f(x)[v, w]_i = v ⬝ᵥ (componentHessianMatrix f x i *ᵥ w)` (`§5.4`). -/
theorem hessianBilinearEval_coord_eq_dotProduct {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x v w : Fin n → ℝ) (i : Fin n) :
    hessianBilinearEval f x v w i = v ⬝ᵥ (componentHessianMatrix f x i *ᵥ w) := by
  rw [hessianBilinearEval_eq_sum f x v w]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    componentHessianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Row-wise link between `directionalHessianMatrix` and `componentHessianMatrix`:
the `i`-th row of `directionalHessianMatrix f x w` is `componentHessianMatrix f x i *ᵥ w`. -/
theorem directionalHessianMatrix_row_eq_mulVec {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x w : Fin n → ℝ) (i : Fin n) :
    directionalHessianMatrix f x w i = componentHessianMatrix f x i *ᵥ w := by
  ext j
  simp only [directionalHessianMatrix_apply, Matrix.mulVec, dotProduct,
    componentHessianMatrix_apply]
  have hw : w = ∑ k : Fin n, w k • Pi.single (M := fun _ : Fin n ↦ ℝ) k 1 := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [hessianBilinearEval_def]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hessianBilinearEval_def, mul_comm (w _)]

/-- Coordinate evaluation via `directionalHessianMatrix`:
`∇²f(x)[v, w]_i = (directionalHessianMatrix f x w *ᵥ v) i`. -/
theorem hessianBilinearEval_coord_eq_directional_mulVec {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) (i : Fin n) :
    hessianBilinearEval f x v w i = (directionalHessianMatrix f x w *ᵥ v) i := by
  rw [directionalHessianMatrix_mulVec]

/-- Dot-product pairing with `directionalHessianMatrix`:
`y ⬝ᵥ (directionalHessianMatrix f x w *ᵥ v) = y ⬝ᵥ hessianBilinearEval f x v w`. -/
theorem dotProduct_directionalHessianMatrix_mulVec {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x y v w : Fin n → ℝ) :
    y ⬝ᵥ (directionalHessianMatrix f x w *ᵥ v) = y ⬝ᵥ hessianBilinearEval f x v w := by
  rw [directionalHessianMatrix_mulVec]

private lemma norm_euclidean_symm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma abs_dotProduct_le_euclidean {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
  let u₂ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm u
  let v₂ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hinner : @inner ℝ _ _ u₂ v₂ = u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u₂, v₂, dotProduct_comm]
  rw [← hinner]
  exact abs_real_inner_le_norm u₂ v₂

private lemma norm_pi_le_norm_euclidean {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm v) i

private lemma norm_euclidean_le_sqrt_card_mul_norm_pi {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_euclidean_symm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i : Fin n, v i ^ 2 ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm v i)
    _ = (n : ℝ) * ‖v‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Entrywise coordinate Hessian bound in Euclidean coordinates via `matOpNorm`:
`|∇²f(x)[v, w]_i| ≤ matOpNorm (componentHessianMatrix f x i) * ‖e₂.symm v‖ * ‖e₂.symm w‖`. -/
theorem abs_hessianBilinearEval_coord_le_matOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) (i : Fin n) :
    |hessianBilinearEval f x v w i| ≤
      matOpNorm (componentHessianMatrix f x i) *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ := by
  rw [hessianBilinearEval_coord_eq_dotProduct]
  have hcs := abs_dotProduct_le_euclidean v (componentHessianMatrix f x i *ᵥ w)
  have hop := matOpNorm_mulVec_le (componentHessianMatrix f x i)
    ((EuclideanSpace.equiv (Fin n) ℝ).symm w)
  have h1 : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (componentHessianMatrix f x i *ᵥ w)‖ ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
        (matOpNorm (componentHessianMatrix f x i) *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖) :=
    mul_le_mul_of_nonneg_left hop (norm_nonneg _)
  exact hcs.trans (h1.trans_eq (by ring))

/-- Entrywise coordinate Hessian bound in `Fin n → ℝ` sup-norm via `matOpNorm`:
`|∇²f(x)[v, w]_i| ≤ (n : ℝ) * matOpNorm (componentHessianMatrix f x i) * ‖v‖ * ‖w‖`. -/
theorem abs_hessianBilinearEval_coord_le_nat_mul_matOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) (i : Fin n) :
    |hessianBilinearEval f x v w i| ≤
      (n : ℝ) * matOpNorm (componentHessianMatrix f x i) * ‖v‖ * ‖w‖ := by
  have h1 := abs_hessianBilinearEval_coord_le_matOpNorm f x v w i
  have hv := norm_euclidean_le_sqrt_card_mul_norm_pi v
  have hw := norm_euclidean_le_sqrt_card_mul_norm_pi w
  have hA_nn : 0 ≤ matOpNorm (componentHessianMatrix f x i) := matOpNorm_nonneg _
  have h2 : matOpNorm (componentHessianMatrix f x i) *
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ≤
      matOpNorm (componentHessianMatrix f x i) *
        (Real.sqrt (n : ℝ) * ‖v‖) * (Real.sqrt (n : ℝ) * ‖w‖) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left hv hA_nn)
      hw (norm_nonneg _)
      (mul_nonneg hA_nn (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  refine h1.trans (h2.trans_eq ?_)
  calc
    matOpNorm (componentHessianMatrix f x i) *
        (Real.sqrt (n : ℝ) * ‖v‖) * (Real.sqrt (n : ℝ) * ‖w‖)
      = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
          matOpNorm (componentHessianMatrix f x i) * ‖v‖ * ‖w‖ := by ring
    _ = (n : ℝ) * matOpNorm (componentHessianMatrix f x i) * ‖v‖ * ‖w‖ := by rw [hsq]

/-- Euclidean norm of `hessianBilinearEval f x v w` bounded by the root-sum-square of component
Hessian operator norms:
`‖e₂.symm (∇²f(x)[v, w])‖ ≤ √(∑ i, matOpNorm (componentHessianMatrix f x i) ^ 2) *
‖e₂.symm v‖ * ‖e₂.symm w‖`. -/
theorem norm_euclidean_hessianBilinearEval_le_sqrt_sum_matOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (hessianBilinearEval f x v w)‖ ≤
      Real.sqrt (∑ i : Fin n, matOpNorm (componentHessianMatrix f x i) ^ 2) *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ := by
  let S : ℝ := ∑ i : Fin n, matOpNorm (componentHessianMatrix f x i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg _)) (norm_nonneg _))).mp ?_
  rw [norm_euclidean_symm_sq, mul_pow, mul_pow, Real.sq_sqrt hS_nn]
  calc
    ∑ i : Fin n, hessianBilinearEval f x v w i ^ 2
        ≤ ∑ i : Fin n,
            (matOpNorm (componentHessianMatrix f x i) *
              ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ *
              ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (matOpNorm_nonneg _)
            (norm_nonneg _)) (norm_nonneg _))).mpr
            (abs_hessianBilinearEval_coord_le_matOpNorm f x v w i)
    _ = S * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ^ 2 := by
          simp only [S, mul_pow, ← Finset.sum_mul]

/-- Euclidean norm of `hessianBilinearEval f x v w` bounded via `directionalHessianMatrix f x w`:
`‖e₂.symm (∇²f(x)[v, w])‖ ≤ matOpNorm (directionalHessianMatrix f x w) * ‖e₂.symm v‖`. -/
theorem norm_euclidean_hessianBilinearEval_le_directional_matOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x v w : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (hessianBilinearEval f x v w)‖ ≤
      matOpNorm (directionalHessianMatrix f x w) *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
  rw [← directionalHessianMatrix_mulVec]
  exact matOpNorm_mulVec_le (directionalHessianMatrix f x w)
    ((EuclideanSpace.equiv (Fin n) ℝ).symm v)

/-- Frobenius norm of `directionalHessianMatrix f x w` bounded by component Hessian operator norms:
`matFrobNorm (directionalHessianMatrix f x w) ≤
√(∑ i, matOpNorm (componentHessianMatrix f x i) ^ 2) * ‖e₂.symm w‖`. -/
theorem matFrobNorm_directionalHessianMatrix_le {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x w : Fin n → ℝ) :
    matFrobNorm (directionalHessianMatrix f x w) ≤
      Real.sqrt (∑ i : Fin n, matOpNorm (componentHessianMatrix f x i) ^ 2) *
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ := by
  let S : ℝ := ∑ i : Fin n, matOpNorm (componentHessianMatrix f x i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (matFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [matFrobNorm_sq_eq_sum, mul_pow, Real.sq_sqrt hS_nn]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, directionalHessianMatrix f x w i j ^ 2 ≤
        matOpNorm (componentHessianMatrix f x i) ^ 2 *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ^ 2 := fun i ↦ by
    have hr := directionalHessianMatrix_row_eq_mulVec f x w i
    have hnorm_sq : ∑ j : Fin n, directionalHessianMatrix f x w i j ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (componentHessianMatrix f x i *ᵥ w)‖ ^ 2 := by
      rw [← hr, norm_euclidean_symm_sq]
    rw [hnorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (matOpNorm_mulVec_le (componentHessianMatrix f x i)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm w)) 2
  calc
    ∑ i : Fin n, ∑ j : Fin n, directionalHessianMatrix f x w i j ^ 2
        ≤ ∑ i : Fin n,
            matOpNorm (componentHessianMatrix f x i) ^ 2 *
              ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = S * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ^ 2 := by
          simp only [S, ← Finset.sum_mul]

/-- Maximum component Hessian operator norm `max_i ‖H_i(x)‖_oper` on `Fin n → ℝ`. -/
noncomputable def maxComponentHessianOpNorm {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, matOpNorm (componentHessianMatrix f x i)

/-- Maximum component Hessian Frobenius norm `max_i ‖H_i(x)‖_frob` on `Fin n → ℝ`. -/
noncomputable def maxComponentHessianFrobNorm {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, matFrobNorm (componentHessianMatrix f x i)

/-- Maximum component Hessian spectral radius `max_i ‖H_i(x)‖_spec` on `Fin n → ℝ`. -/
noncomputable def maxComponentHessianSpecRadius {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, matSpecRadius (componentHessianMatrix f x i)

/-- Nonnegativity of `maxComponentHessianOpNorm`. -/
theorem maxComponentHessianOpNorm_nonneg {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : 0 ≤ maxComponentHessianOpNorm f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxComponentHessianOpNorm]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hn⟩ (matOpNorm_nonneg _)

/-- Nonnegativity of `maxComponentHessianFrobNorm`. -/
theorem maxComponentHessianFrobNorm_nonneg {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : 0 ≤ maxComponentHessianFrobNorm f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxComponentHessianFrobNorm]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hn⟩ (matFrobNorm_nonneg _)

/-- Nonnegativity of `maxComponentHessianSpecRadius`. -/
theorem maxComponentHessianSpecRadius_nonneg {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : 0 ≤ maxComponentHessianSpecRadius f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxComponentHessianSpecRadius]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hn⟩ (matSpecRadius_nonneg _)

/-- Ordering between componentwise Hessian max-norms:
`maxComponentHessianSpecRadius f x ≤ maxComponentHessianOpNorm f x ≤
maxComponentHessianFrobNorm f x`. -/
theorem maxComponentHessian_norm_chain {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) :
    maxComponentHessianSpecRadius f x ≤ maxComponentHessianOpNorm f x ∧
      maxComponentHessianOpNorm f x ≤ maxComponentHessianFrobNorm f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxComponentHessianSpecRadius, maxComponentHessianOpNorm, maxComponentHessianFrobNorm]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨ciSup_mono (Finite.bddAbove_range _) fun i ↦ matSpecRadius_le_matOpNorm _,
      ciSup_mono (Finite.bddAbove_range _) fun i ↦ matOpNorm_le_matFrobNorm _⟩

/-- For `C²` `f` at `x`, `maxComponentHessianSpecRadius f x = maxComponentHessianOpNorm f x`. -/
theorem maxComponentHessianSpecRadius_eq_opNorm {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    maxComponentHessianSpecRadius f x = maxComponentHessianOpNorm f x := by
  simp only [maxComponentHessianSpecRadius, maxComponentHessianOpNorm,
    matSpecRadius_componentHessianMatrix hf]

/-- Operator norm bound on the Fréchet second derivative `fderiv ℝ (fderiv ℝ f) x` on `Fin n → ℝ`
in terms of `maxComponentHessianOpNorm`:
`‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (n : ℝ) * maxComponentHessianOpNorm f x`. -/
theorem norm_sndFDeriv_le_nat_mul_maxComponentHessianOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (n : ℝ) * maxComponentHessianOpNorm f x := by
  have hM_nn : 0 ≤ maxComponentHessianOpNorm f x := maxComponentHessianOpNorm_nonneg f x
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hM_nn) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn) (norm_nonneg v)) fun w ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hM_nn)
    (norm_nonneg v)) (norm_nonneg w))]
  intro i
  rw [Real.norm_eq_abs]
  have hi_le : matOpNorm (componentHessianMatrix f x i) ≤ maxComponentHessianOpNorm f x :=
    le_ciSup (Finite.bddAbove_range fun j : Fin n ↦ matOpNorm (componentHessianMatrix f x j)) i
  have hcoord := abs_hessianBilinearEval_coord_le_nat_mul_matOpNorm f x v w i
  rw [hessianBilinearEval_def] at hcoord
  refine hcoord.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi_le (Nat.cast_nonneg n)) (norm_nonneg v))
    (norm_nonneg w)

/-- Operator norm bound on `fderiv ℝ (fderiv ℝ f) x` via `directionalHessianMatrix`:
if `matOpNorm (directionalHessianMatrix f x w) ≤ C * ‖w‖` for all `w`, then
`‖fderiv ℝ (fderiv ℝ f) x‖ ≤ √n * C`. -/
theorem norm_sndFDeriv_le_sqrt_card_mul_directional_matOpNorm {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdir : ∀ w : Fin n → ℝ, matOpNorm (directionalHessianMatrix f x w) ≤ C * ‖w‖) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Real.sqrt (n : ℝ) * C := by
  have hsqC : 0 ≤ Real.sqrt (n : ℝ) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  refine ContinuousLinearMap.opNorm_le_bound _ hsqC fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsqC (norm_nonneg v)) fun w ↦ ?_
  have hpi := norm_pi_le_norm_euclidean (fderiv ℝ (fderiv ℝ f) x v w)
  have hdir_w := norm_euclidean_hessianBilinearEval_le_directional_matOpNorm f x v w
  rw [hessianBilinearEval_def] at hdir_w
  have hv := norm_euclidean_le_sqrt_card_mul_norm_pi v
  have h1 : matOpNorm (directionalHessianMatrix f x w) *
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ≤
      (C * ‖w‖) * (Real.sqrt (n : ℝ) * ‖v‖) :=
    mul_le_mul (hdir w) hv (norm_nonneg _) (mul_nonneg hC (norm_nonneg w))
  exact hpi.trans (hdir_w.trans (h1.trans_eq (by ring)))

/-- Reverse bound: the Euclidean `ℓ²` operator norm of each `componentHessianMatrix f x i`
is bounded above by the Fréchet second-derivative operator norm `‖fderiv ℝ (fderiv ℝ f) x‖`. -/
theorem matOpNorm_componentHessianMatrix_le {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    matOpNorm (componentHessianMatrix f x i) ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  refine matOpNorm_le_bound _ (norm_nonneg _) fun v₂ ↦ ?_
  let v : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ v₂
  let u : Fin n → ℝ := componentHessianMatrix f x i *ᵥ v
  by_cases hu : u = 0
  · have hzero :
        (EuclideanSpace.equiv (Fin n) ℝ).symm (componentHessianMatrix f x i *ᵥ v₂) = 0 := by
      change (EuclideanSpace.equiv (Fin n) ℝ).symm u = 0
      rw [hu, map_zero]
    rw [hzero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hu_pos : 0 < ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ :=
      norm_pos_iff.mpr fun h0 ↦ hu (by
        have h := congrArg (EuclideanSpace.equiv (Fin n) ℝ) h0
        simpa using h)
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2 = u ⬝ᵥ u := by
      rw [norm_euclidean_symm_sq]
      simp only [dotProduct, sq]
    have hdot : u ⬝ᵥ u = hessianBilinearEval f x u v i := by
      simpa [u] using (hessianBilinearEval_coord_eq_dotProduct f x u v i).symm
    have hpi_i : |hessianBilinearEval f x u v i| ≤ ‖hessianBilinearEval f x u v‖ :=
      norm_le_pi_norm (hessianBilinearEval f x u v) i
    have hop_f : ‖hessianBilinearEval f x u v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := by
      rw [hessianBilinearEval_def]
      exact ((fderiv ℝ (fderiv ℝ f) x u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm u) (norm_nonneg v))
    have hu_le : ‖u‖ ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ :=
      norm_pi_le_norm_euclidean u
    have hv_le : ‖v‖ ≤ ‖v₂‖ := by
      simpa [v] using norm_pi_le_norm_euclidean v
    have hsq_le : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2 ≤
        (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v₂‖) *
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ := by
      calc
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ^ 2
            = |hessianBilinearEval f x u v i| := by
              rw [hsq, hdot, abs_of_nonneg (by rw [← hdot, ← hsq]; exact sq_nonneg _)]
        _ ≤ ‖hessianBilinearEval f x u v‖ := hpi_i
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ := hop_f
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v₂‖) *
              ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ := by
            have h1 : ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ * ‖v‖ ≤
                ‖fderiv ℝ (fderiv ℝ f) x‖ *
                  ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ * ‖v₂‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)) hv_le
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact h1.trans_eq (by ring)
    change ‖(EuclideanSpace.equiv (Fin n) ℝ).symm u‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v₂‖
    exact le_of_mul_le_mul_right (hsq_le.trans_eq' (sq _)) hu_pos

/-- Reverse bound on `directionalHessianMatrix`:
`matOpNorm (directionalHessianMatrix f x w) ≤ √n * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖w‖`. -/
theorem matOpNorm_directionalHessianMatrix_le {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x w : Fin n → ℝ) :
    matOpNorm (directionalHessianMatrix f x w) ≤
      Real.sqrt (n : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖w‖ := by
  refine matOpNorm_le_bound _
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)) fun v₂ ↦ ?_
  let v : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ v₂
  have hmul : directionalHessianMatrix f x w *ᵥ v₂ = hessianBilinearEval f x v w :=
    directionalHessianMatrix_mulVec f x w v
  rw [hmul]
  have heuc := norm_euclidean_le_sqrt_card_mul_norm_pi (hessianBilinearEval f x v w)
  have hop_f : ‖hessianBilinearEval f x v w‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖w‖ := by
    rw [hessianBilinearEval_def]
    exact ((fderiv ℝ (fderiv ℝ f) x v).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm v) (norm_nonneg w))
  have hv_le : ‖v‖ ≤ ‖v₂‖ := by simpa [v] using norm_pi_le_norm_euclidean v
  refine heuc.trans ?_
  calc
    Real.sqrt (n : ℝ) * ‖hessianBilinearEval f x v w‖
        ≤ Real.sqrt (n : ℝ) * (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hop_f (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (n : ℝ) * (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v₂‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)) (norm_nonneg _))
            (Real.sqrt_nonneg _)
    _ = Real.sqrt (n : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖w‖ * ‖v₂‖ := by ring

end ReshapedHessianMatrices

section HessianTubeTaylorBounds

/-- Euclidean `ℓ²` lift of `f : (Fin n → ℝ) → (Fin n → ℝ)` to `EuclideanSpace ℝ (Fin n)` via
`EuclideanSpace.equiv (Fin n) ℝ`. -/
noncomputable def euclideanLift {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun z ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (f (EuclideanSpace.equiv (Fin n) ℝ z))

/-- Definitional formula for `euclideanLift`. -/
theorem euclideanLift_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (z : EuclideanSpace ℝ (Fin n)) :
    euclideanLift f z =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (f (EuclideanSpace.equiv (Fin n) ℝ z)) := rfl

/-- `ContDiffOn ℝ 2` transfer from `f : (Fin n → ℝ) → (Fin n → ℝ)` on `Uopen` to
`euclideanLift f` on `(EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen`. -/
theorem contDiffOn_euclideanLift {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)}
    (hf : ContDiffOn ℝ 2 f Uopen) :
    ContDiffOn ℝ 2 (euclideanLift f) ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen) := by
  let e₂ := EuclideanSpace.equiv (Fin n) ℝ
  have h1 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ f (e₂ z)) (e₂ ⁻¹' Uopen) :=
    hf.comp e₂.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  exact e₂.symm.toContinuousLinearMap.contDiff.comp_contDiffOn h1

/-- Second Fréchet derivative of `euclideanLift f` evaluated on `v, w : EuclideanSpace ℝ (Fin n)`
recovers `e₂.symm (hessianBilinearEval f (e₂ z) (e₂ v) (e₂ w))`. -/
theorem fderiv_sndFDeriv_euclideanLift {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z))
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (euclideanLift f)) z v w =
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (hessianBilinearEval f
          (EuclideanSpace.equiv (Fin n) ℝ z)
          (EuclideanSpace.equiv (Fin n) ℝ v)
          (EuclideanSpace.equiv (Fin n) ℝ w)) := by
  let e₂ := EuclideanSpace.equiv (Fin n) ℝ
  let L₁ : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  let sandwich : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ L₁.comp (M.comp L₂)
        map_add' := fun M₁ M₂ ↦ by ext x; simp
        map_smul' := fun c M ↦ by ext x; simp }
      (‖L₁‖ * ‖L₂‖)
      fun M ↦ by
        calc
          ‖L₁.comp (M.comp L₂)‖ ≤ ‖L₁‖ * ‖M.comp L₂‖ := L₁.opNorm_comp_le _
          _ ≤ ‖L₁‖ * (‖M‖ * ‖L₂‖) :=
              mul_le_mul_of_nonneg_left (M.opNorm_comp_le L₂) (norm_nonneg L₁)
          _ = ‖L₁‖ * ‖L₂‖ * ‖M‖ := by ring
  have hev_cd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 f (L₂ y) :=
    L₂.continuous.continuousAt.eventually
      (hf.eventually (mt WithTop.coe_inj.mp (ENat.natCast_ne_top 2)))
  have hev_fd : fderiv ℝ (euclideanLift f) =ᶠ[𝓝 z] fun y ↦ sandwich (fderiv ℝ f (L₂ y)) := by
    filter_upwards [hev_cd] with y hy
    have hcomp : HasFDerivAt (fun x ↦ L₁ (f (L₂ x)))
        (L₁.comp ((fderiv ℝ f (L₂ y)).comp L₂)) y :=
      L₁.hasFDerivAt.comp y
        ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp y L₂.hasFDerivAt)
    exact hcomp.fderiv
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) (L₂ z) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_inner : HasFDerivAt (fun y ↦ fderiv ℝ f (L₂ y))
      ((fderiv ℝ (fderiv ℝ f) (L₂ z)).comp L₂) z :=
    hdiff2.hasFDerivAt.comp z L₂.hasFDerivAt
  have hd_outer : HasFDerivAt (fun y ↦ sandwich (fderiv ℝ f (L₂ y)))
      (sandwich.comp ((fderiv ℝ (fderiv ℝ f) (L₂ z)).comp L₂)) z :=
    sandwich.hasFDerivAt.comp z hd_inner
  have hd_lift : HasFDerivAt (fderiv ℝ (euclideanLift f))
      (sandwich.comp ((fderiv ℝ (fderiv ℝ f) (L₂ z)).comp L₂)) z :=
    hd_outer.congr_of_eventuallyEq hev_fd
  rw [hd_lift.fderiv]
  rfl

/-- Operator norm bound on `fderiv ℝ (fderiv ℝ (euclideanLift f)) z` from component Hessian
operator norms:
`‖fderiv ℝ (fderiv ℝ (euclideanLift f)) z‖ ≤
√(∑ i, matOpNorm (componentHessianMatrix f (e₂ z) i) ^ 2)`. -/
theorem norm_sndFDeriv_euclideanLift_le_sqrt_sum_matOpNorm {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {z : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z)) :
    ‖fderiv ℝ (fderiv ℝ (euclideanLift f)) z‖ ≤
      Real.sqrt (∑ i : Fin n,
        matOpNorm (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2) := by
  let S : ℝ := Real.sqrt (∑ i : Fin n,
    matOpNorm (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS_nn fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hS_nn (norm_nonneg v)) fun w ↦ ?_
  rw [fderiv_sndFDeriv_euclideanLift hf v w]
  have hbd := norm_euclidean_hessianBilinearEval_le_sqrt_sum_matOpNorm f
    (EuclideanSpace.equiv (Fin n) ℝ z)
    (EuclideanSpace.equiv (Fin n) ℝ v)
    (EuclideanSpace.equiv (Fin n) ℝ w)
  have hv : (EuclideanSpace.equiv (Fin n) ℝ).symm (EuclideanSpace.equiv (Fin n) ℝ v) = v :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v
  have hw : (EuclideanSpace.equiv (Fin n) ℝ).symm (EuclideanSpace.equiv (Fin n) ℝ w) = w :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply w
  simpa only [hv, hw, S] using hbd

/-- Operator norm bound on `fderiv ℝ (fderiv ℝ (euclideanLift f)) z` from component Hessian
Frobenius norms (`§5.4`). -/
theorem norm_sndFDeriv_euclideanLift_le_sqrt_sum_matFrobNorm {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {z : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z)) :
    ‖fderiv ℝ (fderiv ℝ (euclideanLift f)) z‖ ≤
      Real.sqrt (∑ i : Fin n,
        matFrobNorm (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2) := by
  refine (norm_sndFDeriv_euclideanLift_le_sqrt_sum_matOpNorm hf).trans (Real.sqrt_le_sqrt ?_)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact pow_le_pow_left₀ (matOpNorm_nonneg _) (matOpNorm_le_matFrobNorm _) 2

/-- Operator norm bound on `fderiv ℝ (fderiv ℝ (euclideanLift f)) z` from component Hessian
spectral radii (`§5.4`). -/
theorem norm_sndFDeriv_euclideanLift_le_sqrt_sum_matSpecRadius {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {z : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z)) :
    ‖fderiv ℝ (fderiv ℝ (euclideanLift f)) z‖ ≤
      Real.sqrt (∑ i : Fin n,
        matSpecRadius (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2) := by
  have heq : ∑ i : Fin n,
      matSpecRadius (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2 =
      ∑ i : Fin n,
        matOpNorm (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matSpecRadius_componentHessianMatrix hf i]
  rw [heq]
  exact norm_sndFDeriv_euclideanLift_le_sqrt_sum_matOpNorm hf

/-- **Euclidean Taylor remainder tube bound via matrix norms (`§5.4` + `eq:remainder_bound`)**:
if `f : (Fin n → ℝ) → (Fin n → ℝ)` is `C²` on an open set `Uopen` whose Euclidean preimage
contains `Metric.closedBall zRef ρ` (`0 ≤ ρ`) and the root-sum-square Frobenius norm of the
component Hessian matrices satisfies
`√(∑ i, matFrobNorm (componentHessianMatrix f (e₂ z) i) ^ 2) ≤ H` throughout `closedBall zRef ρ`,
then for every `zErr` with `‖zErr‖ ≤ ρ`,
`‖Convex.taylorRemainder (euclideanLift f) (zRef + zErr) zRef‖ ≤ (H / 2) * ‖zErr‖ ^ 2`. -/
theorem norm_taylorRemainder_euclideanLift_le_of_frobTube {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen)
    (hf : ContDiffOn ℝ 2 f Uopen) {zRef : EuclideanSpace ℝ (Fin n)} {ρ H : ℝ}
    (hρ : 0 ≤ ρ) (hsub : Metric.closedBall zRef ρ ⊆ (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen)
    (hH : ∀ z ∈ Metric.closedBall zRef ρ,
      Real.sqrt (∑ i : Fin n,
        matFrobNorm (componentHessianMatrix f (EuclideanSpace.equiv (Fin n) ℝ z) i) ^ 2) ≤ H)
    {zErr : EuclideanSpace ℝ (Fin n)} (hz : ‖zErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder (euclideanLift f) (zRef + zErr) zRef‖ ≤ (H / 2) * ‖zErr‖ ^ 2 := by
  have hU_euc : IsOpen ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen) :=
    hU.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hf_euc : ContDiffOn ℝ 2 (euclideanLift f) ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen) :=
    contDiffOn_euclideanLift hf
  refine norm_taylorRemainder_le_of_tube (fNat := fun _ ↦ euclideanLift f) (t := 0)
    hU_euc hf_euc hρ hsub (fun z hz_mem ↦ ?_) hz
  have hfz : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z) :=
    hf.contDiffAt (hU.mem_nhds (hsub hz_mem))
  exact (norm_sndFDeriv_euclideanLift_le_sqrt_sum_matFrobNorm hfz).trans (hH z hz_mem)

/-- **Euclidean Taylor remainder tube bound via directional Hessian operator norm**:
if `matOpNorm (directionalHessianMatrix f (e₂ z) (e₂ w)) ≤ H * ‖w‖` for all
`z ∈ Metric.closedBall zRef ρ` and `w : EuclideanSpace ℝ (Fin n)`, then
`‖Convex.taylorRemainder (euclideanLift f) (zRef + zErr) zRef‖ ≤ (H / 2) * ‖zErr‖ ^ 2`. -/
theorem norm_taylorRemainder_euclideanLift_le_of_directionalTube {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen)
    (hf : ContDiffOn ℝ 2 f Uopen) {zRef : EuclideanSpace ℝ (Fin n)} {ρ H : ℝ}
    (hρ : 0 ≤ ρ) (hH0 : 0 ≤ H)
    (hsub : Metric.closedBall zRef ρ ⊆ (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen)
    (hH : ∀ z ∈ Metric.closedBall zRef ρ, ∀ w : EuclideanSpace ℝ (Fin n),
      matOpNorm (directionalHessianMatrix f
        (EuclideanSpace.equiv (Fin n) ℝ z)
        (EuclideanSpace.equiv (Fin n) ℝ w)) ≤ H * ‖w‖)
    {zErr : EuclideanSpace ℝ (Fin n)} (hz : ‖zErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder (euclideanLift f) (zRef + zErr) zRef‖ ≤ (H / 2) * ‖zErr‖ ^ 2 := by
  have hU_euc : IsOpen ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen) :=
    hU.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hf_euc : ContDiffOn ℝ 2 (euclideanLift f) ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Uopen) :=
    contDiffOn_euclideanLift hf
  refine norm_taylorRemainder_le_of_tube (fNat := fun _ ↦ euclideanLift f) (t := 0)
    hU_euc hf_euc hρ hsub (fun z hz_mem ↦ ?_) hz
  have hfz : ContDiffAt ℝ 2 f (EuclideanSpace.equiv (Fin n) ℝ z) :=
    hf.contDiffAt (hU.mem_nhds (hsub hz_mem))
  refine ContinuousLinearMap.opNorm_le_bound _ hH0 fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH0 (norm_nonneg v)) fun w ↦ ?_
  rw [fderiv_sndFDeriv_euclideanLift hfz v w]
  have hdir := norm_euclidean_hessianBilinearEval_le_directional_matOpNorm f
    (EuclideanSpace.equiv (Fin n) ℝ z)
    (EuclideanSpace.equiv (Fin n) ℝ v)
    (EuclideanSpace.equiv (Fin n) ℝ w)
  have hv : (EuclideanSpace.equiv (Fin n) ℝ).symm (EuclideanSpace.equiv (Fin n) ℝ v) = v :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v
  rw [hv] at hdir
  refine hdir.trans ?_
  calc
    matOpNorm (directionalHessianMatrix f
        (EuclideanSpace.equiv (Fin n) ℝ z) (EuclideanSpace.equiv (Fin n) ℝ w)) * ‖v‖
        ≤ (H * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hH z hz_mem w) (norm_nonneg v)
    _ = H * ‖v‖ * ‖w‖ := by ring

/-- Explicit uniform tube constant `H_oper(ρ)` on `Metric.closedBall ξRef ρ` constructed from
component Hessian Euclidean operator norms:
`H_oper(ρ) = n * sup_{z ∈ closedBall ξRef ρ} max_i ‖H_i(z)‖_oper`. -/
noncomputable def hessianOpTubeBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  (n : ℝ) * sSup (maxComponentHessianOpNorm f '' Metric.closedBall ξRef ρ)

/-- Explicit uniform tube constant `H_frob(ρ)` on `Metric.closedBall ξRef ρ` constructed from
component Hessian Frobenius norms:
`H_frob(ρ) = n * sup_{z ∈ closedBall ξRef ρ} max_i ‖H_i(z)‖_frob`. -/
noncomputable def hessianFrobTubeBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  (n : ℝ) * sSup (maxComponentHessianFrobNorm f '' Metric.closedBall ξRef ρ)

/-- Explicit uniform tube constant `H_spec(ρ)` on `Metric.closedBall ξRef ρ` constructed from
component Hessian spectral radii:
`H_spec(ρ) = n * sup_{z ∈ closedBall ξRef ρ} max_i ‖H_i(z)‖_spec`. -/
noncomputable def hessianSpecTubeBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) : ℝ :=
  (n : ℝ) * sSup (maxComponentHessianSpecRadius f '' Metric.closedBall ξRef ρ)

/-- Definitional formula for `hessianOpTubeBound`. -/
theorem hessianOpTubeBound_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) :
    hessianOpTubeBound f ξRef ρ =
      (n : ℝ) * sSup (maxComponentHessianOpNorm f '' Metric.closedBall ξRef ρ) := rfl

/-- Definitional formula for `hessianFrobTubeBound`. -/
theorem hessianFrobTubeBound_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) :
    hessianFrobTubeBound f ξRef ρ =
      (n : ℝ) * sSup (maxComponentHessianFrobNorm f '' Metric.closedBall ξRef ρ) := rfl

/-- Definitional formula for `hessianSpecTubeBound`. -/
theorem hessianSpecTubeBound_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (ξRef : Fin n → ℝ) (ρ : ℝ) :
    hessianSpecTubeBound f ξRef ρ =
      (n : ℝ) * sSup (maxComponentHessianSpecRadius f '' Metric.closedBall ξRef ρ) := rfl

private lemma continuousOn_componentHessianMatrix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen) (hf : ContDiffOn ℝ 2 f Uopen) (i : Fin n) :
    ContinuousOn (fun z : Fin n → ℝ ↦ componentHessianMatrix f z i) Uopen := by
  change ContinuousOn (fun z : Fin n → ℝ ↦ fun j k ↦ componentHessianMatrix f z i j k) Uopen
  rw [continuousOn_pi]
  intro j
  rw [continuousOn_pi]
  intro k z hz
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) z :=
    (((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) le_rfl).fderiv_right
      (m := 0) le_rfl).continuousAt
  have hev1 :=
    (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single k 1)).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
        (Pi.single j 1)).continuous.continuousAt.comp hcont2)
  exact ((continuous_apply i).continuousAt.comp hev1).continuousWithinAt

private lemma ciSup_fin_eq_sup' {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    (⨆ i : Fin n, g i) = Finset.univ.sup' Finset.univ_nonempty g := by
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ Finset.le_sup' g (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Finite.bddAbove_range g) i

private lemma continuousOn_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → α → ℝ) {U : Set α}
    (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun x ↦ s.sup' hs fun i ↦ g i x) U := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun i ↦ g i x) =
        fun x ↦ g a x ⊔ (s.sup' hs fun i ↦ g i x) := by
      ext x; exact Finset.sup'_cons (H := hs) (f := fun i ↦ g i x)
    rw [heq]
    exact (hg a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_maxComponentHessianOpNorm {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen) (hf : ContDiffOn ℝ 2 f Uopen) :
    ContinuousOn (maxComponentHessianOpNorm f) Uopen := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : maxComponentHessianOpNorm f = fun _ ↦ 0 := by
      ext z; simp [maxComponentHessianOpNorm]
    rw [h0]
    exact continuousOn_const
  · have : NeZero n := ⟨hn.ne'⟩
    have heq : maxComponentHessianOpNorm f =
        fun z ↦ Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin n ↦ matOpNorm (componentHessianMatrix f z i) :=
      funext fun z ↦ ciSup_fin_eq_sup' fun i : Fin n ↦ matOpNorm (componentHessianMatrix f z i)
    rw [heq]
    exact continuousOn_finset_sup'_real Finset.univ Finset.univ_nonempty _ fun i _ ↦
      continuous_matOpNorm.comp_continuousOn (continuousOn_componentHessianMatrix hU hf i)

private lemma continuousOn_maxComponentHessianFrobNorm {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen) (hf : ContDiffOn ℝ 2 f Uopen) :
    ContinuousOn (maxComponentHessianFrobNorm f) Uopen := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : maxComponentHessianFrobNorm f = fun _ ↦ 0 := by
      ext z; simp [maxComponentHessianFrobNorm]
    rw [h0]
    exact continuousOn_const
  · have : NeZero n := ⟨hn.ne'⟩
    have heq : maxComponentHessianFrobNorm f =
        fun z ↦ Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin n ↦ matFrobNorm (componentHessianMatrix f z i) :=
      funext fun z ↦ ciSup_fin_eq_sup' fun i : Fin n ↦ matFrobNorm (componentHessianMatrix f z i)
    rw [heq]
    exact continuousOn_finset_sup'_real Finset.univ Finset.univ_nonempty _ fun i _ ↦
      continuous_matFrobNorm.comp_continuousOn (continuousOn_componentHessianMatrix hU hf i)

/-- Equality `hessianSpecTubeBound = hessianOpTubeBound` on any `C²` tube
`Metric.closedBall ξRef ρ ⊆ Uopen`. -/
theorem hessianSpecTubeBound_eq_opTubeBound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen) (hf : ContDiffOn ℝ 2 f Uopen)
    {ξRef : Fin n → ℝ} {ρ : ℝ} (hsub : Metric.closedBall ξRef ρ ⊆ Uopen) :
    hessianSpecTubeBound f ξRef ρ = hessianOpTubeBound f ξRef ρ := by
  simp only [hessianSpecTubeBound, hessianOpTubeBound]
  congr 2
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (maxComponentHessianSpecRadius_eq_opNorm
      (hf.contDiffAt (hU.mem_nhds (hsub hz)))).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, maxComponentHessianSpecRadius_eq_opNorm
      (hf.contDiffAt (hU.mem_nhds (hsub hz)))⟩

/-- Ordering `hessianOpTubeBound ≤ hessianFrobTubeBound` on any `C²` tube
`Metric.closedBall ξRef ρ ⊆ Uopen` (`0 ≤ ρ`). -/
theorem hessianOpTubeBound_le_frobTubeBound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen) (hf : ContDiffOn ℝ 2 f Uopen)
    {ξRef : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Metric.closedBall ξRef ρ ⊆ Uopen) :
    hessianOpTubeBound f ξRef ρ ≤ hessianFrobTubeBound f ξRef ρ := by
  have hcomp : IsCompact (Metric.closedBall ξRef ρ) := isCompact_closedBall ξRef ρ
  have hne : (Metric.closedBall ξRef ρ).Nonempty := ⟨ξRef, Metric.mem_closedBall_self hρ⟩
  have hbdd_frob : BddAbove (maxComponentHessianFrobNorm f '' Metric.closedBall ξRef ρ) :=
    (hcomp.image_of_continuousOn
      ((continuousOn_maxComponentHessianFrobNorm hU hf).mono hsub)).bddAbove
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (maxComponentHessian_norm_chain f z).2.trans
    (le_csSup hbdd_frob (Set.mem_image_of_mem _ hz))

/-- **Second-order Taylor remainder tube bound on `Fin n → ℝ` using `hessianOpTubeBound`**:
under `IsOpen Uopen`, `ContDiffOn ℝ 2 f Uopen`, `0 ≤ ρ`, and `Metric.closedBall ξRef ρ ⊆ Uopen`,
every `ξErr` with `‖ξErr‖ ≤ ρ` satisfies
`‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤ (hessianOpTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2`.
-/
theorem norm_taylorRemainder_le_of_hessianOpTubeBound {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen)
    (hf : ContDiffOn ℝ 2 f Uopen) {ξRef : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsub : Metric.closedBall ξRef ρ ⊆ Uopen) {ξErr : Fin n → ℝ} (hξ : ‖ξErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤
      (hessianOpTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2 := by
  have hcomp : IsCompact (Metric.closedBall ξRef ρ) := isCompact_closedBall ξRef ρ
  have hbdd : BddAbove (maxComponentHessianOpNorm f '' Metric.closedBall ξRef ρ) :=
    (hcomp.image_of_continuousOn
      ((continuousOn_maxComponentHessianOpNorm hU hf).mono hsub)).bddAbove
  refine norm_taylorRemainder_le_of_tube (fNat := fun _ ↦ f) (t := 0)
    hU hf hρ hsub (fun z hz ↦ ?_) hξ
  refine (norm_sndFDeriv_le_nat_mul_maxComponentHessianOpNorm f z).trans ?_
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd (Set.mem_image_of_mem _ hz)) (Nat.cast_nonneg n)

/-- **Second-order Taylor remainder tube bound on `Fin n → ℝ` using `hessianFrobTubeBound`**:
`‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤ (hessianFrobTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2`.
-/
theorem norm_taylorRemainder_le_of_hessianFrobTubeBound {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen)
    (hf : ContDiffOn ℝ 2 f Uopen) {ξRef : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsub : Metric.closedBall ξRef ρ ⊆ Uopen) {ξErr : Fin n → ℝ} (hξ : ‖ξErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤
      (hessianFrobTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2 := by
  have h1 := norm_taylorRemainder_le_of_hessianOpTubeBound hU hf hρ hsub hξ
  have h2 := hessianOpTubeBound_le_frobTubeBound hU hf hρ hsub
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 zero_le_two) (sq_nonneg _)

/-- **Second-order Taylor remainder tube bound on `Fin n → ℝ` using `hessianSpecTubeBound`**:
`‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤ (hessianSpecTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2`.
-/
theorem norm_taylorRemainder_le_of_hessianSpecTubeBound {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Uopen : Set (Fin n → ℝ)} (hU : IsOpen Uopen)
    (hf : ContDiffOn ℝ 2 f Uopen) {ξRef : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsub : Metric.closedBall ξRef ρ ⊆ Uopen) {ξErr : Fin n → ℝ} (hξ : ‖ξErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder f (ξRef + ξErr) ξRef‖ ≤
      (hessianSpecTubeBound f ξRef ρ / 2) * ‖ξErr‖ ^ 2 := by
  rw [hessianSpecTubeBound_eq_opTubeBound hU hf hsub]
  exact norm_taylorRemainder_le_of_hessianOpTubeBound hU hf hρ hsub hξ

end HessianTubeTaylorBounds

section CWHHessianStructure

/-- Embedding of a pure velocity increment `v : Fin 3 → ℝ` into 6D state space `Fin 6 → ℝ`
as `(0, v)`. -/
def velEmbed (v : Fin 3 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ if hi : i.1 < 3 then 0 else v ⟨i.1 - 3, by omega⟩

/-- Entrywise evaluation of `velEmbed`. -/
@[simp, grind =]
lemma velEmbed_apply (v : Fin 3 → ℝ) (i : Fin 6) :
    velEmbed v i = if hi : i.1 < 3 then 0 else v ⟨i.1 - 3, by omega⟩ := rfl

private lemma relPos_eq (x : Fin 6 → ℝ) (i : Fin 3) : relPos x i = x (Fin.castAdd 3 i) := rfl

private lemma relVel_eq (x : Fin 6 → ℝ) (i : Fin 3) : relVel x i = x (Fin.natAdd 3 i) := rfl

private lemma cwhThirdOrderBlockRHS_add_vel (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ)
    (v : Fin 3 → ℝ) :
    cwhThirdOrderBlockRHS n R₀ u (x + velEmbed v) =
      fun i ↦ cwhThirdOrderBlockRHS n R₀ u x i +
        (Dynamics.cwGenerator n *ᵥ velEmbed v) i := by
  have hc1 := cwhThirdOrderBlockRHS_eq_componentwise n R₀ u x
  have hc2 := cwhThirdOrderBlockRHS_eq_componentwise n R₀ u (x + velEmbed v)
  have hpos_eq : ∀ j : Fin 3, relPos (x + velEmbed v) j = relPos x j := fun j ↦ by
    fin_cases j <;> simp [relPos_eq, velEmbed_apply]
  have hvel_eq : ∀ j : Fin 3, relVel (x + velEmbed v) j = relVel x j + v j := fun j ↦ by
    fin_cases j <;> simp [relVel_eq, velEmbed_apply]
  have h012 : ∀ j : Fin 3,
      cwhThirdOrderBlockRHS n R₀ u (x + velEmbed v) (Fin.castAdd 3 j) =
        cwhThirdOrderBlockRHS n R₀ u x (Fin.castAdd 3 j) + v j := fun j ↦ by
    rw [hc2.1 j, hc1.1 j, hvel_eq j]
  have hcw : ∀ i : Fin 6, (Dynamics.cwGenerator n *ᵥ velEmbed v) i =
      if i = 0 then v 0 else if i = 1 then v 1 else if i = 2 then v 2
      else if i = 3 then 2 * n * v 1 else if i = 4 then -(2 * n * v 0) else 0 := fun i ↦ by
    fin_cases i <;>
      simp [Dynamics.cwGenerator_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        velEmbed_apply]
  have h3 : cwhThirdOrderBlockRHS n R₀ u (x + velEmbed v) 3 =
      cwhThirdOrderBlockRHS n R₀ u x 3 + (Dynamics.cwGenerator n *ᵥ velEmbed v) 3 := by
    rw [hc2.2.1, hc1.2.1, hcw 3, hpos_eq 0, hpos_eq 1, hpos_eq 2, hvel_eq 1]; simp; ring
  have h4 : cwhThirdOrderBlockRHS n R₀ u (x + velEmbed v) 4 =
      cwhThirdOrderBlockRHS n R₀ u x 4 + (Dynamics.cwGenerator n *ᵥ velEmbed v) 4 := by
    rw [hc2.2.2.1, hc1.2.2.1, hcw 4, hpos_eq 0, hpos_eq 1, hpos_eq 2, hvel_eq 0]; simp; ring
  have h5 : cwhThirdOrderBlockRHS n R₀ u (x + velEmbed v) 5 =
      cwhThirdOrderBlockRHS n R₀ u x 5 + (Dynamics.cwGenerator n *ᵥ velEmbed v) 5 := by
    rw [hc2.2.2.2, hc1.2.2.2, hcw 5, hpos_eq 0, hpos_eq 1, hpos_eq 2]; simp
  ext i; fin_cases i
  · simpa [hcw 0] using h012 0
  · simpa [hcw 1] using h012 1
  · simpa [hcw 2] using h012 2
  · exact h3
  · exact h4
  · exact h5

/-- Smoothness (`C²`) of `cwhThirdOrderBlockRHS n R₀ u` as a polynomial vector field on `Fin 6 → ℝ`.
-/
theorem contDiff_cwhThirdOrderBlockRHS (n R₀ : ℝ) (u : Fin 3 → ℝ) :
    ContDiff ℝ 2 (cwhThirdOrderBlockRHS n R₀ u) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hc := fun x ↦ cwhThirdOrderBlockRHS_eq_componentwise n R₀ u x
  have hcoord : ∀ k : Fin 6, ContDiff ℝ 2 fun x : Fin 6 → ℝ ↦ x k := contDiff_pi.mp contDiff_id
  have hpos_cd : ∀ j : Fin 3, ContDiff ℝ 2 fun x : Fin 6 → ℝ ↦ relPos x j :=
    fun j ↦ hcoord (Fin.castAdd 3 j)
  have hvel_cd : ∀ j : Fin 3, ContDiff ℝ 2 fun x : Fin 6 → ℝ ↦ relVel x j :=
    fun j ↦ hcoord (Fin.natAdd 3 j)
  fin_cases i
  · exact (funext fun x ↦ (hc x).1 0 :
      (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 0) = fun x ↦ relVel x 0) ▸ hvel_cd 0
  · exact (funext fun x ↦ (hc x).1 1 :
      (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 1) = fun x ↦ relVel x 1) ▸ hvel_cd 1
  · exact (funext fun x ↦ (hc x).1 2 :
      (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 2) = fun x ↦ relVel x 2) ▸ hvel_cd 2
  · have h3 : (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 3) = fun x ↦
        2 * n * relVel x 1 + 3 * n ^ 2 * relPos x 0 + u 0 +
        (n ^ 2 / R₀) * (-3 * relPos x 0 ^ 2 + (3 / 2 : ℝ) * (relPos x 1 ^ 2 + relPos x 2 ^ 2)) +
        (n ^ 2 / R₀ ^ 2) * (4 * relPos x 0 ^ 3 - 6 * relPos x 0 * relPos x 1 ^ 2 -
          6 * relPos x 0 * relPos x 2 ^ 2) := funext fun x ↦ (hc x).2.1
    exact h3 ▸ by fun_prop
  · have h4 : (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 4) = fun x ↦
        -(2 * n * relVel x 0) + u 1 + (n ^ 2 / R₀) * (3 * relPos x 0 * relPos x 1) +
        (n ^ 2 / R₀ ^ 2) * (-6 * relPos x 0 ^ 2 * relPos x 1 +
          (3 / 2 : ℝ) * (relPos x 1 ^ 3 + relPos x 1 * relPos x 2 ^ 2)) :=
      funext fun x ↦ (hc x).2.2.1
    exact h4 ▸ by fun_prop
  · have h5 : (fun x ↦ cwhThirdOrderBlockRHS n R₀ u x 5) = fun x ↦
        -(n ^ 2 * relPos x 2) + u 2 + (n ^ 2 / R₀) * (3 * relPos x 0 * relPos x 2) +
        (n ^ 2 / R₀ ^ 2) * (-6 * relPos x 0 ^ 2 * relPos x 2 +
          (3 / 2 : ℝ) * (relPos x 1 ^ 2 * relPos x 2 + relPos x 2 ^ 3)) :=
      funext fun x ↦ (hc x).2.2.2
    exact h5 ▸ by fun_prop

/-- All second directional derivatives of the third-order circular CWH dynamics
`cwhThirdOrderBlockRHS n R₀ u` involving any velocity-subspace direction `velEmbed v` vanish
identically, because velocity enters only linearly through `Dynamics.cwGenerator n`. -/
theorem cwhThirdOrderBlockRHS_sndFDeriv_vel_zero (n R₀ : ℝ) (u : Fin 3 → ℝ) (x : Fin 6 → ℝ)
    (v : Fin 3 → ℝ) (w : Fin 6 → ℝ) :
    hessianBilinearEval (cwhThirdOrderBlockRHS n R₀ u) x (velEmbed v) w = 0 ∧
      hessianBilinearEval (cwhThirdOrderBlockRHS n R₀ u) x w (velEmbed v) = 0 := by
  let G := cwhThirdOrderBlockRHS n R₀ u
  have hG_cd : ContDiff ℝ 2 G := contDiff_cwhThirdOrderBlockRHS n R₀ u
  have hfderiv_shift : ∀ t : ℝ, fderiv ℝ G (x + t • velEmbed v) = fderiv ℝ G x := fun t ↦ by
    have hsmul : t • velEmbed v = velEmbed (t • v) := by
      ext i; by_cases hi : i.1 < 3 <;> simp [velEmbed_apply, hi]
    have heq : (fun y ↦ G (y + t • velEmbed v)) =
        fun y ↦ G y + (Dynamics.cwGenerator n *ᵥ velEmbed (t • v)) := by
      ext y i; rw [hsmul]; exact congrFun (cwhThirdOrderBlockRHS_add_vel n R₀ u y (t • v)) i
    have hlhs : HasFDerivAt (fun y ↦ G (y + t • velEmbed v))
        (fderiv ℝ G (x + t • velEmbed v)) x := by
      have hdiff : DifferentiableAt ℝ G (x + t • velEmbed v) :=
        hG_cd.contDiffAt.differentiableAt two_ne_zero
      simpa using hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (t • velEmbed v))
    have hrhs : HasFDerivAt (fun y ↦ G y + (Dynamics.cwGenerator n *ᵥ velEmbed (t • v)))
        (fderiv ℝ G x) x :=
      (hG_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt.add_const _
    rw [heq] at hlhs; exact hlhs.unique hrhs
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t • velEmbed v) (velEmbed v) 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (velEmbed v)).const_add x)
  have hfd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0 : ℝ) • velEmbed v) := by
    simpa only [zero_smul, add_zero] using hdiff2.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (x + t • velEmbed v))
      (fderiv ℝ (fderiv ℝ G) x (velEmbed v)) 0 := hfd.comp_hasDerivAt 0 hlin
  have hconst : HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (x + t • velEmbed v)) 0 0 := by
    simpa only [hfderiv_shift] using hasDerivAt_const (0 : ℝ) (fderiv ℝ G x)
  have h0 : fderiv ℝ (fderiv ℝ G) x (velEmbed v) = 0 := hline.unique hconst
  have h1 : hessianBilinearEval G x (velEmbed v) w = 0 := by simp [hessianBilinearEval_def, h0]
  have h2 : hessianBilinearEval G x w (velEmbed v) = 0 := by
    rw [← hessianBilinearEval_symm hG_cd.contDiffAt, h1]
  exact ⟨h1, h2⟩

/-- Position-row (`i.1 < 3`) Hessian bilinear evaluations of `cwhThirdOrderBlockRHS` vanish
identically, because `q̇ = v` is linear in the state. -/
theorem cwhThirdOrderBlockRHS_sndFDeriv_pos_eq_zero (n R₀ : ℝ) (u : Fin 3 → ℝ) (x v w : Fin 6 → ℝ)
    {i : Fin 6} (hi : i.1 < 3) :
    hessianBilinearEval (cwhThirdOrderBlockRHS n R₀ u) x v w i = 0 := by
  let G := cwhThirdOrderBlockRHS n R₀ u
  have hG_cd : ContDiff ℝ 2 G := contDiff_cwhThirdOrderBlockRHS n R₀ u
  let pi : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  let pv : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨i.1 + 3, by omega⟩
  have hcomp_eq : (fun y : Fin 6 → ℝ ↦ pi (G y)) = fun y ↦ pv y := by
    ext y
    have hidx : (⟨i.1 + 3, by omega⟩ : Fin 6) = Fin.natAdd 3 ⟨i.1, hi⟩ :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    have hi_cast : i = Fin.castAdd 3 ⟨i.1, hi⟩ := rfl
    have h1 := (cwhThirdOrderBlockRHS_eq_componentwise n R₀ u y).1 ⟨i.1, hi⟩
    rw [relVel_eq, ← hidx, ← hi_cast] at h1
    exact h1
  have hfd_eq : ∀ y : Fin 6 → ℝ, pi.comp (fderiv ℝ G y) = pv := fun y ↦ by
    have hd1 : HasFDerivAt (fun z ↦ pi (G z)) (pi.comp (fderiv ℝ G y)) y :=
      pi.hasFDerivAt.comp y (hG_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
    rw [hcomp_eq] at hd1
    exact hd1.unique pv.hasFDerivAt
  let evalProj : ((Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) →L[ℝ] ((Fin 6 → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (Fin 6 → ℝ) (Fin 6 → ℝ) ℝ pi
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd2 : HasFDerivAt (fun y ↦ evalProj (fderiv ℝ G y))
      (evalProj.comp (fderiv ℝ (fderiv ℝ G) x)) x :=
    evalProj.hasFDerivAt.comp x hdiff2.hasFDerivAt
  have hconst_fn : (fun y : Fin 6 → ℝ ↦ evalProj (fderiv ℝ G y)) = fun _ ↦ pv :=
    funext hfd_eq
  rw [hconst_fn] at hd2
  have hzero : evalProj.comp (fderiv ℝ (fderiv ℝ G) x) = 0 :=
    hd2.unique (hasFDerivAt_const pv x)
  have happ := congrArg (fun L ↦ L v w) hzero
  simpa [evalProj, hessianBilinearEval_def, pi] using happ

/-- Position-row (`i.1 < 3`) component Hessian matrices of `cwhThirdOrderBlockRHS` vanish
identically, and hence have zero `matOpNorm`, `matFrobNorm`, and `matSpecRadius`. -/
theorem componentHessianMatrix_cwhThirdOrderBlockRHS_pos_eq_zero (n R₀ : ℝ) (u : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) {i : Fin 6} (hi : i.1 < 3) :
    componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i = 0 ∧
      matOpNorm (componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i) = 0 ∧
      matFrobNorm (componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i) = 0 ∧
      matSpecRadius (componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i) = 0 := by
  have hmat : componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i = 0 := by
    ext j k
    simp only [componentHessianMatrix_apply, Matrix.zero_apply]
    exact cwhThirdOrderBlockRHS_sndFDeriv_pos_eq_zero n R₀ u x (Pi.single j 1) (Pi.single k 1) hi
  refine ⟨hmat, ?_, ?_, ?_⟩ <;> simp [hmat]

/-- All velocity-column/row entries (`3 ≤ j.1 ∨ 3 ≤ k.1`) of every component Hessian matrix of
`cwhThirdOrderBlockRHS` vanish identically (`§5.4`). -/
theorem componentHessianMatrix_cwhThirdOrderBlockRHS_vel_entry_eq_zero (n R₀ : ℝ) (u : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) (i j k : Fin 6) (hjk : 3 ≤ j.1 ∨ 3 ≤ k.1) :
    componentHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x i j k = 0 := by
  have hsingle_vel : ∀ m : Fin 6, 3 ≤ m.1 →
      (Pi.single m (1 : ℝ) : Fin 6 → ℝ) = velEmbed (Pi.single ⟨m.1 - 3, by omega⟩ 1) := by
    intro m hm
    ext r
    by_cases hrm : r = m
    · subst hrm
      have hr3 : ¬ r.1 < 3 := by omega
      simp [velEmbed_apply, hr3]
    · by_cases hr3 : r.1 < 3
      · simp [velEmbed_apply, hrm, hr3]
      · have hne3 : (⟨r.1 - 3, by omega⟩ : Fin 3) ≠ ⟨m.1 - 3, by omega⟩ :=
          fun h ↦ hrm (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [velEmbed_apply, hrm, hr3, hne3]
  simp only [componentHessianMatrix_apply]
  rcases hjk with hj | hk
  · rw [hsingle_vel j hj]
    exact congrFun
      (cwhThirdOrderBlockRHS_sndFDeriv_vel_zero n R₀ u x
        (Pi.single ⟨j.1 - 3, by omega⟩ (1 : ℝ)) (Pi.single k 1)).1 i
  · rw [hsingle_vel k hk]
    exact congrFun
      (cwhThirdOrderBlockRHS_sndFDeriv_vel_zero n R₀ u x
        (Pi.single ⟨k.1 - 3, by omega⟩ (1 : ℝ)) (Pi.single j 1)).2 i

/-- Directional Hessian matrix of `cwhThirdOrderBlockRHS` along any pure velocity perturbation
`velEmbed v` vanishes identically (`§5.4`). -/
theorem directionalHessianMatrix_cwhThirdOrderBlockRHS_vel_eq_zero (n R₀ : ℝ) (u : Fin 3 → ℝ)
    (x : Fin 6 → ℝ) (v : Fin 3 → ℝ) :
    directionalHessianMatrix (cwhThirdOrderBlockRHS n R₀ u) x (velEmbed v) = 0 := by
  ext i j
  simp only [directionalHessianMatrix_apply, Matrix.zero_apply]
  exact congrFun (cwhThirdOrderBlockRHS_sndFDeriv_vel_zero n R₀ u x v (Pi.single j 1)).2 i

end CWHHessianStructure

end Papers.arxiv_2512_18984
