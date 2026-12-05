module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Esmzad, Farnaz Adib Yaghmaie,
   Hamidreza Modares, "Natural Gradient Descent for Control", arXiv:2503.06070 (v1),
   https://arxiv.org/abs/2503.06070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2503_06070.ControllerDesign
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Step-Size Range for Closed-Loop Stability and Eigenvalue Sensitivity

This module formalizes Section 4.2 (Theorem 2: Range of $\alpha$ for Closed-Loop Stability,
Remark 1, and Corollary 3: Sensitivity to Step Size, Eqs. (25)–(29), lines 360–411) of
*Natural Gradient Descent for Control* (`arXiv:2503.06070v1`):

1. **Similarity transform $T = P^{-1/2}$, true eigenvectors, complex spectrum, and canonical
   spectral radius of $\Sigma P$** (Proof of Theorem 2, lines 373–385):
   - Symmetric positive-definite sandwich matrix $P^{1/2} \Sigma P^{1/2}$ (`symmetrizedSigmaP`),
   - Exact similarity $T^{-1} (\Sigma P) T = P^{1/2} \Sigma P^{1/2}$ with $T = P^{-1/2}$
     (`similarity_sigma_mul_p`),
   - Explicit nonzero eigenvectors `sigmaPEigenvector` satisfying
     $(\Sigma P) v_i = \lambda_i(\Sigma P) v_i$ and
     $(I - 2 \alpha \Sigma P) v_i = (1 - 2 \alpha \lambda_i(\Sigma P)) v_i$,
   - Exact complex spectrum identifications
     `spectrum ℂ ((Sig * P).map Complex.ofRealHom) = Set.range (fun i ↦ (sigmaPEigenvalue ... : ℂ))`
     and
     `spectrum ℂ ((1 - (2 * α) • (Sig * P)).map Complex.ofRealHom) = Set.range ...`,
   - Exact identification with Mathlib's canonical `spectralRadius ℂ`:
     `spectralRadius ℂ ((Sig * P).map Complex.ofRealHom)` equals
     `ENNReal.ofReal (sigmaPSpectralRadius ...)`.
2. **Theorem 2: Exact step-size range for closed-loop asymptotic stability** (lines 360–388,
   Eqs. (25)–(27)):
   - Equivalence of $|1 - 2\alpha \lambda_i(\Sigma P)| < 1$ (Eq. (27)
     `\label{eq:alpha_stable_condition}`) with $0 < \alpha < 1 / \lambda_i(\Sigma P)$ for each $i$,
   - Equivalence across all modes with $0 < \alpha < 1 / \rho(\Sigma P)$ (Eq. (25)
     `\label{eq:landamSP}`),
   - **Theorem 2** (`theorem2_closedLoop_isSchurStable_iff`): under the natural gradient
     closed-loop parameterization $A Y + B F = Y - 2 \alpha \Sigma$ ($K = F Y^{-1}$,
     $P = Y^{-1} \succ 0$, $\Sigma \succ 0$), the closed-loop dynamics $A + B K$ is asymptotically
     (Schur) stable if and only if $0 < \alpha < 1 / \rho(\Sigma P)$, stated directly in terms of
     Mathlib's canonical `spectralRadius ℂ`.
3. **Remark 1 & Corollary 3: Eigenvalue sensitivity to step size $\alpha$** (lines 389–411,
   Eqs. (28)–(29)):
   - Exact derivative $\frac{\partial \lambda_i}{\partial \alpha} = -2 \lambda_{\Sigma P, i}$
     (`hasDerivAt_closedLoopEigenvalue`, `deriv_closedLoopEigenvalue`),
   - Strict monotonicity of $\alpha \mapsto \lambda_i(\alpha)$ (`closedLoopEigenvalue_strictAnti`),
   - Linear growth of the eigenvalue shift $|\lambda_i(\alpha) - \lambda_i(0)| =
     2 \alpha \lambda_{\Sigma P, i}$ with respect to $\alpha \ge 0$.

## Main declarations

- `Papers.arxiv_2503_06070.symmetrizedSigmaP`,
  `Papers.arxiv_2503_06070.posDef_symmetrizedSigmaP`,
  `Papers.arxiv_2503_06070.similarity_sigma_mul_p`,
  `Papers.arxiv_2503_06070.sigmaPEigenvalue`, `Papers.arxiv_2503_06070.sigmaPEigenvalue_pos`,
  `Papers.arxiv_2503_06070.sigmaPEigenvector`,
  `Papers.arxiv_2503_06070.sigma_mul_p_mulVec_eigenvector`,
  `Papers.arxiv_2503_06070.closedLoopEigenvalue`,
  `Papers.arxiv_2503_06070.one_sub_two_alpha_sigma_mul_p_mulVec_eigenvector`,
  `Papers.arxiv_2503_06070.spectrum_sigma_mul_p_eq`,
  `Papers.arxiv_2503_06070.spectrum_one_sub_two_alpha_sigma_mul_p_eq`,
  `Papers.arxiv_2503_06070.sigmaPSpectralRadius`,
  `Papers.arxiv_2503_06070.spectralRadius_sigma_mul_p_eq`,
  `Papers.arxiv_2503_06070.toReal_spectralRadius_sigma_mul_p_eq`.
- `Papers.arxiv_2503_06070.abs_closedLoopEigenvalue_lt_one_iff`,
  `Papers.arxiv_2503_06070.forall_abs_closedLoopEigenvalue_lt_one_iff`,
  `Papers.arxiv_2503_06070.isSchurStable_one_sub_two_alpha_sigma_mul_p_iff`,
  `Papers.arxiv_2503_06070.theorem2_closedLoop_isSchurStable_iff`,
  `Papers.arxiv_2503_06070.alpha_mem_Ioo_of_isNaturalGdLmiSolution`.
- `Papers.arxiv_2503_06070.hasDerivAt_closedLoopEigenvalue`,
  `Papers.arxiv_2503_06070.deriv_closedLoopEigenvalue`,
  `Papers.arxiv_2503_06070.closedLoopEigenvalue_strictAnti`,
  `Papers.arxiv_2503_06070.abs_closedLoopEigenvalue_sub_zero`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2503.06070v1`):
  - Section 4.2, Theorem 2 and Proof, Eqs. (25)–(27) (`\label{eq:landamSP}`, lines 360–388):
    `symmetrizedSigmaP`,
    `posDef_symmetrizedSigmaP`, `similarity_sigma_mul_p`, `charpoly_sigma_mul_p_eq`,
    `sigmaPEigenvalue`, `sigmaPEigenvalue_pos`, `sigmaPEigenvector`,
    `sigma_mul_p_mulVec_eigenvector`, `closedLoopEigenvalue`,
    `one_sub_two_alpha_sigma_mul_p_mulVec_eigenvector`, `spectrum_sigma_mul_p_eq`,
    `spectrum_one_sub_two_alpha_sigma_mul_p_eq`, `sigmaPSpectralRadius`,
    `spectralRadius_sigma_mul_p_eq`, `toReal_spectralRadius_sigma_mul_p_eq`,
    `abs_closedLoopEigenvalue_lt_one_iff`, `forall_abs_closedLoopEigenvalue_lt_one_iff`,
    `isSchurStable_one_sub_two_alpha_sigma_mul_p_iff`, `theorem2_closedLoop_isSchurStable_iff`,
    `alpha_mem_Ioo_of_isNaturalGdLmiSolution`.
  - Section 4.2, Remark 1 and Corollary 3, Eqs. (28)–(29) (`\label{eq:alpha_sens}`,
    lines 389–411): `hasDerivAt_closedLoopEigenvalue`, `deriv_closedLoopEigenvalue`,
    `closedLoopEigenvalue_strictAnti`, `closedLoopEigenvalue_sub_zero`,
    `abs_closedLoopEigenvalue_sub_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06070

noncomputable section

open Filter Matrix
open scoped Topology ComplexOrder InnerProductSpace MatrixOrder ENNReal

/-! ### Similarity Transform $T = P^{-1/2}$ and Real Positive Spectrum of $\Sigma P$ -/

section SimilaritySpectrum

variable {n : Type*} [Fintype n]

open scoped Classical Matrix.Norms.L2Operator in
/-- Symmetric sandwich matrix $P^{1/2} \Sigma P^{1/2}$ obtained from $\Sigma P$ via the similarity
transform $T = P^{-1/2}$ (Proof of Theorem 2, line 381). -/
def symmetrizedSigmaP (P Sig : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt P * Sig * CFC.sqrt P

open scoped Classical Matrix.Norms.L2Operator in
/-- Definitional unfolding of `symmetrizedSigmaP`. -/
theorem symmetrizedSigmaP_def (P Sig : Matrix n n ℝ) :
    symmetrizedSigmaP P Sig = CFC.sqrt P * Sig * CFC.sqrt P := by rfl

/-- When $\Sigma$ is symmetric (Hermitian over $\mathbb{R}$), $P^{1/2} \Sigma P^{1/2}$ is
Hermitian. -/
theorem isHermitian_symmetrizedSigmaP (P : Matrix n n ℝ) {Sig : Matrix n n ℝ}
    (hSig : Sig.IsHermitian) :
    (symmetrizedSigmaP P Sig).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt P hSig

open scoped Classical Matrix.Norms.L2Operator in
/-- When $P \succ 0$ and $\Sigma \succ 0$, the symmetric sandwich matrix
$P^{1/2} \Sigma P^{1/2}$ is positive definite (Proof of Theorem 2, line 381). -/
theorem posDef_symmetrizedSigmaP {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) :
    (symmetrizedSigmaP P Sig).PosDef := by
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  have hstar : star (CFC.sqrt P) = CFC.sqrt P := (CFC.sqrt_nonneg P).star_eq
  rw [symmetrizedSigmaP_def]
  nth_rw 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hSig

variable [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **Similarity transform identity $T^{-1} (\Sigma P) T = P^{1/2} \Sigma P^{1/2}$** with
$T = P^{-1/2}$ (Proof of Theorem 2, line 381). -/
theorem similarity_sigma_mul_p {P : Matrix n n ℝ} (hP : P.PosDef) (Sig : Matrix n n ℝ) :
    CFC.sqrt P * (Sig * P) * (CFC.sqrt P)⁻¹ = symmetrizedSigmaP P Sig := by
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  calc
    CFC.sqrt P * (Sig * P) * (CFC.sqrt P)⁻¹
        = (CFC.sqrt P * Sig * CFC.sqrt P) * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
      nth_rw 2 [← hsq]
      simp only [Matrix.mul_assoc]
    _ = symmetrizedSigmaP P Sig := by
      rw [Matrix.mul_inv_of_invertible (CFC.sqrt P), Matrix.mul_one, symmetrizedSigmaP_def]

open scoped Matrix.Norms.L2Operator in
/-- Inverse similarity identity $\Sigma P = P^{-1/2} (P^{1/2} \Sigma P^{1/2}) P^{1/2}$. -/
theorem sigma_mul_p_eq_inv_sqrt_mul_symmetrizedSigmaP {P : Matrix n n ℝ} (hP : P.PosDef)
    (Sig : Matrix n n ℝ) :
    Sig * P = (CFC.sqrt P)⁻¹ * symmetrizedSigmaP P Sig * CFC.sqrt P := by
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  rw [← similarity_sigma_mul_p hP Sig]
  calc
    Sig * P = ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (Sig * P) * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) := by
      rw [Matrix.inv_mul_of_invertible (CFC.sqrt P), Matrix.one_mul, Matrix.mul_one]
    _ = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * (Sig * P) * (CFC.sqrt P)⁻¹) * CFC.sqrt P := by
      simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- The product $\Sigma P$ and the symmetric positive-definite matrix $P^{1/2} \Sigma P^{1/2}$
have the same characteristic polynomial. -/
theorem charpoly_sigma_mul_p_eq {P : Matrix n n ℝ} (hP : P.PosDef) (Sig : Matrix n n ℝ) :
    (Sig * P).charpoly = (symmetrizedSigmaP P Sig).charpoly := by
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  calc
    (Sig * P).charpoly = ((Sig * CFC.sqrt P) * CFC.sqrt P).charpoly := by
      rw [Matrix.mul_assoc, hsq]
    _ = (CFC.sqrt P * (Sig * CFC.sqrt P)).charpoly :=
      Matrix.charpoly_mul_comm (Sig * CFC.sqrt P) (CFC.sqrt P)
    _ = (symmetrizedSigmaP P Sig).charpoly := by
      rw [symmetrizedSigmaP_def, Matrix.mul_assoc]

/-- The $i$-th real eigenvalue $\lambda_i(\Sigma P)$ of $\Sigma P$, defined as the $i$-th
eigenvalue of the similar symmetric positive-definite matrix $P^{1/2} \Sigma P^{1/2}$
(Proof of Theorem 2, line 381). -/
def sigmaPEigenvalue {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) (i : n) : ℝ :=
  (posDef_symmetrizedSigmaP hP hSig).1.eigenvalues i

/-- Definitional unfolding of `sigmaPEigenvalue`. -/
theorem sigmaPEigenvalue_def {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) :
    sigmaPEigenvalue hP hSig i = (posDef_symmetrizedSigmaP hP hSig).1.eigenvalues i := by rfl

/-- **Strict positivity of all eigenvalues of $\Sigma P$** (Proof of Theorem 2, line 381):
for $P \succ 0$ and $\Sigma \succ 0$, $\lambda_i(\Sigma P) > 0$ for all $i \in n$. -/
theorem sigmaPEigenvalue_pos {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) :
    0 < sigmaPEigenvalue hP hSig i := by
  rw [sigmaPEigenvalue_def]
  exact (posDef_symmetrizedSigmaP hP hSig).eigenvalues_pos i

open scoped Matrix.Norms.L2Operator in
/-- The $i$-th right eigenvector $v_i = P^{-1/2} u_i$ of $\Sigma P$, obtained by transporting the
$i$-th orthonormal eigenvector $u_i$ of $P^{1/2} \Sigma P^{1/2}$ through $T = P^{-1/2}$. -/
def sigmaPEigenvector {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) (i : n) :
    n → ℝ :=
  (CFC.sqrt P)⁻¹ *ᵥ ((posDef_symmetrizedSigmaP hP hSig).1.eigenvectorBasis i).ofLp

open scoped Matrix.Norms.L2Operator in
/-- Definitional unfolding of `sigmaPEigenvector`. -/
theorem sigmaPEigenvector_def {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) :
    sigmaPEigenvector hP hSig i =
      (CFC.sqrt P)⁻¹ *ᵥ ((posDef_symmetrizedSigmaP hP hSig).1.eigenvectorBasis i).ofLp := by rfl

/-- Every transported eigenvector `sigmaPEigenvector hP hSig i` is nonzero. -/
theorem sigmaPEigenvector_ne_zero {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) :
    sigmaPEigenvector hP hSig i ≠ 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  intro h0
  rw [sigmaPEigenvector_def] at h0
  have hu0 : ((posDef_symmetrizedSigmaP hP hSig).1.eigenvectorBasis i).ofLp = 0 := by
    have hmul := congr_arg (fun v ↦ CFC.sqrt P *ᵥ v) h0
    simpa only [mulVec_mulVec, Matrix.mul_inv_of_invertible (CFC.sqrt P), one_mulVec,
      mulVec_zero] using hmul
  have hnorm := (posDef_symmetrizedSigmaP hP hSig).1.eigenvectorBasis.orthonormal.1 i
  have hzero : ((posDef_symmetrizedSigmaP hP hSig).1.eigenvectorBasis i) = 0 := by
    ext j
    exact congr_fun hu0 j
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Eigenvector identity for $\Sigma P$**: for every $i \in n$,
$(\Sigma P) v_i = \lambda_i(\Sigma P) v_i$, certifying that `sigmaPEigenvalue hP hSig i` is an
actual eigenvalue of $\Sigma P$ with nonzero eigenvector `sigmaPEigenvector hP hSig i`. -/
theorem sigma_mul_p_mulVec_eigenvector {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) :
    (Sig * P) *ᵥ sigmaPEigenvector hP hSig i =
      sigmaPEigenvalue hP hSig i • sigmaPEigenvector hP hSig i := by
  open scoped Matrix.Norms.L2Operator in
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  let hS := (posDef_symmetrizedSigmaP hP hSig).1
  have heig : symmetrizedSigmaP P Sig *ᵥ (hS.eigenvectorBasis i).ofLp =
      hS.eigenvalues i • (hS.eigenvectorBasis i).ofLp := by
    have h1 := congr_arg WithLp.ofLp (hS.toEuclideanLin_eigenvectorBasis i)
    simpa only [toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      RCLike.ofReal_real_eq_id, id_eq, WithLp.ofLp_smul] using h1
  rw [sigmaPEigenvector_def, sigmaPEigenvalue_def,
    sigma_mul_p_eq_inv_sqrt_mul_symmetrizedSigmaP hP Sig]
  calc
    ((CFC.sqrt P)⁻¹ * symmetrizedSigmaP P Sig * CFC.sqrt P) *ᵥ
        ((CFC.sqrt P)⁻¹ *ᵥ (hS.eigenvectorBasis i).ofLp)
        = (CFC.sqrt P)⁻¹ *ᵥ
            (symmetrizedSigmaP P Sig *ᵥ
              ((CFC.sqrt P * (CFC.sqrt P)⁻¹) *ᵥ (hS.eigenvectorBasis i).ofLp)) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (CFC.sqrt P)⁻¹ *ᵥ (symmetrizedSigmaP P Sig *ᵥ (hS.eigenvectorBasis i).ofLp) := by
      rw [Matrix.mul_inv_of_invertible (CFC.sqrt P), one_mulVec]
    _ = (CFC.sqrt P)⁻¹ *ᵥ (hS.eigenvalues i • (hS.eigenvectorBasis i).ofLp) := by rw [heig]
    _ = hS.eigenvalues i • ((CFC.sqrt P)⁻¹ *ᵥ (hS.eigenvectorBasis i).ofLp) := by
      rw [mulVec_smul]

/-- The $i$-th eigenvalue $\lambda_i(A + B K) = 1 - 2 \alpha \lambda_i(\Sigma P)$ of the
closed-loop matrix $A + B K = I - 2 \alpha \Sigma P$ as a function of the step size $\alpha$
(Proof of Theorem 2, Eq. (26), line 375 and Proof of Corollary 3, Eq. (29), line 407). -/
def closedLoopEigenvalue {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) (α : ℝ) : ℝ :=
  1 - 2 * α * sigmaPEigenvalue hP hSig i

/-- Definitional unfolding of `closedLoopEigenvalue`. -/
theorem closedLoopEigenvalue_def {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef)
    (i : n) (α : ℝ) :
    closedLoopEigenvalue hP hSig i α = 1 - 2 * α * sigmaPEigenvalue hP hSig i := by rfl

/-- **Eigenvector identity for $I - 2 \alpha \Sigma P$** (Proof of Theorem 2, Eq. (26), line 375):
for every $i \in n$,
$(I - 2 \alpha \Sigma P) v_i = (1 - 2 \alpha \lambda_i(\Sigma P)) v_i$. -/
theorem one_sub_two_alpha_sigma_mul_p_mulVec_eigenvector {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) (α : ℝ) :
    (1 - (2 * α) • (Sig * P)) *ᵥ sigmaPEigenvector hP hSig i =
      closedLoopEigenvalue hP hSig i α • sigmaPEigenvector hP hSig i := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, sigma_mul_p_mulVec_eigenvector hP hSig i,
    closedLoopEigenvalue_def, sub_smul, one_smul, smul_smul]

/-- The determinant of the closed-loop matrix $I - 2 \alpha \Sigma P$ equals the product of its
eigenvalues $\prod_i (1 - 2 \alpha \lambda_i(\Sigma P))$. -/
theorem det_one_sub_two_alpha_sigma_mul_p {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (α : ℝ) :
    (1 - (2 * α) • (Sig * P)).det = ∏ i : n, closedLoopEigenvalue hP hSig i α := by
  have hdet :=
    hP.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul Sig (2 * α)
  rw [← hdet]
  have hspec := (posDef_symmetrizedSigmaP hP hSig).1.det_one_sub_smul (2 * α)
  simpa only [RCLike.ofReal_real_eq_id, id_eq, closedLoopEigenvalue_def,
    sigmaPEigenvalue_def, symmetrizedSigmaP_def] using hspec

private lemma det_smul_one_sub_map_eq_prod {M : Matrix n n ℝ} {d : n → ℝ}
    {V Vinv : Matrix n n ℝ} (hVV : V * Vinv = 1) (hdiag : M = V * diagonal d * Vinv) (μ : ℂ) :
    (μ • (1 : Matrix n n ℂ) - M.map Complex.ofRealHom).det = ∏ i : n, (μ - (d i : ℂ)) := by
  let f := Complex.ofRealHom.mapMatrix (m := n)
  have hf_eq (A : Matrix n n ℝ) : A.map Complex.ofRealHom = f A := rfl
  have hVmul : f V * f Vinv = 1 := by
    rw [← map_mul, hVV, map_one]
  have hdetV : (f V).det * (f Vinv).det = 1 := by
    rw [← Matrix.det_mul, hVmul, Matrix.det_one]
  have hconj :
      μ • (1 : Matrix n n ℂ) - M.map Complex.ofRealHom =
        f V * diagonal (fun i ↦ μ - (d i : ℂ)) * f Vinv := by
    have hM : M.map Complex.ofRealHom = f V * diagonal (fun i ↦ (d i : ℂ)) * f Vinv := by
      rw [hf_eq, hdiag, map_mul, map_mul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [f, hij]
    have hdiag_sub :
        diagonal (fun i : n ↦ μ - (d i : ℂ)) =
          μ • (1 : Matrix n n ℂ) - diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hM, hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hVmul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetV, one_mul, Matrix.det_diagonal]

/-- **Exact complex spectrum of $\Sigma P$** (Proof of Theorem 2, line 381):
every complex eigenvalue of $\Sigma P$ is real and strictly positive, and
$\sigma_{\mathbb{C}}(\Sigma P) = \{\lambda_i(\Sigma P) : i \in n\}$. -/
theorem spectrum_sigma_mul_p_eq {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) :
    spectrum ℂ ((Sig * P).map Complex.ofRealHom) =
      Set.range (fun i : n ↦ (sigmaPEigenvalue hP hSig i : ℂ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  let hS := (posDef_symmetrizedSigmaP hP hSig).1
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hS_diag : symmetrizedSigmaP P Sig = U * diagonal (sigmaPEigenvalue hP hSig) * star U := by
    have hspec : symmetrizedSigmaP P Sig = U * diagonal hS.eigenvalues * star U := by
      simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hS.spectral_theorem
    have heq : sigmaPEigenvalue hP hSig = hS.eigenvalues := by
      funext i
      exact sigmaPEigenvalue_def hP hSig i
    rw [heq]
    exact hspec
  let V : Matrix n n ℝ := (CFC.sqrt P)⁻¹ * U
  let Vinv : Matrix n n ℝ := star U * CFC.sqrt P
  have hVV : V * Vinv = 1 := by
    calc
      V * Vinv = (CFC.sqrt P)⁻¹ * (U * star U) * CFC.sqrt P := by
        simp only [V, Vinv, Matrix.mul_assoc]
      _ = (CFC.sqrt P)⁻¹ * CFC.sqrt P := by rw [hU_mul, Matrix.mul_one]
      _ = 1 := Matrix.inv_mul_of_invertible (CFC.sqrt P)
  have hdiag : Sig * P = V * diagonal (sigmaPEigenvalue hP hSig) * Vinv := by
    rw [sigma_mul_p_eq_inv_sqrt_mul_symmetrizedSigmaP hP Sig, hS_diag]
    simp only [V, Vinv, Matrix.mul_assoc]
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_smul_one_sub_map_eq_prod hVV hdiag μ, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- **Exact complex spectrum of $I - 2 \alpha \Sigma P$** (Proof of Theorem 2, Eq. (26), line 375):
$\sigma_{\mathbb{C}}(I - 2 \alpha \Sigma P) = \{1 - 2 \alpha \lambda_i(\Sigma P) : i \in n\}$. -/
theorem spectrum_one_sub_two_alpha_sigma_mul_p_eq {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (α : ℝ) :
    spectrum ℂ ((1 - (2 * α) • (Sig * P)).map Complex.ofRealHom) =
      Set.range (fun i : n ↦ (closedLoopEigenvalue hP hSig i α : ℂ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  let hS := (posDef_symmetrizedSigmaP hP hSig).1
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hS_diag :
      1 - (2 * α) • symmetrizedSigmaP P Sig =
        U * diagonal (fun i ↦ closedLoopEigenvalue hP hSig i α) * star U := by
    simpa only [U, closedLoopEigenvalue_def, sigmaPEigenvalue_def, Unitary.conjStarAlgAut_apply,
      RCLike.ofReal_real_eq_id, id_eq] using hS.one_sub_smul_eq_conjStarAlgAut_diagonal (2 * α)
  let V : Matrix n n ℝ := (CFC.sqrt P)⁻¹ * U
  let Vinv : Matrix n n ℝ := star U * CFC.sqrt P
  have hVV : V * Vinv = 1 := by
    calc
      V * Vinv = (CFC.sqrt P)⁻¹ * (U * star U) * CFC.sqrt P := by
        simp only [V, Vinv, Matrix.mul_assoc]
      _ = (CFC.sqrt P)⁻¹ * CFC.sqrt P := by rw [hU_mul, Matrix.mul_one]
      _ = 1 := Matrix.inv_mul_of_invertible (CFC.sqrt P)
  have hdiag :
      1 - (2 * α) • (Sig * P) =
        V * diagonal (fun i ↦ closedLoopEigenvalue hP hSig i α) * Vinv := by
    have h1 :
        1 - (2 * α) • (Sig * P) =
          (CFC.sqrt P)⁻¹ * (1 - (2 * α) • symmetrizedSigmaP P Sig) * CFC.sqrt P := by
      rw [sigma_mul_p_eq_inv_sqrt_mul_symmetrizedSigmaP hP Sig, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.inv_mul_of_invertible (CFC.sqrt P)]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h1, hS_diag]
    simp only [V, Vinv, Matrix.mul_assoc]
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_smul_one_sub_map_eq_prod hVV hdiag μ, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Spectral radius $\rho(\Sigma P) = \max_i |\lambda_i(\Sigma P)| = \max_i \lambda_i(\Sigma P)$
of $\Sigma P$ on a nonempty state space (Section 1, line 100 and Theorem 2, Eq. (25), line 368). -/
def sigmaPSpectralRadius [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (sigmaPEigenvalue hP hSig)

/-- Definitional unfolding of `sigmaPSpectralRadius`. -/
theorem sigmaPSpectralRadius_def [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) :
    sigmaPSpectralRadius hP hSig =
      Finset.univ.sup' Finset.univ_nonempty (sigmaPEigenvalue hP hSig) := by rfl

/-- Since every eigenvalue $\lambda_i(\Sigma P)$ is positive, $\rho(\Sigma P)$ coincides with
$\max_i |\lambda_i(\Sigma P)|$. -/
theorem sigmaPSpectralRadius_eq_sup'_abs [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) :
    sigmaPSpectralRadius hP hSig =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |sigmaPEigenvalue hP hSig i|) := by
  rw [sigmaPSpectralRadius_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  exact (abs_of_pos (sigmaPEigenvalue_pos hP hSig i)).symm

/-- Every eigenvalue $\lambda_i(\Sigma P)$ is bounded above by $\rho(\Sigma P)$. -/
theorem sigmaPEigenvalue_le_sigmaPSpectralRadius [Nonempty n] {P Sig : Matrix n n ℝ}
    (hP : P.PosDef) (hSig : Sig.PosDef) (i : n) :
    sigmaPEigenvalue hP hSig i ≤ sigmaPSpectralRadius hP hSig :=
  Finset.le_sup' (sigmaPEigenvalue hP hSig) (Finset.mem_univ i)

/-- The spectral radius $\rho(\Sigma P)$ is strictly positive. -/
theorem sigmaPSpectralRadius_pos [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) :
    0 < sigmaPSpectralRadius hP hSig := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact (sigmaPEigenvalue_pos hP hSig i₀).trans_le
    (sigmaPEigenvalue_le_sigmaPSpectralRadius hP hSig i₀)

/-- **Identification with Mathlib's canonical `spectralRadius ℂ`**: for $P \succ 0$ and
$\Sigma \succ 0$ on a nonempty state space, Mathlib's complex spectral radius
`spectralRadius ℂ ((Sig * P).map Complex.ofRealHom)` equals
`ENNReal.ofReal (sigmaPSpectralRadius hP hSig)`. -/
theorem spectralRadius_sigma_mul_p_eq [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) :
    spectralRadius ℂ ((Sig * P).map Complex.ofRealHom) =
      ENNReal.ofReal (sigmaPSpectralRadius hP hSig) := by
  have hnn_eq (i : n) :
      (‖(sigmaPEigenvalue hP hSig i : ℂ)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (sigmaPEigenvalue hP hSig i) := by
    have hpos : 0 ≤ sigmaPEigenvalue hP hSig i := (sigmaPEigenvalue_pos hP hSig i).le
    rw [ENNReal.ofReal]
    congr 1
    ext
    simp [Real.toNNReal_of_nonneg hpos, abs_of_nonneg hpos]
  rw [spectralRadius_eq_of_unital, spectrum_sigma_mul_p_eq hP hSig, iSup_range]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    rw [hnn_eq i]
    exact ENNReal.ofReal_le_ofReal (sigmaPEigenvalue_le_sigmaPSpectralRadius hP hSig i)
  · rw [sigmaPSpectralRadius_def]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (sigmaPEigenvalue hP hSig)
    rw [hi₀, ← hnn_eq i₀]
    exact le_iSup (fun i : n ↦ (‖(sigmaPEigenvalue hP hSig i : ℂ)‖₊ : ℝ≥0∞)) i₀

/-- Real-valued identification between Mathlib's canonical `spectralRadius ℂ` of $\Sigma P$ and
`sigmaPSpectralRadius hP hSig`. -/
theorem toReal_spectralRadius_sigma_mul_p_eq [Nonempty n] {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) :
    (spectralRadius ℂ ((Sig * P).map Complex.ofRealHom)).toReal =
      sigmaPSpectralRadius hP hSig := by
  rw [spectralRadius_sigma_mul_p_eq hP hSig,
    ENNReal.toReal_ofReal (sigmaPSpectralRadius_pos hP hSig).le]

end SimilaritySpectrum

/-! ### Section 4.2: Theorem 2 (Range of $\alpha$ for Closed-Loop Stability) -/

section Theorem2

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Single-mode stability condition** (Proof of Theorem 2, Eqs. (27)–(28), lines 379–384):
for $P \succ 0$, $\Sigma \succ 0$, and any $i \in n$,
$|1 - 2 \alpha \lambda_i(\Sigma P)| < 1 \iff 0 < \alpha \wedge \alpha < 1 / \lambda_i(\Sigma P)$. -/
theorem abs_closedLoopEigenvalue_lt_one_iff {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) (α : ℝ) :
    |closedLoopEigenvalue hP hSig i α| < 1 ↔
      0 < α ∧ α < 1 / sigmaPEigenvalue hP hSig i := by
  have hlam : 0 < sigmaPEigenvalue hP hSig i := sigmaPEigenvalue_pos hP hSig i
  rw [closedLoopEigenvalue_def, abs_lt, lt_div_iff₀ hlam]
  constructor
  · rintro ⟨h1, h2⟩
    have hα_pos : 0 < α * sigmaPEigenvalue hP hSig i := by linarith
    exact ⟨pos_of_mul_pos_left hα_pos hlam.le, by linarith⟩
  · rintro ⟨hα, hlt⟩
    have hα_pos : 0 < α * sigmaPEigenvalue hP hSig i := mul_pos hα hlam
    exact ⟨by linarith, by linarith⟩

/-- **Multi-mode eigenvalue stability characterization** (Proof of Theorem 2, Eqs. (25) and (27),
lines 368 and 379–385): on a nonempty state space,
$(\forall i,\; |1 - 2 \alpha \lambda_i(\Sigma P)| < 1) \iff
0 < \alpha \wedge \alpha < 1 / \rho(\Sigma P)$. -/
theorem forall_abs_closedLoopEigenvalue_lt_one_iff [Nonempty n] {P Sig : Matrix n n ℝ}
    (hP : P.PosDef) (hSig : Sig.PosDef) (α : ℝ) :
    (∀ i : n, |closedLoopEigenvalue hP hSig i α| < 1) ↔
      0 < α ∧ α < 1 / sigmaPSpectralRadius hP hSig := by
  simp_rw [abs_closedLoopEigenvalue_lt_one_iff hP hSig]
  have hρ : 0 < sigmaPSpectralRadius hP hSig := sigmaPSpectralRadius_pos hP hSig
  constructor
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hα : 0 < α := (hall i₀).1
    refine ⟨hα, (lt_div_iff₀ hρ).mpr ?_⟩
    rw [sigmaPSpectralRadius_def, ← lt_div_iff₀' hα, Finset.sup'_lt_iff]
    intro i _
    have hi := (lt_div_iff₀ (sigmaPEigenvalue_pos hP hSig i)).mp (hall i).2
    exact (lt_div_iff₀' hα).mpr hi
  · rintro ⟨hα, hlt⟩ i
    have hlt' : α * sigmaPSpectralRadius hP hSig < 1 := (lt_div_iff₀ hρ).mp hlt
    have hi_le : sigmaPEigenvalue hP hSig i ≤ sigmaPSpectralRadius hP hSig :=
      sigmaPEigenvalue_le_sigmaPSpectralRadius hP hSig i
    refine ⟨hα, (lt_div_iff₀ (sigmaPEigenvalue_pos hP hSig i)).mpr ?_⟩
    calc
      α * sigmaPEigenvalue hP hSig i ≤ α * sigmaPSpectralRadius hP hSig :=
        mul_le_mul_of_nonneg_left hi_le hα.le
      _ < 1 := hlt'

open scoped Matrix.Norms.L2Operator in
/-- Similarity relation for the closed-loop pencil $I - 2 \alpha \Sigma P$ and its $k$-th power:
$(I - 2 \alpha \Sigma P)^k = P^{-1/2} (I - 2 \alpha P^{1/2} \Sigma P^{1/2})^k P^{1/2}$. -/
theorem one_sub_two_alpha_sigma_mul_p_pow_eq {P : Matrix n n ℝ} (hP : P.PosDef)
    (Sig : Matrix n n ℝ) (α : ℝ) (k : ℕ) :
    (1 - (2 * α) • (Sig * P)) ^ k =
      (CFC.sqrt P)⁻¹ * (1 - (2 * α) • symmetrizedSigmaP P Sig) ^ k * CFC.sqrt P := by
  have hunit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  have h1 :
      1 - (2 * α) • (Sig * P) =
        (CFC.sqrt P)⁻¹ * (1 - (2 * α) • symmetrizedSigmaP P Sig) * CFC.sqrt P := by
    rw [sigma_mul_p_eq_inv_sqrt_mul_symmetrizedSigmaP hP Sig, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.inv_mul_of_invertible (CFC.sqrt P)]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  induction k with
  | zero =>
    simp [Matrix.inv_mul_of_invertible (CFC.sqrt P)]
  | succ k ih =>
    rw [pow_succ, ih, h1, pow_succ]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc (CFC.sqrt P), Matrix.mul_inv_of_invertible (CFC.sqrt P),
      Matrix.one_mul]

private lemma tendsto_pow_zero_iff_abs_lt_one (r : ℝ) :
    Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) ↔ |r| < 1 := by
  constructor
  · intro h
    by_contra hlt
    have hge : 1 ≤ |r| := not_lt.mp hlt
    have habs : Tendsto (fun k : ℕ ↦ |r| ^ k) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_pow, abs_zero] using (continuous_abs.tendsto 0).comp h
    have hle : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto' habs fun k ↦ one_le_pow₀ hge
    linarith
  · intro hlt
    have habs : Tendsto (fun k : ℕ ↦ |r| ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hlt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using habs.neg) habs
      (fun k ↦ by simpa [abs_pow] using neg_abs_le (r ^ k))
      (fun k ↦ by simpa [abs_pow] using le_abs_self (r ^ k))

private lemma isSchurStable_diagonal_iff (d : n → ℝ) :
    (diagonal d).IsSchurStable ↔ ∀ i : n, |d i| < 1 := by
  rw [Matrix.isSchurStable_iff]
  have hEntry :
      Tendsto (fun k : ℕ ↦ (diagonal d) ^ k) atTop (𝓝 0) ↔
        ∀ i j : n, Tendsto (fun k : ℕ ↦ ((diagonal d) ^ k) i j) atTop (𝓝 0) :=
    tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)
  rw [hEntry]
  simp_rw [diagonal_pow]
  constructor
  · intro h i
    have hi := h i i
    simpa only [diagonal_apply_eq, Pi.pow_apply, tendsto_pow_zero_iff_abs_lt_one] using hi
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simpa only [diagonal_apply_eq, Pi.pow_apply, tendsto_pow_zero_iff_abs_lt_one] using h i
    · simp [diagonal_apply_ne _ hij]

/-- **Spectral characterization of Schur stability of $I - 2 \alpha \Sigma P$**:
for $P \succ 0$ and $\Sigma \succ 0$, the matrix $I - 2 \alpha \Sigma P$ is Schur stable if and
only if $|1 - 2 \alpha \lambda_i(\Sigma P)| < 1$ for every $i \in n$. -/
theorem isSchurStable_one_sub_two_alpha_sigma_mul_p_iff_forall_abs_lt_one
    {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) (α : ℝ) :
    (1 - (2 * α) • (Sig * P)).IsSchurStable ↔
      ∀ i : n, |closedLoopEigenvalue hP hSig i α| < 1 := by
  have hunit : IsUnit (CFC.sqrt P) :=
    open scoped Matrix.Norms.L2Operator in hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ := hunit.invertible
  let hS := (posDef_symmetrizedSigmaP hP hSig).1
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ closedLoopEigenvalue hP hSig i α
  have hS_pow (k : ℕ) :
      (1 - (2 * α) • symmetrizedSigmaP P Sig) ^ k = U * (diagonal d ^ k) * star U := by
    have h1 := hS.one_sub_smul_eq_conjStarAlgAut_diagonal (2 * α)
    have hpow := congr_arg (fun M ↦ M ^ k) h1
    rw [← map_pow] at hpow
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, id_eq, U, d,
      closedLoopEigenvalue_def, sigmaPEigenvalue_def] using hpow
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  rw [← isSchurStable_diagonal_iff d]
  simp only [Matrix.isSchurStable_iff]
  constructor
  · intro h
    have hcont :
        Continuous (fun M : Matrix n n ℝ ↦
          star U * (CFC.sqrt P * M * (CFC.sqrt P)⁻¹) * U) := by fun_prop
    have hlim := (hcont.tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [Function.comp_apply, one_sub_two_alpha_sigma_mul_p_pow_eq hP Sig α k, hS_pow k]
    calc
      star U *
          (CFC.sqrt P * ((CFC.sqrt P)⁻¹ * (U * diagonal d ^ k * star U) * CFC.sqrt P) *
            (CFC.sqrt P)⁻¹) * U
          = star U *
              ((CFC.sqrt P * (CFC.sqrt P)⁻¹) * (U * diagonal d ^ k * star U) *
                (CFC.sqrt P * (CFC.sqrt P)⁻¹)) * U := by
        simp only [Matrix.mul_assoc]
      _ = (star U * U) * diagonal d ^ k * (star U * U) := by
        rw [Matrix.mul_inv_of_invertible (CFC.sqrt P), Matrix.one_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = diagonal d ^ k := by
        rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  · intro h
    have hcont :
        Continuous (fun M : Matrix n n ℝ ↦
          (CFC.sqrt P)⁻¹ * (U * M * star U) * CFC.sqrt P) := by fun_prop
    have hlim := (hcont.tendsto 0).comp h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [Function.comp_apply, ← hS_pow k, ← one_sub_two_alpha_sigma_mul_p_pow_eq hP Sig α k]

/-- **Spectral radius characterization of Schur stability of $I - 2 \alpha \Sigma P$**
(Theorem 2, Eq. (25)): on a nonempty state space, for $P \succ 0$ and
$\Sigma \succ 0$, $I - 2 \alpha \Sigma P$ is Schur stable if and only if
$0 < \alpha < 1 / \rho(\Sigma P)$, where $\rho(\Sigma P)$ is Mathlib's canonical
`(spectralRadius ℂ ((Sig * P).map Complex.ofRealHom)).toReal`. -/
theorem isSchurStable_one_sub_two_alpha_sigma_mul_p_iff [Nonempty n]
    {P Sig : Matrix n n ℝ} (hP : P.PosDef) (hSig : Sig.PosDef) (α : ℝ) :
    (1 - (2 * α) • (Sig * P)).IsSchurStable ↔
      0 < α ∧ α < 1 / (spectralRadius ℂ ((Sig * P).map Complex.ofRealHom)).toReal := by
  rw [toReal_spectralRadius_sigma_mul_p_eq hP hSig,
    isSchurStable_one_sub_two_alpha_sigma_mul_p_iff_forall_abs_lt_one hP hSig α,
    forall_abs_closedLoopEigenvalue_lt_one_iff hP hSig α]

/-- **Theorem 2: Range of $\alpha$ for closed-loop stability** (Section 4.2, lines 360–370,
Eq. (25) `\label{eq:landamSP}`):
Consider the dynamical system \eqref{eq:syst} on a nonempty state space `[Nonempty n]`. Suppose
$Y \succ 0$, $\Sigma \succ 0$, and the controller gain $K = F Y^{-1}$ satisfies the natural
gradient design parameterization $A Y + B F = Y - 2 \alpha \Sigma$ (`\label{eq:abky}`, so
$A + B K = I - 2 \alpha \Sigma P$ with $P = Y^{-1}$). (This strictly generalizes the paper
statement by omitting the unused controllability hypothesis.) Then the closed-loop dynamics
$A + B K$ is asymptotically (Schur) stable if and only if
$$0 < \alpha < \frac{1}{\rho(\Sigma P)}.$$ -/
theorem theorem2_closedLoop_isSchurStable_iff [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Y : Matrix n n ℝ} {F : Matrix m n ℝ} {Sig : Matrix n n ℝ}
    {α : ℝ} (hY : Y.PosDef) (hSig : Sig.PosDef)
    (habky : A * Y + B * F = Y - (2 * α) • Sig) :
    (A + B * feedbackGain F Y).IsSchurStable ↔
      0 < α ∧
        α < 1 / (spectralRadius ℂ ((Sig * lyapunovMatrix Y).map Complex.ofRealHom)).toReal := by
  rw [closedLoopMatrix_eq_one_sub_of_abky hY habky, lyapunovMatrix_def,
    isSchurStable_one_sub_two_alpha_sigma_mul_p_iff hY.inv hSig α]

/-- Every feasible solution $(Y, F, \Sigma, M)$ to the LMI problem of Theorem 1
(`IsNaturalGdLmiSolution A B W α lam Y F Sig M` with $W \succ 0$, $\alpha > 0$, $\lambda < 1$
on a nonempty state space) automatically satisfies the step-size stability bound
$0 < \alpha < 1 / \rho(\Sigma P)$ of Theorem 2. -/
theorem alpha_mem_Ioo_of_isNaturalGdLmiSolution [Nonempty n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {W : Matrix n n ℝ} {α lam : ℝ} {Y : Matrix n n ℝ}
    {F : Matrix m n ℝ} {Sig M : Matrix n n ℝ}
    (hW : W.PosDef) (hα : 0 < α) (hlam1 : lam < 1)
    (hsol : IsNaturalGdLmiSolution A B W α lam Y F Sig M) :
    0 < α ∧ α < 1 / (spectralRadius ℂ ((Sig * lyapunovMatrix Y).map Complex.ofRealHom)).toReal := by
  have hY : Y.PosDef := hsol.posDef_Y hW hα
  have hSig : Sig.PosDef := hsol.posDef_sig hW
  have habky : A * Y + B * F = Y - (2 * α) • Sig := (isNaturalGdLmiSolution_iff.mp hsol).1
  have hschur : (A + B * feedbackGain F Y).IsSchurStable :=
    (theorem1_natural_gd_control hW hα hlam1 hsol).2.2.2.2.2.2.1
  exact (theorem2_closedLoop_isSchurStable_iff hY hSig habky).mp hschur

end Theorem2

/-! ### Section 4.2: Remark 1 & Corollary 3 (Sensitivity of Closed-Loop Eigenvalues to $\alpha$) -/

section Corollary3

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Corollary 3 (Sensitivity to Step Size, `HasDerivAt` form)** (Section 4.2, Eq. (28), lines
392–411):
holding $(\Sigma, P)$ fixed as in Eq. (29), the derivative of the $i$-th closed-loop eigenvalue
$\lambda_i(\alpha) = 1 - 2 \alpha \lambda_{\Sigma P, i}$ with respect to the step size $\alpha$ is
$$\frac{\partial \lambda_i}{\partial \alpha} = -2 \lambda_{\Sigma P, i}.$$ -/
theorem hasDerivAt_closedLoopEigenvalue {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) (α : ℝ) :
    HasDerivAt (closedLoopEigenvalue hP hSig i) (-2 * sigmaPEigenvalue hP hSig i) α := by
  have hfn : closedLoopEigenvalue hP hSig i = fun a ↦ 1 - 2 * a * sigmaPEigenvalue hP hSig i := by
    funext a
    exact closedLoopEigenvalue_def hP hSig i a
  rw [hfn]
  have h1 : HasDerivAt (fun a : ℝ ↦ 2 * a * sigmaPEigenvalue hP hSig i)
      (2 * sigmaPEigenvalue hP hSig i) α := by
    simpa [mul_assoc] using
      ((hasDerivAt_id α).const_mul (2 : ℝ)).mul_const (sigmaPEigenvalue hP hSig i)
  have h2 : HasDerivAt (fun a : ℝ ↦ 1 - 2 * a * sigmaPEigenvalue hP hSig i)
      (0 - 2 * sigmaPEigenvalue hP hSig i) α :=
    (hasDerivAt_const α (1 : ℝ)).sub h1
  rwa [zero_sub, ← neg_mul] at h2

/-- **Corollary 3 (Sensitivity to Step Size, `deriv` form)** (Section 4.2, Eq. (28), line 396):
`deriv (closedLoopEigenvalue hP hSig i) α = -2 * sigmaPEigenvalue hP hSig i`. -/
@[simp]
theorem deriv_closedLoopEigenvalue {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) (α : ℝ) :
    deriv (closedLoopEigenvalue hP hSig i) α = -2 * sigmaPEigenvalue hP hSig i :=
  (hasDerivAt_closedLoopEigenvalue hP hSig i α).deriv

/-- **Remark 1 monotonicity**: holding $(\Sigma, P)$ fixed, each closed-loop eigenvalue
$\alpha \mapsto \lambda_i(\alpha) = 1 - 2 \alpha \lambda_{\Sigma P, i}$ is strictly decreasing in
the step size $\alpha$ (Section 4.2, Remark 1, lines 389–391). -/
theorem closedLoopEigenvalue_strictAnti {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) :
    StrictAnti (closedLoopEigenvalue hP hSig i) := by
  intro a b hab
  have hpos : 0 < sigmaPEigenvalue hP hSig i := sigmaPEigenvalue_pos hP hSig i
  rw [closedLoopEigenvalue_def, closedLoopEigenvalue_def]
  nlinarith

/-- At $\alpha = 0$, every closed-loop eigenvalue equals $1$. -/
@[simp]
theorem closedLoopEigenvalue_zero {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) :
    closedLoopEigenvalue hP hSig i 0 = 1 := by
  rw [closedLoopEigenvalue_def]
  ring

/-- Exact linear displacement of the $i$-th closed-loop eigenvalue from its open-step baseline
$\lambda_i(0) = 1$: $\lambda_i(\alpha) - \lambda_i(0) = -2 \alpha \lambda_{\Sigma P, i}$. -/
theorem closedLoopEigenvalue_sub_zero {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) (α : ℝ) :
    closedLoopEigenvalue hP hSig i α - closedLoopEigenvalue hP hSig i 0 =
      -2 * α * sigmaPEigenvalue hP hSig i := by
  rw [closedLoopEigenvalue_def, closedLoopEigenvalue_zero]
  ring

/-- For $\alpha \ge 0$, the magnitude of the eigenvalue shift
$|\lambda_i(\alpha) - \lambda_i(0)| = 2 \alpha \lambda_{\Sigma P, i}$ increases linearly with
$\alpha$ (Corollary 3, line 398). -/
theorem abs_closedLoopEigenvalue_sub_zero {P Sig : Matrix n n ℝ} (hP : P.PosDef)
    (hSig : Sig.PosDef) (i : n) {α : ℝ} (hα : 0 ≤ α) :
    |closedLoopEigenvalue hP hSig i α - closedLoopEigenvalue hP hSig i 0| =
      2 * α * sigmaPEigenvalue hP hSig i := by
  have hlam : 0 < sigmaPEigenvalue hP hSig i := sigmaPEigenvalue_pos hP hSig i
  rw [closedLoopEigenvalue_sub_zero,
    show -2 * α * sigmaPEigenvalue hP hSig i = -(2 * α * sigmaPEigenvalue hP hSig i) by ring,
    abs_neg, abs_of_nonneg (by positivity)]

end Corollary3

end

end Papers.arxiv_2503_06070
