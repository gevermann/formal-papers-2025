module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohith Reddy Mada, Rajasekhar Anguluri,
   "Structure Learning via ADMM in Networks obeying Conservation Laws", arXiv:2504.03189,
   https://arxiv.org/abs/2504.03189. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_03189.Defs
public import TauCeti.Analysis.Matrix.GeometricMean

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Unrestricted Maximum Likelihood Estimator and Convexity

Formalization of Proposition 2.1 (`prop: unrestricted MLE`, lines 459–467) and the convexity
properties of the regularized MLE objective (`line 441`) from Section 2 (`sec: prelims`) of
Rohith Reddy Mada and Rajasekhar Anguluri, *Structure Learning via ADMM in Networks obeying
Conservation Laws* (`arXiv:2504.03189`; `main.tex`).

## Main declarations

- `unrestrictedMleEstimator`: closed-form unrestricted MLE
  $\hat{L} = S^{-1/2}(S^{1/2}\Theta_x^{-1}S^{1/2})^{1/2}S^{-1/2} = S^{-1}\#\,\Theta_x^{-1}$
  (`prop: unrestricted MLE`, line 460).
- `unrestrictedMleEstimator_eq_sqrt`, `unrestrictedMleEstimator_posDef`,
  `unrestrictedMleEstimator_riccati`, `unrestrictedMleEstimator_unique_riccati`,
  `unrestrictedMleEstimator_first_order_optimality`: square-root formula, symmetric positive
  definiteness, unique positive semidefinite solution to the Riccati equation
  $L S L = \Theta_x^{-1}$, and zero-gradient optimality condition
  $\Theta_x \hat{L} S + S \hat{L} \Theta_x = 2 \hat{L}^{-1}$ (lines 460–465).
- `unrestrictedMleEstimator_le_unregNegLogLik`, `unrestrictedMleEstimator_isMinOn`,
  `unrestrictedMleEstimator_eq_of_unregNegLogLik_le`: global optimality and uniqueness of
  $\hat{L}$ as the minimizer of $f(L) = \mathrm{Tr}(S L \Theta_x L) - 2 \log\det(L)$ over
  $\mathcal{S}_p^{++}$ (`prop: unrestricted MLE`, lines 460–465).
- `unrestrictedMleEstimator_one_right`: specialization $\hat{L} = S^{-1/2}$ when $\Theta_x = I$
  (line 467).
- `offDiagL1Norm_convexOn`, `posDef_convex`, `trace_quad_strictConvexOn`: convexity of the
  off-diagonal $\ell_1$ regularizer, convexity of $\mathcal{S}_p^{++}$, and strict convexity of
  $L \mapsto \mathrm{Tr}(S L \Theta_x L)$ on $\mathcal{S}_p^{++}$ (line 441).

## Source correspondence

`main.tex`:
- `sec: prelims` (line 441): `offDiagL1Norm_convexOn`, `posDef_convex`,
  `trace_quad_strictConvexOn`.
- `prop: unrestricted MLE` (lines 459–465): `unrestrictedMleEstimator`,
  `unrestrictedMleEstimator_eq_sqrt`, `unrestrictedMleEstimator_posDef`,
  `unrestrictedMleEstimator_riccati`, `unrestrictedMleEstimator_unique_riccati`,
  `unrestrictedMleEstimator_first_order_optimality`,
  `unrestrictedMleEstimator_le_unregNegLogLik`, `unrestrictedMleEstimator_isMinOn`,
  `unrestrictedMleEstimator_eq_of_unregNegLogLik_le`.
- `sec: prelims` (line 467): `unrestrictedMleEstimator_one_right`.
-/

public section

noncomputable section

open Matrix Ring TauCeti
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2504_03189

/-! ### 1. Closed-Form Unrestricted MLE Estimator -/

section UnrestrictedEstimator

/-- Closed-form unrestricted maximum likelihood estimator
$\hat{L} = S^{-1/2}(S^{1/2}\Theta_x^{-1}S^{1/2})^{1/2}S^{-1/2}$ realized via the matrix
geometric mean $S^{-1}\#\,\Theta_x^{-1}$ (`prop: unrestricted MLE`, line 460). -/
@[expose] def unrestrictedMleEstimator {p : ℕ} (S Θx : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.geometricMean S⁻¹ʳ Θx⁻¹

/-- Definitional formula for `unrestrictedMleEstimator`. -/
lemma unrestrictedMleEstimator_def {p : ℕ} (S Θx : Matrix (Fin p) (Fin p) ℝ) :
    unrestrictedMleEstimator S Θx = TauCeti.geometricMean S⁻¹ʳ Θx⁻¹ := rfl

/-- `unrestrictedMleEstimator S Θx` is always symmetric. -/
theorem unrestrictedMleEstimator_isSymm {p : ℕ} (S Θx : Matrix (Fin p) (Fin p) ℝ) :
    (unrestrictedMleEstimator S Θx).IsSymm :=
  Matrix.isHermitian_geometricMean

/-- Explicit square-root formula
$\hat{L} = S^{-1/2}(S^{1/2}\Theta_x^{-1}S^{1/2})^{1/2}S^{-1/2}$ for positive definite $S$
(`prop: unrestricted MLE`, line 460). -/
theorem unrestrictedMleEstimator_eq_sqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (Θx : Matrix (Fin p) (Fin p) ℝ) :
    unrestrictedMleEstimator S Θx =
      (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * Θx⁻¹ * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
  rw [unrestrictedMleEstimator_def, hS.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- When $S \succ 0$ and $\Theta_x \succ 0$, the unrestricted estimator $\hat{L}$ is symmetric
positive definite (`prop: unrestricted MLE`, lines 460–465). -/
theorem unrestrictedMleEstimator_posDef {p : ℕ} {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    (unrestrictedMleEstimator S Θx).PosDef := by
  rw [unrestrictedMleEstimator_def]
  exact hS.posDef_geometricMean_ringInverse hΘx.inv

/-- The unrestricted estimator $\hat{L}$ satisfies the Riccati equation
$\hat{L} S \hat{L} = \Theta_x^{-1}$ (`prop: unrestricted MLE`, line 463). -/
theorem unrestrictedMleEstimator_riccati {p : ℕ} {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    unrestrictedMleEstimator S Θx * S * unrestrictedMleEstimator S Θx = Θx⁻¹ := by
  have h := hS.mul_mul_conjTranspose_geometricMean hΘx.inv.posSemidef
  rwa [Matrix.isHermitian_geometricMean.eq] at h

/-- Dual Riccati identity: for $S \succ 0$ and $\Theta_x \succ 0$, $\hat{L}$ also satisfies
$\hat{L} \Theta_x \hat{L} = S^{-1}$. -/
theorem unrestrictedMleEstimator_dual_riccati {p : ℕ} {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    unrestrictedMleEstimator S Θx * Θx * unrestrictedMleEstimator S Θx = S⁻¹ := by
  set Lhat := unrestrictedMleEstimator S Θx
  have hLhat : Lhat.PosDef := unrestrictedMleEstimator_posDef hS hΘx
  have hric : Lhat * S * Lhat = Θx⁻¹ := unrestrictedMleEstimator_riccati hS hΘx
  let _ : Invertible Lhat := hLhat.isUnit.invertible
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible Θx := hΘx.isUnit.invertible
  have h1 : (Lhat * S) * (Lhat * Θx * Lhat) = Lhat := by
    calc (Lhat * S) * (Lhat * Θx * Lhat)
        = (Lhat * S * Lhat) * Θx * Lhat := by simp only [Matrix.mul_assoc]
      _ = Θx⁻¹ * Θx * Lhat := by rw [hric]
      _ = Lhat := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  calc Lhat * Θx * Lhat
      = S⁻¹ * (Lhat⁻¹ * ((Lhat * S) * (Lhat * Θx * Lhat))) := by
        simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = S⁻¹ * (Lhat⁻¹ * Lhat) := by rw [h1]
    _ = S⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- Uniqueness in $\mathcal{S}_p^+$: any positive semidefinite $L$ solving $L S L = \Theta_x^{-1}$
equals $\hat{L}$ (`prop: unrestricted MLE`, line 464). -/
theorem unrestrictedMleEstimator_unique_riccati {p : ℕ} {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.PosSemidef) (hric : L * S * L = Θx⁻¹) :
    L = unrestrictedMleEstimator S Θx := by
  obtain ⟨_, _, huniq⟩ := hS.existsUnique_posSemidef_mul_mul hΘx.inv.posSemidef
  refine (huniq L ⟨hL, hric⟩).trans (huniq _ ⟨?_, ?_⟩).symm
  · exact (unrestrictedMleEstimator_posDef hS hΘx).posSemidef
  · exact unrestrictedMleEstimator_riccati hS hΘx

/-- Zero-gradient first-order optimality condition for the unregularized objective:
$\Theta_x \hat{L} S + S \hat{L} \Theta_x = 2 \hat{L}^{-1}$ (`prop: unrestricted MLE`, line 463). -/
theorem unrestrictedMleEstimator_first_order_optimality {p : ℕ} {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    Θx * unrestrictedMleEstimator S Θx * S + S * unrestrictedMleEstimator S Θx * Θx =
      (2 : ℝ) • (unrestrictedMleEstimator S Θx)⁻¹ := by
  set Lhat := unrestrictedMleEstimator S Θx
  have hLhat : Lhat.PosDef := unrestrictedMleEstimator_posDef hS hΘx
  have hric : Lhat * S * Lhat = Θx⁻¹ := unrestrictedMleEstimator_riccati hS hΘx
  let _ : Invertible Lhat := hLhat.isUnit.invertible
  let _ : Invertible Θx := hΘx.isUnit.invertible
  have hright : S * Lhat * Θx = Lhat⁻¹ := by
    calc S * Lhat * Θx
        = Lhat⁻¹ * (Lhat * S * Lhat) * Θx := by
          simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = Lhat⁻¹ * Θx⁻¹ * Θx := by rw [hric]
      _ = Lhat⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hleft : Θx * Lhat * S = Lhat⁻¹ := by
    have hT := congrArg Matrix.transpose hright
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS.isHermitian.isSymm.eq,
      hΘx.isHermitian.isSymm.eq, (unrestrictedMleEstimator_isSymm S Θx).eq,
      Matrix.transpose_nonsing_inv, (unrestrictedMleEstimator_isSymm S Θx).eq] at hT
    simpa only [Matrix.mul_assoc] using hT
  rw [hleft, hright, ← two_smul ℝ Lhat⁻¹]

/-- When $\Theta_x = I$, the unrestricted MLE reduces to $\hat{L} = S^{-1/2}$
(`sec: prelims`, line 467). -/
theorem unrestrictedMleEstimator_one_right {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    unrestrictedMleEstimator S 1 = (CFC.sqrt S)⁻¹ := by
  let _ : Invertible (CFC.sqrt S) := (hS.isStrictlyPositive.isUnit_cfcSqrt S).invertible
  rw [unrestrictedMleEstimator_eq_sqrt hS 1, inv_one, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg,
    Matrix.inv_mul_of_invertible, Matrix.one_mul]

end UnrestrictedEstimator

/-! ### 2. Global Optimality and Uniqueness of the Unrestricted MLE -/

section GlobalOptimality

/-- Value of the unregularized negative log-likelihood at $\hat{L}$:
$f(\hat{L}) = p - 2 \log\det(\hat{L})$. -/
theorem unregNegLogLik_unrestrictedMleEstimator {p : ℕ} {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    unregNegLogLik S Θx (unrestrictedMleEstimator S Θx) =
      (p : ℝ) - 2 * Real.log (unrestrictedMleEstimator S Θx).det := by
  set Lhat := unrestrictedMleEstimator S Θx
  let _ : Invertible S := hS.isUnit.invertible
  rw [unregNegLogLik_def]
  have htr : (S * Lhat * Θx * Lhat).trace = (p : ℝ) := by
    have hprod : S * Lhat * Θx * Lhat = 1 := by
      calc S * Lhat * Θx * Lhat
          = S * (Lhat * Θx * Lhat) := by simp only [Matrix.mul_assoc]
        _ = S * S⁻¹ := by rw [unrestrictedMleEstimator_dual_riccati hS hΘx]
        _ = 1 := Matrix.mul_inv_of_invertible S
    rw [hprod, Matrix.trace_one, Fintype.card_fin]
  rw [htr]

/-- Spectral inequality $\mathrm{Tr}(Q) - \log\det(Q) - p \ge 0$ for any symmetric positive
definite $p \times p$ matrix $Q$, with equality only when $Q = I_p$. -/
private lemma trace_sub_log_det_sub_card_nonneg {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) :
    0 ≤ Q.trace - Real.log Q.det - (p : ℝ) ∧
      (Q.trace - Real.log Q.det - (p : ℝ) = 0 → Q = 1) := by
  have heig_pos : ∀ i : Fin p, 0 < hQ.1.eigenvalues i := hQ.eigenvalues_pos
  have htr : Q.trace = ∑ i : Fin p, hQ.1.eigenvalues i := by
    simpa using hQ.1.trace_eq_sum_eigenvalues
  have hdet : Q.det = ∏ i : Fin p, hQ.1.eigenvalues i := by
    simpa using hQ.1.det_eq_prod_eigenvalues
  have hlog : Real.log Q.det = ∑ i : Fin p, Real.log (hQ.1.eigenvalues i) := by
    rw [hdet]
    exact Real.log_prod fun i _ ↦ (heig_pos i).ne'
  have hcard : (p : ℝ) = ∑ _i : Fin p, (1 : ℝ) := by simp
  have hdiff : Q.trace - Real.log Q.det - (p : ℝ) =
      ∑ i : Fin p, (hQ.1.eigenvalues i - Real.log (hQ.1.eigenvalues i) - 1) := by
    rw [htr, hlog, hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm_nonneg : ∀ i : Fin p,
      0 ≤ hQ.1.eigenvalues i - Real.log (hQ.1.eigenvalues i) - 1 := fun i ↦ by
    linarith [Real.log_le_sub_one_of_pos (heig_pos i)]
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  · intro heq0
    rw [hdiff] at heq0
    have hterm0 : ∀ i : Fin p, hQ.1.eigenvalues i = 1 := by
      intro i
      have hi0 : hQ.1.eigenvalues i - Real.log (hQ.1.eigenvalues i) - 1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp heq0 i (Finset.mem_univ i)
      by_contra hne
      have hy : hQ.1.eigenvalues i - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hexp := Real.add_one_lt_exp hy
      have hlog_eq : Real.log (hQ.1.eigenvalues i) = hQ.1.eigenvalues i - 1 := by linarith
      rw [← hlog_eq, Real.exp_log (heig_pos i)] at hexp
      linarith
    have hdiag :
        diagonal (RCLike.ofReal ∘ hQ.1.eigenvalues) = (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hterm0 i]
      · simp [hij]
    have hspec := hQ.1.spectral_theorem
    rw [hdiag, map_one] at hspec
    exact hspec

/-- Congruence reduction of the excess unregularized negative log-likelihood: for any
$L \in \mathcal{S}_p^{++}$, there exists $Q \in \mathcal{S}_p^{++}$ such that
$f(L) - f(\hat{L}) = \mathrm{Tr}(Q) - \log\det(Q) - p$ and $Q = I_p \implies L = \hat{L}$. -/
private lemma unregNegLogLik_sub_eq_trace_sub_log_det {p : ℕ}
    {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.PosDef) :
    ∃ Q : Matrix (Fin p) (Fin p) ℝ, Q.PosDef ∧
      unregNegLogLik S Θx L - unregNegLogLik S Θx (unrestrictedMleEstimator S Θx) =
        Q.trace - Real.log Q.det - (p : ℝ) ∧
      (Q = 1 → L = unrestrictedMleEstimator S Θx) := by
  set Lhat := unrestrictedMleEstimator S Θx
  have hLhat : Lhat.PosDef := unrestrictedMleEstimator_posDef hS hΘx
  set R := CFC.sqrt Lhat⁻¹
  have hR_unit : IsUnit R := hLhat.inv.isStrictlyPositive.isUnit_cfcSqrt Lhat⁻¹
  let _ : Invertible R := hR_unit.invertible
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Lhat⁻¹)).isHermitian.eq
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR_symm]
  have hRR : R * R = Lhat⁻¹ := CFC.sqrt_mul_sqrt_self Lhat⁻¹ hLhat.inv.posSemidef.nonneg
  have hRinvRinv : R⁻¹ * R⁻¹ = Lhat := by
    calc R⁻¹ * R⁻¹ = (R * R)⁻¹ := (Matrix.mul_inv_rev R R).symm
      _ = (Lhat⁻¹)⁻¹ := by rw [hRR]
      _ = Lhat := Matrix.nonsing_inv_nonsing_inv Lhat
            ((Matrix.isUnit_iff_isUnit_det Lhat).mp hLhat.isUnit)
  set M := R * L * R
  have hM : M.PosDef := by
    have hconj := hL.conjTranspose_mul_mul_same (B := R) (Matrix.mulVec_injective_of_isUnit hR_unit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm] at hconj
  have hL_eq : R⁻¹ * M * R⁻¹ = L := by
    calc R⁻¹ * M * R⁻¹
        = (R⁻¹ * R) * L * (R * R⁻¹) := by simp only [M, Matrix.mul_assoc]
      _ = L := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
  set A := R⁻¹ * S * R⁻¹
  have hRinv_unit : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hR_unit
  have hA : A.PosDef := by
    have hconj := hS.conjTranspose_mul_mul_same (B := R⁻¹)
      (Matrix.mulVec_injective_of_isUnit hRinv_unit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hR_inv_symm] at hconj
  have hRΘR : R⁻¹ * Θx * R⁻¹ = A⁻¹ := by
    have hA_mul : A * (R⁻¹ * Θx * R⁻¹) = 1 := by
      calc A * (R⁻¹ * Θx * R⁻¹)
          = R⁻¹ * (S * (R⁻¹ * R⁻¹) * Θx) * R⁻¹ := by simp only [A, Matrix.mul_assoc]
        _ = R⁻¹ * (S * Lhat * Θx) * R⁻¹ := by rw [hRinvRinv]
        _ = R⁻¹ * (S * (Lhat * Θx * Lhat) * Lhat⁻¹) * R⁻¹ := by
            let _ : Invertible Lhat := hLhat.isUnit.invertible
            simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = R⁻¹ * (S * S⁻¹ * Lhat⁻¹) * R⁻¹ := by
            rw [unrestrictedMleEstimator_dual_riccati hS hΘx]
        _ = R⁻¹ * (R * R) * R⁻¹ := by
            let _ : Invertible S := hS.isUnit.invertible
            rw [Matrix.mul_inv_of_invertible, Matrix.one_mul, hRR]
        _ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    exact (Matrix.inv_eq_right_inv hA_mul).symm
  set SA := CFC.sqrt A
  have hSA_unit : IsUnit SA := hA.isStrictlyPositive.isUnit_cfcSqrt A
  let _ : Invertible SA := hSA_unit.invertible
  have hSA_symm : SAᵀ = SA := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSA_inv_symm : (SA⁻¹)ᵀ = SA⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSA_symm]
  have hSASA : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSAinvSAinv : SA⁻¹ * SA⁻¹ = A⁻¹ := by
    calc SA⁻¹ * SA⁻¹ = (SA * SA)⁻¹ := (Matrix.mul_inv_rev SA SA).symm
      _ = A⁻¹ := by rw [hSASA]
  set P := SA * M * SA⁻¹
  have hP_unit : IsUnit P :=
    (hSA_unit.mul hM.isUnit).mul (Matrix.isUnit_nonsing_inv_iff.mpr hSA_unit)
  set Q := Pᵀ * P
  have hQ : Q.PosDef := by
    have hconj := (Matrix.PosDef.one (n := Fin p) (R := ℝ)).conjTranspose_mul_mul_same
      (B := P) (Matrix.mulVec_injective_of_isUnit hP_unit)
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using hconj
  have hQ_eq : Q = SA⁻¹ * (M * A * M) * SA⁻¹ := by
    have hPT : Pᵀ = SA⁻¹ * M * SA := by
      simp only [P, Matrix.transpose_mul, hM.isHermitian.isSymm.eq, hSA_symm, hSA_inv_symm,
        Matrix.mul_assoc]
    have hQ_def : Q = Pᵀ * P := rfl
    calc Q = (SA⁻¹ * M * SA) * (SA * M * SA⁻¹) := by rw [hQ_def, hPT]
      _ = SA⁻¹ * (M * (SA * SA) * M) * SA⁻¹ := by simp only [Matrix.mul_assoc]
      _ = SA⁻¹ * (M * A * M) * SA⁻¹ := by rw [hSASA]
  have htr : (S * L * Θx * L).trace = Q.trace := by
    have h1 : (S * L * Θx * L).trace = (A * M * A⁻¹ * M).trace := by
      calc (S * L * Θx * L).trace
          = ((S * (R⁻¹ * M * R⁻¹) * Θx * R⁻¹ * M) * R⁻¹).trace := by
            rw [← hL_eq]; simp only [Matrix.mul_assoc]
        _ = (R⁻¹ * (S * (R⁻¹ * M * R⁻¹) * Θx * R⁻¹ * M)).trace :=
            Matrix.trace_mul_comm _ R⁻¹
        _ = (A * M * (R⁻¹ * Θx * R⁻¹) * M).trace := by
            simp only [A, Matrix.mul_assoc]
        _ = (A * M * A⁻¹ * M).trace := by rw [hRΘR]
    have h2 : Q.trace = (A * M * A⁻¹ * M).trace := by
      calc Q.trace
          = ((SA⁻¹ * (M * A * M)) * SA⁻¹).trace := by rw [hQ_eq]
        _ = (SA⁻¹ * (SA⁻¹ * (M * A * M))).trace :=
            Matrix.trace_mul_comm _ SA⁻¹
        _ = ((A⁻¹ * M) * (A * M)).trace := by
            simp only [← Matrix.mul_assoc, hSAinvSAinv]
        _ = ((A * M) * (A⁻¹ * M)).trace :=
            Matrix.trace_mul_comm (A⁻¹ * M) (A * M)
        _ = (A * M * A⁻¹ * M).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
  have hM_det : M.det = (Lhat.det)⁻¹ * L.det := by
    calc M.det = R.det * L.det * R.det := by simp only [M, Matrix.det_mul]
      _ = (R * R).det * L.det := by rw [Matrix.det_mul]; ring
      _ = Lhat⁻¹.det * L.det := by rw [hRR]
      _ = (Lhat.det)⁻¹ * L.det := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hP_det : P.det = M.det := by
    have hSA_det_ne : SA.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det SA).mp hSA_unit |>.ne_zero
    calc P.det = SA.det * M.det * SA⁻¹.det := by simp only [P, Matrix.det_mul]
      _ = SA.det * M.det * (SA.det)⁻¹ := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      _ = M.det * (SA.det * (SA.det)⁻¹) := by ring
      _ = M.det := by rw [mul_inv_cancel₀ hSA_det_ne, mul_one]
  have hQ_det : Q.det = (M.det) ^ 2 := by
    calc Q.det = Pᵀ.det * P.det := Matrix.det_mul Pᵀ P
      _ = P.det * P.det := by rw [Matrix.det_transpose]
      _ = (M.det) ^ 2 := by rw [hP_det, sq]
  have hlog_Q : Real.log Q.det = 2 * (Real.log L.det - Real.log Lhat.det) := by
    rw [hQ_det, Real.log_pow, hM_det,
      Real.log_mul (inv_ne_zero hLhat.det_pos.ne') hL.det_pos.ne', Real.log_inv]
    push_cast
    ring
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [unregNegLogLik_unrestrictedMleEstimator hS hΘx, unregNegLogLik_def, htr, hlog_Q]
    ring
  · intro hQ1
    have hMAM : M * A * M = A := by
      calc M * A * M
          = (SA * SA⁻¹) * (M * A * M) * (SA⁻¹ * SA) := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
              Matrix.one_mul, Matrix.mul_one]
        _ = SA * (SA⁻¹ * (M * A * M) * SA⁻¹) * SA := by simp only [Matrix.mul_assoc]
        _ = SA * Q * SA := by rw [← hQ_eq]
        _ = SA * 1 * SA := by rw [hQ1]
        _ = A := by rw [Matrix.mul_one, hSASA]
    have hM1 : M = 1 :=
      (hA.existsUnique_posSemidef_mul_mul hA.posSemidef).unique
        ⟨hM.posSemidef, hMAM⟩
        ⟨Matrix.PosSemidef.one, by simp⟩
    calc L = R⁻¹ * M * R⁻¹ := hL_eq.symm
      _ = R⁻¹ * 1 * R⁻¹ := by rw [hM1]
      _ = R⁻¹ * R⁻¹ := by rw [Matrix.mul_one]
      _ = Lhat := hRinvRinv

/-- **Proposition 2.1 (Global Optimality of Unrestricted MLE, `prop: unrestricted MLE`)**:
for $S \succ 0$ and $\Theta_x \succ 0$, $\hat{L}$ minimizes the unregularized negative
log-likelihood $f(L) = \mathrm{Tr}(S L \Theta_x L) - 2 \log\det(L)$ over all $L \succ 0$. -/
theorem unrestrictedMleEstimator_le_unregNegLogLik {p : ℕ}
    {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.PosDef) :
    unregNegLogLik S Θx (unrestrictedMleEstimator S Θx) ≤ unregNegLogLik S Θx L := by
  obtain ⟨Q, hQ, hdiff, _⟩ := unregNegLogLik_sub_eq_trace_sub_log_det hS hΘx hL
  linarith [(trace_sub_log_det_sub_card_nonneg hQ).1]

/-- `IsMinOn` formulation of Proposition 2.1 on the positive definite cone $\mathcal{S}_p^{++}$. -/
theorem unrestrictedMleEstimator_isMinOn {p : ℕ}
    {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    IsMinOn (unregNegLogLik S Θx) {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (unrestrictedMleEstimator S Θx) :=
  fun _ hL ↦ unrestrictedMleEstimator_le_unregNegLogLik hS hΘx hL

/-- **Proposition 2.1 (Uniqueness of Global Minimizer, `prop: unrestricted MLE`)**:
any $L \succ 0$ achieving $f(L) \le f(\hat{L})$ must equal $\hat{L}$. -/
theorem unrestrictedMleEstimator_eq_of_unregNegLogLik_le {p : ℕ}
    {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.PosDef)
    (hle : unregNegLogLik S Θx L ≤ unregNegLogLik S Θx (unrestrictedMleEstimator S Θx)) :
    L = unrestrictedMleEstimator S Θx := by
  obtain ⟨Q, hQ, hdiff, hQ1⟩ := unregNegLogLik_sub_eq_trace_sub_log_det hS hΘx hL
  have hnonneg := (trace_sub_log_det_sub_card_nonneg hQ).1
  have heq0 : Q.trace - Real.log Q.det - (p : ℝ) = 0 := by linarith
  exact hQ1 ((trace_sub_log_det_sub_card_nonneg hQ).2 heq0)

/-- Characterization of global minimizers of $f(L)$ on $\mathcal{S}_p^{++}$. -/
theorem unrestrictedMleEstimator_unregNegLogLik_eq_iff {p : ℕ}
    {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.PosDef) :
    unregNegLogLik S Θx L = unregNegLogLik S Θx (unrestrictedMleEstimator S Θx) ↔
      L = unrestrictedMleEstimator S Θx :=
  ⟨fun h ↦ unrestrictedMleEstimator_eq_of_unregNegLogLik_le hS hΘx hL h.le,
   fun h ↦ by rw [h]⟩

end GlobalOptimality

/-! ### 3. Convexity of the Regularized MLE Objective -/

section Convexity

/-- The off-diagonal $\ell_1$-norm $\|L\|_{1,\mathrm{off}} = \sum_{i \neq j} |L_{ij}|$ is
convex on all real matrices (`sec: prelims`, line 441). -/
theorem offDiagL1Norm_convexOn {n : Type*} [Fintype n] [DecidableEq n] :
    ConvexOn ℝ Set.univ (offDiagL1Norm (n := n)) := by
  refine ⟨convex_univ, fun L₁ _ L₂ _ a b ha hb _ ↦ ?_⟩
  simp only [offDiagL1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc |a * L₁ i j + b * L₂ i j|
      ≤ |a * L₁ i j| + |b * L₂ i j| := abs_add_le _ _
    _ = a * |L₁ i j| + b * |L₂ i j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The cone $\mathcal{S}_p^{++}$ of symmetric positive definite matrices is convex
(`sec: prelims`, line 441). -/
theorem posDef_convex {p : ℕ} :
    Convex ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef} := by
  intro L₁ hL₁ L₂ hL₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hL₂
  · exact (hL₁.smul ha_pos).add_posSemidef (hL₂.posSemidef.smul hb)

/-- Frobenius-square representation of the quadratic trace term: for $S, \Theta_x \succ 0$ and
symmetric $L$, $\mathrm{Tr}(S L \Theta_x L) = \sum_{i,j} (S^{1/2} L \Theta_x^{1/2})_{ij}^2$. -/
theorem trace_quad_eq_sum_sq_sqrt_sandwich {p : ℕ}
    {S Θx L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) (hL : L.IsSymm) :
    (S * L * Θx * L).trace =
      ∑ i : Fin p, ∑ j : Fin p, ((CFC.sqrt S * L * CFC.sqrt Θx) i j) ^ 2 := by
  set W := CFC.sqrt S * L * CFC.sqrt Θx
  have hS_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hΘx_symm : (CFC.sqrt Θx)ᵀ = CFC.sqrt Θx := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Θx)).isHermitian.eq
  have hWTW : Wᵀ * W = CFC.sqrt Θx * (L * S * L) * CFC.sqrt Θx := by
    have hWT : Wᵀ = CFC.sqrt Θx * L * CFC.sqrt S := by
      simp only [W, Matrix.transpose_mul, hL.eq, hS_symm, hΘx_symm, Matrix.mul_assoc]
    calc Wᵀ * W
        = (CFC.sqrt Θx * L * CFC.sqrt S) * (CFC.sqrt S * L * CFC.sqrt Θx) := by rw [hWT]
      _ = CFC.sqrt Θx * (L * (CFC.sqrt S * CFC.sqrt S) * L) * CFC.sqrt Θx := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt Θx * (L * S * L) * CFC.sqrt Θx := by
          rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have htr_WTW : (Wᵀ * W).trace = (S * L * Θx * L).trace := by
    calc (Wᵀ * W).trace
        = ((CFC.sqrt Θx * (L * S * L)) * CFC.sqrt Θx).trace := by rw [hWTW]
      _ = (CFC.sqrt Θx * (CFC.sqrt Θx * (L * S * L))).trace :=
          Matrix.trace_mul_comm (CFC.sqrt Θx * (L * S * L)) (CFC.sqrt Θx)
      _ = ((CFC.sqrt Θx * CFC.sqrt Θx) * (L * S * L)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (L * (S * L * Θx)).trace := by
          rw [CFC.sqrt_mul_sqrt_self Θx hΘx.posSemidef.nonneg,
            Matrix.trace_mul_comm Θx (L * S * L)]
          simp only [Matrix.mul_assoc]
      _ = (S * L * Θx * L).trace :=
          Matrix.trace_mul_comm L (S * L * Θx)
  rw [← htr_WTW, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]

/-- For $S \succ 0$ and $\Theta_x \succ 0$, the quadratic trace function
$L \mapsto \mathrm{Tr}(S L \Theta_x L)$ is strictly convex on $\mathcal{S}_p^{++}$
(`sec: prelims`, line 441). -/
theorem trace_quad_strictConvexOn {p : ℕ}
    {S Θx : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hΘx : Θx.PosDef) :
    StrictConvexOn ℝ {L : Matrix (Fin p) (Fin p) ℝ | L.PosDef}
      (fun L ↦ (S * L * Θx * L).trace) := by
  refine ⟨posDef_convex, fun L₁ hL₁ L₂ hL₂ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  have hcomb : (a • L₁ + b • L₂).PosDef := posDef_convex hL₁ hL₂ ha.le hb.le hab
  rw [trace_quad_eq_sum_sq_sqrt_sandwich hS hΘx hcomb.isHermitian.isSymm,
    trace_quad_eq_sum_sq_sqrt_sandwich hS hΘx hL₁.isHermitian.isSymm,
    trace_quad_eq_sum_sq_sqrt_sandwich hS hΘx hL₂.isHermitian.isSymm]
  set W₁ := CFC.sqrt S * L₁ * CFC.sqrt Θx
  set W₂ := CFC.sqrt S * L₂ * CFC.sqrt Θx
  have hW_lin : CFC.sqrt S * (a • L₁ + b • L₂) * CFC.sqrt Θx = a • W₁ + b • W₂ := by
    simp only [W₁, W₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hW_lin]
  have hW_ne : W₁ ≠ W₂ := by
    intro hWeq
    let _ : Invertible (CFC.sqrt S) := (hS.isStrictlyPositive.isUnit_cfcSqrt S).invertible
    let _ : Invertible (CFC.sqrt Θx) := (hΘx.isStrictlyPositive.isUnit_cfcSqrt Θx).invertible
    apply hne
    calc L₁ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * L₁ * (CFC.sqrt Θx * (CFC.sqrt Θx)⁻¹) := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * L₁ * CFC.sqrt Θx) * (CFC.sqrt Θx)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * L₂ * CFC.sqrt Θx) * (CFC.sqrt Θx)⁻¹ := by
          change (CFC.sqrt S)⁻¹ * W₁ * (CFC.sqrt Θx)⁻¹ = (CFC.sqrt S)⁻¹ * W₂ * (CFC.sqrt Θx)⁻¹
          rw [hWeq]
      _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * L₂ * (CFC.sqrt Θx * (CFC.sqrt Θx)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = L₂ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
  have hexists_ne : ∃ i j : Fin p, W₁ i j ≠ W₂ i j := by
    by_contra hall
    push Not at hall
    exact hW_ne (Matrix.ext fun i j ↦ hall i j)
  have hid_scalar : ∀ x y : ℝ,
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    intro x y
    have ha1 : 1 - a = b := by linarith
    have hb1 : 1 - b = a := by linarith
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * (1 - a) * x ^ 2 + b * (1 - b) * y ^ 2 - 2 * a * b * x * y := by ring
      _ = a * b * x ^ 2 + b * a * y ^ 2 - 2 * a * b * x * y := by rw [ha1, hb1]
      _ = a * b * (x - y) ^ 2 := by ring
  rcases hexists_ne with ⟨i₀, j₀, hij₀⟩
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hsq : 0 ≤ a * b * (W₁ i j - W₂ i j) ^ 2 :=
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
    linarith [hid_scalar (W₁ i j) (W₂ i j)]
  · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hsq : 0 ≤ a * b * (W₁ i₀ j - W₂ i₀ j) ^ 2 :=
        mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
      linarith [hid_scalar (W₁ i₀ j) (W₂ i₀ j)]
    · have hsq_pos : 0 < a * b * (W₁ i₀ j₀ - W₂ i₀ j₀) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij₀))
      linarith [hid_scalar (W₁ i₀ j₀) (W₂ i₀ j₀)]

end Convexity

end Papers.arxiv_2504_03189
