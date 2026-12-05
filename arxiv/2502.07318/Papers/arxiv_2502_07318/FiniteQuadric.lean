module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_07318.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Polarized Channel Taylor Expansion, SNR Perturbation, and Finite-$M$ Quadric

Formalizes the polarized ULA Taylor expansion, second-order SNR expansion and third-order error
bound, $yz$-plane eigenstructure, array moment bounds, and finite-$M$ beamfocusing quadric under
standard Lean axioms.

## Main declarations
* Polarized Taylor operators: `polGradient`, `polHessian`, `polRemainder`,
  `polChannel_eq_taylor_add_remainder`.
* SNR expansion & error bound: `snrPerturbMatrix`, `snrStarMatrix`, `snrTaylorError`,
  `receivedSNR_eq_taylor_add_error`, `receivedSNR_eq_star_add_error`,
  `exists_nicePolynomial_snrTaylorError_bound`, `exists_snrTaylorError_not_uniform_in_z0`.
* Finite-$M$ quadric: `finiteQuadricDrift2`, `finiteQuadricDrift`, `finiteTransverseCurvature`,
  `finiteQuadricAMatrix`, `finiteQuadricBMatrix`, `finiteQuadricPlaneMatrix`,
  `finiteQuadricMatrix`.
* Moment bounds, eigenvector & $yz$-plane quadric: `arrayInvDistSum_pos`, `arrayInvDistSum_sq_le`,
  `arraySignedOffsetSum_sq_le`, `finiteTransverseCurvature_nonneg`,
  `finiteTransverseCurvature_pos`, `yzPlane_gram_eigvec`, `yzPlane_quadric_matrix_identity`,
  `yzPlane_quadric_filter_identity`, `yzPlane_quadric_identity`.

## Source correspondence and errata
Formalizes Section II (`\eqref{eq:TaylorChannel}`, `\label{cor:TaylorSNR}`,
`\label{prop:quadric}`, `\eqref{eq:SNRtaylorx0=0}`--`\eqref{eq:def_matrixBM}`), Appendix B
(`\label{sec:AppendixTaylorSNR}`), and Appendix C (`\label{sec:AppendixQuadric}`) of
`main.tex` (`arXiv:2502.07318v1`). In `arXiv:2502.07318v1`,
$|\epsilon_M| \le K \|\mathbf{\Delta}_r\|^3$ is stated with $K$ independent of
$\mathbf{r}_0, \mathbf{r}$, whereas Appendix B depends on $\min\{z_0, z\}^{-1}$;
`exists_nicePolynomial_snrTaylorError_bound` proves the sharp half-space bound and
`exists_snrTaylorError_not_uniform_in_z0` disproves global $z_0$-uniformity. Here `polHessian`
uses `channelHessian` (including $\frac{1}{2}$).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_07318
open Matrix
open scoped Matrix ComplexConjugate RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Polarized Multi-Element Taylor Operators -/
private def rowBlockMat (M tpol : ℕ) (F : Fin (2 * M + 1) → Matrix (Fin 3) (Fin 3) ℂ) : Matrix
    (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ :=
  Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then F mk.1 i ⟨mk.2.1, hk⟩ else 0
/-- Polarized ULA gradient matrix $\mathcal{G}_{\mathrm{pol}}(\mathbf{\Delta}_r)$. -/
def polGradient (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ := Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then
      channelGradient ξ lam (ulaElementPos M Δ_T mk.1) r₀ Δr i ⟨mk.2.1, hk⟩ else 0
theorem polGradient_def (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr :
    EuclideanSpace ℝ (Fin 3)) : polGradient M Δ_T lam ξ tpol r₀ Δr = Matrix.of fun i mk ↦
      if hk : mk.2.1 < 3 then
        channelGradient ξ lam (ulaElementPos M Δ_T mk.1) r₀ Δr i ⟨mk.2.1, hk⟩ else 0 := rfl
@[simp] theorem polGradient_apply (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ Δr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) :
    polGradient M Δ_T lam ξ tpol r₀ Δr i (m, k) = if hk : k.1 < 3 then
      channelGradient ξ lam (ulaElementPos M Δ_T m) r₀ Δr i ⟨k.1, hk⟩ else 0 := rfl
theorem polGradient_apply_of_le (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ} (htpol : tpol ≤ 3) (r₀ Δr
    : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) : polGradient M
    Δ_T lam ξ tpol r₀ Δr i (m, k) = channelGradient ξ lam (ulaElementPos M Δ_T m) r₀ Δr i ⟨k.1,
    Nat.lt_of_lt_of_le k.2 htpol⟩ := by rw [polGradient_apply, dite_eq_left]
/-- Polarized ULA Hessian matrix $\mathcal{H}_{\mathrm{pol}}(\mathbf{\Delta}_r)$. -/
def polHessian (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ := Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then
      channelHessian ξ lam (ulaElementPos M Δ_T mk.1) r₀ Δr i ⟨mk.2.1, hk⟩ else 0
theorem polHessian_def (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr : EuclideanSpace ℝ (Fin
    3)) : polHessian M Δ_T lam ξ tpol r₀ Δr = Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then
      channelHessian ξ lam (ulaElementPos M Δ_T mk.1) r₀ Δr i ⟨mk.2.1, hk⟩ else 0 := rfl
@[simp] theorem polHessian_apply (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ Δr : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) :
    polHessian M Δ_T lam ξ tpol r₀ Δr i (m, k) = if hk : k.1 < 3 then
      channelHessian ξ lam (ulaElementPos M Δ_T m) r₀ Δr i ⟨k.1, hk⟩ else 0 := rfl
theorem polHessian_apply_of_le (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ} (htpol : tpol ≤ 3) (r₀ Δr
    : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) : polHessian M
    Δ_T lam ξ tpol r₀ Δr i (m, k) = channelHessian ξ lam (ulaElementPos M Δ_T m) r₀ Δr i ⟨k.1,
    Nat.lt_of_lt_of_le k.2 htpol⟩ := by rw [polHessian_apply, dite_eq_left]
/-- Polarized ULA Taylor remainder $\mathcal{R}_{\mathrm{pol}}(\mathbf{r}_0, \mathbf{r})$. -/
def polRemainder (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ := Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then
      channelRemainder ξ lam (ulaElementPos M Δ_T mk.1) r₀ r i ⟨mk.2.1, hk⟩ else 0
theorem polRemainder_def (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ r : EuclideanSpace ℝ (Fin
    3)) : polRemainder M Δ_T lam ξ tpol r₀ r = Matrix.of fun i mk ↦ if hk : mk.2.1 < 3 then
      channelRemainder ξ lam (ulaElementPos M Δ_T mk.1) r₀ r i ⟨mk.2.1, hk⟩ else 0 := rfl
@[simp] theorem polRemainder_apply (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) :
    polRemainder M Δ_T lam ξ tpol r₀ r i (m, k) = if hk : k.1 < 3 then
      channelRemainder ξ lam (ulaElementPos M Δ_T m) r₀ r i ⟨k.1, hk⟩ else 0 := rfl
theorem polRemainder_apply_of_le (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ} (htpol : tpol ≤ 3) (r₀ r
    : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) : polRemainder M
    Δ_T lam ξ tpol r₀ r i (m, k) = channelRemainder ξ lam (ulaElementPos M Δ_T m) r₀ r i ⟨k.1,
    Nat.lt_of_lt_of_le k.2 htpol⟩ := by rw [polRemainder_apply, dite_eq_left]
/-- Exact polarized second-order Taylor decomposition of $\mathbf{H}_{\mathrm{pol}}$. -/
theorem polChannel_eq_taylor_add_remainder (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ r :
    EuclideanSpace ℝ (Fin 3)) : polChannel M Δ_T lam ξ tpol r = polChannel M Δ_T lam ξ tpol r₀ +
    polGradient M Δ_T lam ξ tpol r₀ (r - r₀) + polHessian M Δ_T lam ξ tpol r₀ (r - r₀) +
    polRemainder M Δ_T lam ξ tpol r₀ r := by
  ext i ⟨m, k⟩; simp only [Matrix.add_apply, polChannel_apply, polGradient_apply,
    polHessian_apply, polRemainder_apply]
  split_ifs with hk <;> [rw [channelRemainder_apply]; skip] <;> ring
/-! ### Received SNR Taylor Expansion and Third-Order Error Bound -/
/-- Second-order SNR perturbation matrix $(\ast)$ in the transmit-filter quadratic form. -/
def snrPerturbMatrix (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (2 * M + 1) × Fin tpol) (Fin (2 * M + 1) × Fin tpol) ℂ :=
  let H₀ := polChannel M Δ_T lam ξ tpol r₀; let G := polGradient M Δ_T lam ξ tpol r₀ Δr
  let K := polHessian M Δ_T lam ξ tpol r₀ Δr; Gᴴ * H₀ + H₀ᴴ * G + Kᴴ * H₀ + H₀ᴴ * K + Gᴴ * G
theorem snrPerturbMatrix_def (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ Δr : EuclideanSpace ℝ (Fin 3)) : snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr =
      let H₀ := polChannel M Δ_T lam ξ tpol r₀; let G := polGradient M Δ_T lam ξ tpol r₀ Δr
      let K := polHessian M Δ_T lam ξ tpol r₀ Δr
      Gᴴ * H₀ + H₀ᴴ * G + Kᴴ * H₀ + H₀ᴴ * K + Gᴴ * G := rfl
/-- Reduced $3 \times 3$ SNR perturbation matrix $(\star)$ for the matched spatial filter. -/
def snrStarMatrix (M : ℕ) (Δ_T lam lamMax : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ Δr : EuclideanSpace ℝ (Fin
    3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let H₀ := polChannel M Δ_T lam ξ tpol r₀; let G := polGradient M Δ_T lam ξ tpol r₀ Δr
  let K := polHessian M Δ_T lam ξ tpol r₀ Δr
  (1 / ((2 * M + 1 : ℕ) : ℂ)) • (H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ) +
    (1 / (((2 * M + 1 : ℕ) : ℂ) ^ 2 * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)
theorem snrStarMatrix_def (M : ℕ) (Δ_T lam lamMax : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ Δr : EuclideanSpace ℝ (Fin 3)) : snrStarMatrix M Δ_T lam lamMax ξ tpol r₀ Δr =
      let H₀ := polChannel M Δ_T lam ξ tpol r₀; let G := polGradient M Δ_T lam ξ tpol r₀ Δr
      let K := polHessian M Δ_T lam ξ tpol r₀ Δr
      (1 / ((2 * M + 1 : ℕ) : ℂ)) • (H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ) +
        (1 / (((2 * M + 1 : ℕ) : ℂ) ^ 2 * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ) := rfl
/-- Third-order error term $\epsilon_M$ in the second-order Taylor expansion of the SNR. -/
def snrTaylorError (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ) (w : EuclideanSpace ℂ
    (Fin (2 * M + 1) × Fin tpol)) (r₀ r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let Δr := r - r₀; let H₀ := polChannel M Δ_T lam ξ tpol r₀
  let G := polGradient M Δ_T lam ξ tpol r₀ Δr; let K := polHessian M Δ_T lam ξ tpol r₀ Δr
  let R := polRemainder M Δ_T lam ξ tpol r₀ r
  Pbar * (star (WithLp.ofLp w) ⬝ᵥ ((Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) +
    (H₀ + G + K)ᴴ * R + Rᴴ * R) *ᵥ WithLp.ofLp w)).re / (sigmaSq * ((2 * M + 1 : ℕ) : ℝ))
theorem snrTaylorError_def (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r₀ r : EuclideanSpace ℝ (Fin 3)) :
    snrTaylorError M Δ_T lam Pbar sigmaSq ξ tpol w r₀ r =
      let Δr := r - r₀; let H₀ := polChannel M Δ_T lam ξ tpol r₀
      let G := polGradient M Δ_T lam ξ tpol r₀ Δr; let K := polHessian M Δ_T lam ξ tpol r₀ Δr
      let R := polRemainder M Δ_T lam ξ tpol r₀ r
      Pbar * (star (WithLp.ofLp w) ⬝ᵥ ((Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) + (H₀ + G +
        K)ᴴ * R + Rᴴ * R) *ᵥ WithLp.ofLp w)).re / (sigmaSq * ((2 * M + 1 : ℕ) : ℝ)) := rfl
/-- Exact algebraic second-order Taylor expansion of the received SNR around $\mathbf{r}_0$. -/
theorem receivedSNR_eq_taylor_add_error (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ) (w :
    EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r₀ r : EuclideanSpace ℝ (Fin 3)) : receivedSNR
    M Δ_T lam Pbar sigmaSq ξ tpol w r = receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r₀ + (Pbar /
    sigmaSq) * (star (WithLp.ofLp w) ⬝ᵥ (snrPerturbMatrix M Δ_T lam ξ tpol r₀ (r - r₀) *ᵥ
    WithLp.ofLp w)).re / ((2 * M + 1 : ℕ) : ℝ) + snrTaylorError M Δ_T lam Pbar sigmaSq ξ tpol w r₀
    r := by
  set Δr := r - r₀; set H := polChannel M Δ_T lam ξ tpol r
  set H₀ := polChannel M Δ_T lam ξ tpol r₀; set G := polGradient M Δ_T lam ξ tpol r₀ Δr
  set K := polHessian M Δ_T lam ξ tpol r₀ Δr; set R := polRemainder M Δ_T lam ξ tpol r₀ r
  have hH : H = H₀ + G + K + R := polChannel_eq_taylor_add_remainder M Δ_T lam ξ tpol r₀ r
  have hHH : Hᴴ * H = H₀ᴴ * H₀ + snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr +
      (Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) + (H₀ + G + K)ᴴ * R + Rᴴ * R) := by
    rw [hH, snrPerturbMatrix_def]; simp only [Matrix.conjTranspose_add, Matrix.add_mul,
      Matrix.mul_add]; abel
  rw [receivedSNR_def, receivedSNR_def, snrTaylorError_def, hHH, Matrix.add_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re]; ring
/-- Reduced $3 \times 3$ quadratic-form reformulation of the second-order SNR expansion when
$\mathbf{w}$ is matched to an eigenvector $\mathbf{u}$ with eigenvalue $\lambda_{\max} > 0$. -/
theorem receivedSNR_eq_star_add_error (M : ℕ) (Δ_T lam Pbar sigmaSq lamMax : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ r : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3)) (w : EuclideanSpace ℂ (Fin (2
    * M + 1) × Fin tpol)) (hlamMax : 0 < lamMax) (heig : (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel
    M Δ_T lam ξ tpol r₀ * (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u = (lamMax : ℂ) • u)
    (hw : w = (1 / ((Real.sqrt (2 * M + 1) * Real.sqrt lamMax : ℝ) : ℂ)) • (polChannel M Δ_T lam ξ
    tpol r₀)ᴴ.toEuclideanLin u) : receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r = receivedSNR M
    Δ_T lam Pbar sigmaSq ξ tpol w r₀ + (Pbar / sigmaSq) * (star (WithLp.ofLp u) ⬝ᵥ (snrStarMatrix
    M Δ_T lam lamMax ξ tpol r₀ (r - r₀) *ᵥ WithLp.ofLp u)).re + snrTaylorError M Δ_T lam Pbar
    sigmaSq ξ tpol w r₀ r := by
  rw [receivedSNR_eq_taylor_add_error M Δ_T lam Pbar sigmaSq ξ tpol w r₀ r]; congr 1; congr 1
  set Δr := r - r₀; set H₀ := polChannel M Δ_T lam ξ tpol r₀
  set G := polGradient M Δ_T lam ξ tpol r₀ Δr; set K := polHessian M Δ_T lam ξ tpol r₀ Δr
  let nC : ℂ := ((2 * M + 1 : ℕ) : ℂ); let v₀ : Fin 3 → ℂ := WithLp.ofLp u
  have hMne : nC ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hlamC : (lamMax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamMax.ne'
  have hgram_u : (H₀ * H₀ᴴ) *ᵥ v₀ = (nC * (lamMax : ℂ)) • v₀ := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ WithLp.ofLp (nC • v)) heig
    simp only [Matrix.toLpLin_apply] at h1
    change nC • ((1 / nC) • ((H₀ * H₀ᴴ) *ᵥ v₀)) = nC • ((lamMax : ℂ) • v₀) at h1
    rwa [smul_smul, mul_one_div_cancel hMne, one_smul, smul_smul] at h1
  have hu_gram : star v₀ ᵥ* (H₀ * H₀ᴴ) = (nC * (lamMax : ℂ)) • star v₀ := by
    have hstar := congrArg star hgram_u
    rwa [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      star_smul, show star (nC * (lamMax : ℂ)) = nC * (lamMax : ℂ) by simp [nC]] at hstar
  set cw : ℂ := 1 / ((Real.sqrt (2 * M + 1) * Real.sqrt lamMax : ℝ) : ℂ)
  have hcw_sq : star cw * cw = 1 / (nC * (lamMax : ℂ)) := by
    rw [show star cw = cw by simp [cw]]; dsimp [cw, nC]; rw [one_div_mul_one_div,
      ← Complex.ofReal_mul, ← sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlamMax.le]
    push_cast; rfl
  have hquad_eq : star (WithLp.ofLp w) ⬝ᵥ (snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr *ᵥ
      WithLp.ofLp w) = (1 / (nC * (lamMax : ℂ))) *
      (star v₀ ⬝ᵥ ((H₀ * snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr * H₀ᴴ) *ᵥ v₀)) := by
    rw [show WithLp.ofLp w = cw • (H₀ᴴ *ᵥ v₀) by rw [hw]; rfl, Matrix.mulVec_smul, star_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm cw,
      hcw_sq, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  have hL (X : Matrix (Fin 3) (Fin 3) ℂ) : star v₀ ⬝ᵥ (((H₀ * H₀ᴴ) * X) *ᵥ v₀) =
      (nC * (lamMax : ℂ)) * (star v₀ ⬝ᵥ (X *ᵥ v₀)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hu_gram, smul_dotProduct, smul_eq_mul]
  have hred : star v₀ ⬝ᵥ ((H₀ * snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr * H₀ᴴ) *ᵥ v₀) =
      (nC * (lamMax : ℂ)) * (star v₀ ⬝ᵥ ((H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ +
        (1 / (nC * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)) *ᵥ v₀)) := by
    rw [show H₀ * snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr * H₀ᴴ = (H₀ * Gᴴ) * (H₀ * H₀ᴴ) +
      (H₀ * H₀ᴴ) * (G * H₀ᴴ) + (H₀ * Kᴴ) * (H₀ * H₀ᴴ) + (H₀ * H₀ᴴ) * (K * H₀ᴴ) +
      H₀ * Gᴴ * G * H₀ᴴ by rw [snrPerturbMatrix_def]; dsimp only; change H₀ * (Gᴴ * H₀ +
        H₀ᴴ * G + Kᴴ * H₀ + H₀ᴴ * K + Gᴴ * G) * H₀ᴴ = _; simp only [Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc]]
    simp only [Matrix.add_mulVec, dotProduct_add, hL]
    rw [← Matrix.mulVec_mulVec v₀ (H₀ * Gᴴ) (H₀ * H₀ᴴ),
      ← Matrix.mulVec_mulVec v₀ (H₀ * Kᴴ) (H₀ * H₀ᴴ), hgram_u]
    simp_rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc _ (1 / _),
      mul_one_div_cancel (mul_ne_zero hMne hlamC), one_mul]
  rw [mul_div_assoc]; congr 1
  rw [hquad_eq, hred, ← mul_assoc, one_div_mul_cancel (mul_ne_zero hMne hlamC), one_mul,
    ← show (1 / nC) • (H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ +
        (1 / (nC * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)) =
      snrStarMatrix M Δ_T lam lamMax ξ tpol r₀ Δr by
        rw [snrStarMatrix_def, smul_add, smul_smul]; congr 2; dsimp [nC]; ring,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show (1 / nC) = ((1 / ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) by dsimp [nC]; push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div_mul_eq_div]
private lemma sum_fin_tpol_eq_ite {α : Type*} [AddCommMonoid α] {tpol : ℕ} (htpol : tpol ≤ 3)
    (g : (j : Fin 3) → j.1 < tpol → α) :
    (∑ k : Fin tpol, g ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩ k.2) =
      ∑ j : Fin 3, if hj : j.1 < tpol then g j hj else 0 := by
  interval_cases tpol <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, add_assoc]
private lemma norm_rowBlock_toEuclideanLin_le (M : ℕ) {tpol : ℕ} (htpol : tpol ≤ 3) (F : Fin (2 *
    M + 1) → Matrix (Fin 3) (Fin 3) ℂ) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ m : Fin (2 * M + 1), ‖F m‖ ≤
    B) (x : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) : ‖(rowBlockMat M tpol
    F).toEuclideanLin x‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * B * ‖x‖ := by
  let xm : Fin (2 * M + 1) → EuclideanSpace ℂ (Fin 3) := fun m ↦
    WithLp.toLp 2 fun j : Fin 3 ↦ if hj : j.1 < tpol then x.ofLp (m, ⟨j.1, hj⟩) else 0
  have hsum_eq : (rowBlockMat M tpol F).toEuclideanLin x =
      ∑ m : Fin (2 * M + 1), (F m).toEuclideanLin (xm m) := by
    ext i; rw [Matrix.toLpLin_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (∑ k : Fin tpol, rowBlockMat M tpol F i (m, k) * x.ofLp (m, k)) =
      ∑ j : Fin 3, F m i j * (xm m).ofLp j
    calc _ = ∑ k : Fin tpol, F m i ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩ * x.ofLp (m, k) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [rowBlockMat]; rw [dite_eq_left]
      _ = ∑ j : Fin 3, if hj : j.1 < tpol then F m i j * x.ofLp (m, ⟨j.1, hj⟩) else 0 :=
          sum_fin_tpol_eq_ite htpol (fun j hj ↦ F m i j * x.ofLp (m, ⟨j.1, hj⟩))
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by dsimp [xm]; split_ifs <;> simp
  have hxm_sq : ∑ m : Fin (2 * M + 1), ‖xm m‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_congr rfl fun j _ ↦ by dsimp [xm]; split_ifs <;> simp).trans
      (sum_fin_tpol_eq_ite htpol (fun j hj ↦ ‖x.ofLp (m, ⟨j.1, hj⟩)‖ ^ 2)).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * M + 1)))
    (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖xm m‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hxm_sq] at hcs
  have hsum_xm : ∑ m : Fin (2 * M + 1), ‖xm m‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * ‖x‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs)
  calc ‖(rowBlockMat M tpol F).toEuclideanLin x‖
      = ‖∑ m : Fin (2 * M + 1), (F m).toEuclideanLin (xm m)‖ := by rw [hsum_eq]
    _ ≤ ∑ m : Fin (2 * M + 1), ‖(F m).toEuclideanLin (xm m)‖ := norm_sum_le _ _
    _ ≤ B * ∑ m : Fin (2 * M + 1), ‖xm m‖ := (Finset.sum_le_sum fun m _ ↦
        ((F m).l2_opNorm_mulVec (xm m)).trans (mul_le_mul_of_nonneg_right (hF m)
          (norm_nonneg _))).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * B * ‖x‖ :=
        (mul_le_mul_of_nonneg_left hsum_xm hB).trans_eq (by ring)
private lemma dot_conjTranspose_mul_eq_inner {M tpol : ℕ} (A B : Matrix (Fin 3) (Fin (2 * M + 1) ×
    Fin tpol) ℂ) (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) : star (WithLp.ofLp w) ⬝ᵥ
    ((Aᴴ * B) *ᵥ WithLp.ofLp w) = inner ℂ (A.toEuclideanLin w) (B.toEuclideanLin w) := by
  rw [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, Pi.star_apply, ← Complex.star_def, mul_comm]
private lemma re_conjTranspose_mul_comm {M tpol : ℕ} (A B : Matrix (Fin 3) (Fin (2 * M + 1) × Fin
    tpol) ℂ) (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) : (star (WithLp.ofLp w) ⬝ᵥ ((Bᴴ *
    A) *ᵥ WithLp.ofLp w)).re = (star (WithLp.ofLp w) ⬝ᵥ ((Aᴴ * B) *ᵥ WithLp.ofLp w)).re := by
  rw [dot_conjTranspose_mul_eq_inner, dot_conjTranspose_mul_eq_inner,
    ← inner_conj_symm (A.toEuclideanLin w), Complex.conj_re]
private lemma abs_re_conjTranspose_mul_div_le {M tpol : ℕ} {A B : Matrix (Fin 3) (Fin (2 * M + 1)
    × Fin tpol) ℂ} {w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)} {BA BB : ℝ} (hBA : 0 ≤ BA)
    (hBB : 0 ≤ BB) (hw : ‖w‖ ≤ 1) (hA : ‖A.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) *
    BA * ‖w‖) (hB : ‖B.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * BB * ‖w‖) : |(star
    (WithLp.ofLp w) ⬝ᵥ ((Aᴴ * B) *ᵥ WithLp.ofLp w)).re / ((2 * M + 1 : ℕ) : ℝ)| ≤ BA * BB := by
  have hMpos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hw2 : ‖w‖ * ‖w‖ ≤ 1 := (mul_le_mul hw hw (norm_nonneg w) zero_le_one).trans_eq (one_mul 1)
  have hre : |(star (WithLp.ofLp w) ⬝ᵥ ((Aᴴ * B) *ᵥ WithLp.ofLp w)).re| ≤
      ‖A.toEuclideanLin w‖ * ‖B.toEuclideanLin w‖ := by
    rw [dot_conjTranspose_mul_eq_inner]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hprod : ‖A.toEuclideanLin w‖ * ‖B.toEuclideanLin w‖ ≤ ((2 * M + 1 : ℕ) : ℝ) * (BA * BB) :=
    calc _ ≤ (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * BA * ‖w‖) *
          (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * BB * ‖w‖) := mul_le_mul hA hB (norm_nonneg _)
            (by positivity)
      _ = ((2 * M + 1 : ℕ) : ℝ) * (BA * BB) * (‖w‖ * ‖w‖) := by
          rw [show (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * BA * ‖w‖) *
            (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * BB * ‖w‖) = (Real.sqrt ((2 * M + 1 : ℕ) : ℝ) *
              Real.sqrt ((2 * M + 1 : ℕ) : ℝ)) * (BA * BB) * (‖w‖ * ‖w‖) by ring,
            Real.mul_self_sqrt hMpos.le]
      _ ≤ ((2 * M + 1 : ℕ) : ℝ) * (BA * BB) :=
          (mul_le_mul_of_nonneg_left hw2 (by positivity)).trans_eq (mul_one _)
  rw [abs_div, abs_of_pos hMpos]
  exact (div_le_div_of_nonneg_right (hre.trans hprod) hMpos.le).trans_eq
    (mul_div_cancel_left₀ _ hMpos.ne')
private lemma zMin_le_norm_sub_ulaElementPos {zMin : ℝ} (M : ℕ) (Δ_T : ℝ) {r : EuclideanSpace ℝ
    (Fin 3)} (hr : zMin ≤ r 2) (m : Fin (2 * M + 1)) : zMin ≤ ‖r - ulaElementPos M Δ_T m‖ := by
  have hp2 : ulaElementPos M Δ_T m 2 = 0 := by simp [ulaElementPos_apply]
  exact (show zMin ≤ r 2 - ulaElementPos M Δ_T m 2 by linarith).trans
    ((by simpa [Real.norm_eq_abs] using le_abs_self ((r - ulaElementPos M Δ_T m).ofLp
      (2 : Fin 3)) : _ ≤ ‖(r - ulaElementPos M Δ_T m).ofLp (2 : Fin 3)‖).trans
      (PiLp.norm_apply_le (r - ulaElementPos M Δ_T m) (2 : Fin 3)))
private lemma snr_err_poly_le {B₀ Bg Bh Br d : ℝ} (hB₀ : 0 ≤ B₀) (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh)
    (hBr : 0 ≤ Br) (hd0 : 0 ≤ d) : (d ≤ 1 → ∀ t1 t2 t3 t4 : ℝ, |t1| ≤ (Bg * d) * (Bh * d ^ 2) →
    |t2| ≤ (Bh * d ^ 2) * (Bh * d ^ 2) → |t3| ≤ (Br * d ^ 3) * (B₀ + Bg + Bh) → |t4| ≤ (Br * d ^
    3) * (Br * d ^ 3) → |2 * t1 + t2 + 2 * t3 + t4| ≤ (2 * (Bg * Bh) + Bh * Bh + 2 * (Br * (B₀ +
    Bg + Bh)) + Br * Br) * d ^ 3) ∧ (1 < d → ∀ t1 t2 t3 t4 t5 : ℝ, |t1| ≤ B₀ * B₀ → |t2| ≤ B₀ * B₀
    → |t3| ≤ (Bg * d) * B₀ → |t4| ≤ (Bh * d ^ 2) * B₀ → |t5| ≤ (Bg * d) * (Bg * d) → |t1 - t2 - (2
    * t3 + 2 * t4 + t5)| ≤ (2 * (B₀ * B₀) + 2 * (B₀ * Bg) + 2 * (B₀ * Bh) + Bg * Bg) * d ^ 3) :=
    by
  refine ⟨fun hd1 t1 t2 t3 t4 h1 h2 h3 h4 ↦ ?_, fun hd1 t1 t2 t3 t4 t5 h1 h2 h3 h4 h5 ↦ ?_⟩
  · have h21 : |2 * t1| = 2 * |t1| := by rw [abs_mul, abs_of_pos two_pos]
    have h23 : |2 * t3| = 2 * |t3| := by rw [abs_mul, abs_of_pos two_pos]
    have htri : |2 * t1 + t2 + 2 * t3 + t4| ≤ 2 * |t1| + |t2| + 2 * |t3| + |t4| := by
      linarith [abs_add_le (2 * t1 + t2 + 2 * t3) t4, abs_add_le (2 * t1 + t2) (2 * t3),
        abs_add_le (2 * t1) t2]
    have h2' : (Bh * d ^ 2) * (Bh * d ^ 2) ≤ (Bh * Bh) * d ^ 3 := (by ring : _ = (Bh * Bh) *
      d ^ 4).le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0 hd1 (by decide))
      (by positivity))
    have h4' : (Br * d ^ 3) * (Br * d ^ 3) ≤ (Br * Br) * d ^ 3 := (by ring : _ = (Br * Br) *
      d ^ 6).le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd0 hd1 (by decide))
      (by positivity))
    linarith
  · have h23 : |2 * t3| = 2 * |t3| := by rw [abs_mul, abs_of_pos two_pos]
    have h24 : |2 * t4| = 2 * |t4| := by rw [abs_mul, abs_of_pos two_pos]
    have htri : |t1 - t2 - (2 * t3 + 2 * t4 + t5)| ≤
        |t1| + |t2| + 2 * |t3| + 2 * |t4| + |t5| := by
      linarith [abs_sub (t1 - t2) (2 * t3 + 2 * t4 + t5), abs_sub t1 t2,
        abs_add_le (2 * t3 + 2 * t4) t5, abs_add_le (2 * t3) (2 * t4)]
    have hd_d3 : d ≤ d ^ 3 := by simpa using pow_le_pow_right₀ hd1.le (show 1 ≤ 3 by decide)
    have hd2_d3 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd1.le (show 2 ≤ 3 by decide)
    have h0' : B₀ * B₀ ≤ (B₀ * B₀) * d ^ 3 := by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hd1.le) (mul_nonneg hB₀ hB₀)
    have h3' : (Bg * d) * B₀ ≤ (B₀ * Bg) * d ^ 3 :=
      (by ring : _ = (B₀ * Bg) * d).le.trans (mul_le_mul_of_nonneg_left hd_d3 (by positivity))
    have h4' : (Bh * d ^ 2) * B₀ ≤ (B₀ * Bh) * d ^ 3 := (by ring : _ = (B₀ * Bh) *
      d ^ 2).le.trans (mul_le_mul_of_nonneg_left hd2_d3 (by positivity))
    have h5' : (Bg * d) * (Bg * d) ≤ (Bg * Bg) * d ^ 3 := (by ring : _ = (Bg * Bg) *
      d ^ 2).le.trans (mul_le_mul_of_nonneg_left hd2_d3 (by positivity))
    linarith
private lemma snrTaylorError_abs_le_of_bounds {M tpol : ℕ} {Pbar sigmaSq B₀ Bg Bh Br d : ℝ} {H H₀
    G K R : Matrix (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ} {w : EuclideanSpace ℂ (Fin (2 * M + 1)
    × Fin tpol)} (hPbar : 0 ≤ Pbar) (hsigma : 0 < sigmaSq) (hw : ‖w‖ ≤ 1) (hB₀ : 0 ≤ B₀) (hBg : 0
    ≤ Bg) (hBh : 0 ≤ Bh) (hBr : 0 ≤ Br) (hd0 : 0 ≤ d) (hH : ‖H.toEuclideanLin w‖ ≤ Real.sqrt ((2 *
    M + 1 : ℕ) : ℝ) * B₀ * ‖w‖) (hH₀ : ‖H₀.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) *
    B₀ * ‖w‖) (hG : ‖G.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Bg * d) * ‖w‖) (hK :
    ‖K.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Bh * d ^ 2) * ‖w‖) (hR :
    ‖R.toEuclideanLin w‖ ≤ Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Br * d ^ 3) * ‖w‖) (hdiff : H = H₀ +
    G + K + R) : |Pbar * (star (WithLp.ofLp w) ⬝ᵥ ((Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) +
    (H₀ + G + K)ᴴ * R + Rᴴ * R) *ᵥ WithLp.ofLp w)).re / (sigmaSq * ((2 * M + 1 : ℕ) : ℝ))| ≤ (Pbar
    / sigmaSq) * ((2 * (Bg * Bh) + Bh * Bh + 2 * (Br * (B₀ + Bg + Bh)) + Br * Br) + (2 * (B₀ * B₀)
    + 2 * (B₀ * Bg) + 2 * (B₀ * Bh) + Bg * Bg)) * d ^ 3 := by
  set vw := WithLp.ofLp w; set N : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  have hpoly := snr_err_poly_le hB₀ hBg hBh hBr hd0
  by_cases hd1 : d ≤ 1
  · set S := H₀ + G + K
    have hd2 : d ^ 2 ≤ 1 := (pow_le_pow_left₀ hd0 hd1 2).trans_eq (one_pow 2)
    have hS : ‖S.toEuclideanLin w‖ ≤ Real.sqrt N * (B₀ + Bg + Bh) * ‖w‖ := by
      have hG' : ‖G.toEuclideanLin w‖ ≤ Real.sqrt N * Bg * ‖w‖ :=
        hG.trans (by have := mul_le_mul_of_nonneg_left hd1 hBg; rw [mul_one] at this; gcongr)
      have hK' : ‖K.toEuclideanLin w‖ ≤ Real.sqrt N * Bh * ‖w‖ :=
        hK.trans (by have := mul_le_mul_of_nonneg_left hd2 hBh; rw [mul_one] at this; gcongr)
      rw [show S.toEuclideanLin w = H₀.toEuclideanLin w + G.toEuclideanLin w + K.toEuclideanLin w
        by ext i; simp [S, Matrix.toLpLin_apply]]
      linarith [norm_add_le (H₀.toEuclideanLin w + G.toEuclideanLin w) (K.toEuclideanLin w),
        norm_add_le (H₀.toEuclideanLin w) (G.toEuclideanLin w)]
    rw [show Pbar * (star vw ⬝ᵥ ((Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * S + Sᴴ * R + Rᴴ * R) *ᵥ
        vw)).re / (sigmaSq * N) = (Pbar / sigmaSq) *
        (2 * ((star vw ⬝ᵥ ((Gᴴ * K) *ᵥ vw)).re / N) + (star vw ⬝ᵥ ((Kᴴ * K) *ᵥ vw)).re / N +
          2 * ((star vw ⬝ᵥ ((Rᴴ * S) *ᵥ vw)).re / N) + (star vw ⬝ᵥ ((Rᴴ * R) *ᵥ vw)).re / N) by
      simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      rw [re_conjTranspose_mul_comm G K w, re_conjTranspose_mul_comm R S w]; ring,
      abs_mul, abs_of_nonneg (div_nonneg hPbar hsigma.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hpoly.1 hd1 _ _ _ _
      (abs_re_conjTranspose_mul_div_le (by positivity) (by positivity) hw hG hK)
      (abs_re_conjTranspose_mul_div_le (by positivity) (by positivity) hw hK hK)
      (abs_re_conjTranspose_mul_div_le (by positivity) (by positivity) hw hR hS)
      (abs_re_conjTranspose_mul_div_le (by positivity) (by positivity) hw hR hR)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg hd0 3)))
      (div_nonneg hPbar hsigma.le)
  · push Not at hd1
    rw [show Pbar * (star vw ⬝ᵥ ((Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) + (H₀ + G + K)ᴴ * R
      + Rᴴ * R) *ᵥ vw)).re / (sigmaSq * N) = (Pbar / sigmaSq) * ((star vw ⬝ᵥ ((Hᴴ * H) *ᵥ vw)).re
      / N - (star vw ⬝ᵥ ((H₀ᴴ * H₀) *ᵥ vw)).re / N - (2 * ((star vw ⬝ᵥ ((Gᴴ * H₀) *ᵥ vw)).re / N)
      + 2 * ((star vw ⬝ᵥ ((Kᴴ * H₀) *ᵥ vw)).re / N) +
            (star vw ⬝ᵥ ((Gᴴ * G) *ᵥ vw)).re / N)) by
      rw [show Gᴴ * K + Kᴴ * G + Kᴴ * K + Rᴴ * (H₀ + G + K) + (H₀ + G + K)ᴴ * R + Rᴴ * R =
        Hᴴ * H - H₀ᴴ * H₀ - (Gᴴ * H₀ + H₀ᴴ * G + Kᴴ * H₀ + H₀ᴴ * K + Gᴴ * G) by
          rw [hdiff]; simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        Complex.sub_re, Complex.add_re]
      rw [re_conjTranspose_mul_comm G H₀ w, re_conjTranspose_mul_comm K H₀ w]; ring,
      abs_mul, abs_of_nonneg (div_nonneg hPbar hsigma.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hpoly.2 hd1 _ _ _ _ _ (abs_re_conjTranspose_mul_div_le hB₀
      hB₀ hw hH hH) (abs_re_conjTranspose_mul_div_le hB₀ hB₀ hw hH₀ hH₀)
      (abs_re_conjTranspose_mul_div_le (by positivity) hB₀ hw hG hH₀)
      (abs_re_conjTranspose_mul_div_le (by positivity) hB₀ hw hK hH₀)
      (abs_re_conjTranspose_mul_div_le (by positivity) (by positivity) hw hG hG)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (pow_nonneg hd0 3)))
      (div_nonneg hPbar hsigma.le)
/-- Uniform half-space third-order bound on the SNR Taylor expansion error $\epsilon_M$:
there exists a nice polynomial $\mathrm{Q}$ depending only on $|\xi|, \bar{P}, \sigma^2, \lambda$
such that $|\epsilon_M| \le \mathrm{Q}(z_{\min}^{-1}) \|\mathbf{r} - \mathbf{r}_0\|^3$ uniformly
in $M$, $\Delta_T$, $\|\mathbf{w}\| \le 1$, and $z_{\min} \le r_{0,z}, r_z$ ($z_{\min} > 0$). -/
theorem exists_nicePolynomial_snrTaylorError_bound (ξ : ℂ) {lam Pbar sigmaSq : ℝ} (hlam : 0 < lam)
    (hPbar : 0 ≤ Pbar) (hsigma : 0 < sigmaSq) : ∃ Q : Polynomial ℝ, IsNicePolynomial Q ∧ ∀ (M : ℕ)
    (Δ_T : ℝ) {tpol : ℕ}, tpol ≤ 3 → ∀ (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)), ‖w‖ ≤
    1 → ∀ {zMin : ℝ}, 0 < zMin → ∀ (r₀ r : EuclideanSpace ℝ (Fin 3)), zMin ≤ r₀ 2 → zMin ≤ r 2 →
    |snrTaylorError M Δ_T lam Pbar sigmaSq ξ tpol w r₀ r| ≤ Q.eval zMin⁻¹ * ‖r - r₀‖ ^ 3 := by
  obtain ⟨Pg, hPg, hPg_bound⟩ := exists_nicePolynomial_channelGradient_bound ξ hlam
  obtain ⟨Ph, hPh, hPh_bound⟩ := exists_nicePolynomial_channelHessian_bound ξ hlam
  obtain ⟨Pr, hPr, hPr_bound⟩ := channel_taylor_expansion_zMin ξ hlam
  let P₀ : Polynomial ℝ := Polynomial.C (‖ξ‖ / lam) * Polynomial.X
  have hP₀ : IsNicePolynomial P₀ :=
    isNicePolynomial_mul (isNicePolynomial_C (by positivity)) isNicePolynomial_X
  let Qs : Polynomial ℝ := Polynomial.C 2 * (Pg * Ph) + Ph * Ph +
    Polynomial.C 2 * (Pr * (P₀ + Pg + Ph)) + Pr * Pr
  let Ql : Polynomial ℝ := Polynomial.C 2 * (P₀ * P₀) + Polynomial.C 2 * (P₀ * Pg) +
    Polynomial.C 2 * (P₀ * Ph) + Pg * Pg
  let Q : Polynomial ℝ := Polynomial.C (Pbar / sigmaSq) * (Qs + Ql)
  have h2 : IsNicePolynomial (Polynomial.C (2 : ℝ)) := isNicePolynomial_C (by norm_num)
  have hQs : IsNicePolynomial Qs := isNicePolynomial_add (isNicePolynomial_add
    (isNicePolynomial_add (isNicePolynomial_mul h2 (isNicePolynomial_mul hPg hPh))
      (isNicePolynomial_mul hPh hPh)) (isNicePolynomial_mul h2 (isNicePolynomial_mul hPr
      (isNicePolynomial_add (isNicePolynomial_add hP₀ hPg) hPh)))) (isNicePolynomial_mul hPr hPr)
  have hQl : IsNicePolynomial Ql := isNicePolynomial_add (isNicePolynomial_add
    (isNicePolynomial_add (isNicePolynomial_mul h2 (isNicePolynomial_mul hP₀ hP₀))
      (isNicePolynomial_mul h2 (isNicePolynomial_mul hP₀ hPg)))
    (isNicePolynomial_mul h2 (isNicePolynomial_mul hP₀ hPh))) (isNicePolynomial_mul hPg hPg)
  refine ⟨Q, isNicePolynomial_mul (isNicePolynomial_C (by positivity))
    (isNicePolynomial_add hQs hQl), fun M Δ_T {tpol} htpol w hw {zMin} hzMin r₀ r hr₀ hr ↦ ?_⟩
  set Δr := r - r₀; set d := ‖Δr‖; have hzI : 0 ≤ zMin⁻¹ := inv_nonneg.mpr hzMin.le
  set B₀ : ℝ := P₀.eval zMin⁻¹; set Bg : ℝ := Pg.eval zMin⁻¹
  set Bh : ℝ := Ph.eval zMin⁻¹; set Br : ℝ := Pr.eval zMin⁻¹
  have hB₀ := eval_nonneg_of_isNicePolynomial hP₀ hzI
  have hBg := eval_nonneg_of_isNicePolynomial hPg hzI
  have hBh := eval_nonneg_of_isNicePolynomial hPh hzI
  have hBr := eval_nonneg_of_isNicePolynomial hPr hzI
  have hB₀_eq : B₀ = ‖ξ‖ / lam * zMin⁻¹ := by
    simp only [B₀, P₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hH_le (r' : EuclideanSpace ℝ (Fin 3)) (hr' : zMin ≤ r' 2) :
      ‖(polChannel M Δ_T lam ξ tpol r').toEuclideanLin w‖ ≤
        Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * B₀ * ‖w‖ := by
    rw [show polChannel M Δ_T lam ξ tpol r' = rowBlockMat M tpol
      (fun m ↦ elementChannel ξ lam (ulaElementPos M Δ_T m) r') from rfl]
    exact norm_rowBlock_toEuclideanLin_le M htpol _ hB₀ (fun m ↦
      (l2_opNorm_elementChannel_le ξ hlam.le _ r').trans ((mul_le_mul_of_nonneg_left
        (inv_anti₀ hzMin (zMin_le_norm_sub_ulaElementPos M Δ_T hr' m)) (by positivity)).trans_eq
        hB₀_eq.symm)) w
  have hG : ‖(polGradient M Δ_T lam ξ tpol r₀ Δr).toEuclideanLin w‖ ≤
      Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Bg * d) * ‖w‖ := by
    rw [show polGradient M Δ_T lam ξ tpol r₀ Δr = rowBlockMat M tpol
      (fun m ↦ channelGradient ξ lam (ulaElementPos M Δ_T m) r₀ Δr) from rfl]
    exact norm_rowBlock_toEuclideanLin_le M htpol _ (by positivity) (fun m ↦ by
      have hnm := zMin_le_norm_sub_ulaElementPos M Δ_T hr₀ m
      exact (hPg_bound _ r₀ Δr (sub_ne_zero.mp (norm_pos_iff.mp
        (lt_of_lt_of_le hzMin hnm)))).trans (mul_le_mul_of_nonneg_right
        (eval_mono_of_isNicePolynomial hPg (by positivity) (inv_anti₀ hzMin hnm))
        (norm_nonneg _))) w
  have hK : ‖(polHessian M Δ_T lam ξ tpol r₀ Δr).toEuclideanLin w‖ ≤
      Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Bh * d ^ 2) * ‖w‖ := by
    rw [show polHessian M Δ_T lam ξ tpol r₀ Δr = rowBlockMat M tpol
      (fun m ↦ channelHessian ξ lam (ulaElementPos M Δ_T m) r₀ Δr) from rfl]
    exact norm_rowBlock_toEuclideanLin_le M htpol _ (by positivity) (fun m ↦ by
      have hnm := zMin_le_norm_sub_ulaElementPos M Δ_T hr₀ m
      exact (hPh_bound _ r₀ Δr (sub_ne_zero.mp (norm_pos_iff.mp
        (lt_of_lt_of_le hzMin hnm)))).trans (mul_le_mul_of_nonneg_right
        (eval_mono_of_isNicePolynomial hPh (by positivity) (inv_anti₀ hzMin hnm))
        (sq_nonneg _))) w
  have hR : ‖(polRemainder M Δ_T lam ξ tpol r₀ r).toEuclideanLin w‖ ≤
      Real.sqrt ((2 * M + 1 : ℕ) : ℝ) * (Br * d ^ 3) * ‖w‖ := by
    rw [show polRemainder M Δ_T lam ξ tpol r₀ r = rowBlockMat M tpol
      (fun m ↦ channelRemainder ξ lam (ulaElementPos M Δ_T m) r₀ r) from rfl]
    exact norm_rowBlock_toEuclideanLin_le M htpol _ (by positivity) (fun m ↦
      hPr_bound hzMin (ulaElementPos M Δ_T m) r₀ r (by simp [ulaElementPos_apply]) hr₀ hr) w
  rw [snrTaylorError_def, show Q.eval zMin⁻¹ = (Pbar / sigmaSq) *
      ((2 * (Bg * Bh) + Bh * Bh + 2 * (Br * (B₀ + Bg + Bh)) + Br * Br) +
        (2 * (B₀ * B₀) + 2 * (B₀ * Bg) + 2 * (B₀ * Bh) + Bg * Bg)) by
    simp only [Q, Qs, Ql, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      B₀, Bg, Bh, Br]]
  exact snrTaylorError_abs_le_of_bounds hPbar hsigma hw hB₀ hBg hBh hBr (norm_nonneg _) (hH_le r
    hr) (hH_le r₀ hr₀) hG hK hR (polChannel_eq_taylor_add_remainder M Δ_T lam ξ tpol r₀ r)
/-! ### Finite-$M$ Quadric Definitions -/
/-- Two-dimensional $yz$-plane drift vector
$\mathfrak{m}_M^{(2)} = \frac{1}{s_M^{(2)}} [-\bar{s}_M^{(3)}, z_0 s_M^{(4)}]^T$. -/
def finiteQuadricDrift2 (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) := (arrayInvDistSum M Δ_T r₀ 2)⁻¹ •
    !₂[-(arraySignedOffsetSum M Δ_T r₀ 3), r₀ 2 * arrayInvDistSum M Δ_T r₀ 4]
theorem finiteQuadricDrift2_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricDrift2 M Δ_T r₀ = (arrayInvDistSum M Δ_T r₀ 2)⁻¹ •
      !₂[-(arraySignedOffsetSum M Δ_T r₀ 3), r₀ 2 * arrayInvDistSum M Δ_T r₀ 4] := rfl
@[simp] theorem finiteQuadricDrift2_apply (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 2) : finiteQuadricDrift2 M Δ_T r₀ i =
      if i = 0 then -(arraySignedOffsetSum M Δ_T r₀ 3) / arrayInvDistSum M Δ_T r₀ 2
      else r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 / arrayInvDistSum M Δ_T r₀ 2 := by
  rw [finiteQuadricDrift2_def]; fin_cases i <;> simp [div_eq_inv_mul]
/-- Three-dimensional finite-$M$ drift vector
$\mathfrak{m}_M = [0, (\mathfrak{m}_M^{(2)})^T]^T$. -/
def finiteQuadricDrift (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin
    3) :=
  !₂[0, finiteQuadricDrift2 M Δ_T r₀ 0, finiteQuadricDrift2 M Δ_T r₀ 1]
theorem finiteQuadricDrift_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricDrift M Δ_T r₀ =
      !₂[0, finiteQuadricDrift2 M Δ_T r₀ 0, finiteQuadricDrift2 M Δ_T r₀ 1] := rfl
@[simp] theorem finiteQuadricDrift_apply_zero (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricDrift M Δ_T r₀ 0 = 0 := rfl
@[simp] theorem finiteQuadricDrift_apply_succ (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (j
    : Fin 2) : finiteQuadricDrift M Δ_T r₀ j.succ = finiteQuadricDrift2 M Δ_T r₀ j := by
  fin_cases j <;> rfl
/-- Transverse ($x$-axis) curvature $\gamma_M^{(1)}$ in the finite-$M$ quadric expansion. -/
def finiteTransverseCurvature (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 * arrayInvDistSum M Δ_T r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 - (arraySignedOffsetSum M Δ_T r₀ 3)
    ^ 2 - r₀ 2 ^ 2 * (arrayInvDistSum M Δ_T r₀ 4) ^ 2) / (arrayInvDistSum M Δ_T r₀ 2) ^ 2
theorem finiteTransverseCurvature_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteTransverseCurvature M Δ_T r₀ = (3 * arrayInvDistSum M Δ_T r₀ 2 * arrayInvDistSum M Δ_T
      r₀ 4 - (arraySignedOffsetSum M Δ_T r₀ 3) ^ 2 - r₀ 2 ^ 2 * (arrayInvDistSum M Δ_T r₀ 4) ^ 2)
      / (arrayInvDistSum M Δ_T r₀ 2) ^ 2 := rfl
@[simp] theorem finiteTransverseCurvature_zero_origin (M : ℕ) : finiteTransverseCurvature M 0 0 =
    0 := by
  rw [finiteTransverseCurvature_def, show arrayInvDistSum M 0 0 2 = 0 by
    simp [arrayInvDistSum_def, ulaElementPos_def]]; norm_num
/-- Wavelength-independent $2 \times 2$ curvature matrix $\mathcal{A}_M$ on the $yz$-plane. -/
def finiteQuadricAMatrix (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin
    2) ℝ :=
  let s₂ := arrayInvDistSum M Δ_T r₀ 2; let s₄ := arrayInvDistSum M Δ_T r₀ 4
  let s₆ := arrayInvDistSum M Δ_T r₀ 6; let sb₃ := arraySignedOffsetSum M Δ_T r₀ 3
  let sb₅ := arraySignedOffsetSum M Δ_T r₀ 5; let z₀ := r₀ 2
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then ((3 * z₀ ^ 2 * s₆ - 2 * s₄) * s₂ - sb₃ ^ 2) / s₂ ^ 2
      else ((s₄ * sb₃ + 3 * s₂ * sb₅) * z₀) / s₂ ^ 2
    else if j = 0 then ((s₄ * sb₃ + 3 * s₂ * sb₅) * z₀) / s₂ ^ 2
      else ((s₄ - 3 * s₆ * z₀ ^ 2) * s₂ - (s₄ * z₀) ^ 2) / s₂ ^ 2
theorem finiteQuadricAMatrix_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricAMatrix M Δ_T r₀ = Matrix.of fun i j ↦ finiteQuadricAMatrix M Δ_T r₀ i j := rfl
@[simp] theorem finiteQuadricAMatrix_apply (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 2) : finiteQuadricAMatrix M Δ_T r₀ i j =
      let s₂ := arrayInvDistSum M Δ_T r₀ 2; let s₄ := arrayInvDistSum M Δ_T r₀ 4
      let s₆ := arrayInvDistSum M Δ_T r₀ 6; let sb₃ := arraySignedOffsetSum M Δ_T r₀ 3
      let sb₅ := arraySignedOffsetSum M Δ_T r₀ 5; let z₀ := r₀ 2
      if i = 0 then if j = 0 then ((3 * z₀ ^ 2 * s₆ - 2 * s₄) * s₂ - sb₃ ^ 2) / s₂ ^ 2
        else ((s₄ * sb₃ + 3 * s₂ * sb₅) * z₀) / s₂ ^ 2
      else if j = 0 then ((s₄ * sb₃ + 3 * s₂ * sb₅) * z₀) / s₂ ^ 2
        else ((s₄ - 3 * s₆ * z₀ ^ 2) * s₂ - (s₄ * z₀) ^ 2) / s₂ ^ 2 := rfl
theorem finiteQuadricAMatrix_isSymm (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricAMatrix M Δ_T r₀).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Wavelength-weighted $2 \times 2$ curvature matrix $\mathcal{B}_M$ on the $yz$-plane. -/
def finiteQuadricBMatrix (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin
    2) ℝ :=
  let s₂ := arrayInvDistSum M Δ_T r₀ 2; let s₃ := arrayInvDistSum M Δ_T r₀ 3
  let s₄ := arrayInvDistSum M Δ_T r₀ 4; let sb₂ := arraySignedOffsetSum M Δ_T r₀ 2
  let sb₃ := arraySignedOffsetSum M Δ_T r₀ 3; let z₀ := r₀ 2
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then (s₂ ^ 2 - z₀ ^ 2 * s₂ * s₄ - sb₂ ^ 2) / s₂ ^ 2
      else ((sb₂ * s₃ - sb₃ * s₂) * z₀) / s₂ ^ 2
    else if j = 0 then ((sb₂ * s₃ - sb₃ * s₂) * z₀) / s₂ ^ 2
      else (z₀ ^ 2 * (s₄ * s₂ - s₃ ^ 2)) / s₂ ^ 2
theorem finiteQuadricBMatrix_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricBMatrix M Δ_T r₀ = Matrix.of fun i j ↦ finiteQuadricBMatrix M Δ_T r₀ i j := rfl
@[simp] theorem finiteQuadricBMatrix_apply (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 2) : finiteQuadricBMatrix M Δ_T r₀ i j =
      let s₂ := arrayInvDistSum M Δ_T r₀ 2; let s₃ := arrayInvDistSum M Δ_T r₀ 3
      let s₄ := arrayInvDistSum M Δ_T r₀ 4; let sb₂ := arraySignedOffsetSum M Δ_T r₀ 2
      let sb₃ := arraySignedOffsetSum M Δ_T r₀ 3; let z₀ := r₀ 2
      if i = 0 then if j = 0 then (s₂ ^ 2 - z₀ ^ 2 * s₂ * s₄ - sb₂ ^ 2) / s₂ ^ 2
        else ((sb₂ * s₃ - sb₃ * s₂) * z₀) / s₂ ^ 2
      else if j = 0 then ((sb₂ * s₃ - sb₃ * s₂) * z₀) / s₂ ^ 2
        else (z₀ ^ 2 * (s₄ * s₂ - s₃ ^ 2)) / s₂ ^ 2 := rfl
theorem finiteQuadricBMatrix_isSymm (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricBMatrix M Δ_T r₀).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Total $2 \times 2$ curvature matrix
$\mathcal{M}_M^{(2)} = \mathcal{A}_M + (2\pi / \lambda)^2 \mathcal{B}_M$ on the $yz$-plane. -/
def finiteQuadricPlaneMatrix (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin
    2) (Fin 2) ℝ :=
  finiteQuadricAMatrix M Δ_T r₀ + (2 * Real.pi / lam) ^ 2 • finiteQuadricBMatrix M Δ_T r₀
theorem finiteQuadricPlaneMatrix_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricPlaneMatrix M Δ_T lam r₀ = finiteQuadricAMatrix M Δ_T r₀ +
      (2 * Real.pi / lam) ^ 2 • finiteQuadricBMatrix M Δ_T r₀ := rfl
@[simp] theorem finiteQuadricPlaneMatrix_apply (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 2) :
    finiteQuadricPlaneMatrix M Δ_T lam r₀ i j = finiteQuadricAMatrix M Δ_T r₀ i j +
      (2 * Real.pi / lam) ^ 2 * finiteQuadricBMatrix M Δ_T r₀ i j := rfl
theorem finiteQuadricPlaneMatrix_isSymm (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricPlaneMatrix M Δ_T lam r₀).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, finiteQuadricPlaneMatrix_apply]
  rw [(finiteQuadricAMatrix_isSymm M Δ_T r₀).apply j i,
    (finiteQuadricBMatrix_isSymm M Δ_T r₀).apply j i]
theorem finiteQuadricPlaneMatrix_isHermitian (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    : (finiteQuadricPlaneMatrix M Δ_T lam r₀).IsHermitian :=
  finiteQuadricPlaneMatrix_isSymm M Δ_T lam r₀
/-- Full $3 \times 3$ block-diagonal finite-$M$ quadric curvature matrix
$\mathcal{M}_M = \mathrm{diag}(\gamma_M^{(1)}, \mathcal{M}_M^{(2)})$. -/
def finiteQuadricMatrix (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3)
    (Fin 3) ℝ :=
  Matrix.of (Fin.cases (Fin.cases (finiteTransverseCurvature M Δ_T r₀) (fun _ ↦ 0))
    (fun i ↦ Fin.cases 0 (fun j ↦ finiteQuadricPlaneMatrix M Δ_T lam r₀ i j)))
theorem finiteQuadricMatrix_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricMatrix M Δ_T lam r₀ =
      Matrix.of (Fin.cases (Fin.cases (finiteTransverseCurvature M Δ_T r₀) (fun _ ↦ 0))
        (fun i ↦ Fin.cases 0 (fun j ↦ finiteQuadricPlaneMatrix M Δ_T lam r₀ i j))) := rfl
@[simp] theorem finiteQuadricMatrix_apply_zero_zero (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteQuadricMatrix M Δ_T lam r₀ 0 0 = finiteTransverseCurvature M Δ_T r₀ := rfl
@[simp] theorem finiteQuadricMatrix_apply_zero_succ (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) :
    finiteQuadricMatrix M Δ_T lam r₀ 0 j.succ = 0 := rfl
@[simp] theorem finiteQuadricMatrix_apply_succ_zero (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    finiteQuadricMatrix M Δ_T lam r₀ i.succ 0 = 0 := rfl
@[simp] theorem finiteQuadricMatrix_apply_succ_succ (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 2) :
    finiteQuadricMatrix M Δ_T lam r₀ i.succ j.succ =
      finiteQuadricPlaneMatrix M Δ_T lam r₀ i j := rfl
theorem finiteQuadricMatrix_isSymm (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricMatrix M Δ_T lam r₀).IsSymm := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
    [rfl; simp; simp; simpa using (finiteQuadricPlaneMatrix_isSymm M Δ_T lam r₀).apply _ _]
theorem finiteQuadricMatrix_isHermitian (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricMatrix M Δ_T lam r₀).IsHermitian := finiteQuadricMatrix_isSymm M Δ_T lam r₀
theorem finiteQuadricMatrix_det (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (finiteQuadricMatrix M Δ_T lam r₀).det = finiteTransverseCurvature M Δ_T r₀ *
    (finiteQuadricPlaneMatrix M Δ_T lam r₀).det := by
  have hsub : (finiteQuadricMatrix M Δ_T lam r₀).submatrix Fin.succ Fin.succ =
      finiteQuadricPlaneMatrix M Δ_T lam r₀ := by ext i j; rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.succAbove_zero, hsub,
    show finiteQuadricMatrix M Δ_T lam r₀ 0 1 = 0 from rfl,
    show finiteQuadricMatrix M Δ_T lam r₀ 0 2 = 0 from rfl]; simp
/-! ### Cauchy--Schwarz Moment Inequalities and Transverse Curvature Positivity -/
private lemma norm_sub_ulaElementPos_ne_zero {r₀ : EuclideanSpace ℝ (Fin 3)} (hr2 : r₀ 2 ≠ 0)
    (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) : ‖r₀ - ulaElementPos M Δ_T m‖ ≠ 0 := fun h0 ↦ by
  have h2 : (r₀ - ulaElementPos M Δ_T m) 2 = 0 := congrArg (fun v ↦ v 2) (norm_eq_zero.mp h0)
  simp only [PiLp.sub_apply, show ulaElementPos M Δ_T m 2 = 0 by simp [ulaElementPos_apply],
    sub_zero] at h2; exact hr2 h2
private lemma norm_sub_ulaElementPos_sq_of_x_zero {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0)
    (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) : ‖r₀ - ulaElementPos M Δ_T m‖ ^ 2 = (ulaElementPos M
    Δ_T m 1 - r₀ 1) ^ 2 + r₀ 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, hr0, sub_zero, ulaElementPos_apply, Fin.reduceEq, ↓reduceIte,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; ring
private lemma avg_sq_le_mul {M : ℕ} {a b₁ b₂ : ℝ} (h : a ^ 2 ≤ b₁ * b₂) : ((1 / ((2 * M + 1 : ℕ) :
    ℝ)) * a) ^ 2 ≤ ((1 / ((2 * M + 1 : ℕ) : ℝ)) * b₁) * ((1 / ((2 * M + 1 : ℕ) : ℝ)) * b₂) := by
  set c : ℝ := 1 / ((2 * M + 1 : ℕ) : ℝ)
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg c), show (c * a) ^ 2 = c ^ 2 * a ^ 2 by ring,
    show c ^ 2 * (b₁ * b₂) = (c * b₁) * (c * b₂) by ring]
/-- Strict positivity of `arrayInvDistSum` when $z_0 \neq 0$. -/
theorem arrayInvDistSum_pos (M : ℕ) (Δ_T : ℝ) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr2 : r₀ 2 ≠ 0) (k
    : ℕ) : 0 < arrayInvDistSum M Δ_T r₀ k := by
  rw [arrayInvDistSum_def]
  have hsum : 0 < ∑ m : Fin (2 * M + 1), 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k := Finset.sum_pos
    (fun m _ ↦ one_div_pos.mpr (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm
    (norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m))) k)) ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  positivity
/-- Cauchy--Schwarz inequality for inverse-distance array moments:
$(s_M^{(k + l)})^2 \le s_M^{(2k)} s_M^{(2l)}$. -/
theorem arrayInvDistSum_sq_le (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k l : ℕ) :
    (arrayInvDistSum M Δ_T r₀ (k + l)) ^ 2 ≤ arrayInvDistSum M Δ_T r₀ (2 * k) * arrayInvDistSum M
    Δ_T r₀ (2 * l) := by
  rw [arrayInvDistSum_def, arrayInvDistSum_def, arrayInvDistSum_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * M + 1)))
    (fun m ↦ 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k) (fun m ↦ 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ l)
  have h1 : (∑ m, (1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k) * (1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ l))
      = ∑ m, 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (k + l) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [one_div_mul_one_div, pow_add]
  have hsq (n : ℕ) : (∑ m : Fin (2 * M + 1), (1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ n) ^ 2) =
      ∑ m, 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (2 * n) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [div_pow, one_pow, ← pow_mul, mul_comm n 2]
  rw [h1, hsq k, hsq l] at hcs; exact avg_sq_le_mul hcs
/-- Cauchy--Schwarz inequality for signed-offset array moments when $x_0 = 0$ and $1 \le l$:
$(\bar{s}_M^{(k + l - 1)})^2 \le s_M^{(2k)} \left(s_M^{(2(l - 1))} - z_0^2 s_M^{(2l)}\right)$. -/
theorem arraySignedOffsetSum_sq_le (M : ℕ) (Δ_T : ℝ) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 =
    0) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) : (arraySignedOffsetSum M Δ_T r₀ (k + l - 1)) ^ 2 ≤
    arrayInvDistSum M Δ_T r₀ (2 * k) * (arrayInvDistSum M Δ_T r₀ (2 * (l - 1)) - r₀ 2 ^ 2 *
    arrayInvDistSum M Δ_T r₀ (2 * l)) := by
  rw [arraySignedOffsetSum_def, arrayInvDistSum_def, arrayInvDistSum_def, arrayInvDistSum_def]
  let f : Fin (2 * M + 1) → ℝ := fun m ↦ 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k
  let g : Fin (2 * M + 1) → ℝ := fun m ↦
    (ulaElementPos M Δ_T m 1 - r₀ 1) / ‖r₀ - ulaElementPos M Δ_T m‖ ^ l
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * M + 1))) f g
  have hfg : (∑ m, f m * g m) = ∑ m,
      (ulaElementPos M Δ_T m 1 - r₀ 1) / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (k + l - 1 + 1) :=
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp [f, g]; rw [Nat.sub_add_cancel (by omega), pow_add]; ring
  have hf2 : (∑ m, f m ^ 2) = ∑ m, 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (2 * k) :=
    Finset.sum_congr rfl fun m _ ↦ by dsimp [f]; rw [div_pow, one_pow, ← pow_mul, mul_comm k 2]
  have hg2 : (∑ m, g m ^ 2) ≤ (∑ m, 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (2 * (l - 1))) -
      r₀ 2 ^ 2 * ∑ m, 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (2 * l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    dsimp [g]; set d := ‖r₀ - ulaElementPos M Δ_T m‖; set δ := ulaElementPos M Δ_T m 1 - r₀ 1
    have hd2 := norm_sub_ulaElementPos_sq_of_x_zero hr0 M Δ_T m; by_cases hd0 : d = 0
    · have hdsq0 : ‖r₀ - ulaElementPos M Δ_T m‖ ^ 2 = 0 := by change d ^ 2 = 0; rw [hd0]; norm_num
      have hδ0 : δ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg δ, sq_nonneg (r₀ 2)])
      have hz0 : r₀ 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg δ, sq_nonneg (r₀ 2)])
      rw [hδ0, hz0]; norm_num; positivity
    · rw [div_pow, show δ ^ 2 = d ^ 2 - r₀ 2 ^ 2 by linarith, ← pow_mul, mul_comm l 2,
        show 2 * l = 2 * (l - 1) + 2 by omega, pow_add]; field_simp [hd0]; ring_nf; rfl
  rw [hfg, hf2] at hcs
  have havg := avg_sq_le_mul (M := M) (le_trans hcs (mul_le_mul_of_nonneg_left hg2
    (Finset.sum_nonneg fun m _ ↦ by positivity)))
  rwa [mul_sub, mul_left_comm (1 / ((2 * M + 1 : ℕ) : ℝ)) (r₀ 2 ^ 2)] at havg
private lemma finiteTransverseCurvature_num_ge (M : ℕ) (Δ_T : ℝ) {r₀ : EuclideanSpace ℝ (Fin 3)}
    (hr0 : r₀ 0 = 0) : 2 * arrayInvDistSum M Δ_T r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 ≤ 3 *
    arrayInvDistSum M Δ_T r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 - arraySignedOffsetSum M Δ_T r₀ 3 ^ 2
    - r₀ 2 ^ 2 * arrayInvDistSum M Δ_T r₀ 4 ^ 2 := by
  have hcs1 := arrayInvDistSum_sq_le M Δ_T r₀ 1 3
  have hcs2 := arraySignedOffsetSum_sq_le M Δ_T hr0 1 (l := 3) (by omega)
  norm_num at hcs1 hcs2; linarith [mul_le_mul_of_nonneg_left hcs1 (sq_nonneg (r₀ 2))]
/-- Nonnegativity of the transverse curvature $\gamma_M^{(1)}$ when $x_0 = 0$. -/
theorem finiteTransverseCurvature_nonneg (M : ℕ) (Δ_T : ℝ) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 :
    r₀ 0 = 0) : 0 ≤ finiteTransverseCurvature M Δ_T r₀ :=
  div_nonneg ((mul_nonneg (mul_nonneg (by norm_num) (arrayInvDistSum_nonneg M Δ_T r₀ 2))
    (arrayInvDistSum_nonneg M Δ_T r₀ 4)).trans (finiteTransverseCurvature_num_ge M Δ_T hr0))
    (sq_nonneg _)
/-- Strict positivity of the transverse curvature $\gamma_M^{(1)}$ when $x_0 = 0, z_0 \neq 0$. -/
theorem finiteTransverseCurvature_pos (M : ℕ) (Δ_T : ℝ) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀
    0 = 0) (hr2 : r₀ 2 ≠ 0) : 0 < finiteTransverseCurvature M Δ_T r₀ := by
  have hs2 := arrayInvDistSum_pos M Δ_T hr2 2; have hs4 := arrayInvDistSum_pos M Δ_T hr2 4
  exact div_pos ((by positivity : (0 : ℝ) < 2 * _ * _).trans_le
    (finiteTransverseCurvature_num_ge M Δ_T hr0)) (sq_pos_of_pos hs2)
/-! ### Dominant Eigenvector on the $yz$-Plane -/
private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm (star z), Complex.star_def, Complex.mul_conj']; push_cast; rfl
private lemma polSelector_complex_mul_single_zero {tpol : ℕ} (ht1 : 1 ≤ tpol) : ((polSelector
    tpol).map Complex.ofReal) *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) =
    WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, polSelector_apply]; omega
private lemma perpProjector_complex_mulVec_single_zero {p r₀ : EuclideanSpace ℝ (Fin 3)} (hp : p 0
    = 0) (hr : r₀ 0 = 0) : ((perpProjector p r₀).map Complex.ofReal) *ᵥ WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) = WithLp.ofLp (EuclideanSpace.single (0 : Fin 3)
    (1 : ℂ)) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, perpProjector_apply, hp, hr]
private lemma greenScalar_mul_conj_eq (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) (p r₀ : EuclideanSpace ℝ
    (Fin 3)) (hrp : ‖r₀ - p‖ ≠ 0) : greenScalar ξ lam p r₀ * star (greenScalar ξ lam p r₀) = ((‖ξ
    / lam‖ ^ 2 * (1 / ‖r₀ - p‖ ^ 2) : ℝ) : ℂ) := by
  rw [mul_comm, complex_star_mul_self, norm_greenScalar ξ hlam.le p r₀, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hlam.le]; congr 1; field_simp [hlam.ne', hrp]
private lemma perpProjector_polSelector_quad_le (p r₀ : EuclideanSpace ℝ (Fin 3)) {tpol : ℕ} (ht3
    : tpol ≤ 3) (v : EuclideanSpace ℂ (Fin 3)) : (star (WithLp.ofLp v) ⬝ᵥ ((((perpProjector p
    r₀).map Complex.ofReal) * ((polSelector tpol).map Complex.ofReal) * ((perpProjector p r₀).map
    Complex.ofReal)) *ᵥ WithLp.ofLp v)).re ≤ ‖v‖ ^ 2 := by
  set Pperp : Matrix (Fin 3) (Fin 3) ℂ := (perpProjector p r₀).map Complex.ofReal
  set Epol : Matrix (Fin 3) (Fin 3) ℂ := (polSelector tpol).map Complex.ofReal
  let w : Fin 3 → ℂ := WithLp.ofLp v; set y : Fin 3 → ℂ := Pperp *ᵥ w
  have hPperp_herm : Pperpᴴ = Pperp := by
    ext i j; simp only [Pperp, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal]; rw [(perpProjector_isSymm p r₀).apply j i]
  have hPperp_idem : Pperp * Pperp = Pperp := by
    ext i j; simpa [Pperp, Matrix.mul_apply, Fin.sum_univ_three] using congrArg Complex.ofReal
      (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) (perpProjector_mul_self p r₀))
  have hquad1 : star w ⬝ᵥ ((Pperp * Epol * Pperp) *ᵥ w) = star y ⬝ᵥ (Epol *ᵥ y) := by
    dsimp [y]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.star_mulVec, hPperp_herm, Matrix.dotProduct_mulVec]
  have hstep1 : (star y ⬝ᵥ (Epol *ᵥ y)).re ≤ (star y ⬝ᵥ y).re := by
    have hcs (z : ℂ) : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.star_def, complex_star_mul_self]
    rw [show (star y ⬝ᵥ (Epol *ᵥ y)).re = ∑ a : Fin 3, if a.1 < tpol then ‖y a‖ ^ 2 else 0 by
      rw [show star y ⬝ᵥ (Epol *ᵥ y) = ∑ a : Fin 3, if a.1 < tpol then ((‖y a‖ ^ 2 : ℝ) : ℂ)
        else 0 by simp only [dotProduct, Matrix.mulVec, Epol, Matrix.map_apply, polSelector_apply,
          Pi.star_apply, Fin.sum_univ_three]; interval_cases tpol <;> simp [hcs], Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [-Complex.ofReal_pow],
      show (star y ⬝ᵥ y).re = ∑ a : Fin 3, ‖y a‖ ^ 2 by
        rw [show star y ⬝ᵥ y = ∑ a : Fin 3, ((‖y a‖ ^ 2 : ℝ) : ℂ) by
          simp only [dotProduct, Pi.star_apply, complex_star_mul_self], Complex.re_sum]
        simp [-Complex.ofReal_pow]]
    exact Finset.sum_le_sum fun a _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hy_norm : star y ⬝ᵥ y = star w ⬝ᵥ (Pperp *ᵥ w) := by
    dsimp [y]; rw [Matrix.star_mulVec, hPperp_herm, Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hPperp_idem, ← Matrix.dotProduct_mulVec]
  have hstep2 : (star w ⬝ᵥ (Pperp *ᵥ w)).re ≤ ‖v‖ ^ 2 := by
    rw [show Pperp = 1 - (radialProjector p r₀).map Complex.ofReal by
      ext i j; by_cases hij : i = j <;> simp [Pperp, perpProjector_apply, hij],
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have hv_norm : (star w ⬝ᵥ w).re = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, show star w ⬝ᵥ w = ∑ i : Fin 3, ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) by
        simp only [dotProduct, Pi.star_apply, complex_star_mul_self]; rfl, Complex.re_sum]
      simp [-Complex.ofReal_pow]
    have hrad_nonneg : 0 ≤ (star w ⬝ᵥ (((radialProjector p r₀).map Complex.ofReal) *ᵥ w)).re := by
      let d : Fin 3 → ℂ := fun i ↦ ((r₀ - p) i : ℂ)
      rw [show ((radialProjector p r₀).map Complex.ofReal) *ᵥ w =
          ((d ⬝ᵥ w) / ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ)) • d by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, radialProjector_apply,
          Pi.smul_apply, smul_eq_mul, d, Fin.sum_univ_three]; push_cast; ring,
        dotProduct_smul, smul_eq_mul, show star w ⬝ᵥ d = star (d ⬝ᵥ w) by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, d, Complex.star_def,
            Complex.conj_ofReal], div_mul_eq_mul_div, mul_comm (d ⬝ᵥ w),
        complex_star_mul_self, ← Complex.ofReal_div, Complex.ofReal_re]
      positivity
    linarith
  exact (congrArg Complex.re hquad1 ▸ hstep1).trans (congrArg Complex.re hy_norm ▸ hstep2)
/-- Dominant eigenstructure on the $yz$-plane ($x_0 = 0$, $z_0 \neq 0$): $\mathbf{u}_0 =
\mathbf{e}_0$ is an eigenvector of the normalized polarized channel Gram matrix with eigenvalue
$\lambda_{\max} = |\xi / \lambda|^2 s_M^{(2)}$, maximizing the Rayleigh quotient. -/
theorem yzPlane_gram_eigvec (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    (ht1 : 1 ≤ tpol) (ht3 : tpol ≤ 3) (hlam : 0 < lam) :
    let u₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
    let lamMax : ℝ := ‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀ 2
    (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
        (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u₀ = (lamMax : ℂ) • u₀ ∧
    ∀ v : EuclideanSpace ℂ (Fin 3),
      (inner ℂ v ((1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
          (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin v)).re ≤ lamMax * ‖v‖ ^ 2 := by
  intro u₀ lamMax; set H₀ := polChannel M Δ_T lam ξ tpol r₀
  set Epol : Matrix (Fin 3) (Fin 3) ℂ := (polSelector tpol).map Complex.ofReal
  let Qm : Fin (2 * M + 1) → Matrix (Fin 3) (Fin 3) ℂ := fun m ↦
    ((perpProjector (ulaElementPos M Δ_T m) r₀).map Complex.ofReal) * Epol *
      ((perpProjector (ulaElementPos M Δ_T m) r₀).map Complex.ofReal)
  let wm : Fin (2 * M + 1) → ℝ := fun m ↦ ‖ξ / lam‖ ^ 2 * (1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ 2)
  have hgram : H₀ * H₀ᴴ = ∑ m : Fin (2 * M + 1), ((wm m : ℝ) : ℂ) • Qm m := by
    rw [polChannel_mul_conjTranspose M Δ_T lam ξ ht3 r₀]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; set pm := ulaElementPos M Δ_T m
    rw [elementChannel_conjTranspose, elementChannel_def, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, mul_comm (star (greenScalar ξ lam pm r₀)),
      greenScalar_mul_conj_eq ξ hlam pm r₀ (norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m)]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i; rw [PiLp.smul_apply, Matrix.toLpLin_apply, smul_eq_mul, hgram, Matrix.sum_mulVec,
      WithLp.ofLp_toLp, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    have hQm (m : Fin (2 * M + 1)) : Qm m *ᵥ WithLp.ofLp u₀ = WithLp.ofLp u₀ := by
      dsimp [Qm]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        perpProjector_complex_mulVec_single_zero (ulaElementPos_zero M Δ_T m) hr0,
        polSelector_complex_mul_single_zero ht1,
        perpProjector_complex_mulVec_single_zero (ulaElementPos_zero M Δ_T m) hr0]
    simp_rw [Matrix.smul_mulVec, hQm, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]
    have hreal : (∑ m : Fin (2 * M + 1), wm m) = ((2 * M + 1 : ℕ) : ℝ) * lamMax := by
      dsimp [wm, lamMax]; rw [arrayInvDistSum_def, ← Finset.mul_sum]
      field_simp [show ((2 * M + 1 : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]
    rw [show (∑ m : Fin (2 * M + 1), ((wm m : ℝ) : ℂ)) = ((2 * M + 1 : ℕ) : ℂ) * (lamMax : ℂ) by
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using
          congrArg Complex.ofReal hreal,
      mul_assoc ((2 * M + 1 : ℕ) : ℂ), ← mul_assoc (1 / ((2 * M + 1 : ℕ) : ℂ)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), one_mul]
  · let w : Fin 3 → ℂ := WithLp.ofLp v
    rw [show inner ℂ v ((1 / ((2 * M + 1 : ℕ) : ℂ)) • (H₀ * H₀ᴴ).toEuclideanLin v) =
        ((1 / ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (star w ⬝ᵥ ((H₀ * H₀ᴴ) *ᵥ w)) by
          simp only [PiLp.inner_apply, PiLp.smul_apply, Matrix.toLpLin_apply, dotProduct,
            Fin.sum_univ_three, smul_eq_mul, RCLike.inner_apply, ← Complex.star_def,
            Pi.star_apply, w]; push_cast; ring,
      hgram, Matrix.sum_mulVec, dotProduct_sum]; simp_rw [Matrix.smul_mulVec]
    rw [show (((1 / ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ m : Fin (2 * M + 1),
        star w ⬝ᵥ (((wm m : ℝ) : ℂ) • (Qm m *ᵥ w))).re = (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          ∑ m : Fin (2 * M + 1), wm m * (star w ⬝ᵥ (Qm m *ᵥ w)).re by
      simp only [dotProduct_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        (perpProjector_polSelector_quad_le (ulaElementPos M Δ_T m) r₀ ht3 v)
        (by positivity)) (by positivity)).trans_eq (by
      dsimp [wm, lamMax]; rw [arrayInvDistSum_def, ← Finset.sum_mul, ← Finset.mul_sum]; ring)
/-! ### Second-Order $yz$-Plane Quadric Identity -/
private lemma ofReal_avg_eq {M : ℕ} {f : Fin (2 * M + 1) → ℝ} {s : ℝ} (h : (1 / ((2 * M + 1 : ℕ) :
    ℝ)) * ∑ m, f m = s) : (1 / ((2 * M + 1 : ℕ) : ℂ)) * ∑ m, ((f m : ℝ) : ℂ) = (s : ℂ) := by
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast] using congrArg Complex.ofReal h
private lemma blockPol_mul_polChannel_conjTranspose (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ}
    (htpol : tpol ≤ 3) (r₀ : EuclideanSpace ℝ (Fin 3)) (F : Fin (2 * M + 1) → Matrix (Fin 3) (Fin
    3) ℂ) : rowBlockMat M tpol F * (polChannel M Δ_T lam ξ tpol r₀)ᴴ = ∑ m : Fin (2 * M + 1), F m
    * (polSelector tpol).map Complex.ofReal * (elementChannel ξ lam (ulaElementPos M Δ_T m) r₀)ᴴ
    := by
  ext i j; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set Hm := elementChannel ξ lam (ulaElementPos M Δ_T m) r₀
  rw [show (F m * (polSelector tpol).map Complex.ofReal * Hmᴴ) i j =
      ∑ a : Fin 3, if a.1 < tpol then F m i a * star (Hm j a) else 0 by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> simp [Matrix.conjTranspose_apply] <;> split_ifs <;> simp,
    show (∑ k : Fin tpol, rowBlockMat M tpol F i (m, k) * (polChannel M Δ_T lam ξ tpol r₀)ᴴ (m, k)
      j) = ∑ k : Fin tpol, F m i ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩ * star (Hm j ⟨k.1,
      Nat.lt_of_lt_of_le k.2 htpol⟩) from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, polChannel_apply_of_le M Δ_T lam ξ htpol]
        exact congrArg (· * star (Hm j ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩))
          (by dsimp [rowBlockMat]; rw [dite_eq_left])]
  exact sum_fin_tpol_eq_ite htpol (fun a _ ↦ F m i a * star (Hm j a))
private lemma elemRight_mulVec_single_zero (ξ : ℂ) (lam : ℝ) {tpol : ℕ} (ht1 : 1 ≤ tpol) {p r₀ :
    EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 = 0) (hr0 : r₀ 0 = 0) : ((polSelector tpol).map
    Complex.ofReal * (elementChannel ξ lam p r₀)ᴴ) *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin
    3) (1 : ℂ)) = star (greenScalar ξ lam p r₀) • WithLp.ofLp (EuclideanSpace.single (0 : Fin 3)
    (1 : ℂ)) := by
  rw [elementChannel_conjTranspose, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    perpProjector_complex_mulVec_single_zero hp0 hr0, polSelector_complex_mul_single_zero ht1]
private noncomputable def yzPlaneGradVec (M : ℕ) (Δ_T lam : ℝ)
    (r₀ Δr : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ := WithLp.ofLp !₂[
    ((arraySignedOffsetSum M Δ_T r₀ 3 + Complex.I * ((2 * Real.pi / lam * arraySignedOffsetSum M
      Δ_T r₀ 2 : ℝ) : ℂ)) * (Δr 1 : ℂ)) - ((r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 + Complex.I * ((2 *
      Real.pi / lam * (r₀ 2 * arrayInvDistSum M Δ_T r₀ 3) : ℝ) : ℂ)) * (Δr 2 : ℂ)),
    ((arraySignedOffsetSum M Δ_T r₀ 3 * Δr 0 : ℝ) : ℂ),
    -((r₀ 2 * arrayInvDistSum M Δ_T r₀ 4 * Δr 0 : ℝ) : ℂ)]
private lemma channelGradient_mulVec_single_zero (ξ : ℂ) (lam : ℝ) {p r₀ : EuclideanSpace ℝ (Fin
    3)} (hp0 : p 0 = 0) (hp2 : p 2 = 0) (hr0 : r₀ 0 = 0) (hrp : ‖r₀ - p‖ ≠ 0) (Δr : EuclideanSpace
    ℝ (Fin 3)) : channelGradient ξ lam p r₀ Δr *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin 3)
    (1 : ℂ)) = (greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 4 : ℝ) : ℂ)) • WithLp.ofLp !₂[ -(1 +
    Complex.I * ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) * ((Δr 1 * (r₀ 1 - p 1) + Δr 2 * r₀ 2 :
    ℝ) : ℂ) * ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ), -(((Δr 0 * (r₀ 1 - p 1) : ℝ) : ℂ) * ((‖r₀ - p‖ ^ 2 : ℝ) :
    ℂ)), -(((Δr 0 * r₀ 2 : ℝ) : ℂ) * ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ))] := by
  set d := r₀ - p; set u₀ := WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
  have hd0 : d 0 = 0 := by simp [d, hr0, hp0]
  have hd2 : d 2 = r₀ 2 := by simp [d, hp2]
  have hu0_val (k : Fin 3) : u₀ k = if k = 0 then 1 else 0 := by fin_cases k <;> rfl
  have hinner : inner ℝ Δr d = Δr 1 * (r₀ 1 - p 1) + Δr 2 * r₀ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
    rw [hd0, hd2]; change 0 * _ + (r₀ 1 - p 1) * Δr 1 + _ = _; ring
  have hH0u : elementChannel ξ lam p r₀ *ᵥ u₀ = greenScalar ξ lam p r₀ • u₀ := by
    rw [elementChannel_def, Matrix.smul_mulVec, perpProjector_complex_mulVec_single_zero hp0 hr0]
  have hdMatT : ((Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp d)).map Complex.ofReal) *ᵥ u₀ =
      0 := by ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hu0_val, hd0]
  have hdMat : ((Matrix.vecMulVec (WithLp.ofLp d) (WithLp.ofLp Δr)).map Complex.ofReal) *ᵥ
      (elementChannel ξ lam p r₀ *ᵥ u₀) =
      (greenScalar ξ lam p r₀ * (Δr 0 : ℂ)) • fun i ↦ (d i : ℂ) := by
    rw [hH0u, Matrix.mulVec_smul]; ext i; simp only [Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three, hu0_val,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, Complex.ofReal_mul]; ring
  rw [channelGradient_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hdMatT, Matrix.mulVec_zero, smul_zero, sub_zero, hdMat, hH0u, hinner]
  have hn2 : ((‖r₀ - p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hrp
  ext i; fin_cases i <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    hu0_val] <;> dsimp [d]
  · rw [show r₀ 0 - p 0 = 0 by simp [hr0, hp0]]; push_cast; field_simp [hn2]; ring
  · push_cast; field_simp [hn2]; ring
  · rw [show r₀ 2 - p 2 = r₀ 2 by simp [hp2]]; push_cast; field_simp [hn2]; ring
private lemma channelGradient_pol_mulVec (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) {tpol : ℕ} (ht1 : 1 ≤
    tpol) {p r₀ : EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 = 0) (hp2 : p 2 = 0) (hr0 : r₀ 0 = 0) (hrp
    : ‖r₀ - p‖ ≠ 0) (Δr : EuclideanSpace ℝ (Fin 3)) : (channelGradient ξ lam p r₀ Δr *
    (polSelector tpol).map Complex.ofReal * (elementChannel ξ lam p r₀)ᴴ) *ᵥ WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) = ((‖ξ / lam‖ ^ 2 : ℝ) : ℂ) • ![-(1 + Complex.I *
    ((2 * Real.pi / lam * ‖r₀ - p‖ : ℝ) : ℂ)) * (((Δr 1 * (r₀ 1 - p 1) + Δr 2 * r₀ 2) / ‖r₀ - p‖ ^
    4 : ℝ) : ℂ), -(((Δr 0 * (r₀ 1 - p 1)) / ‖r₀ - p‖ ^ 4 : ℝ) : ℂ), -(((Δr 0 * r₀ 2) / ‖r₀ - p‖ ^
    4 : ℝ) : ℂ)] := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, elemRight_mulVec_single_zero ξ lam ht1 hp0 hr0,
    Matrix.mulVec_smul, channelGradient_mulVec_single_zero ξ lam hp0 hp2 hr0 hrp Δr, smul_smul]
  have hsc : star (greenScalar ξ lam p r₀) * (greenScalar ξ lam p r₀ / ((‖r₀ - p‖ ^ 4 : ℝ) : ℂ)) =
      ((‖ξ / lam‖ ^ 2 / ‖r₀ - p‖ ^ 6 : ℝ) : ℂ) := by
    have hmul := greenScalar_mul_conj_eq ξ hlam p r₀ hrp
    rw [mul_comm] at hmul; rw [mul_div_assoc', hmul]; push_cast; field_simp [hrp]
  rw [hsc]; ext i; fin_cases i <;>
    (simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue]; push_cast; field_simp [hrp])
private lemma polGradient_mul_polChannel_conjTranspose_mulVec (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol
    : ℕ} (ht1 : 1 ≤ tpol) (ht3 : tpol ≤ 3) (hlam : 0 < lam) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 :
    r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (Δr : EuclideanSpace ℝ (Fin 3)) : (1 / ((2 * M + 1 : ℕ) : ℂ)) •
    ((polGradient M Δ_T lam ξ tpol r₀ Δr * (polChannel M Δ_T lam ξ tpol r₀)ᴴ) *ᵥ WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) = ((‖ξ / lam‖ ^ 2 : ℝ) : ℂ) • yzPlaneGradVec M
    Δ_T lam r₀ Δr := by
  rw [show polGradient M Δ_T lam ξ tpol r₀ Δr = rowBlockMat M tpol
      (fun m ↦ channelGradient ξ lam (ulaElementPos M Δ_T m) r₀ Δr) from rfl,
    blockPol_mul_polChannel_conjTranspose M Δ_T lam ξ ht3 r₀, Matrix.sum_mulVec]
  let pm := ulaElementPos M Δ_T; let w : ℝ := 2 * Real.pi / lam
  let f0 : Fin (2 * M + 1) → ℂ := fun m ↦ -(1 + Complex.I * ((w * ‖r₀ - pm m‖ : ℝ) : ℂ)) *
      (((Δr 1 * (r₀ 1 - pm m 1) + Δr 2 * r₀ 2) / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ)
  let f1 : Fin (2 * M + 1) → ℂ := fun m ↦ -(((Δr 0 * (r₀ 1 - pm m 1)) / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ)
  let f2 : Fin (2 * M + 1) → ℂ := fun m ↦ -(((Δr 0 * r₀ 2) / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ)
  have hsum_eq : (∑ m : Fin (2 * M + 1), ((channelGradient ξ lam (pm m) r₀ Δr *
      (polSelector tpol).map Complex.ofReal * (elementChannel ξ lam (pm m) r₀)ᴴ) *ᵥ
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)))) =
      ((‖ξ / lam‖ ^ 2 : ℝ) : ℂ) • ∑ m : Fin (2 * M + 1), ![f0 m, f1 m, f2 m] := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦
      channelGradient_pol_mulVec ξ hlam ht1 (ulaElementPos_zero M Δ_T m)
        (by simp [ulaElementPos_apply]) hr0 (norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m) Δr
  rw [hsum_eq, smul_smul, mul_comm (1 / ((2 * M + 1 : ℕ) : ℂ)), mul_smul]; congr 1
  have hs2 := ofReal_avg_eq (show (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m, ‖r₀ - pm m‖ *
      ((r₀ 1 - pm m 1) / ‖r₀ - pm m‖ ^ 4) = -arraySignedOffsetSum M Δ_T r₀ 2 by
    rw [arraySignedOffsetSum_def, ← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [pm]; field_simp [norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m]; ring)
  have hs3 := ofReal_avg_eq (show (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m,
      (r₀ 1 - pm m 1) / ‖r₀ - pm m‖ ^ 4 = -arraySignedOffsetSum M Δ_T r₀ 3 by
    rw [arraySignedOffsetSum_def, ← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring)
  have hi3 := ofReal_avg_eq (show (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m,
      ‖r₀ - pm m‖ / ‖r₀ - pm m‖ ^ 4 = arrayInvDistSum M Δ_T r₀ 3 by
    rw [arrayInvDistSum_def]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [pm]; field_simp [norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m])
  have hi4 := ofReal_avg_eq (arrayInvDistSum_def M Δ_T r₀ 4).symm
  push_cast at hs2 hs3 hi3 hi4; funext i; fin_cases i <;> dsimp [yzPlaneGradVec] <;>
    rw [Finset.sum_apply]
  · have hexp (m : Fin (2 * M + 1)) : f0 m = -(Δr 1 : ℂ) *
        (((r₀ 1 - pm m 1) / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ) - Complex.I * (w : ℂ) * (Δr 1 : ℂ) *
          ((‖r₀ - pm m‖ * ((r₀ 1 - pm m 1) / ‖r₀ - pm m‖ ^ 4) : ℝ) : ℂ) -
        (r₀ 2 : ℂ) * (Δr 2 : ℂ) * ((1 / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ) - Complex.I * (w : ℂ) *
          (r₀ 2 : ℂ) * (Δr 2 : ℂ) * ((‖r₀ - pm m‖ / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ) := by
      dsimp [f0]; push_cast; ring
    change (1 / ((2 * M + 1 : ℕ) : ℂ)) * ∑ m, f0 m = _
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [w] at *; push_cast
    linear_combination -(Δr 1 : ℂ) * hs3 - Complex.I * (2 * Real.pi / lam : ℂ) * (Δr 1 : ℂ) *
      hs2 - (r₀ 2 : ℂ) * (Δr 2 : ℂ) * hi4 -
      Complex.I * (2 * Real.pi / lam : ℂ) * (r₀ 2 : ℂ) * (Δr 2 : ℂ) * hi3
  · change (1 / ((2 * M + 1 : ℕ) : ℂ)) * ∑ m, f1 m = _
    simp_rw [show ∀ m, f1 m = -(Δr 0 : ℂ) * (((r₀ 1 - pm m 1) / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ) from
      fun m ↦ by dsimp [f1]; push_cast; ring, ← Finset.mul_sum]; push_cast
    linear_combination -(Δr 0 : ℂ) * hs3
  · change (1 / ((2 * M + 1 : ℕ) : ℂ)) * ∑ m, f2 m = _
    simp_rw [show ∀ m, f2 m = -((r₀ 2 : ℂ) * (Δr 0 : ℂ)) * ((1 / ‖r₀ - pm m‖ ^ 4 : ℝ) : ℂ) from
      fun m ↦ by dsimp [f2]; push_cast; ring, ← Finset.mul_sum]; push_cast
    linear_combination -((r₀ 2 : ℂ) * (Δr 0 : ℂ)) * hi4
private lemma channelHessian_zero_zero_re (ξ : ℂ) {lam : ℝ} (hlam : 0 < lam) {p r₀ :
    EuclideanSpace ℝ (Fin 3)} (hp0 : p 0 = 0) (hp2 : p 2 = 0) (hr0 : r₀ 0 = 0) (hrp : ‖r₀ - p‖ ≠
    0) (Δr : EuclideanSpace ℝ (Fin 3)) : (star (greenScalar ξ lam p r₀) * (channelHessian ξ lam p
    r₀ Δr *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) 0).re = (‖ξ / lam‖ ^ 2 / 2)
    * (-3 * (1 / ‖r₀ - p‖ ^ 4) * Δr 0 ^ 2 + (2 * (1 / ‖r₀ - p‖ ^ 4) - 3 * r₀ 2 ^ 2 * (1 / ‖r₀ - p‖
    ^ 6) - (2 * Real.pi / lam) ^ 2 * (1 / ‖r₀ - p‖ ^ 2 - r₀ 2 ^ 2 * (1 / ‖r₀ - p‖ ^ 4))) * Δr 1 ^
    2 + (-6 * r₀ 2 * ((p 1 - r₀ 1) / ‖r₀ - p‖ ^ 6) + (2 * Real.pi / lam) ^ 2 * (2 * r₀ 2 * ((p 1 -
    r₀ 1) / ‖r₀ - p‖ ^ 4))) * (Δr 1 * Δr 2) + (-(1 / ‖r₀ - p‖ ^ 4) + 3 * r₀ 2 ^ 2 * (1 / ‖r₀ - p‖
    ^ 6) - (2 * Real.pi / lam) ^ 2 * (r₀ 2 ^ 2 * (1 / ‖r₀ - p‖ ^ 4))) * Δr 2 ^ 2) := by
  set d := r₀ - p; let w : ℝ := 2 * Real.pi / lam
  set qP := dotProduct (WithLp.ofLp Δr) (radialProjector p r₀ *ᵥ WithLp.ofLp Δr)
  set qPerp := dotProduct (WithLp.ofLp Δr) (perpProjector p r₀ *ᵥ WithLp.ofLp Δr)
  have hd0 : (r₀ - p) 0 = 0 := by simp [hr0, hp0]
  have hd2 : (r₀ - p) 2 = r₀ 2 := by simp [hp2]
  have hP0R (v : Fin 3 → ℝ) : (radialProjector p r₀ *ᵥ v) 0 = 0 := by
    simp [Matrix.mulVec, dotProduct, radialProjector_apply, hd0]
  have hPperp0R (v : Fin 3 → ℝ) : (perpProjector p r₀ *ᵥ v) 0 = v 0 := by
    simp [Matrix.mulVec, dotProduct, perpProjector_apply, hd0]
  have hQu0R : (Matrix.vecMulVec (WithLp.ofLp Δr) (WithLp.ofLp Δr) *ᵥ
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 = Δr 0 ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]; ring
  have he0_0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 := rfl
  have hXi1 : hessianXi1 p r₀ Δr 0 0 = -2 * Δr 0 ^ 2 + qP := by
    rw [show hessianXi1 p r₀ Δr 0 0 = (hessianXi1 p r₀ Δr *ᵥ
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 by
        simp [Matrix.mulVec, dotProduct], hessianXi1_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      radialProjector_mulVec_single_zero hp0 hr0, perpProjector_mulVec_single_zero hp0 hr0,
      Matrix.mulVec_zero, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP0R,
      hPperp0R, hQu0R, he0_0, Pi.zero_apply]; change _ + _ + qP * 1 = _; ring
  have hXi2 : hessianXi2 p r₀ Δr 0 0 = -qPerp := by
    rw [show hessianXi2 p r₀ Δr 0 0 = (hessianXi2 p r₀ Δr *ᵥ
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 by
        simp [Matrix.mulVec, dotProduct], hessianXi2_def]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      radialProjector_mulVec_single_zero hp0 hr0, perpProjector_mulVec_single_zero hp0 hr0,
      Matrix.mulVec_zero, smul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hP0R,
      he0_0]; change 2 * 0 - qPerp * 1 = _; ring
  have hXi3 : hessianXi3 p r₀ Δr 0 0 = qP := by rw [hessianXi3_apply, perpProjector_apply]; simp
    [hd0, qP]
  have hterm0 : (channelHessian ξ lam p r₀ Δr *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1
    : ℂ))) 0 = (greenScalar ξ lam p r₀ / ((2 : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ))) * ((-2 : ℂ) * ((Δr 0 ^ 2
    : ℝ) : ℂ) + (1 + (1 + Complex.I * ((w * ‖d‖ : ℝ) : ℂ)) ^ 2) *
          (qP : ℂ) - (1 + Complex.I * ((w * ‖d‖ : ℝ) : ℂ)) * (qPerp : ℂ)) := by
    have h00 : (channelHessian ξ lam p r₀ Δr *ᵥ WithLp.ofLp (EuclideanSpace.single (0 : Fin 3)
        (1 : ℂ))) 0 = channelHessian ξ lam p r₀ Δr 0 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; change _ * 1 + _ * 0 + _ * 0 = _; ring
    rw [h00, channelHessian_apply, hXi1, hXi2, hXi3]; dsimp [d, w]; push_cast; ring
  rw [hterm0, ← mul_assoc, mul_div_assoc', mul_comm (star (greenScalar ξ lam p r₀)),
    greenScalar_mul_conj_eq ξ hlam p r₀ hrp, show ((‖ξ / lam‖ ^ 2 * (1 / ‖d‖ ^ 2) : ℝ) : ℂ) /
      ((2 : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ)) = ((‖ξ / lam‖ ^ 2 / (2 * ‖d‖ ^ 4) : ℝ) : ℂ) by
        push_cast; field_simp [hrp],
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly : ((-2 : ℂ) * ((Δr 0 ^ 2 : ℝ) : ℂ) + (1 + (1 + Complex.I * ((w * ‖d‖ : ℝ) : ℂ)) ^ 2)
    * (qP : ℂ) - (1 + Complex.I * ((w * ‖d‖ : ℝ) : ℂ)) * (qPerp : ℂ)).re =
      -2 * Δr 0 ^ 2 + (2 - w ^ 2 * ‖d‖ ^ 2) * qP - qPerp := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, sq]
    ring
  have hqPerp : qPerp = Δr 0 ^ 2 + Δr 1 ^ 2 + Δr 2 ^ 2 - qP := by
    have hsum : qP + qPerp = Δr 0 ^ 2 + Δr 1 ^ 2 + Δr 2 ^ 2 := by
      dsimp [qP, qPerp]; rw [← dotProduct_add, ← Matrix.add_mulVec, perpProjector_def,
        add_sub_cancel, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]; ring
    linarith
  have hqP : qP = ((r₀ 1 - p 1) * Δr 1 + r₀ 2 * Δr 2) ^ 2 / ‖d‖ ^ 2 := by
    dsimp [qP]; simp only [dotProduct, Matrix.mulVec, radialProjector_apply, Fin.sum_univ_three,
      PiLp.sub_apply, hr0, hp0, hp2]
    change _ = ((r₀ 1 - p 1) * Δr 1 + r₀ 2 * Δr 2) ^ 2 / ‖r₀ - p‖ ^ 2; ring
  have hd2_eq : (r₀ 1 - p 1) ^ 2 = ‖d‖ ^ 2 - r₀ 2 ^ 2 := by
    have hd_sq : ‖d‖ ^ 2 = (r₀ 1 - p 1) ^ 2 + r₀ 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      change (r₀ - p) 0 ^ 2 + (r₀ - p) 1 ^ 2 + (r₀ - p) 2 ^ 2 = _
      rw [hd0, hd2, PiLp.sub_apply]; ring
    linarith
  rw [hpoly, hqPerp, hqP, show (‖ξ / lam‖ ^ 2 / (2 * ‖d‖ ^ 4)) * (-2 * Δr 0 ^ 2 + (2 - w ^ 2 * ‖d‖
    ^ 2) * (((r₀ 1 - p 1) * Δr 1 + r₀ 2 * Δr 2) ^ 2 / ‖d‖ ^ 2) - (Δr 0 ^ 2 + Δr 1 ^ 2 + Δr 2 ^ 2 -
    ((r₀ 1 - p 1) * Δr 1 + r₀ 2 * Δr 2) ^ 2 / ‖d‖ ^ 2)) = (‖ξ / lam‖ ^ 2 / 2) * (-3 * (1 / ‖d‖ ^
    4) * Δr 0 ^ 2 + ((3 - w ^ 2 * ‖d‖ ^ 2) * (r₀ 1 - p 1) ^ 2 - ‖d‖ ^ 2) / ‖d‖ ^ 6 * Δr 1 ^ 2 + (3
    - w ^ 2 * ‖d‖ ^ 2) * (-2 * r₀ 2 * (p 1 - r₀ 1)) / ‖d‖ ^ 6 * (Δr 1 * Δr 2) +
        ((3 - w ^ 2 * ‖d‖ ^ 2) * r₀ 2 ^ 2 - ‖d‖ ^ 2) / ‖d‖ ^ 6 * Δr 2 ^ 2) by
      rw [show r₀ 1 - p 1 = -(p 1 - r₀ 1) by ring]; field_simp [hrp]; ring, hd2_eq]
  dsimp [w]; field_simp [hrp]; ring
private lemma polHessian_mul_polChannel_conjTranspose_quad_re (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol
    : ℕ} (ht1 : 1 ≤ tpol) (ht3 : tpol ≤ 3) (hlam : 0 < lam) {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 :
    r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (Δr : EuclideanSpace ℝ (Fin 3)) : (star (WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) ⬝ᵥ (((1 / ((2 * M + 1 : ℕ) : ℂ)) • (polHessian M
    Δ_T lam ξ tpol r₀ Δr * (polChannel M Δ_T lam ξ tpol r₀)ᴴ)) *ᵥ WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)))).re = (‖ξ / lam‖ ^ 2 / 2) * (-3 * arrayInvDistSum
    M Δ_T r₀ 4 * Δr 0 ^ 2 + (2 * arrayInvDistSum M Δ_T r₀ 4 - 3 * r₀ 2 ^ 2 * arrayInvDistSum M Δ_T
    r₀ 6 - (2 * Real.pi / lam) ^ 2 * (arrayInvDistSum M Δ_T r₀ 2 - r₀ 2 ^ 2 * arrayInvDistSum M
    Δ_T r₀ 4)) * Δr 1 ^ 2 + (-6 * r₀ 2 * arraySignedOffsetSum M Δ_T r₀ 5 + (2 * Real.pi / lam) ^ 2
    * (2 * r₀ 2 * arraySignedOffsetSum M Δ_T r₀ 3)) * (Δr 1 * Δr 2) + (-arrayInvDistSum M Δ_T r₀ 4
    + 3 * r₀ 2 ^ 2 * arrayInvDistSum M Δ_T r₀ 6 - (2 * Real.pi / lam) ^ 2 * (r₀ 2 ^ 2 *
    arrayInvDistSum M Δ_T r₀ 4)) * Δr 2 ^ 2) := by
  set u₀ := WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)); let pm := ulaElementPos M Δ_T
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show (1 / ((2 * M + 1 : ℕ) : ℂ)) = ((1 / ((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show polHessian M Δ_T lam ξ tpol r₀ Δr = rowBlockMat M tpol
      (fun m ↦ channelHessian ξ lam (ulaElementPos M Δ_T m) r₀ Δr) from rfl,
    blockPol_mul_polChannel_conjTranspose M Δ_T lam ξ ht3 r₀, Matrix.sum_mulVec, dotProduct_sum,
    Complex.re_sum]
  have hsum_eq : (∑ m : Fin (2 * M + 1), (star u₀ ⬝ᵥ ((channelHessian ξ lam (pm m) r₀ Δr *
    (polSelector tpol).map Complex.ofReal * (elementChannel ξ lam (pm m) r₀)ᴴ) *ᵥ u₀)).re) = (‖ξ /
    lam‖ ^ 2 / 2) * ∑ m : Fin (2 * M + 1), (-3 * (1 / ‖r₀ - pm m‖ ^ 4) * Δr 0 ^ 2 + (2 * (1 / ‖r₀
    - pm m‖ ^ 4) - 3 * r₀ 2 ^ 2 * (1 / ‖r₀ - pm m‖ ^ 6) - (2 * Real.pi / lam) ^ 2 * (1 / ‖r₀ - pm
    m‖ ^ 2 - r₀ 2 ^ 2 * (1 / ‖r₀ - pm m‖ ^ 4))) * Δr 1 ^ 2 + (-6 * r₀ 2 * ((pm m 1 - r₀ 1) / ‖r₀ -
    pm m‖ ^ 6) + (2 * Real.pi / lam) ^ 2 * (2 * r₀ 2 * ((pm m 1 - r₀ 1) / ‖r₀ - pm m‖ ^ 4))) * (Δr
    1 * Δr 2) + (-(1 / ‖r₀ - pm m‖ ^ 4) + 3 * r₀ 2 ^ 2 * (1 / ‖r₀ - pm m‖ ^ 6) -
          (2 * Real.pi / lam) ^ 2 * (r₀ 2 ^ 2 * (1 / ‖r₀ - pm m‖ ^ 4))) * Δr 2 ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, elemRight_mulVec_single_zero ξ lam ht1
      (ulaElementPos_zero M Δ_T m) hr0, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, show
      star u₀ ⬝ᵥ (channelHessian ξ lam (pm m) r₀ Δr *ᵥ u₀) =
        (channelHessian ξ lam (pm m) r₀ Δr *ᵥ u₀) 0 by simp [dotProduct, Fin.sum_univ_three, u₀]]
    exact channelHessian_zero_zero_re ξ hlam (ulaElementPos_zero M Δ_T m)
      (by simp [ulaElementPos_apply]) hr0 (norm_sub_ulaElementPos_ne_zero hr2 M Δ_T m) Δr
  rw [hsum_eq, ← mul_assoc, mul_comm (1 / ((2 * M + 1 : ℕ) : ℝ)),
    mul_assoc (‖ξ / lam‖ ^ 2 / 2)]; congr 1
  rw [arrayInvDistSum_def, arrayInvDistSum_def, arrayInvDistSum_def, arraySignedOffsetSum_def,
    arraySignedOffsetSum_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]; ring
private lemma yzPlane_lamMax_pos (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {r₀ : EuclideanSpace ℝ (Fin 3)}
    (hr2 : r₀ 2 ≠ 0) (hlam : 0 < lam) (hξ : ξ ≠ 0) : 0 < ‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀
    2 := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hξ
      (Complex.ofReal_ne_zero.mpr hlam.ne')))) (arrayInvDistSum_pos M Δ_T hr2 2)
private lemma yzPlane_quadric_lhs_split {ι : Type*} [Fintype ι] (H₀ G K : Matrix (Fin 3) ι ℂ)
    (u₀ : Fin 3 → ℂ) (n : ℕ) (lamMax : ℝ) :
    let z₁ : Fin 3 → ℂ := ((1 / (n : ℂ)) • (G * H₀ᴴ)) *ᵥ u₀
    let z₂ : Fin 3 → ℂ := ((1 / (n : ℂ)) • (K * H₀ᴴ)) *ᵥ u₀
    (star u₀ ⬝ᵥ (((1 / (n : ℂ)) • (H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ) +
      (1 / ((n : ℂ) ^ 2 * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)) *ᵥ u₀)).re =
      2 * (star u₀ ⬝ᵥ z₁).re + 2 * (star u₀ ⬝ᵥ z₂).re + (star z₁ ⬝ᵥ z₁).re / lamMax := by
  have := Classical.decEq ι; intro z₁ z₂; have h1n : star (1 / (n : ℂ)) = 1 / (n : ℂ) := by simp
  have hsymm (A : Matrix (Fin 3) ι ℂ) : star u₀ ⬝ᵥ (((1 / (n : ℂ)) • (H₀ * Aᴴ)) *ᵥ u₀) =
      star (star u₀ ⬝ᵥ (((1 / (n : ℂ)) • (A * H₀ᴴ)) *ᵥ u₀)) := by
    rw [← show ((1 / (n : ℂ)) • (A * H₀ᴴ))ᴴ = (1 / (n : ℂ)) • (H₀ * Aᴴ) by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        h1n], star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec]
  have hquad_G : star u₀ ⬝ᵥ (((1 / ((n : ℂ) ^ 2 * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)) *ᵥ u₀) =
      (1 / (lamMax : ℂ)) * (star z₁ ⬝ᵥ z₁) := by
    dsimp [z₁]; rw [Matrix.smul_mulVec, Matrix.smul_mulVec, star_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, h1n,
      show star u₀ ⬝ᵥ ((H₀ * Gᴴ * G * H₀ᴴ) *ᵥ u₀) = star ((G * H₀ᴴ) *ᵥ u₀) ⬝ᵥ ((G * H₀ᴴ) *ᵥ u₀) by
        simp only [Matrix.star_mulVec, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.mul_assoc]]; ring
  have h2re (z w : Fin 3 → ℂ) (hw : star u₀ ⬝ᵥ w = star (star u₀ ⬝ᵥ z)) :
      (star u₀ ⬝ᵥ (w + z)).re = 2 * (star u₀ ⬝ᵥ z).re := by
    rw [dotProduct_add, Complex.add_re, hw, Complex.star_def, Complex.conj_re]; ring
  rw [add_assoc (H₀ * Gᴴ + G * H₀ᴴ), smul_add, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re, smul_add, Matrix.add_mulVec,
    h2re z₁ _ (hsymm G), smul_add, Matrix.add_mulVec, h2re z₂ _ (hsymm K), hquad_G,
    show (1 / (lamMax : ℂ)) = ((1 / lamMax : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div_mul_eq_div]
/-- Matrix form of the finite-$M$ second-order SNR quadric identity on the $yz$-plane: the
normalized quadratic form of `snrStarMatrix` at $\mathbf{u}_0 = \mathbf{e}_0$ equals
$-\left(2\mathbf{\Delta}_r^T \mathfrak{m}_M +
\mathbf{\Delta}_r^T \mathcal{M}_M \mathbf{\Delta}_r\right)$. -/
theorem yzPlane_quadric_matrix_identity (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (ht1 : 1 ≤ tpol)
    (ht3 : tpol ≤ 3) (hlam : 0 < lam) (hξ : ξ ≠ 0) (Δr : EuclideanSpace ℝ (Fin 3)) :
    let u₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
    let lamMax : ℝ := ‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀ 2
    (star (WithLp.ofLp u₀) ⬝ᵥ (snrStarMatrix M Δ_T lam lamMax ξ tpol r₀ Δr *ᵥ WithLp.ofLp u₀)).re
      / lamMax = -(2 * inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) +
        inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr)) := by
  intro u₀ lamMax; set H₀ := polChannel M Δ_T lam ξ tpol r₀
  set G := polGradient M Δ_T lam ξ tpol r₀ Δr; set K := polHessian M Δ_T lam ξ tpol r₀ Δr
  rw [snrStarMatrix_def]
  have hsplit_lhs := yzPlane_quadric_lhs_split H₀ G K (WithLp.ofLp u₀) (2 * M + 1) lamMax
  dsimp only at hsplit_lhs; set s₂ := arrayInvDistSum M Δ_T r₀ 2
  set s₃ := arrayInvDistSum M Δ_T r₀ 3; set s₄ := arrayInvDistSum M Δ_T r₀ 4
  set s₆ := arrayInvDistSum M Δ_T r₀ 6; set sb₂ := arraySignedOffsetSum M Δ_T r₀ 2
  set sb₃ := arraySignedOffsetSum M Δ_T r₀ 3; set sb₅ := arraySignedOffsetSum M Δ_T r₀ 5
  let w : ℝ := 2 * Real.pi / lam; let v₀ : Fin 3 → ℂ := WithLp.ofLp u₀
  have hz₁_val :=
    polGradient_mul_polChannel_conjTranspose_mulVec M Δ_T lam ξ ht1 ht3 hlam hr0 hr2 Δr
  have hz₁_0 : (star v₀ ⬝ᵥ (((1 / ((2 * M + 1 : ℕ) : ℂ)) • (G * H₀ᴴ)) *ᵥ v₀)).re =
      ‖ξ / lam‖ ^ 2 * (sb₃ * Δr 1 - r₀ 2 * s₄ * Δr 2) := by
    rw [Matrix.smul_mulVec]; dsimp only [G, H₀]; rw [hz₁_val, dotProduct_smul, smul_eq_mul,
      show star v₀ ⬝ᵥ yzPlaneGradVec M Δ_T lam r₀ Δr = yzPlaneGradVec M Δ_T lam r₀ Δr 0 by
        simp [dotProduct, Fin.sum_univ_three, v₀, u₀],
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [yzPlaneGradVec, Matrix.cons_val_zero, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [sb₃, s₄]; ring
  have hz₁_sq : (star (((1 / ((2 * M + 1 : ℕ) : ℂ)) • (G * H₀ᴴ)) *ᵥ v₀) ⬝ᵥ (((1 / ((2 * M + 1 : ℕ)
    : ℂ)) • (G * H₀ᴴ)) *ᵥ v₀)).re = (‖ξ / lam‖ ^ 2) ^ 2 * ((sb₃ ^ 2 + w ^ 2 * sb₂ ^ 2) * Δr 1 ^ 2
    - 2 * r₀ 2 * (sb₃ * s₄ + w ^ 2 * (sb₂ * s₃)) * (Δr 1 * Δr 2) + (r₀ 2 ^ 2 * s₄ ^ 2 + w ^ 2 *
    (r₀ 2 ^ 2 * s₃ ^ 2)) * Δr 2 ^ 2 + (sb₃ ^ 2 + r₀ 2 ^ 2 * s₄ ^ 2) * Δr 0 ^ 2) := by
    rw [Matrix.smul_mulVec]; dsimp only [G, H₀, v₀, u₀]
    rw [hz₁_val, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; congr 1
    have hv0 : yzPlaneGradVec M Δ_T lam r₀ Δr 0 = ((sb₃ + Complex.I * ((w * sb₂ : ℝ) : ℂ)) *
        (Δr 1 : ℂ)) - ((r₀ 2 * s₄ + Complex.I * ((w * (r₀ 2 * s₃) : ℝ) : ℂ)) * (Δr 2 : ℂ)) := rfl
    have hv1 : yzPlaneGradVec M Δ_T lam r₀ Δr 1 = ((sb₃ * Δr 0 : ℝ) : ℂ) := rfl
    have hv2 : yzPlaneGradVec M Δ_T lam r₀ Δr 2 = -((r₀ 2 * s₄ * Δr 0 : ℝ) : ℂ) := rfl
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, Fin.isValue, hv0, hv1, hv2, Complex.star_def, Complex.add_re,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im]; ring
  have h1 : inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) =
      Δr 1 * (-sb₃ / s₂) + Δr 2 * (r₀ 2 * s₄ / s₂) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
    rw [show finiteQuadricDrift M Δ_T r₀ 0 = 0 from rfl,
      show finiteQuadricDrift M Δ_T r₀ 1 = -sb₃ / s₂ by
        simpa [sb₃, s₂] using finiteQuadricDrift_apply_succ M Δ_T r₀ 0,
      show finiteQuadricDrift M Δ_T r₀ 2 = r₀ 2 * s₄ / s₂ by
        simpa [s₄, s₂] using finiteQuadricDrift_apply_succ M Δ_T r₀ 1]; ring
  have h2 : inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr) =
    finiteTransverseCurvature M Δ_T r₀ * Δr 0 ^ 2 + (finiteQuadricAMatrix M Δ_T r₀ 0 0 + w ^ 2 *
    finiteQuadricBMatrix M Δ_T r₀ 0 0) * Δr 1 ^ 2 + 2 * (finiteQuadricAMatrix M Δ_T r₀ 0 1 + w ^ 2
    * finiteQuadricBMatrix M Δ_T r₀ 0 1) * (Δr 1 * Δr 2) + (finiteQuadricAMatrix M Δ_T r₀ 1 1 + w
    ^ 2 * finiteQuadricBMatrix M Δ_T r₀ 1 1) * Δr 2 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, show (1 : Fin 3) = Fin.succ 0 from rfl,
      show (2 : Fin 3) = Fin.succ 1 from rfl, finiteQuadricMatrix_apply_zero_zero,
      finiteQuadricMatrix_apply_zero_succ, finiteQuadricMatrix_apply_succ_zero,
      finiteQuadricMatrix_apply_succ_succ]
    rw [(finiteQuadricPlaneMatrix_isSymm M Δ_T lam r₀).apply 0 1]
    simp only [finiteQuadricPlaneMatrix_apply, w]; ring
  change (star v₀ ⬝ᵥ (((1 / ((2 * M + 1 : ℕ) : ℂ)) • (H₀ * Gᴴ + G * H₀ᴴ + H₀ * Kᴴ + K * H₀ᴴ) + (1
    / (((2 * M + 1 : ℕ) : ℂ) ^ 2 * (lamMax : ℂ))) • (H₀ * Gᴴ * G * H₀ᴴ)) *ᵥ v₀)).re / lamMax = _
  rw [hsplit_lhs, hz₁_0, hz₁_sq,
    polHessian_mul_polChannel_conjTranspose_quad_re M Δ_T lam ξ ht1 ht3 hlam hr0 hr2 Δr, h1, h2]
  have hs2 : arrayInvDistSum M Δ_T r₀ 2 ≠ 0 := (arrayInvDistSum_pos M Δ_T hr2 2).ne'
  have hξlam : ‖ξ / lam‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (div_ne_zero hξ (Complex.ofReal_ne_zero.mpr hlam.ne'))
  rw [finiteTransverseCurvature_def]; simp only [finiteQuadricAMatrix_apply,
    finiteQuadricBMatrix_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  dsimp [lamMax, w, s₂, s₃, s₄, s₆, sb₂, sb₃, sb₅]; field_simp [hs2, hξlam]; ring
/-- Transmit-filter quadratic form on the $yz$-plane for the optimal matched spatial filter. -/
theorem yzPlane_quadric_filter_identity (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (ht1 : 1 ≤ tpol)
    (ht3 : tpol ≤ 3) (hlam : 0 < lam) (hξ : ξ ≠ 0) (w : EuclideanSpace ℂ (Fin (2 * M + 1) ×
      Fin tpol)) (hw : w = (1 / ((Real.sqrt (2 * M + 1) * Real.sqrt (‖ξ / lam‖ ^ 2 *
      arrayInvDistSum M Δ_T r₀ 2) : ℝ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin
      (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (Δr : EuclideanSpace ℝ (Fin 3)) :
    let lamMax : ℝ := ‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀ 2
    (star (WithLp.ofLp w) ⬝ᵥ (snrPerturbMatrix M Δ_T lam ξ tpol r₀ Δr *ᵥ WithLp.ofLp w)).re /
      (((2 * M + 1 : ℕ) : ℝ) * lamMax) = -(2 * inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) +
        inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr)) := by
  intro lamMax; set u₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  have h1 := receivedSNR_eq_taylor_add_error M Δ_T lam 1 1 ξ tpol w r₀ (r₀ + Δr)
  have h2 := receivedSNR_eq_star_add_error M Δ_T lam 1 1 lamMax ξ tpol r₀ (r₀ + Δr) u₀ w
    (yzPlane_lamMax_pos M Δ_T lam ξ hr2 hlam hξ)
    (yzPlane_gram_eigvec M Δ_T lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam).1 hw
  simp only [add_sub_cancel_left, div_one, one_mul] at h1 h2
  have hmat := yzPlane_quadric_matrix_identity M Δ_T lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam hξ Δr
  dsimp only at hmat; rw [← div_div, show (star (WithLp.ofLp w) ⬝ᵥ (snrPerturbMatrix M Δ_T lam ξ
    tpol r₀ Δr *ᵥ WithLp.ofLp w)).re / ((2 * M + 1 : ℕ) : ℝ) = (star (WithLp.ofLp u₀) ⬝ᵥ
        (snrStarMatrix M Δ_T lam lamMax ξ tpol r₀ Δr *ᵥ WithLp.ofLp u₀)).re by linarith, hmat]
/-- Exact finite-$M$ second-order SNR quadric expansion around $\mathbf{r}_0 = [0, y_0, z_0]^T$
in the $yz$-plane when transmitting with the optimal matched spatial filter $\mathbf{w}$. -/
theorem yzPlane_quadric_identity (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ) (r₀ r :
    EuclideanSpace ℝ (Fin 3)) (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (ht1 : 1 ≤ tpol) (ht3 : tpol ≤ 3)
    (hlam : 0 < lam) (hξ : ξ ≠ 0) (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (hw : w = (1
    / ((Real.sqrt (2 * M + 1) * Real.sqrt (‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀ 2) : ℝ) : ℂ))
    • (polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin (EuclideanSpace.single (0 : Fin 3) (1 :
    ℂ))) : receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r = receivedSNR M Δ_T lam Pbar sigmaSq ξ
    tpol w r₀ * (1 - (2 * inner ℝ (r - r₀) (finiteQuadricDrift M Δ_T r₀) + inner ℝ (r - r₀)
    ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin (r - r₀)))) + snrTaylorError M Δ_T lam Pbar
    sigmaSq ξ tpol w r₀ r := by
  set u₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  set lamMax : ℝ := ‖ξ / lam‖ ^ 2 * arrayInvDistSum M Δ_T r₀ 2
  have hlamMax := yzPlane_lamMax_pos M Δ_T lam ξ hr2 hlam hξ
  have heig := (yzPlane_gram_eigvec M Δ_T lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam).1
  have hsnr0 := receivedSNR_at_target M Δ_T lam Pbar sigmaSq lamMax ξ tpol r₀ u₀ w
    (by simp [u₀, PiLp.norm_single]) hlamMax heig hw
  have hstar := receivedSNR_eq_star_add_error M Δ_T lam Pbar sigmaSq lamMax ξ tpol r₀ r u₀ w
    hlamMax heig hw
  have hmat :=
    yzPlane_quadric_matrix_identity M Δ_T lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam hξ (r - r₀)
  dsimp only at hmat; rw [hstar, show (star (WithLp.ofLp u₀) ⬝ᵥ
      (snrStarMatrix M Δ_T lam lamMax ξ tpol r₀ (r - r₀) *ᵥ WithLp.ofLp u₀)).re =
      lamMax * -(2 * inner ℝ (r - r₀) (finiteQuadricDrift M Δ_T r₀) +
        inner ℝ (r - r₀) ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin (r - r₀))) by
      rw [← hmat, mul_div_cancel₀ _ hlamMax.ne'], hsnr0]; ring
/-- Erratum counterexample demonstrating that $|\epsilon_M| / \|\mathbf{r} - \mathbf{r}_0\|^3$ is
not bounded by any constant $K$ independent of $\mathbf{r}_0, \mathbf{r}$ over $z_0 > 0, z > 0$:
for a single $x$-polarized dipole ($M = 0$) at $\mathbf{r}_0 = (0, 0, z_0)$ and
$\mathbf{r} = (z_0, 0, z_0)$, $|\epsilon_0| = \frac{5}{4 z_0^2}$ while
$\|\mathbf{r} - \mathbf{r}_0\|^3 = z_0^3$. -/
theorem exists_snrTaylorError_not_uniform_in_z0 : ∀ K : ℝ, ∃ (r₀ r : EuclideanSpace ℝ (Fin 3)) (w
    : EuclideanSpace ℂ (Fin (2 * 0 + 1) × Fin 1)), 0 < r₀ 2 ∧ 0 < r 2 ∧ ‖w‖ = 1 ∧ w = (1 /
    ((Real.sqrt (2 * (0 : ℕ) + 1) * Real.sqrt (‖(1 : ℂ) / (1 : ℝ)‖ ^ 2 * arrayInvDistSum 0 1 r₀ 2)
    : ℝ) : ℂ)) • (polChannel 0 1 1 1 1 r₀)ᴴ.toEuclideanLin (EuclideanSpace.single (0 : Fin 3) (1 :
    ℂ)) ∧ K * ‖r - r₀‖ ^ 3 < |snrTaylorError 0 1 1 1 1 1 1 w r₀ r| := by
  intro K; set z₀ : ℝ := min (1 / 2 : ℝ) (1 / (max K 0 + 1))
  have hz₀ : 0 < z₀ := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  let r₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, z₀]; let r : EuclideanSpace ℝ (Fin 3) :=
    !₂[z₀, 0, z₀]; let lamMax : ℝ := ‖(1 : ℂ) / (1 : ℝ)‖ ^ 2 * arrayInvDistSum 0 1 r₀ 2
  let w : EuclideanSpace ℂ (Fin (2 * 0 + 1) × Fin 1) := (1 / ((Real.sqrt (2 * (0 : ℕ) + 1) *
    Real.sqrt lamMax : ℝ) : ℂ)) • (polChannel 0 1 1 1 1 r₀)ᴴ.toEuclideanLin
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
  have hlamMax_pos : 0 < lamMax := yzPlane_lamMax_pos 0 1 1 1 hz₀.ne' zero_lt_one one_ne_zero
  have heig := (yzPlane_gram_eigvec 0 1 1 1 1 r₀ rfl hz₀.ne' le_rfl (by decide) zero_lt_one).1
  have hu0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℂ)‖ = 1 := by simp [PiLp.norm_single]
  have hw_norm : ‖w‖ = 1 := norm_eq_one_of_eigvec 0 1 1 lamMax 1 1 r₀ _ w hu0 hlamMax_pos heig rfl
  have hsnr0 := receivedSNR_at_target 0 1 1 1 1 lamMax 1 1 r₀ _ w hu0 hlamMax_pos heig rfl
  have hquad := yzPlane_quadric_identity 0 1 1 1 1 1 1 r₀ r rfl hz₀.ne' le_rfl (by decide)
    zero_lt_one one_ne_zero w rfl
  have hp0 : ulaElementPos 0 1 0 = 0 := by ext i; fin_cases i <;> simp [ulaElementPos_apply]
  have hr₀_norm : ‖r₀ - ulaElementPos 0 1 0‖ = z₀ := by
    rw [hp0, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [r₀, Real.sqrt_sq hz₀.le]
  have hnr : ‖r‖ = Real.sqrt 2 * z₀ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp only [r, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, show z₀ ^ 2 + 0 ^ 2 +
        z₀ ^ 2 = 2 * z₀ ^ 2 by ring]; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hz₀.le]
  have hs_val (k : ℕ) : arrayInvDistSum 0 1 r₀ k = 1 / z₀ ^ k := by
    rw [arrayInvDistSum_def, Fin.sum_univ_one, hr₀_norm]; norm_num
  have hsb_val (k : ℕ) : arraySignedOffsetSum 0 1 r₀ k = 0 := by
    rw [arraySignedOffsetSum_def, Fin.sum_univ_one]; simp [hp0, r₀]
  have hlamMax_eq : lamMax = 1 / z₀ ^ 2 := by dsimp [lamMax]; rw [hs_val 2]; norm_num
  have hγ1 : finiteTransverseCurvature 0 1 r₀ = 2 / z₀ ^ 2 := by
    rw [finiteTransverseCurvature_def, hs_val 2, hs_val 4, hsb_val 3]
    change (3 * (1 / z₀ ^ 2) * (1 / z₀ ^ 4) - 0 ^ 2 - z₀ ^ 2 * (1 / z₀ ^ 4) ^ 2) /
      (1 / z₀ ^ 2) ^ 2 = _; field_simp [hz₀.ne']; ring
  have hdiff : r - r₀ = !₂[z₀, 0, 0] := by ext i; fin_cases i <;> simp [r, r₀]
  have hdrift_inner : inner ℝ (r - r₀) (finiteQuadricDrift 0 1 r₀) = 0 := by
    rw [hdiff, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, finiteQuadricDrift_apply_zero]
  have hmat_inner :
      inner ℝ (r - r₀) ((finiteQuadricMatrix 0 1 1 r₀).toEuclideanLin (r - r₀)) = 2 := by
    rw [hdiff, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, show (1 : Fin 3) = Fin.succ 0 from rfl,
      show (2 : Fin 3) = Fin.succ 1 from rfl, finiteQuadricMatrix_apply_zero_zero,
      finiteQuadricMatrix_apply_zero_succ, finiteQuadricMatrix_apply_succ_zero,
      finiteQuadricMatrix_apply_succ_succ, hγ1]
    change (2 / z₀ ^ 2 * z₀ + 0 * 0 + 0 * 0) * z₀ + (0 * z₀ + _ * 0 + _ * 0) * 0 +
      (0 * z₀ + _ * 0 + _ * 0) * 0 = 2; field_simp [hz₀.ne']; ring
  have hsnr_r : receivedSNR 0 1 1 1 1 1 1 w r = 1 / (4 * z₀ ^ 2) := by
    rw [receivedSNR_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hw_entry : ‖w.ofLp (0, 0)‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
        at hsq; nlinarith [norm_nonneg (w.ofLp (0, 0))]
    simp_rw [show ∀ i : Fin 3, ((polChannel 0 1 1 1 1 r).toEuclideanLin w).ofLp i =
        greenScalar 1 1 0 r * ((perpProjector 0 r i 0 : ℝ) : ℂ) * w.ofLp (0, 0) from fun i ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        polChannel_apply, hp0, elementChannel_apply], norm_mul, hw_entry, mul_one,
      Complex.norm_real]
    rw [norm_greenScalar 1 zero_le_one 0 r, sub_zero, hnr,
      show perpProjector 0 r 0 0 = 1 / 2 by
        rw [perpProjector_apply, sub_zero, hnr, mul_pow, Real.sq_sqrt (by norm_num)]
        change (1 : ℝ) - (z₀ * z₀) / (2 * z₀ ^ 2) = 1 / 2; field_simp [hz₀.ne']; ring,
      show perpProjector 0 r 1 0 = 0 by rw [perpProjector_apply, sub_zero]; simp [r],
      show perpProjector 0 r 2 0 = -1 / 2 by
        rw [perpProjector_apply, sub_zero, hnr, mul_pow, Real.sq_sqrt (by norm_num)]
        change (0 : ℝ) - (z₀ * z₀) / (2 * z₀ ^ 2) = -1 / 2; field_simp [hz₀.ne']; ring]
    norm_num; field_simp [hz₀.ne']; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have heps_eq : snrTaylorError 0 1 1 1 1 1 1 w r₀ r = 5 / (4 * z₀ ^ 2) := by
    rw [hsnr_r, hsnr0, hlamMax_eq, hdrift_inner, hmat_inner] at hquad
    field_simp [hz₀.ne'] at hquad ⊢; linarith
  refine ⟨r₀, r, w, hz₀, hz₀, hw_norm, rfl, ?_⟩
  rw [show ‖r - r₀‖ = z₀ by rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
    [Real.sqrt_sq hz₀.le], heps_eq, abs_of_pos (by positivity)]
  have h1 : (max K 0 + 1) * z₀ ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
  have h2 : K * z₀ ^ 3 ≤ z₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0] : K ≤ max K 0 + 1)
      (pow_nonneg hz₀.le 3)
    have hK' := mul_le_mul_of_nonneg_right h1 (sq_nonneg z₀)
    linarith [show ((max K 0 + 1) * z₀) * z₀ ^ 2 = (max K 0 + 1) * z₀ ^ 3 by ring]
  have h3 : z₀ ^ 2 < 5 / (4 * z₀ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have : z₀ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hz₀.le (min_le_left _ _) 4
    linarith [show z₀ ^ 2 * (4 * z₀ ^ 2) = 4 * z₀ ^ 4 by ring,
      show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
  linarith
end Papers.arxiv_2502_07318
